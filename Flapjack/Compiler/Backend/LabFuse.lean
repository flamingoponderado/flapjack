module

public import Flapjack.Compiler.Backend.LabLang
public import Flapjack.Compiler.Backend.StackNames.OperandNames
public import Flapjack.Compiler.Encoders.Asm
public import Flapjack.Misc.Sptree

@[expose] public section

/-!
# Two instructions become one with an operand in memory

Two adjacent lines are replaced by one instruction and a `Skip`, if the register that the first one
writes is not read afterwards:

* a load and a `JumpCmp` of the loaded register become a `JumpCmpMem`;
* a constant and a store of it become a `storeImm`.

`LabFilter` removes the `Skip` then. Flapjack pass, not in CakeML
(`docs/TURBO-OPTIMIZATIONS.md` item 19). Only x86-64 accepts the new instructions, so
the code for other targets stays as it is.

Which registers are not read again is computed for the whole program, section by section, each from
the last line to the first, until nothing changes. The result is a claim for every label and for
the start of every section. A `JumpReg` goes to a label that some `LocValue` names, as a code
address comes from nowhere else, so one claim is for all of these labels. Nothing relies on how
the claims were found: `checkClaims` compares them with the code, and the proof (`LabFuse/Proofs`)
is for any claims that pass.
-/

namespace Flapjack.Compiler.Backend.LabFuse

open Flapjack.Compiler.Backend.LabLang
open Flapjack.Compiler.Encoders.Asm
open Flapjack.Basis.Pure.MlString
open Flapjack

/-- A line of code at the carriers of `lab_to_target`. -/
abbrev CodeLine (width : Nat) [NeZero width] :=
  Line (AsmOrCbw (HolAsm width) HolMemop (HolAddr width))
    (AsmWithLab HolCmp (HolRegImm width) MlString) (BitVec width)

/-! ## Dead registers -/

/-- A set of registers that are dead: each is written before it is read, on every path. Registers
from 16 on are never in it. -/
abbrev Dead := BitVec 16

def Dead.write (dead : Dead) (register : Nat) : Dead := dead ||| BitVec.twoPow 16 register

def Dead.read (dead : Dead) (register : Nat) : Dead := dead &&& ~~~(BitVec.twoPow 16 register)

def Dead.readOperand {width : Nat} [NeZero width] (dead : Dead) : HolRegImm width → Dead
  | .reg register => dead.read register
  | .imm _ => dead

/-- The registers that are dead before the instruction, from those that are dead after it. None for
an instruction that is not listed. -/
def instDead {width : Nat} [NeZero width] : HolInst width → Dead → Dead
  | .skip, dead => dead
  | .const register _, dead => dead.write register
  | .arith (.binop _ r1 r2 operand), dead => ((dead.write r1).read r2).readOperand operand
  | .arith (.shift _ r1 r2 operand), dead => ((dead.write r1).read r2).readOperand operand
  | .arith (.longMul r1 r2 r3 r4), dead => (((dead.write r2).write r1).read r3).read r4
  | .mem operator register (.addr base _), dead =>
      if asmIsLoad operator then (dead.write register).read base
      else (dead.read register).read base
  | _, _ => 0

/-- The same for an instruction with an address (`LabAddr`). -/
def addressDead (width : Nat) [NeZero width] (operation : AddressOp) (address : AsmAddress)
    (dead : Dead) : Dead :=
  let dead := instDead (operation.inst address.base (0 : BitVec width)) dead
  match address.index with
  | some (_, register) => dead.read register
  | none => dead

/-- What is known about the rest of the program. -/
structure Claims where
  /-- dead at a label; label 0 is the start of a section -/
  label : Lab → Dead
  /-- dead at every label that a `LocValue` names, which is where a `JumpReg` can go -/
  named : Dead
  /-- registers that no FFI call reads, and not the end of the program either -/
  foreign : Dead

instance : CoeFun Claims fun _ => Lab → Dead := ⟨Claims.label⟩

/-- The registers that are dead before a line. -/
def lineDead {width : Nat} [NeZero width] (claims : Claims) (line : CodeLine width)
    (dead : Dead) : Dead :=
  match line with
  | .label _ _ _ => dead
  | .asm (.asmi (.inst instruction)) _ _ => instDead instruction dead
  | .asm (.asmi (.ext (.address operation address))) _ _ => addressDead width operation address dead
  | .asm (.asmi (.jumpReg register)) _ _ => claims.named.read register
  | .labAsm (.jump target) _ _ _ => claims target
  | .labAsm (.jumpCmp _ register operand target) _ _ _ =>
      ((dead &&& claims target).read register).readOperand operand
  | .labAsm (.locValue register _) _ _ _ => dead.write register
  | .labAsm (.callFFI _) _ _ _ => claims.named &&& claims.foreign
  | .labAsm .halt _ _ _ => claims.foreign
  | _ => 0

/-- The registers that are dead before a piece of a section. At its end all are alive. -/
def linesDead {width : Nat} [NeZero width] (claims : Claims) (lines : List (CodeLine width)) :
    Dead :=
  lines.foldr (lineDead claims) 0

/-- The registers that a line writes. None for a line that is not listed. -/
def lineWrites {width : Nat} [NeZero width] : CodeLine width → Option (List Nat)
  | .asm (.asmi (.inst .skip)) _ _ => some []
  | .asm (.asmi (.inst (.const register _))) _ _ => some [register]
  | .asm (.asmi (.inst (.arith (.binop _ register _ _)))) _ _ => some [register]
  | .asm (.asmi (.inst (.arith (.shift _ register _ _)))) _ _ => some [register]
  | .asm (.asmi (.inst (.arith (.longMul r1 r2 _ _)))) _ _ => some [r1, r2]
  | .asm (.asmi (.inst (.mem operator register _))) _ _ =>
      some (if asmIsLoad operator then [register] else [])
  | .labAsm (.jump _) _ _ _ => some []
  | .labAsm (.jumpCmp _ _ _ _) _ _ _ => some []
  | .labAsm (.locValue register _) _ _ _ => some [register]
  | _ => none

/-! ## Claims -/

/-- The registers that an FFI call does not read, if `names` has the names of the registers for the
return address and the four arguments, as `stack_names` uses it. -/
def notForeign (names : Spt Nat) : Dead :=
  [0, 1, 2, 3, 4].foldl (fun dead register => dead.read (StackNames.findNameSpt names register))
    (BitVec.allOnes 16)

abbrev ClaimMap := Spt (Spt Dead)

def ClaimMap.find (map : ClaimMap) : Lab → Dead
  | .lab sectionId labelId =>
      match sptLookup sectionId map with
      | none => 0
      | some labels => (sptLookup labelId labels).getD 0

/-- Something dead at a label; the second component says whether that was known. -/
def setClaim (label : Nat) (dead : Dead) (labels : Spt Dead) (changed : Bool) : Spt Dead × Bool :=
  if sptLookup label labels = some dead then (labels, changed)
  else (sptInsert label dead labels, true)

/-- One round for a section: what is dead at each label, if `labels` has the claims of its
labels and `claims` the others. The second component says whether something changed. -/
def claimsRound {width : Nat} [NeZero width] (claims : Claims) (sec : Section (CodeLine width))
    (labels : Spt Dead) : Spt Dead × Bool :=
  let claims := { claims with label := fun
    | .lab s l => if s = sec.sectionId then (sptLookup l labels).getD 0 else claims.label (.lab s l) }
  let (labels, changed, dead) := sec.lines.foldr
    (fun line (acc : Spt Dead × Bool × Dead) =>
      match line with
      | .label _ l _ =>
          let (labels, changed) := setClaim l acc.2.2 acc.1 acc.2.1
          (labels, changed, acc.2.2)
      | line => (acc.1, acc.2.1, lineDead claims line acc.2.2))
    (labels, false, 0)
  setClaim 0 dead labels changed

/-- Repeat for a section until nothing changes, or `bound` times. -/
def claimsLoop {width : Nat} [NeZero width] (claims : Claims) (sec : Section (CodeLine width)) :
    Nat → Spt Dead → Bool → Spt Dead × Bool
  | 0, labels, changed => (labels, changed)
  | bound + 1, labels, changed =>
      match claimsRound claims sec labels with
      | (labels, true) => claimsLoop claims sec bound labels true
      | (labels, false) => (labels, changed)

/-- The labels that the `LocValue`s name. -/
def namedLabels {width : Nat} [NeZero width] (code : List (Section (CodeLine width))) : List Lab :=
  code.foldl (fun labels sec => sec.lines.foldl (fun labels line => match line with
    | .labAsm (.locValue _ target) _ _ _ => target :: labels
    | _ => labels) labels) []

/-- Repeat for the program until nothing changes; no claims if that takes too long. -/
def programLoop {width : Nat} [NeZero width] (code : List (Section (CodeLine width)))
    (targets : List Lab) (foreign : Dead) : Nat → ClaimMap → Dead → ClaimMap × Dead
  | 0, _, _ => (.ln, 0)
  | bound + 1, map, named =>
      let (map, changed) := code.foldl (fun (acc : ClaimMap × Bool) sec =>
          match claimsLoop ⟨acc.1.find, named, foreign⟩ sec 100
              ((sptLookup sec.sectionId acc.1).getD .ln) false with
          | (labels, true) => (sptInsert sec.sectionId labels acc.1, true)
          | (_, false) => acc)
        (map, false)
      let named' := targets.foldl (fun dead target => dead &&& map.find target) (BitVec.allOnes 16)
      if changed || named' != named then programLoop code targets foreign bound map named'
      else (map, named)

/-- Start with everything dead at every label, which is then corrected. -/
def allClaims {width : Nat} [NeZero width] (foreign : Dead)
    (code : List (Section (CodeLine width))) : Claims :=
  let start : ClaimMap := code.foldl (fun map sec => sptInsert sec.sectionId
    (sec.lines.foldl (fun labels line => match line with
      | .label _ l _ => sptInsert l (BitVec.allOnes 16) labels
      | _ => labels) (sptInsert 0 (BitVec.allOnes 16) .ln)) map) .ln
  let (map, named) := programLoop code (namedLabels code) foreign 1000 start (BitVec.allOnes 16)
  ⟨map.find, named, foreign⟩

/-- `named` is right for the code addresses that the line makes. A `Call` makes one without a
`LocValue`; the x86-64 code has none. -/
def namedLine {width : Nat} [NeZero width] (claims : Claims) : CodeLine width → Bool
  | .labAsm (.locValue _ target) _ _ _ => claims.named &&& ~~~claims target == 0
  | .labAsm (.call _) _ _ _ => claims.named == 0
  | _ => true

/-- The claim for each label holds, if the claims for the labels after it do. -/
def checkSection {width : Nat} [NeZero width] (claims : Claims) (sec : Section (CodeLine width)) :
    Bool :=
  let (right, dead) := sec.lines.foldr
    (fun line (acc : Bool × Dead) =>
      match line with
      | .label s l _ => (acc.1 && claims (.lab s l) &&& ~~~acc.2 == 0, acc.2)
      | line => (acc.1, lineDead claims line acc.2))
    (true, 0)
  right && claims (.lab sec.sectionId 0) &&& ~~~dead == 0

def checkClaims {width : Nat} [NeZero width] (claims : Claims)
    (code : List (Section (CodeLine width))) : Bool :=
  code.all fun sec => checkSection claims sec && sec.lines.all (namedLine claims)

/-! ## The replacement -/

/-- The comparison that a byte needs: as it is not negative, a signed comparison with a number that
is not negative is the unsigned one. -/
def byteCompare : HolCmp → HolCmp
  | .less => .lower
  | .notLess => .notLower
  | comparison => comparison

/-- The operands after the load of `loaded` from `base + offset` went into the comparison of
`register` and `operand`. -/
def memOperands {width : Nat} [NeZero width] (operator : HolMemop) (loaded base : Nat)
    (offset : BitVec width) (comparison : HolCmp) (register : Nat) (operand : HolRegImm width) :
    Option (HolCmp × MemCompare) :=
  match operator, operand with
  | .load8, .imm value =>
      if register = loaded then
        some (byteCompare comparison, .byteImm base offset.toInt value.toNat)
      else none
  | .load, .reg right =>
      if register = loaded ∧ right ≠ loaded then
        some (comparison, .memReg base offset.toInt right)
      else if right = loaded ∧ register ≠ loaded then
        some (comparison, .regMem register base offset.toInt)
      else none
  | _, _ => none

/-- The instruction for two adjacent lines. `dead` is for the code after them. -/
def fusePair {width : Nat} [NeZero width] (config : AsmConfigExact width) (claims : Claims)
    (first second : CodeLine width) (dead : Dead) : Option (CodeLine width) :=
  match first, second with
  | .asm (.asmi (.inst (.mem operator loaded (.addr base offset)))) _ _,
    .labAsm (.jumpCmp comparison register operand target) w bytes len =>
      match memOperands operator loaded base offset comparison register operand with
      | some (comparison, operands) =>
          if (dead &&& claims target).getLsbD loaded && config.isa == .x86_64 &&
              asmMemCompareOk comparison operands config then
            some (.labAsm (.jumpCmpMem comparison operands target) w bytes len)
          else none
      | none => none
  | .asm (.asmi (.inst (.const loaded value))) _ _,
    .asm (.asmi (.inst (.mem .store register (.addr base offset)))) bytes len =>
      if register = loaded ∧ base ≠ loaded ∧ dead.getLsbD loaded ∧
          asmExtOk (.storeImm base offset.toInt value.toInt) config then
        some (.asm (.asmi (.ext (.storeImm base offset.toInt value.toInt))) bytes len)
      else none
  | _, _ => none

def skipLine {width : Nat} [NeZero width] : CodeLine width := .asm (.asmi (.inst .skip)) [] 0

/-- State of the traversal from the last line to the first: the new lines so far, what is dead
before them and what is dead after the first of them. -/
structure Fused (width : Nat) [NeZero width] where
  lines : List (CodeLine width)
  dead : Dead
  deadAfter : Dead

def fuseStep {width : Nat} [NeZero width] (config : AsmConfigExact width) (claims : Claims)
    (line : CodeLine width) (rest : Fused width) : Fused width :=
  let dead := lineDead claims line rest.dead
  match rest.lines with
  | second :: after =>
      match fusePair config claims line second rest.deadAfter with
      | some new => ⟨new :: skipLine :: after, dead, rest.dead⟩
      | none => ⟨line :: second :: after, dead, rest.dead⟩
  | [] => ⟨[line], dead, rest.dead⟩

def fuseLines {width : Nat} [NeZero width] (config : AsmConfigExact width) (claims : Claims)
    (lines : List (CodeLine width)) : List (CodeLine width) :=
  (lines.foldr (fuseStep config claims) ⟨[], 0, 0⟩).lines

def isInstall {width : Nat} [NeZero width] : CodeLine width → Bool
  | .labAsm .install _ _ _ => true
  | _ => false

/-- The pass. Code that installs more code is left alone, as in `LabThread`. `foreign` has registers
that no FFI call reads. -/
def fuse {width : Nat} [NeZero width] (config : AsmConfigExact width) (foreign : Dead)
    (code : List (Section (CodeLine width))) : List (Section (CodeLine width)) :=
  if config.isa == .x86_64 && width == 64 then
    let claims := allClaims foreign code
    if checkClaims claims code && !(code.any fun sec => sec.lines.any isInstall) then
      code.map fun sec => ⟨sec.sectionId, fuseLines config claims sec.lines⟩
    else code
  else code

end Flapjack.Compiler.Backend.LabFuse
