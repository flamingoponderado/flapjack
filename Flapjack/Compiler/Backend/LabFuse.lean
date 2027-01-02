module

public import Flapjack.Compiler.Backend.LabLang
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

Which registers are not read again is computed per section, from the last line to the first and until
nothing changes. The result is a claim for every label. Nothing relies on how it was
found: `checkClaims` compares it with the code after the label, and the proof
(`LabFuse/Proofs`) is for any claims that pass.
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

/-- The same for a line. `claims` has the registers that are dead at a label. -/
def lineDead {width : Nat} [NeZero width] (claims : Lab → Dead) (line : CodeLine width)
    (dead : Dead) : Dead :=
  match line with
  | .label _ _ _ => dead
  | .asm (.asmi (.inst instruction)) _ _ => instDead instruction dead
  | .asm (.asmi (.ext (.address operation address))) _ _ => addressDead width operation address dead
  | .labAsm (.jump target) _ _ _ => claims target
  | .labAsm (.jumpCmp _ register operand target) _ _ _ =>
      ((dead &&& claims target).read register).readOperand operand
  | .labAsm (.locValue register _) _ _ _ => dead.write register
  | _ => 0

/-- The registers that are dead before a piece of a section. At its end all are alive. -/
def linesDead {width : Nat} [NeZero width] (claims : Lab → Dead) (lines : List (CodeLine width)) :
    Dead :=
  lines.foldr (lineDead claims) 0

/-! ## Claims -/

abbrev ClaimMap := Spt (Spt Dead)

/-- No claim for a label 0, which is the start of a section and not a line. -/
def ClaimMap.find (map : ClaimMap) : Lab → Dead
  | .lab sectionId labelId =>
      if labelId = 0 then 0
      else match sptLookup sectionId map with
        | none => 0
        | some labels => (sptLookup labelId labels).getD 0

/-- One round for a section: what is dead at each label, if `labels` has the claims of its
labels. Other sections have no claims yet. The second component says whether something
changed. -/
def claimsRound {width : Nat} [NeZero width] (sectionId : Nat) (lines : List (CodeLine width))
    (labels : Spt Dead) : Spt Dead × Bool :=
  let claims : Lab → Dead := fun
    | .lab s l => if s = sectionId ∧ l ≠ 0 then (sptLookup l labels).getD 0 else 0
  let (labels, changed, _) := lines.foldr
    (fun line (acc : Spt Dead × Bool × Dead) =>
      match line with
      | .label _ l _ =>
          if sptLookup l acc.1 = some acc.2.2 then acc
          else (sptInsert l acc.2.2 acc.1, true, acc.2.2)
      | line => (acc.1, acc.2.1, lineDead claims line acc.2.2))
    (labels, false, 0)
  (labels, changed)

/-- Repeat until nothing changes; no claims if that takes too long. -/
def claimsLoop {width : Nat} [NeZero width] (sectionId : Nat) (lines : List (CodeLine width)) :
    Nat → Spt Dead → Spt Dead
  | 0, _ => .ln
  | bound + 1, labels =>
      match claimsRound sectionId lines labels with
      | (labels, true) => claimsLoop sectionId lines bound labels
      | (labels, false) => labels

/-- Start with everything dead at every label, which is then corrected. -/
def sectionClaims {width : Nat} [NeZero width] (sec : Section (CodeLine width)) : Spt Dead :=
  claimsLoop sec.sectionId sec.lines 100
    (sec.lines.foldl (fun labels line => match line with
      | .label _ l _ => sptInsert l (BitVec.allOnes 16) labels
      | _ => labels) .ln)

def allClaims {width : Nat} [NeZero width] (code : List (Section (CodeLine width))) : ClaimMap :=
  code.foldl (fun map sec => sptInsert sec.sectionId (sectionClaims sec) map) .ln

/-- The claim for each label holds, if the claims for the labels after it do. -/
def checkClaims {width : Nat} [NeZero width] (claims : Lab → Dead)
    (code : List (Section (CodeLine width))) : Bool :=
  code.all fun sec => (sec.lines.foldr
    (fun line (acc : Bool × Dead) =>
      match line with
      | .label s l _ => (acc.1 && claims (.lab s l) &&& ~~~acc.2 == 0, acc.2)
      | line => (acc.1, lineDead claims line acc.2))
    (true, 0)).1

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
def fusePair {width : Nat} [NeZero width] (config : AsmConfigExact width) (claims : Lab → Dead)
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

def fuseStep {width : Nat} [NeZero width] (config : AsmConfigExact width) (claims : Lab → Dead)
    (line : CodeLine width) (rest : Fused width) : Fused width :=
  let dead := lineDead claims line rest.dead
  match rest.lines with
  | second :: after =>
      match fusePair config claims line second rest.deadAfter with
      | some new => ⟨new :: skipLine :: after, dead, rest.dead⟩
      | none => ⟨line :: second :: after, dead, rest.dead⟩
  | [] => ⟨[line], dead, rest.dead⟩

def fuseLines {width : Nat} [NeZero width] (config : AsmConfigExact width) (claims : Lab → Dead)
    (lines : List (CodeLine width)) : List (CodeLine width) :=
  (lines.foldr (fuseStep config claims) ⟨[], 0, 0⟩).lines

def isInstall {width : Nat} [NeZero width] : CodeLine width → Bool
  | .labAsm .install _ _ _ => true
  | _ => false

/-- The pass. Code that installs more code is left alone, as in `LabThread`. -/
def fuse {width : Nat} [NeZero width] (config : AsmConfigExact width)
    (code : List (Section (CodeLine width))) : List (Section (CodeLine width)) :=
  if config.isa == .x86_64 && width == 64 then
    let map := allClaims code
    if checkClaims map.find code && !(code.any fun sec => sec.lines.any isInstall) then
      code.map fun sec => ⟨sec.sectionId, fuseLines config map.find sec.lines⟩
    else code
  else code

end Flapjack.Compiler.Backend.LabFuse
