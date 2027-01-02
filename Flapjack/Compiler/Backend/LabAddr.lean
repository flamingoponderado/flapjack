module

public import Flapjack.Compiler.Backend.LabFuse

@[expose] public section

/-!
# The computation of an address becomes part of the instruction that uses it

A copy, an addition or a shift to the left by 1 to 3 is postponed: its line becomes a `Skip`, and
what its register would hold is written down as an expression of other registers. A load or store
that uses the register gets the expression as its address, and an addition that uses it becomes a
`lea`. Loads and stores stay where they are, so none of them crosses another one. Only the
computations move, and they use registers only. (The flags of the processor do not matter: no
instruction of `labLang` passes flags to another one.)

Flapjack pass, not in CakeML (`docs/TURBO-OPTIMIZATIONS.md` item 20). Addresses with an index exist only
for x86-64, so the code for other targets stays as it is.

`decideLines` chooses what to postpone. The correctness proof (`LabAddr/Proofs`) does not
depend on the choice: `stepLine` checks each line, and a section for which this fails stays as it
is. Which registers are not read again is computed and checked as in `LabFuse`.
-/

namespace Flapjack.Compiler.Backend.LabAddr

open Flapjack.Compiler.Backend.LabLang
open Flapjack.Compiler.Backend.LabFuse
open Flapjack.Compiler.Encoders.Asm
open Flapjack.Basis.Pure.MlString
open Flapjack

/-! ## Expressions -/

/-- `base + index * 2 ^ scale + offset`. The pair is `(scale, index)`. -/
structure Address (width : Nat) where
  base : Option Nat
  index : Option (Nat × Nat)
  offset : BitVec width

/-- What a register would hold: the same as another one, or a number. A register can also hold a
code label. Then only the copy is possible. -/
inductive Expr (width : Nat) where
  | copy (register : Nat)
  | number (address : Address width)

def Address.uses {width : Nat} (address : Address width) (register : Nat) : Bool :=
  address.base == some register || (address.index.map Prod.snd) == some register

def Expr.uses {width : Nat} : Expr width → Nat → Bool
  | .copy r, register => r == register
  | .number address, register => address.uses register

def Expr.toAddress {width : Nat} : Expr width → Address width
  | .copy register => ⟨some register, none, 0⟩
  | .number address => address

def Address.plus {width : Nat} (address : Address width) (offset : BitVec width) : Address width :=
  { address with offset := address.offset + offset }

def Address.shift {width : Nat} (address : Address width) (count : Nat) : Option (Address width) :=
  match address.base, address.index with
  | some register, none =>
      if count < 4 then some ⟨none, some (count, register), address.offset <<< count⟩ else none
  | none, some (scale, register) =>
      if scale + count < 4 then
        some ⟨none, some (scale + count, register), address.offset <<< count⟩
      else none
  | _, _ => none

def Address.add {width : Nat} (left right : Address width) : Option (Address width) :=
  match left.base, left.index, right.base, right.index with
  | some l, none, some r, none =>
      -- not every register can be an index (`asmExtOk`)
      if r % 8 = 4 then some ⟨some r, some (0, l), left.offset + right.offset⟩
      else some ⟨some l, some (0, r), left.offset + right.offset⟩
  | some l, none, none, some index => some ⟨some l, some index, left.offset + right.offset⟩
  | none, some index, some r, none => some ⟨some r, some index, left.offset + right.offset⟩
  | _, _, _, _ => none

/-! ## Postponed computations -/

/-- The postponed registers and what they would hold, in terms of what the registers of the new code
hold. -/
abbrev Pending (width : Nat) := List (Nat × Expr width)

def Pending.mask {width : Nat} (pending : Pending width) : Dead :=
  pending.foldr (fun entry dead => dead.write entry.1) 0

/-- What a register holds that is read here, none if it is dead, which does not happen. -/
def Pending.operand {width : Nat} (pending : Pending width) (dead : Dead) (register : Nat) :
    Option (Expr width) :=
  match pending.lookup register with
  | some expr => some expr
  | none => if dead.getLsbD register then none else some (.copy register)

/-- The register that the instruction computes, and the value as an expression. -/
def exprOf {width : Nat} [NeZero width] (operand : Nat → Option (Expr width)) :
    HolInst width → Option (Nat × Expr width)
  | .arith (.binop .or r1 r2 (.reg r3)) =>
      if r2 = r3 then (operand r2).map fun expr => (r1, expr) else none
  | .arith (.binop .add r1 r2 (.imm value)) =>
      (operand r2).map fun expr => (r1, .number (expr.toAddress.plus value))
  | .arith (.binop .sub r1 r2 (.imm value)) =>
      (operand r2).map fun expr => (r1, .number (expr.toAddress.plus (-value)))
  | .arith (.binop .add r1 r2 (.reg r3)) =>
      match operand r2, operand r3 with
      | some left, some right =>
          (left.toAddress.add right.toAddress).map fun address => (r1, .number address)
      | _, _ => none
  | .arith (.shift .lsl r1 r2 (.imm value)) =>
      match operand r2 with
      | some expr => (expr.toAddress.shift value.toNat).map fun address => (r1, .number address)
      | none => none
  | _ => none

/-- After a line that writes `written`, with `dead` for the code after it: drop what is dead or has
a new value. None if a register changes that is used by what is left. -/
def Pending.advance {width : Nat} (pending : Pending width) (written : List Nat) (dead : Dead) :
    Option (Pending width) :=
  let rest := pending.filter fun entry => !written.contains entry.1 && !dead.getLsbD entry.1
  if rest.all fun entry => written.all fun register => !entry.2.uses register then some rest
  else none

/-! ## Lines -/

def AddressOp.ofMemop : HolMemop → Nat → Option AddressOp
  | .load32, register => some (.load32 register)
  | .store32, register => some (.store32 register)
  | _, _ => none

/-- The load or store of `register` at an address. -/
def memLine {width : Nat} [NeZero width] (config : AsmConfigExact width) (operator : HolMemop)
    (register : Nat) (address : Address width) (bytes : List (BitVec 8)) (len : Nat) :
    Option (CodeLine width) :=
  match address.base, address.index with
  | some base, none =>
      if asmOkExact (.inst (.mem operator register (.addr base address.offset))) config then
        some (.asm (.asmi (.inst (.mem operator register (.addr base address.offset)))) bytes len)
      else none
  | some base, some index =>
      match AddressOp.ofMemop operator register with
      | some operation =>
          let ext := AsmExt.address operation ⟨base, some index, address.offset.toInt⟩
          if asmExtOk ext config then some (.asm (.asmi (.ext ext)) bytes len) else none
      | none => none
  | none, _ => none

/-- Put the value of an expression into a register. -/
def exprLine {width : Nat} [NeZero width] (config : AsmConfigExact width) (register : Nat)
    (expr : Expr width) (bytes : List (BitVec 8)) (len : Nat) : Option (CodeLine width) :=
  match expr with
  | .copy source =>
      let instruction : HolInst width := .arith (.binop .or register source (.reg source))
      if asmOkExact (.inst instruction) config then some (.asm (.asmi (.inst instruction)) bytes len)
      else none
  | .number ⟨some base, index, offset⟩ =>
      let ext := AsmExt.address (.lea register) ⟨base, index, offset.toInt⟩
      if asmExtOk ext config then some (.asm (.asmi (.ext ext)) bytes len) else none
  | .number ⟨none, _, _⟩ => none

/-- The registers that a line writes. None for a line before which nothing may be postponed. -/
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

/-- The line stays. It reads no postponed register, and where it jumps to, all of them are dead. -/
def keepLine {width : Nat} [NeZero width] (claims : Lab → Dead) (pending : Pending width)
    (line : CodeLine width) (dead : Dead) : Option (Pending width) := do
  let rest ← pending.advance (← lineWrites line) dead
  if (pending.mask ||| lineDead claims line dead) &&& ~~~(lineDead claims line (dead ||| rest.mask)) = 0
  then some rest else none

/-- The new line and what is postponed after it. `dead` is for the code after the line. -/
def stepLine {width : Nat} [NeZero width] (config : AsmConfigExact width) (claims : Lab → Dead)
    (postpone : Bool) (pending : Pending width) (line : CodeLine width) (dead : Dead) :
    Option (CodeLine width × Pending width) :=
  if pending.isEmpty && !postpone then some (line, []) else
  let operand := pending.operand (lineDead claims line dead)
  if postpone then
    match line with
    | .asm (.asmi (.inst instruction)) _ _ => do
        let (register, expr) ← exprOf operand instruction
        if register < 16 then
          let rest := pending.filter fun entry => entry.1 != register && !dead.getLsbD entry.1
          some (skipLine, if dead.getLsbD register then rest else (register, expr) :: rest)
        else none
    | _ => none
  else
    match keepLine claims pending line dead with
    | some rest => some (line, rest)
    | none =>
        match line with
        | .asm (.asmi (.inst (.mem operator register (.addr base offset)))) bytes len => do
            let address := (← operand base).toAddress.plus offset
            if asmIsLoad operator then
              let line ← memLine config operator register address bytes len
              let rest ← pending.advance [register] dead
              some (line, rest)
            else
              match operand register with
              | some (.copy source) =>
                  let line ← memLine config operator source address bytes len
                  let rest ← pending.advance [] dead
                  some (line, rest)
              | _ => none
        | .asm (.asmi (.inst instruction)) bytes len => do
            let (register, expr) ← exprOf operand instruction
            let line ← exprLine config register expr bytes len
            let rest ← pending.advance [register] dead
            some (line, rest)
        | _ => none

/-- Each line with the registers that are dead after it. -/
def annotate {width : Nat} [NeZero width] (claims : Lab → Dead) (lines : List (CodeLine width)) :
    List (CodeLine width × Dead) :=
  (lines.foldr (fun line (acc : List (CodeLine width × Dead) × Dead) =>
    ((line, acc.2) :: acc.1, lineDead claims line acc.2)) ([], 0)).1

/-- The new lines for the choices `choices`, where `true` is to postpone. None if a check fails. -/
def applyLines {width : Nat} [NeZero width] (config : AsmConfigExact width) (claims : Lab → Dead) :
    Pending width → List Bool → List (CodeLine width × Dead) → Option (List (CodeLine width))
  | pending, _, [] => if pending.isEmpty then some [] else none
  | pending, choices, (line, dead) :: lines =>
      match stepLine config claims (choices.headD false) pending line dead with
      | none => none
      | some (line, pending) =>
          (applyLines config claims pending choices.tail lines).map (line :: ·)

/-! ## The choice -/

/-- The best choice for the lines up to one after which nothing is postponed, with the number of
postponed lines. Each of them is an instruction less. -/
def search {width : Nat} [NeZero width] (config : AsmConfigExact width) (claims : Lab → Dead) :
    Nat → Pending width → List (CodeLine width × Dead) → Option (Nat × List Bool)
  | 0, _, _ => none
  | _, _, [] => none
  | bound + 1, pending, (line, dead) :: lines =>
      let go := fun (postpone : Bool) =>
        match stepLine config claims postpone pending line dead with
        | none => none
        | some (_, []) => some (postpone.toNat, [postpone])
        | some (_, pending) => (search config claims bound pending lines).map
            fun (count, choices) => (count + postpone.toNat, postpone :: choices)
      match go false, go true with
      | some (count, choices), some (count', choices') =>
          if count < count' then some (count', choices') else some (count, choices)
      | some result, none => some result
      | none, result => result

/-- Choices for the lines. The second argument has those that are made already. -/
def decideLines {width : Nat} [NeZero width] (config : AsmConfigExact width) (claims : Lab → Dead) :
    List (CodeLine width × Dead) → List Bool → List Bool
  | [], _ => []
  | _ :: lines, choice :: choices => choice :: decideLines config claims lines choices
  | (line, dead) :: lines, [] =>
      match stepLine config claims true [] line dead with
      | none => false :: decideLines config claims lines []
      | some _ =>
          match search config claims 12 [] ((line, dead) :: lines) with
          | some (_, choice :: choices) => choice :: decideLines config claims lines choices
          | _ => false :: decideLines config claims lines []

def addrLines {width : Nat} [NeZero width] (config : AsmConfigExact width) (claims : Lab → Dead)
    (lines : List (CodeLine width)) : List (CodeLine width) :=
  let annotated := annotate claims lines
  (applyLines config claims [] (decideLines config claims annotated []) annotated).getD lines

/-- The pass. Code that installs more code is left alone, as in `LabThread`. -/
def fold {width : Nat} [NeZero width] (config : AsmConfigExact width)
    (code : List (Section (CodeLine width))) : List (Section (CodeLine width)) :=
  if config.isa == .x86_64 && width == 64 then
    let map := allClaims code
    if checkClaims map.find code && !(code.any fun sec => sec.lines.any isInstall) then
      code.map fun sec => ⟨sec.sectionId, addrLines config map.find sec.lines⟩
    else code
  else code

end Flapjack.Compiler.Backend.LabAddr
