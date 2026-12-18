module

public import Flapjack.Pancake.LoopLang.ExpSize

-- Checks below run compiled code from these modules.
public meta import Flapjack.Pancake.LoopLang.ExpSize
@[expose] public section

/-!
# Generated `loopLang` datatype size parity

Replays the rows of `scripts/hol-probes/loop_lang_size_probe.out`, printed from
the real CakeML `loopLangTheory` by
`scripts/hol-probes/loop_lang_size_probeScript.sml`, against the untagged
transcriptions in `Flapjack.Pancake.LoopLang.ExpSize`.  Clause shapes are
checked definitionally and the concrete `EVAL` rows by `#guard`.
-/

namespace Flapjack.Test.LoopLangGeneratedSizeParity

open Flapjack

section
variable {width : Nat} [NeZero width] {α : Type} (f : α → Nat)

example (address : HolLoopExp width) :
    loopExpSizeHOL f (.load address) = 1 + loopExpSizeHOL f address := by
  simp [loopExpSizeHOL]

example (left right : HolLoopExp width) :
    loopExpSizeHOL f (.shift .lsl left right) =
      1 + (0 + (loopExpSizeHOL f left + loopExpSizeHOL f right)) := by
  simp [loopExpSizeHOL, Pancake.PanLang.shiftSizeHOL]

example (operator : BinOp) (args : List (HolLoopExp width)) :
    loopExpSizeHOL f (.op operator args) = 1 + (0 + loopExp1SizeHOL f args) := by
  simp [loopExpSizeHOL, Pancake.PanLang.binopSizeHOL]

example : loopExpSizeHOL f (.baseAddr : HolLoopExp width) = 0 := by
  simp [loopExpSizeHOL]

example : loopExp1SizeHOL f ([] : List (HolLoopExp width)) = 0 := by
  simp [loopExp1SizeHOL]
end

/-- Probe rows `exp_size_const`, `exp_size_var`, `exp_size_lookup`,
    `exp_size_load`, `exp_size_op`, `exp_size_shift`, `exp_size_base` and
    `exp_size_top` (words of width 8, `f = K 0`). -/
def probeGuard : Bool :=
  let f : Nat → Nat := fun _ => 0
  loopExpSizeHOL (width := 8) f (.const (7 : BitVec 8)) == 8 &&
  loopExpSizeHOL (width := 8) f (.var 3) == 4 &&
  loopExpSizeHOL (width := 8) f (.lookup (3 : BitVec 5)) == 4 &&
  loopExpSizeHOL (width := 8) f (.load (.const (7 : BitVec 8))) == 9 &&
  loopExpSizeHOL (width := 8) f
      (.op .add [.const (1 : BitVec 8), .const (2 : BitVec 8)]) == 8 &&
  loopExpSizeHOL (width := 8) f
      (.shift .lsl (.const (1 : BitVec 8)) (.const (2 : BitVec 8))) == 6 &&
  loopExpSizeHOL (width := 8) f (.baseAddr : HolLoopExp 8) == 0 &&
  loopExpSizeHOL (width := 8) f (.topAddr : HolLoopExp 8) == 0

#guard probeGuard

def runChecks : IO Bool := do
  if probeGuard then
    IO.println "PASS generated loopLang exp_size matches real loopLangTheory probe"
    pure true
  else
    IO.println "FAIL generated loopLang exp_size matches real loopLangTheory probe"
    pure false

end Flapjack.Test.LoopLangGeneratedSizeParity
