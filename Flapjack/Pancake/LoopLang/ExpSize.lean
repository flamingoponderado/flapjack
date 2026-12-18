module

public import Flapjack.Pancake.LoopLang
public import Flapjack.Pancake.PanLang.Exp

@[expose] public section

/-!
# HOL's generated `loopLang` expression sizes

HOL's `Datatype` command generates `exp_size`/`exp1_size` for the `loopLang`
`exp` datatype (`cakeml/pancake/loopLangScript.sml:44-52`):

```
exp = Const ('a word) | Var num | Lookup (5 word) | Load exp |
      Op binop (exp list) | Shift shift exp exp | BaseAddr | TopAddr
```

They are produced by HOL's datatype package, not written as source
declarations, so they have no textual HOL name for `scripts/check-hol-refs.py`
and these transcriptions cannot carry an `@[hol]` tag (the same convention as
the panLang, crepLang and wordLang generated sizes).  The tagged
`MEM_IMP_exp_size` (`loopLangScript.sml:64-70`) is stated over them.  The
equations below are printed from the real CakeML `loopLangTheory` by
`scripts/hol-probes/loop_lang_size_probeScript.sml` and pinned in
`scripts/hol-probes/loop_lang_size_probe.out`:

```
exp_size f (Const a) = 1 + w2n a        exp_size f (Var a) = 1 + a
exp_size f (Lookup a) = 1 + w2n a       exp_size f (Load a) = 1 + exp_size f a
exp_size f (Op a0 a1) = 1 + (binop_size a0 + exp1_size f a1)
exp_size f (Shift a0 a1 a2) = 1 + (shift_size a0 + (exp_size f a1 + exp_size f a2))
exp_size f BaseAddr = 0                 exp_size f TopAddr = 0
exp1_size f [] = 0     exp1_size f (a0::a1) = 1 + (exp_size f a0 + exp1_size f a1)
```

`binop_size` and `shift_size` are the constant `0` (every constructor of the
`asm` `binop` and `ast` `shift` enumerations is nullary) and are reused from
`Flapjack/Pancake/PanLang/Exp.lean`, where the same `BinOp` and `Shift`
carriers are already transcribed.  The parameter `f : 'a -> num` is unused by
every clause (words are sized by `w2n`) and is kept for HOL's exact shape.
-/

namespace Flapjack

open Flapjack.Pancake.PanLang (binopSizeHOL shiftSizeHOL)

mutual
  /-- HOL's generated `exp_size` over the exact `HolLoopExp` carrier; the word
      payloads `Const`/`Lookup` are sized by `w2n` (`BitVec.toNat`) and the
      unused size-function parameter `f` is kept. -/
  def loopExpSizeHOL {width : Nat} [NeZero width] {α : Type} (f : α → Nat) :
      HolLoopExp width → Nat
    | .const value => 1 + value.toNat
    | .var name => 1 + name
    | .lookup address => 1 + address.toNat
    | .load address => 1 + loopExpSizeHOL f address
    | .op operator args => 1 + (binopSizeHOL operator + loopExp1SizeHOL f args)
    | .shift operator left right =>
        1 + (shiftSizeHOL operator
          + (loopExpSizeHOL f left + loopExpSizeHOL f right))
    | .baseAddr => 0
    | .topAddr => 0

  /-- HOL's generated `exp1_size`, the size of the `exp list` argument of
      `Op`. -/
  def loopExp1SizeHOL {width : Nat} [NeZero width] {α : Type} (f : α → Nat) :
      List (HolLoopExp width) → Nat
    | [] => 0
    | x :: xs => 1 + (loopExpSizeHOL f x + loopExp1SizeHOL f xs)
end

/-- HOL `MEM_IMP_exp_size` (`cakeml/pancake/loopLangScript.sml:64-70`):
`!xs a. MEM a xs ==> (exp_size l a < exp1_size l xs)`, over the exact
`HolLoopExp` carrier and the transcribed generated size functions above.  HOL's
explicitly quantified `xs`/`a` come first and the free size-function variable
`l` after them, as in the typed capture
`MEM_IMP_exp_size_typed` (`scripts/hol-probes/loop_lang_mem_size_typed_probe.out`);
`l` is HOL's unused size-function parameter, here `BitVec width -> Nat`. -/
@[hol "cakeml/pancake/loopLangScript.sml" "MEM_IMP_exp_size"
  (words_as_type_indexed_bitvec)]
theorem loopMemImpExpSizeHOL {width : Nat} [NeZero width]
    (xs : List (HolLoopExp width)) (a : HolLoopExp width)
    (l : BitVec width → Nat) (mem : a ∈ xs) :
    loopExpSizeHOL l a < loopExp1SizeHOL l xs := by
  induction xs with
  | nil => exact absurd mem (by simp)
  | cons head tail ih =>
    simp only [List.mem_cons] at mem
    simp only [loopExp1SizeHOL]
    rcases mem with rfl | hmem
    · omega
    · have := ih hmem
      omega

end Flapjack
