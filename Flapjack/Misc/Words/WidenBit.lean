module

public import Flapjack.HolRef
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-!
# HOL misc `NOT_w2w_bit`

`cakeml/misc/miscScript.sml:4345` (a `[local]` theorem) states that widening a
`word8` to a wider word leaves every bit from index 8 upwards clear:

```
Theorem NOT_w2w_bit[local]:
  8 <= i /\ i < dimindex (:'b) ==> ~((w2w:word8->'b word) w ' i)
```

HOL's `w2w` is zero-extension, rendered here as `BitVec.setWidth width` — the
same widening that `BitVec.getLsbD_setWidth` describes, and the rendering used
throughout Flapjack for widening `w2w` (`w2w` only has local notations inside
`PanSem`, so there is no generic tagged constant to reuse). HOL's `w ' i` is
bit `i` of `w` as a `bool`, rendered as `BitVec.getLsbD`, which is total and
returns `false` past the word's width exactly as HOL does.

The dimension `'b` becomes an explicit `(width : Nat)` with `[NeZero width]`,
HOL's `dimindex (:'b) >= 1`.
-/

namespace Flapjack

/-- Original `NOT_w2w_bit`: widening a byte to a wider word clears every bit
    from index 8 upwards. HOL proves it by `rpt strip_tac \\ rfs [w2w] \\
    decide_tac`; the Lean proof shows that the widened word's value is still
    below `2 ^ i`, so bit `i` is clear. -/
@[hol "cakeml/misc/miscScript.sml" "NOT_w2w_bit" (words_as_type_indexed_bitvec)]
theorem holNot_w2w_bit (width : Nat) [NeZero width] (w : BitVec 8) (i : Nat)
    (h : 8 ≤ i ∧ i < width) :
    (BitVec.setWidth width w : BitVec width).getLsbD i = false := by
  obtain ⟨h1, h2⟩ := h
  rw [BitVec.getLsbD_setWidth]
  have hi : decide (i < width) = true := by simp [h2]
  rw [hi]
  simp only [Bool.true_and]
  have hlt : w.toNat < 2 ^ i := by
    have hp : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) h1
    omega
  have hbit : w.toNat.testBit i = false := Nat.testBit_eq_false_of_lt hlt
  simp only [BitVec.getLsbD]
  simp [hbit]

end Flapjack
