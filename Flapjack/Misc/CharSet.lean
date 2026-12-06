module

public import Flapjack.Basis.Pure.MlString
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

/-!
# Finiteness of the HOL character type

Lean counterparts of the two `HOL/src/string/stringScript.sml` theorems that
establish HOL `char` as a 256-element type:

```
Theorem UNIV_IMAGE_CHR_count_256: UNIV = IMAGE CHR (count 256)
Theorem FINITE_UNIV_char[simp]: FINITE (UNIV:char set)
```

They live in their own module rather than beside the `HolChar` carrier.
`Mathlib.Data.Set.Finite.Basic` brings in a large simp set, and importing it
into `Flapjack/Basis/Pure/MlString.lean` perturbs proofs in unrelated modules
that were written without it: building that way reports "No goals to be solved"
in `Basis/Pure/MlString/Ops.lean` and parse errors across the
`Compiler/Backend/WordToStack/Proofs` cluster. This module is imported last in
`Flapjack.lean`, after every module whose proofs are sensitive to the simp set,
so the extra lemmas are visible only to code that imports `Flapjack` as a whole.
-/

namespace Flapjack.Basis.Pure.MlString

/-- Original `UNIV_IMAGE_CHR_count_256`: every character is `CHR` of a number
    below 256. HOL's `count 256` is `{n | n < 256}`. -/
@[hol "HOL/src/string/stringScript.sml" "UNIV_IMAGE_CHR_count_256"]
theorem holUniv_image_chr_count_256 :
    (Set.univ : Set HolChar) =
      Set.image (fun n : Nat => BitVec.ofNat 8 n) {n : Nat | n < 256} := by
  ext x
  constructor
  · intro _
    exact ⟨x.toNat, x.isLt, BitVec.ofNat_toNat 8 x⟩
  · intro _
    trivial

/-- Original `FINITE_UNIV_char`: the character type has finitely many elements.
    HOL marks it `[simp]`; that is an attribute, not part of the statement. -/
@[hol "HOL/src/string/stringScript.sml" "FINITE_UNIV_char"]
theorem holFinite_univ_char : (Set.univ : Set HolChar).Finite := by
  rw [holUniv_image_chr_count_256]
  exact (Set.finite_lt_nat 256).image _

end Flapjack.Basis.Pure.MlString
