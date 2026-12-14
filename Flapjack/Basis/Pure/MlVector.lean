module

public import Flapjack.HolRef
public import Flapjack.Misc.ListEl
public import Flapjack.Misc.List
public import Flapjack.Basis.Pure.MlList.MapIndexed

@[expose] public section

/-!
# `mlvector`: pure functions for the `Vector` basis module

Counterpart of `cakeml/basis/pure/mlvectorScript.sml`. HOL's `vector` is the
one-constructor datatype `Datatype: vector = Vector ('a list)` declared in
`HOL/examples/formal-languages/regular/regexp_compilerScript.sml:100`; the Lean
carrier `HolVector` keeps that shape. The datatype itself is untagged because
the probe tree does not build `regexp_compilerTheory`, so no typed capture is
registered for it.

HOL's total `EL` (and therefore `sub`) returns an unspecified value out of
range, so every declaration here takes a `Nonempty` instance on the element
type. `sub` and `EL_toList` name `holEl` directly; every other declaration
records the reviewed transitive rendering instead: `toListAux` inherits from
`sub`, `toList` from `toListAux`, and the remaining ones from `toList` or
`sub`, exactly as the `dref`/`mlmap delete` family does. Those rows carry
`"inherited_from"` in the manifest, and their statements and proofs are
otherwise HOL's.
-/

namespace Flapjack.Basis.Pure.MlVector

/-- HOL's `vector` datatype: a single constructor wrapping a list. -/
inductive HolVector (α : Type) where
  | Vector : List α → HolVector α

/-- Original `fromList_def` (`regexp_compilerScript.sml:103`): wrap a list.
    Untagged: the HOL source theory is not built in the probe tree, so there is
    no typed capture for this name. -/
def fromList {α : Type} (l : List α) : HolVector α := .Vector l

/-- Original `sub_def` (`mlvectorScript.sml:20`, from
    `regexp_compilerScript.sml:106`): index a vector. HOL's total `EL` is the
    reviewed `holEl`, hence the inhabitancy instance on the element type. -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "sub_def"
  (total_function_inhabitants := [α])]
noncomputable def sub {α : Type} [Nonempty α] (vec : HolVector α) (n : Nat) : α :=
  match vec with
  | .Vector l => holEl n l

/-- Original `length_def` (`mlvectorScript.sml:22`, from
    `regexp_compilerScript.sml:109`): the number of elements. -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "length_def"]
def length {α : Type} (vec : HolVector α) : Nat :=
  match vec with
  | .Vector l => l.length

/-- Original `tabulate_def` (`mlvectorScript.sml:26`): build a vector from a
    generating function. HOL's `GENLIST` is the reviewed `genlist`. -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "tabulate_def"]
def tabulate {α : Type} (n : Nat) (f : Nat → α) : HolVector α :=
  .Vector (genlist f n)

/-- Original `toList_aux_def` (`mlvectorScript.sml:30`): collect the elements
    from index `n` upwards. HOL's termination measure `length vec - n` is the
    Lean `termination_by` below. The instance renders HOL's total `EL` through
    the tagged `sub` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "toList_aux_def"
  (total_function_inhabitants := [α])]
noncomputable def toListAux {α : Type} [Nonempty α] : HolVector α → Nat → List α
  | vec, n => if length vec ≤ n then [] else sub vec n :: toListAux vec (n + 1)
termination_by vec n => length vec - n
decreasing_by
  simp_wf
  omega

/-- Original `toList_def` (`mlvectorScript.sml:36`): the elements in order.
    The instance inherits from `toListAux` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "toList_def"
  (total_function_inhabitants := [α])]
noncomputable def toList {α : Type} [Nonempty α] (vec : HolVector α) : List α :=
  toListAux vec 0

/-- Original `toList_aux_thm` (`mlvectorScript.sml:38`, `[local]`): the helper
    is `DROP n` on the wrapped list. The instance inherits from `toListAux`
    (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "toList_aux_thm"
  (total_function_inhabitants := [α])]
theorem toListAux_thm {α : Type} [Nonempty α] (vec : HolVector α) (n : Nat) :
    toListAux vec n = match vec with
      | .Vector vs => vs.drop n := by
  cases vec with
  | Vector vs =>
    simp only
    have key : ∀ k n, vs.length - n = k →
        toListAux (HolVector.Vector vs) n = vs.drop n := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro n hk
        rw [toListAux]
        split
        · rename_i hle
          simp only [length] at hle
          simp only [List.drop_eq_nil_of_le hle]
        · rename_i hlt
          simp only [length] at hlt
          have hlt' : n < vs.length := by omega
          have hsub : sub (HolVector.Vector vs) n = vs[n]'hlt' := by
            simp only [sub]
            exact holEl_eq_getElem n vs hlt'
          rw [hsub, ih (vs.length - (n + 1)) (by omega) (n + 1) rfl]
          rw [List.drop_eq_getElem_cons hlt']
    exact key (vs.length - n) n rfl

/-- Original `toList_thm` (`mlvectorScript.sml:49`): unwrapping recovers the
    original list. The instance inherits from `toList` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "toList_thm"
  (total_function_inhabitants := [α])]
theorem toList_thm {α : Type} [Nonempty α] (ls : List α) :
    toList (HolVector.Vector ls) = ls := by
  simp only [toList]
  rw [toListAux_thm]
  simp

/-- Original `length_toList` (`mlvectorScript.sml:60`): the element list has
    the vector's length. The instance inherits from `toList`
    (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "length_toList"
  (total_function_inhabitants := [α])]
theorem length_toList {α : Type} [Nonempty α] (vec : HolVector α) :
    (toList vec).length = length vec := by
  cases vec with
  | Vector vs =>
    simp only [toList, toListAux_thm, length, List.drop_zero]

/-- Original `toList_11` (`mlvectorScript.sml:65`): the element list determines
    the vector. The instance inherits from `toList` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "toList_11"
  (total_function_inhabitants := [α])]
theorem toList_inj {α : Type} [Nonempty α] (l l' : HolVector α) :
    toList l = toList l' ↔ l = l' := by
  cases l with
  | Vector vs =>
    cases l' with
    | Vector vs' =>
      simp only [toList_thm]
      exact ⟨fun h => by rw [h], fun h => by
        cases h
        rfl⟩

/-- Original `EL_toList` (`mlvectorScript.sml:72`): indexing the element list is
    `sub`. -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "EL_toList"
  (total_function_inhabitants := [α])]
theorem elToList {α : Type} [Nonempty α] (l : HolVector α) (n : Nat) :
    holEl n (toList l) = sub l n := by
  cases l with
  | Vector vs =>
    simp only [toList, toListAux_thm, List.drop_zero, sub]

/-- Original `toList_fromList` (`mlvectorScript.sml:77`): `toList` and
    `fromList` are mutually inverse. Both instances inherit from `toList`
    (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "toList_fromList"
  (total_function_inhabitants := [α, β])]
theorem toList_fromList {α β : Type} [Nonempty α] [Nonempty β] (l : List α)
    (v : HolVector β) : toList (fromList l) = l ∧ fromList (toList v) = v := by
  constructor
  · simp only [fromList]
    rw [toList_thm]
  · cases v with
    | Vector vs =>
      simp only [fromList, toList]
      rw [toListAux_thm]
      simp

/-- Original `update_def` (`mlvectorScript.sml:82`): replace one element. HOL's
    `LUPDATE` is `List.set`. The instance inherits from `toList`
    (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "update_def"
  (total_function_inhabitants := [α])]
noncomputable def update {α : Type} [Nonempty α] (vec : HolVector α) (i : Nat) (x : α) :
    HolVector α :=
  .Vector ((toList vec).set i x)

/-- `List.set` past the end leaves the list unchanged. Mathlib has no direct
    lemma for this, so it is proved here for `update_thm`. -/
private theorem set_eq_self_of_length_le {α : Type} (vs : List α) (i : Nat) (x : α)
    (h : vs.length ≤ i) : vs.set i x = vs := by
  induction vs generalizing i with
  | nil => rfl
  | cons y ys ih =>
    cases i with
    | zero => simp at h
    | succ k =>
      simp only [List.set_cons_succ, List.length_cons] at h ⊢
      rw [ih k (by omega)]

/-- Original `update_thm` (`mlvectorScript.sml:88`): indexing the updated vector
    gives the new element in range and the old one otherwise. The instance
    inherits from `sub` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "update_thm"
  (total_function_inhabitants := [α])]
theorem update_thm {α : Type} [Nonempty α] (vec : HolVector α) (i : Nat) (x : α) :
    sub (update vec i x) i = if i < length vec then x else sub vec i := by
  cases vec with
  | Vector vs =>
    have hlen : length (HolVector.Vector vs) = vs.length := rfl
    simp only [update, sub, toList, toListAux_thm, List.drop_zero, hlen]
    by_cases hi : i < vs.length
    · rw [if_pos hi]
      have hidx : i < (vs.set i x).length := by
        rw [List.length_set]
        exact hi
      rw [holEl_eq_getElem i (vs.set i x) hidx]
      exact List.getElem_set_self _
    · rw [if_neg hi]
      rw [set_eq_self_of_length_le vs i x (by omega)]

/-- Original `concat_def` (`mlvectorScript.sml:97`): concatenate the elements of
    a list of vectors. HOL's `FLAT` is `List.flatten`. The instance inherits
    from `toList` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "concat_def"
  (total_function_inhabitants := [α])]
noncomputable def concat {α : Type} [Nonempty α] (l : List (HolVector α)) : HolVector α :=
  .Vector ((l.map toList).flatten)

/-- Original `map_def` (`mlvectorScript.sml:101`): map a function over the
    elements. The instance inherits from `toList` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "map_def"
  (total_function_inhabitants := [β])]
noncomputable def map {α β : Type} [Nonempty β] (vec : HolVector β) (f : β → α) :
    HolVector α :=
  .Vector ((toList vec).map f)

/-- Original `mapi_def` (`mlvectorScript.sml:105`): map an indexed function over
    the elements. HOL's `MAPi` is the reviewed `holMapi`. The instance inherits
    from `toList` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "mapi_def"
  (total_function_inhabitants := [β])]
noncomputable def mapi {α β : Type} [Nonempty β] (vec : HolVector β)
    (f : Nat → β → α) : HolVector α :=
  .Vector (Flapjack.Basis.Pure.MlList.holMapi f (toList vec))

end Flapjack.Basis.Pure.MlVector
