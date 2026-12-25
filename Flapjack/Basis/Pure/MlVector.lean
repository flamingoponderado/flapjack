module

public import Flapjack.HolRef
public import Flapjack.Misc.ListEl
public import Flapjack.Misc.List
public import Flapjack.Basis.Pure.MlList.Collate
public import Flapjack.Basis.Pure.MlList.Folds
public import Flapjack.Basis.Pure.MlList.MapIndexed
public import Flapjack.Basis.Pure.MlList.Search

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

The fold, search, predicate and `collate` families at the end of the script
all index the vector through `sub`, so each one names the reviewed `sub`
rendering (directly for the `*_aux` definitions, through the immediately
preceding declaration otherwise) and carries `inherited_from` in the
manifest. Their statements are the HOL ones: the element list is `toList vec`
and the accumulator laws are `MlList`'s `foldliAux`, `foldli`, `collate`,
`holFoldri`, `List.foldl`, `List.foldr`, `holFind`, `List.any` and
`List.all`.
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
    · rw [ite_eq_left hi]
      have hidx : i < (vs.set i x).length := by
        rw [List.length_set]
        exact hi
      rw [holEl_eq_getElem i (vs.set i x) hidx]
      exact List.getElem_set_self _
    · rw [ite_eq_right hi]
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

/-- Original `less_than_length_thm` (`mlvectorScript.sml:112`, `[local]`): a
    list longer than `n` splits at position `n`. No rendering is involved. -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "less_than_length_thm"]
theorem less_than_length {α : Type} (xs : List α) (n : Nat) (h : n < xs.length) :
    ∃ ys z zs, xs = ys ++ z :: zs ∧ ys.length = n := by
  have key : xs = xs.take n ++ xs[n] :: xs.drop (n + 1) := by
    conv =>
      lhs
      rw [← List.take_append_drop n xs]
    rw [List.drop_eq_getElem_cons h]
  refine ⟨xs.take n, xs[n], xs.drop (n + 1), key, ?_⟩
  rw [List.length_take]
  omega

/-- Original `foldli_aux_def` (`mlvectorScript.sml:124`): the indexed fold,
    counting down `len` elements from index `n`. The instance inherits from
    `sub` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "foldli_aux_def"
  (total_function_inhabitants := [α])]
noncomputable def foldliAux {α β : Type} [Nonempty α] (f : Nat → α → β → β) (e : β) :
    HolVector α → Nat → Nat → β
  | _, _, 0 => e
  | vec, n, len + 1 => foldliAux f (f n (sub vec n) e) vec (n + 1) len

/-- Original `foldli_def` (`mlvectorScript.sml:129`): the indexed fold over the
    whole vector. The instance inherits from `foldliAux` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "foldli_def"
  (total_function_inhabitants := [α])]
noncomputable def foldli {α β : Type} [Nonempty α] (f : Nat → α → β → β) (e : β)
    (vec : HolVector α) : β :=
  foldliAux f e vec 0 (length vec)

/-- Original `foldli_aux_thm` (`mlvectorScript.sml:133`, `[local]`): the helper
    is `mllist$foldli_aux` over the remaining elements. The instance inherits
    from `foldliAux` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "foldli_aux_thm"
  (total_function_inhabitants := [α])]
theorem foldliAux_thm {α β : Type} [Nonempty α] (f : Nat → α → β → β) (e : β)
    (vec : HolVector α) (n : Nat) (len : Nat) (h : n + len = length vec) :
    foldliAux f e vec n len = MlList.foldliAux f e n (List.drop n (toList vec)) := by
  cases vec with
  | Vector vs =>
    simp only [length, toList, toListAux_thm, List.drop_zero] at h ⊢
    induction len generalizing n e with
    | zero =>
      rw [Nat.add_zero] at h
      rw [List.drop_eq_nil_of_le (as := vs) (i := n) (by omega)]
      rfl
    | succ len ih =>
      have hlt : n < vs.length := by omega
      rw [foldliAux]
      rw [ih (f n (sub (HolVector.Vector vs) n) e) (n + 1) (by omega)]
      rw [List.drop_eq_getElem_cons (l := vs) (i := n) hlt]
      rw [MlList.foldliAux]
      rw [sub, holEl_eq_getElem n vs hlt]

/-- Original `foldli_thm` (`mlvectorScript.sml:143`): the indexed fold is
    `mllist$foldli` on the element list. The instance inherits from `foldli`
    (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "foldli_thm"
  (total_function_inhabitants := [α])]
theorem foldli_thm {α β : Type} [Nonempty α] (f : Nat → α → β → β) (e : β)
    (vec : HolVector α) : foldli f e vec = MlList.foldli f e (toList vec) := by
  simp only [foldli, MlList.foldli]
  rw [foldliAux_thm f e vec 0 (length vec) (by omega)]
  rw [List.drop_zero]

/-- Original `foldl_aux_def` (`mlvectorScript.sml:149`): the left fold,
    counting down `len` elements from index `n`. The instance inherits from
    `sub` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "foldl_aux_def"
  (total_function_inhabitants := [α])]
noncomputable def foldlAux {α β : Type} [Nonempty α] (f : β → α → β) (e : β) :
    HolVector α → Nat → Nat → β
  | _, _, 0 => e
  | vec, n, len + 1 => foldlAux f (f e (sub vec n)) vec (n + 1) len

/-- Original `foldl_def` (`mlvectorScript.sml:154`): the left fold over the
    whole vector. The instance inherits from `foldlAux` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "foldl_def"
  (total_function_inhabitants := [α])]
noncomputable def foldl {α β : Type} [Nonempty α] (f : β → α → β) (e : β)
    (vec : HolVector α) : β :=
  foldlAux f e vec 0 (length vec)

/-- Original `foldl_aux_thm` (`mlvectorScript.sml:158`, `[local]`): the helper
    is HOL's `FOLDL` over the remaining elements. The instance inherits from
    `foldlAux` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "foldl_aux_thm"
  (total_function_inhabitants := [α])]
theorem foldlAux_thm {α β : Type} [Nonempty α] (f : β → α → β) (e : β)
    (vec : HolVector α) (x : Nat) (len : Nat) (h : x + len = length vec) :
    foldlAux f e vec x len = List.foldl f e (List.drop x (toList vec)) := by
  cases vec with
  | Vector vs =>
    simp only [length, toList, toListAux_thm, List.drop_zero] at h ⊢
    induction len generalizing x e with
    | zero =>
      rw [Nat.add_zero] at h
      rw [List.drop_eq_nil_of_le (as := vs) (i := x) (by omega)]
      rfl
    | succ len ih =>
      have hlt : x < vs.length := by omega
      rw [foldlAux]
      rw [ih (f e (sub (HolVector.Vector vs) x)) (x + 1) (by omega)]
      rw [List.drop_eq_getElem_cons (l := vs) (i := x) hlt]
      rw [sub, holEl_eq_getElem x vs hlt]
      rw [List.foldl_cons]

/-- Original `foldl_thm` (`mlvectorScript.sml:174`): the left fold is HOL's
    `FOLDL` on the element list. The instance inherits from `foldl`
    (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "foldl_thm"
  (total_function_inhabitants := [α])]
theorem foldl_thm {α β : Type} [Nonempty α] (f : β → α → β) (e : β)
    (vec : HolVector α) : foldl f e vec = List.foldl f e (toList vec) := by
  simp only [foldl]
  rw [foldlAux_thm f e vec 0 (length vec) (by omega)]
  rw [List.drop_zero]

/-- Original `foldri_aux_def` (`mlvectorScript.sml:182`): the indexed right
    fold, counting down `len` elements from the end. The instance inherits
    from `sub` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "foldri_aux_def"
  (total_function_inhabitants := [α])]
noncomputable def foldriAux {α β : Type} [Nonempty α] (f : Nat → α → β → β) (e : β) :
    HolVector α → Nat → β
  | _, 0 => e
  | vec, len + 1 => foldriAux f (f len (sub vec len) e) vec len

/-- Original `foldri_def` (`mlvectorScript.sml:187`): the indexed right fold
    over the whole vector. The instance inherits from `foldriAux`
    (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "foldri_def"
  (total_function_inhabitants := [α])]
noncomputable def foldri {α β : Type} [Nonempty α] (f : Nat → α → β → β) (e : β)
    (vec : HolVector α) : β :=
  foldriAux f e vec (length vec)

/-- Original `foldri_aux_thm` (`mlvectorScript.sml:192`, `[local]`): the helper
    is HOL's `FOLDRi` over the first `len` elements. The instance inherits
    from `foldriAux` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "foldri_aux_thm"
  (total_function_inhabitants := [α])]
theorem foldriAux_thm {α β : Type} [Nonempty α] (f : Nat → α → β → β) (e : β)
    (vec : HolVector α) (len : Nat) (h : len ≤ length vec) :
    foldriAux f e vec len = MlList.holFoldri f (List.take len (toList vec)) e := by
  cases vec with
  | Vector vs =>
    simp only [length, toList, toListAux_thm, List.drop_zero] at h ⊢
    induction len generalizing e with
    | zero => rfl
    | succ len ih =>
      have hlt : len < vs.length := by omega
      rw [foldriAux]
      rw [ih (f len (sub (HolVector.Vector vs) len) e) (by omega)]
      rw [sub, holEl_eq_getElem len vs hlt]
      rw [List.take_succ_eq_append_getElem hlt, MlList.holFoldri_append]
      rw [List.length_take]
      have hmin : min len vs.length = len := Nat.min_eq_left (by omega)
      rw [hmin]
      rw [MlList.holFoldri]
      rw [MlList.holFoldri]
      simp only [Nat.zero_add]

/-- Original `foldri_thm` (`mlvectorScript.sml:201`): the indexed right fold is
    `FOLDRi` on the element list. The instance inherits from `foldri`
    (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "foldri_thm"
  (total_function_inhabitants := [α])]
theorem foldri_thm {α β : Type} [Nonempty α] (f : Nat → α → β → β) (e : β)
    (vec : HolVector α) : foldri f e vec = MlList.holFoldri f (toList vec) e := by
  simp only [foldri]
  rw [foldriAux_thm f e vec (length vec) (by omega)]
  rw [← length_toList, List.take_length]

/-- Original `foldr_aux_def` (`mlvectorScript.sml:210`): the right fold,
    counting down `len` elements from the end. The instance inherits from
    `sub` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "foldr_aux_def"
  (total_function_inhabitants := [α])]
noncomputable def foldrAux {α β : Type} [Nonempty α] (f : α → β → β) (e : β) :
    HolVector α → Nat → β
  | _, 0 => e
  | vec, len + 1 => foldrAux f (f (sub vec len) e) vec len

/-- Original `foldr_def` (`mlvectorScript.sml:215`): the right fold over the
    whole vector. The instance inherits from `foldrAux` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "foldr_def"
  (total_function_inhabitants := [α])]
noncomputable def foldr {α β : Type} [Nonempty α] (f : α → β → β) (e : β)
    (vec : HolVector α) : β :=
  foldrAux f e vec (length vec)

/-- Original `foldr_aux_thm` (`mlvectorScript.sml:219`, `[local]`): the helper
    is HOL's `FOLDR` over the first `len` elements. The instance inherits from
    `foldrAux` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "foldr_aux_thm"
  (total_function_inhabitants := [α])]
theorem foldrAux_thm {α β : Type} [Nonempty α] (f : α → β → β) (e : β)
    (vec : HolVector α) (len : Nat) (h : len ≤ length vec) :
    foldrAux f e vec len = List.foldr f e (List.take len (toList vec)) := by
  cases vec with
  | Vector vs =>
    simp only [length, toList, toListAux_thm, List.drop_zero] at h ⊢
    induction len generalizing e with
    | zero => rfl
    | succ len ih =>
      have hlt : len < vs.length := by omega
      rw [foldrAux]
      rw [ih (f (sub (HolVector.Vector vs) len) e) (by omega)]
      rw [sub, holEl_eq_getElem len vs hlt]
      rw [List.take_succ_eq_append_getElem hlt, List.foldr_append]
      simp

/-- Original `foldr_thm` (`mlvectorScript.sml:228`): the right fold is HOL's
    `FOLDR` on the element list. The instance inherits from `foldr`
    (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "foldr_thm"
  (total_function_inhabitants := [α])]
theorem foldr_thm {α β : Type} [Nonempty α] (f : α → β → β) (e : β)
    (vec : HolVector α) : foldr f e vec = List.foldr f e (toList vec) := by
  simp only [foldr]
  rw [foldrAux_thm f e vec (length vec) (by omega)]
  rw [← length_toList, List.take_length]

/-- Original `findi_aux_def` (`mlvectorScript.sml:236`): the first index whose
    element satisfies the predicate, paired with that element. The instance
    inherits from `sub` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "findi_aux_def"
  (total_function_inhabitants := [α])]
noncomputable def findiAux {α : Type} [Nonempty α] (f : Nat → α → Bool) (vec : HolVector α) :
    Nat → Nat → Option (Nat × α)
  | _, 0 => none
  | n, len + 1 =>
      if f n (sub vec n) then some (n, sub vec n) else findiAux f vec (n + 1) len

/-- Original `findi_def` (`mlvectorScript.sml:244`): the indexed search over the
    whole vector. The instance inherits from `findiAux` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "findi_def"
  (total_function_inhabitants := [α])]
noncomputable def findi {α : Type} [Nonempty α] (f : Nat → α → Bool) (vec : HolVector α) :
    Option (Nat × α) :=
  findiAux f vec 0 (length vec)

/-- Original `find_aux_def` (`mlvectorScript.sml:250`): the first element
    satisfying the predicate. The instance inherits from `sub`
    (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "find_aux_def"
  (total_function_inhabitants := [α])]
noncomputable def findAux {α : Type} [Nonempty α] (f : α → Bool) (vec : HolVector α) :
    Nat → Nat → Option α
  | _, 0 => none
  | n, len + 1 =>
      if f (sub vec n) then some (sub vec n) else findAux f vec (n + 1) len

/-- Original `find_def` (`mlvectorScript.sml:258`): the search over the whole
    vector. The instance inherits from `findAux` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "find_def"
  (total_function_inhabitants := [α])]
noncomputable def find {α : Type} [Nonempty α] (f : α → Bool) (vec : HolVector α) : Option α :=
  findAux f vec 0 (length vec)

/-- Original `find_aux_thm` (`mlvectorScript.sml:262`, `[local]`): the helper is
    HOL's `FIND` over the remaining elements. The instance inherits from
    `findAux` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "find_aux_thm"
  (total_function_inhabitants := [α])]
theorem findAux_thm {α : Type} [Nonempty α] (f : α → Bool) (vec : HolVector α)
    (n : Nat) (len : Nat) (h : n + len = length vec) :
    findAux f vec n len = MlList.holFind f (List.drop n (toList vec)) := by
  cases vec with
  | Vector vs =>
    simp only [length, toList, toListAux_thm, List.drop_zero] at h ⊢
    induction len generalizing n with
    | zero =>
      rw [Nat.add_zero] at h
      rw [List.drop_eq_nil_of_le (as := vs) (i := n) (by omega)]
      rfl
    | succ len ih =>
      have hlt : n < vs.length := by omega
      rw [findAux]
      rw [sub, holEl_eq_getElem n vs hlt]
      rw [List.drop_eq_getElem_cons (l := vs) (i := n) hlt]
      rw [(MlList.holFind_cons f).2 vs[n] (vs.drop (n + 1))]
      by_cases hp : f vs[n]
      · rw [ite_eq_left hp, ite_eq_left hp]
      · rw [ite_eq_right hp, ite_eq_right hp]
        exact ih (n + 1) (by omega)

/-- Original `find_thm` (`mlvectorScript.sml:272`): the search is HOL's `FIND`
    on the element list. The instance inherits from `find` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "find_thm"
  (total_function_inhabitants := [α])]
theorem find_thm {α : Type} [Nonempty α] (f : α → Bool) (vec : HolVector α) :
    find f vec = MlList.holFind f (toList vec) := by
  simp only [find]
  rw [findAux_thm f vec 0 (length vec) (by omega)]
  rw [List.drop_zero]

/-- Original `exists_aux_def` (`mlvectorScript.sml:280`): whether some element
    satisfies the predicate. The instance inherits from `sub`
    (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "exists_aux_def"
  (total_function_inhabitants := [α])]
noncomputable def existsAux {α : Type} [Nonempty α] (f : α → Bool) (vec : HolVector α) :
    Nat → Nat → Bool
  | _, 0 => false
  | n, len + 1 => if f (sub vec n) then true else existsAux f vec (n + 1) len

/-- Original `exists_def` (`mlvectorScript.sml:288`): the predicate over the
    whole vector. The instance inherits from `existsAux` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "exists_def"
  (total_function_inhabitants := [α])]
noncomputable def «exists» {α : Type} [Nonempty α] (f : α → Bool) (vec : HolVector α) :
    Bool :=
  existsAux f vec 0 (length vec)

/-- Original `exists_aux_thm` (`mlvectorScript.sml:292`, `[local]`): the helper
    is HOL's `EXISTS` over the remaining elements. The instance inherits from
    `existsAux` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "exists_aux_thm"
  (total_function_inhabitants := [α])]
theorem existsAux_thm {α : Type} [Nonempty α] (f : α → Bool) (vec : HolVector α)
    (n : Nat) (len : Nat) (h : n + len = length vec) :
    existsAux f vec n len = (List.drop n (toList vec)).any f := by
  cases vec with
  | Vector vs =>
    simp only [length, toList, toListAux_thm, List.drop_zero] at h ⊢
    induction len generalizing n with
    | zero =>
      rw [Nat.add_zero] at h
      rw [List.drop_eq_nil_of_le (as := vs) (i := n) (by omega)]
      rfl
    | succ len ih =>
      have hlt : n < vs.length := by omega
      rw [existsAux]
      rw [sub, holEl_eq_getElem n vs hlt]
      rw [List.drop_eq_getElem_cons (l := vs) (i := n) hlt, List.any_cons]
      cases hf : f vs[n]
      · simp
        exact ih (n + 1) (by omega)
      · simp

/-- Original `exists_thm` (`mlvectorScript.sml:302`): the predicate is HOL's
    `EXISTS` on the element list. The instance inherits from `exists`
    (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "exists_thm"
  (total_function_inhabitants := [α])]
theorem exists_thm {α : Type} [Nonempty α] (f : α → Bool) (vec : HolVector α) :
    «exists» f vec = (toList vec).any f := by
  simp only [«exists»]
  rw [existsAux_thm f vec 0 (length vec) (by omega)]
  rw [List.drop_zero]

/-- Original `all_aux_def` (`mlvectorScript.sml:309`): whether every element
    satisfies the predicate. The instance inherits from `sub`
    (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "all_aux_def"
  (total_function_inhabitants := [α])]
noncomputable def allAux {α : Type} [Nonempty α] (f : α → Bool) (vec : HolVector α) :
    Nat → Nat → Bool
  | _, 0 => true
  | n, len + 1 => if f (sub vec n) then allAux f vec (n + 1) len else false

/-- Original `all_def` (`mlvectorScript.sml:317`): the predicate over the whole
    vector. The instance inherits from `allAux` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "all_def"
  (total_function_inhabitants := [α])]
noncomputable def all {α : Type} [Nonempty α] (f : α → Bool) (vec : HolVector α) : Bool :=
  allAux f vec 0 (length vec)

/-- Original `all_aux_thm` (`mlvectorScript.sml:320`, `[local]`): the helper is
    HOL's `EVERY` over the remaining elements. The instance inherits from
    `allAux` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "all_aux_thm"
  (total_function_inhabitants := [α])]
theorem allAux_thm {α : Type} [Nonempty α] (f : α → Bool) (vec : HolVector α)
    (n : Nat) (len : Nat) (h : n + len = length vec) :
    allAux f vec n len = (List.drop n (toList vec)).all f := by
  cases vec with
  | Vector vs =>
    simp only [length, toList, toListAux_thm, List.drop_zero] at h ⊢
    induction len generalizing n with
    | zero =>
      rw [Nat.add_zero] at h
      rw [List.drop_eq_nil_of_le (as := vs) (i := n) (by omega)]
      rfl
    | succ len ih =>
      have hlt : n < vs.length := by omega
      rw [allAux]
      rw [sub, holEl_eq_getElem n vs hlt]
      rw [List.drop_eq_getElem_cons (l := vs) (i := n) hlt, List.all_cons]
      cases hf : f vs[n]
      · simp
      · simp
        exact ih (n + 1) (by omega)

/-- Original `all_thm` (`mlvectorScript.sml:330`): the predicate is HOL's
    `EVERY` on the element list. The instance inherits from `all`
    (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "all_thm"
  (total_function_inhabitants := [α])]
theorem all_thm {α : Type} [Nonempty α] (f : α → Bool) (vec : HolVector α) :
    all f vec = (toList vec).all f := by
  simp only [all]
  rw [allAux_thm f vec 0 (length vec) (by omega)]
  rw [List.drop_zero]

/-- Original `collate_aux_def` (`mlvectorScript.sml:336`): compare `len` pairs of
    elements, carrying the result so far in `ord`. Both instances inherit from
    `sub` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "collate_aux_def"
  (total_function_inhabitants := [α, β])]
noncomputable def collateAux {α β : Type} [Nonempty α] [Nonempty β]
    (f : α → β → Ordering) (vec1 : HolVector α) (vec2 : HolVector β) :
    Nat → Ordering → Nat → Ordering
  | _, ord, 0 => ord
  | n, ord, len + 1 =>
      if f (sub vec1 n) (sub vec2 n) = Ordering.eq then
        collateAux f vec1 vec2 (n + 1) ord len
      else f (sub vec1 n) (sub vec2 n)

/-- Original `collate_def` (`mlvectorScript.sml:344`): lexicographic comparison
    of two vectors, which compares the shorter prefix and then orders by
    length. Both instances inherit from `collateAux` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "collate_def"
  (total_function_inhabitants := [α, β])]
noncomputable def collate {α β : Type} [Nonempty α] [Nonempty β]
    (f : α → β → Ordering) (vec1 : HolVector α) (vec2 : HolVector β) : Ordering :=
  if length vec1 < length vec2 then
    collateAux f vec1 vec2 0 Ordering.lt (length vec1)
  else if length vec2 < length vec1 then
    collateAux f vec1 vec2 0 Ordering.gt (length vec2)
  else collateAux f vec1 vec2 0 Ordering.eq (length vec2)

/-- Original `collate_aux_less_thm` (`mlvectorScript.sml:353`, `[local]`): with
    the first vector shorter, the helper is `mllist$collate` on the remaining
    elements. Both instances inherit from `collateAux` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "collate_aux_less_thm"
  (total_function_inhabitants := [α, β])]
theorem collateAux_less_thm {α β : Type} [Nonempty α] [Nonempty β]
    (f : α → β → Ordering) (vec1 : HolVector α) (vec2 : HolVector β)
    (n : Nat) (len : Nat) (h : n + len = length vec1 ∧ length vec1 < length vec2) :
    collateAux f vec1 vec2 n Ordering.lt len
      = MlList.collate f (List.drop n (toList vec1)) (List.drop n (toList vec2)) := by
  cases vec1 with
  | Vector vs1 =>
    cases vec2 with
    | Vector vs2 =>
      simp only [length, toList, toListAux_thm, List.drop_zero] at h ⊢
      induction len generalizing n with
      | zero =>
        rw [Nat.add_zero] at h
        rw [collateAux]
        rw [List.drop_eq_nil_of_le (as := vs1) (i := n) (by omega)]
        rw [List.drop_eq_getElem_cons (l := vs2) (i := n) (by omega)]
        rw [MlList.collate]
      | succ len ih =>
        have hlt1 : n < vs1.length := by omega
        have hlt2 : n < vs2.length := by omega
        rw [collateAux]
        rw [sub, holEl_eq_getElem n vs1 hlt1]
        rw [sub, holEl_eq_getElem n vs2 hlt2]
        rw [List.drop_eq_getElem_cons (l := vs1) (i := n) hlt1]
        rw [List.drop_eq_getElem_cons (l := vs2) (i := n) hlt2]
        rw [MlList.collate]
        by_cases hp : f vs1[n] vs2[n] = Ordering.eq
        · rw [ite_eq_left hp, ite_eq_left hp]
          exact ih (n + 1) ⟨by omega, by omega⟩
        · rw [ite_eq_right hp, ite_eq_right hp]

/-- Original `collate_aux_equal_thm` (`mlvectorScript.sml:364`, `[local]`): with
    equal lengths, the helper is `mllist$collate` on the remaining elements.
    Both instances inherit from `collateAux` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "collate_aux_equal_thm"
  (total_function_inhabitants := [α, β])]
theorem collateAux_equal_thm {α β : Type} [Nonempty α] [Nonempty β]
    (f : α → β → Ordering) (vec1 : HolVector α) (vec2 : HolVector β)
    (n : Nat) (len : Nat) (h : n + len = length vec2 ∧ length vec1 = length vec2) :
    collateAux f vec1 vec2 n Ordering.eq len
      = MlList.collate f (List.drop n (toList vec1)) (List.drop n (toList vec2)) := by
  cases vec1 with
  | Vector vs1 =>
    cases vec2 with
    | Vector vs2 =>
      simp only [length, toList, toListAux_thm, List.drop_zero] at h ⊢
      induction len generalizing n with
      | zero =>
        rw [Nat.add_zero] at h
        rw [collateAux]
        rw [List.drop_eq_nil_of_le (as := vs1) (i := n) (by omega)]
        rw [List.drop_eq_nil_of_le (as := vs2) (i := n) (by omega)]
        rw [MlList.collate]
      | succ len ih =>
        have hlt1 : n < vs1.length := by omega
        have hlt2 : n < vs2.length := by omega
        rw [collateAux]
        rw [sub, holEl_eq_getElem n vs1 hlt1]
        rw [sub, holEl_eq_getElem n vs2 hlt2]
        rw [List.drop_eq_getElem_cons (l := vs1) (i := n) hlt1]
        rw [List.drop_eq_getElem_cons (l := vs2) (i := n) hlt2]
        rw [MlList.collate]
        by_cases hp : f vs1[n] vs2[n] = Ordering.eq
        · rw [ite_eq_left hp, ite_eq_left hp]
          exact ih (n + 1) ⟨by omega, by omega⟩
        · rw [ite_eq_right hp, ite_eq_right hp]

/-- Original `collate_aux_greater_thm` (`mlvectorScript.sml:377`, `[local]`):
    with the second vector shorter, the helper is `mllist$collate` on the
    remaining elements. Both instances inherit from `collateAux`
    (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "collate_aux_greater_thm"
  (total_function_inhabitants := [α, β])]
theorem collateAux_greater_thm {α β : Type} [Nonempty α] [Nonempty β]
    (f : α → β → Ordering) (vec1 : HolVector α) (vec2 : HolVector β)
    (n : Nat) (len : Nat) (h : n + len = length vec2 ∧ length vec2 < length vec1) :
    collateAux f vec1 vec2 n Ordering.gt len
      = MlList.collate f (List.drop n (toList vec1)) (List.drop n (toList vec2)) := by
  cases vec1 with
  | Vector vs1 =>
    cases vec2 with
    | Vector vs2 =>
      simp only [length, toList, toListAux_thm, List.drop_zero] at h ⊢
      induction len generalizing n with
      | zero =>
        rw [Nat.add_zero] at h
        rw [collateAux]
        rw [List.drop_eq_getElem_cons (l := vs1) (i := n) (by omega)]
        rw [List.drop_eq_nil_of_le (as := vs2) (i := n) (by omega)]
        rw [MlList.collate]
      | succ len ih =>
        have hlt1 : n < vs1.length := by omega
        have hlt2 : n < vs2.length := by omega
        rw [collateAux]
        rw [sub, holEl_eq_getElem n vs1 hlt1]
        rw [sub, holEl_eq_getElem n vs2 hlt2]
        rw [List.drop_eq_getElem_cons (l := vs1) (i := n) hlt1]
        rw [List.drop_eq_getElem_cons (l := vs2) (i := n) hlt2]
        rw [MlList.collate]
        by_cases hp : f vs1[n] vs2[n] = Ordering.eq
        · rw [ite_eq_left hp, ite_eq_left hp]
          exact ih (n + 1) ⟨by omega, by omega⟩
        · rw [ite_eq_right hp, ite_eq_right hp]

/-- Original `collate_thm` (`mlvectorScript.sml:388`): `collate` is
    `mllist$collate` on the element lists. Both instances inherit from
    `collate` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlvectorScript.sml" "collate_thm"
  (total_function_inhabitants := [α, β])]
theorem collate_thm {α β : Type} [Nonempty α] [Nonempty β]
    (f : α → β → Ordering) (vec1 : HolVector α) (vec2 : HolVector β) :
    collate f vec1 vec2 = MlList.collate f (toList vec1) (toList vec2) := by
  simp only [collate]
  by_cases hlt : length vec1 < length vec2
  · rw [ite_eq_left hlt]
    rw [collateAux_less_thm f vec1 vec2 0 (length vec1) ⟨by omega, hlt⟩]
    rw [List.drop_zero, List.drop_zero]
  · rw [ite_eq_right hlt]
    by_cases hgt : length vec2 < length vec1
    · rw [ite_eq_left hgt]
      rw [collateAux_greater_thm f vec1 vec2 0 (length vec2) ⟨by omega, hgt⟩]
      rw [List.drop_zero, List.drop_zero]
    · rw [ite_eq_right hgt]
      rw [collateAux_equal_thm f vec1 vec2 0 (length vec2) ⟨by omega, by omega⟩]
      rw [List.drop_zero, List.drop_zero]

end Flapjack.Basis.Pure.MlVector
