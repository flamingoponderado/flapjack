module

public import Flapjack.Misc.List
public import Flapjack.Misc.ListLookupRel
public import Flapjack.Misc.Relation
public import Flapjack.SemanticPrimitivesHOL
public import Batteries.Data.List.Basic

@[expose] public section

/-! Relation between store entries in the source semantics. -/
namespace Flapjack.SemanticPrimitivesProps
open Flapjack.SemanticPrimitivesHOL

@[hol "cakeml/semantics/proofs/semanticPrimitivesPropsScript.sml" "sv_rel_def"]
def storeValueRel {A B : Type} (relation : A → B → Prop) : StoreValue A → StoreValue B → Prop
  | .refv left, .refv right => relation left right
  | .w8array left, .w8array right => left = right
  | .varray left, .varray right => List.Forall₂ relation left right
  | .thunk mode left, .thunk mode' right => mode = mode' ∧ relation left right
  | _, _ => False

/-- The four related store-entry forms and their shared payload conditions. -/
@[hol "cakeml/semantics/proofs/semanticPrimitivesPropsScript.sml" "sv_rel_cases"]
theorem storeValueRel_cases {A B : Type} (R : A → B → Prop) :
    ∀ (x : StoreValue A) (y : StoreValue B),
      storeValueRel R x y ↔
        (∃ v1 v2, x = .refv v1 ∧ y = .refv v2 ∧ R v1 v2) ∨
        (∃ w, x = .w8array w ∧ y = .w8array w) ∨
        (∃ m v1 v2, x = .thunk m v1 ∧ y = .thunk m v2 ∧ R v1 v2) ∨
        (∃ vs1 vs2, x = .varray vs1 ∧ y = .varray vs2 ∧ List.Forall₂ R vs1 vs2) := by
  intro x y
  cases x <;> cases y <;> simp [storeValueRel, eq_comm, and_assoc]

/-- Pointwise implication lifts through the complete store-value relation. -/
@[hol "cakeml/semantics/proofs/semanticPrimitivesPropsScript.sml" "sv_rel_mono"]
theorem storeValueRel_mono {A B : Type} (P Q : A → B → Prop)
    (monotone : ∀ x y, P x y → Q x y) (x : StoreValue A) (y : StoreValue B)
    (related : storeValueRel P x y) : storeValueRel Q x y := by
  cases x <;> cases y <;> simp_all [storeValueRel]
  case varray.varray _ _ =>
    induction related with
    | nil => exact .nil
    | cons head _ ih => exact .cons (monotone _ _ head) ih

/-- A related store entry can be found at the same index on the target side.
This shared generic helper has no separate HOL original; the source evaluator
`store_lookup` port has the source-specific statement. -/
theorem storeValueRel_lookup {A B : Type} {R : A → B → Prop} {left : List (StoreValue A)}
    {right : List (StoreValue B)} (related : List.Forall₂ (storeValueRel R) left right)
    (index : Nat) (value : StoreValue A) (found : storeLookup index left = some value) :
    ∃ target, storeLookup index right = some target ∧ storeValueRel R value target :=
  Flapjack.forall₂_lookup related index value found

/-- Store assignment makes the same type check on related entries.
HOL performs this type comparison inline. -/
theorem storeValueRel_sameType {A B : Type} {R : A → B → Prop}
    (left old : StoreValue A) (right old' : StoreValue B)
    (entries : storeValueRel R left right) (values : storeValueRel R old old') :
    storeValueSameType left old = storeValueSameType right old' := by
  cases left <;> cases right <;> cases old <;> cases old' <;>
    simp_all [storeValueRel, storeValueSameType]
  case thunk.thunk.thunk.thunk m _ m' _ _ _ _ _ =>
    cases m <;> cases m' <;> simp_all

/-- A successful store assignment has a related successful assignment.
This shared curried helper is used by the HOL-shaped `store_assign` port in
the source evaluator proof. -/
theorem storeAssign_related {A B : Type} {R : A → B → Prop}
    {left : Store A} {right : Store B} {value : StoreValue A} {value' : StoreValue B}
    (stores : List.Forall₂ (storeValueRel R) left right) (index : Nat)
    (values : storeValueRel R value value') {result : Store A}
    (assigned : storeAssign index value left = some result) :
    ∃ result', storeAssign index value' right = some result' ∧
      List.Forall₂ (storeValueRel R) result result' := by
  cases found : storeLookup index left with
  | none =>
    change left[index]? = none at found
    simp [storeAssign, found] at assigned
  | some entry =>
    obtain ⟨entry', found', entries⟩ := storeValueRel_lookup stores index entry found
    change left[index]? = some entry at found
    change right[index]? = some entry' at found'
    have types := storeValueRel_sameType entry value entry' value' entries values
    by_cases valid : storeValueSameType entry value = true
    · have valid' : storeValueSameType entry' value' = true := by rw [← types]; exact valid
      have resultEq : left.set index value = result := by
        simpa [storeAssign, found, valid] using assigned
      refine ⟨right.set index value', ?_, ?_⟩
      · simp [storeAssign, found', valid']
      · rw [← resultEq]
        exact Flapjack.forall₂_set _ _ _ value value' index ⟨values, stores⟩
    · simp [storeAssign, found, valid] at assigned

/-- Inspecting related stores at the same index preserves absence.
HOL proves this lookup fact inline when needed. -/
theorem storeValueRel_lookup_none {A B : Type} {R : A → B → Prop}
    {left : List (StoreValue A)} {right : List (StoreValue B)}
    (related : List.Forall₂ (storeValueRel R) left right) (index : Nat)
    (absent : storeLookup index left = none) : storeLookup index right = none := by
  change left[index]? = none at absent
  change right[index]? = none
  have rel := Flapjack.forall₂_lookupRel related index
  rw [absent] at rel
  cases found : right[index]? <;> simp_all [Flapjack.optionRel]

/-- Two related lists compose their element relation. -/
private theorem forall₂_trans {α : Type} {R : α → α → Prop}
    (trans : ∀ x y z, R x y ∧ R y z → R x z)
    {xs ys zs : List α} (xy : List.Forall₂ R xs ys) (yz : List.Forall₂ R ys zs) :
    List.Forall₂ R xs zs := by
  induction xy generalizing zs with
  | nil =>
    cases yz
    exact .nil
  | cons head _ ih =>
    cases yz with
    | cons head' tail' => exact .cons (trans _ _ _ ⟨head, head'⟩) (ih tail')

/-- A reflexive payload relation makes the store-entry relation reflexive. -/
@[hol "cakeml/semantics/proofs/semanticPrimitivesPropsScript.sml" "sv_rel_refl"]
theorem storeValueRel_refl {A : Type} (R : A → A → Prop) (x : StoreValue A)
    (refl : ∀ y, R y y) : storeValueRel R x x := by
  cases x with
  | refv value => exact refl value
  | w8array bytes => rfl
  | varray values =>
    induction values with
    | nil => exact .nil
    | cons head _ ih => exact .cons (refl head) ih
  | thunk mode value => exact ⟨rfl, refl value⟩

/-- A transitive payload relation makes the store-entry relation transitive. -/
@[hol "cakeml/semantics/proofs/semanticPrimitivesPropsScript.sml" "sv_rel_trans"]
theorem storeValueRel_trans {A : Type} (R : A → A → Prop)
    (trans : ∀ x y z, R x y ∧ R y z → R x z) :
    ∀ x y z : StoreValue A,
      storeValueRel R x y ∧ storeValueRel R y z → storeValueRel R x z := by
  intro x y z related
  obtain ⟨xy, yz⟩ := related
  cases x
  all_goals cases y
  all_goals cases z
  all_goals first
    | exact trans _ _ _ ⟨xy, yz⟩
    | exact forall₂_trans trans xy yz
    | exact ⟨xy.1.trans yz.1, trans _ _ _ ⟨xy.2, yz.2⟩⟩
    | simp_all [storeValueRel]

set_option linter.unusedSimpArgs false in
/-- Original `sv_rel_O`: composition of the element relation lifts to
    composition of the store-entry relation. HOL's `srw_tac` with `sv_rel_cases`,
    `O_DEF` and `LIST_REL_O` collapses every constructor case; Lean splits the
    two entries, eliminates the intermediate entry in each of the sixteen
    constructor pairs, and proves the array case with an explicit `Forall₂`
    induction in each direction (about 12x its 5 lines, disclosed here and in
    the manifest reviewer note). -/
@[hol "cakeml/semantics/proofs/semanticPrimitivesPropsScript.sml" "sv_rel_O"]
theorem storeValueRel_comp {A B C : Type} (R1 : A → B → Prop) (R2 : C → A → Prop) :
    storeValueRel (relComp R1 R2) = relComp (storeValueRel R1) (storeValueRel R2) := by
  funext x y
  simp only [relComp]
  cases x
  all_goals cases y
  all_goals simp [storeValueRel]
  all_goals first
    | (intro z
       cases z
       all_goals simp [storeValueRel])
    | skip
  case refv.refv a b =>
    constructor
    · intro h
      obtain ⟨m, h2, h1⟩ := h
      exact ⟨.refv m, by simp [storeValueRel, h2], by simp [storeValueRel, h1]⟩
    · rintro ⟨z, h2, h1⟩
      cases z with
      | refv m =>
        simp only [storeValueRel] at h2 h1
        exact ⟨m, h2, h1⟩
      | w8array w => simp [storeValueRel] at h2
      | varray vs => simp [storeValueRel] at h2
      | thunk m v => simp [storeValueRel] at h2
  case w8array.w8array u v =>
    constructor
    · intro h
      exact ⟨.w8array u, by simp [storeValueRel, h], by simp [storeValueRel, h]⟩
    · rintro ⟨z, h2, h1⟩
      cases z with
      | refv m => simp [storeValueRel] at h2
      | w8array w =>
        simp only [storeValueRel] at h2 h1
        rw [h2, h1]
      | varray vs => simp [storeValueRel] at h2
      | thunk m v => simp [storeValueRel] at h2
  case thunk.thunk m a m' c =>
    constructor
    · rintro ⟨hm, h⟩
      obtain ⟨b, h2, h1⟩ := h
      exact ⟨.thunk m b, by simp [storeValueRel, h2], by simp [storeValueRel, hm, h1]⟩
    · rintro ⟨z, h2, h1⟩
      cases z with
      | refv m0 => simp [storeValueRel] at h2
      | w8array w => simp [storeValueRel] at h2
      | varray vs => simp [storeValueRel] at h2
      | thunk n b =>
        simp only [storeValueRel] at h2 h1
        exact ⟨h2.1.trans h1.1, ⟨b, h2.2, h1.2⟩⟩
  case varray.varray us vs =>
    constructor
    · intro h
      induction h with
      | nil => exact ⟨.varray [], .nil, .nil⟩
      | cons hab _ ih =>
        obtain ⟨m, h2, h1⟩ := hab
        obtain ⟨z, hz2, hz1⟩ := ih
        cases z with
        | refv m0 => simp [storeValueRel] at hz2
        | w8array w => simp [storeValueRel] at hz2
        | varray mid => exact ⟨.varray (m :: mid), .cons h2 hz2, .cons h1 hz1⟩
        | thunk m0 v => simp [storeValueRel] at hz2
    · rintro ⟨z, h2, h1⟩
      cases z with
      | refv m => simp [storeValueRel] at h2
      | w8array w => simp [storeValueRel] at h2
      | thunk m v => simp [storeValueRel] at h2
      | varray mid =>
        simp only [storeValueRel] at h2 h1
        induction h2 generalizing vs with
        | nil =>
          cases h1
          exact .nil
        | cons hab _ ih =>
          cases h1 with
          | cons hcd hrest =>
            exact .cons ⟨_, hab, hcd⟩ (ih _ hrest)

end Flapjack.SemanticPrimitivesProps
