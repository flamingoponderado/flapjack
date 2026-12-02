import Flapjack.SemanticPrimitivesProps.StoreRelation
open Flapjack.SemanticPrimitivesProps
open Flapjack.SemanticPrimitivesHOL

namespace Flapjack.SemanticPrimitivesProps

private theorem forall₂_comp {A B C : Type} (R1 : A → B → Prop) (R2 : B → C → Prop)
    (l1 : List A) (l2 : List C) :
    List.Forall₂ (fun x y => ∃ z, R1 x z ∧ R2 z y) l1 l2 ↔
      ∃ l, List.Forall₂ R1 l1 l ∧ List.Forall₂ R2 l l2 := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[], .nil, .nil⟩
    | cons hxy _ ih =>
      obtain ⟨b, h1, h2⟩ := hxy
      obtain ⟨l, hl1, hl2⟩ := ih
      exact ⟨b :: l, .cons h1 hl1, .cons h2 hl2⟩
  · rintro ⟨l, h1, h2⟩
    induction h1 generalizing l2 with
    | nil =>
      cases h2
      exact .nil
    | cons ha _ ih =>
      cases h2 with
      | cons hb hrest => exact .cons ⟨_, ha, hb⟩ (ih _ hrest)

example {A B C : Type} (R1 : A → B → Prop) (R2 : B → C → Prop) :
    storeValueRel (fun x y => ∃ z, R1 x z ∧ R2 z y) =
      fun x y => ∃ z, storeValueRel R1 x z ∧ storeValueRel R2 z y := by
  funext x y
  apply propext
  cases x with
  | refv v1 =>
    cases y with
    | refv v2 =>
      simp only [storeValueRel]
      constructor
      · rintro ⟨z, h1, h2⟩
        exact ⟨StoreValue.refv z, h1, h2⟩
      · rintro ⟨z, h1, h2⟩
        cases z with
        | refv z' => exact ⟨z', h1, h2⟩
        | w8array _ => exact h1.elim
        | varray _ => exact h1.elim
        | thunk _ _ => exact h1.elim
    | w8array _ => simp [storeValueRel]
    | varray _ => simp [storeValueRel]
    | thunk _ _ => simp [storeValueRel]
  | w8array w =>
    cases y with
    | refv _ => simp [storeValueRel]
    | w8array w2 =>
      simp only [storeValueRel]
      constructor
      · intro h
        exact ⟨StoreValue.w8array w, rfl, h⟩
      · rintro ⟨z, h1, h2⟩
        cases z with
        | refv _ => exact h1.elim
        | w8array z' => exact h1.trans h2
        | varray _ => exact h1.elim
        | thunk _ _ => exact h1.elim
    | varray _ => simp [storeValueRel]
    | thunk _ _ => simp [storeValueRel]
  | varray vs1 =>
    cases y with
    | refv _ => simp [storeValueRel]
    | w8array _ => simp [storeValueRel]
    | varray vs2 =>
      simp only [storeValueRel]
      constructor
      · intro h
        obtain ⟨l, h1, h2⟩ := (forall₂_comp R1 R2 vs1 vs2).mp h
        exact ⟨StoreValue.varray l, h1, h2⟩
      · rintro ⟨z, h1, h2⟩
        cases z with
        | refv _ => exact h1.elim
        | w8array _ => exact h1.elim
        | varray z' => exact (forall₂_comp R1 R2 vs1 vs2).mpr ⟨z', h1, h2⟩
        | thunk _ _ => exact h1.elim
    | thunk _ _ => simp [storeValueRel]
  | thunk m v1 =>
    cases y with
    | refv _ => simp [storeValueRel]
    | w8array _ => simp [storeValueRel]
    | varray _ => simp [storeValueRel]
    | thunk m2 v2 =>
      simp only [storeValueRel]
      constructor
      · rintro ⟨hmm, z, h1, h2⟩
        exact ⟨StoreValue.thunk m z, ⟨rfl, h1⟩, ⟨hmm, h2⟩⟩
      · rintro ⟨z, h1, h2⟩
        cases z with
        | refv _ => exact h1.elim
        | w8array _ => exact h1.elim
        | varray _ => exact h1.elim
        | thunk z' v' =>
          exact ⟨h1.1.trans h2.1, v', h1.2, h2.2⟩

end Flapjack.SemanticPrimitivesProps
