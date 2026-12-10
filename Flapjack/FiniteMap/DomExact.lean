module

public import Flapjack.FiniteMap.Exact
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Insert

@[expose] public section

/-!
# HOL `FDOM` on the canonical finite-map carrier

HOL's `FDOM` of a finite map is the set of keys with a defined lookup. This
module states that observation for the canonical `HolFiniteMapExact` carrier
and makes its membership decidable, so HOL's `IN FDOM` guards can be written
literally inside a `if`/`decide`.

Both declarations are Flapjack infrastructure with no separate HOL
declaration to port; the HOL original is `FDOM`.
-/
namespace Flapjack

/-- HOL `FDOM` for the canonical finite-map carrier: the keys with a defined
    value. -/
def HolFiniteMapExact.dom {α β : Type} (map : HolFiniteMapExact α β) : Set α :=
  { key | map.lookup key ≠ none }

/-- Flapjack helper: domain membership is decidable from the value type's
    `DecidableEq`, so HOL's `IN FDOM` guards can be written literally inside an
    `if`. -/
instance HolFiniteMapExact.decidableMemDom {α β : Type} [DecidableEq β]
    (map : HolFiniteMapExact α β) (key : α) : Decidable (key ∈ map.dom) :=
  decidable_of_iff (map.lookup key ≠ none) Iff.rfl

/-- HOL `FDOM` after one `FUPDATE`: the updated key joins the domain. -/
theorem dom_updateEq {α β : Type} [DecidableEq α] (map : HolFiniteMapExact α β)
    (entry : α × β) : (map.updateEq entry).dom = insert entry.1 map.dom := by
  ext key
  simp only [HolFiniteMapExact.dom, HolFiniteMapExact.updateEq, FUPDATE_HOL,
    Set.mem_insert_iff]
  by_cases h : key = entry.1
  · simp [h]
  · simp [h]

/-- `FUPDATE_LIST` folds one entry at a time, so the carrier agrees with the
    nested `updateEq`/`updateListEq` pair definitionally. -/
theorem updateListEq_cons {α β : Type} [DecidableEq α] (map : HolFiniteMapExact α β)
    (entry : α × β) (entries : List (α × β)) :
    map.updateListEq (entry :: entries) = (map.updateEq entry).updateListEq entries :=
  rfl

/-- HOL `FDOM` after `FUPDATE_LIST`: the domain gains exactly the updated keys. -/
theorem dom_updateListEq {α β : Type} [DecidableEq α] (map : HolFiniteMapExact α β)
    (entries : List (α × β)) :
    (map.updateListEq entries).dom = map.dom ∪ {key | key ∈ entries.map Prod.fst} := by
  induction entries generalizing map with
  | nil =>
    simp [HolFiniteMapExact.updateListEq, FUPDATE_LIST_HOL, HolFiniteMapExact.dom]
  | cons entry entries ih =>
    rw [updateListEq_cons, ih, dom_updateEq]
    have hS : {key | key ∈ (entry :: entries).map Prod.fst} =
        insert entry.1 {key | key ∈ entries.map Prod.fst} := by
      ext key
      simp [List.map_cons, Set.mem_insert_iff]
    rw [hS, Set.insert_eq, Set.insert_eq]
    ac_rfl

end Flapjack
