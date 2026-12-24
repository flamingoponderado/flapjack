module

public import Flapjack.HolRef
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

/-!
# Canonical enumeration of a finite HOL set

HOL's `SET_TO_LIST` (`HOL/src/list/src/listScript.sml:2757`) enumerates a set by
repeatedly taking `CHOICE` of the non-empty remainder, so the order of the
result is unspecified by the HOL specification.  Flapjack's uses of
`SET_TO_LIST` consume the result through order-insensitive operations
(sparse-tree insertion), so the Lean rendering enumerates the finite set in the
canonical order of `Finset.toList`; for an infinite set HOL's definition
diverges and Lean returns the empty list.  These declarations are Flapjack
infrastructure with no single HOL declaration to tag; the qualifier
`set_as_list_canonical` records the enumeration-order rendering at each tagged
use site.
-/

namespace Flapjack

open Classical

/-- Rendering of HOL `SET_TO_LIST`: the elements of a finite set in canonical
(`Finset.toList`) order, and the empty list for an infinite set. -/
noncomputable def setToList {α : Type} (s : Set α) : List α :=
  if h : s.Finite then h.toFinset.toList else []

/-- Original `MEM_SET_TO_LIST` (`listScript.sml:2839`): membership in the
enumeration is membership in the finite set.  The enumeration order is
unspecified in HOL (repeated `CHOICE`), so the canonical `setToList` order is
recorded by `(set_as_list_canonical)`. -/
@[hol "HOL/src/list/src/listScript.sml" "MEM_SET_TO_LIST" (set_as_list_canonical)]
theorem mem_setToList {α : Type} (s : Set α) (h : s.Finite) (x : α) :
    x ∈ setToList s ↔ x ∈ s := by
  rw [setToList, dite_eq_left h]
  rw [Finset.mem_toList, Set.Finite.mem_toFinset]

end Flapjack
