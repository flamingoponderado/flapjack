module

public import Flapjack.Pancake.CrepToLoop.ContextExact

@[expose] public section

/-!
Exact HOL local helper theorems from
`cakeml/pancake/pan_passesScript.sml`. These are the map-normalisation lemmas
used by the `pan_to_target_all` compiler-stage expose theorem.
-/

namespace Flapjack

/-- Exact HOL `MAP2_MAP` (`pan_passesScript.sml:71-75`). -/
@[hol "cakeml/pancake/pan_passesScript.sml" "MAP2_MAP"]
theorem panPassesMap2MapHOL {α β γ δ : Type}
    (xs : List α) (ys : List β) (g : α → δ → γ) (f : β → δ) :
    List.zipWith g xs (ys.map f) = List.zipWith (fun x y => g x (f y)) xs ys := by
  rw [List.zipWith_map_right]

/-- Exact HOL `MAP_MAP2` (`pan_passesScript.sml:77-81`). -/
@[hol "cakeml/pancake/pan_passesScript.sml" "MAP_MAP2"]
theorem panPassesMapMap2HOL {α β γ δ : Type}
    (xs : List α) (ys : List β) (f : δ → γ) (g : α → β → δ) :
    (List.zipWith g xs ys).map f = List.zipWith (fun x y => f (g x y)) xs ys := by
  rw [List.map_zipWith]

private theorem makeFuncsEntriesMap {α β γ δ : Type}
    (xs : List (α × List β × γ)) (f : γ → δ) :
    (((xs.map fun entry => (entry.1, entry.2.1, f entry.2.2)).zip
        (List.range (xs.map fun entry => (entry.1, entry.2.1, f entry.2.2)).length)).map
      (fun entry =>
        (entry.1.1, (firstLoopName + entry.2, entry.1.2.1.length)))) =
    ((xs.zip (List.range xs.length)).map
      (fun entry =>
        (entry.1.1, (firstLoopName + entry.2, entry.1.2.1.length)))) := by
  simp only [List.length_map]
  rw [← List.map_id (List.range xs.length), List.zip_map]
  simp only [List.map_map, Function.comp_def, Prod.map]
  rw [List.map_id]
  rfl

/-- Exact HOL `make_funcs_MAP` (`pan_passesScript.sml:83-95`): the generic
`make_funcs` map ignores the third tuple component. `makeFuncsExactHOL` is the
tagged `crep_to_loop$make_funcs_def` port over the canonical finite-support
carrier. -/
@[hol "cakeml/pancake/pan_passesScript.sml" "make_funcs_MAP"
  (fmap_as_finite_support_result_observations := [crepToLoopMakeFuncsExactHOL])]
theorem panPassesMakeFuncsMapHOL {α β γ δ : Type}
    (xs : List (α × List β × γ)) (f : γ → δ) :
    crepToLoopMakeFuncsExactHOL
        (xs.map fun entry => (entry.1, entry.2.1, f entry.2.2)) =
      crepToLoopMakeFuncsExactHOL xs := by
  unfold crepToLoopMakeFuncsExactHOL
  rw [makeFuncsEntriesMap xs f]

end Flapjack
