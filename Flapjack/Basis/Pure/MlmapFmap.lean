module

public import Flapjack.Basis.Pure.Mlmap
public import Flapjack.FiniteMap.Exact
public import Flapjack.FiniteMap.UnionExact

@[expose] public section

/-!
The finite-map view of CakeML's `mlmap`: HOL `to_fmap_def`
(`cakeml/basis/pure/mlmapScript.sml:129-134`).

This lives in its own module because the finite-map carrier modules pull in
Mathlib's `dupNamespace` linter (enabled by default in
`Mathlib.Tactic.Linter.Lint`), which would flag the pre-existing
`Flapjack.Basis.Pure.Mlmap.Mlmap` inductive in `Mlmap.lean`; keeping the
carrier imports out of `Mlmap.lean` keeps that module warning-free.
-/

namespace Flapjack.Basis.Pure.MlmapFmap

open Flapjack.Basis.Pure.Mlmap Flapjack.Misc.BalancedMap

/-- Recursive finite-map view of a balanced-map tree, keyed by the raw key:
    HOL's `to_fmap` unions the two subtrees and then updates with the root
    binding. -/
noncomputable def toFmapAux {α β : Type} [DecidableEq α] (cmp : α → α → Ordering) :
    Map α β → HolFiniteMapExact α β
  | .tip => HolFiniteMapExact.empty
  | .bin _ k v l r =>
      ((toFmapAux cmp l).union (toFmapAux cmp r)).updateEq (k, v)

/-- Exact port of HOL `to_fmap_def` (`mlmapScript.sml:129-134`):
`to_fmap (Map cmp Tip) = FEMPTY` and
`to_fmap (Map cmp (Bin s k v l r)) =
 (to_fmap (Map cmp l) ⊌ to_fmap (Map cmp r)) |+ (k,v)`.

The finite-support carrier `HolFiniteMapExact` is the reviewed canonical
rendering of HOL's `'a |-> 'b`; `DecidableEq α` renders HOL's total `=`.
`holFmapAsFiniteSupportResultWitness_toFmap` states the lookup-level
correspondence with an independent raw left-biased lookup. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "to_fmap_def"
  (fmap_as_finite_support_result)]
noncomputable def toFmap {α β : Type} [DecidableEq α] :
    Mlmap α β → HolFiniteMapExact α β
  | .mk cmp tree => toFmapAux cmp tree

/-- Independent raw left-biased lookup for `to_fmap`: the root binding wins,
    otherwise the left subtree before the right, matching
    `(funion l r) |+ (k,v)` at every query. -/
def toFmapRawLookup {α β : Type} [DecidableEq α] (cmp : α → α → Ordering) :
    Map α β → α → Option β
  | .tip, _ => none
  | .bin _ k v l r, query =>
      if query = k then some v
      else match toFmapRawLookup cmp l query with
        | none => toFmapRawLookup cmp r query
        | some found => some found

/-- The canonical `toFmap` agrees, query by query, with the raw lookup. -/
theorem holFmapAsFiniteSupportResultWitness_toFmap {α β : Type} [DecidableEq α]
    (cmp : α → α → Ordering) (tree : Map α β) (query : α) :
    (toFmap (.mk cmp tree)).lookup query = toFmapRawLookup cmp tree query := by
  induction tree with
  | tip => rfl
  | bin n k v l r ihl ihr =>
      simp only [toFmap, toFmapAux, toFmapRawLookup] at ihl ihr ⊢
      by_cases hq : query = k
      · simp [hq, Flapjack.HolFiniteMapExact.updateEq, Flapjack.FUPDATE_HOL]
      · simp only [hq, if_false, Flapjack.HolFiniteMapExact.updateEq,
          Flapjack.FUPDATE_HOL, Flapjack.HolFiniteMapExact.union]
        rw [ihl, ihr]
        rfl

end Flapjack.Basis.Pure.MlmapFmap
