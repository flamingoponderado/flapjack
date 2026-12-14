module

public import Flapjack.Misc.BalancedMap.Core
public import Flapjack.Misc.BalancedMap.Union
public import Flapjack.Misc.BalancedMap.Fold
public import Flapjack.Misc.PairCmp
public import Flapjack.Basis.Pure.MlList.Collate

@[expose] public section

/-!
# Balanced-map lookup splitting, submaps and ordering comparison

Counterpart of `splitLookup_def`, `compare_def`, `submap'_def`,
`isSubmapOfBy_def` and `isSubmapOf_def` in
`HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml:766-806`.
HOL's `ordering` constructors `Less`/`Equal`/`Greater` are Lean
`Ordering.lt`/`eq`/`gt`; the `bool`-valued `submap'`/`isSubmapOfBy`/
`isSubmapOf` keep HOL's `T`/`F`/`∧` as `true`/`false`/`&&`.

`compare` is HOL's `list_cmp (pair_cmp cmp1 cmp2) (toAscList t1) (toAscList t2)`.
`list_cmp` is `ternaryComparisonsTheory.list_compare`, re-exported as
`mllist$list_compare_def`; its Lean counterpart is the reviewed
`Flapjack.Basis.Pure.MlList.listCompare`.  `isSubmapOf` passes HOL's total
boolean equality `$=` as the value relation, rendered by `decide (x = y)` with
the usual `[DecidableEq]` binder standing for HOL's total equality (the
`ALL_DISTINCT` convention used elsewhere in the port).
-/

namespace Flapjack.Misc.BalancedMap

/-- Exact port of HOL `splitLookup_def` (`balanced_mapScript.sml:766-788`):
    split a tree at a key, returning the trees below and above it together with
    the key's value when present.  The comparator may compare keys of a
    different type from the tree's own, as in HOL. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "splitLookup_def"]
def splitLookup {ι κ ν : Type} (cmp : ι → κ → Ordering) (key : ι) :
    Map κ ν → Map κ ν × Option ν × Map κ ν
  | .tip => (.tip, none, .tip)
  | .bin _ kx x l r =>
    match cmp key kx with
    | .lt =>
      let (lt, z, gt) := splitLookup cmp key l
      (lt, z, link kx x gt r)
    | .gt =>
      let (lt, z, gt) := splitLookup cmp key r
      (link kx x l lt, z, gt)
    | .eq => (l, some x, r)

/-- Exact port of HOL `compare_def` (`balanced_mapScript.sml:761-763`):
    compare the two maps' ascending association lists with the lexicographic
    pair comparator built from the key and value comparators. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "compare_def"]
def compare {ι1 ι2 κ1 κ2 : Type} (cmp1 : ι1 → ι2 → Ordering) (cmp2 : κ1 → κ2 → Ordering)
    (t1 : Map ι1 κ1) (t2 : Map ι2 κ2) : Ordering :=
  Flapjack.Basis.Pure.MlList.listCompare (pairCmp cmp1 cmp2) (toAscList t1) (toAscList t2)

/-- Exact port of HOL `submap'_def` (`balanced_mapScript.sml:791-798`): every
    binding of the first tree is found in the second, with the value relation
    `f` holding.  HOL's `bool` conjunction `∧` is `&&`. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "submap'_def"]
def submap' {ι1 ι2 κ1 κ2 : Type} (cmp : ι1 → ι2 → Ordering) (f : κ1 → κ2 → Bool) :
    Map ι1 κ1 → Map ι2 κ2 → Bool
  | .tip, _ => true
  | .bin _ _ _ _ _, .tip => false
  | .bin _ kx x l r, t =>
    match splitLookup cmp kx t with
    | (_, none, _) => false
    | (lt, some y, gt) => f x y && submap' cmp f l lt && submap' cmp f r gt

/-- Exact port of HOL `isSubmapOfBy_def` (`balanced_mapScript.sml:800-802`):
    the size test conjoined with the `submap'` relation. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "isSubmapOfBy_def"]
def isSubmapOfBy {ι1 ι2 κ1 κ2 : Type} (cmp : ι1 → ι2 → Ordering) (f : κ1 → κ2 → Bool)
    (t1 : Map ι1 κ1) (t2 : Map ι2 κ2) : Bool :=
  decide (size t1 ≤ size t2) && submap' cmp f t1 t2

/-- Exact port of HOL `isSubmapOf_def` (`balanced_mapScript.sml:804-805`):
    `isSubmapOfBy` with HOL's total boolean equality `$=` as the value
    relation, rendered by `decide (x = y)` (the usual `[DecidableEq]` binder
    standing for HOL's total equality).  The key types stay independent, as in
    HOL. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "isSubmapOf_def"]
def isSubmapOf {ι1 ι2 κ : Type} [DecidableEq κ] (cmp : ι1 → ι2 → Ordering)
    (t1 : Map ι1 κ) (t2 : Map ι2 κ) : Bool :=
  isSubmapOfBy cmp (fun x y => decide (x = y)) t1 t2

end Flapjack.Misc.BalancedMap
