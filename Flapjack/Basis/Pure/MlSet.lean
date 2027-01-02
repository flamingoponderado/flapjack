module

public import Flapjack.HolRef
public import Flapjack.Misc.BalancedMap.Core
public import Flapjack.Misc.BalancedMap.Insert
public import Flapjack.Misc.BalancedMap.Delete
public import Flapjack.Misc.BalancedMap.Union
public import Flapjack.Misc.BalancedMap.Fold
public import Flapjack.Misc.BalancedMap.CompareSubmap

@[expose] public section

/-!
# `mlset`: pure functions for the `Set` basis module

Counterpart of `cakeml/basis/pure/mlsetScript.sml`. HOL's
`Datatype: mlset = Set ('a -> 'a -> ordering) (('a,unit) balanced_map)` is a
comparator paired with a `balanced_map` of unit values; the Lean carrier
`MlSet` keeps that shape and stores the reviewed
`Flapjack.Misc.BalancedMap.Map` carrier. HOL's `ordering` constructors
`Less`/`Equal`/`Greater` are Lean `Ordering.lt`/`eq`/`gt`.

`delete_def` inherits the `Nonempty` instance from balanced-map's tagged
`delete` through the reviewed `inherited_from` route (the same shape as
`mlmap`'s `delete`).  `isSubset_def` and `compare_def` are stated over the
reviewed `balanced_map$isSubmapOf` and `balanced_map$compare` in
`Flapjack/Misc/BalancedMap/CompareSubmap.lean`.
-/

namespace Flapjack.Basis.Pure.MlSet

/-- HOL's `mlset` datatype: a comparator together with a map of unit values. -/
@[hol "cakeml/basis/pure/mlsetScript.sml" "mlset"]
inductive MlSet (α : Type) where
  | Set (cmp : α → α → Ordering) (s : Flapjack.Misc.BalancedMap.Map α Unit) : MlSet α

/-- Original `empty_def` (`mlsetScript.sml:17`): the empty set. -/
@[hol "cakeml/basis/pure/mlsetScript.sml" "empty_def"]
def empty {α : Type} (cmp : α → α → Ordering) : MlSet α :=
  .Set cmp Flapjack.Misc.BalancedMap.empty

/-- Original `singleton_def` (`mlsetScript.sml:21`): the one-element set. -/
@[hol "cakeml/basis/pure/mlsetScript.sml" "singleton_def"]
def singleton {α : Type} (cmp : α → α → Ordering) (x : α) : MlSet α :=
  .Set cmp (Flapjack.Misc.BalancedMap.singleton x ())

/-- Original `member_def` (`mlsetScript.sml:25`): membership. -/
@[hol "cakeml/basis/pure/mlsetScript.sml" "member_def"]
def member {α : Type} (x : α) (set : MlSet α) : Bool :=
  match set with
  | .Set cmp s => Flapjack.Misc.BalancedMap.member cmp x s

/-- Original `insert_def` (`mlsetScript.sml:29`): add an element. -/
@[hol "cakeml/basis/pure/mlsetScript.sml" "insert_def"]
def insert {α : Type} (x : α) (set : MlSet α) : MlSet α :=
  match set with
  | .Set cmp s => .Set cmp (Flapjack.Misc.BalancedMap.insert cmp x () s)

/-- Original `delete_def` (`mlsetScript.sml:33`): remove an element.
    Lean's `BalancedMap.delete` needs `[Nonempty α]`; the instance inherits from
    that tagged `delete` through `inherited_from`, as `mlmap`'s own `delete`
    does. -/
@[hol "cakeml/basis/pure/mlsetScript.sml" "delete_def"
  (total_function_inhabitants := [α])]
noncomputable def delete {α : Type} [Nonempty α] (x : α) (set : MlSet α) : MlSet α :=
  match set with
  | .Set cmp s => .Set cmp (Flapjack.Misc.BalancedMap.delete cmp x s)

/-- Original `union_def` (`mlsetScript.sml:37`): union, keeping the left
    comparator. -/
@[hol "cakeml/basis/pure/mlsetScript.sml" "union_def"]
def union {α : Type} (left right : MlSet α) : MlSet α :=
  match left, right with
  | .Set cmp s, .Set _ t => .Set cmp (Flapjack.Misc.BalancedMap.union cmp s t)

/-- Original `isSubset_def` (`mlsetScript.sml:41`): `set1` is a subset of
    `set2`, through `balanced_map$isSubmapOf`. -/
@[hol "cakeml/basis/pure/mlsetScript.sml" "isSubset_def"]
def isSubset {α : Type} (set1 set2 : MlSet α) : Bool :=
  match set1, set2 with
  | .Set cmp s, .Set _ t => Flapjack.Misc.BalancedMap.isSubmapOf cmp s t

/-- Original `compare_def` (`mlsetScript.sml:45`): compare the two sets'
    ascending lists, with the constant `Equal` value comparator, through
    `balanced_map$compare`. -/
@[hol "cakeml/basis/pure/mlsetScript.sml" "compare_def"]
def compare {α : Type} (set1 set2 : MlSet α) : Ordering :=
  match set1, set2 with
  | .Set cmp s, .Set _ t =>
    Flapjack.Misc.BalancedMap.compare cmp (fun _ _ => Ordering.eq) s t

/-- Original `all_def` (`mlsetScript.sml:45`): every element satisfies `f`. -/
@[hol "cakeml/basis/pure/mlsetScript.sml" "all_def"]
def all {α : Type} (f : α → Bool) (set : MlSet α) : Bool :=
  match set with
  | .Set _ s => Flapjack.Misc.BalancedMap.every (fun k _ => f k) s

/-- Original `exists_def` (`mlsetScript.sml:49`): some element satisfies `f`. -/
@[hol "cakeml/basis/pure/mlsetScript.sml" "exists_def"]
def «exists» {α : Type} (f : α → Bool) (set : MlSet α) : Bool :=
  match set with
  | .Set _ s => Flapjack.Misc.BalancedMap.«exists» (fun k _ => f k) s

/-- Original `translate_def` (`mlsetScript.sml:53`): rebuild the set with `f`
    applied to every element and the given comparator. -/
@[hol "cakeml/basis/pure/mlsetScript.sml" "translate_def"]
def translate {α β : Type} (f : β → α) (cmp : α → α → Ordering) (set : MlSet β) :
    MlSet α :=
  match set with
  | .Set _ s =>
    .Set cmp (Flapjack.Misc.BalancedMap.foldrWithKey
      (fun k _ t => Flapjack.Misc.BalancedMap.insert cmp (f k) () t)
      Flapjack.Misc.BalancedMap.empty s)

/-- Original `map_def` (`mlsetScript.sml:60`): translate with the set's own
    comparator. -/
@[hol "cakeml/basis/pure/mlsetScript.sml" "map_def"]
def map {α : Type} (f : α → α) (set : MlSet α) : MlSet α :=
  match set with
  | .Set cmp s => translate f cmp (.Set cmp s)

/-- Original `filter_def` (`mlsetScript.sml:64`): keep the elements satisfying
    `f`.  The instance comes only through `BalancedMap.filterWithKey`'s
    reviewed transitive ARB rendering. -/
@[hol "cakeml/basis/pure/mlsetScript.sml" "filter_def"
  (total_function_inhabitants := [α])]
noncomputable def filter {α : Type} [Nonempty α]
    (f : α → Bool) (set : MlSet α) : MlSet α :=
  match set with
  | .Set cmp s => .Set cmp (Flapjack.Misc.BalancedMap.filterWithKey (fun k _ => f k) s)

/-- Original `fromList_def` (`mlsetScript.sml:68`): build a set by inserting
    every element of a list. HOL's `FOLDL` is `List.foldl`. -/
@[hol "cakeml/basis/pure/mlsetScript.sml" "fromList_def"]
def fromList {α : Type} (cmp : α → α → Ordering) (xs : List α) : MlSet α :=
  .Set cmp (xs.foldl (fun t k => Flapjack.Misc.BalancedMap.insert cmp k () t)
    Flapjack.Misc.BalancedMap.empty)

/-- Original `null_def` (`mlsetScript.sml:74`): the set has no elements. -/
@[hol "cakeml/basis/pure/mlsetScript.sml" "null_def"]
def null {α : Type} (set : MlSet α) : Bool :=
  match set with
  | .Set _ s => Flapjack.Misc.BalancedMap.null s

/-- Original `size_def` (`mlsetScript.sml:78`): the number of elements. -/
@[hol "cakeml/basis/pure/mlsetScript.sml" "size_def"]
def size {α : Type} (set : MlSet α) : Nat :=
  match set with
  | .Set _ s => Flapjack.Misc.BalancedMap.size s

/-- Original `toList_def` (`mlsetScript.sml:82`): the elements in ascending
    order. -/
@[hol "cakeml/basis/pure/mlsetScript.sml" "toList_def"]
def toList {α : Type} (set : MlSet α) : List α :=
  match set with
  | .Set _ s => Flapjack.Misc.BalancedMap.foldrWithKey (fun k _ xs => k :: xs) [] s

/-- Original `fold_def` (`mlsetScript.sml:86`): fold over the elements in
    ascending order. -/
@[hol "cakeml/basis/pure/mlsetScript.sml" "fold_def"]
def fold {α β : Type} (f : α → β → β) (e : β) (set : MlSet α) : β :=
  match set with
  | .Set _ s => Flapjack.Misc.BalancedMap.foldrWithKey (fun k _ t => f k t) e s

end Flapjack.Basis.Pure.MlSet
