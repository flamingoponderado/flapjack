module

public import Flapjack.Misc.BalancedMap.Fold
public import Flapjack.Misc.BalancedMap.Union
public import Flapjack.Misc.BalancedMap.Insert
public import Flapjack.Misc.BalancedMap.Rotations
public import Flapjack.Misc.BalancedMap.Delete
public import Flapjack.Misc.BalancedMap.CompareSubmap
public import Flapjack.Misc.BalancedMap.FromList
public import Flapjack.Misc.BalancedMap.Invariants
public import Flapjack.FiniteMap.Toto

@[expose] public section

/-!
Exact port of CakeML's `mlmap` theory (`cakeml/basis/pure/mlmapScript.sml`),
the comparator-carrying wrapper around `balanced_map`.

`Datatype: map = Map ('a -> 'a -> ordering) (('a, 'b) balanced_map)` is
`Mlmap.mk` with the same comparator and tree fields, and the wrappers are the
one-line calls into the already-ported balanced_map functions.

`delete` needs balanced_map's delete family, whose `ARB` pair is rendered by
the reviewed transitive `total_function_inhabitants` rendering (`holArb` in
`deleteFindMax`/`deleteFindMin`, inherited by `glue`, `delete` and this
wrapper).  `fromList`/`isSubmapBy`/`isSubmap`/`compare` are stated over the
reviewed `BalancedMap.fromList`/`isSubmapOfBy`/`compare`, and `mapOk` over the
reviewed `invariant` and `totOrd`.  `to_fmap` still needs its own finite-map
result port.  -/

namespace Flapjack.Basis.Pure.Mlmap

open Flapjack.Misc.BalancedMap

/-- Exact port of HOL `mlmap$map` (`mlmapScript.sml:20-21`):
`map = Map ('a -> 'a -> ordering) (('a, 'b) balanced_map)`. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "map"]
inductive Mlmap (α β : Type) where
  | mk (cmp : α → α → Ordering) (tree : Map α β)

/-- Exact port of HOL `lookup_def` (`mlmapScript.sml:24-25`). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "lookup_def"]
def lookup {α β : Type} : Mlmap α β → α → Option β
  | .mk cmp t, k => Flapjack.Misc.BalancedMap.lookup cmp k t

/-- Exact port of HOL `insert_def` (`mlmapScript.sml:27-28`). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "insert_def"]
def insert {α β : Type} : Mlmap α β → α → β → Mlmap α β
  | .mk cmp t, k, v => .mk cmp (Flapjack.Misc.BalancedMap.insert cmp k v t)

/-- Exact port of HOL `delete_def` (`mlmapScript.sml:32-33`): the comparator is
    kept and the binding is removed from the balanced map.  The instances come
    only through `BalancedMap.delete`, the reviewed transitive
    `total_function_inhabitants` rendering. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "delete_def"
  (total_function_inhabitants := [α, β])]
noncomputable def delete {α β : Type} [Nonempty α] [Nonempty β] :
    Mlmap α β → α → Mlmap α β
  | .mk cmp t, k => .mk cmp (Flapjack.Misc.BalancedMap.delete cmp k t)

/-- Exact port of HOL `null_def` (`mlmapScript.sml:34-35`). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "null_def"]
def null {α β : Type} : Mlmap α β → Bool
  | .mk _ t => Flapjack.Misc.BalancedMap.null t

/-- Exact port of HOL `size_def` (`mlmapScript.sml:37-38`). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "size_def"]
def size {α β : Type} : Mlmap α β → Nat
  | .mk _ t => Flapjack.Misc.BalancedMap.size t

/-- Exact port of HOL `empty_def` (`mlmapScript.sml:40-41`). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "empty_def"]
def empty {α β : Type} (cmp : α → α → Ordering) : Mlmap α β :=
  .mk cmp Flapjack.Misc.BalancedMap.empty

/-- Exact port of HOL `union_def` (`mlmapScript.sml:43-44`): the first map's
    comparator is kept and `t2`'s bindings win on equal keys. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "union_def"]
def union {α β : Type} : Mlmap α β → Mlmap α β → Mlmap α β
  | .mk cmp t1, .mk _ t2 => .mk cmp (Flapjack.Misc.BalancedMap.union cmp t1 t2)

/-- Exact port of HOL `unionWith_def` (`mlmapScript.sml:46-48`). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "unionWith_def"]
def unionWith {α β : Type} (f : β → β → β) : Mlmap α β → Mlmap α β → Mlmap α β
  | .mk cmp t1, .mk _ t2 =>
      .mk cmp (Flapjack.Misc.BalancedMap.unionWith cmp f t1 t2)

/-- Exact port of HOL `unionWithKey_def` (`mlmapScript.sml:50-52`). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "unionWithKey_def"]
def unionWithKey {α β : Type} (f : α → β → β → β) :
    Mlmap α β → Mlmap α β → Mlmap α β
  | .mk cmp t1, .mk _ t2 =>
      .mk cmp (Flapjack.Misc.BalancedMap.unionWithKey cmp f t1 t2)

/-- Exact port of HOL `foldrWithKey_def` (`mlmapScript.sml:54-55`). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "foldrWithKey_def"]
def foldrWithKey {α β γ : Type} (f : α → β → γ → γ) (x : γ) : Mlmap α β → γ
  | .mk _ t => Flapjack.Misc.BalancedMap.foldrWithKey f x t

/-- Exact port of HOL `filter_def` (`mlmapScript.sml:57-58`): the instances
    come only through `BalancedMap.filter`'s transitive ARB rendering. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "filter_def"
  (total_function_inhabitants := [α, β])]
noncomputable def filter {α β : Type} [Nonempty α] [Nonempty β]
    (p : β → Bool) : Mlmap α β → Mlmap α β
  | .mk cmp t => .mk cmp (Flapjack.Misc.BalancedMap.filter p t)

/-- Exact port of HOL `filterWithKey_def` (`mlmapScript.sml:60-61`): the
    instances come only through `BalancedMap.filterWithKey`'s transitive ARB
    rendering. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "filterWithKey_def"
  (total_function_inhabitants := [α, β])]
noncomputable def filterWithKey {α β : Type} [Nonempty α] [Nonempty β]
    (p : α → β → Bool) : Mlmap α β → Mlmap α β
  | .mk cmp t => .mk cmp (Flapjack.Misc.BalancedMap.filterWithKey p t)

/-- Exact port of HOL `map_def` (`mlmapScript.sml:63-64`). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "map_def"]
def map {α β γ : Type} (f : β → γ) : Mlmap α β → Mlmap α γ
  | .mk cmp t => .mk cmp (Flapjack.Misc.BalancedMap.map f t)

/-- Exact port of HOL `mapWithKey_def` (`mlmapScript.sml:66-67`). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "mapWithKey_def"]
def mapWithKey {α β γ : Type} (f : α → β → γ) : Mlmap α β → Mlmap α γ
  | .mk cmp t => .mk cmp (Flapjack.Misc.BalancedMap.mapWithKey f t)

/-- Exact port of HOL `toAscList_def` (`mlmapScript.sml:69-70`). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "toAscList_def"]
def toAscList {α β : Type} : Mlmap α β → List (α × β)
  | .mk _ t => Flapjack.Misc.BalancedMap.toAscList t

/-- Exact port of HOL `fromList_def` (`mlmapScript.sml:86-87`): build a map
    from an association list with the given comparator. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "fromList_def"]
def fromList {α β : Type} (cmp : α → α → Ordering) (entries : List (α × β)) :
    Mlmap α β :=
  .mk cmp (Flapjack.Misc.BalancedMap.fromList cmp entries)

/-- Exact port of HOL `isSubmapBy_def` (`mlmapScript.sml:90-91`): every binding
    of the first map is found in the second, with the value relation `f`. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "isSubmapBy_def"]
def isSubmapBy {α β : Type} (f : β → β → Bool) : Mlmap α β → Mlmap α β → Bool
  | .mk cmp t1, .mk _ t2 => Flapjack.Misc.BalancedMap.isSubmapOfBy cmp f t1 t2

/-- Exact port of HOL `isSubmap_def` (`mlmapScript.sml:94-95`):
    `isSubmap m1 m2 = isSubmapBy (=) m1 m2`, with HOL's total boolean equality
    rendered by `decide (x = y)` and the usual `[DecidableEq]` binder. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "isSubmap_def"]
def isSubmap {α β : Type} [DecidableEq β] (m1 m2 : Mlmap α β) : Bool :=
  isSubmapBy (fun x y => decide (x = y)) m1 m2

/-- Exact port of HOL `all_def` (`mlmapScript.sml:84-85`). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "all_def"]
def all {α β : Type} (f : α → β → Bool) : Mlmap α β → Bool
  | .mk _ t => Flapjack.Misc.BalancedMap.every f t

/-- Exact port of HOL `exists_def` (`mlmapScript.sml:87-88`). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "exists_def"]
def «exists» {α β : Type} (f : α → β → Bool) : Mlmap α β → Bool
  | .mk _ t => Flapjack.Misc.BalancedMap.«exists» f t

/-- Exact port of HOL `member_def` (`mlmapScript.sml:90-91`). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "member_def"]
def member {α β : Type} (k : α) : Mlmap α β → Bool
  | .mk cmp t => Flapjack.Misc.BalancedMap.member cmp k t

/-- Exact port of HOL `singleton_def` (`mlmapScript.sml:93-94`). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "singleton_def"]
def singleton {α β : Type} (cmp : α → α → Ordering) (k : α) (v : β) :
    Mlmap α β :=
  .mk cmp (Flapjack.Misc.BalancedMap.singleton k v)

/-- Exact port of HOL `compare_def` (`mlmapScript.sml:114-118`): compare the
    two maps' ascending association lists, keeping the left map's key
    comparator and using `valueCmp` for the values. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "compare_def"]
def compare {α β : Type} (valueCmp : β → β → Ordering) :
    Mlmap α β → Mlmap α β → Ordering
  | .mk cmp m1, .mk _ m2 => Flapjack.Misc.BalancedMap.compare cmp valueCmp m1 m2

/-- Exact port of HOL `map_ok_def` (`mlmapScript.sml:121-122`): the tree obeys
    the balanced-map invariant for the stored comparator, and that comparator
    is a total order. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "map_ok_def"]
def mapOk {α β : Type} : Mlmap α β → Prop
  | .mk cmp t =>
      Flapjack.Misc.BalancedMap.invariant cmp t ∧ Flapjack.FiniteMap.Toto.totOrd cmp

/-- Exact port of HOL `cmp_of_def` (`mlmapScript.sml:124-125`). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "cmp_of_def"]
def cmpOf {α β : Type} : Mlmap α β → (α → α → Ordering)
  | .mk cmp _ => cmp

/-- Exact port of HOL `cmp_of_insert` (`mlmapScript.sml:177-181`): inserting keeps
    the stored comparator. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "cmp_of_insert"]
theorem cmpOf_insert {α β : Type} (t : Mlmap α β) (k : α) (v : β) :
    cmpOf (insert t k v) = cmpOf t := by
  obtain ⟨cmp, tree⟩ := t
  rfl

/-- Exact port of HOL `cmp_of_empty` (`mlmapScript.sml:189-193`): the empty map
    carries the comparator it was built with. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "cmp_of_empty"]
theorem cmpOf_empty {α β : Type} (cmp : α → α → Ordering) :
    cmpOf (empty cmp : Mlmap α β) = cmp := rfl

/-- Exact port of HOL `cmp_of_delete` (`mlmapScript.sml:183-188`): `delete`
    keeps the comparator.  HOL proves it by `Cases_on t`; Lean's is
    definitional.  The `Nonempty` instances come only through `delete`'s
    reviewed total-`ARB` rendering. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "cmp_of_delete"
  (total_function_inhabitants := [α, β])]
theorem cmpOf_delete {α β : Type} [Nonempty α] [Nonempty β] (m : Mlmap α β) (k : α) :
    cmpOf (delete m k) = cmpOf m := by
  cases m with
  | mk cmp t => rfl

/-- Exact port of HOL `unionWith_lemma` (`mlmapScript.sml:450-454`):
    `unionWith` is `unionWithKey` with the key ignored.  Both wrappers call
    the balanced-map definitions, whose HOL equation is definitional. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "unionWith_lemma"]
theorem unionWith_lemma {α β : Type} (f : β → β → β) (t1 : Mlmap α β) (t2 : Mlmap α β) :
    unionWith f t1 t2 = unionWithKey (fun _ => f) t1 t2 := rfl

/-- Exact port of HOL `filter_lemma` (`mlmapScript.sml:563-568`): `filter` is
    `filterWithKey` with the key ignored.  The instances come only through the
    two filter producers' reviewed transitive ARB rendering. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "filter_lemma"
  (total_function_inhabitants := [α, β])]
theorem filter_lemma {α β : Type} [Nonempty α] [Nonempty β]
    (f : β → Bool) (t : Mlmap α β) :
    filter f t = filterWithKey (fun _ => f) t := rfl

end Flapjack.Basis.Pure.Mlmap
