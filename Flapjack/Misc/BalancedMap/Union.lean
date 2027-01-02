module

public import Flapjack.Misc.BalancedMap.Insert
public import Flapjack.Misc.BalancedMap.Rotations
public import Flapjack.Misc.BalancedMap.Fold
public import Flapjack.Misc.BalancedMap.Delete

@[expose] public section

/-!
Exact port of the pinned HOL balanced-map trim and union family
(`HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml:560-760`).

`insertMax`, `insertMin`, `insertR`, the three `trim_help_*` walks, `link`,
the four `filterLt`/`filterGt` definitions, `hedgeUnion`, `union`,
`hedgeUnionWithKey`, `unionWithKey` and `unionWith` are all computable.
`link2` falls back to `glue`, and `filterWithKey`/`filter` call `link2` in
their discarded-root branch, so those three definitions use HOL's total
`ARB` transitively through `glue`'s `deleteFindMax`/`deleteFindMin` and need
`[Nonempty κ] [Nonempty ν]`.  The `delete` family (`deleteFindMax`,
`deleteFindMin`, `glue`, `delete`) lives in `Delete.lean` before this module.

`link` and `link2` recurse into one subtree of one of their two arguments
while keeping the other, and `hedgeUnion`/`hedgeUnionWithKey` recurse into
`t1`'s subtrees while trimming `t2`, so their termination measures are the
lexicographic pairs `(sizeOf l, sizeOf r)` and `(sizeOf t1, sizeOf t2)`;
HOL leaves these to its default size measure.  -/

namespace Flapjack.Misc.BalancedMap

/-- Exact port of HOL `insertMax_def` (`balanced_mapScript.sml:560-563`):
    insert at the far right, rebalancing rightwards. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "insertMax_def"]
def insertMax {κ ν : Type} (k : κ) (v : ν) : Map κ ν → Map κ ν
  | .tip => singleton k v
  | .bin _ k' v' l r => balanceR k' v' l (insertMax k v r)

/-- Exact port of HOL `insertMin_def` (`balanced_mapScript.sml:565-568`):
    insert at the far left, rebalancing leftwards. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "insertMin_def"]
def insertMin {κ ν : Type} (k : κ) (v : ν) : Map κ ν → Map κ ν
  | .tip => singleton k v
  | .bin _ k' v' l r => balanceL k' v' (insertMin k v l) r

/-- Exact port of HOL `insertR_def` (`balanced_mapScript.sml:551-558`): the
    comparator-directed insert that keeps the cached size on `Equal`. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "insertR_def"]
def insertR {κ ν : Type} (cmp : κ → κ → Ordering) (k : κ) (v : ν) :
    Map κ ν → Map κ ν
  | .tip => singleton k v
  | .bin s k' v' l r =>
      match cmp k k' with
      | .lt => balanceL k' v' (insertR cmp k v l) r
      | .gt => balanceR k' v' l (insertR cmp k v r)
      | .eq => .bin s k' v' l r

/-- Exact port of HOL `trim_help_greater_def` (`balanced_mapScript.sml:609-616`):
    drop every key at or below `lo`, keeping the cached sizes of the kept bins. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "trim_help_greater_def"]
def trimHelpGreater {κ ν γ : Type} (cmp : κ → γ → Ordering) (lo : γ) : Map κ ν → Map κ ν
  | .bin s' k v' l' r =>
      if cmp k lo = .lt ∨ cmp k lo = .eq then trimHelpGreater cmp lo r
      else .bin s' k v' l' r
  | .tip => .tip

/-- Exact port of HOL `trim_help_lesser_def` (`balanced_mapScript.sml:618-625`):
    drop every key at or above `hi`, keeping the cached sizes of the kept bins. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "trim_help_lesser_def"]
def trimHelpLesser {κ ν γ : Type} (cmp : κ → γ → Ordering) (hi : γ) : Map κ ν → Map κ ν
  | .bin s' k v' l r' =>
      if cmp k hi = .gt ∨ cmp k hi = .eq then trimHelpLesser cmp hi l
      else .bin s' k v' l r'
  | .tip => .tip

/-- Exact port of HOL `trim_help_middle_def` (`balanced_mapScript.sml:627-636`):
    drop every key outside `(lo, hi)`, keeping the cached sizes of kept bins.
    HOL's `Tip` clause writes its binders in a different order; the pattern is
    the same constant. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "trim_help_middle_def"]
def trimHelpMiddle {κ ν γ : Type} (cmp : κ → γ → Ordering) (lo hi : γ) :
    Map κ ν → Map κ ν
  | .bin s' k v' l r =>
      if cmp k lo = .lt ∨ cmp k lo = .eq then trimHelpMiddle cmp lo hi r
      else if cmp k hi = .gt ∨ cmp k hi = .eq then trimHelpMiddle cmp lo hi l
      else .bin s' k v' l r
  | .tip => .tip

/-- Exact port of HOL `trim_def` (`balanced_mapScript.sml:638-643`): select the
    trim walk from the optional bounds. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "trim_def"]
def trim {κ ν γ : Type} (cmp : κ → γ → Ordering) : Option γ → Option γ → Map κ ν → Map κ ν
  | none, none, t => t
  | some lk, none, t => trimHelpGreater cmp lk t
  | none, some hk, t => trimHelpLesser cmp hk t
  | some lk, some hk, t => trimHelpMiddle cmp lk hk t

/-- Exact port of HOL `link_def` (`balanced_mapScript.sml:645-659`): join a
    single binding with two trees, rebalancing on the cached sizes. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "link_def"]
def link {κ ν : Type} (k : κ) (v : ν) : Map κ ν → Map κ ν → Map κ ν
  | .tip, r => insertMin k v r
  | l, .tip => insertMax k v l
  | .bin sizeL ky y ly ry, .bin sizeR kz z lz rz =>
      if delta * sizeL < sizeR then
        balanceL kz z (link k v (.bin sizeL ky y ly ry) lz) rz
      else if delta * sizeR < sizeL then
        balanceR ky y ly (link k v ry (.bin sizeR kz z lz rz))
      else bin k v (.bin sizeL ky y ly ry) (.bin sizeR kz z lz rz)
termination_by l r => (sizeOf l, sizeOf r)
decreasing_by
  · simp_wf
    refine Prod.Lex.right _ ?_
    omega
  · simp_wf
    refine Prod.Lex.left _ _ ?_
    omega

/-- Exact port of HOL `link2_def` (`balanced_mapScript.sml:661-671`): merge two
    trees, falling back to `glue` when neither is much larger.  The instances
    come only through `glue`'s reviewed transitive ARB rendering. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "link2_def"
  (total_function_inhabitants := [κ, ν])]
noncomputable def link2 {κ ν : Type} [Nonempty κ] [Nonempty ν] :
    Map κ ν → Map κ ν → Map κ ν
  | l, .tip => l
  | .tip, r => r
  | .bin sizeL kx x lx rx, .bin sizeR ky y ly ry =>
      if delta * sizeL < sizeR then
        balanceL ky y (link2 (.bin sizeL kx x lx rx) ly) ry
      else if delta * sizeR < sizeL then
        balanceR kx x lx (link2 rx (.bin sizeR ky y ly ry))
      else glue (.bin sizeL kx x lx rx) (.bin sizeR ky y ly ry)
termination_by l r => (sizeOf l, sizeOf r)
decreasing_by
  · simp_wf
    refine Prod.Lex.right _ ?_
    omega
  · simp_wf
    refine Prod.Lex.left _ _ ?_
    omega

/-- Exact port of HOL `filterLt_help_def` (`balanced_mapScript.sml:673-680`):
    keep only the keys strictly below `b`, joining the kept halves with `link`. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "filterLt_help_def"]
def filterLtHelp {κ ν γ : Type} (cmp : κ → γ → Ordering) (b : γ) : Map κ ν → Map κ ν
  | .tip => .tip
  | .bin _ kx x l r =>
      match cmp kx b with
      | .lt => link kx x l (filterLtHelp cmp b r)
      | .eq => l
      | .gt => filterLtHelp cmp b l

/-- Exact port of HOL `filterLt_def` (`balanced_mapScript.sml:682-685`): apply
    the lower-bound filter only when a bound is given. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "filterLt_def"]
def filterLt {κ ν γ : Type} (cmp : κ → γ → Ordering) : Option γ → Map κ ν → Map κ ν
  | none, t => t
  | some b, t => filterLtHelp cmp b t

/-- Exact port of HOL `filterGt_help_def` (`balanced_mapScript.sml:687-694`):
    keep only the keys strictly above `b`, joining the kept halves with `link`. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "filterGt_help_def"]
def filterGtHelp {κ ν γ : Type} (cmp : γ → κ → Ordering) (b : γ) : Map κ ν → Map κ ν
  | .tip => .tip
  | .bin _ kx x l r =>
      match cmp b kx with
      | .lt => link kx x (filterGtHelp cmp b l) r
      | .eq => r
      | .gt => filterGtHelp cmp b r

/-- Exact port of HOL `filterGt_def` (`balanced_mapScript.sml:696-699`): apply
    the upper-bound filter only when a bound is given. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "filterGt_def"]
def filterGt {κ ν γ : Type} (cmp : γ → κ → Ordering) : Option γ → Map κ ν → Map κ ν
  | none, t => t
  | some b, t => filterGtHelp cmp b t

/-- Exact port of HOL `hedgeUnion_def` (`balanced_mapScript.sml:701-709`): the
    recursive merge of `t2`'s bindings into `t1`, narrowing the bounds as it
    descends `t1`. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "hedgeUnion_def"]
def hedgeUnion {κ ν : Type} (cmp : κ → κ → Ordering) (blo bhi : Option κ) :
    Map κ ν → Map κ ν → Map κ ν
  | t1, .tip => t1
  | .tip, .bin _ kx x l r => link kx x (filterGt cmp blo l) (filterLt cmp bhi r)
  | t1, .bin _ kx x .tip .tip => insertR cmp kx x t1
  | .bin _ kx x l r, t2 =>
      link kx x
        (hedgeUnion cmp blo (some kx) l (trim cmp blo (some kx) t2))
        (hedgeUnion cmp (some kx) bhi r (trim cmp (some kx) bhi t2))
termination_by t1 t2 => (sizeOf t1, sizeOf t2)
decreasing_by
  · simp_wf
    refine Prod.Lex.left _ _ ?_
    omega
  · simp_wf
    refine Prod.Lex.left _ _ ?_
    omega

/-- Exact port of HOL `union_def` (`balanced_mapScript.sml:711-715`): merge two
    trees, with `t1`'s bindings winning on equal keys. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "union_def"]
def union {κ ν : Type} (cmp : κ → κ → Ordering) : Map κ ν → Map κ ν → Map κ ν
  | .tip, t2 => t2
  | t1, .tip => t1
  | t1, t2 => hedgeUnion cmp none none t1 t2

/-- Exact port of HOL `hedgeUnionWithKey_def` (`balanced_mapScript.sml:717-726`):
    the merge that combines equal keys through `f` instead of keeping `t2`'s
    value. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "hedgeUnionWithKey_def"]
def hedgeUnionWithKey {κ ν : Type} (cmp : κ → κ → Ordering) (f : κ → ν → ν → ν)
    (blo bhi : Option κ) : Map κ ν → Map κ ν → Map κ ν
  | t1, .tip => t1
  | .tip, .bin _ kx x l r => link kx x (filterGt cmp blo l) (filterLt cmp bhi r)
  | .bin _ kx x l r, t2 =>
      let newx :=
        match lookup cmp kx t2 with
        | none => x
        | some y => f kx x y
      link kx newx
        (hedgeUnionWithKey cmp f blo (some kx) l (trim cmp blo (some kx) t2))
        (hedgeUnionWithKey cmp f (some kx) bhi r (trim cmp (some kx) bhi t2))
termination_by t1 t2 => (sizeOf t1, sizeOf t2)
decreasing_by
  · simp_wf
    refine Prod.Lex.left _ _ ?_
    omega
  · simp_wf
    refine Prod.Lex.left _ _ ?_
    omega

/-- Exact port of HOL `unionWithKey_def` (`balanced_mapScript.sml:728-732`). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "unionWithKey_def"]
def unionWithKey {κ ν : Type} (cmp : κ → κ → Ordering) (f : κ → ν → ν → ν) :
    Map κ ν → Map κ ν → Map κ ν
  | .tip, t2 => t2
  | t1, .tip => t1
  | t1, t2 => hedgeUnionWithKey cmp f none none t1 t2

/-- Exact port of HOL `unionWith_def` (`balanced_mapScript.sml:734-735`). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "unionWith_def"]
def unionWith {κ ν : Type} (cmp : κ → κ → Ordering) (f : ν → ν → ν) :
    Map κ ν → Map κ ν → Map κ ν :=
  unionWithKey cmp (fun _ x y => f x y)

/-- Exact port of HOL `filterWithKey_def` (`balanced_mapScript.sml:737-743`):
    keep the bindings satisfying `f`, joining the kept halves with `link` and
    the discarded splits with `link2`.  The instances come only through
    `link2`'s reviewed transitive ARB rendering. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "filterWithKey_def"
  (total_function_inhabitants := [κ, ν])]
noncomputable def filterWithKey {κ ν : Type} [Nonempty κ] [Nonempty ν]
    (f : κ → ν → Bool) : Map κ ν → Map κ ν
  | .tip => .tip
  | .bin _ kx x l r =>
      let l' := filterWithKey f l
      let r' := filterWithKey f r
      if f kx x then link kx x l' r' else link2 l' r'

/-- Exact port of HOL `filter_def` (`balanced_mapScript.sml:745-746`).  The
    instances come only through `filterWithKey`'s reviewed rendering. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "filter_def"
  (total_function_inhabitants := [κ, ν])]
noncomputable def filter {κ ν : Type} [Nonempty κ] [Nonempty ν]
    (f : ν → Bool) : Map κ ν → Map κ ν :=
  filterWithKey (fun _ x => f x)

end Flapjack.Misc.BalancedMap
