module

public import Flapjack.Misc.Sptree

@[expose] public section

namespace Flapjack

/-- Literal indexed Spt traversal. The root receives the current index;
the left and right children receive respectively twice and once `lrNext`.
The source smart constructors normalize even malformed input trees.
This definition does not require well-formedness or restrict either payload. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "mapi0_def"]
def sptMapi0 {α β : Type} (f : Nat → α → β) (index : Nat) : Spt α → Spt β
  | .ln => .ln
  | .ls value => .ls (f index value)
  | .bn left right =>
      let inc := lrNext index
      sptMkBN (sptMapi0 f (index + 2 * inc) left)
        (sptMapi0 f (index + inc) right)
  | .bs left value right =>
      let inc := lrNext index
      sptMkBS (sptMapi0 f (index + 2 * inc) left) (f index value)
        (sptMapi0 f (index + inc) right)

/-- Literal indexed map starting at source index zero. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "mapi_def"]
def sptMapi {α β : Type} (f : Nat → α → β) (tree : Spt α) : Spt β :=
  sptMapi0 f 0 tree

/-- Flapjack infrastructure: `mk_BN` collapses only when both children are
`LN`, so it preserves the summed stored-value count. -/
private theorem sptSize_mkBN {α : Type} (l r : Spt α) :
    sptSize (sptMkBN l r) = sptSize l + sptSize r := by
  cases l
  all_goals cases r
  all_goals simp [sptMkBN]

/-- Flapjack infrastructure: `mk_BS` collapses only when both children are
`LN`, so it preserves the summed count plus the root value. -/
private theorem sptSize_mkBS {α : Type} (l : Spt α) (v : α) (r : Spt α) :
    sptSize (sptMkBS l v r) = sptSize l + sptSize r + 1 := by
  cases l
  all_goals cases r
  all_goals simp [sptMkBS]

/-- Flapjack infrastructure: the indexed traversal preserves the stored-value
count at every starting index. -/
private theorem sptSize_sptMapi0 {α β : Type} (f : Nat → α → β) :
    ∀ (index : Nat) (t : Spt α), sptSize (sptMapi0 f index t) = sptSize t := by
  intro index t
  induction t generalizing index with
  | ln => rfl
  | ls v => rfl
  | bn l r ihl ihr => simp only [sptMapi0, sptSize_mkBN, sptSize_bn, ihl, ihr]
  | bs l v r ihl ihr => simp only [sptMapi0, sptSize_mkBS, sptSize_bs, ihl, ihr]

/-- Exact HOL `size_mapi` (`sptreeScript.sml:2325-2329`): the indexed map
    preserves the stored-value count. HOL derives it from `size_domain`. -/
@[simp, hol "hol4/src/finite_maps/sptreeScript.sml" "size_mapi"]
theorem sptSize_mapi {α β : Type} (f : Nat → α → β) (t : Spt α) :
    sptSize (sptMapi f t) = sptSize t := by
  simp only [sptMapi, sptSize_sptMapi0]

end Flapjack
