module

public import Flapjack.Misc.Sptree.Range
public import Mathlib.Tactic

@[expose] public section

/-!
# HOL `copy_shape` and its lookup and domain theorems

HOL `cakeml/misc/miscScript.sml:3902 copy_shape_def` copies the *shape* of a
second tree onto the values of a first tree: a first-tree value survives only
where the second tree has a leaf or branch of the matching kind.  `copy_shape`
takes the two trees at independent value types (`'a spt` and `'b spt`) and
returns an `'a spt`, which `sptCopyShape` keeps as two independent type
parameters.

Two renderings are worth recording.  First, HOL's `domain t` is the
`num -> bool` predicate of the tree domain, so `sptDomain` (the lookup-based
predicate of `Flapjack/Misc/Sptree.lean`) is the reviewed counterpart and
`domain t = ∅` is `sptDomain t = fun _ => False`; the two `if` clauses of the
definition therefore need the classical decidability of a predicate equality,
which is why `sptCopyShape` is `noncomputable`.  Second, HOL's `isEmpty` is an
overload for `fun t => t = LN` (`HOL/src/finite_maps/sptreeScript.sml:37`), so
the typed capture prints the four `copy_shape … = LN` clauses as
`isEmpty (copy_shape …)`; they are the same equations.

`lookup_copy_shape` says every lookup of the first tree survives the copy, and
`eq_shape_IMP_domain` says two trees of the same shape have the same domain.
The latter is proved through the membership characterisations `sptMem_bn` and
`sptMem_bs` of the recursive domain clauses, since `sptDomain` is lookup-based.
-/

namespace Flapjack

open Classical

/-- Exact HOL `copy_shape_def` (`cakeml/misc/miscScript.sml:3902`), with the
sixteen clauses in source order. -/
@[hol "cakeml/misc/miscScript.sml" "copy_shape_def"]
noncomputable def sptCopyShape {α β : Type} : Spt α → Spt β → Spt α
  | .ln, .ln => .ln
  | .ln, .ls _ => .ln
  | .ln, .bn t1 t2 => .bn (sptCopyShape .ln t1) (sptCopyShape .ln t2)
  | .ln, .bs _ _ _ => .ln
  | .ls x, .ln => .ls x
  | .ls x, .ls _ => .ls x
  | .ls x, .bn _ _ => .ls x
  | .ls x, .bs t1 _ t2 => .bs (sptCopyShape .ln t1) x (sptCopyShape .ln t2)
  | .bn u1 u2, .ln =>
      if sptDomain (.bn u1 u2) = (fun _ => False) then .ln else .bn u1 u2
  | .bn u1 u2, .ls _ => .bn u1 u2
  | .bn u1 u2, .bn t1 t2 => .bn (sptCopyShape u1 t1) (sptCopyShape u2 t2)
  | .bn u1 u2, .bs _ _ _ => .bn u1 u2
  | .bs u1 x u2, .ln => .bs u1 x u2
  | .bs u1 x u2, .ls _ =>
      if sptDomain (.bn u1 u2) = (fun _ => False) then .ls x else .bs u1 x u2
  | .bs u1 x u2, .bn _ _ => .bs u1 x u2
  | .bs u1 x u2, .bs t1 _ t2 =>
      .bs (sptCopyShape u1 t1) x (sptCopyShape u2 t2)

/-- An empty domain has no defined lookup.  HOL proves this as the `[local]`
`domain_EMPTY_lookup`; it is a private step here. -/
private theorem sptDomain_empty_lookup {α : Type} (t : Spt α)
    (h : sptDomain t = (fun _ => False)) (n : Nat) : sptLookup n t = none := by
  have h' := congrFun h n
  unfold sptDomain at h'
  cases hl : sptLookup n t with
  | none => rfl
  | some v =>
      rw [hl] at h'
      simp at h'

/-- Copying the empty tree never produces a value. -/
private theorem sptLookup_copyShape_ln {α β : Type} (t : Spt β) (n : Nat) :
    sptLookup n (sptCopyShape (.ln : Spt α) t) = none := by
  induction t generalizing n with
  | ln => rfl
  | ls v => rfl
  | bn l r ihl ihr =>
      simp only [sptCopyShape]
      by_cases h0 : n = 0
      · simp [sptLookup, h0]
      · by_cases h2 : n % 2 = 0
        · simp only [sptLookup, if_neg h0, if_pos h2]
          exact ihl _
        · simp only [sptLookup, if_neg h0, if_neg h2]
          exact ihr _
  | bs l v r _ _ => rfl

/-- An empty domain on `BN u1 u2` empties the domain of its left child. -/
private theorem sptLookup_left_none {α : Type} (u1 u2 : Spt α)
    (h : sptDomain (.bn u1 u2) = (fun _ => False)) (m : Nat) :
    sptLookup m u1 = none := by
  have hk := sptDomain_empty_lookup (.bn u1 u2) h (2 * m + 2)
  have h0 : 2 * m + 2 ≠ 0 := by omega
  have h2 : (2 * m + 2) % 2 = 0 := by omega
  simp only [sptLookup, if_neg h0, if_pos h2] at hk
  have he : (2 * m + 2 - 1) / 2 = m := by omega
  rwa [he] at hk

/-- An empty domain on `BN u1 u2` empties the domain of its right child. -/
private theorem sptLookup_right_none {α : Type} (u1 u2 : Spt α)
    (h : sptDomain (.bn u1 u2) = (fun _ => False)) (m : Nat) :
    sptLookup m u2 = none := by
  have hk := sptDomain_empty_lookup (.bn u1 u2) h (2 * m + 1)
  have h0 : 2 * m + 1 ≠ 0 := by omega
  have h2 : (2 * m + 1) % 2 ≠ 0 := by omega
  simp only [sptLookup, if_neg h0, if_neg h2] at hk
  have he : (2 * m + 1 - 1) / 2 = m := by omega
  rwa [he] at hk

/-- Original `lookup_copy_shape`: copying the shape of `t2` onto `t1` keeps
every lookup of `t1`. -/
@[hol "cakeml/misc/miscScript.sml" "lookup_copy_shape"]
theorem sptLookup_copyShape {α β : Type} (t1 : Spt α) (t2 : Spt β) (n : Nat) :
    sptLookup n (sptCopyShape t1 t2) = sptLookup n t1 := by
  induction t1 generalizing t2 n with
  | ln => exact sptLookup_copyShape_ln t2 n
  | ls x =>
      cases t2 with
      | ln => rfl
      | ls y => rfl
      | bn a b => rfl
      | bs a y b =>
          simp only [sptCopyShape]
          by_cases h0 : n = 0
          · simp [sptLookup, h0]
          · by_cases h2 : n % 2 = 0
            · simp only [sptLookup, if_neg h0, if_pos h2]
              exact sptLookup_copyShape_ln a _
            · simp only [sptLookup, if_neg h0, if_neg h2]
              exact sptLookup_copyShape_ln b _
  | bn u1 u2 ihu1 ihu2 =>
      cases t2 with
      | ln =>
          simp only [sptCopyShape]
          by_cases hd : sptDomain (.bn u1 u2) = (fun _ => False)
          · rw [if_pos hd]
            exact (sptDomain_empty_lookup _ hd n).symm
          · rw [if_neg hd]
      | ls y => rfl
      | bn a b =>
          simp only [sptCopyShape]
          by_cases h0 : n = 0
          · simp [sptLookup, h0]
          · by_cases h2 : n % 2 = 0
            · simp only [sptLookup, if_neg h0, if_pos h2]
              exact ihu1 a _
            · simp only [sptLookup, if_neg h0, if_neg h2]
              exact ihu2 b _
      | bs a y b => rfl
  | bs u1 x u2 ihu1 ihu2 =>
      cases t2 with
      | ln => rfl
      | ls y =>
          simp only [sptCopyShape]
          by_cases hd : sptDomain (.bn u1 u2) = (fun _ => False)
          · rw [if_pos hd]
            by_cases h0 : n = 0
            · simp [sptLookup, h0]
            · by_cases h2 : n % 2 = 0
              · simp only [sptLookup, if_neg h0, if_pos h2]
                exact (sptLookup_left_none u1 u2 hd _).symm
              · simp only [sptLookup, if_neg h0, if_neg h2]
                exact (sptLookup_right_none u1 u2 hd _).symm
          · rw [if_neg hd]
      | bn a b => rfl
      | bs a y b =>
          simp only [sptCopyShape]
          by_cases h0 : n = 0
          · simp [sptLookup, h0]
          · by_cases h2 : n % 2 = 0
            · simp only [sptLookup, if_neg h0, if_pos h2]
              exact ihu1 a _
            · simp only [sptLookup, if_neg h0, if_neg h2]
              exact ihu2 b _

/-- Original `eq_shape_IMP_domain`: two trees of the same shape have the same
domain. -/
@[hol "cakeml/misc/miscScript.sml" "eq_shape_IMP_domain"]
theorem sptEqShape_domain {α β : Type} (t1 : Spt α) (t2 : Spt β)
    (h : sptEqShape t1 t2 = true) : sptDomain t1 = sptDomain t2 := by
  funext k
  induction t1 generalizing t2 k with
  | ln =>
      cases t2 with
      | ln => rfl
      | ls _ => simp [sptEqShape] at h
      | bn _ _ => simp [sptEqShape] at h
      | bs _ _ _ => simp [sptEqShape] at h
  | ls v =>
      cases t2 with
      | ln => simp [sptEqShape] at h
      | ls _ =>
          by_cases h0 : k = 0
          · simp [sptDomain, sptLookup, h0]
          · simp [sptDomain, sptLookup, h0]
      | bn _ _ => simp [sptEqShape] at h
      | bs _ _ _ => simp [sptEqShape] at h
  | bn l r ihl ihr =>
      cases t2 with
      | ln => simp [sptEqShape] at h
      | ls _ => simp [sptEqShape] at h
      | bn a b =>
          simp only [sptEqShape, Bool.and_eq_true] at h
          obtain ⟨ha, hb⟩ := h
          have e1 : ∀ m, sptMem m l = sptMem m a := fun m => ihl a ha m
          have e2 : ∀ m, sptMem m r = sptMem m b := fun m => ihr b hb m
          show sptMem k (.bn l r) = sptMem k (.bn a b)
          rw [sptMem_bn, sptMem_bn]
          simp only [e1, e2]
      | bs _ _ _ => simp [sptEqShape] at h
  | bs l v r ihl ihr =>
      cases t2 with
      | ln => simp [sptEqShape] at h
      | ls _ => simp [sptEqShape] at h
      | bn _ _ => simp [sptEqShape] at h
      | bs a y b =>
          simp only [sptEqShape, Bool.and_eq_true] at h
          obtain ⟨ha, hb⟩ := h
          have e1 : ∀ m, sptMem m l = sptMem m a := fun m => ihl a ha m
          have e2 : ∀ m, sptMem m r = sptMem m b := fun m => ihr b hb m
          show sptMem k (.bs l v r) = sptMem k (.bs a y b)
          rw [sptMem_bs, sptMem_bs]
          simp only [e1, e2]

end Flapjack
