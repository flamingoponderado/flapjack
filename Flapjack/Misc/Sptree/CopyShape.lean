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

/-- Original `domain_EMPTY_lookup`: an empty domain has no defined lookup.
    HOL declares it `[local]`. -/
@[hol "cakeml/misc/miscScript.sml" "domain_EMPTY_lookup"]
theorem sptDomain_empty_lookup {α : Type} (t : Spt α)
    (h : sptDomain t = (fun _ => False)) (n : Nat) : sptLookup n t = none := by
  have h' := congrFun h n
  unfold sptDomain at h'
  cases hl : sptLookup n t with
  | none => rfl
  | some v =>
      rw [hl] at h'
      simp at h'

/-- Original `lookup_copy_shape_LN`: copying the empty tree never produces a
    value.  HOL declares it `[local]`. -/
@[hol "cakeml/misc/miscScript.sml" "lookup_copy_shape_LN"]
theorem sptLookup_copyShape_ln {α β : Type} (t : Spt β) (n : Nat) :
    sptLookup n (sptCopyShape (.ln : Spt α) t) = none := by
  induction t generalizing n with
  | ln => rfl
  | ls v => rfl
  | bn l r ihl ihr =>
      simp only [sptCopyShape]
      by_cases h0 : n = 0
      · simp [sptLookup, h0]
      · by_cases h2 : n % 2 = 0
        · simp only [sptLookup, ite_eq_right h0, ite_eq_left h2]
          exact ihl _
        · simp only [sptLookup, ite_eq_right h0, ite_eq_right h2]
          exact ihr _
  | bs l v r _ _ => rfl

/-- An empty domain on `BN u1 u2` empties the domain of its left child. -/
private theorem sptLookup_left_none {α : Type} (u1 u2 : Spt α)
    (h : sptDomain (.bn u1 u2) = (fun _ => False)) (m : Nat) :
    sptLookup m u1 = none := by
  have hk := sptDomain_empty_lookup (.bn u1 u2) h (2 * m + 2)
  have h0 : 2 * m + 2 ≠ 0 := by omega
  have h2 : (2 * m + 2) % 2 = 0 := by omega
  simp only [sptLookup, ite_eq_right h0, ite_eq_left h2] at hk
  have he : (2 * m + 2 - 1) / 2 = m := by omega
  rwa [he] at hk

/-- An empty domain on `BN u1 u2` empties the domain of its right child. -/
private theorem sptLookup_right_none {α : Type} (u1 u2 : Spt α)
    (h : sptDomain (.bn u1 u2) = (fun _ => False)) (m : Nat) :
    sptLookup m u2 = none := by
  have hk := sptDomain_empty_lookup (.bn u1 u2) h (2 * m + 1)
  have h0 : 2 * m + 1 ≠ 0 := by omega
  have h2 : (2 * m + 1) % 2 ≠ 0 := by omega
  simp only [sptLookup, ite_eq_right h0, ite_eq_right h2] at hk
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
            · simp only [sptLookup, ite_eq_right h0, ite_eq_left h2]
              exact sptLookup_copyShape_ln a _
            · simp only [sptLookup, ite_eq_right h0, ite_eq_right h2]
              exact sptLookup_copyShape_ln b _
  | bn u1 u2 ihu1 ihu2 =>
      cases t2 with
      | ln =>
          simp only [sptCopyShape]
          by_cases hd : sptDomain (.bn u1 u2) = (fun _ => False)
          · rw [ite_eq_left hd]
            exact (sptDomain_empty_lookup _ hd n).symm
          · rw [ite_eq_right hd]
      | ls y => rfl
      | bn a b =>
          simp only [sptCopyShape]
          by_cases h0 : n = 0
          · simp [sptLookup, h0]
          · by_cases h2 : n % 2 = 0
            · simp only [sptLookup, ite_eq_right h0, ite_eq_left h2]
              exact ihu1 a _
            · simp only [sptLookup, ite_eq_right h0, ite_eq_right h2]
              exact ihu2 b _
      | bs a y b => rfl
  | bs u1 x u2 ihu1 ihu2 =>
      cases t2 with
      | ln => rfl
      | ls y =>
          simp only [sptCopyShape]
          by_cases hd : sptDomain (.bn u1 u2) = (fun _ => False)
          · rw [ite_eq_left hd]
            by_cases h0 : n = 0
            · simp [sptLookup, h0]
            · by_cases h2 : n % 2 = 0
              · simp only [sptLookup, ite_eq_right h0, ite_eq_left h2]
                exact (sptLookup_left_none u1 u2 hd _).symm
              · simp only [sptLookup, ite_eq_right h0, ite_eq_right h2]
                exact (sptLookup_right_none u1 u2 hd _).symm
          · rw [ite_eq_right hd]
      | bn a b => rfl
      | bs a y b =>
          simp only [sptCopyShape]
          by_cases h0 : n = 0
          · simp [sptLookup, h0]
          · by_cases h2 : n % 2 = 0
            · simp only [sptLookup, ite_eq_right h0, ite_eq_left h2]
              exact ihu1 a _
            · simp only [sptLookup, ite_eq_right h0, ite_eq_right h2]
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

private theorem sptDomain_eq_pointwise {α β : Type} {t1 : Spt α} {t2 : Spt β}
    (h : sptDomain t1 = sptDomain t2) (k : Nat) : sptMem k t1 ↔ sptMem k t2 :=
  Iff.of_eq (congrFun h k)

private theorem sptDomain_false_pointwise {α : Type} {t : Spt α}
    (h : sptDomain t = (fun _ => False)) (k : Nat) : ¬ sptMem k t :=
  (Iff.of_eq (congrFun h k)).mp

private theorem sptDomain_ln_false {α : Type} :
    sptDomain (.ln : Spt α) = (fun _ => False) := by
  funext k
  simp [sptDomain, sptLookup]

private theorem sptMem_zero_bn {α : Type} (l r : Spt α) : ¬ sptMem 0 (.bn l r) := by
  rw [sptMem_bn]
  rintro (⟨m, _, he⟩ | ⟨m, _, he⟩)
  · omega
  · omega

private theorem sptMem_zero_bs {α : Type} (l : Spt α) (v : α) (r : Spt α) :
    sptMem 0 (.bs l v r) := by
  rw [sptMem_bs]
  exact Or.inl rfl

private theorem sptMem_bn_left {α : Type} (l r : Spt α) (m : Nat) :
    sptMem (2 * m + 2) (.bn l r) ↔ sptMem m l := by
  rw [sptMem_bn]
  constructor
  · rintro (⟨m', hm', he⟩ | ⟨m', _, he⟩)
    · have heq : m' = m := by omega
      subst heq
      exact hm'
    · omega
  · intro hm
    exact Or.inl ⟨m, hm, rfl⟩

private theorem sptMem_bn_right {α : Type} (l r : Spt α) (m : Nat) :
    sptMem (2 * m + 1) (.bn l r) ↔ sptMem m r := by
  rw [sptMem_bn]
  constructor
  · rintro (⟨m', _, he⟩ | ⟨m', hm', he⟩)
    · omega
    · have heq : m' = m := by omega
      subst heq
      exact hm'
  · intro hm
    exact Or.inr ⟨m, hm, rfl⟩

private theorem sptMem_bs_left {α : Type} (l : Spt α) (v : α) (r : Spt α) (m : Nat) :
    sptMem (2 * m + 2) (.bs l v r) ↔ sptMem m l := by
  rw [sptMem_bs]
  constructor
  · rintro (h0 | ⟨m', hm', he⟩ | ⟨m', _, he⟩)
    · omega
    · have heq : m' = m := by omega
      subst heq
      exact hm'
    · omega
  · intro hm
    exact Or.inr (Or.inl ⟨m, hm, rfl⟩)

private theorem sptMem_bs_right {α : Type} (l : Spt α) (v : α) (r : Spt α) (m : Nat) :
    sptMem (2 * m + 1) (.bs l v r) ↔ sptMem m r := by
  rw [sptMem_bs]
  constructor
  · rintro (h0 | ⟨m', _, he⟩ | ⟨m', hm', he⟩)
    · omega
    · omega
    · have heq : m' = m := by omega
      subst heq
      exact hm'
  · intro hm
    exact Or.inr (Or.inr ⟨m, hm, rfl⟩)

private theorem sptDomain_bn_empty_left {α : Type} (l r : Spt α)
    (h : sptDomain (.bn l r) = (fun _ => False)) :
    sptDomain l = (fun _ => False) := by
  funext m
  apply propext
  constructor
  · intro hm
    exact sptDomain_false_pointwise h (2 * m + 2) ((sptMem_bn_left l r m).mpr hm)
  · intro hf
    exact hf.elim

private theorem sptDomain_bn_empty_right {α : Type} (l r : Spt α)
    (h : sptDomain (.bn l r) = (fun _ => False)) :
    sptDomain r = (fun _ => False) := by
  funext m
  apply propext
  constructor
  · intro hm
    exact sptDomain_false_pointwise h (2 * m + 1) ((sptMem_bn_right l r m).mpr hm)
  · intro hf
    exact hf.elim

private theorem sptDomain_bn_bn_left {α β : Type} {l1 r1 : Spt α} {l2 r2 : Spt β}
    (h : sptDomain (.bn l1 r1) = sptDomain (.bn l2 r2)) :
    sptDomain l1 = sptDomain l2 := by
  funext m
  have hp := sptDomain_eq_pointwise h (2 * m + 2)
  rw [sptMem_bn_left, sptMem_bn_left] at hp
  exact propext hp

private theorem sptDomain_bn_bn_right {α β : Type} {l1 r1 : Spt α} {l2 r2 : Spt β}
    (h : sptDomain (.bn l1 r1) = sptDomain (.bn l2 r2)) :
    sptDomain r1 = sptDomain r2 := by
  funext m
  have hp := sptDomain_eq_pointwise h (2 * m + 1)
  rw [sptMem_bn_right, sptMem_bn_right] at hp
  exact propext hp

private theorem sptDomain_bs_bs_left {α β : Type} {u1 : Spt α} {x : α} {u2 : Spt α}
    {t1 : Spt β} {y : β} {t2 : Spt β}
    (h : sptDomain (.bs u1 x u2) = sptDomain (.bs t1 y t2)) :
    sptDomain u1 = sptDomain t1 := by
  funext m
  have hp := sptDomain_eq_pointwise h (2 * m + 2)
  rw [sptMem_bs_left, sptMem_bs_left] at hp
  exact propext hp

private theorem sptDomain_bs_bs_right {α β : Type} {u1 : Spt α} {x : α} {u2 : Spt α}
    {t1 : Spt β} {y : β} {t2 : Spt β}
    (h : sptDomain (.bs u1 x u2) = sptDomain (.bs t1 y t2)) :
    sptDomain u2 = sptDomain t2 := by
  funext m
  have hp := sptDomain_eq_pointwise h (2 * m + 1)
  rw [sptMem_bs_right, sptMem_bs_right] at hp
  exact propext hp

private theorem sptDomain_ls_bs_left {α β : Type} {x : α} {v : β} {l r : Spt β}
    (h : sptDomain (.ls x) = sptDomain (.bs l v r)) :
    sptDomain l = (fun _ => False) := by
  funext m
  apply propext
  constructor
  · intro hm
    have hp := sptDomain_eq_pointwise h (2 * m + 2)
    rw [sptMem_ls, sptMem_bs_left] at hp
    exact absurd (hp.mpr hm) (by omega)
  · intro hf
    exact hf.elim

private theorem sptDomain_ls_bs_right {α β : Type} {x : α} {v : β} {l r : Spt β}
    (h : sptDomain (.ls x) = sptDomain (.bs l v r)) :
    sptDomain r = (fun _ => False) := by
  funext m
  apply propext
  constructor
  · intro hm
    have hp := sptDomain_eq_pointwise h (2 * m + 1)
    rw [sptMem_ls, sptMem_bs_right] at hp
    exact absurd (hp.mpr hm) (by omega)
  · intro hf
    exact hf.elim

private theorem sptDomain_bs_ls_bn_empty {α β : Type} {u1 : Spt α} {x : α} {u2 : Spt α}
    {y : β} (h : sptDomain (.bs u1 x u2) = sptDomain (.ls y)) :
    sptDomain (.bn u1 u2) = (fun _ => False) := by
  have h1 : ∀ m, ¬ sptMem m u1 := by
    intro m
    have hp := sptDomain_eq_pointwise h (2 * m + 2)
    rw [sptMem_bs_left, sptMem_ls] at hp
    intro hm
    exact absurd (hp.mp hm) (by omega)
  have h2 : ∀ m, ¬ sptMem m u2 := by
    intro m
    have hp := sptDomain_eq_pointwise h (2 * m + 1)
    rw [sptMem_bs_right, sptMem_ls] at hp
    intro hm
    exact absurd (hp.mp hm) (by omega)
  funext m
  apply propext
  constructor
  · intro hm
    change sptMem m (.bn u1 u2) at hm
    rw [sptMem_bn] at hm
    rcases hm with ⟨m', hm', _⟩ | ⟨m', hm', _⟩
    · exact absurd hm' (h1 m')
    · exact absurd hm' (h2 m')
  · intro hf
    exact hf.elim

/-- Original `eq_shape_copy_shape`: copying the empty tree over a tree with an
    empty domain preserves the shape.  HOL declares it `[local]`. -/
@[hol "cakeml/misc/miscScript.sml" "eq_shape_copy_shape"]
theorem sptEqShape_copyShape_emptyDomain {α β : Type} (s : Spt β)
    (h : sptDomain s = (fun _ => False)) :
    sptEqShape (sptCopyShape (.ln : Spt α) s) s = true := by
  induction s with
  | ln => rfl
  | ls v =>
    exfalso
    exact sptDomain_false_pointwise h 0 (by simp [sptMem_ls])
  | bn l r ihl ihr =>
    have hl := sptDomain_bn_empty_left l r h
    have hr := sptDomain_bn_empty_right l r h
    simp [sptCopyShape, sptEqShape, ihl hl, ihr hr]
  | bs u1 v u2 _ _ =>
    exfalso
    exact sptDomain_false_pointwise h 0 (sptMem_zero_bs u1 v u2)

/-- Exact HOL `shape_eq_copy_shape` (`cakeml/misc/miscScript.sml:3937`):
copying `t2`'s shape onto `t1` preserves `t2`'s shape when the domains agree. -/
@[hol "cakeml/misc/miscScript.sml" "shape_eq_copy_shape"]
theorem sptEqShape_copyShape {α β : Type} (t1 : Spt α) (t2 : Spt β)
    (h : sptDomain t1 = sptDomain t2) :
    sptEqShape (sptCopyShape t1 t2) t2 = true := by
  induction t1 generalizing t2 with
  | ln =>
    cases t2 with
    | ln => rfl
    | ls v =>
      have h0 := sptDomain_eq_pointwise h 0
      simp at h0
    | bn l r =>
      have hl := sptDomain_bn_empty_left l r (by rw [← h, sptDomain_ln_false])
      have hr := sptDomain_bn_empty_right l r (by rw [← h, sptDomain_ln_false])
      simp [sptCopyShape, sptEqShape, sptEqShape_copyShape_emptyDomain l hl,
        sptEqShape_copyShape_emptyDomain r hr]
    | bs u1 v u2 =>
      have h0 := sptDomain_eq_pointwise h 0
      simp [sptMem_zero_bs] at h0
  | ls x =>
    cases t2 with
    | ln =>
      have h0 := sptDomain_eq_pointwise h 0
      simp at h0
    | ls v => rfl
    | bn l r =>
      have h0 := sptDomain_eq_pointwise h 0
      simp [sptMem_zero_bn] at h0
    | bs l v r =>
      have hl := sptDomain_ls_bs_left h
      have hr := sptDomain_ls_bs_right h
      simp [sptCopyShape, sptEqShape, sptEqShape_copyShape_emptyDomain l hl,
        sptEqShape_copyShape_emptyDomain r hr]
  | bn u1 u2 ihl ihr =>
    cases t2 with
    | ln =>
      have h' : sptDomain (.bn u1 u2) = (fun _ => False) := by rw [h, sptDomain_ln_false]
      simp [sptCopyShape, h', sptEqShape]
    | ls v =>
      have h0 := sptDomain_eq_pointwise h 0
      simp [sptMem_zero_bn] at h0
    | bn l r =>
      have hl := sptDomain_bn_bn_left h
      have hr := sptDomain_bn_bn_right h
      simp [sptCopyShape, sptEqShape, ihl l hl, ihr r hr]
    | bs l v r =>
      have h0 := sptDomain_eq_pointwise h 0
      simp [sptMem_zero_bn, sptMem_zero_bs] at h0
  | bs u1 x u2 ihl ihr =>
    cases t2 with
    | ln =>
      have h0 := sptDomain_eq_pointwise h 0
      simp [sptMem_zero_bs] at h0
    | ls y =>
      have h' := sptDomain_bs_ls_bn_empty h
      simp [sptCopyShape, h', sptEqShape]
    | bn l r =>
      have h0 := sptDomain_eq_pointwise h 0
      simp [sptMem_zero_bs, sptMem_zero_bn] at h0
    | bs l y r =>
      have hl := sptDomain_bs_bs_left h
      have hr := sptDomain_bs_bs_right h
      simp [sptCopyShape, sptEqShape, ihl l hl, ihr r hr]

end Flapjack
