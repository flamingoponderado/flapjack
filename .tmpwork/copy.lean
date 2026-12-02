import Flapjack.Misc.Sptree.CopyShape
namespace Flapjack

open Classical

private theorem sptDomain_eq_pointwise {α β : Type} {t1 : Spt α} {t2 : Spt β}
    (h : sptDomain t1 = sptDomain t2) (k : Nat) : sptMem k t1 ↔ sptMem k t2 :=
  Iff.of_eq (congrFun h k)

private theorem sptDomain_false_pointwise {α : Type} {t : Spt α}
    (h : sptDomain t = (fun _ => False)) (k : Nat) : ¬ sptMem k t :=
  (Iff.of_eq (congrFun h k)).mp

private theorem sptDomain_ln {α : Type} :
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

private theorem sptEqShape_copyShape_emptyDomain {α β : Type} (s : Spt β)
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
      have hl := sptDomain_bn_empty_left l r (by rw [← h, sptDomain_ln])
      have hr := sptDomain_bn_empty_right l r (by rw [← h, sptDomain_ln])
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
      have h' : sptDomain (.bn u1 u2) = (fun _ => False) := by rw [h, sptDomain_ln]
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
