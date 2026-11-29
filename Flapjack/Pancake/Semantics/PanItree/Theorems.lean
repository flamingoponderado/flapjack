module

public import Flapjack.Pancake.Semantics.PanItree.Handlers

@[expose] public section

/-!
# `pan_itreeSem`: the `FUNPOW Tau` observations

HOL `pan_itreeSemScript.sml:849-955` proves the `FUNPOW Tau` bookkeeping used
by the `mrec` theorems: when a `Tau`-iterated tree is observed to be a `Ret`
or a `Vis`, the iteration counts compare and the source tree is the
corresponding iteration of that observation.

Lean renders HOL's `FUNPOW Tau n t` as the iterate `(tau^[n]) t` and HOL's
library facts `FUNPOW_min_cancel`/`FUNPOW_eq_elim`/`FUNPOW_SUC`/`FUNPOW_ADD`
as `Function.iterate_add_apply` plus `Nat.sub_add_cancel`/`omega`.  The
observations are the reviewed path-function carrier's `itree_11`/`itree_distinct`
injectivity and disjointness lemmas.
-/

namespace Flapjack

/-- HOL `FUNPOW_Ret_simp2` (`pan_itreeSemScript.sml:897-902`): a `Tau`
    iteration equals a `Ret` exactly when the count is zero.  As in the typed
    capture the two conjuncts carry independent answer/event types (only the
    result type `γ` is shared). -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "FUNPOW_Ret_simp2" 897]
theorem holFunpowRetEq {α β γ δ ε : Type} (x r : γ) (n : Nat) :
    ((tau^[n]) (ret x : HolItree α β γ) = (ret r : HolItree α β γ) ↔ n = 0 ∧ x = r) ∧
    ((ret r : HolItree δ ε γ) = (tau^[n]) (ret x : HolItree δ ε γ) ↔ n = 0 ∧ r = x) := by
  constructor
  · cases n with
    | zero => simp [itree_11.1]
    | succ k =>
        rw [Function.iterate_succ_apply']
        constructor
        · intro h
          exact absurd h.symm (itree_distinct.1 r ((tau^[k]) (ret x)))
        · intro h
          exact absurd h.1 (Nat.succ_ne_zero k)
  · cases n with
    | zero => simp [itree_11.1]
    | succ k =>
        rw [Function.iterate_succ_apply']
        constructor
        · intro h
          exact absurd h (itree_distinct.1 r ((tau^[k]) (ret x)))
        · intro h
          exact absurd h.1 (Nat.succ_ne_zero k)

/-! ### `Tau`-iteration helpers

HOL's `FUNPOW_min_cancel` (`FUNPOW f (m-n) (FUNPOW f n t) = FUNPOW f m t` for
`n ≤ m`) and `FUNPOW_eq_elim` (iteration is injective in its argument) are
rendered with `Function.iterate_add_apply` and a small induction. -/

/-- HOL `FUNPOW_eq_elim` for `Tau`: iterating `Tau` is injective in its
    argument. -/
theorem holTauIterateInj {α ε ρ : Type} (n : Nat) (t u : HolItree α ε ρ) :
    (tau^[n]) t = (tau^[n]) u ↔ t = u := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', itree_11.2.1, ih]

/-- HOL `FUNPOW_min_cancel`: `Tau` iterations compose. -/
theorem holTauIterateCancel {α ε ρ : Type} (t : HolItree α ε ρ) (a b : Nat) :
    (tau^[a]) ((tau^[b]) t) = (tau^[a + b]) t := by
  rw [Function.iterate_add_apply]

/-- HOL `FUNPOW_Tau_Ret_eq_simp` (`pan_itreeSemScript.sml:871-883`): two `Tau`
    iterations of `Ret`s are equal exactly when the counts and payloads
    match. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "FUNPOW_Tau_Ret_eq_simp" 871]
theorem holFunpowTauRetEq {α β γ : Type} (x y : γ) (n m : Nat) :
    ((tau^[n]) (ret x : HolItree α β γ) = (tau^[m]) (ret y : HolItree α β γ) ↔
      n = m ∧ x = y) := by
  constructor
  · intro h
    rcases Nat.le_total n m with hnm | hmn
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      rw [Function.iterate_add_apply] at h
      have hxy := (holTauIterateInj n (ret x) ((tau^[k]) (ret y))).mp h
      cases k with
      | zero => exact ⟨rfl, (itree_11.1 x y).mp hxy⟩
      | succ j =>
          rw [Function.iterate_succ_apply'] at hxy
          exact absurd hxy (itree_distinct.1 x ((tau^[j]) (ret y)))
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      rw [Function.iterate_add_apply] at h
      have hyx := (holTauIterateInj m (ret y) ((tau^[k]) (ret x))).mp h.symm
      cases k with
      | zero => exact ⟨rfl, ((itree_11.1 y x).mp hyx).symm⟩
      | succ j =>
          rw [Function.iterate_succ_apply'] at hyx
          exact absurd hyx (itree_distinct.1 y ((tau^[j]) (ret x)))
  · intro h
    rcases h with ⟨rfl, rfl⟩
    rfl

/-- HOL `FUNPOW_Ret_strip` (`pan_itreeSemScript.sml:849-861`): if a `Tau`
    iteration reaches a `Ret`, the count compares and the source tree is the
    remaining iteration. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "FUNPOW_Ret_strip" 849]
theorem holFunpowRetStrip {α β γ : Type} (t : HolItree α β γ) (x : γ) (n m : Nat)
    (h : (tau^[n]) t = (tau^[m]) (ret x)) :
    n ≤ m ∧ t = (tau^[m - n]) (ret x) := by
  by_cases hnm : n ≤ m
  · refine ⟨hnm, ?_⟩
    have hsplit : (tau^[m]) (ret x : HolItree α β γ) =
        (tau^[n]) ((tau^[m - n]) (ret x : HolItree α β γ)) := by
      rw [← Function.iterate_add_apply, show n + (m - n) = m by omega]
    rw [hsplit] at h
    exact (holTauIterateInj n t _).mp h
  · exfalso
    have hmn : m ≤ n := Nat.le_of_lt (Nat.lt_of_not_le hnm)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [Function.iterate_add_apply] at h
    have hk := (holTauIterateInj m ((tau^[k]) t) (ret x)).mp h
    have hkne : k ≠ 0 := by omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkne
    rw [Function.iterate_succ_apply'] at hk
    exact itree_distinct.1 x ((tau^[j]) t) hk.symm

/-- HOL `FUNPOW_Ret_simp` (`pan_itreeSemScript.sml:863-869`): the iff form of
    `FUNPOW_Ret_strip`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "FUNPOW_Ret_simp" 863]
theorem holFunpowRetSimp {α β γ : Type} (t : HolItree α β γ) (x : γ) (n m : Nat) :
    ((tau^[n]) t = (tau^[m]) (ret x) ↔ n ≤ m ∧ t = (tau^[m - n]) (ret x)) := by
  constructor
  · intro h
    exact holFunpowRetStrip t x n m h
  · intro ⟨hnm, ht⟩
    rw [ht]
    rw [holTauIterateCancel]
    congr 1
    omega

/-- HOL `FUNPOW_Tau_Vis_eq_simp` (`pan_itreeSemScript.sml:904-916`): two `Tau`
    iterations of the same `Vis` are equal exactly when the counts, events and
    continuations match. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "FUNPOW_Tau_Vis_eq_simp" 904]
theorem holFunpowTauVisEq {α β γ : Type} (e e' : β) (k k' : α → HolItree α β γ)
    (n m : Nat) :
    ((tau^[n]) (vis e k : HolItree α β γ) = (tau^[m]) (vis e' k') ↔
      n = m ∧ e = e' ∧ k = k') := by
  constructor
  · intro h
    rcases Nat.le_total n m with hnm | hmn
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnm
      rw [Function.iterate_add_apply] at h
      have hvis := (holTauIterateInj n (vis e k) ((tau^[j]) (vis e' k'))).mp h
      cases j with
      | zero =>
          exact ⟨rfl, (itree_11.2.2 e k e' k').mp hvis⟩
      | succ i =>
          rw [Function.iterate_succ_apply'] at hvis
          exact absurd hvis (Ne.symm (itree_distinct.2.2 ((tau^[i]) (vis e' k')) e k))
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
      rw [Function.iterate_add_apply] at h
      have hvis := (holTauIterateInj m (vis e' k') ((tau^[j]) (vis e k))).mp h.symm
      cases j with
      | zero =>
          obtain ⟨he, hk⟩ := (itree_11.2.2 e' k' e k).mp hvis
          exact ⟨rfl, he.symm, hk.symm⟩
      | succ i =>
          rw [Function.iterate_succ_apply'] at hvis
          exact absurd hvis (Ne.symm (itree_distinct.2.2 ((tau^[i]) (vis e k)) e' k'))
  · intro h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl

/-- HOL `FUNPOW_Vis_strip` (`pan_itreeSemScript.sml:917-929`): if a `Tau`
    iteration reaches a `Vis`, the count compares and the source tree is the
    remaining iteration. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "FUNPOW_Vis_strip" 917]
theorem holFunpowVisStrip {α β γ : Type} (t : HolItree α β γ) (e : β)
    (k : α → HolItree α β γ) (n m : Nat) (h : (tau^[n]) t = (tau^[m]) (vis e k)) :
    n ≤ m ∧ t = (tau^[m - n]) (vis e k) := by
  by_cases hnm : n ≤ m
  · refine ⟨hnm, ?_⟩
    have hsplit : (tau^[m]) (vis e k : HolItree α β γ) =
        (tau^[n]) ((tau^[m - n]) (vis e k : HolItree α β γ)) := by
      rw [← Function.iterate_add_apply, show n + (m - n) = m by omega]
    rw [hsplit] at h
    exact (holTauIterateInj n t _).mp h
  · exfalso
    have hmn : m ≤ n := Nat.le_of_lt (Nat.lt_of_not_le hnm)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [Function.iterate_add_apply] at h
    have hvis := (holTauIterateInj m ((tau^[j]) t) (vis e k)).mp h
    have hjne : j ≠ 0 := by omega
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjne
    rw [Function.iterate_succ_apply'] at hvis
    exact itree_distinct.2.2 ((tau^[i]) t) e k hvis

/-- HOL `FUNPOW_Vis_simp` (`pan_itreeSemScript.sml:931-937`): the iff form of
    `FUNPOW_Vis_strip`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "FUNPOW_Vis_simp" 931]
theorem holFunpowVisSimp {α β γ : Type} (t : HolItree α β γ) (e : β)
    (k : α → HolItree α β γ) (n m : Nat) :
    ((tau^[n]) t = (tau^[m]) (vis e k) ↔ n ≤ m ∧ t = (tau^[m - n]) (vis e k)) := by
  constructor
  · intro h
    exact holFunpowVisStrip t e k n m h
  · intro ⟨hnm, ht⟩
    rw [ht]
    rw [holTauIterateCancel]
    congr 1
    omega

/-- A `Tau` iteration of a `Vis` is never a `Tau` iteration of a `Ret`. -/
theorem holTauIterateVisRetImpossible {α ε ρ : Type} (e : ε) (f : α → HolItree α ε ρ)
    (v : ρ) (a b : Nat) : (tau^[a]) (vis e f) ≠ (tau^[b]) (ret v) := by
  intro h
  rcases Nat.le_total a b with hab | hba
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Function.iterate_add_apply] at h
    have h' := (holTauIterateInj a (vis e f) ((tau^[k]) (ret v))).mp h
    cases k with
    | zero => exact (itree_distinct.2.1 v e f).symm h'
    | succ j =>
        rw [Function.iterate_succ_apply'] at h'
        exact (itree_distinct.2.2 ((tau^[j]) (ret v)) e f).symm h'
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hba
    rw [Function.iterate_add_apply] at h
    have h' := (holTauIterateInj b (ret v) ((tau^[k]) (vis e f))).mp h.symm
    cases k with
    | zero => exact itree_distinct.2.1 v e f h'
    | succ j =>
        rw [Function.iterate_succ_apply'] at h'
        exact itree_distinct.1 v ((tau^[j]) (vis e f)) h'

/-- HOL `bind_FUNPOW_Ret` (`pan_itreeSemScript.sml:884-895`): if a bind
    reaches a `Tau` iteration of a `Ret`, the source tree strips to a `Ret` and
    the two iteration counts add up. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "bind_FUNPOW_Ret" 884]
theorem holBindFunpowRet {α β γ δ : Type} (ht : HolItree α β δ)
    (k : δ → HolItree α β γ) (n : Nat) (x : γ)
    (h : holBind ht k = (tau^[n]) (ret x)) :
    ∃ (r : δ) (n' m : Nat),
      ht = (tau^[n']) (ret r) ∧ k r = (tau^[m]) (ret x) ∧ n = n' + m := by
  by_cases hex : ∃ t, HolStripTau ht t
  · obtain ⟨t, hstrip⟩ := hex
    obtain ⟨n', hn'⟩ := holStripTau_funpow ht t hstrip
    rw [hn', holBind_funpow] at h
    rcases itree_cases t with ⟨r, rfl⟩ | ⟨u, rfl⟩ | ⟨e, g, rfl⟩
    · rw [holBind_ret] at h
      obtain ⟨hnm, hkr⟩ := (holFunpowRetSimp (k r) x n' n).mp h
      exact ⟨r, n', n - n', hn', hkr, by omega⟩
    · exact (holStripTau_not_tau_second hstrip u rfl).elim
    · rw [holBind_thm.2.2] at h
      exact absurd h (holTauIterateVisRetImpossible e (fun a => holBind (g a) k) x n' n)
  · exfalso
    have hspin : ht = holSpin (α := α) (ε := β) (ρ := δ) :=
      holStripTau_spin ht (fun t' ht' => hex ⟨t', ht'⟩)
    rw [hspin, holBind_spin] at h
    rw [holSpin_funpow n] at h
    have hx : holSpin (α := α) (ε := β) (ρ := γ) = ret x :=
      (holTauIterateInj n _ _).mp h
    rw [holSpin_eq] at hx
    exact itree_distinct.1 x holSpin hx.symm

/-- HOL `bind_FUNPOW_Vis` (`pan_itreeSemScript.sml:939-953`): if a bind reaches
    a `Tau` iteration of a `Vis`, either the source tree strips to a `Vis`
    iteration of the same count (and the continuation is the bound one) or it
    strips to a `Ret` and the continuation reaches the `Vis` after the
    remaining iterations. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "bind_FUNPOW_Vis" 939]
theorem holBindFunpowVis {α β γ δ : Type} (ht : HolItree α β δ)
    (t : δ → HolItree α β γ) (n : Nat) (e : β) (k : α → HolItree α β γ)
    (h : holBind ht t = (tau^[n]) (vis e k)) :
    (∃ g : α → HolItree α β δ,
        ht = (tau^[n]) (vis e g) ∧ k = fun x => holBind (g x) t) ∨
      (∃ (x : δ) (m : Nat), ht = (tau^[m]) (ret x) ∧
        t x = (tau^[n - m]) (vis e k) ∧ m ≤ n) := by
  by_cases hex : ∃ t0, HolStripTau ht t0
  · obtain ⟨t0, hstrip⟩ := hex
    obtain ⟨m, hm⟩ := holStripTau_funpow ht t0 hstrip
    rw [hm, holBind_funpow] at h
    rcases itree_cases t0 with ⟨r, rfl⟩ | ⟨u, rfl⟩ | ⟨a, g, rfl⟩
    · rw [holBind_ret] at h
      obtain ⟨hmn, htx⟩ := (holFunpowVisSimp (t r) e k m n).mp h
      exact Or.inr ⟨r, m, hm, htx, hmn⟩
    · exact (holStripTau_not_tau_second hstrip u rfl).elim
    · rw [holBind_thm.2.2] at h
      obtain ⟨hnm, he, hk⟩ :=
        (holFunpowTauVisEq a e (fun x => holBind (g x) t) k m n).mp h
      refine Or.inl ⟨g, ?_, ?_⟩
      · rw [hm, hnm, he]
      · exact hk.symm
  · exfalso
    have hspin : ht = holSpin (α := α) (ε := β) (ρ := δ) :=
      holStripTau_spin ht (fun t' ht' => hex ⟨t', ht'⟩)
    rw [hspin, holBind_spin] at h
    rw [holSpin_funpow n] at h
    have hv : holSpin (α := α) (ε := β) (ρ := γ) = vis e k :=
      (holTauIterateInj n _ _).mp h
    rw [holSpin_eq] at hv
    exact itree_distinct.2.2 holSpin e k hv

/-- HOL `itree_bind_cases` (`pan_itreeSemScript.sml:955-973`): a bind either
    strips to a `Ret` iteration (continuing with `k`), or to a `Vis` iteration
    (continuing with the bound continuation), or both sides are `spin`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "itree_bind_cases" 955]
theorem holItreeBindCases {α β γ δ : Type} (t : HolItree α β δ)
    (k : δ → HolItree α β γ) (t' : HolItree α β γ) :
    holBind t k = t' ↔
      (∃ (r : δ) (n : Nat), t = (tau^[n]) (ret r) ∧ t' = (tau^[n]) (k r)) ∨
      (∃ (a : β) (g : α → HolItree α β δ) (n : Nat),
        t = (tau^[n]) (vis a g) ∧
        t' = (tau^[n]) (vis a (fun x => holBind (g x) k))) ∨
      (t = holSpin (α := α) (ε := β) (ρ := δ) ∧
        t' = holSpin (α := α) (ε := β) (ρ := γ)) := by
  constructor
  · intro h
    by_cases hex : ∃ t0, HolStripTau t t0
    · obtain ⟨t0, hstrip⟩ := hex
      obtain ⟨m, hm⟩ := holStripTau_funpow t t0 hstrip
      have hb : holBind t k = (tau^[m]) (holBind t0 k) := by rw [hm, holBind_funpow]
      have ht' : t' = (tau^[m]) (holBind t0 k) := by rw [← h, hb]
      rcases itree_cases t0 with ⟨r, rfl⟩ | ⟨u, rfl⟩ | ⟨a, g, rfl⟩
      · exact Or.inl ⟨r, m, hm, by rw [ht', holBind_ret]⟩
      · exact (holStripTau_not_tau_second hstrip u rfl).elim
      · exact Or.inr (Or.inl ⟨a, g, m, hm, by rw [ht', holBind_thm.2.2]⟩)
    · have hspin : t = holSpin (α := α) (ε := β) (ρ := δ) :=
        holStripTau_spin t (fun t' ht' => hex ⟨t', ht'⟩)
      exact Or.inr (Or.inr ⟨hspin, by rw [← h, hspin, holBind_spin]⟩)
  · intro hd
    rcases hd with ⟨r, n, ht, ht'⟩ | ⟨a, g, n, ht, ht'⟩ | ⟨ht, ht'⟩
    · rw [ht, ht', holBind_funpow, holBind_ret]
    · rw [ht, ht', holBind_funpow, holBind_thm.2.2]
    · rw [ht, ht', holBind_spin]

end Flapjack
