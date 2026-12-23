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

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL sizeOfShapeWithContextHOL)

/-! Canonical finite-map witness for this module's `fmap_as_finite_support`
qualifiers: re-exported from the owning carrier module `BState` so that the
module-local witness shape the reference checker requires is present here. -/
namespace PanItreeTheoremsWitness

theorem holFmapAsFiniteSupportWitness {width : Nat} [NeZero width] :
    (∀ (state : PanBStateExact width) (h : state.FiniteSupport),
        (PanBStateFiniteExact.ofExact state h).toExact = state) ∧
    (∀ state : PanBStateFiniteExact width,
        PanBStateFiniteExact.ofExact state.toExact state.toExact_finiteSupport = state) :=
  PanBStateFiniteExact.holFmapAsFiniteSupportWitness

end PanItreeTheoremsWitness

/-- The `mrec` handler of `pan_itreeSem`: HOL's first `h_prog` occurrence, at the
    answer type `ffi_outcome + word8 list`.  Spelled as an abbrev so that the
    tagged statements can name it without repeating the lambda and its types. -/
noncomputable abbrev hProgStep {width : Nat} [NeZero width] :
    ProgHOL width × PanBStateFiniteExact width →
      HolItree
        ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
          (Option (PanSemResultExact width) × PanBStateFiniteExact width))
        ((ProgHOL width × PanBStateFiniteExact width) ⊕
          (HolFfiName × List (BitVec 8) × List (BitVec 8)))
        ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
          (Option (PanSemResultExact width) × PanBStateFiniteExact width)) :=
  fun step => hProg (β := HolFfiOutcome ⊕ List (BitVec 8)) step

/-! ### Rendering note: the evaluator's decidability instance

The statement handlers (`hProgAssign`, `hProgStore`, ...) are defined under
`letI := Classical.propDecidable`, so their `eval` occurrences carry that
instance, while a theorem statement that mentions `evalBStateHOLFinite` carries
the ambient `[DecidablePred state.memaddrs]`.  The two instances are
propositionally equal (`Decidable` is a subsingleton), and the lemmas below
normalise the handler side to the classical instance so the proofs can rewrite
syntactically.  They are untagged Lean-side helpers. -/

/-- The ambient decidability instance of `evalBStateHOLFinite` agrees with the
    one the handlers use. -/
theorem evalBStateHOLFinite_classical {width : Nat} [NeZero width]
    (state : PanBStateFiniteExact width) [h : DecidablePred state.memaddrs]
    (expression : ExpHOL width) :
    evalBStateHOLFinite state expression =
      @evalBStateHOLFinite width _ state
        (fun a => Classical.propDecidable (state.memaddrs a)) expression := by
  simp only [evalBStateHOLFinite_eq_toExact]
  congr 1

/-- `List.mapM` at the classical instance: the handlers evaluate the
    argument list with `Classical.propDecidable`, the statements with the
    ambient instance. -/
theorem holMapMEvalClassical {width : Nat} [NeZero width]
    (state : PanBStateFiniteExact width) [h : DecidablePred state.memaddrs]
    (arguments : List (ExpHOL width)) :
    arguments.mapM (evalBStateHOLFinite state) =
      arguments.mapM (fun e => @evalBStateHOLFinite width _ state
        (fun a => Classical.propDecidable (state.memaddrs a)) e) := by
  congr 1
  funext e
  exact evalBStateHOLFinite_classical state e

/-- `if` is independent of the `Decidable` instance. -/
theorem holIteClassical {α : Type} (c : Prop) [h : Decidable c] (a b : α) :
    @ite α c h a b = @ite α c (Classical.propDecidable c) a b := by
  rw [Subsingleton.elim h (Classical.propDecidable c)]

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

/-! ### The `mrec` result shape

HOL's `mrec_Ret_INR` shows that an interpreter tree observed as a `Ret` can only
carry an internal result (`INR`): every handler either returns `Ret (INR …)` or
observes a `Vis` step, whose `mrec` image is a `Tau`/`Vis` tree. -/

/-- A `mrec` tree is a `Ret` exactly when its input tree is: the other root
    observations give `Tau`/`Vis` trees by `holMrec_simps`. -/
theorem holMrecRetElim {α β γ δ : Type} (rh : β → HolItree α (β ⊕ γ) α)
    (t : HolItree α (β ⊕ γ) δ) (x : δ) (h : holMrec rh t = ret x) :
    ∃ r, t = ret r ∧ x = r := by
  rcases itree_cases t with ⟨r, rfl⟩ | ⟨u, rfl⟩ | ⟨e, g, rfl⟩
  · exact ⟨r, rfl, ((itree_11.1 r x).mp ((holMrec_simps_ret rh r).symm.trans h)).symm⟩
  · rw [holMrec_simps_tau] at h
    exact absurd h (itree_distinct.1 x _).symm
  · cases e with
    | inl d =>
        rw [holMrec_simps_vis_inl] at h
        exact absurd h (itree_distinct.1 x _).symm
    | inr e' =>
        rw [holMrec_simps_vis_inr] at h
        exact absurd h (itree_distinct.2.1 x e' _).symm

/-- HOL `mrec_Ret_INR` (`pan_itreeSemScript.sml:793-809`): a `Ret` observation
    of the interpreter tree carries an internal result. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_Ret_INR" 793
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
theorem holMrecRetINR {width : Nat} [NeZero width] {β : Type}
    (program : ProgHOL width) (state : PanBStateFiniteExact width)
    (x : β ⊕ (Option (PanSemResultExact width) × PanBStateFiniteExact width))
    (h : hProgMrec (β := β) program state = ret x) :
    ∃ y : Option (PanSemResultExact width) × PanBStateFiniteExact width, x = .inr y := by
  obtain ⟨r, hr, rfl⟩ := holMrecRetElim
    (fun step => hProg (β := HolFfiOutcome ⊕ List (BitVec 8)) step)
    (hProg (β := β) (program, state)) x h
  cases program with
  | skip =>
      simp only [hProg] at hr
      exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
  | annot tag text =>
      simp only [hProg] at hr
      exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
  | «break» =>
      simp only [hProg] at hr
      exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
  | «continue» =>
      simp only [hProg] at hr
      exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
  | tick =>
      simp only [hProg] at hr
      exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
  | assign kind name value =>
      simp only [hProg, hProgAssign] at hr
      repeat (split at hr)
      all_goals exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
  | primitive name operation args =>
      simp only [hProg, hProgPrimitive] at hr
      repeat (split at hr)
      all_goals exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
  | store address value =>
      simp only [hProg, hProgStore] at hr
      repeat (split at hr)
      all_goals exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
  | store32 address value =>
      simp only [hProg, hProgStore32] at hr
      repeat (split at hr)
      all_goals exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
  | storeByte address value =>
      simp only [hProg, hProgStoreByte] at hr
      repeat (split at hr)
      all_goals exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
  | raise exception value =>
      simp only [hProg, hProgRaise] at hr
      repeat (split at hr)
      all_goals exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
  | «return» value =>
      simp only [hProg, hProgReturn] at hr
      repeat (split at hr)
      all_goals exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
  | dec name shape value body =>
      simp only [hProg, hProgDec] at hr
      repeat (split at hr)
      · exact absurd hr (itree_distinct.2.1 x _ _).symm
      · exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
      · exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
  | seq first second =>
      simp only [hProg, hProgSeq] at hr
      exact absurd hr (itree_distinct.2.1 x _ _).symm
  | ite condition thenBranch elseBranch =>
      simp only [hProg, hProgCond] at hr
      repeat (split at hr)
      · exact absurd hr (itree_distinct.2.1 x _ _).symm
      · exact absurd hr (itree_distinct.2.1 x _ _).symm
      · exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
  | «while» guard body =>
      simp only [hProg, hProgWhile] at hr
      rw [holIter_thm] at hr
      repeat (split at hr)
      · rw [holBind_thm.2.2] at hr
        exact absurd hr (itree_distinct.2.1 x _ _).symm
      · rw [holBind_thm.1] at hr
        simp only [] at hr
        exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
      · rw [holBind_thm.1] at hr
        simp only [] at hr
        exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
  | call info name args =>
      simp only [hProg, hProgCall] at hr
      repeat (split at hr)
      · exact absurd hr (itree_distinct.2.1 x _ _).symm
      · exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
      · exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
  | decCall name shape function args body =>
      simp only [hProg, hProgDecCall] at hr
      repeat (split at hr)
      · exact absurd hr (itree_distinct.2.1 x _ _).symm
      · exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
      · exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
  | extCall function confPtr confLen arrayPtr arrayLen =>
      simp only [hProg, hProgExtCall] at hr
      repeat (split at hr)
      · exact absurd hr (itree_distinct.2.1 x _ _).symm
      · exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
      · exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
      · exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
  | shMemLoad size kind name address =>
      simp only [hProg, hProgShMemLoad] at hr
      split at hr
      · split at hr
        · split at hr
          · split at hr
            · exact absurd hr (itree_distinct.2.1 x _ _).symm
            · exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
          · split at hr
            · exact absurd hr (itree_distinct.2.1 x _ _).symm
            · exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
        · exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
      · exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
  | shMemStore size address value =>
      simp only [hProg, hProgShMemStore] at hr
      split at hr
      · split at hr
        · split at hr
          · exact absurd hr (itree_distinct.2.1 x _ _).symm
          · exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
        · split at hr
          · exact absurd hr (itree_distinct.2.1 x _ _).symm
          · exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩
      · exact ⟨_, ((itree_11.1 _ x).mp hr).symm⟩

/-- HOL `mrec_Assign` (`pan_itreeSemScript.sml:1132-1143`): the `mrec`
    image of an assignment evaluates the expression once and either updates the
    variable or returns `Error`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_Assign" 1132
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
theorem holMrecAssign {width : Nat} [NeZero width] {β : Type}
    (kind : VarKind) (name : MlS) (value : ExpHOL width)
    (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs] :
    hProgMrec (β := β) (ProgHOL.assign kind name value) state =
      (match evalBStateHOLFinite state value with
      | none => ret (.inr (some .error, state))
      | some value' =>
          ret (.inr (if isValidValueBState state kind name value' then
              (none, setKvarBState kind name value' state)
            else (some .error, state)))) := by
  rw [hProgMrec]
  rw [show hProg (β := β) (ProgHOL.assign kind name value, state) =
      hProgAssign kind name value state from rfl]
  rw [hProgAssign]
  simp only [evalBStateHOLFinite_classical, holIteClassical]
  cases h : @evalBStateHOLFinite width _ state
      (fun a => Classical.propDecidable (state.memaddrs a)) value with
  | none => simp only [holMrec_simps_ret]
  | some value' =>
      cases h2 : isValidValueBState state kind name value' with
      | true => simp only [h2, ite_true, holMrec_simps_ret]
      | false => simp only [h2, Bool.false_eq_true, ite_false, holMrec_simps_ret]

/-- HOL `mrec_Primitive` (`pan_itreeSemScript.sml:1145-1158`): the `mrec`
    image of a primitive operation evaluates the arguments, runs `pan_primop`
    and either updates the local or returns `Error`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_Primitive" 1145
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
theorem holMrecPrimitive {width : Nat} [NeZero width] {β : Type}
    (name : MlS) (operation : PrimOp) (arguments : List (ExpHOL width))
    (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs] :
    hProgMrec (β := β) (ProgHOL.primitive name operation arguments) state =
      ret (.inr (match arguments.mapM (evalBStateHOLFinite state) with
      | none => (some .error, state)
      | some values =>
          match panPrimopHOLExact operation values with
          | none => (some .error, state)
          | some value =>
              if isValidValueBState state .local name value then
                (none, setVarBState name value state)
              else (some .error, state))) := by
  rw [hProgMrec]
  rw [show hProg (β := β) (ProgHOL.primitive name operation arguments, state) =
      hProgPrimitive name operation arguments state from rfl]
  rw [hProgPrimitive]
  simp only [holIteClassical, holMapMEvalClassical]
  cases h : List.mapM (fun e => @evalBStateHOLFinite width _ state
      (fun a => Classical.propDecidable (state.memaddrs a)) e) arguments with
  | none => simp only [holMrec_simps_ret]
  | some values =>
      cases h2 : panPrimopHOLExact operation values with
      | none => simp only [h2, holMrec_simps_ret]
      | some value =>
          cases h3 : isValidValueBState state .local name value with
          | true => simp only [h2, h3, ite_true, holMrec_simps_ret]
          | false =>
              simp only [h2, h3, Bool.false_eq_true, ite_false, holMrec_simps_ret]

/-! The memory helpers of `panSem` take a `DecidablePred` instance for their
    HOL `word set` domain; the handlers instantiate it with
    `Classical.propDecidable` while the ported statements use the ambient one.
    The four lemmas below are the instance-independent normalisations. -/

/-- `mem_store` is independent of the `Decidable` instance. -/
theorem panMemStoreHOL_inst {width : Nat} [NeZero width] (address : RiscV.Word width)
    (value : HolWordLab width) (domain : RiscV.Word width → Prop)
    (h1 h2 : DecidablePred domain) (memory : RiscV.Word width → HolWordLab width) :
    @panMemStoreHOL width _ address value domain h1 memory =
      @panMemStoreHOL width _ address value domain h2 memory := by
  rw [Subsingleton.elim h1 h2]

theorem panMemStoreHOL_classical {width : Nat} [NeZero width] (address : RiscV.Word width)
    (value : HolWordLab width) (domain : RiscV.Word width → Prop) [h : DecidablePred domain]
    (memory : RiscV.Word width → HolWordLab width) :
    @panMemStoreHOL width _ address value domain h memory =
      @panMemStoreHOL width _ address value domain
        (fun a => Classical.propDecidable (domain a)) memory :=
  panMemStoreHOL_inst address value domain h
    (fun a => Classical.propDecidable (domain a)) memory

/-- `mem_stores` is independent of the `Decidable` instance. -/
theorem panMemStoresHOL_inst {width : Nat} [NeZero width] (address : RiscV.Word width)
    (values : List (HolWordLab width)) (domain : RiscV.Word width → Prop)
    (h1 h2 : DecidablePred domain) (memory : RiscV.Word width → HolWordLab width) :
    @panMemStoresHOL width _ address values domain h1 memory =
      @panMemStoresHOL width _ address values domain h2 memory := by
  rw [Subsingleton.elim h1 h2]

theorem panMemStoresHOL_classical {width : Nat} [NeZero width] (address : RiscV.Word width)
    (values : List (HolWordLab width)) (domain : RiscV.Word width → Prop)
    [h : DecidablePred domain] (memory : RiscV.Word width → HolWordLab width) :
    @panMemStoresHOL width _ address values domain h memory =
      @panMemStoresHOL width _ address values domain
        (fun a => Classical.propDecidable (domain a)) memory :=
  panMemStoresHOL_inst address values domain h
    (fun a => Classical.propDecidable (domain a)) memory

/-- `mem_store_byte` is independent of the `Decidable` instance. -/
theorem panMemStoreByteWord8HOL_inst {width : Nat} [NeZero width]
    (memory : RiscV.Word width → HolWordLab width) (domain : RiscV.Word width → Prop)
    (h1 h2 : DecidablePred domain) (bigEndian : Bool) (address : RiscV.Word width)
    (byte : BitVec 8) :
    @panMemStoreByteWord8HOL width _ memory domain h1 bigEndian address byte =
      @panMemStoreByteWord8HOL width _ memory domain h2 bigEndian address byte := by
  rw [Subsingleton.elim h1 h2]

theorem panMemStoreByteWord8HOL_classical {width : Nat} [NeZero width]
    (memory : RiscV.Word width → HolWordLab width) (domain : RiscV.Word width → Prop)
    [h : DecidablePred domain] (bigEndian : Bool) (address : RiscV.Word width)
    (byte : BitVec 8) :
    @panMemStoreByteWord8HOL width _ memory domain h bigEndian address byte =
      @panMemStoreByteWord8HOL width _ memory domain
        (fun a => Classical.propDecidable (domain a)) bigEndian address byte :=
  panMemStoreByteWord8HOL_inst memory domain h
    (fun a => Classical.propDecidable (domain a)) bigEndian address byte

/-- `mem_store_32` is independent of the `Decidable` instance. -/
theorem panMemStore32HOL_inst {width : Nat} [NeZero width]
    (memory : RiscV.Word width → HolWordLab width) (domain : RiscV.Word width → Prop)
    (h1 h2 : DecidablePred domain) (bigEndian : Bool) (address : RiscV.Word width)
    (value : RiscV.Word 32) :
    @panMemStore32HOL width _ memory domain h1 bigEndian address value =
      @panMemStore32HOL width _ memory domain h2 bigEndian address value := by
  rw [Subsingleton.elim h1 h2]

theorem panMemStore32HOL_classical {width : Nat} [NeZero width]
    (memory : RiscV.Word width → HolWordLab width) (domain : RiscV.Word width → Prop)
    [h : DecidablePred domain] (bigEndian : Bool) (address : RiscV.Word width)
    (value : RiscV.Word 32) :
    @panMemStore32HOL width _ memory domain h bigEndian address value =
      @panMemStore32HOL width _ memory domain
        (fun a => Classical.propDecidable (domain a)) bigEndian address value :=
  panMemStore32HOL_inst memory domain h
    (fun a => Classical.propDecidable (domain a)) bigEndian address value

/-- `res_var` is independent of the `DecidableEq` instance: the handler's
    `letI := Classical.propDecidable` and the ambient instance must agree. -/
theorem resVarHOLFinite_inst {α β : Type} (h1 h2 : DecidableEq α)
    (locals : HolFiniteMapExact α β) (entry : α × Option β) :
    @PanSemStateFiniteExact.resVarHOLFinite α β h1 locals entry =
      @PanSemStateFiniteExact.resVarHOLFinite α β h2 locals entry := by
  rw [Subsingleton.elim h1 h2]

theorem resVarHOLFinite_classical {α β : Type} [h : DecidableEq α]
    (locals : HolFiniteMapExact α β) (entry : α × Option β) :
    @PanSemStateFiniteExact.resVarHOLFinite α β h locals entry =
      @PanSemStateFiniteExact.resVarHOLFinite α β
        (fun a b => Classical.propDecidable (a = b)) locals entry :=
  resVarHOLFinite_inst h _ locals entry

/-- `lookup_code` is independent of its two `DecidableEq` instances: the handlers'
    `letI := Classical.propDecidable` and the ambient instances agree. -/
theorem lookupCodeCanonicalHOL_classical {ε β δ P : Type} [h1 : DecidableEq ε]
    [h2 : DecidableEq β] {valueWidth : Nat} [inst : NeZero valueWidth]
    (code : HolFiniteMapExact ε (List (β × ShapeHOL) × P × δ))
    (fname : ε) (arguments : List (ValueHOL valueWidth)) :
    @PanSemStateFiniteExact.lookupCodeCanonicalHOL ε β δ P h1 h2 valueWidth inst
        code fname arguments =
      @PanSemStateFiniteExact.lookupCodeCanonicalHOL ε β δ P
        (fun a b => Classical.propDecidable (a = b))
        (fun a b => Classical.propDecidable (a = b)) valueWidth inst code fname arguments := by
  rw [Subsingleton.elim h1 (fun a b => Classical.propDecidable (a = b))]
  rw [Subsingleton.elim h2 (fun a b => Classical.propDecidable (a = b))]

/-- HOL `mrec_Store` (`pan_itreeSemScript.sml:1177-1189`): the `mrec` image of
    a store evaluates both operands and writes the flattened source value into
    memory, or returns `Error`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_Store" 1177
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
theorem holMrecStore {width : Nat} [NeZero width] {β : Type}
    (destination source : ExpHOL width) (state : PanBStateFiniteExact width)
    [DecidablePred state.memaddrs] :
    hProgMrec (β := β) (ProgHOL.store destination source) state =
      ret (.inr (match (evalBStateHOLFinite state destination,
          evalBStateHOLFinite state source) with
      | (none, _) => (some .error, state)
      | (some (.val (.word _)), none) => (some .error, state)
      | (some (.val (.word address)), some value) =>
          match panMemStoresHOL address (flattenHOL value) state.memaddrs
              state.memory with
          | some memory => (none, { state with memory := memory })
          | none => (some .error, state)
      | (some (.rStruct _), _) => (some .error, state)
      | (some (.nStruct _ _), _) => (some .error, state))) := by
  rw [hProgMrec]
  rw [show hProg (β := β)
      (ProgHOL.store destination source, state) =
        hProgStore destination source state from rfl]
  rw [hProgStore]
  simp only [evalBStateHOLFinite_classical, panMemStoresHOL_classical]
  cases hd : @evalBStateHOLFinite width _ state
      (fun a => Classical.propDecidable (state.memaddrs a)) destination with
  | none => simp only [holMrec_simps_ret]
  | some destination' =>
      cases destination' with
      | val destinationValue =>
          cases destinationValue with
          | word address =>
              cases hs : @evalBStateHOLFinite width _ state
                  (fun a => Classical.propDecidable (state.memaddrs a)) source with
              | none => simp only [holMrec_simps_ret]
              | some value' =>
                  cases hm : @panMemStoresHOL width _ address (flattenHOL value')
                      state.memaddrs
                      (fun a => Classical.propDecidable (state.memaddrs a))
                      state.memory with
                  | none => simp only [hm, holMrec_simps_ret]
                  | some memory => simp only [hm, holMrec_simps_ret]
      | rStruct fields => simp only [holMrec_simps_ret]
      | nStruct name fields => simp only [holMrec_simps_ret]

/-- HOL `mrec_StoreByte` (`pan_itreeSemScript.sml:1192-1205`): as `mrec_Store`,
    but a single byte store of the low 8 bits (`w2w`). -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_StoreByte" 1192
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
theorem holMrecStoreByte {width : Nat} [NeZero width] {β : Type}
    (destination source : ExpHOL width) (state : PanBStateFiniteExact width)
    [DecidablePred state.memaddrs] :
    hProgMrec (β := β) (ProgHOL.storeByte destination source) state =
      ret (.inr (match (evalBStateHOLFinite state destination,
          evalBStateHOLFinite state source) with
      | (none, _) => (some .error, state)
      | (some (.val (.word _)), none) => (some .error, state)
      | (some (.val (.word address)), some (.val (.word value))) =>
          match panMemStoreByteWord8HOL state.memory state.memaddrs state.be address
              (BitVec.ofNat 8 value.toNat) with
          | some memory => (none, { state with memory := memory })
          | none => (some .error, state)
      | (some (.val _), _) => (some .error, state)
      | (some (.rStruct _), _) => (some .error, state)
      | (some (.nStruct _ _), _) => (some .error, state))) := by
  rw [hProgMrec]
  rw [show hProg (β := β) (ProgHOL.storeByte destination source, state) =
      hProgStoreByte destination source state from rfl]
  rw [hProgStoreByte]
  simp only [evalBStateHOLFinite_classical, panMemStoreByteWord8HOL_classical]
  cases hd : @evalBStateHOLFinite width _ state
      (fun a => Classical.propDecidable (state.memaddrs a)) destination with
  | none => simp only [holMrec_simps_ret]
  | some destination' =>
      cases destination' with
      | val destinationValue =>
          cases destinationValue with
          | word address =>
              cases hs : @evalBStateHOLFinite width _ state
                  (fun a => Classical.propDecidable (state.memaddrs a)) source with
              | none => simp only [holMrec_simps_ret]
              | some value' =>
                  cases value' with
                  | val value =>
                      cases value with
                      | word bits =>
                          cases hm : @panMemStoreByteWord8HOL width _ state.memory
                              state.memaddrs
                              (fun a => Classical.propDecidable (state.memaddrs a))
                              state.be address (BitVec.ofNat 8 bits.toNat) with
                          | none => simp only [hm, holMrec_simps_ret]
                          | some memory => simp only [hm, holMrec_simps_ret]
                  | rStruct fields => simp only [holMrec_simps_ret]
                  | nStruct name fields => simp only [holMrec_simps_ret]
      | rStruct fields => simp only [holMrec_simps_ret]
      | nStruct name fields => simp only [holMrec_simps_ret]

/-- HOL `mrec_Store32` (`pan_itreeSemScript.sml:1207-1220`): as `mrec_Store`,
    but a 32-bit store of the low 32 bits (`w2w`). -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_Store32" 1207
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
theorem holMrecStore32 {width : Nat} [NeZero width] {β : Type}
    (destination source : ExpHOL width) (state : PanBStateFiniteExact width)
    [DecidablePred state.memaddrs] :
    hProgMrec (β := β) (ProgHOL.store32 destination source) state =
      ret (.inr (match (evalBStateHOLFinite state destination,
          evalBStateHOLFinite state source) with
      | (none, _) => (some .error, state)
      | (some (.val (.word _)), none) => (some .error, state)
      | (some (.val (.word address)), some (.val (.word value))) =>
          match panMemStore32HOL state.memory state.memaddrs state.be address
              (BitVec.ofNat 32 value.toNat) with
          | some memory => (none, { state with memory := memory })
          | none => (some .error, state)
      | (some (.val _), _) => (some .error, state)
      | (some (.rStruct _), _) => (some .error, state)
      | (some (.nStruct _ _), _) => (some .error, state))) := by
  rw [hProgMrec]
  rw [show hProg (β := β) (ProgHOL.store32 destination source, state) =
      hProgStore32 destination source state from rfl]
  rw [hProgStore32]
  simp only [evalBStateHOLFinite_classical, panMemStore32HOL_classical]
  cases hd : @evalBStateHOLFinite width _ state
      (fun a => Classical.propDecidable (state.memaddrs a)) destination with
  | none => simp only [holMrec_simps_ret]
  | some destination' =>
      cases destination' with
      | val destinationValue =>
          cases destinationValue with
          | word address =>
              cases hs : @evalBStateHOLFinite width _ state
                  (fun a => Classical.propDecidable (state.memaddrs a)) source with
              | none => simp only [holMrec_simps_ret]
              | some value' =>
                  cases value' with
                  | val value =>
                      cases value with
                      | word bits =>
                          cases hm : @panMemStore32HOL width _ state.memory
                              state.memaddrs
                              (fun a => Classical.propDecidable (state.memaddrs a))
                              state.be address (BitVec.ofNat 32 bits.toNat) with
                          | none => simp only [hm, holMrec_simps_ret]
                          | some memory => simp only [hm, holMrec_simps_ret]
                  | rStruct fields => simp only [holMrec_simps_ret]
                  | nStruct name fields => simp only [holMrec_simps_ret]
      | rStruct fields => simp only [holMrec_simps_ret]
      | nStruct name fields => simp only [holMrec_simps_ret]

/-- HOL `mrec_prog_triv` (`pan_itreeSemScript.sml:1352-1360`): the trivial
    programs finish immediately. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_prog_triv" 1352
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
theorem holMrecProgTriv {width : Nat} [NeZero width] {β γ δ ε ζ : Type}
    (state : PanBStateFiniteExact width) (tag text : MlS) :
    (hProgMrec (β := β) ProgHOL.skip state = ret (.inr (none, state))) ∧
    (hProgMrec (β := γ) ProgHOL.break state = ret (.inr (some .break, state))) ∧
    (hProgMrec (β := δ) ProgHOL.tick state = ret (.inr (none, state))) ∧
    (hProgMrec (β := ε) (ProgHOL.annot tag text) state = ret (.inr (none, state))) ∧
    (hProgMrec (β := ζ) ProgHOL.continue state =
      ret (.inr (some .continue, state))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hProgMrec]
    rw [show hProg (β := β) (ProgHOL.skip, state) = ret (.inr (none, state)) from rfl]
    rw [holMrec_simps_ret]
  · rw [hProgMrec]
    rw [show hProg (β := γ) (ProgHOL.break, state) =
        ret (.inr (some .break, state)) from rfl]
    rw [holMrec_simps_ret]
  · rw [hProgMrec]
    rw [show hProg (β := δ) (ProgHOL.tick, state) = ret (.inr (none, state)) from rfl]
    rw [holMrec_simps_ret]
  · rw [hProgMrec]
    rw [show hProg (β := ε) (ProgHOL.annot tag text, state) =
        ret (.inr (none, state)) from rfl]
    rw [holMrec_simps_ret]
  · rw [hProgMrec]
    rw [show hProg (β := ζ) (ProgHOL.continue, state) =
        ret (.inr (some .continue, state)) from rfl]
    rw [holMrec_simps_ret]

/-- HOL `mrec_Return` (`pan_itreeSemScript.sml:1362-1372`): a `Return`
    evaluates its expression and, when the value is small enough, finishes
    with `SOME (Return value)` and emptied locals.  The `[DecidablePred
    state.memaddrs]` instance is a rendering-only artifact of Lean's
    `evalBStateHOLFinite`, which needs a decider for the address predicate;
    HOL's `eval` is classical and carries no such argument. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_Return" 1362
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
theorem holMrecReturn {width : Nat} [NeZero width] {β : Type}
    (expression : ExpHOL width) (state : PanBStateFiniteExact width)
    [DecidablePred state.memaddrs] :
    hProgMrec (β := β) (ProgHOL.return expression) state =
      ret (.inr (match evalBStateHOLFinite state expression with
      | none => (some .error, state)
      | some value =>
          if sizeOfShapeWithContextHOL state.structs (shapeOfHOLExact value) ≤ 32 then
            (some (.returned value), emptyLocalsBState state)
          else (some .error, state))) := by
  rw [hProgMrec]
  rw [show hProg (β := β) (ProgHOL.return expression, state) =
      hProgReturn expression state from rfl]
  rw [hProgReturn]
  simp only [evalBStateHOLFinite_classical, holIteClassical]
  cases hd : @evalBStateHOLFinite width _ state
      (fun a => Classical.propDecidable (state.memaddrs a)) expression with
  | none => simp only [holMrec_simps_ret]
  | some value =>
      by_cases hs : sizeOfShapeWithContextHOL state.structs (shapeOfHOLExact value) ≤ 32
      · simp only [hs, ite_true, holMrec_simps_ret]
      · simp only [hs, ite_false, holMrec_simps_ret]

/-- HOL `mrec_Raise` (`pan_itreeSemScript.sml:1374-1384`): a `Raise` looks up
    the exception shape, evaluates the value and, when the shapes match and the
    value is small enough, finishes with `SOME (Exception eid value)`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_Raise" 1374
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
theorem holMrecRaise {width : Nat} [NeZero width] {β : Type}
    (exceptionId : MlS) (expression : ExpHOL width) (state : PanBStateFiniteExact width)
    [DecidablePred state.memaddrs] :
    hProgMrec (β := β) (ProgHOL.raise exceptionId expression) state =
      ret (.inr (match (state.eshapes.lookup exceptionId,
          evalBStateHOLFinite state expression) with
      | (some shape, some value) =>
          if shapeEqHOL (shapeOfHOLExact value) shape ∧
              sizeOfShapeWithContextHOL state.structs (shapeOfHOLExact value) ≤ 32 then
            (some (.exception exceptionId value), emptyLocalsBState state)
          else (some .error, state)
      | _ => (some .error, state))) := by
  rw [hProgMrec]
  rw [show hProg (β := β) (ProgHOL.raise exceptionId expression, state) =
      hProgRaise exceptionId expression state from rfl]
  rw [hProgRaise]
  simp only [evalBStateHOLFinite_classical, holIteClassical]
  cases hl : state.eshapes.lookup exceptionId with
  | none => simp only [holMrec_simps_ret]
  | some shape =>
      cases he : @evalBStateHOLFinite width _ state
          (fun a => Classical.propDecidable (state.memaddrs a)) expression with
      | none => simp only [holMrec_simps_ret]
      | some value =>
          by_cases hc : (shapeEqHOL (shapeOfHOLExact value) shape ∧
              sizeOfShapeWithContextHOL state.structs (shapeOfHOLExact value) ≤ 32)
          · simp only [hc, and_true, ite_true, holMrec_simps_ret]
          · simp only [hc, ite_false, holMrec_simps_ret]

/-- HOL `mrec_Seq` (`pan_itreeSemScript.sml:1085-1108`): `Seq` runs the first
    program, and only a `NONE` answer runs the second one on the updated state.
    Stated at HOL's `ptree` answer type (the `FFI` half of the answer), as in the
    typed capture. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_Seq" 1085
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
theorem holMrecSeq {width : Nat} [NeZero width]
    (first second : ProgHOL width) (state : PanBStateFiniteExact width) :
    hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
        (ProgHOL.seq first second) state =
      tau (holBind
        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) first state)
        (fun a =>
          match a with
          | .inl _ => ret (.inr (some .error, state))
          | .inr (result, state') =>
              match result with
              | none =>
                  tau (holBind
                    (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) second state')
                    (fun a' =>
                      ret (.inr (match a' with
                        | .inl _ => (some .error, state)
                        | .inr answer => answer))))
              | some result => ret (.inr (some result, state')))) := by
  rw [hProgMrec]
  rw [show hProg (β := HolFfiOutcome ⊕ List (BitVec 8))
      (ProgHOL.seq first second, state) = hProgSeq first second state from rfl]
  simp only [hProgSeq, holMrec_simps_vis_inl, holMrec_bind]
  congr 1
  congr 1
  funext a
  cases a with
  | inl _ => simp only [holMrec_simps_ret]
  | inr answer =>
      rcases answer with ⟨result, state'⟩
      cases result with
      | none =>
          simp only [holMrec_simps_vis_inl, holMrec_bind]
          congr 1
          congr 1
          funext a'
          cases a' with
          | inl _ => simp only [holMrec_simps_ret]
          | inr _ => simp only [holMrec_simps_ret]
      | some result => simp only [holMrec_simps_ret]

/-- `shapeEqHOL` is symmetric: the handler `h_prog_dec` tests `sh = shape_of
    value`, while HOL's `mrec_Dec` states `shape_of value = sh`. -/
private theorem shapeEqHOL_comm (left right : ShapeHOL) :
    shapeEqHOL left right = shapeEqHOL right left := by
  by_cases hab : left = right
  · rw [show shapeEqHOL left right = true from (shapeEqHOL_eq_true left right).mpr hab,
      show shapeEqHOL right left = true from (shapeEqHOL_eq_true right left).mpr hab.symm]
  · have h1 : shapeEqHOL left right = false := by
      cases h : shapeEqHOL left right with
      | false => rfl
      | true => exact absurd ((shapeEqHOL_eq_true left right).mp h) hab
    have h2 : shapeEqHOL right left = false := by
      cases h : shapeEqHOL right left with
      | false => rfl
      | true => exact absurd ((shapeEqHOL_eq_true right left).mp h) (fun hba => hab hba.symm)
    rw [h1, h2]

section

open PanSemStateFiniteExact

/-- HOL `mrec_Dec` (`pan_itreeSemScript.sml:1110-1130`): a `Dec` evaluates its
    initializer, binds it when the shape matches and runs the body, restoring
    the caller's binding of the variable afterwards. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_Dec" 1110
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
theorem holMrecDec {width : Nat} [NeZero width]
    (name : MlS) (shape : ShapeHOL) (initializer : ExpHOL width)
    (body : ProgHOL width) (state : PanBStateFiniteExact width)
    [DecidablePred state.memaddrs] :
    hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
        (ProgHOL.dec name shape initializer body) state =
      match evalBStateHOLFinite state initializer with
      | none => ret (.inr (some .error, state))
      | some value =>
          if shapeEqHOL (shapeOfHOLExact value) shape then
            tau (holBind
              (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                body (setVarBState name value state))
              (fun a =>
                ret (.inr (match a with
                  | .inl _ => (some .error, state)
                  | .inr (result, state') =>
                      (result, { state' with
                        locals := resVarHOLFinite state'.locals
                          (name, state.locals.lookup name) })))))
          else ret (.inr (some .error, state)) := by
  rw [hProgMrec]
  rw [show hProg (β := HolFfiOutcome ⊕ List (BitVec 8))
      (ProgHOL.dec name shape initializer body, state) =
      hProgDec name shape initializer body state from rfl]
  simp only [hProgDec, evalBStateHOLFinite_classical, holIteClassical,
    resVarHOLFinite_classical]
  cases he : @evalBStateHOLFinite width _ state
      (fun a => Classical.propDecidable (state.memaddrs a)) initializer with
  | none => simp only [holMrec_simps_ret]
  | some value =>
      simp only [shapeEqHOL_comm]
      by_cases hs : shapeEqHOL shape (shapeOfHOLExact value)
      · simp only [hs, ite_true, holMrec_simps_vis_inl, holMrec_bind]
        congr 1
        congr 1
        funext a
        cases a with
        | inl _ => simp only [holMrec_simps_ret]
        | inr answer =>
            rcases answer with ⟨result, state'⟩
            simp only [holMrec_simps_ret]
      · simp only [hs, Bool.false_eq_true, ite_false, holMrec_simps_ret]

end

/-- HOL `mrec_If` (`pan_itreeSemScript.sml:1160-1175`): an `If` evaluates its
    guard; a nonzero word selects the first program, every other value is an
    `Error`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_If" 1160
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
theorem holMrecIf {width : Nat} [NeZero width]
    (guard : ExpHOL width) (thenProgram elseProgram : ProgHOL width)
    (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs] :
    hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
        (ProgHOL.ite guard thenProgram elseProgram) state =
      match evalBStateHOLFinite state guard with
      | some (.val (.word value)) =>
          tau (holBind
            (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
              (if value ≠ 0 then thenProgram else elseProgram) state)
            (fun a =>
              ret (.inr (match a with
                | .inl _ => (some .error, state)
                | .inr answer => answer))))
      | _ => ret (.inr (some .error, state)) := by
  rw [hProgMrec]
  rw [show hProg (β := HolFfiOutcome ⊕ List (BitVec 8))
      (ProgHOL.ite guard thenProgram elseProgram, state) =
      hProgCond guard thenProgram elseProgram state from rfl]
  simp only [hProgCond, evalBStateHOLFinite_classical, holIteClassical]
  cases he : @evalBStateHOLFinite width _ state
      (fun a => Classical.propDecidable (state.memaddrs a)) guard with
  | none => simp only [holMrec_simps_ret]
  | some value =>
      cases value with
      | val wordValue =>
          cases wordValue with
          | word _ =>
              simp only [holMrec_simps_vis_inl, holMrec_bind]
              congr 1
              congr 1
              funext a
              cases a with
              | inl _ => simp only [holMrec_simps_ret]
              | inr answer =>
                  rcases answer with ⟨result, state'⟩
                  simp only [holMrec_simps_ret]
      | rStruct fields => simp only [holMrec_simps_ret]
      | nStruct name fields => simp only [holMrec_simps_ret]

/-- HOL `mrec_While` (`pan_itreeSemScript.sml:811-828`): a `While` tests the
    guard; a zero word finishes with `NONE`, otherwise the body runs and
    `NONE`/`Continue` iterate while `Break` finishes and every other result
    propagates. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_While" 811
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
theorem holMrecWhile {width : Nat} [NeZero width]
    (guard : ExpHOL width) (body : ProgHOL width) (state : PanBStateFiniteExact width)
    [DecidablePred state.memaddrs] :
    hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) (ProgHOL.while guard body) state =
      match evalBStateHOLFinite state guard with
      | some (.val (.word value)) =>
          if value = 0 then ret (.inr (none, state))
          else
            tau (holBind (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) body state)
              (fun a =>
                match a with
                | .inl _ => ret (.inr (some .error, state))
                | .inr (result, state') =>
                    match result with
                    | none => tau (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                        (ProgHOL.while guard body) state')
                    | some .break => ret (.inr (none, state'))
                    | some .continue => tau (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                        (ProgHOL.while guard body) state')
                    | _ => ret (.inr (result, state'))))
      | _ => ret (.inr (some .error, state)) := by
  rw [hProgMrec]
  rw [show hProg (β := HolFfiOutcome ⊕ List (BitVec 8))
      (ProgHOL.while guard body, state) = hProgWhile guard body state from rfl]
  rw [hProgWhile]
  rw [holIter_thm]
  simp only []
  simp only [evalBStateHOLFinite_classical, holIteClassical]
  cases he : @evalBStateHOLFinite width _ state
      (fun a => Classical.propDecidable (state.memaddrs a)) guard with
  | none => simp only [holBind_ret, holMrec_simps_ret]
  | some value =>
      cases value with
      | val wordValue =>
          rcases wordValue with ⟨bits⟩
          simp only []
          by_cases hz : bits = 0
          · rw [ite_eq_left hz]
            rw [ite_eq_right (by simp [hz])]
            simp only [holBind_ret, holMrec_simps_ret]
          · rw [ite_eq_right hz]
            rw [ite_eq_left (by exact hz)]
            simp only [holBind_vis, holMrec_simps_vis_inl, holMrec_bind]
            congr 1
            congr 1
            funext a
            cases a with
            | inl _ => simp only [holBind_ret, holMrec_simps_ret]
            | inr answer =>
                rcases answer with ⟨result, state'⟩
                simp only []
                cases result with
                | none =>
                    simp only [holBind_ret, holMrec_simps_tau]
                    rfl
                | some res =>
                    cases res with
                    | error => simp only [holBind_ret, holMrec_simps_ret]
                    | timeOut => simp only [holBind_ret, holMrec_simps_ret]
                    | «break» => simp only [holBind_ret, holMrec_simps_ret]
                    | «continue» =>
                        simp only [holBind_ret, holMrec_simps_tau]
                        rfl
                    | returned _ => simp only [holBind_ret, holMrec_simps_ret]
                    | exception _ _ => simp only [holBind_ret, holMrec_simps_ret]
                    | finalFfi _ => simp only [holBind_ret, holMrec_simps_ret]
      | rStruct fields => simp only [holBind_ret, holMrec_simps_ret]
      | nStruct name fields => simp only [holBind_ret, holMrec_simps_ret]

section

open PanSemStateFiniteExact

/-- HOL `mrec_h_handle_deccall_ret_lemma` (`pan_itreeSemScript.sml:1463-1483`):
    `mrec` of the dec-call answer handler.  A matching `Return` runs the
    continuation and restores the caller's binding of the result variable; every
    other answer becomes an `Error` or propagates with emptied locals. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_h_handle_deccall_ret_lemma" 1463
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
theorem holMrecHandleDecCallRetLemma {width : Nat} [NeZero width]
    (resultVariable : MlS) (shape : ShapeHOL) (continuation : ProgHOL width)
    (resultShape : ShapeHOL) (state : PanBStateFiniteExact width)
    (answer : (HolFfiOutcome ⊕ List (BitVec 8)) ⊕
      (Option (PanSemResultExact width) × PanBStateFiniteExact width)) :
    holMrec hProgStep
      (hHandleDecCallRet (β := HolFfiOutcome ⊕ List (BitVec 8)) (γ := ProgHOL width)
        (δ := HolFfiName × List (BitVec 8) × List (BitVec 8))
        (ε := HolFfiOutcome ⊕ List (BitVec 8)) (ζ := HolFfiOutcome ⊕ List (BitVec 8))
        resultVariable shape continuation resultShape state answer) =
      match answer with
      | .inl _ => ret (.inr (some .error, state))
      | .inr (none, state') => ret (.inr (some .error, state'))
      | .inr (some .break, state') => ret (.inr (some .error, state'))
      | .inr (some .continue, state') => ret (.inr (some .error, state'))
      | .inr (some (.returned returnValue), state') =>
          if shapeEqHOL (shapeOfHOLExact returnValue) shape ∧
              shapeEqHOL (shapeOfHOLExact returnValue) resultShape then
            tau (holBind
              (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) continuation
                (setVarBState resultVariable returnValue { state' with locals := state.locals }))
              (fun a => holMrec hProgStep
                (ret (.inr (match a with
                  | .inl _ => (some .error, state')
                  | .inr (result, state'') =>
                      (result, { state'' with
                        locals := resVarHOLFinite state''.locals
                          (resultVariable, state.locals.lookup resultVariable) }))))))
          else ret (.inr (some .error, state'))
      | .inr (result, state') => ret (.inr (result, emptyLocalsBState state')) := by
  simp only [hHandleDecCallRet]
  cases answer with
  | inl _ => simp only [holMrec_simps_ret]
  | inr answer =>
      rcases answer with ⟨result, state'⟩
      cases result with
      | none => simp only [holMrec_simps_ret]
      | some res =>
          cases res with
          | error => simp only [holMrec_simps_ret]
          | timeOut => simp only [holMrec_simps_ret]
          | «break» => simp only [holMrec_simps_ret]
          | «continue» => simp only [holMrec_simps_ret]
          | returned returnValue =>
              by_cases hc : shapeEqHOL (shapeOfHOLExact returnValue) shape = true ∧
                  shapeEqHOL (shapeOfHOLExact returnValue) resultShape = true
              · simp only [hc, and_true, ite_true, resVarHOLFinite_classical,
                  holMrec_simps_vis_inl, holMrec_bind]
                rw [show hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) continuation
                    (setVarBState resultVariable returnValue
                      { state' with locals := state.locals }) =
                    holMrec hProgStep (hProg (β := HolFfiOutcome ⊕ List (BitVec 8))
                      (continuation, setVarBState resultVariable returnValue
                        { state' with locals := state.locals })) from rfl]
                congr 1
                congr 1
                funext a
                cases a with
                | inl _ => simp only [holMrec_simps_ret]
                | inr answer =>
                    rcases answer with ⟨result, state''⟩
                    simp only [holMrec_simps_ret]
              · simp only [hc, ite_false, holMrec_simps_ret]
          | exception exceptionId exceptionValue => simp only [holMrec_simps_ret]
          | finalFfi event => simp only [holMrec_simps_ret]

end

/-- HOL `mrec_h_handle_call_ret_lemma` (`pan_itreeSemScript.sml:1423-1457`):
    `mrec` of the call answer handler: a matching `Exception` runs the handler
    program, a matching `Return` finishes or stores the value in the declared
    variable, and every other answer becomes an `Error` or propagates. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_h_handle_call_ret_lemma" 1423
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
theorem holMrecHandleCallRetLemma {width : Nat} [NeZero width]
    (callType : Option (Option (VarKind × MlS) × Option (MlS × MlS × ProgHOL width)))
    (resultShape : ShapeHOL) (state : PanBStateFiniteExact width)
    (answer : (HolFfiOutcome ⊕ List (BitVec 8)) ⊕
      (Option (PanSemResultExact width) × PanBStateFiniteExact width)) :
    holMrec hProgStep
      (hHandleCallRet (β := HolFfiOutcome ⊕ List (BitVec 8)) (γ := ProgHOL width)
        (δ := HolFfiName × List (BitVec 8) × List (BitVec 8))
        (ε := HolFfiOutcome ⊕ List (BitVec 8)) (ζ := HolFfiOutcome ⊕ List (BitVec 8))
        callType resultShape state answer) =
      match answer with
      | .inl _ => ret (.inr (some .error, state))
      | .inr (none, state') => ret (.inr (some .error, state'))
      | .inr (some .break, state') => ret (.inr (some .error, state'))
      | .inr (some .continue, state') => ret (.inr (some .error, state'))
      | .inr (some (.exception exceptionId exceptionValue), state') =>
          match callType with
          | some (_, some (handlerId, handlerVariable, handlerProgram)) =>
              if exceptionId = handlerId then
                match state.eshapes.lookup exceptionId with
                | some shape =>
                    if shapeEqHOL (shapeOfHOLExact exceptionValue) shape ∧
                        isValidValueBState state .local handlerVariable exceptionValue then
                      tau (holBind
                        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) handlerProgram
                          (setVarBState handlerVariable exceptionValue
                            { state' with locals := state.locals }))
                        (fun a => holMrec hProgStep
                          (ret (.inr (match a with
                            | .inl _ => (some .error, state')
                            | .inr answer' => answer')))))
                    else ret (.inr (some .error, state'))
                | none => ret (.inr (some .error, state'))
              else ret (.inr (some (.exception exceptionId exceptionValue),
                emptyLocalsBState state'))
          | _ => ret (.inr (some (.exception exceptionId exceptionValue),
              emptyLocalsBState state'))
      | .inr (some (.returned returnValue), state') =>
          if shapeEqHOL (shapeOfHOLExact returnValue) resultShape = false then
            ret (.inr (some .error, state'))
          else
            match callType with
            | none => ret (.inr (some (.returned returnValue), emptyLocalsBState state'))
            | some (none, _) => ret (.inr (none, { state' with locals := state.locals }))
            | some (some (kind, name), _) =>
                if isValidValueBState state kind name returnValue then
                  ret (.inr (none, setKvarBState kind name returnValue
                    { state' with locals := state.locals }))
                else ret (.inr (some .error, state'))
      | .inr (result, state') => ret (.inr (result, emptyLocalsBState state')) := by
  simp only [hHandleCallRet]
  cases answer with
  | inl _ => simp only [holMrec_simps_ret]
  | inr answer =>
      rcases answer with ⟨result, state'⟩
      cases result with
      | none => simp only [holMrec_simps_ret]
      | some res =>
          cases res with
          | error => simp only [holMrec_simps_ret]
          | timeOut => simp only [holMrec_simps_ret]
          | «break» => simp only [holMrec_simps_ret]
          | «continue» => simp only [holMrec_simps_ret]
          | returned returnValue =>
              cases hs : shapeEqHOL (shapeOfHOLExact returnValue) resultShape with
              | true =>
                  simp only [hs, ite_true, Bool.true_eq_false, ite_false]
                  cases hc : callType with
                  | none => simp only [holMrec_simps_ret]
                  | some inner =>
                      rcases inner with ⟨kindOption, rest⟩
                      cases kindOption with
                      | none => simp only [holMrec_simps_ret]
                      | some binding =>
                          rcases binding with ⟨kind, name⟩
                          cases hv : isValidValueBState state kind name returnValue with
                          | true => simp only [hv, ite_true, holMrec_simps_ret]
                          | false =>
                              simp only [hv, Bool.false_eq_true, ite_false, holMrec_simps_ret]
              | false => simp only [hs, Bool.false_eq_true, ite_false, ite_true,
                  holMrec_simps_ret]
          | exception exceptionId exceptionValue =>
              cases hc : callType with
              | none => simp [holMrec_simps_ret]
              | some inner =>
                  rcases inner with ⟨kindOption, handler⟩
                  cases handler with
                  | none =>
                      cases kindOption with
                      | none => simp [holMrec_simps_ret]
                      | some binding => simp [holMrec_simps_ret]
                  | some handlerInfo =>
                      rcases handlerInfo with ⟨handlerId, handlerVariable, handlerProgram⟩
                      cases kindOption
                      all_goals
                        by_cases he : exceptionId = handlerId
                        · simp only [he, ite_true]
                          cases hl : state.eshapes.lookup handlerId with
                          | none => simp [holMrec_simps_ret]
                          | some shape =>
                              by_cases hb : shapeEqHOL (shapeOfHOLExact exceptionValue) shape =
                                  true ∧
                                  isValidValueBState state .local handlerVariable
                                    exceptionValue = true
                              · simp only [hb, and_true, ite_true, holMrec_simps_vis_inl,
                                  holMrec_bind]
                                rw [show hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                    handlerProgram
                                    (setVarBState handlerVariable exceptionValue
                                      { state' with locals := state.locals }) =
                                    holMrec hProgStep
                                      (hProg (β := HolFfiOutcome ⊕ List (BitVec 8))
                                        (handlerProgram, setVarBState handlerVariable
                                          exceptionValue { state' with locals := state.locals }))
                                    from rfl]
                                congr 1
                                congr 1
                                funext a
                                cases a with
                                | inl _ => simp only [holMrec_simps_ret]
                                | inr answer' =>
                                    rcases answer' with ⟨result', state''⟩
                                    simp only [holMrec_simps_ret]
                              · simp only [hb, ite_false, holMrec_simps_ret]
                        · simp only [he, ite_false, holMrec_simps_ret]
          | finalFfi event => simp only [holMrec_simps_ret]

section

open PanSemStateFiniteExact

/-- HOL `mrec_Call` (`pan_itreeSemScript.sml:1390-1401`): a call evaluates its
    arguments, looks the callee up and runs it, then hands the answer to
    `h_handle_call_ret`.  HOL's source spells a redundant trailing `_` arm
    after the `SOME` case; the typed capture `mrec_Call_typed` elaborates the
    case to exactly the `NONE` and `SOME (q,r,rsh)` arms, which is what the
    Lean match has. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_Call" 1390
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
theorem holMrecCall {width : Nat} [NeZero width]
    (callType : Option (Option (VarKind × MlS) × Option (MlS × MlS × ProgHOL width)))
    (functionName : MlS) (arguments : List (ExpHOL width))
    (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs] :
    hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
        (ProgHOL.call callType functionName arguments) state =
      match arguments.mapM (evalBStateHOLFinite state) with
      | none => ret (.inr (some .error, state))
      | some args =>
          match lookupCodeCanonicalHOL state.code functionName args with
          | none => ret (.inr (some .error, state))
          | some (calleeProgram, newLocals, resultShape) =>
              tau (holBind
                (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) calleeProgram
                  { state with locals := newLocals })
                (fun a => holMrec hProgStep
                  (hHandleCallRet callType resultShape state a))) := by
  rw [hProgMrec]
  rw [show hProg (β := HolFfiOutcome ⊕ List (BitVec 8))
      (ProgHOL.call callType functionName arguments, state) =
      hProgCall callType functionName arguments state from rfl]
  rw [hProgCall]
  simp only [holMapMEvalClassical, lookupCodeCanonicalHOL_classical]
  cases hm : List.mapM (fun e => @evalBStateHOLFinite width _ state
      (fun a => Classical.propDecidable (state.memaddrs a)) e) arguments with
  | none => simp only [holMrec_simps_ret]
  | some args =>
      simp
      split
      · rename_i hsome
        simp only [hsome, holMrec_simps_vis_inl, holMrec_bind]
        congr 1
      · rename_i hnone
        simp only [hnone, holMrec_simps_ret]

/-- HOL `mrec_DecCall` (`pan_itreeSemScript.sml:1407-1419`): as `mrec_Call`, but
    the callee's answer goes through `h_handle_deccall_ret` with the declared
    result variable, shape and continuation.  The typed capture
    `mrec_DecCall_typed` has exactly the `NONE` and `SOME (q,r,rsh)` arms of
    the source's `lookup_code` case. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_DecCall" 1407
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
theorem holMrecDecCall {width : Nat} [NeZero width]
    (resultVariable : MlS) (shape : ShapeHOL) (functionName : MlS)
    (arguments : List (ExpHOL width)) (continuation : ProgHOL width)
    (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs] :
    hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
        (ProgHOL.decCall resultVariable shape functionName arguments continuation) state =
      match arguments.mapM (evalBStateHOLFinite state) with
      | none => ret (.inr (some .error, state))
      | some args =>
          match lookupCodeCanonicalHOL state.code functionName args with
          | none => ret (.inr (some .error, state))
          | some (calleeProgram, newLocals, resultShape) =>
              tau (holBind
                (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) calleeProgram
                  { state with locals := newLocals })
                (fun a => holMrec hProgStep
                  (hHandleDecCallRet resultVariable shape continuation resultShape state a))) := by
  rw [hProgMrec]
  rw [show hProg (β := HolFfiOutcome ⊕ List (BitVec 8))
      (ProgHOL.decCall resultVariable shape functionName arguments continuation, state) =
      hProgDecCall resultVariable shape functionName arguments continuation state from rfl]
  rw [hProgDecCall]
  simp only [holMapMEvalClassical, lookupCodeCanonicalHOL_classical]
  cases hm : List.mapM (fun e => @evalBStateHOLFinite width _ state
      (fun a => Classical.propDecidable (state.memaddrs a)) e) arguments with
  | none => simp only [holMrec_simps_ret]
  | some args =>
      simp
      split
      · rename_i hsome
        simp only [hsome, holMrec_simps_vis_inl, holMrec_bind]
        congr 1
      · rename_i hnone
        simp only [hnone, holMrec_simps_ret]

/-- HOL `mrec_ShMemLoad` (`pan_itreeSemScript.sml:1222-1283`): a shared-memory
    load emits the `MappedRead` request and answers it — an outcome becomes a
    final event with emptied locals, returned bytes of the word's length are
    stored in the kvar, and any other answer becomes an error. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_ShMemLoad" 1222
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
theorem holMrecShMemLoad {width : Nat} [NeZero width]
    (operation : OpSize) (kind : VarKind) (name : MlS)
    (address : ExpHOL width) (state : PanBStateFiniteExact width)
    [DecidablePred state.memaddrs] [DecidablePred state.shMemaddrs] :
    hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
        (ProgHOL.shMemLoad operation kind name address) state =
      match (evalBStateHOLFinite state address, lookupKvarBState kind name state) with
      | (some (.val (.word wordAddress)), some (.val _)) =>
          if nbOpHOL operation = 0 then
            if state.shMemaddrs wordAddress then
              vis (HolFfiName.sharedMem HolShmemOp.mappedRead, [(0 : BitVec 8)],
                  HolByte.wordToBytes wordAddress false)
                (fun answer => tau (holMrec hProgStep (ret (.inr (match answer with
                  | .inl (.inl outcome) =>
                      (some (.finalFfi (HolFinalEvent.mk
                        (HolFfiName.sharedMem HolShmemOp.mappedRead) [(0 : BitVec 8)]
                        (HolByte.wordToBytes wordAddress false) outcome)),
                        emptyLocalsBState state)
                  | .inl (.inr newBytes) =>
                      if newBytes.length =
                          (HolByte.wordToBytes wordAddress false).length then
                        (none, setKvarBState kind name
                          (.val (.word (HolByte.wordOfBytes false 0 newBytes))) state)
                      else
                        (some (.finalFfi (HolFinalEvent.mk
                          (HolFfiName.sharedMem HolShmemOp.mappedRead) [(0 : BitVec 8)]
                          (HolByte.wordToBytes wordAddress false) HolFfiOutcome.failed)),
                          emptyLocalsBState state)
                  | .inr _ => (some .error, state))))))
            else ret (.inr (some .error, state))
          else
            if state.shMemaddrs (panByteAlignHOL wordAddress) then
              vis (HolFfiName.sharedMem HolShmemOp.mappedRead,
                  [BitVec.ofNat 8 (nbOpHOL operation)],
                  HolByte.wordToBytes wordAddress false)
                (fun answer => tau (holMrec hProgStep (ret (.inr (match answer with
                  | .inl (.inl outcome) =>
                      (some (.finalFfi (HolFinalEvent.mk
                        (HolFfiName.sharedMem HolShmemOp.mappedRead)
                        [BitVec.ofNat 8 (nbOpHOL operation)]
                        (HolByte.wordToBytes wordAddress false) outcome)),
                        emptyLocalsBState state)
                  | .inl (.inr newBytes) =>
                      if newBytes.length =
                          (HolByte.wordToBytes wordAddress false).length then
                        (none, setKvarBState kind name
                          (.val (.word (HolByte.wordOfBytes false 0 newBytes))) state)
                      else
                        (some (.finalFfi (HolFinalEvent.mk
                          (HolFfiName.sharedMem HolShmemOp.mappedRead)
                          [BitVec.ofNat 8 (nbOpHOL operation)]
                          (HolByte.wordToBytes wordAddress false) HolFfiOutcome.failed)),
                          emptyLocalsBState state)
                  | .inr _ => (some .error, state))))))
            else ret (.inr (some .error, state))
      | (_, _) => ret (.inr (some .error, state)) := by
  rw [hProgMrec]
  rw [show hProg (β := HolFfiOutcome ⊕ List (BitVec 8))
      (ProgHOL.shMemLoad operation kind name address, state) =
      hProgShMemLoad (eventWidth := 8) operation kind name address state from rfl]
  rw [hProgShMemLoad]
  simp only [evalBStateHOLFinite_classical, holIteClassical]
  cases ha : @evalBStateHOLFinite width _ state
      (fun a => Classical.propDecidable (state.memaddrs a)) address with
  | none => simp only [holMrec_simps_ret]
  | some addressValue =>
      cases addressValue with
      | val wordValue =>
          cases wordValue with
          | word wordAddress =>
              cases hk : lookupKvarBState kind name state with
              | none => simp only [holMrec_simps_ret]
              | some kvarValue =>
                  cases kvarValue with
                  | val _ =>
                      by_cases hb : nbOpHOL operation = 0
                      · by_cases hm : state.shMemaddrs wordAddress
                        · simp only [ite_eq_left hb, ite_eq_left hm, holMrec_simps_vis_inr]
                          have h0 : BitVec.ofNat 8 0 = (0 : BitVec 8) := by decide
                          simp only [hb, h0]
                          unfold hProgStep
                          congr 1
                          funext x
                          cases x with
                          | inl y =>
                              cases y with
                              | inl o => rfl
                              | inr nb =>
                                  simp only [holIteClassical]
                          | inr v => rfl
                        · simp only [ite_eq_left hb, ite_eq_right hm, holMrec_simps_ret]
                      · by_cases hm : state.shMemaddrs (panByteAlignHOL wordAddress)
                        · simp only [ite_eq_right hb, ite_eq_left hm, holMrec_simps_vis_inr]
                          unfold hProgStep
                          congr 1
                          funext x
                          cases x with
                          | inl y =>
                              cases y with
                              | inl o => rfl
                              | inr nb => rfl
                          | inr v => rfl
                        · simp only [ite_eq_right hb, ite_eq_right hm, holMrec_simps_ret]
                  | rStruct _ => simp only [holMrec_simps_ret]
                  | nStruct _ _ => simp only [holMrec_simps_ret]
      | rStruct _ => simp only [holMrec_simps_ret]
      | nStruct _ _ => simp only [holMrec_simps_ret]

/-- HOL `mrec_ShMemStore` (`pan_itreeSemScript.sml:1285-1345`): a shared-memory
    store emits the `MappedWrite` request with the value bytes (truncated to
    `nb_op op` unless it is zero) followed by the address bytes, and only checks
    the length of the returned bytes; the state is unchanged. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_ShMemStore" 1285
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
theorem holMrecShMemStore {width : Nat} [NeZero width]
    (operation : OpSize) (address value : ExpHOL width)
    (state : PanBStateFiniteExact width)
    [DecidablePred state.memaddrs] [DecidablePred state.shMemaddrs] :
    hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
        (ProgHOL.shMemStore operation address value) state =
      match (evalBStateHOLFinite state address, evalBStateHOLFinite state value) with
      | (some (.val (.word wordAddress)), some (.val (.word wordValue))) =>
          if nbOpHOL operation = 0 then
            if state.shMemaddrs wordAddress then
              vis (HolFfiName.sharedMem HolShmemOp.mappedWrite, [(0 : BitVec 8)],
                  HolByte.wordToBytes wordValue false ++
                    HolByte.wordToBytes wordAddress false)
                (fun answer => tau (holMrec hProgStep (ret (.inr (match answer with
                  | .inl (.inl outcome) =>
                      (some (.finalFfi (HolFinalEvent.mk
                        (HolFfiName.sharedMem HolShmemOp.mappedWrite) [(0 : BitVec 8)]
                        (HolByte.wordToBytes wordValue false ++
                          HolByte.wordToBytes wordAddress false) outcome)),
                        state)
                  | .inl (.inr newBytes) =>
                      if newBytes.length =
                          (HolByte.wordToBytes wordValue false ++
                            HolByte.wordToBytes wordAddress false).length then
                        (none, state)
                      else
                        (some (.finalFfi (HolFinalEvent.mk
                          (HolFfiName.sharedMem HolShmemOp.mappedWrite) [(0 : BitVec 8)]
                          (HolByte.wordToBytes wordValue false ++
                            HolByte.wordToBytes wordAddress false) HolFfiOutcome.failed)),
                          state)
                  | .inr _ => (some .error, state))))))
            else ret (.inr (some .error, state))
          else
            if state.shMemaddrs (panByteAlignHOL wordAddress) then
              vis (HolFfiName.sharedMem HolShmemOp.mappedWrite,
                  [BitVec.ofNat 8 (nbOpHOL operation)],
                  (HolByte.wordToBytes wordValue false).take (nbOpHOL operation) ++
                    HolByte.wordToBytes wordAddress false)
                (fun answer => tau (holMrec hProgStep (ret (.inr (match answer with
                  | .inl (.inl outcome) =>
                      (some (.finalFfi (HolFinalEvent.mk
                        (HolFfiName.sharedMem HolShmemOp.mappedWrite)
                        [BitVec.ofNat 8 (nbOpHOL operation)]
                        ((HolByte.wordToBytes wordValue false).take (nbOpHOL operation) ++
                          HolByte.wordToBytes wordAddress false) outcome)),
                        state)
                  | .inl (.inr newBytes) =>
                      if newBytes.length =
                          ((HolByte.wordToBytes wordValue false).take
                            (nbOpHOL operation) ++
                            HolByte.wordToBytes wordAddress false).length then
                        (none, state)
                      else
                        (some (.finalFfi (HolFinalEvent.mk
                          (HolFfiName.sharedMem HolShmemOp.mappedWrite)
                          [BitVec.ofNat 8 (nbOpHOL operation)]
                          ((HolByte.wordToBytes wordValue false).take
                            (nbOpHOL operation) ++
                            HolByte.wordToBytes wordAddress false) HolFfiOutcome.failed)),
                          state)
                  | .inr _ => (some .error, state))))))
            else ret (.inr (some .error, state))
      | (_, _) => ret (.inr (some .error, state)) := by
  rw [hProgMrec]
  rw [show hProg (β := HolFfiOutcome ⊕ List (BitVec 8))
      (ProgHOL.shMemStore operation address value, state) =
      hProgShMemStore (eventWidth := 8) operation address value state from rfl]
  rw [hProgShMemStore]
  simp only [evalBStateHOLFinite_classical, holIteClassical]
  cases ha : @evalBStateHOLFinite width _ state
      (fun a => Classical.propDecidable (state.memaddrs a)) address with
  | none => simp only [holMrec_simps_ret]
  | some addressValue =>
      cases addressValue with
      | val wordValue =>
          cases wordValue with
          | word wordAddress =>
              cases he : @evalBStateHOLFinite width _ state
                  (fun a => Classical.propDecidable (state.memaddrs a)) value with
              | none => simp only [holMrec_simps_ret]
              | some valueValue =>
                  cases valueValue with
                  | val wordValue' =>
                      cases wordValue' with
                      | word wordValue =>
                          by_cases hb : nbOpHOL operation = 0
                          · by_cases hm : state.shMemaddrs wordAddress
                            · simp only [ite_eq_left hb, ite_eq_left hm, holMrec_simps_vis_inr]
                              have h0 : BitVec.ofNat 8 0 = (0 : BitVec 8) := by decide
                              simp only [hb, h0]
                              unfold hProgStep
                              congr 1
                              funext x
                              cases x with
                              | inl y =>
                                  cases y with
                                  | inl o => rfl
                                  | inr nb =>
                                      simp only [holIteClassical]
                              | inr v => rfl
                            · simp only [ite_eq_left hb, ite_eq_right hm, holMrec_simps_ret]
                          · by_cases hm : state.shMemaddrs (panByteAlignHOL wordAddress)
                            · simp only [ite_eq_right hb, ite_eq_left hm, holMrec_simps_vis_inr]
                              unfold hProgStep
                              congr 1
                              funext x
                              cases x with
                              | inl y =>
                                  cases y with
                                  | inl o => rfl
                                  | inr nb => rfl
                              | inr v => rfl
                            · simp only [ite_eq_right hb, ite_eq_right hm, holMrec_simps_ret]
                  | rStruct _ => simp only [holMrec_simps_ret]
                  | nStruct _ _ => simp only [holMrec_simps_ret]
      | rStruct _ => simp only [holMrec_simps_ret]
      | nStruct _ _ => simp only [holMrec_simps_ret]

/-- HOL `mrec_ExtCall` (`pan_itreeSemScript.sml:1489-1526`): an external call
    reads the configuration and array byte arrays, emits the `ExtCall` event
    unless the name is empty, and answers it — an outcome becomes a final event
    with emptied locals, returned bytes of the array's length are written back
    into memory, and the empty-name case writes the array bytes directly. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_ExtCall" 1489
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
theorem holMrecExtCall {width : Nat} [NeZero width]
    (functionName : MlS) (configurationPtr configurationLength
      arrayPointer arrayLength : ExpHOL width)
    (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs] :
    hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
        (ProgHOL.extCall functionName configurationPtr configurationLength
          arrayPointer arrayLength) state =
      match (evalBStateHOLFinite state configurationPtr,
          evalBStateHOLFinite state configurationLength,
          evalBStateHOLFinite state arrayPointer,
          evalBStateHOLFinite state arrayLength) with
      | (some (.val (.word configurationAddress)), some (.val (.word configurationSize)),
          some (.val (.word arrayAddress)), some (.val (.word arraySize))) =>
          match (readBytearrayWordHOL (byteWidth := 8) configurationAddress
                configurationSize.toNat
                (@panMemLoadByteWord8HOL width _ state.memory state.memaddrs
                  (fun a => Classical.propDecidable (state.memaddrs a)) state.be),
              readBytearrayWordHOL (byteWidth := 8) arrayAddress arraySize.toNat
                (@panMemLoadByteWord8HOL width _ state.memory state.memaddrs
                  (fun a => Classical.propDecidable (state.memaddrs a)) state.be)) with
          | (some configurationBytes, some arrayBytes) =>
              if functionName.explode ≠ [] then
                vis (HolFfiName.extCall functionName, configurationBytes, arrayBytes)
                  (fun answer => tau (holMrec hProgStep (ret (.inr (match answer with
                    | .inl (.inl outcome) =>
                        (some (.finalFfi (HolFinalEvent.mk
                          (HolFfiName.extCall functionName) configurationBytes
                          arrayBytes outcome)), emptyLocalsBState state)
                    | .inl (.inr newBytes) =>
                        if newBytes.length = arrayBytes.length then
                          (none, { state with memory :=
                            (@panWriteBytearrayWord8HOL width _ arrayAddress newBytes
                              state.memory state.memaddrs
                              (fun a => Classical.propDecidable (state.memaddrs a))
                              state.be) })
                        else
                          (some (.finalFfi (HolFinalEvent.mk
                            (HolFfiName.extCall functionName) configurationBytes
                            arrayBytes HolFfiOutcome.failed)),
                            emptyLocalsBState state)
                    | .inr _ => (some .error, state))))))
              else
                ret (.inr (none, { state with memory :=
                  (@panWriteBytearrayWord8HOL width _ arrayAddress arrayBytes
                    state.memory state.memaddrs
                    (fun a => Classical.propDecidable (state.memaddrs a))
                    state.be) }))
          | (_, _) => ret (.inr (some .error, state))
      | (_, _, _, _) => ret (.inr (some .error, state)) := by
  rw [hProgMrec]
  rw [show hProg (β := HolFfiOutcome ⊕ List (BitVec 8))
      (ProgHOL.extCall functionName configurationPtr configurationLength
        arrayPointer arrayLength, state) =
      hProgExtCall functionName configurationPtr configurationLength
        arrayPointer arrayLength state from rfl]
  rw [hProgExtCall]
  simp only [evalBStateHOLFinite_classical, holIteClassical]
  cases h1 : @evalBStateHOLFinite width _ state
      (fun a => Classical.propDecidable (state.memaddrs a)) configurationPtr with
  | none => simp only [holMrec_simps_ret]
  | some v1 =>
      cases v1 with
      | val w1 =>
          cases w1 with
          | word configurationAddress =>
              cases h2 : @evalBStateHOLFinite width _ state
                  (fun a => Classical.propDecidable (state.memaddrs a))
                  configurationLength with
              | none => simp only [holMrec_simps_ret]
              | some v2 =>
                  cases v2 with
                  | val w2 =>
                      cases w2 with
                      | word configurationSize =>
                          cases h3 : @evalBStateHOLFinite width _ state
                              (fun a => Classical.propDecidable (state.memaddrs a))
                              arrayPointer with
                          | none => simp only [holMrec_simps_ret]
                          | some v3 =>
                              cases v3 with
                              | val w3 =>
                                  cases w3 with
                                  | word arrayAddress =>
                                      cases h4 : @evalBStateHOLFinite width _ state
                                          (fun a => Classical.propDecidable
                                            (state.memaddrs a)) arrayLength with
                                      | none => simp only [holMrec_simps_ret]
                                      | some v4 =>
                                          cases v4 with
                                          | val w4 =>
                                              cases w4 with
                                              | word arraySize =>
                                                  simp only [readBytearrayWordHOL]
                                                  cases hread1 : readBytearrayGenericHOL
                                                      configurationAddress
                                                      configurationSize.toNat
                                                      (@panMemLoadByteWord8HOL width _
                                                        state.memory state.memaddrs
                                                        (fun a => Classical.propDecidable
                                                          (state.memaddrs a)) state.be) with
                                                  | none => simp only [holMrec_simps_ret]
                                                  | some configurationBytes =>
                                                      cases hread2 : readBytearrayGenericHOL
                                                          arrayAddress
                                                          arraySize.toNat
                                                          (@panMemLoadByteWord8HOL width _
                                                            state.memory state.memaddrs
                                                            (fun a => Classical.propDecidable
                                                              (state.memaddrs a)) state.be) with
                                                      | none => simp only [holMrec_simps_ret]
                                                      | some arrayBytes =>
                                                          by_cases hn :
                                                              functionName.explode ≠ []
                                                          · simp only [ite_eq_left hn,
                                                              holMrec_simps_vis_inr]
                                                            unfold hProgStep
                                                            congr 1
                                                            funext x
                                                            cases x with
                                                            | inl y =>
                                                                cases y with
                                                                | inl o => rfl
                                                                | inr nb =>
                                                                    rfl
                                                            | inr v => rfl
                                                          · simp only [ite_eq_right hn,
                                                              holMrec_simps_ret]
                                          | rStruct _ => simp only [holMrec_simps_ret]
                                          | nStruct _ _ => simp only [holMrec_simps_ret]
                              | rStruct _ => simp only [holMrec_simps_ret]
                              | nStruct _ _ => simp only [holMrec_simps_ret]
                  | rStruct _ => simp only [holMrec_simps_ret]
                  | nStruct _ _ => simp only [holMrec_simps_ret]
      | rStruct _ => simp only [holMrec_simps_ret]
      | nStruct _ _ => simp only [holMrec_simps_ret]

end

open PanSemStateFiniteExact

/-- HOL `mrec_prog_simps` (`pan_itreeSemScript.sml:1386-1388`): the `LIST_CONJ`
    of the non-recursive `mrec` equations in source order (`mrec_prog_triv`,
    `mrec_Return`, `mrec_Raise`, `mrec_Dec`, `mrec_Assign`, `mrec_Primitive`,
    `mrec_Store`, `mrec_Store32`, `mrec_StoreByte`).  Each conjunct keeps its own
    HOL quantifiers and binder order.  The `[DecidablePred state.memaddrs]`
    instance on the `Return` (and `Raise`, `Dec`, `Assign`, `Primitive`, `Store`)
    conjuncts is a rendering-only artifact of Lean's `evalBStateHOLFinite`, which
    needs a decider for the address predicate; HOL's `eval` is classical. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_prog_simps" 1386
  (words_as_type_indexed_bitvec)]
theorem holMrecProgSimps {width : Nat} [NeZero width] :
    (∀ (β γ δ ε ζ : Type) (state : PanBStateFiniteExact width)
        (tag text : MlS),
        (hProgMrec (β := β) ProgHOL.skip state = ret (.inr (none, state))) ∧
        (hProgMrec (β := γ) ProgHOL.break state =
          ret (.inr (some .break, state))) ∧
        (hProgMrec (β := δ) ProgHOL.tick state = ret (.inr (none, state))) ∧
        (hProgMrec (β := ε) (ProgHOL.annot tag text) state =
          ret (.inr (none, state))) ∧
        (hProgMrec (β := ζ) ProgHOL.continue state =
          ret (.inr (some .continue, state)))) ∧
    (∀ (β : Type) (expression : ExpHOL width)
        (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs],
        hProgMrec (β := β) (ProgHOL.return expression) state =
          ret (.inr (match evalBStateHOLFinite state expression with
          | none => (some .error, state)
          | some value =>
              if sizeOfShapeWithContextHOL state.structs (shapeOfHOLExact value) ≤ 32
              then (some (.returned value), emptyLocalsBState state)
              else (some .error, state)))) ∧
    (∀ (β : Type) (exceptionId : MlS) (expression : ExpHOL width)
        (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs],
        hProgMrec (β := β) (ProgHOL.raise exceptionId expression) state =
          ret (.inr (match (state.eshapes.lookup exceptionId,
              evalBStateHOLFinite state expression) with
          | (some shape, some value) =>
              if shapeEqHOL (shapeOfHOLExact value) shape ∧
                  sizeOfShapeWithContextHOL state.structs (shapeOfHOLExact value) ≤ 32
              then (some (.exception exceptionId value), emptyLocalsBState state)
              else (some .error, state)
          | _ => (some .error, state)))) ∧
    (∀ (name : MlS) (shape : ShapeHOL) (initializer : ExpHOL width)
        (body : ProgHOL width) (state : PanBStateFiniteExact width)
        [DecidablePred state.memaddrs],
        hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
            (ProgHOL.dec name shape initializer body) state =
          match evalBStateHOLFinite state initializer with
          | none => ret (.inr (some .error, state))
          | some value =>
              if shapeEqHOL (shapeOfHOLExact value) shape then
                tau (holBind
                  (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                    body (setVarBState name value state))
                  (fun a =>
                    ret (.inr (match a with
                      | .inl _ => (some .error, state)
                      | .inr (result, state') =>
                          (result, { state' with
                            locals := resVarHOLFinite state'.locals
                              (name, state.locals.lookup name) })))))
              else ret (.inr (some .error, state))) ∧
    (∀ (β : Type) (kind : VarKind) (name : MlS) (value : ExpHOL width)
        (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs],
        hProgMrec (β := β) (ProgHOL.assign kind name value) state =
          (match evalBStateHOLFinite state value with
          | none => ret (.inr (some .error, state))
          | some value' =>
              ret (.inr (if isValidValueBState state kind name value' then
                  (none, setKvarBState kind name value' state)
                else (some .error, state))))) ∧
    (∀ (β : Type) (name : MlS) (operation : PrimOp)
        (arguments : List (ExpHOL width))
        (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs],
        hProgMrec (β := β) (ProgHOL.primitive name operation arguments) state =
          ret (.inr (match arguments.mapM (evalBStateHOLFinite state) with
          | none => (some .error, state)
          | some values =>
              match panPrimopHOLExact operation values with
              | none => (some .error, state)
              | some value =>
                  if isValidValueBState state .local name value then
                    (none, setVarBState name value state)
                  else (some .error, state)))) ∧
    (∀ (β : Type) (destination source : ExpHOL width)
        (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs],
        hProgMrec (β := β) (ProgHOL.store destination source) state =
          ret (.inr (match (evalBStateHOLFinite state destination,
              evalBStateHOLFinite state source) with
          | (none, _) => (some .error, state)
          | (some (.val (.word _)), none) => (some .error, state)
          | (some (.val (.word address)), some value) =>
              match panMemStoresHOL address (flattenHOL value) state.memaddrs
                  state.memory with
              | some memory => (none, { state with memory := memory })
              | none => (some .error, state)
          | (some (.rStruct _), _) => (some .error, state)
          | (some (.nStruct _ _), _) => (some .error, state)))) ∧
    (∀ (β : Type) (destination source : ExpHOL width)
        (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs],
        hProgMrec (β := β) (ProgHOL.store32 destination source) state =
          ret (.inr (match (evalBStateHOLFinite state destination,
              evalBStateHOLFinite state source) with
          | (none, _) => (some .error, state)
          | (some (.val (.word _)), none) => (some .error, state)
          | (some (.val (.word address)), some (.val (.word value))) =>
              match panMemStore32HOL state.memory state.memaddrs state.be address
                  (BitVec.ofNat 32 value.toNat) with
              | some memory => (none, { state with memory := memory })
              | none => (some .error, state)
          | (some (.val _), _) => (some .error, state)
          | (some (.rStruct _), _) => (some .error, state)
          | (some (.nStruct _ _), _) => (some .error, state)))) ∧
    (∀ (β : Type) (destination source : ExpHOL width)
        (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs],
        hProgMrec (β := β) (ProgHOL.storeByte destination source) state =
          ret (.inr (match (evalBStateHOLFinite state destination,
              evalBStateHOLFinite state source) with
          | (none, _) => (some .error, state)
          | (some (.val (.word _)), none) => (some .error, state)
          | (some (.val (.word address)), some (.val (.word value))) =>
              match panMemStoreByteWord8HOL state.memory state.memaddrs state.be
                  address (BitVec.ofNat 8 value.toNat) with
              | some memory => (none, { state with memory := memory })
              | none => (some .error, state)
          | (some (.val _), _) => (some .error, state)
          | (some (.rStruct _), _) => (some .error, state)
          | (some (.nStruct _ _), _) => (some .error, state)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro β γ δ ε ζ state tag text
    exact holMrecProgTriv state tag text
  · intro β expression state inst
    exact holMrecReturn expression state
  · intro β exceptionId expression state inst
    exact holMrecRaise exceptionId expression state
  · intro name shape initializer body state inst
    exact holMrecDec name shape initializer body state
  · intro β kind name value state inst
    exact holMrecAssign kind name value state
  · intro β name operation arguments state inst
    exact holMrecPrimitive name operation arguments state
  · intro β destination source state inst
    exact holMrecStore destination source state
  · intro β destination source state inst
    exact holMrecStore32 destination source state
  · intro β destination source state inst
    exact holMrecStoreByte destination source state

/-- HOL `mrec_prog_nonrec` (`pan_itreeSemScript.sml:1529`): the `LIST_CONJ` of
    `mrec_prog_simps`, `mrec_ShMemStore`, `mrec_ShMemLoad`, `mrec_Seq`,
    `mrec_Call` and `mrec_DecCall`, in that order.  Each conjunct is the
    reviewed port of the corresponding theorem, so the statement is exactly
    HOL's conjunction of the six statements (HOL's `LIST_CONJ` does not
    flatten the nested `mrec_prog_simps` conjunction) and the proof is the
    conjunction introduction. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_prog_nonrec" 1530
  (words_as_type_indexed_bitvec)]
theorem holMrecProgNonrec {width : Nat} [NeZero width] :
    ((∀ (β γ δ ε ζ : Type) (state : PanBStateFiniteExact width)
        (tag text : MlS),
        (hProgMrec (β := β) ProgHOL.skip state = ret (.inr (none, state))) ∧
        (hProgMrec (β := γ) ProgHOL.break state =
          ret (.inr (some .break, state))) ∧
        (hProgMrec (β := δ) ProgHOL.tick state = ret (.inr (none, state))) ∧
        (hProgMrec (β := ε) (ProgHOL.annot tag text) state =
          ret (.inr (none, state))) ∧
        (hProgMrec (β := ζ) ProgHOL.continue state =
          ret (.inr (some .continue, state)))) ∧
    (∀ (β : Type) (expression : ExpHOL width)
        (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs],
        hProgMrec (β := β) (ProgHOL.return expression) state =
          ret (.inr (match evalBStateHOLFinite state expression with
          | none => (some .error, state)
          | some value =>
              if sizeOfShapeWithContextHOL state.structs (shapeOfHOLExact value) ≤ 32
              then (some (.returned value), emptyLocalsBState state)
              else (some .error, state)))) ∧
    (∀ (β : Type) (exceptionId : MlS) (expression : ExpHOL width)
        (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs],
        hProgMrec (β := β) (ProgHOL.raise exceptionId expression) state =
          ret (.inr (match (state.eshapes.lookup exceptionId,
              evalBStateHOLFinite state expression) with
          | (some shape, some value) =>
              if shapeEqHOL (shapeOfHOLExact value) shape ∧
                  sizeOfShapeWithContextHOL state.structs (shapeOfHOLExact value) ≤ 32
              then (some (.exception exceptionId value), emptyLocalsBState state)
              else (some .error, state)
          | _ => (some .error, state)))) ∧
    (∀ (name : MlS) (shape : ShapeHOL) (initializer : ExpHOL width)
        (body : ProgHOL width) (state : PanBStateFiniteExact width)
        [DecidablePred state.memaddrs],
        hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
            (ProgHOL.dec name shape initializer body) state =
          match evalBStateHOLFinite state initializer with
          | none => ret (.inr (some .error, state))
          | some value =>
              if shapeEqHOL (shapeOfHOLExact value) shape then
                tau (holBind
                  (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                    body (setVarBState name value state))
                  (fun a =>
                    ret (.inr (match a with
                      | .inl _ => (some .error, state)
                      | .inr (result, state') =>
                          (result, { state' with
                            locals := resVarHOLFinite state'.locals
                              (name, state.locals.lookup name) })))))
              else ret (.inr (some .error, state))) ∧
    (∀ (β : Type) (kind : VarKind) (name : MlS) (value : ExpHOL width)
        (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs],
        hProgMrec (β := β) (ProgHOL.assign kind name value) state =
          (match evalBStateHOLFinite state value with
          | none => ret (.inr (some .error, state))
          | some value' =>
              ret (.inr (if isValidValueBState state kind name value' then
                  (none, setKvarBState kind name value' state)
                else (some .error, state))))) ∧
    (∀ (β : Type) (name : MlS) (operation : PrimOp)
        (arguments : List (ExpHOL width))
        (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs],
        hProgMrec (β := β) (ProgHOL.primitive name operation arguments) state =
          ret (.inr (match arguments.mapM (evalBStateHOLFinite state) with
          | none => (some .error, state)
          | some values =>
              match panPrimopHOLExact operation values with
              | none => (some .error, state)
              | some value =>
                  if isValidValueBState state .local name value then
                    (none, setVarBState name value state)
                  else (some .error, state)))) ∧
    (∀ (β : Type) (destination source : ExpHOL width)
        (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs],
        hProgMrec (β := β) (ProgHOL.store destination source) state =
          ret (.inr (match (evalBStateHOLFinite state destination,
              evalBStateHOLFinite state source) with
          | (none, _) => (some .error, state)
          | (some (.val (.word _)), none) => (some .error, state)
          | (some (.val (.word address)), some value) =>
              match panMemStoresHOL address (flattenHOL value) state.memaddrs
                  state.memory with
              | some memory => (none, { state with memory := memory })
              | none => (some .error, state)
          | (some (.rStruct _), _) => (some .error, state)
          | (some (.nStruct _ _), _) => (some .error, state)))) ∧
    (∀ (β : Type) (destination source : ExpHOL width)
        (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs],
        hProgMrec (β := β) (ProgHOL.store32 destination source) state =
          ret (.inr (match (evalBStateHOLFinite state destination,
              evalBStateHOLFinite state source) with
          | (none, _) => (some .error, state)
          | (some (.val (.word _)), none) => (some .error, state)
          | (some (.val (.word address)), some (.val (.word value))) =>
              match panMemStore32HOL state.memory state.memaddrs state.be address
                  (BitVec.ofNat 32 value.toNat) with
              | some memory => (none, { state with memory := memory })
              | none => (some .error, state)
          | (some (.val _), _) => (some .error, state)
          | (some (.rStruct _), _) => (some .error, state)
          | (some (.nStruct _ _), _) => (some .error, state)))) ∧
    (∀ (β : Type) (destination source : ExpHOL width)
        (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs],
        hProgMrec (β := β) (ProgHOL.storeByte destination source) state =
          ret (.inr (match (evalBStateHOLFinite state destination,
              evalBStateHOLFinite state source) with
          | (none, _) => (some .error, state)
          | (some (.val (.word _)), none) => (some .error, state)
          | (some (.val (.word address)), some (.val (.word value))) =>
              match panMemStoreByteWord8HOL state.memory state.memaddrs state.be
                  address (BitVec.ofNat 8 value.toNat) with
              | some memory => (none, { state with memory := memory })
              | none => (some .error, state)
          | (some (.val _), _) => (some .error, state)
          | (some (.rStruct _), _) => (some .error, state)
          | (some (.nStruct _ _), _) => (some .error, state))))) ∧
    (∀ (operation : OpSize) (address value : ExpHOL width)
        (state : PanBStateFiniteExact width)
        [DecidablePred state.memaddrs] [DecidablePred state.shMemaddrs],
        hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
            (ProgHOL.shMemStore operation address value) state =
          match (evalBStateHOLFinite state address, evalBStateHOLFinite state value) with
          | (some (.val (.word wordAddress)), some (.val (.word wordValue))) =>
              if nbOpHOL operation = 0 then
                if state.shMemaddrs wordAddress then
                  vis (HolFfiName.sharedMem HolShmemOp.mappedWrite, [(0 : BitVec 8)],
                      HolByte.wordToBytes wordValue false ++
                        HolByte.wordToBytes wordAddress false)
                    (fun answer => tau (holMrec hProgStep (ret (.inr (match answer with
                      | .inl (.inl outcome) =>
                          (some (.finalFfi (HolFinalEvent.mk
                            (HolFfiName.sharedMem HolShmemOp.mappedWrite) [(0 : BitVec 8)]
                            (HolByte.wordToBytes wordValue false ++
                              HolByte.wordToBytes wordAddress false) outcome)),
                            state)
                      | .inl (.inr newBytes) =>
                          if newBytes.length =
                              (HolByte.wordToBytes wordValue false ++
                                HolByte.wordToBytes wordAddress false).length then
                            (none, state)
                          else
                            (some (.finalFfi (HolFinalEvent.mk
                              (HolFfiName.sharedMem HolShmemOp.mappedWrite) [(0 : BitVec 8)]
                              (HolByte.wordToBytes wordValue false ++
                                HolByte.wordToBytes wordAddress false) HolFfiOutcome.failed)),
                              state)
                      | .inr _ => (some .error, state))))))
                else ret (.inr (some .error, state))
              else
                if state.shMemaddrs (panByteAlignHOL wordAddress) then
                  vis (HolFfiName.sharedMem HolShmemOp.mappedWrite,
                      [BitVec.ofNat 8 (nbOpHOL operation)],
                      (HolByte.wordToBytes wordValue false).take (nbOpHOL operation) ++
                        HolByte.wordToBytes wordAddress false)
                    (fun answer => tau (holMrec hProgStep (ret (.inr (match answer with
                      | .inl (.inl outcome) =>
                          (some (.finalFfi (HolFinalEvent.mk
                            (HolFfiName.sharedMem HolShmemOp.mappedWrite)
                            [BitVec.ofNat 8 (nbOpHOL operation)]
                            ((HolByte.wordToBytes wordValue false).take (nbOpHOL operation) ++
                              HolByte.wordToBytes wordAddress false) outcome)),
                            state)
                      | .inl (.inr newBytes) =>
                          if newBytes.length =
                              ((HolByte.wordToBytes wordValue false).take
                                (nbOpHOL operation) ++
                                HolByte.wordToBytes wordAddress false).length then
                            (none, state)
                          else
                            (some (.finalFfi (HolFinalEvent.mk
                              (HolFfiName.sharedMem HolShmemOp.mappedWrite)
                              [BitVec.ofNat 8 (nbOpHOL operation)]
                              ((HolByte.wordToBytes wordValue false).take
                                (nbOpHOL operation) ++
                                HolByte.wordToBytes wordAddress false) HolFfiOutcome.failed)),
                              state)
                      | .inr _ => (some .error, state))))))
                else ret (.inr (some .error, state))
          | (_, _) => ret (.inr (some .error, state))) ∧
    (∀ (operation : OpSize) (kind : VarKind) (name : MlS)
        (address : ExpHOL width) (state : PanBStateFiniteExact width)
        [DecidablePred state.memaddrs] [DecidablePred state.shMemaddrs],
        hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
            (ProgHOL.shMemLoad operation kind name address) state =
          match (evalBStateHOLFinite state address, lookupKvarBState kind name state) with
          | (some (.val (.word wordAddress)), some (.val _)) =>
              if nbOpHOL operation = 0 then
                if state.shMemaddrs wordAddress then
                  vis (HolFfiName.sharedMem HolShmemOp.mappedRead, [(0 : BitVec 8)],
                      HolByte.wordToBytes wordAddress false)
                    (fun answer => tau (holMrec hProgStep (ret (.inr (match answer with
                      | .inl (.inl outcome) =>
                          (some (.finalFfi (HolFinalEvent.mk
                            (HolFfiName.sharedMem HolShmemOp.mappedRead) [(0 : BitVec 8)]
                            (HolByte.wordToBytes wordAddress false) outcome)),
                            emptyLocalsBState state)
                      | .inl (.inr newBytes) =>
                          if newBytes.length =
                              (HolByte.wordToBytes wordAddress false).length then
                            (none, setKvarBState kind name
                              (.val (.word (HolByte.wordOfBytes false 0 newBytes))) state)
                          else
                            (some (.finalFfi (HolFinalEvent.mk
                              (HolFfiName.sharedMem HolShmemOp.mappedRead) [(0 : BitVec 8)]
                              (HolByte.wordToBytes wordAddress false) HolFfiOutcome.failed)),
                              emptyLocalsBState state)
                      | .inr _ => (some .error, state))))))
                else ret (.inr (some .error, state))
              else
                if state.shMemaddrs (panByteAlignHOL wordAddress) then
                  vis (HolFfiName.sharedMem HolShmemOp.mappedRead,
                      [BitVec.ofNat 8 (nbOpHOL operation)],
                      HolByte.wordToBytes wordAddress false)
                    (fun answer => tau (holMrec hProgStep (ret (.inr (match answer with
                      | .inl (.inl outcome) =>
                          (some (.finalFfi (HolFinalEvent.mk
                            (HolFfiName.sharedMem HolShmemOp.mappedRead)
                            [BitVec.ofNat 8 (nbOpHOL operation)]
                            (HolByte.wordToBytes wordAddress false) outcome)),
                            emptyLocalsBState state)
                      | .inl (.inr newBytes) =>
                          if newBytes.length =
                              (HolByte.wordToBytes wordAddress false).length then
                            (none, setKvarBState kind name
                              (.val (.word (HolByte.wordOfBytes false 0 newBytes))) state)
                          else
                            (some (.finalFfi (HolFinalEvent.mk
                              (HolFfiName.sharedMem HolShmemOp.mappedRead)
                              [BitVec.ofNat 8 (nbOpHOL operation)]
                              (HolByte.wordToBytes wordAddress false) HolFfiOutcome.failed)),
                              emptyLocalsBState state)
                      | .inr _ => (some .error, state))))))
                else ret (.inr (some .error, state))
          | (_, _) => ret (.inr (some .error, state))) ∧
    (∀ (first second : ProgHOL width) (state : PanBStateFiniteExact width),
        hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
            (ProgHOL.seq first second) state =
          tau (holBind
            (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) first state)
            (fun a =>
              match a with
              | .inl _ => ret (.inr (some .error, state))
              | .inr (result, state') =>
                  match result with
                  | none =>
                      tau (holBind
                        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) second state')
                        (fun a' =>
                          ret (.inr (match a' with
                            | .inl _ => (some .error, state)
                            | .inr answer => answer))))
                  | some result => ret (.inr (some result, state'))))) ∧
    (∀ (callType : Option (Option (VarKind × MlS) × Option (MlS × MlS × ProgHOL width)))
        (functionName : MlS) (arguments : List (ExpHOL width))
        (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs],
        hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
            (ProgHOL.call callType functionName arguments) state =
          match arguments.mapM (evalBStateHOLFinite state) with
          | none => ret (.inr (some .error, state))
          | some args =>
              match lookupCodeCanonicalHOL state.code functionName args with
              | none => ret (.inr (some .error, state))
              | some (calleeProgram, newLocals, resultShape) =>
                  tau (holBind
                    (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) calleeProgram
                      { state with locals := newLocals })
                    (fun a => holMrec hProgStep
                      (hHandleCallRet callType resultShape state a)))) ∧
    (∀ (resultVariable : MlS) (shape : ShapeHOL) (functionName : MlS)
        (arguments : List (ExpHOL width)) (continuation : ProgHOL width)
        (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs],
        hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
            (ProgHOL.decCall resultVariable shape functionName arguments continuation) state =
          match arguments.mapM (evalBStateHOLFinite state) with
          | none => ret (.inr (some .error, state))
          | some args =>
              match lookupCodeCanonicalHOL state.code functionName args with
              | none => ret (.inr (some .error, state))
              | some (calleeProgram, newLocals, resultShape) =>
                  tau (holBind
                    (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) calleeProgram
                      { state with locals := newLocals })
                    (fun a => holMrec hProgStep
                      (hHandleDecCallRet resultVariable shape continuation resultShape
                        state a)))) :=
  ⟨holMrecProgSimps, holMrecShMemStore, holMrecShMemLoad, holMrecSeq, holMrecCall,
    holMrecDecCall⟩

open Flapjack.Basis.Pure.MlString

/-- The `While (Const 1w) Skip` loop is two `Tau` steps from itself. -/
theorem holMrecSkipLoopSpinTau {width : Nat} [NeZero width]
    (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs] :
    hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
        (ProgHOL.while (ExpHOL.const (1 : BitVec width)) ProgHOL.skip) state =
      tau (tau (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
        (ProgHOL.while (ExpHOL.const (1 : BitVec width)) ProgHOL.skip) state)) := by
  have hone : (1 : BitVec width) ≠ 0 := by
    intro h
    have h' := congrArg BitVec.toNat h
    have hw := NeZero.ne width
    have hlt : 1 < 2 ^ width := Nat.one_lt_two_pow hw
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h'
  have heval : evalBStateHOLFinite state (ExpHOL.const (1 : BitVec width)) =
      some (.val (.word (1 : BitVec width))) := by
    simp [evalBStateHOLFinite, evalBStateHOLExact]
  have hskip := (holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
    (γ := HolFfiOutcome ⊕ List (BitVec 8)) (δ := HolFfiOutcome ⊕ List (BitVec 8))
    (ε := HolFfiOutcome ⊕ List (BitVec 8)) (ζ := HolFfiOutcome ⊕ List (BitVec 8))
    state (MlString.implode []) (MlString.implode [])).1
  conv_lhs =>
    rw [holMrecWhile]
    simp only [heval]
    rw [ite_eq_right hone]
    rw [hskip]
    rw [holBind_ret]
    simp only []

/-- HOL `mrec_Skip_loop_spin` (`pan_itreeSemScript.sml:1034-1054`): the
    `While (Const 1w) Skip` loop diverges. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_Skip_loop_spin" 1034
  (words_as_type_indexed_bitvec)]
theorem holMrecSkipLoopSpin {width : Nat} [NeZero width]
    (state : PanBStateFiniteExact width) [DecidablePred state.memaddrs] :
    hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
        (ProgHOL.while (ExpHOL.const (1 : BitVec width)) ProgHOL.skip) state =
      (holSpin : HolItree ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
          (Option (PanSemResultExact width) × PanBStateFiniteExact width))
        (HolFfiName × List (BitVec 8) × List (BitVec 8))
        ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
          (Option (PanSemResultExact width) × PanBStateFiniteExact width))) := by
  let M := hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
    (ProgHOL.while (ExpHOL.const (1 : BitVec width)) ProgHOL.skip) state
  let S : HolItree ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
      (Option (PanSemResultExact width) × PanBStateFiniteExact width))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width)) := holSpin
  change M = S
  rw [itree_bisimulation]
  refine ⟨fun x y => (x = M ∧ y = S) ∨ (x = tau M ∧ y = S),
    Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro r t hR
    exfalso
    rcases hR with ⟨hx, _⟩ | ⟨hx, _⟩
    · exact itree_distinct.1 r _ (hx.trans (holMrecSkipLoopSpinTau state))
    · exact itree_distinct.1 r _ (hx.trans (congrArg tau (holMrecSkipLoopSpinTau state)))
  · intro u t hR
    rcases hR with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hu : u = tau M :=
        (itree_11.2.1 u _).mp (hx.trans (holMrecSkipLoopSpinTau state))
      exact ⟨S, hy.trans holSpin_eq, Or.inr ⟨hu, rfl⟩⟩
    · have hu : u = M := (itree_11.2.1 u _).mp hx
      exact ⟨S, hy.trans holSpin_eq, Or.inl ⟨hu, rfl⟩⟩
  · intro a f t hR
    exfalso
    rcases hR with ⟨hx, _⟩ | ⟨hx, _⟩
    · exact (itree_distinct.2.2 _ a f).symm (hx.trans (holMrecSkipLoopSpinTau state))
    · exact (itree_distinct.2.2 _ a f).symm
        (hx.trans (congrArg tau (holMrecSkipLoopSpinTau state)))

/-- The evaluated `While (Const 1w) Skip` loop is one `Tau` step from itself. -/
theorem holItreeEvaluateSkipLoopSpinTau {width : Nat} [NeZero width]
    (state : PanBStateFiniteExact width) :
    hProgItreeEvaluate (ProgHOL.while (ExpHOL.const (1 : BitVec width)) ProgHOL.skip) state =
      tau (hProgItreeEvaluate (ProgHOL.while (ExpHOL.const (1 : BitVec width)) ProgHOL.skip)
        state) := by
  classical
  have hfs : holFirstStep (holSpin : HolItree
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))) =
      HolItreeNext.tau (holSpin : HolItree
        ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
          (Option (PanSemResultExact width) × PanBStateFiniteExact width))
        (HolFfiName × List (BitVec 8) × List (BitVec 8))
        ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
          (Option (PanSemResultExact width) × PanBStateFiniteExact width))) := by
    conv_lhs => rw [holSpin_eq]
    exact holFirstStep_tau holSpin
  rw [hProgItreeEvaluate]
  rw [holMrecSkipLoopSpin state]
  exact holUnfold_tau_spin _ _ (by simp only [hfs])

/-- HOL `Skip_loop_spin` (`pan_itreeSemScript.sml:1058-1080`): the evaluated
    `While (Const 1w) Skip` loop diverges. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "Skip_loop_spin" 1058
  (words_as_type_indexed_bitvec)]
theorem holSkipLoopSpin {width : Nat} [NeZero width]
    (state : PanBStateFiniteExact width) :
    hProgItreeEvaluate (ProgHOL.while (ExpHOL.const (1 : BitVec width)) ProgHOL.skip) state =
      (holSpin : HolItree (HolFfiOutcome ⊕ List (BitVec 8))
        (HolFfiName × List (BitVec 8) × List (BitVec 8))
        (Option (PanSemResultExact width) × PanBStateFiniteExact width)) := by
  classical
  let M := hProgItreeEvaluate (ProgHOL.while (ExpHOL.const (1 : BitVec width)) ProgHOL.skip)
    state
  let S : HolItree (HolFfiOutcome ⊕ List (BitVec 8))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      (Option (PanSemResultExact width) × PanBStateFiniteExact width) := holSpin
  change M = S
  rw [itree_bisimulation]
  refine ⟨fun x y => (x = M ∧ y = S) ∨ (x = tau M ∧ y = S),
    Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro r t hR
    exfalso
    rcases hR with ⟨hx, _⟩ | ⟨hx, _⟩
    · exact itree_distinct.1 r _ (hx.trans (holItreeEvaluateSkipLoopSpinTau state))
    · exact itree_distinct.1 r _
        (hx.trans (congrArg tau (holItreeEvaluateSkipLoopSpinTau state)))
  · intro u t hR
    rcases hR with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hu : u = M :=
        (itree_11.2.1 u _).mp (hx.trans (holItreeEvaluateSkipLoopSpinTau state))
      exact ⟨S, hy.trans holSpin_eq, Or.inl ⟨hu, rfl⟩⟩
    · have hu : u = M := (itree_11.2.1 u _).mp hx
      exact ⟨S, hy.trans holSpin_eq, Or.inl ⟨hu, rfl⟩⟩
  · intro a f t hR
    exfalso
    rcases hR with ⟨hx, _⟩ | ⟨hx, _⟩
    · exact (itree_distinct.2.2 _ a f).symm
        (hx.trans (holItreeEvaluateSkipLoopSpinTau state))
    · exact (itree_distinct.2.2 _ a f).symm
        (hx.trans (congrArg tau (holItreeEvaluateSkipLoopSpinTau state)))

/-! ### `mrec_FUNPOW_Ret_INR` and its carrier lemmas -/

/-- `Ret` injection on the reviewed carrier. -/
private theorem retInj {α ε ρ : Type} {a b : ρ} (h : (ret a : HolItree α ε ρ) = ret b) :
    a = b :=
  (itree_11 (α := α) (ε := ε) (ρ := ρ)).1 a b |>.mp h

/-- `Tau` injection on the reviewed carrier. -/
private theorem tauInj {α ε ρ : Type} {a b : HolItree α ε ρ} (h : tau a = tau b) : a = b :=
  (itree_11 (α := α) (ε := ε) (ρ := ρ)).2.1 a b |>.mp h

/-- A `Tau` is never a `Ret`. -/
private theorem tauNeRet {α ε ρ : Type} (a : HolItree α ε ρ) (b : ρ) :
    (tau a : HolItree α ε ρ) ≠ ret b := (itree_distinct.1 b a).symm

/-- A `Ret` is never a `Tau` iterate of a `Ret`. -/
private theorem retNeTauIter {α ε ρ : Type} (a : ρ) (n : Nat) (b : ρ) :
    (ret a : HolItree α ε ρ) ≠ tau ((tau^[n]) (ret b)) := by
  exact itree_distinct.1 a _

/-- A `Vis` is never a `Tau` iterate of a `Ret`. -/
private theorem visNeTauIter {α ε ρ : Type} (e : ε) (g : α → HolItree α ε ρ) (n : Nat)
    (b : ρ) : (vis e g : HolItree α ε ρ) ≠ tau ((tau^[n]) (ret b)) := by
  exact (itree_distinct.2.2 _ e g).symm

/-- A `Vis` is never a `Ret`. -/
private theorem visNeRet {α ε ρ : Type} (e : ε) (g : α → HolItree α ε ρ) (b : ρ) :
    (vis e g : HolItree α ε ρ) ≠ ret b := (itree_distinct.2.1 b e g).symm

/-- A `Ret` equal to a `Tau` iterate of a `Ret` has the same value. -/
private theorem retEqTauIter {α ε ρ : Type} (r : ρ) (n : Nat) (x : ρ)
    (h : (ret r : HolItree α ε ρ) = (tau^[n]) (ret x)) : r = x := by
  cases n with
  | zero =>
      rw [Function.iterate_zero_apply] at h
      exact retInj h
  | succ j =>
      rw [Function.iterate_succ_apply'] at h
      exact absurd h (retNeTauIter r j x)

/-- A `Tau` equal to a `Tau` iterate of a `Ret` peels one step. -/
private theorem tauEqTauIter {α ε ρ : Type} (X : HolItree α ε ρ) (n : Nat) (x : ρ)
    (h : (tau X : HolItree α ε ρ) = (tau^[n]) (ret x)) :
    ∃ j, n = j + 1 ∧ X = (tau^[j]) (ret x) := by
  cases n with
  | zero =>
      rw [Function.iterate_zero_apply] at h
      exact absurd h (tauNeRet _ _)
  | succ j =>
      rw [Function.iterate_succ_apply'] at h
      exact ⟨j, rfl, tauInj h⟩

/-- A `mrec` of a `Ret` can only be a `Ret` at the same value. -/
private theorem mrecRetRet {α β γ δ : Type} (rh : δ → HolItree α (δ ⊕ β) α) (r : γ)
    (n : Nat) (x : γ) (h : holMrec rh (ret r : HolItree α (δ ⊕ β) γ) = (tau^[n]) (ret x)) :
    r = x := by
  cases n with
  | zero =>
      rw [Function.iterate_zero_apply, holMrec_simps_ret] at h
      exact retInj h
  | succ j =>
      rw [Function.iterate_succ_apply', holMrec_simps_ret] at h
      exact absurd h (retNeTauIter r j x)

/-- HOL `mrec_FUNPOW_Ret_INR` (`pan_itreeSemScript.sml:975`): a `mrec_sem`
    run that reaches a `Tau` iteration of a `Ret` can only answer with an
    `INR` payload, i.e. never with an external-answer tag.  Proved by strong
    induction on the iteration count, one case per program form; the `call`
    and `decCall` cases split the caller frame and the handler's answer
    before the answer reaches the `mrec` equation, so no dependent
    elimination under `holMrec` is needed. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_FUNPOW_Ret_INR" 975
  (words_as_type_indexed_bitvec)]
theorem holMrecFunpowRetINR {width : Nat} [NeZero width]
    (p : ProgHOL width) (state : PanBStateFiniteExact width) (n : Nat)
    (x : PanItreePayload width)
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p state = (tau^[n]) (ret x)) :
    ∃ y : Option (PanSemResultExact width) × PanBStateFiniteExact width, x = .inr y := by
  classical
  induction n using Nat.strongRecOn generalizing p state x with
  | ind n ih =>
    cases n with
    | zero =>
        rw [Function.iterate_zero_apply] at h
        exact holMrecRetINR p state x h
    | succ m =>
        cases p with
        | skip =>
            rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
              (γ := HolFfiOutcome ⊕ List (BitVec 8)) (δ := HolFfiOutcome ⊕ List (BitVec 8))
              (ε := HolFfiOutcome ⊕ List (BitVec 8)) (ζ := HolFfiOutcome ⊕ List (BitVec 8))
              state (MlString.implode []) (MlString.implode [])).1,
              Function.iterate_succ_apply'] at h
            exact absurd h (retNeTauIter _ _ _)
        | annot tag text =>
            rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
              (γ := HolFfiOutcome ⊕ List (BitVec 8)) (δ := HolFfiOutcome ⊕ List (BitVec 8))
              (ε := HolFfiOutcome ⊕ List (BitVec 8)) (ζ := HolFfiOutcome ⊕ List (BitVec 8))
              state tag text).2.2.2.1, Function.iterate_succ_apply'] at h
            exact absurd h (retNeTauIter _ _ _)
        | «break» =>
            rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
              (γ := HolFfiOutcome ⊕ List (BitVec 8)) (δ := HolFfiOutcome ⊕ List (BitVec 8))
              (ε := HolFfiOutcome ⊕ List (BitVec 8)) (ζ := HolFfiOutcome ⊕ List (BitVec 8))
              state (MlString.implode []) (MlString.implode [])).2.1,
              Function.iterate_succ_apply'] at h
            exact absurd h (retNeTauIter _ _ _)
        | «continue» =>
            rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
              (γ := HolFfiOutcome ⊕ List (BitVec 8)) (δ := HolFfiOutcome ⊕ List (BitVec 8))
              (ε := HolFfiOutcome ⊕ List (BitVec 8)) (ζ := HolFfiOutcome ⊕ List (BitVec 8))
              state (MlString.implode []) (MlString.implode [])).2.2.2.2,
              Function.iterate_succ_apply'] at h
            exact absurd h (retNeTauIter _ _ _)
        | tick =>
            rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
              (γ := HolFfiOutcome ⊕ List (BitVec 8)) (δ := HolFfiOutcome ⊕ List (BitVec 8))
              (ε := HolFfiOutcome ⊕ List (BitVec 8)) (ζ := HolFfiOutcome ⊕ List (BitVec 8))
              state (MlString.implode []) (MlString.implode [])).2.2.1,
              Function.iterate_succ_apply'] at h
            exact absurd h (retNeTauIter _ _ _)
        | «return» value =>
            rw [holMrecReturn value, Function.iterate_succ_apply'] at h
            exact absurd h (retNeTauIter _ _ _)
        | raise exceptionId value =>
            rw [holMrecRaise exceptionId value, Function.iterate_succ_apply'] at h
            exact absurd h (retNeTauIter _ _ _)
        | assign kind name value =>
            rw [holMrecAssign (β := HolFfiOutcome ⊕ List (BitVec 8)) kind name value,
              Function.iterate_succ_apply'] at h
            cases hE : evalBStateHOLFinite state value with
            | none =>
                simp only [hE] at h
                exact absurd h (retNeTauIter _ _ _)
            | some value' =>
                simp only [hE] at h
                exact absurd h (retNeTauIter _ _ _)
        | primitive name operation arguments =>
            rw [holMrecPrimitive (β := HolFfiOutcome ⊕ List (BitVec 8)) name operation arguments,
              Function.iterate_succ_apply'] at h
            exact absurd h (retNeTauIter _ _ _)
        | store destination source =>
            rw [holMrecStore (β := HolFfiOutcome ⊕ List (BitVec 8)) destination source,
              Function.iterate_succ_apply'] at h
            exact absurd h (retNeTauIter _ _ _)
        | store32 destination source =>
            rw [holMrecStore32 (β := HolFfiOutcome ⊕ List (BitVec 8)) destination source,
              Function.iterate_succ_apply'] at h
            exact absurd h (retNeTauIter _ _ _)
        | storeByte destination source =>
            rw [holMrecStoreByte (β := HolFfiOutcome ⊕ List (BitVec 8)) destination source,
              Function.iterate_succ_apply'] at h
            exact absurd h (retNeTauIter _ _ _)
        | dec name shape initializer body =>
            rw [holMrecDec name shape initializer body, Function.iterate_succ_apply'] at h
            cases hE : evalBStateHOLFinite state initializer with
            | none =>
                simp only [hE] at h
                exact absurd h (retNeTauIter _ _ _)
            | some value =>
                simp only [hE] at h
                cases hs : shapeEqHOL (shapeOfHOLExact value) shape with
                | false =>
                    simp only [hs] at h
                    exact absurd h (retNeTauIter _ _ _)
                | true =>
                    simp only [hs] at h
                    have h2 := tauInj h
                    obtain ⟨r, n', m2, hA, hk, hsum⟩ := holBindFunpowRet _ _ m x h2
                    obtain ⟨y, hr⟩ := ih n' (by omega) body (setVarBState name value state) r hA
                    rw [hr] at hk
                    obtain ⟨result, state'⟩ := y
                    dsimp only at hk
                    cases m2 with
                    | zero =>
                        rw [Function.iterate_zero_apply] at hk
                        exact ⟨_, (retInj hk).symm⟩
                    | succ j =>
                        rw [Function.iterate_succ_apply'] at hk
                        exact absurd hk (retNeTauIter _ _ _)
        | seq first second =>
            rw [holMrecSeq first second, Function.iterate_succ_apply'] at h
            have h2 := tauInj h
            obtain ⟨r, n', m2, hA, hk, hsum⟩ := holBindFunpowRet _ _ m x h2
            obtain ⟨y, hr⟩ := ih n' (by omega) first state r hA
            rw [hr] at hk
            obtain ⟨result, state'⟩ := y
            dsimp only at hk
            cases result with
            | none =>
                cases m2 with
                | zero =>
                    rw [Function.iterate_zero_apply] at hk
                    exact absurd hk (tauNeRet _ x)
                | succ j =>
                    rw [Function.iterate_succ_apply'] at hk
                    have h3 := tauInj hk
                    obtain ⟨r2, n2, m3, hB, hk2, hsum2⟩ := holBindFunpowRet _ _ j x h3
                    obtain ⟨y2, hr2⟩ := ih n2 (by omega) second state' r2 hB
                    rw [hr2] at hk2
                    obtain ⟨res2, st2⟩ := y2
                    dsimp only at hk2
                    cases m3 with
                    | zero =>
                        rw [Function.iterate_zero_apply] at hk2
                        exact ⟨_, (retInj hk2).symm⟩
                    | succ l =>
                        rw [Function.iterate_succ_apply'] at hk2
                        exact absurd hk2 (retNeTauIter _ _ _)
            | some result =>
                cases m2 with
                | zero =>
                    rw [Function.iterate_zero_apply] at hk
                    exact ⟨_, (retInj hk).symm⟩
                | succ j =>
                    rw [Function.iterate_succ_apply'] at hk
                    exact absurd hk (retNeTauIter _ _ _)
        | ite guard thenBranch elseBranch =>
            rw [holMrecIf guard thenBranch elseBranch, Function.iterate_succ_apply'] at h
            cases hE : evalBStateHOLFinite state guard with
            | none =>
                simp only [hE] at h
                exact absurd h (retNeTauIter _ _ _)
            | some v =>
                simp only [hE] at h
                cases v with
                | val wv =>
                    cases wv with
                    | word bits =>
                        dsimp only at h
                        have h2 := tauInj h
                        obtain ⟨r, n', m2, hA, hk, hsum⟩ := holBindFunpowRet _ _ m x h2
                        obtain ⟨y, hr⟩ := ih n' (by omega)
                          (if bits ≠ 0 then thenBranch else elseBranch) state r hA
                        rw [hr] at hk
                        dsimp only at hk
                        cases m2 with
                        | zero =>
                            rw [Function.iterate_zero_apply] at hk
                            exact ⟨y, (retInj hk).symm⟩
                        | succ j =>
                            rw [Function.iterate_succ_apply'] at hk
                            exact absurd hk (retNeTauIter _ _ _)
                | rStruct fields =>
                    dsimp only at h
                    exact absurd h (retNeTauIter _ _ _)
                | nStruct nm fields =>
                    dsimp only at h
                    exact absurd h (retNeTauIter _ _ _)
        | «while» guard body =>
            rw [holMrecWhile guard body, Function.iterate_succ_apply'] at h
            cases hE : evalBStateHOLFinite state guard with
            | none =>
                simp only [hE] at h
                exact absurd h (retNeTauIter _ _ _)
            | some v =>
                simp only [hE] at h
                cases v with
                | val wv =>
                    cases wv with
                    | word bits =>
                        dsimp only at h
                        by_cases hz : bits = 0
                        · simp only [ite_eq_left hz] at h
                          exact absurd h (retNeTauIter _ _ _)
                        · simp only [ite_eq_right hz] at h
                          have h2 := tauInj h
                          obtain ⟨r, n', m2, hA, hk, hsum⟩ := holBindFunpowRet _ _ m x h2
                          obtain ⟨y, hr⟩ := ih n' (by omega) body state r hA
                          rw [hr] at hk
                          obtain ⟨result, state'⟩ := y
                          dsimp only at hk
                          cases result with
                          | none =>
                              cases m2 with
                              | zero =>
                                  rw [Function.iterate_zero_apply] at hk
                                  exact absurd hk (tauNeRet _ x)
                              | succ j =>
                                  rw [Function.iterate_succ_apply'] at hk
                                  have h3 := tauInj hk
                                  exact ih j (by omega) (ProgHOL.while guard body) state' x h3
                          | some res =>
                              cases res with
                              | «break» =>
                                  cases m2 with
                                  | zero =>
                                      rw [Function.iterate_zero_apply] at hk
                                      exact ⟨_, (retInj hk).symm⟩
                                  | succ j =>
                                      rw [Function.iterate_succ_apply'] at hk
                                      exact absurd hk (retNeTauIter _ _ _)
                              | «continue» =>
                                  cases m2 with
                                  | zero =>
                                      rw [Function.iterate_zero_apply] at hk
                                      exact absurd hk (tauNeRet _ x)
                                  | succ j =>
                                      rw [Function.iterate_succ_apply'] at hk
                                      have h3 := tauInj hk
                                      exact ih j (by omega) (ProgHOL.while guard body) state' x h3
                              | _ =>
                                  cases m2 with
                                  | zero =>
                                      rw [Function.iterate_zero_apply] at hk
                                      exact ⟨_, (retInj hk).symm⟩
                                  | succ j =>
                                      rw [Function.iterate_succ_apply'] at hk
                                      exact absurd hk (retNeTauIter _ _ _)
                | rStruct fields =>
                    dsimp only at h
                    exact absurd h (retNeTauIter _ _ _)
                | nStruct nm fields =>
                    dsimp only at h
                    exact absurd h (retNeTauIter _ _ _)
        | call callType functionName arguments =>
            rcases callType with _ | ⟨kOpt, hOpt⟩
            all_goals try (rcases kOpt with _ | ⟨callKind, callFname⟩)
            all_goals try (rcases hOpt with _ | ⟨handlerId, handlerVar, handlerProg⟩)
            all_goals
              rw [holMrecCall, Function.iterate_succ_apply'] at h
              cases hM : arguments.mapM (evalBStateHOLFinite state) with
              | none =>
                  simp only [hM] at h
                  exact absurd h (retNeTauIter _ _ _)
              | some args =>
                  simp only [hM] at h
                  cases hL : lookupCodeCanonicalHOL state.code functionName args with
                  | none =>
                      simp only [hL] at h
                      exact absurd h (retNeTauIter _ _ _)
                  | some entry =>
                      obtain ⟨calleeProgram, newLocals, resultShape⟩ := entry
                      simp only [hL] at h
                      have h2 := tauInj h
                      obtain ⟨r, n', m2, hA, hk, hsum⟩ := holBindFunpowRet _ _ m x h2
                      obtain ⟨y, hr⟩ := ih n' (by omega) calleeProgram
                        { state with locals := newLocals } r hA
                      obtain ⟨result, state'⟩ := y
                      cases result with
                      | none =>
                          rw [hr] at hk
                          simp only [hHandleCallRet, holMrec_simps_ret] at hk
                          exact ⟨_, (retEqTauIter _ _ _ hk).symm⟩
                      | some res =>
                          cases res with
                          | returned returnValue =>
                              rw [hr] at hk
                              simp only [hHandleCallRet] at hk
                              all_goals try split_ifs at hk
                              all_goals
                                try dsimp only at hk
                                try simp only [holMrec_simps_ret] at hk
                                exact ⟨_, (retEqTauIter _ _ _ hk).symm⟩
                          | exception exceptionId exceptionValue =>
                              rw [hr] at hk
                              simp only [hHandleCallRet] at hk
                              all_goals try split_ifs at hk
                              all_goals try (split at hk)
                              all_goals try split_ifs at hk
                              all_goals
                                try (rw [holMrec_simps_vis_inl] at hk
                                     obtain ⟨j, rfl, hX⟩ := tauEqTauIter _ m2 x hk
                                     rw [holMrec_bind] at hX
                                     obtain ⟨r2, n2, m3, hB, hk2, hsum2⟩ :=
                                       holBindFunpowRet _ _ j x hX
                                     obtain ⟨y2, hr2⟩ := ih n2 (by omega) _ _ r2 hB
                                     rw [hr2] at hk2
                                     obtain ⟨res2, st2⟩ := y2
                                     try dsimp only at hk2
                                     simp only [holMrec_simps_ret] at hk2
                                     exact ⟨_, (retEqTauIter _ _ _ hk2).symm⟩)
                              all_goals
                                try dsimp only at hk
                                try simp only [holMrec_simps_ret] at hk
                                exact ⟨_, (retEqTauIter _ _ _ hk).symm⟩
                          | _ =>
                              rw [hr] at hk
                              simp only [hHandleCallRet, holMrec_simps_ret] at hk
                              exact ⟨_, (retEqTauIter _ _ _ hk).symm⟩
        | decCall resultVariable shape functionName arguments continuation =>
            rw [holMrecDecCall resultVariable shape functionName arguments continuation,
              Function.iterate_succ_apply'] at h
            cases hM : arguments.mapM (evalBStateHOLFinite state) with
            | none =>
                simp only [hM] at h
                exact absurd h (retNeTauIter _ _ _)
            | some args =>
                simp only [hM] at h
                cases hL : lookupCodeCanonicalHOL state.code functionName args with
                | none =>
                    simp only [hL] at h
                    exact absurd h (retNeTauIter _ _ _)
                | some entry =>
                    obtain ⟨calleeProgram, newLocals, resultShape⟩ := entry
                    simp only [hL] at h
                    have h2 := tauInj h
                    obtain ⟨r, n', m2, hA, hk, hsum⟩ := holBindFunpowRet _ _ m x h2
                    obtain ⟨y, hr⟩ := ih n' (by omega) calleeProgram
                      { state with locals := newLocals } r hA
                    obtain ⟨result, state'⟩ := y
                    cases result with
                    | none =>
                        rw [hr] at hk
                        simp only [hHandleDecCallRet, holMrec_simps_ret] at hk
                        exact ⟨_, (retEqTauIter _ _ _ hk).symm⟩
                    | some res =>
                        cases res with
                        | returned returnValue =>
                            rw [hr] at hk
                            simp only [hHandleDecCallRet] at hk
                            split_ifs at hk
                            case pos =>
                              rw [holMrec_simps_vis_inl] at hk
                              obtain ⟨j, rfl, hX⟩ := tauEqTauIter _ m2 x hk
                              rw [holMrec_bind] at hX
                              obtain ⟨r2, n2, m3, hB, hk2, hsum2⟩ :=
                                holBindFunpowRet _ _ j x hX
                              obtain ⟨y2, hr2⟩ := ih n2 (by omega) _ _ r2 hB
                              rw [hr2] at hk2
                              obtain ⟨res2, st2⟩ := y2
                              try dsimp only at hk2
                              simp only [holMrec_simps_ret] at hk2
                              exact ⟨_, (retEqTauIter _ _ _ hk2).symm⟩
                            case neg =>
                              try dsimp only at hk
                              simp only [holMrec_simps_ret] at hk
                              exact ⟨_, (retEqTauIter _ _ _ hk).symm⟩
                        | exception exceptionId exceptionValue =>
                            rw [hr] at hk
                            simp only [hHandleDecCallRet, holMrec_simps_ret] at hk
                            exact ⟨_, (retEqTauIter _ _ _ hk).symm⟩
                        | _ =>
                            rw [hr] at hk
                            simp only [hHandleDecCallRet, holMrec_simps_ret] at hk
                            exact ⟨_, (retEqTauIter _ _ _ hk).symm⟩
        | extCall functionName configurationPtr configurationLength arrayPointer arrayLength =>
            rw [holMrecExtCall functionName configurationPtr configurationLength
              arrayPointer arrayLength, Function.iterate_succ_apply'] at h
            repeat (split at h)
            all_goals
              first
              | exact absurd h (retNeTauIter _ _ _)
              | exact absurd h (visNeTauIter _ _ _ _)
        | shMemLoad operation kind name address =>
            rw [holMrecShMemLoad operation kind name address,
              Function.iterate_succ_apply'] at h
            repeat (split at h)
            all_goals
              try split_ifs at h
            all_goals
              first
              | exact absurd h (retNeTauIter _ _ _)
              | exact absurd h (visNeTauIter _ _ _ _)
        | shMemStore operation address value =>
            rw [holMrecShMemStore operation address value,
              Function.iterate_succ_apply'] at h
            repeat (split at h)
            all_goals
              try split_ifs at h
            all_goals
              first
              | exact absurd h (retNeTauIter _ _ _)
              | exact absurd h (visNeTauIter _ _ _ _)

end Flapjack
