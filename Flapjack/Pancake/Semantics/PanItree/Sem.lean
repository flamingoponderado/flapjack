module

public import Flapjack.Misc.Itree
public import Flapjack.Pancake.Semantics.PanItree.BState

@[expose] public section

/-!
# `pan_itreeSem`: the generic interaction-tree combinators

HOL `pan_itreeSemScript.sml` defines its itree semantics with three generic
pieces on top of `itreeTau`: the monadic recursion combinator `mrec`
(`cakeml/pancake/semantics/pan_itreeSemScript.sml:175-183`), its computation
laws, and a `FUNPOW`/`Tau` commuting lemma for `itree_unfold`.  This module
ports those generic declarations over the reviewed `HolItree` path-function
carrier; the Pancake-specific handlers (`h_prog_*`) and the evaluator are
ported in the following modules.
-/

namespace Flapjack

/-- HOL `mrec_def` (`cakeml/pancake/semantics/pan_itreeSemScript.sml:175-183`):
    the monadic recursion combinator, defined through `itree_iter`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_def" 175]
def holMrec {α β γ δ : Type} (rh : β → HolItree α (β ⊕ γ) α)
    (ht : HolItree α (β ⊕ γ) δ) : HolItree α γ δ :=
  holIter (fun t : HolItree α (β ⊕ γ) δ =>
    match holFirstStep t with
    | .ret r => ret (.inr r)
    | .tau u => ret (.inl u)
    | .vis (.inl d) k => ret (.inl (holBind (rh d) k))
    | .vis (.inr e) k => vis e (fun x => ret (.inl (k x)))) ht

/-- `mrec_simps` law 1: `mrec` of a `ret` is the `ret` itself.  Stated on its
    own so that a rewrite cannot instantiate the conjunction's unused type
    parameters (which would leave unsolved `Type` goals). -/
theorem holMrec_simps_ret {α β δ γ : Type} (rh : δ → HolItree α (δ ⊕ β) α) (r : γ) :
    holMrec rh (ret r : HolItree α (δ ⊕ β) γ) = (ret r : HolItree α β γ) := by
  rw [holMrec, holIter]
  simp only [holFirstStep_ret]
  rw [holUnfold_eq]
  simp only [holIterNext, holFirstStep_ret]

/-- `mrec_simps` law 2: `mrec` commutes with `Tau`. -/
theorem holMrec_simps_tau {α β δ ε : Type} (rh : δ → HolItree α (δ ⊕ β) α)
    (u : HolItree α (δ ⊕ β) ε) : holMrec rh (tau u) = tau (holMrec rh u) := by
  rw [holMrec, holIter]
  simp only [holFirstStep_tau]
  rw [holUnfold_eq]
  simp only [holIterNext, holFirstStep_ret]
  rfl

/-- `mrec_simps` law 3: `mrec` of an internal `Vis` unfolds the handler. -/
theorem holMrec_simps_vis_inl {α β δ ζ : Type} (rh : δ → HolItree α (δ ⊕ β) α)
    (seed : δ) (k : α → HolItree α (δ ⊕ β) ζ) :
    holMrec rh (vis (.inl seed) k) = tau (holMrec rh (holBind (rh seed) k)) := by
  rw [holMrec, holIter]
  simp only [holFirstStep_vis]
  rw [holUnfold_eq]
  simp only [holIterNext, holFirstStep_ret]
  rfl

/-- `mrec_simps` law 4: `mrec` of an external `Vis` answers it directly. -/
theorem holMrec_simps_vis_inr {α β δ ζ : Type} (rh : δ → HolItree α (δ ⊕ β) α)
    (e : β) (k : α → HolItree α (δ ⊕ β) ζ) :
    holMrec rh (vis (.inr e) k) = vis e (fun x => tau (holMrec rh (k x))) := by
  rw [holMrec, holIter]
  simp only [holFirstStep_vis]
  rw [holUnfold_eq]
  simp only [holIterNext, holFirstStep_vis]
  congr 1
  funext x
  rw [holUnfold_eq]
  simp only [holIterNext, holFirstStep_ret]
  rfl

/-- Original `mrec_simps`: the four computation laws of `mrec`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_simps" 185]
theorem holMrec_simps {α β δ γ ε ζ : Type} :
    (∀ (rh : δ → HolItree α (δ ⊕ β) α) (r : γ),
      holMrec rh (ret r : HolItree α (δ ⊕ β) γ) = (ret r : HolItree α β γ)) ∧
    (∀ (rh : δ → HolItree α (δ ⊕ β) α) (u : HolItree α (δ ⊕ β) ε),
      holMrec rh (tau u) = tau (holMrec rh u)) ∧
    (∀ (rh : δ → HolItree α (δ ⊕ β) α) (seed : δ)
        (k : α → HolItree α (δ ⊕ β) ζ),
      holMrec rh (vis (.inl seed) k) = tau (holMrec rh (holBind (rh seed) k))) ∧
    (∀ (rh : δ → HolItree α (δ ⊕ β) α) (e : β) (k : α → HolItree α (δ ⊕ β) ζ),
      holMrec rh (vis (.inr e) k) = vis e (fun x => tau (holMrec rh (k x)))) :=
  ⟨holMrec_simps_ret, holMrec_simps_tau, holMrec_simps_vis_inl, holMrec_simps_vis_inr⟩

/-- Original `itree_unfold_FUNPOW_Tau`: `Tau` iterations commute with an
    unfold whose step function is the identity on `Tau`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "itree_unfold_FUNPOW_Tau" 615]
theorem holUnfold_funpow_tau {α β γ δ ε ζ : Type}
    (f : HolItree α β γ → HolItreeNext δ ε ζ (HolItree α β γ)) (n : Nat)
    (t : HolItree α β γ) (h : ∀ u : HolItree α β γ, f (tau u) = .tau u) :
    holUnfold f ((tau^[n]) t) = (tau^[n]) (holUnfold f t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', holUnfold_eq, h]
    change tau (holUnfold f ((tau^[n]) t)) = (tau^[n + 1]) (holUnfold f t)
    rw [ih, Function.iterate_succ_apply']

/-! ### The `mrec_bind` relation, one case per root observation -/

theorem holMrec_bind_ret {α β δ : Type} (rh : δ → HolItree α (δ ⊕ β) α)
    (r : α) (k : α → HolItree α (δ ⊕ β) α) :
    holMrec (γ := β) rh (holBind (ret r) k) = holMrec (γ := β) rh (k r) ∧
    holBind (holMrec (γ := β) rh (ret r)) (fun x => holMrec (γ := β) rh (k x)) =
      holMrec (γ := β) rh (k r) := by
  refine ⟨?_, ?_⟩
  · rw [holBind_ret]
  · rw [holMrec_simps_ret, holBind_ret]

theorem holMrec_bind_tau {α β δ : Type} (rh : δ → HolItree α (δ ⊕ β) α)
    (s : HolItree α (δ ⊕ β) α) (k : α → HolItree α (δ ⊕ β) α) :
    holMrec (γ := β) rh (holBind (tau s) k) = tau (holMrec (γ := β) rh (holBind s k)) ∧
    holBind (holMrec (γ := β) rh (tau s)) (fun x => holMrec (γ := β) rh (k x)) =
      tau (holBind (holMrec (γ := β) rh s) (fun x => holMrec (γ := β) rh (k x))) := by
  refine ⟨?_, ?_⟩
  · rw [holBind_tau, holMrec_simps_tau]
  · rw [holMrec_simps_tau, holBind_tau]

theorem holMrec_bind_vis_inl {α β δ : Type} (rh : δ → HolItree α (δ ⊕ β) α)
    (d : δ) (g : α → HolItree α (δ ⊕ β) α) (k : α → HolItree α (δ ⊕ β) α) :
    holMrec (γ := β) rh (holBind (vis (.inl d) g) k) =
      tau (holMrec (γ := β) rh (holBind (holBind (rh d) g) k)) ∧
    holBind (holMrec (γ := β) rh (vis (.inl d) g)) (fun x => holMrec (γ := β) rh (k x)) =
      tau (holBind (holMrec (γ := β) rh (holBind (rh d) g))
        (fun x => holMrec (γ := β) rh (k x))) := by
  refine ⟨?_, ?_⟩
  · rw [holBind_vis, holMrec_simps_vis_inl]
    rw [← holBind_assoc]
  · rw [holMrec_simps_vis_inl, holBind_tau]

theorem holMrec_bind_vis_inr {α β δ : Type} (rh : δ → HolItree α (δ ⊕ β) α)
    (e : β) (g : α → HolItree α (δ ⊕ β) α) (k : α → HolItree α (δ ⊕ β) α) :
    holMrec (γ := β) rh (holBind (vis (.inr e) g) k) =
      vis e (fun x => tau (holMrec (γ := β) rh (holBind (g x) k))) ∧
    holBind (holMrec (γ := β) rh (vis (.inr e) g)) (fun x => holMrec (γ := β) rh (k x)) =
      vis e (fun x => tau (holBind (holMrec (γ := β) rh (g x))
        (fun y => holMrec (γ := β) rh (k y)))) := by
  refine ⟨?_, ?_⟩
  · rw [holBind_vis, holMrec_simps_vis_inr]
  · rw [holMrec_simps_vis_inr, holBind_vis]
    congr 1
    funext x
    simp only [holBind_tau]

/-- Original `mrec_bind`: `mrec` commutes with `itree_bind`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_bind" 197]
theorem holMrec_bind {α β δ : Type} (rh : δ → HolItree α (δ ⊕ β) α)
    (ht : HolItree α (δ ⊕ β) α) (k : α → HolItree α (δ ⊕ β) α) :
    holMrec (γ := β) rh (holBind ht k) =
      holBind (holMrec (γ := β) rh ht) (fun x => holMrec (γ := β) rh (k x)) := by
  rw [holStrongBisimulation]
  refine ⟨fun x y =>
      (∃ (ht' : HolItree α (δ ⊕ β) α) (k' : α → HolItree α (δ ⊕ β) α),
        x = holMrec rh (holBind ht' k') ∧
        y = holBind (holMrec rh ht') (fun x => holMrec rh (k' x))) ∨
      (∃ (ht' : HolItree α (δ ⊕ β) α) (k' : α → HolItree α (δ ⊕ β) α),
        x = tau (holMrec rh (holBind ht' k')) ∧
        y = tau (holBind (holMrec rh ht') (fun x => holMrec rh (k' x)))),
    Or.inl ⟨ht, k, rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro x t hR
    rcases hR with ⟨ht', k', h1, h2⟩ | ⟨ht', k', h1, h2⟩
    · rcases itree_cases ht' with ⟨r, rfl⟩ | ⟨s, rfl⟩ | ⟨e, g, rfl⟩
      · rw [(holMrec_bind_ret rh r k').1] at h1
        rw [(holMrec_bind_ret rh r k').2] at h2
        rw [h2, ← h1]
      · rw [(holMrec_bind_tau rh s k').1] at h1
        exact absurd h1 (itree_distinct.1 x _)
      · cases e with
        | inl d =>
          rw [(holMrec_bind_vis_inl rh d g k').1] at h1
          exact absurd h1 (itree_distinct.1 x _)
        | inr e' =>
          rw [(holMrec_bind_vis_inr rh e' g k').1] at h1
          exact absurd h1 (itree_distinct.2.1 x e' _)
    · exact absurd h1 (itree_distinct.1 x _)
  · intro u t hR
    rcases hR with ⟨ht', k', h1, h2⟩ | ⟨ht', k', h1, h2⟩
    · rcases itree_cases ht' with ⟨r, rfl⟩ | ⟨s, rfl⟩ | ⟨e, g, rfl⟩
      · rw [(holMrec_bind_ret rh r k').1] at h1
        rw [(holMrec_bind_ret rh r k').2] at h2
        exact ⟨u, h2.trans h1.symm, Or.inr rfl⟩
      · rw [(holMrec_bind_tau rh s k').1] at h1
        rw [(holMrec_bind_tau rh s k').2] at h2
        have hu := (itree_11.2.1 u (holMrec rh (holBind s k'))).mp h1
        exact ⟨_, h2, Or.inl (Or.inl ⟨s, k', hu, rfl⟩)⟩
      · cases e with
        | inl d =>
          rw [(holMrec_bind_vis_inl rh d g k').1] at h1
          rw [(holMrec_bind_vis_inl rh d g k').2] at h2
          have hu := (itree_11.2.1 u
            (holMrec rh (holBind (holBind (rh d) g) k'))).mp h1
          exact ⟨_, h2, Or.inl (Or.inl ⟨holBind (rh d) g, k', hu, rfl⟩)⟩
        | inr e' =>
          rw [(holMrec_bind_vis_inr rh e' g k').1] at h1
          exact absurd h1 (itree_distinct.2.2 u e' _)
    · have hu := (itree_11.2.1 u (holMrec rh (holBind ht' k'))).mp h1
      exact ⟨_, h2, Or.inl (Or.inl ⟨ht', k', hu, rfl⟩)⟩
  · intro a f t hR
    rcases hR with ⟨ht', k', h1, h2⟩ | ⟨ht', k', h1, h2⟩
    · rcases itree_cases ht' with ⟨r, rfl⟩ | ⟨s, rfl⟩ | ⟨e, g, rfl⟩
      · rw [(holMrec_bind_ret rh r k').1] at h1
        rw [(holMrec_bind_ret rh r k').2] at h2
        rw [← h1] at h2
        exact ⟨f, h2, fun s => Or.inr rfl⟩
      · rw [(holMrec_bind_tau rh s k').1] at h1
        exact absurd h1.symm (itree_distinct.2.2 _ a f)
      · cases e with
        | inl d =>
          rw [(holMrec_bind_vis_inl rh d g k').1] at h1
          exact absurd h1.symm (itree_distinct.2.2 _ a f)
        | inr e' =>
          rw [(holMrec_bind_vis_inr rh e' g k').1] at h1
          rw [(holMrec_bind_vis_inr rh e' g k').2] at h2
          obtain ⟨ha, hf⟩ := (itree_11.2.2 a f e'
            (fun x => tau (holMrec rh (holBind (g x) k')))).mp h1
          subst ha
          refine ⟨(fun x => tau (holBind (holMrec rh (g x))
            (fun y => holMrec rh (k' y)))), h2, ?_⟩
          intro s
          rw [hf]
          exact Or.inl (Or.inr ⟨g s, k', rfl, rfl⟩)
    · exact absurd h1.symm (itree_distinct.2.2 _ a f)

/-! ### The unrestricted `mrec_bind` law

The tagged `holMrec_bind` above is the case where the answer type equals the
event type, which is what `mrec_sem` needs because `h_prog`'s answers are the
event type.  The itree `evaluate_mrec_FUNPOW_Ret_io_events` predicate keeps
HOL's independent `ptree` answer type, so its recursive program arms need the
form below, where the bound tree's answer type is unrelated to the event type.
The four observation cases are the tagged laws without the type restriction. -/

private theorem holMrec_bind_ret_general {α β δ γ ε : Type}
    (rh : δ → HolItree α (δ ⊕ β) α) (r : γ) (k : γ → HolItree α (δ ⊕ β) ε) :
    holMrec rh (holBind (ret r) k) = holMrec rh (k r) ∧
    holBind (holMrec rh (ret r)) (fun x => holMrec rh (k x)) = holMrec rh (k r) := by
  refine ⟨?_, ?_⟩
  · rw [holBind_ret]
  · rw [holMrec_simps_ret, holBind_ret]

private theorem holMrec_bind_tau_general {α β δ γ ε : Type}
    (rh : δ → HolItree α (δ ⊕ β) α) (s : HolItree α (δ ⊕ β) γ)
    (k : γ → HolItree α (δ ⊕ β) ε) :
    holMrec rh (holBind (tau s) k) = tau (holMrec rh (holBind s k)) ∧
    holBind (holMrec rh (tau s)) (fun x => holMrec rh (k x)) =
      tau (holBind (holMrec rh s) (fun x => holMrec rh (k x))) := by
  refine ⟨?_, ?_⟩
  · rw [holBind_tau, holMrec_simps_tau]
  · rw [holMrec_simps_tau, holBind_tau]

private theorem holMrec_bind_vis_inl_general {α β δ γ ε : Type}
    (rh : δ → HolItree α (δ ⊕ β) α) (d : δ) (g : α → HolItree α (δ ⊕ β) γ)
    (k : γ → HolItree α (δ ⊕ β) ε) :
    holMrec rh (holBind (vis (.inl d) g) k) =
      tau (holMrec rh (holBind (holBind (rh d) g) k)) ∧
    holBind (holMrec rh (vis (.inl d) g)) (fun x => holMrec rh (k x)) =
      tau (holBind (holMrec rh (holBind (rh d) g)) (fun x => holMrec rh (k x))) := by
  refine ⟨?_, ?_⟩
  · rw [holBind_vis, holMrec_simps_vis_inl, ← holBind_assoc]
  · rw [holMrec_simps_vis_inl, holBind_tau]

private theorem holMrec_bind_vis_inr_general {α β δ γ ε : Type}
    (rh : δ → HolItree α (δ ⊕ β) α) (e : β) (g : α → HolItree α (δ ⊕ β) γ)
    (k : γ → HolItree α (δ ⊕ β) ε) :
    holMrec rh (holBind (vis (.inr e) g) k) =
      vis e (fun x => tau (holMrec rh (holBind (g x) k))) ∧
    holBind (holMrec rh (vis (.inr e) g)) (fun x => holMrec rh (k x)) =
      vis e (fun x => tau (holBind (holMrec rh (g x)) (fun y => holMrec rh (k y)))) := by
  refine ⟨?_, ?_⟩
  · rw [holBind_vis, holMrec_simps_vis_inr]
  · rw [holMrec_simps_vis_inr, holBind_vis]
    congr 1
    funext x
    simp only [holBind_tau]

/-- `mrec` distributes over `bind` for any answer types: the tagged
    `holMrec_bind` restricted to answer type = event type.  The six recursive
    arms of `evaluate_mrec_FUNPOW_Ret_io_events` all need this form. -/
theorem holMrec_bind_general {α β δ γ ε : Type} (rh : δ → HolItree α (δ ⊕ β) α)
    (ht : HolItree α (δ ⊕ β) γ) (k : γ → HolItree α (δ ⊕ β) ε) :
    holMrec rh (holBind ht k) =
      holBind (holMrec rh ht) (fun x => holMrec rh (k x)) := by
  rw [holStrongBisimulation]
  refine ⟨fun x y =>
      (∃ (ht' : HolItree α (δ ⊕ β) γ) (k' : γ → HolItree α (δ ⊕ β) ε),
        x = holMrec rh (holBind ht' k') ∧
        y = holBind (holMrec rh ht') (fun x => holMrec rh (k' x))) ∨
      (∃ (ht' : HolItree α (δ ⊕ β) γ) (k' : γ → HolItree α (δ ⊕ β) ε),
        x = tau (holMrec rh (holBind ht' k')) ∧
        y = tau (holBind (holMrec rh ht') (fun x => holMrec rh (k' x)))),
    Or.inl ⟨ht, k, rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro x t hR
    rcases hR with ⟨ht', k', h1, h2⟩ | ⟨ht', k', h1, h2⟩
    · rcases itree_cases ht' with ⟨r, rfl⟩ | ⟨s, rfl⟩ | ⟨e, g, rfl⟩
      · rw [(holMrec_bind_ret_general rh r k').1] at h1
        rw [(holMrec_bind_ret_general rh r k').2] at h2
        rw [h2, ← h1]
      · rw [(holMrec_bind_tau_general rh s k').1] at h1
        exact absurd h1 (itree_distinct.1 x _)
      · cases e with
        | inl d =>
          rw [(holMrec_bind_vis_inl_general rh d g k').1] at h1
          exact absurd h1 (itree_distinct.1 x _)
        | inr e' =>
          rw [(holMrec_bind_vis_inr_general rh e' g k').1] at h1
          exact absurd h1 (itree_distinct.2.1 x e' _)
    · exact absurd h1 (itree_distinct.1 x _)
  · intro u t hR
    rcases hR with ⟨ht', k', h1, h2⟩ | ⟨ht', k', h1, h2⟩
    · rcases itree_cases ht' with ⟨r, rfl⟩ | ⟨s, rfl⟩ | ⟨e, g, rfl⟩
      · rw [(holMrec_bind_ret_general rh r k').1] at h1
        rw [(holMrec_bind_ret_general rh r k').2] at h2
        exact ⟨u, h2.trans h1.symm, Or.inr rfl⟩
      · rw [(holMrec_bind_tau_general rh s k').1] at h1
        rw [(holMrec_bind_tau_general rh s k').2] at h2
        have hu := (itree_11.2.1 u (holMrec rh (holBind s k'))).mp h1
        exact ⟨_, h2, Or.inl (Or.inl ⟨s, k', hu, rfl⟩)⟩
      · cases e with
        | inl d =>
          rw [(holMrec_bind_vis_inl_general rh d g k').1] at h1
          rw [(holMrec_bind_vis_inl_general rh d g k').2] at h2
          have hu := (itree_11.2.1 u
            (holMrec rh (holBind (holBind (rh d) g) k'))).mp h1
          exact ⟨_, h2, Or.inl (Or.inl ⟨holBind (rh d) g, k', hu, rfl⟩)⟩
        | inr e' =>
          rw [(holMrec_bind_vis_inr_general rh e' g k').1] at h1
          exact absurd h1 (itree_distinct.2.2 u e' _)
    · have hu := (itree_11.2.1 u (holMrec rh (holBind ht' k'))).mp h1
      exact ⟨_, h2, Or.inl (Or.inl ⟨ht', k', hu, rfl⟩)⟩
  · intro a f t hR
    rcases hR with ⟨ht', k', h1, h2⟩ | ⟨ht', k', h1, h2⟩
    · rcases itree_cases ht' with ⟨r, rfl⟩ | ⟨s, rfl⟩ | ⟨e, g, rfl⟩
      · rw [(holMrec_bind_ret_general rh r k').1] at h1
        rw [(holMrec_bind_ret_general rh r k').2] at h2
        rw [← h1] at h2
        exact ⟨f, h2, fun s => Or.inr rfl⟩
      · rw [(holMrec_bind_tau_general rh s k').1] at h1
        exact absurd h1.symm (itree_distinct.2.2 _ a f)
      · cases e with
        | inl d =>
          rw [(holMrec_bind_vis_inl_general rh d g k').1] at h1
          exact absurd h1.symm (itree_distinct.2.2 _ a f)
        | inr e' =>
          rw [(holMrec_bind_vis_inr_general rh e' g k').1] at h1
          rw [(holMrec_bind_vis_inr_general rh e' g k').2] at h2
          obtain ⟨ha, hf⟩ := (itree_11.2.2 a f e'
            (fun x => tau (holMrec rh (holBind (g x) k')))).mp h1
          subst ha
          refine ⟨(fun x => tau (holBind (holMrec rh (g x))
            (fun y => holMrec rh (k' y)))), h2, ?_⟩
          intro s
          rw [hf]
          exact Or.inl (Or.inr ⟨g s, k', rfl, rfl⟩)
    · exact absurd h1.symm (itree_distinct.2.2 _ a f)

end Flapjack
