module

public import Flapjack.Pancake.Semantics.PanItree.Ltree
public import Flapjack.Pancake.Semantics.PanItree.Theorems

@[expose] public section

/-!
# `pan_itreeSem`: `comp_ffi`

HOL `pan_itreeSemScript.sml:1574-1596` defines `comp_ffi`, a `WHILE` over the
pair `(tree, FFI state)`: a `Tau` is stripped without emitting anything, a `Vis`
is answered by the oracle, and the loop stops as soon as the tree is a `Ret`.
The result is the pair `(tree, state)` the loop halts on.

HOL's `WhileTheory.WHILE` is a least fixpoint (`WHILE_REL^*` plus `@`), not a
recursive function, so the faithful rendering is the reachability relation
`CompFfiRel` together with the choice of its witness.  This keeps the loop's
genuine divergence: when no `Ret` is ever reached the relation is empty and the
chosen pair is HOL's unspecified value.
-/

namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL)

/-- HOL `comp_ffi_def` (`pan_itreeSemScript.sml:1574-1596`): the loop of
    `comp_ffi` reaches `out` from `t` in finitely many iterations, where the
    guard stops at a `Ret` and each iteration strips one `Tau` or answers one
    `Vis`.  The rules are the three branches of the `WHILE` body; the FFI pair
    is an index because the state advances on a length-preserving return. -/
inductive CompFfiRel {σ : Type} {width : Nat} [NeZero width] :
    HolFst σ → HolPtree width → HolPtree width × σ → Prop
  | ret {fs : HolFst σ} (r : PanItreePayload width) :
      CompFfiRel fs (ret r) (ret r, fs.2)
  | tau {fs : HolFst σ} {t u : HolPtree width} {out : HolPtree width × σ}
      (hstep : holFirstStep t = .tau u) :
      CompFfiRel fs u out → CompFfiRel fs t out
  | visRet {fs : HolFst σ} {s : HolFfiName} {c ws : List (BitVec 8)}
      {g : PanItreePayload width → HolPtree width}
      {fs' : σ} {ws' : List (BitVec 8)} {out : HolPtree width × σ}
      (horacle : fs.1 s fs.2 c ws = .ret fs' ws')
      (hlen : ws.length = ws'.length) :
      CompFfiRel (fs.1, fs') (g (.inl (.inr ws'))) out →
      CompFfiRel fs (vis (s, c, ws) g) out
  | visFail {fs : HolFst σ} {s : HolFfiName} {c ws : List (BitVec 8)}
      {g : PanItreePayload width → HolPtree width}
      {fs' : σ} {ws' : List (BitVec 8)} {out : HolPtree width × σ}
      (horacle : fs.1 s fs.2 c ws = .ret fs' ws')
      (hlen : ws.length ≠ ws'.length) :
      CompFfiRel fs (g (.inl (.inl .failed))) out →
      CompFfiRel fs (vis (s, c, ws) g) out
  | visFinal {fs : HolFst σ} {s : HolFfiName} {c ws : List (BitVec 8)}
      {g : PanItreePayload width → HolPtree width}
      {outcome : HolFfiOutcome} {out : HolPtree width × σ}
      (horacle : fs.1 s fs.2 c ws = .final outcome) :
      CompFfiRel fs (g (.inl (.inl outcome))) out →
      CompFfiRel fs (vis (s, c, ws) g) out

/-- The `ptree` type is inhabited, so the choice in `comp_ffi` is defined. -/
instance holPtreeNonempty (width : Nat) [NeZero width] : Nonempty (HolPtree width) :=
  ⟨ret (.inl (.inl .failed))⟩

/-- `Ret` injectivity at the `ptree` instantiation. -/
theorem holRetInjEq {width : Nat} [NeZero width] {r r' : PanItreePayload width} :
    (ret r : HolPtree width) = ret r' ↔ r = r' :=
  itree_11 (α := PanItreePayload width) (ε := HolEv) (ρ := PanItreePayload width) |>.1 r r'

/-- `Ret` is not a `Tau` at the `ptree` instantiation. -/
theorem holRetNeTau {width : Nat} [NeZero width] (r : PanItreePayload width)
    (t : HolPtree width) : (ret r : HolPtree width) ≠ tau t :=
  itree_distinct (α := PanItreePayload width) (ε := HolEv)
    (ρ := PanItreePayload width) |>.1 r t

/-- `Ret` is not a `Vis` at the `ptree` instantiation. -/
theorem holRetNeVis {width : Nat} [NeZero width] (r : PanItreePayload width)
    (e : HolEv) (g : PanItreePayload width → HolPtree width) :
    (ret r : HolPtree width) ≠ vis e g :=
  itree_distinct (α := PanItreePayload width) (ε := HolEv)
    (ρ := PanItreePayload width) |>.2.1 r e g

/-- `Tau` is not a `Vis` at the `ptree` instantiation. -/
theorem holTauNeVis {width : Nat} [NeZero width] (t : HolPtree width)
    (e : HolEv) (g : PanItreePayload width → HolPtree width) :
    tau t ≠ (vis e g : HolPtree width) :=
  itree_distinct (α := PanItreePayload width) (ε := HolEv)
    (ρ := PanItreePayload width) |>.2.2 t e g

/-- `Vis` injectivity at the `ptree` instantiation. -/
theorem holVisInjEq {width : Nat} [NeZero width] {e e' : HolEv}
    {g g' : PanItreePayload width → HolPtree width} :
    (vis e g : HolPtree width) = vis e' g' ↔ e = e' ∧ g = g' :=
  itree_11 (α := PanItreePayload width) (ε := HolEv)
    (ρ := PanItreePayload width) |>.2.2 e g e' g'

/-- `Classical.epsilon` respects pointwise-equivalent predicates. -/
theorem epsilon_congr {α : Type} [Nonempty α] {p q : α → Prop}
    (h : ∀ x, p x ↔ q x) : Classical.epsilon p = Classical.epsilon q := by
  have hp : p = q := funext fun x => propext (h x)
  rw [hp]

/-- `Classical.epsilon` distributes over a decidable `if`. -/
theorem epsilon_if {α : Type} [Nonempty α] (h : Prop) [Decidable h]
    (p q : α → Prop) :
    Classical.epsilon (fun x => if h then p x else q x) =
      if h then Classical.epsilon p else Classical.epsilon q := by
  by_cases hh : h
  · simp only [ite_eq_left hh]
  · simp only [ite_eq_right hh]

/-- HOL `comp_ffi_def` (`pan_itreeSemScript.sml:1574-1596`): run the loop and
    return the pair it halts on.  HOL writes this as `WHILE`, whose value is the
    `@`-chosen reachable pair; `Classical.epsilon` is the same choice.  When the
    loop never reaches a `Ret` the pair is HOL's unspecified value, which is why
    the FFI state needs an inhabitant. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "comp_ffi_def"
  (hol_choice_inhabitants := [σ])]
noncomputable def holCompFfi {σ : Type} {width : Nat} [NeZero width] [Nonempty σ]
    (fs : HolFst σ) (t : HolPtree width) : HolPtree width × σ :=
  Classical.epsilon (fun out => CompFfiRel fs t out)

/-- Inversion at a `Ret`: the loop halts at once. -/
theorem compFfiRel_ret_char {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ) (r : PanItreePayload width) {t : HolPtree width}
    {out : HolPtree width × σ} (hrel : CompFfiRel fs t out)
    (ht : t = ret r) : out = (ret r, fs.2) := by
  cases hrel with
  | ret r' =>
      have hr : r' = r := holRetInjEq.mp ht
      subst hr
      rfl
  | tau hstep hrec =>
      rw [ht, holFirstStep_ret r] at hstep
      exact absurd hstep (by
        intro hc
        cases hc)
  | visRet horacle hlen hrec =>
      exact absurd ht.symm (holRetNeVis r _ _)
  | visFail horacle hlen hrec =>
      exact absurd ht.symm (holRetNeVis r _ _)
  | visFinal horacle hrec =>
      exact absurd ht.symm (holRetNeVis r _ _)

/-- Inversion at a `Tau`: the loop strips it. -/
theorem compFfiRel_tau_char {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ) (t : HolPtree width) {s : HolPtree width}
    {out : HolPtree width × σ} (hrel : CompFfiRel fs s out)
    (hs : s = tau t) : CompFfiRel fs t out := by
  cases hrel with
  | ret r' =>
      exact absurd hs (holRetNeTau r' t)
  | tau hstep hrec =>
      rw [hs, holFirstStep_tau t] at hstep
      rw [HolItreeNext.tau.injEq] at hstep
      rw [← hstep] at hrec
      exact hrec
  | visRet horacle hlen hrec =>
      exact absurd hs.symm (holTauNeVis t _ _)
  | visFail horacle hlen hrec =>
      exact absurd hs.symm (holTauNeVis t _ _)
  | visFinal horacle hrec =>
      exact absurd hs.symm (holTauNeVis t _ _)

/-- Inversion at a `Vis`: the oracle decides the next tree. -/
theorem compFfiRel_vis_char {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ) (s : HolFfiName) (c ws : List (BitVec 8))
    (g : PanItreePayload width → HolPtree width) {t : HolPtree width}
    {out : HolPtree width × σ} (hrel : CompFfiRel fs t out)
    (ht : t = vis (s, c, ws) g) :
    (match fs.1 s fs.2 c ws with
      | .ret fs' ws' =>
          if ws.length = ws'.length then
            CompFfiRel (fs.1, fs') (g (.inl (.inr ws'))) out
          else CompFfiRel fs (g (.inl (.inl .failed))) out
      | .final outcome => CompFfiRel fs (g (.inl (.inl outcome))) out) := by
  cases hrel with
  | ret r' =>
      exact absurd ht (holRetNeVis r' (s, c, ws) g)
  | tau hstep hrec =>
      rw [ht, holFirstStep_vis (s, c, ws) g] at hstep
      exact absurd hstep (by
        intro hc
        cases hc)
  | visRet horacle hlen hrec =>
      obtain ⟨hsc, hg⟩ := holVisInjEq.mp ht
      injection hsc with hs1 hrest
      injection hrest with hc1 hws1
      subst hs1
      subst hc1
      subst hws1
      subst hg
      simp only [horacle]
      exact ite_eq_left hlen ▸ hrec
  | visFail horacle hlen hrec =>
      obtain ⟨hsc, hg⟩ := holVisInjEq.mp ht
      injection hsc with hs1 hrest
      injection hrest with hc1 hws1
      subst hs1
      subst hc1
      subst hws1
      subst hg
      simp only [horacle]
      exact ite_eq_right hlen ▸ hrec
  | visFinal horacle hrec =>
      obtain ⟨hsc, hg⟩ := holVisInjEq.mp ht
      injection hsc with hs1 hrest
      injection hrest with hc1 hws1
      subst hs1
      subst hc1
      subst hws1
      subst hg
      simp only [horacle]
      exact hrec

/-- The full characterisation at a `Vis`, both directions. -/
theorem compFfiRel_vis_iff {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ) (s : HolFfiName) (c ws : List (BitVec 8))
    (g : PanItreePayload width → HolPtree width) (out : HolPtree width × σ) :
    CompFfiRel fs (vis (s, c, ws) g) out ↔
      (match fs.1 s fs.2 c ws with
        | .ret fs' ws' =>
            if ws.length = ws'.length then
              CompFfiRel (fs.1, fs') (g (.inl (.inr ws'))) out
            else CompFfiRel fs (g (.inl (.inl .failed))) out
        | .final outcome => CompFfiRel fs (g (.inl (.inl outcome))) out) := by
  constructor
  · intro h
    exact compFfiRel_vis_char fs s c ws g h rfl
  · intro h
    cases horacle : fs.1 s fs.2 c ws with
    | ret fs' ws' =>
        have hh : (if ws.length = ws'.length then
              CompFfiRel (fs.1, fs') (g (.inl (.inr ws'))) out
            else CompFfiRel fs (g (.inl (.inl .failed))) out) := by
          simpa only [horacle] using h
        by_cases hlen : ws.length = ws'.length
        · rw [ite_eq_left hlen] at hh
          exact CompFfiRel.visRet horacle hlen hh
        · rw [ite_eq_right hlen] at hh
          exact CompFfiRel.visFail horacle hlen hh
    | final outcome =>
        have hh : CompFfiRel fs (g (.inl (.inl outcome))) out := by
          simpa only [horacle] using h
        exact CompFfiRel.visFinal horacle hh

/-- HOL `comp_ffi_simps` (`pan_itreeSemScript.sml:1598-1606`): the loop halts
    at a `Ret`, strips a `Tau`, and answers a `Vis` from the oracle. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "comp_ffi_simps"
  (hol_choice_inhabitants := [σ])]
theorem holCompFfiSimps {σ : Type} {width : Nat} [NeZero width] [Nonempty σ]
    (fs : HolFst σ) :
    (∀ r : PanItreePayload width,
      holCompFfi fs (ret r) = (ret r, fs.2)) ∧
    (∀ t : HolPtree width, holCompFfi fs (tau t) = holCompFfi fs t) ∧
    (∀ (s : HolFfiName) (c ws : List (BitVec 8))
        (g : PanItreePayload width → HolPtree width),
      holCompFfi fs (vis (s, c, ws) g) =
        (match fs.1 s fs.2 c ws with
          | .ret fs' ws' =>
              if ws.length = ws'.length then
                holCompFfi (fs.1, fs') (g (.inl (.inr ws')))
              else holCompFfi fs (g (.inl (.inl .failed)))
          | .final outcome => holCompFfi fs (g (.inl (.inl outcome))))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    unfold holCompFfi
    rw [epsilon_congr (fun out =>
      ⟨fun h => compFfiRel_ret_char fs r h rfl, fun h => h ▸ CompFfiRel.ret r⟩)]
    exact Classical.epsilon_spec (p := fun out => out = (ret r, fs.2))
      ⟨(ret r, fs.2), rfl⟩
  · intro t
    unfold holCompFfi
    rw [epsilon_congr (fun out =>
      ⟨fun h => compFfiRel_tau_char fs t h rfl,
        fun h => CompFfiRel.tau (holFirstStep_tau t) h⟩)]
  · intro s c ws g
    unfold holCompFfi
    rw [epsilon_congr (fun out => compFfiRel_vis_iff fs s c ws g out)]
    cases horacle : fs.1 s fs.2 c ws with
    | ret fs' ws' =>
        simp only [epsilon_if]
    | final outcome =>
        simp only []

/-- HOL `comp_ffi_FUNPOW_Tau` (`pan_itreePropsScript.sml:48`): running the loop
    on a `Tau` iterate is the same as running it on the base tree. -/
@[hol "cakeml/pancake/semantics/pan_itreePropsScript.sml" "comp_ffi_FUNPOW_Tau"
  (hol_choice_inhabitants := [σ])]
theorem holCompFfi_funpow {σ : Type} {width : Nat} [NeZero width] [Nonempty σ]
    (fs : HolFst σ) (n : Nat) (t : HolPtree width) :
    holCompFfi fs ((tau^[n]) t) = holCompFfi fs t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', (holCompFfiSimps fs).2.1, ih]

/-- HOL `ltree_bind` (`pan_itreePropsScript.sml:55-79`): running a bound tree is
    binding the two runs, the second under the state the first ends in.

    HOL's proof is 25 lines (`Cases_on`, `CASE_TAC`, `metis_tac`); the Lean
    proof spells out the same case splits, about 3.8x HOL's length (the
    reviewed TOKENS-style allowance for faithful explicit case splits). -/
@[hol "cakeml/pancake/semantics/pan_itreePropsScript.sml" "ltree_bind"
  (hol_choice_inhabitants := [σ])]
theorem holLtree_bind {σ : Type} {width : Nat} [NeZero width] [Nonempty σ]
    {γ : Type} (fs : HolFst σ) (t : HolPtree width)
    (k : PanItreePayload width → HolPtree width) :
    holLtree (γ := γ) fs (holBind t k) =
      holBind (holLtree (γ := γ) fs t)
        (fun a => holLtree (γ := γ) (fs.1, (holCompFfi fs t).2) (k a)) := by
  rw [holStrongBisimulation]
  refine ⟨fun x y => ∃ (fs' : HolFst σ) (t' : HolPtree width),
      x = holLtree (γ := γ) fs' (holBind t' k) ∧
      y = holBind (holLtree (γ := γ) fs' t')
        (fun a => holLtree (γ := γ) (fs'.1, (holCompFfi fs' t').2) (k a)),
    ⟨fs, t, rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro x y hR
    obtain ⟨fs', t', hx, hy⟩ := hR
    cases hs : holFirstStep t' with
    | ret r =>
        rw [ret_of_holFirstStep hs] at hx hy
        simp only [(holCompFfiSimps fs').1 r, holLtreeRet, holBind_ret] at hx hy ⊢
        rw [hy, ← hx]
    | tau u =>
        rw [tau_of_holFirstStep hs] at hx
        simp only [holBind_tau, holLtreeTau] at hx
        exact absurd hx (itree_distinct.1 x _)
    | vis e g =>
        obtain ⟨s, c, ws⟩ := e
        rw [vis_of_holFirstStep hs] at hx
        simp only [holBind_vis] at hx
        rw [(holLtreeSimps (γ₁ := γ) (γ₂ := γ) (γ₃ := γ) fs').2.2 s c ws
          (fun a => holBind (g a) k)] at hx
        cases hm : fs'.1 s fs'.2 c ws with
        | ret fs'' ws' =>
            simp only [hm] at hx
            split_ifs at hx
            · exact absurd hx (itree_distinct.1 x _)
            · exact absurd hx (itree_distinct.1 x _)
        | final outcome =>
            simp only [hm] at hx
            exact absurd hx (itree_distinct.1 x _)
  · intro u y hR
    obtain ⟨fs', t', hx, hy⟩ := hR
    cases hs : holFirstStep t' with
    | ret r =>
        rw [ret_of_holFirstStep hs] at hx hy
        simp only [(holCompFfiSimps fs').1 r, holLtreeRet, holBind_ret] at hx hy ⊢
        exact ⟨u, hy.trans hx.symm, Or.inr rfl⟩
    | tau u0 =>
        rw [tau_of_holFirstStep hs] at hx hy
        simp only [(holCompFfiSimps fs').2.1 u0, holBind_tau, holLtreeTau] at hx hy
        exact ⟨_, hy, Or.inl ⟨fs', u0, (itree_11.2.1 _ _).mp hx, rfl⟩⟩
    | vis e g =>
        obtain ⟨s, c, ws⟩ := e
        rw [vis_of_holFirstStep hs] at hx hy
        simp only [holBind_vis] at hx hy
        rw [(holLtreeSimps (γ₁ := γ) (γ₂ := γ) (γ₃ := γ) fs').2.2 s c ws
          (fun a => holBind (g a) k)] at hx
        rw [(holCompFfiSimps fs').2.2 s c ws g] at hy
        rw [(holLtreeSimps (γ₁ := γ) (γ₂ := γ) (γ₃ := γ) fs').2.2 s c ws g] at hy
        cases hm : fs'.1 s fs'.2 c ws with
        | ret fs'' ws' =>
            simp only [hm] at hx hy
            split_ifs at hx hy
            · simp only [holBind_tau] at hy
              have hu := (itree_11.2.1 _ _).mp hx
              exact ⟨_, hy, Or.inl ⟨(fs'.1, fs''), g (.inl (.inr ws')), hu, rfl⟩⟩
            · simp only [holBind_tau] at hy
              have hu := (itree_11.2.1 _ _).mp hx
              exact ⟨_, hy, Or.inl ⟨fs', g (.inl (.inl .failed)), hu, rfl⟩⟩
        | final outcome =>
            simp only [hm, holBind_tau] at hx hy
            have hu := (itree_11.2.1 _ _).mp hx
            exact ⟨_, hy, Or.inl ⟨fs', g (.inl (.inl outcome)), hu, rfl⟩⟩
  · intro e f y hR
    obtain ⟨fs', t', hx, hy⟩ := hR
    cases hs : holFirstStep t' with
    | ret r =>
        rw [ret_of_holFirstStep hs] at hx hy
        simp only [(holCompFfiSimps fs').1 r, holLtreeRet, holBind_ret] at hx hy ⊢
        exact ⟨f, hy.trans hx.symm, fun _ => Or.inr rfl⟩
    | tau u =>
        rw [tau_of_holFirstStep hs] at hx
        simp only [holBind_tau, holLtreeTau] at hx
        exact absurd hx.symm (itree_distinct.2.2 _ e f)
    | vis e' g =>
        obtain ⟨s, c, ws⟩ := e'
        rw [vis_of_holFirstStep hs] at hx
        simp only [holBind_vis] at hx
        rw [(holLtreeSimps (γ₁ := γ) (γ₂ := γ) (γ₃ := γ) fs').2.2 s c ws
          (fun a => holBind (g a) k)] at hx
        cases hm : fs'.1 s fs'.2 c ws with
        | ret fs'' ws' =>
            simp only [hm] at hx
            split_ifs at hx
            · exact absurd hx.symm (itree_distinct.2.2 _ e f)
            · exact absurd hx.symm (itree_distinct.2.2 _ e f)
        | final outcome =>
            simp only [hm] at hx
            exact absurd hx.symm (itree_distinct.2.2 _ e f)

/-- HOL `comp_ffi_bind` (`pan_itreePropsScript.sml:81-93`): if `t` reaches
    `Ret r` under `fs`, binding it continues under the state it ended in.

    HOL's 13-line declaration closes every branch with `fs[]`; the Lean proof
    spells out the same case splits, about 3.5x the declaration length (the
    reviewed TOKENS-style allowance for faithful explicit case splits). -/
@[hol "cakeml/pancake/semantics/pan_itreePropsScript.sml" "comp_ffi_bind"
  (hol_choice_inhabitants := [σ])]
theorem holCompFfi_bind {σ : Type} {width : Nat} [NeZero width] [Nonempty σ]
    {γ : Type} (fs : HolFst σ) (t : HolPtree width) (n : Nat)
    (r : PanItreePayload width) (k : PanItreePayload width → HolPtree width) :
    holLtree (γ := γ) fs t = (tau^[n]) (ret r) →
      holCompFfi fs (holBind t k) =
        holCompFfi (fs.1, (holCompFfi fs t).2) (k r) := by
  intro h
  induction n generalizing fs t r with
  | zero =>
      simp only [Function.iterate_zero, id_eq] at h
      cases hs : holFirstStep t with
      | ret r0 =>
          rw [ret_of_holFirstStep hs] at h ⊢
          rw [holLtreeRet] at h
          have hr : r0 = r := (itree_11.1 _ _).mp h
          rw [hr]
          simp only [holBind_ret, (holCompFfiSimps fs).1 r]
      | tau u =>
          rw [tau_of_holFirstStep hs, holLtreeTau] at h
          exact absurd h.symm (itree_distinct.1 r _)
      | vis e g =>
          obtain ⟨s, c, ws⟩ := e
          rw [vis_of_holFirstStep hs] at h
          rw [(holLtreeSimps (γ₁ := γ) (γ₂ := γ) (γ₃ := γ) fs).2.2 s c ws g] at h
          cases hm : fs.1 s fs.2 c ws with
          | ret fs' ws' =>
              simp only [hm] at h
              split_ifs at h
              · exact absurd h.symm (itree_distinct.1 r _)
              · exact absurd h.symm (itree_distinct.1 r _)
          | final outcome =>
              simp only [hm] at h
              exact absurd h.symm (itree_distinct.1 r _)
  | succ n ih =>
      rw [Function.iterate_succ_apply'] at h
      cases hs : holFirstStep t with
      | ret r0 =>
          rw [ret_of_holFirstStep hs, holLtreeRet] at h
          exact absurd h (itree_distinct.1 r0 _)
      | tau u =>
          rw [tau_of_holFirstStep hs] at h ⊢
          rw [holLtreeTau] at h
          have h' : holLtree (γ := γ) fs u = (tau^[n]) (ret r) :=
            (itree_11.2.1 _ _).mp h
          rw [holBind_tau, (holCompFfiSimps fs).2.1 u,
            (holCompFfiSimps fs).2.1 (holBind u k)]
          exact ih fs u r h'
      | vis e g =>
          obtain ⟨s, c, ws⟩ := e
          rw [vis_of_holFirstStep hs] at h ⊢
          rw [(holLtreeSimps (γ₁ := γ) (γ₂ := γ) (γ₃ := γ) fs).2.2 s c ws g] at h
          rw [holBind_vis, (holCompFfiSimps fs).2.2 s c ws (fun a => holBind (g a) k),
            (holCompFfiSimps fs).2.2 s c ws g]
          cases hm : fs.1 s fs.2 c ws with
          | ret fs' ws' =>
              simp only [hm] at h ⊢
              split_ifs at h ⊢
              · exact ih (fs.1, fs') (g (.inl (.inr ws'))) r ((itree_11.2.1 _ _).mp h)
              · exact ih fs (g (.inl (.inl .failed))) r ((itree_11.2.1 _ _).mp h)
          | final outcome =>
              simp only [hm] at h ⊢
              exact ih fs (g (.inl (.inl outcome))) r ((itree_11.2.1 _ _).mp h)

/-- HOL `div_bind2` (`pan_itreePropsScript.sml:135-143`): if `X` reaches
    `Ret r` under `fs`, the bind diverges exactly when the continuation does,
    under the state `X` ended in. -/
@[hol "cakeml/pancake/semantics/pan_itreePropsScript.sml" "div_bind2"
  (hol_choice_inhabitants := [σ])]
theorem holDiv_bind2 {σ : Type} {width : Nat} [NeZero width] [Nonempty σ]
    (fs : HolFst σ) (X : HolPtree width) (n : Nat) (r : PanItreePayload width)
    (Y : PanItreePayload width → HolPtree width) :
    holLtree (γ := PanItreePayload width) fs X = (tau^[n]) (ret r) →
      (holDiv fs (holBind X Y) ↔ holDiv (fs.1, (holCompFfi fs X).2) (Y r)) := by
  intro h
  have hbind : holLtree (γ := PanItreePayload width) fs (holBind X Y) =
      (tau^[n])
        (holLtree (γ := PanItreePayload width) (fs.1, (holCompFfi fs X).2) (Y r)) := by
    rw [holLtree_bind, h, holBind_funpow, holBind_ret]
  simp only [holDiv, hbind, ne_eq]
  constructor
  · intro hdiv m q hmq
    exact hdiv (n + m) q (by rw [hmq, Function.iterate_add_apply])
  · intro hdiv m q hmq
    obtain ⟨hmn, hZ⟩ := holFunpowRetStrip _ q n m hmq
    exact hdiv (m - n) q hZ

/-- HOL `div_bind_cases` (`pan_itreePropsScript.sml:145-160`): a bind diverges
    either because its head does, or because the continuation diverges at the
    state a finite run of the head ends in. -/
@[hol "cakeml/pancake/semantics/pan_itreePropsScript.sml" "div_bind_cases"
  (hol_choice_inhabitants := [σ])]
theorem holDiv_bind_cases {σ : Type} {width : Nat} [NeZero width] [Nonempty σ]
    (fs : HolFst σ) (X : HolPtree width) (k : PanItreePayload width → HolPtree width) :
    (holDiv fs (holBind X k) ↔
      holDiv fs X ∨ ∃ (n : Nat) (r : PanItreePayload width),
        holLtree (γ := PanItreePayload width) fs X = (tau^[n]) (ret r) ∧
        holDiv (fs.1, (holCompFfi fs X).2) (k r)) := by
  constructor
  · intro hdiv
    by_cases hx : holDiv fs X
    · exact Or.inl hx
    · obtain ⟨n, r, hn⟩ := (holNondivEqRet fs X).mp hx
      exact Or.inr ⟨n, r, hn, (holDiv_bind2 fs X n r k hn).mp hdiv⟩
  · rintro (hx | ⟨n, r, hn, hkr⟩)
    · intro m q hmq
      rw [holLtree_bind] at hmq
      obtain ⟨r', n', m', h1, h2, h3⟩ := holBindFunpowRet _ _ m q hmq
      exact hx n' r' h1
    · exact (holDiv_bind2 fs X n r k hn).mpr hkr

/-- HOL `nondiv_ltree_bind_lemma` (`pan_itreePropsScript.sml:186-200`): if the
    bound `ltree` observation reaches a `Ret`, both halves do, with the counts
    adding up. -/
@[hol "cakeml/pancake/semantics/pan_itreePropsScript.sml" "nondiv_ltree_bind_lemma"
  (hol_choice_inhabitants := [σ])]
theorem holNondivLtreeBind {σ : Type} {width : Nat} [NeZero width] [Nonempty σ]
    (fs : HolFst σ) (t : HolPtree width) (k : PanItreePayload width → HolPtree width)
    (n : Nat) (r : PanItreePayload width) :
    holBind (holLtree (γ := PanItreePayload width) fs t)
        (fun a => holLtree (γ := PanItreePayload width) (fs.1, (holCompFfi fs t).2) (k a)) =
          (tau^[n]) (ret r) →
      ∃ (n' : Nat) (r' : PanItreePayload width),
        holLtree (γ := PanItreePayload width) fs t = (tau^[n']) (ret r') ∧
        ∃ (n'' : Nat),
          holLtree (γ := PanItreePayload width) (fs.1, (holCompFfi fs t).2) (k r') =
            (tau^[n'']) (ret r) ∧ n' + n'' = n := by
  intro h
  obtain ⟨r', n', n'', h1, h2, h3⟩ := holBindFunpowRet _ _ n r h
  exact ⟨n', r', h1, n'', h2, h3.symm⟩

/-- HOL `nondiv_ltree_bind_lemma'` (`pan_itreePropsScript.sml:202-217`): the
    same with the continuation state named explicitly. -/
@[hol "cakeml/pancake/semantics/pan_itreePropsScript.sml" "nondiv_ltree_bind_lemma'"
  (hol_choice_inhabitants := [σ])]
theorem holNondivLtreeBindAlt {σ : Type} {width : Nat} [NeZero width] [Nonempty σ]
    (fs : HolFst σ) (t : HolPtree width) (fs' : HolFst σ)
    (k : PanItreePayload width → HolPtree width) (n : Nat)
    (r : PanItreePayload width) :
    (h : holBind (holLtree (γ := PanItreePayload width) fs t)
        (fun a => holLtree (γ := PanItreePayload width) fs' (k a)) = (tau^[n]) (ret r) ∧
      fs' = (fs.1, (holCompFfi fs t).2)) →
        ∃ (n' : Nat) (r' : PanItreePayload width),
          holLtree (γ := PanItreePayload width) fs t = (tau^[n']) (ret r') ∧
          ∃ (n'' : Nat),
            holLtree (γ := PanItreePayload width) (fs.1, (holCompFfi fs t).2) (k r') =
              (tau^[n'']) (ret r) ∧ n' + n'' = n := by
  intro h
  obtain ⟨hbind, hfs⟩ := h
  subst hfs
  exact holNondivLtreeBind fs t k n r hbind

end Flapjack
