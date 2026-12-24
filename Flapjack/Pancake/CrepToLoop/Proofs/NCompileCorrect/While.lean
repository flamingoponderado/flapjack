module

public import Flapjack.Pancake.CrepToLoop.Proofs.NcompileCorrect
public import Flapjack.Pancake.CrepToLoop.Proofs.NCompileCorrect.NoContinue

@[expose] public section

/-!
# crep_to_loop `ncompile_correct`, case `While`

`Resume ncompile_correct[While]` (`crep_to_loopProofScript.sml:2717-3130`) over the
exact carriers, using the shared statement helpers of
`Flapjack.Pancake.CrepToLoop.Proofs.NcompileCorrect`.  The private helpers below
unfold one step of loopSem's `Loop` clause and the compiled While body.
-/

namespace Flapjack

open Pancake.CrepToLoop.Proofs.NCompileCorrect

/-! Owning carriers of the finite maps the statement traverses; same-module
witnesses for the `fmap_as_finite_support_relation` qualifier. -/
namespace CrepToLoopNcompileCorrectWhileWitnesses

theorem holFmapAsFiniteSupportRelationWitness_CrepToLoopContextExact
    (context : CrepToLoopContextExact) :
    CrepToLoopContextExact.ofBroad (CrepToLoopContextExact.toBroad context) = context :=
  CrepToLoopContextExact.holFmapAsFiniteSupportWitness context

theorem holFmapAsFiniteSupportRelationWitness_CrepSemHOLState
    {width : Nat} [NeZero width] {σ : Type}
    (state : CrepSemHOLState width σ) :
    CrepSemBroadState.ofBroad state.toBroad state.toBroad_finiteSupport = state :=
  CrepSemBroadState.ofBroad_toBroad state

theorem holFmapAsFiniteSupportRelationWitness_LoopSemStateFiniteExact
    {width : Nat} [NeZero width] {F : Type} :
    (∀ (state : LoopSemStateBroad width F) (h : state.FiniteSupport),
        (LoopSemStateBroad.ofBroad state h).toBroad = state) ∧
    (∀ state : LoopSemStateFiniteExact width F,
        LoopSemStateBroad.ofBroad state.toBroad state.toBroad_finiteSupport = state) :=
  LoopSemStateFiniteExact.LoopEvaluateFiniteSupport.holFmapAsFiniteSupportWitness

end CrepToLoopNcompileCorrectWhileWitnesses

section LoopStep
/-! Flapjack helpers (no HOL declaration): one unfolding of loopSem's `Loop`
clause (`evaluate_def`, `loopSemScript.sml`) by the outcome of the entry
`cut_res` and of the body, as HOL's While case uses `Once evaluate_def`. -/

variable {width : Nat} [NeZero width] {F : Type}

private theorem loop_step_cut_some {L L' : NumSet} {B : HolLoopProg width}
    {X Y : LoopSemStateFiniteExact width F} {r : LoopSemStateFiniteExact.LoopResultExact width}
    (hc : LoopSemStateFiniteExact.cutRes L (none, X) = (some r, Y)) :
    LoopSemStateFiniteExact.evaluate (.loop L B L') X = (some r, Y) := by
  rw [LoopSemStateFiniteExact.evaluate]
  split
  next X1' h => rw [hc] at h; simp at h
  next h => exact hc

private theorem loop_step_continue {L L' : NumSet} {B : HolLoopProg width}
    {X X1 s2 : LoopSemStateFiniteExact width F}
    (hc : LoopSemStateFiniteExact.cutRes L (none, X) = (none, X1))
    (hb : LoopSemStateFiniteExact.evaluate B X1 = (some (.continue 0), s2)) :
    LoopSemStateFiniteExact.evaluate (.loop L B L') X = LoopSemStateFiniteExact.evaluate (.loop L B L') s2 := by
  rw [LoopSemStateFiniteExact.evaluate]
  split
  next X1' h =>
    rw [hc] at h
    simp only [Prod.mk.injEq, true_and] at h
    subst h
    split <;> rename_i h2 <;> rw [LoopSemStateFiniteExact.fix_clock_evaluate, hb] at h2 <;>
      simp_all [LoopSemStateFiniteExact.exitLoop]
  next h => exact absurd hc (h X1)

private theorem loop_step_break {L L' : NumSet} {B : HolLoopProg width}
    {X X1 s2 : LoopSemStateFiniteExact width F}
    (hc : LoopSemStateFiniteExact.cutRes L (none, X) = (none, X1))
    (hb : LoopSemStateFiniteExact.evaluate B X1 = (some (.break 0), s2)) :
    LoopSemStateFiniteExact.evaluate (.loop L B L') X = LoopSemStateFiniteExact.cutRes L' (none, s2) := by
  rw [LoopSemStateFiniteExact.evaluate]
  split
  next X1' h =>
    rw [hc] at h
    simp only [Prod.mk.injEq, true_and] at h
    subst h
    split <;> rename_i h2 <;> rw [LoopSemStateFiniteExact.fix_clock_evaluate, hb] at h2 <;>
      simp_all [LoopSemStateFiniteExact.exitLoop]
  next h => exact absurd hc (h X1)

private theorem loop_step_exit {L L' : NumSet} {B : HolLoopProg width}
    {X X1 s2 : LoopSemStateFiniteExact width F} {r : LoopSemStateFiniteExact.LoopResultExact width}
    (hr0 : r ≠ .continue 0) (hr1 : r ≠ .break 0)
    (hc : LoopSemStateFiniteExact.cutRes L (none, X) = (none, X1))
    (hb : LoopSemStateFiniteExact.evaluate B X1 = (some r, s2)) :
    LoopSemStateFiniteExact.evaluate (.loop L B L') X = (LoopSemStateFiniteExact.exitLoop (some r), s2) := by
  rw [LoopSemStateFiniteExact.evaluate]
  split
  next X1' h =>
    rw [hc] at h
    simp only [Prod.mk.injEq, true_and] at h
    subst h
    split <;> rename_i h2 <;> rw [LoopSemStateFiniteExact.fix_clock_evaluate, hb] at h2 <;>
      simp_all [LoopSemStateFiniteExact.exitLoop]
  next h => exact absurd hc (h X1)

end LoopStep

section WhileHelpers
/-! Flapjack helpers (no HOL declaration) for HOL's While case: the
`locals_rel_def` / `domain_inter` / `lookup_inter` / `lookup_insert` steps, one
unfolding of the compiled loop body, and `exit_loop` against the result map. -/

variable {width : Nat} [NeZero width] {F : Type}

private theorem seq_continue_none {cC : HolLoopProg width}
    {S s' : LoopSemStateFiniteExact width F}
    (h : LoopSemStateFiniteExact.evaluate cC S = (none, s')) :
    LoopSemStateFiniteExact.evaluate (.seq cC (.continue 0)) S = (some (.continue 0), s') := by
  rw [LoopSemStateFiniteExact.evaluate_seq, h]
  simp only [LoopSemStateFiniteExact.evaluate]

private theorem seq_continue_some {cC : HolLoopProg width}
    {S s' : LoopSemStateFiniteExact width F} {x : LoopSemStateFiniteExact.LoopResultExact width}
    (h : LoopSemStateFiniteExact.evaluate cC S = (some x, s')) :
    LoopSemStateFiniteExact.evaluate (.seq cC (.continue 0)) S = (some x, s') := by
  rw [LoopSemStateFiniteExact.evaluate_seq, h]

private theorem resultToLoop_exitLoop (r : CrepResultHOLExact width)
    (h0 : r ≠ .continue 0) (h1 : r ≠ .break 0) :
    LoopSemStateFiniteExact.exitLoop (resultToLoop (some r)) =
      resultToLoop (exitLoopCrepResult (some r)) := by
  cases r with
  | «continue» n => cases n with
    | zero => exact absurd rfl h0
    | succ n => rfl
  | «break» n => cases n with
    | zero => exact absurd rfl h1
    | succ n => rfl
  | _ => rfl

private theorem localsResultRel_exitLoop (ctxt : CrepToLoopContextExact) (l : NumSet)
    (s : CrepSemHOLState width F) (tt : LoopSemStateFiniteExact width F)
    (r : CrepResultHOLExact width) (h : localsResultRel ctxt l (some r) s tt) :
    localsResultRel ctxt l (exitLoopCrepResult (some r)) s tt := by
  cases r <;> exact h

end WhileHelpers

/-- `ncompile_correct`, case `While e c` (`crep_to_loopProofScript.sml:110-134`
    statement; `Resume ncompile_correct[While]` at 2717-3130), with exactly
    `evaluate_ind`'s three While hypotheses: `P (While e c, s1)` after a body run
    ending in `SOME (Continue 0)` or `NONE`, and `P (c, dec_clock s)`, each under
    `eval s e = SOME (Word w) ∧ w ≠ 0w ∧ s.clock ≠ 0`.

    **Deviation from HOL4**: the extra premise `crepNoContinue c = false` selects
    HOL's loop shape; a body without `continue` is compiled to the rotated loop,
    proved in `crepToLoop_while_rot_loop` and `crepToLoop_while_rot` below. -/
@[hol "cakeml/pancake/proofs/crep_to_loopProofScript.sml" "ncompile_correct"
  (fmap_as_finite_support_relation := [CrepToLoopContextExact.vars,
    CrepToLoopContextExact.funcs, CrepSemHOLState.locals, CrepSemHOLState.globals,
    CrepSemHOLState.code, LoopSemStateFiniteExact.globals])
  (words_as_type_indexed_bitvec)]
theorem crepToLoop_ncompile_correct_while {width : Nat} [NeZero width] {σ : Type} :
    ∀ (e : CrepExpHOL width) (c : CrepProgHOL width) (v1 : CrepSemHOLState width σ),
      (∀ (w : BitVec width) (res : Option (CrepResultHOLExact width))
          (s1 : CrepSemHOLState width σ),
        evalCrepSemHOLExp v1 e = some (.word w) ∧ w ≠ 0 ∧ v1.clock ≠ 0 ∧
          evalCrepSemHOLProgExact (decClockCrepSemHOL v1) c = (res, s1) ∧
          res = some (.continue 0) →
        PropertyAt (.while e c) s1) →
      (∀ (w : BitVec width) (res : Option (CrepResultHOLExact width))
          (s1 : CrepSemHOLState width σ),
        evalCrepSemHOLExp v1 e = some (.word w) ∧ w ≠ 0 ∧ v1.clock ≠ 0 ∧
          evalCrepSemHOLProgExact (decClockCrepSemHOL v1) c = (res, s1) ∧ res = none →
        PropertyAt (.while e c) s1) →
      (∀ (w : BitVec width),
        evalCrepSemHOLExp v1 e = some (.word w) ∧ w ≠ 0 ∧ v1.clock ≠ 0 →
        PropertyAt c (decClockCrepSemHOL v1)) →
    ∀ (res : Option (CrepResultHOLExact width)) (s1 : CrepSemHOLState width σ)
      (t : LoopSemStateFiniteExact width σ) (ctxt : CrepToLoopContextExact) (l : NumSet),
      crepNoContinue c = false ∧
      evalCrepSemHOLProgExact v1 (.while e c) = (res, s1) ∧ res ≠ some .error ∧
        crepToLoopStateRelExact v1 t ∧
        crepToLoopMemRelHOLExact v1.memory t.memory v1.memaddrs ∧
        crepToLoopGlobalsRelHOLExact v1.globals t.globals ∧
        crepToLoopCodeRelExact ctxt v1.code t.code ∧
        crepToLoopLocalsRelExact ctxt l v1.locals t.locals →
      ∃ (ck : Nat) (res1 : Option (LoopSemStateFiniteExact.LoopResultExact width))
        (t1 : LoopSemStateFiniteExact width σ),
        LoopSemStateFiniteExact.evaluate (compileHOLExact ctxt l (.while e c))
            { t with clock := t.clock + ck } = (res1, t1) ∧
        crepToLoopStateRelExact s1 t1 ∧
        crepToLoopMemRelHOLExact s1.memory t1.memory s1.memaddrs ∧
        crepToLoopGlobalsRelHOLExact s1.globals t1.globals ∧
        crepToLoopCodeRelExact ctxt s1.code t1.code ∧
        res1 = resultToLoop res ∧
        localsResultRel ctxt l res s1 t1 := by
  intro e c v1 ihc ihn ihb res s1 t ctxt l ⟨hnc, he, hne, hs, hm, hg, hc, hl⟩
  rw [evalCrepSemHOLProgExact_eq_evaluate_def] at he
  simp only at he
  cases hev : evalCrepSemHOLExp v1 e with
  | none =>
    simp only [hev, Prod.mk.injEq] at he
    exact absurd he.1.symm hne
  | some x =>
  cases x with
  | word w =>
  simp only [hev] at he
  let B : HolLoopProg width := condBranchHOLExact ctxt l e
    (.seq (compileHOLExact ctxt l c) (.continue 0)) (.break 0)
  have hcomp : compileHOLExact ctxt l (.while e c) = .loop l B l := by
    rw [compileHOLExact]
    simp only [hnc, Bool.false_eq_true, if_false, B]
  rw [hcomp]
  have hsub : LoopSemStateFiniteExact.sptSubsetLive l t.locals := hl.2.2.1
  by_cases hw : w = 0
  · -- False case
    subst hw
    simp only [ne_eq, not_true_eq_false, ite_false, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨ck, n, st, h1s, h1m, h1g, h1c, h1l, hbr⟩ :=
      condBranch_eval ctxt l v1 e 0 { t with locals := sptInter t.locals l }
        (.seq (compileHOLExact ctxt l c) (.continue 0)) (.break 0)
        hev hs hm hg hc (locals_rel_inter ctxt l v1.locals t.locals hl)
    have hentry : LoopSemStateFiniteExact.cutRes l (none, { t with clock := t.clock + (ck + 2) }) =
        (none, { t with locals := sptInter t.locals l, clock := t.clock + (ck + 1) }) := by
      rw [LoopSemStateFiniteExact.cutRes]
      simp only
      rw [LoopSemStateFiniteExact.cutState_of_subset l { t with clock := t.clock + (ck + 2) } hsub]
      simp only [LoopSemStateFiniteExact.decClock, show ¬ t.clock + (ck + 2) = 0 by omega, ite_false]
      simp only [Prod.mk.injEq, true_and]
      congr 1
    have hbody : LoopSemStateFiniteExact.evaluate B
        { t with locals := sptInter t.locals l, clock := t.clock + (ck + 1) } =
        (some (.break 0), { st with clock := st.clock + 1 }) := by
      have hb1 : LoopSemStateFiniteExact.evaluate B
          { t with locals := sptInter t.locals l, clock := t.clock + (ck + 1) } =
          cutResN l n (LoopSemStateFiniteExact.evaluate
            (if (0 : BitVec width) ≠ 0 then
              (.seq (compileHOLExact ctxt l c) (.continue 0) : HolLoopProg width)
             else .break 0) { st with clock := st.clock + 1 }) := hbr 1
      rw [if_neg (fun h => h rfl)] at hb1
      simp only [LoopSemStateFiniteExact.evaluate] at hb1
      rw [cutResN_some] at hb1
      exact hb1
    have hloop := loop_step_break (L' := l) hentry hbody
    have hS : LoopSemStateFiniteExact.sptSubsetLive l
        ({ st with clock := st.clock + 1 } : LoopSemStateFiniteExact width σ).locals :=
      h1l.2.2.1
    have hexit : LoopSemStateFiniteExact.cutRes l (none, { st with clock := st.clock + 1 }) =
        (none, { st with locals := sptInter st.locals l }) := by
      rw [LoopSemStateFiniteExact.cutRes]
      simp only
      rw [LoopSemStateFiniteExact.cutState_of_subset l _ hS]
      simp [LoopSemStateFiniteExact.decClock]
    refine ⟨ck + 2, none, _, hloop.trans hexit, h1s, h1m, h1g, h1c, rfl, ?_⟩
    exact locals_rel_inter ctxt l v1.locals _ h1l
  · simp only [ne_eq, hw, not_false_eq_true, ite_true] at he
    by_cases hz : v1.clock = 0
    · -- Timeout case
      simp only [hz, ite_true, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have ht0 : t.clock = 0 := hs.2.2.1 ▸ hz
      have hcut : LoopSemStateFiniteExact.cutRes l (none, { t with clock := t.clock + 0 }) =
          (some .timeOut, { t with clock := t.clock + 0, locals := .ln }) := by
        rw [LoopSemStateFiniteExact.cutRes]
        simp only
        rw [LoopSemStateFiniteExact.cutState_of_subset l { t with clock := t.clock + 0 } hsub]
        simp [ht0]
      exact ⟨0, some .timeOut, _, loop_step_cut_some hcut, hs, hm, hg, hc, rfl, trivial⟩
    · simp only [hz, ite_false] at he
      rcases hbodyS : evalCrepSemHOLProgExact (decClockCrepSemHOL v1) c with ⟨res', s1'⟩
      simp only [hbodyS] at he
      obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := hs
      have htz : t.clock ≠ 0 := hs3 ▸ hz
      have hev' : evalCrepSemHOLExp (decClockCrepSemHOL v1) e = some (.word w) := by
        simp only [decClockCrepSemHOL, evalCrepSemHOLExp_upd_clock_eq, hev]
      have hsD : crepToLoopStateRelExact (decClockCrepSemHOL v1)
          { t with locals := sptInter t.locals l, clock := t.clock - 1 } :=
        ⟨hs1, hs2, by simp [decClockCrepSemHOL, hs3], hs4, hs5, hs6, hs7⟩
      obtain ⟨ck, n, st, h1s, h1m, h1g, h1c, h1l, hbr⟩ :=
        condBranch_eval ctxt l (decClockCrepSemHOL v1) e w
          { t with locals := sptInter t.locals l, clock := t.clock - 1 }
          (.seq (compileHOLExact ctxt l c) (.continue 0)) (.break 0)
          hev' hsD hm hg hc (locals_rel_inter ctxt l v1.locals t.locals hl)
      have hne' : res' ≠ some .error := by
        rintro rfl
        simp only [exitLoopCrepResult, Prod.mk.injEq] at he
        exact hne he.1.symm
      obtain ⟨ck', res1', t1, h2, h2s, h2m, h2g, h2c, h2r, h2l⟩ :=
        ihb w ⟨hev, hw, hz⟩ res' s1' st ctxt l hbodyS hne' h1s h1m h1g h1c h1l
      -- the loop entry, condition and body run from any clock extension
      have hentryK : ∀ k, LoopSemStateFiniteExact.cutRes l
          (none, { t with clock := t.clock + (ck + k) }) =
          (none, { t with locals := sptInter t.locals l, clock := t.clock - 1 + (ck + k) }) := by
        intro k
        rw [LoopSemStateFiniteExact.cutRes]
        simp only
        rw [LoopSemStateFiniteExact.cutState_of_subset l { t with clock := t.clock + (ck + k) } hsub]
        simp only [LoopSemStateFiniteExact.decClock, show ¬ t.clock + (ck + k) = 0 by omega, ite_false]
        simp only [Prod.mk.injEq, true_and]
        congr 1
        omega
      have hbodyK : ∀ k, LoopSemStateFiniteExact.evaluate B
          { t with locals := sptInter t.locals l, clock := t.clock - 1 + (ck + k) } =
          cutResN l n
            (LoopSemStateFiniteExact.evaluate (.seq (compileHOLExact ctxt l c) (.continue 0))
              { st with clock := st.clock + k }) := by
        intro k
        have hbk : LoopSemStateFiniteExact.evaluate B
            { t with locals := sptInter t.locals l, clock := t.clock - 1 + (ck + k) } =
            cutResN l n (LoopSemStateFiniteExact.evaluate
              (if w ≠ 0 then
                (.seq (compileHOLExact ctxt l c) (.continue 0) : HolLoopProg width)
               else .break 0) { st with clock := st.clock + k }) := hbr k
        rw [if_pos hw] at hbk
        exact hbk
      have h2' : LoopSemStateFiniteExact.evaluate (compileHOLExact ctxt l c)
          { st with clock := st.clock + ck' } =
            (res1', t1) := h2
      cases res' with
      | none =>
        have hr1 : res1' = none := by simpa [resultToLoop] using h2r
        subst hr1
        obtain ⟨ck'', res1, t2, h3, h3s, h3m, h3g, h3c, h3r, h3l⟩ :=
          ihn w none s1' ⟨hev, hw, hz, hbodyS, rfl⟩ res s1 t1 ctxt l
            he hne h2s h2m h2g h2c h2l
        rw [hcomp] at h3
        have h2k : LoopSemStateFiniteExact.evaluate (compileHOLExact ctxt l c)
            { st with clock := st.clock + (ck' + ck'') } =
              (none, { t1 with clock := t1.clock + ck'' }) := by
          have := LoopSemStateFiniteExact.evaluate_add_clock_eq _ _ _ _ ck'' h2' (by simp)
          simpa [Nat.add_assoc] using this
        have hb : LoopSemStateFiniteExact.evaluate B
            { t with locals := sptInter t.locals l, clock := t.clock - 1 + (ck + (ck' + ck'')) } =
            (some (.continue 0), { t1 with clock := t1.clock + ck'' }) := by
          rw [hbodyK, seq_continue_none h2k, cutResN_some]
        exact ⟨ck + (ck' + ck''), res1, t2, (loop_step_continue (hentryK _) hb).trans h3,
          h3s, h3m, h3g, h3c, h3r, h3l⟩
      | some r =>
        by_cases hr0 : r = .continue 0
        · subst hr0
          simp only at he
          have hr1 : res1' = some (.continue 0) := by simpa [resultToLoop] using h2r
          subst hr1
          obtain ⟨ck'', res1, t2, h3, h3s, h3m, h3g, h3c, h3r, h3l⟩ :=
            ihc w (some (.continue 0)) s1' ⟨hev, hw, hz, hbodyS, rfl⟩ res s1 t1 ctxt l
              he hne h2s h2m h2g h2c h2l
          rw [hcomp] at h3
          have h2k : LoopSemStateFiniteExact.evaluate (compileHOLExact ctxt l c)
              { st with
                  clock := st.clock + (ck' + ck'') } =
                (some (.continue 0), { t1 with clock := t1.clock + ck'' }) := by
            have := LoopSemStateFiniteExact.evaluate_add_clock_eq _ _ _ _ ck'' h2' (by simp)
            simpa [Nat.add_assoc] using this
          have hb : LoopSemStateFiniteExact.evaluate B
              { t with locals := sptInter t.locals l, clock := t.clock - 1 + (ck + (ck' + ck'')) } =
              (some (.continue 0), { t1 with clock := t1.clock + ck'' }) := by
            rw [hbodyK, seq_continue_some h2k, cutResN_some]
          exact ⟨ck + (ck' + ck''), res1, t2, (loop_step_continue (hentryK _) hb).trans h3,
            h3s, h3m, h3g, h3c, h3r, h3l⟩
        by_cases hr1 : r = .break 0
        · subst hr1
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          have hr : res1' = some (.break 0) := by simpa [resultToLoop] using h2r
          subst hr
          have h2l' : crepToLoopLocalsRelExact ctxt l s1'.locals t1.locals := h2l
          have h2k : LoopSemStateFiniteExact.evaluate (compileHOLExact ctxt l c)
              { st with clock := st.clock + (ck' + 1) } =
                (some (.break 0), { t1 with clock := t1.clock + 1 }) := by
            have := LoopSemStateFiniteExact.evaluate_add_clock_eq _ _ _ _ 1 h2' (by simp)
            simpa [Nat.add_assoc] using this
          have hb : LoopSemStateFiniteExact.evaluate B
              { t with locals := sptInter t.locals l, clock := t.clock - 1 + (ck + (ck' + 1)) } =
              (some (.break 0), { t1 with clock := t1.clock + 1 }) := by
            rw [hbodyK, seq_continue_some h2k, cutResN_some]
          have hsub1 : LoopSemStateFiniteExact.sptSubsetLive l t1.locals := h2l'.2.2.1
          have hexit : LoopSemStateFiniteExact.cutRes l (none, { t1 with clock := t1.clock + 1 }) =
              (none, { t1 with locals := sptInter t1.locals l }) := by
            rw [LoopSemStateFiniteExact.cutRes]
            simp only
            rw [LoopSemStateFiniteExact.cutState_of_subset l { t1 with clock := t1.clock + 1 } hsub1]
            simp [LoopSemStateFiniteExact.decClock]
          exact ⟨ck + (ck' + 1), none, _, (loop_step_break (hentryK _) hb).trans hexit,
            h2s, h2m, h2g, h2c, rfl, locals_rel_inter ctxt l s1'.locals t1.locals h2l'⟩
        · have he' : (exitLoopCrepResult (some r), s1') = (res, s1) := by
            cases r with
            | «continue» n => cases n with
              | zero => exact absurd rfl hr0
              | succ n => exact he
            | «break» n => cases n with
              | zero => exact absurd rfl hr1
              | succ n => exact he
            | _ => exact he
          simp only [Prod.mk.injEq] at he'
          obtain ⟨rfl, rfl⟩ := he'
          obtain ⟨x, hx⟩ : ∃ x, res1' = some x := by
            cases r <;> simp only [resultToLoop] at h2r <;> exact ⟨_, h2r⟩
          subst hx
          have hx0 : x ≠ .continue 0 := by
            intro h; subst h; cases r <;> simp_all [resultToLoop]
          have hx1 : x ≠ .break 0 := by
            intro h; subst h; cases r <;> simp_all [resultToLoop]
          have hb : LoopSemStateFiniteExact.evaluate B
              { t with locals := sptInter t.locals l, clock := t.clock - 1 + (ck + ck') } =
              (some x, t1) := by
            rw [hbodyK, seq_continue_some h2', cutResN_some]
          refine ⟨ck + ck', _, _, loop_step_exit (L' := l) hx0 hx1 (hentryK _) hb, h2s, h2m, h2g,
            h2c, ?_, localsResultRel_exitLoop ctxt l _ _ r h2l⟩
          rw [h2r]
          exact resultToLoop_exitLoop r hr0 hr1

section Rotated
/-! Flapjack-only (no HOL declaration): the rotated loop of a `While` whose body has
no `continue`. `WhileLoopAt` is the property of the loop alone, entered when the
condition holds; the induction of `ncompile_correct` carries it beside `PropertyAt`. -/

open Pancake.CrepToLoop.Proofs.NCompileCorrect

variable {width : Nat} [NeZero width] {σ : Type}

private theorem seq_none {cC X : HolLoopProg width}
    {S s' : LoopSemStateFiniteExact width σ}
    (h : LoopSemStateFiniteExact.evaluate cC S = (none, s')) :
    LoopSemStateFiniteExact.evaluate (.seq cC X) S = LoopSemStateFiniteExact.evaluate X s' := by
  rw [LoopSemStateFiniteExact.evaluate_seq, h]

private theorem seq_some {cC X : HolLoopProg width}
    {S s' : LoopSemStateFiniteExact width σ} {x : LoopSemStateFiniteExact.LoopResultExact width}
    (h : LoopSemStateFiniteExact.evaluate cC S = (some x, s')) :
    LoopSemStateFiniteExact.evaluate (.seq cC X) S = (some x, s') := by
  rw [LoopSemStateFiniteExact.evaluate_seq, h]

/-- The rotated loop is correct from a source state in which the condition holds. -/
def WhileLoopAt (e : CrepExpHOL width) (c : CrepProgHOL width)
    (v1 : CrepSemHOLState width σ) : Prop :=
  ∀ (w : BitVec width) (res : Option (CrepResultHOLExact width))
    (s1 : CrepSemHOLState width σ) (t : LoopSemStateFiniteExact width σ)
    (ctxt : CrepToLoopContextExact) (l : NumSet),
    evalCrepSemHOLExp v1 e = some (.word w) → w ≠ 0 →
    evalCrepSemHOLProgExact v1 (.while e c) = (res, s1) → res ≠ some .error →
    crepToLoopStateRelExact v1 t →
    crepToLoopMemRelHOLExact v1.memory t.memory v1.memaddrs →
    crepToLoopGlobalsRelHOLExact v1.globals t.globals →
    crepToLoopCodeRelExact ctxt v1.code t.code →
    crepToLoopLocalsRelExact ctxt l v1.locals t.locals →
    ∃ (ck : Nat) (res1 : Option (LoopSemStateFiniteExact.LoopResultExact width))
      (t1 : LoopSemStateFiniteExact width σ),
      LoopSemStateFiniteExact.evaluate
          (rotLoopHOLExact ctxt l e (compileHOLExact ctxt l c))
          { t with clock := t.clock + ck } = (res1, t1) ∧
      crepToLoopStateRelExact s1 t1 ∧
      crepToLoopMemRelHOLExact s1.memory t1.memory s1.memaddrs ∧
      crepToLoopGlobalsRelHOLExact s1.globals t1.globals ∧
      crepToLoopCodeRelExact ctxt s1.code t1.code ∧
      res1 = resultToLoop res ∧
      localsResultRel ctxt l res s1 t1

/-- The second component of the induction property: `WhileLoopAt` at a `While`
without `continue`, nothing elsewhere. -/
def WhileLoopOf : CrepProgHOL width → CrepSemHOLState width σ → Prop
  | .while e c, s => crepNoContinue c = true → WhileLoopAt e c s
  | _, _ => True

/-- One turn of the rotated loop: the body, then the test, then the loop again. -/
theorem crepToLoop_while_rot_loop (e : CrepExpHOL width) (c : CrepProgHOL width)
    (v1 : CrepSemHOLState width σ) (hnc : crepNoContinue c = true)
    (ihn : ∀ (w : BitVec width) (s1 : CrepSemHOLState width σ),
      evalCrepSemHOLExp v1 e = some (.word w) → w ≠ 0 → v1.clock ≠ 0 →
      evalCrepSemHOLProgExact (decClockCrepSemHOL v1) c = (none, s1) → WhileLoopAt e c s1)
    (ihb : ∀ (w : BitVec width),
      evalCrepSemHOLExp v1 e = some (.word w) ∧ w ≠ 0 ∧ v1.clock ≠ 0 →
      PropertyAt c (decClockCrepSemHOL v1)) :
    WhileLoopAt e c v1 := by
  intro w res s1 t ctxt l hev hw he hne hs hm hg hc hl
  rw [evalCrepSemHOLProgExact_eq_evaluate_def] at he
  simp only [hev, ne_eq, hw, not_false_eq_true, ite_true] at he
  let Cnd : HolLoopProg width := condBranchHOLExact ctxt l e (.continue 0) (.break 0)
  let B : HolLoopProg width := .seq (compileHOLExact ctxt l c) Cnd
  have hcomp : rotLoopHOLExact ctxt l e (compileHOLExact ctxt l c) = .loop l B l := rfl
  rw [hcomp]
  have hsub : LoopSemStateFiniteExact.sptSubsetLive l t.locals := hl.2.2.1
  by_cases hz : v1.clock = 0
  · simp only [hz, ite_true, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have ht0 : t.clock = 0 := hs.2.2.1 ▸ hz
    have hcut : LoopSemStateFiniteExact.cutRes l (none, { t with clock := t.clock + 0 }) =
        (some .timeOut, { t with clock := t.clock + 0, locals := .ln }) := by
      rw [LoopSemStateFiniteExact.cutRes]
      simp only
      rw [LoopSemStateFiniteExact.cutState_of_subset l { t with clock := t.clock + 0 } hsub]
      simp [ht0]
    exact ⟨0, some .timeOut, _, loop_step_cut_some hcut, hs, hm, hg, hc, rfl, trivial⟩
  · simp only [hz, ite_false] at he
    rcases hbodyS : evalCrepSemHOLProgExact (decClockCrepSemHOL v1) c with ⟨res', s1'⟩
    simp only [hbodyS] at he
    obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := hs
    have htz : t.clock ≠ 0 := hs3 ▸ hz
    have hsD : crepToLoopStateRelExact (decClockCrepSemHOL v1)
        { t with locals := sptInter t.locals l, clock := t.clock - 1 } :=
      ⟨hs1, hs2, by simp [decClockCrepSemHOL, hs3], hs4, hs5, hs6, hs7⟩
    have hne' : res' ≠ some .error := by
      rintro rfl
      simp only [exitLoopCrepResult, Prod.mk.injEq] at he
      exact hne he.1.symm
    obtain ⟨ck', res1', t1, h2, h2s, h2m, h2g, h2c, h2r, h2l⟩ :=
      ihb w ⟨hev, hw, hz⟩ res' s1'
        { t with locals := sptInter t.locals l, clock := t.clock - 1 } ctxt l hbodyS hne'
        hsD hm hg hc (locals_rel_inter ctxt l v1.locals t.locals hl)
    have hentryK : ∀ K, LoopSemStateFiniteExact.cutRes l
        (none, { t with clock := t.clock + K }) =
        (none, { t with locals := sptInter t.locals l, clock := t.clock - 1 + K }) := by
      intro K
      rw [LoopSemStateFiniteExact.cutRes]
      simp only
      rw [LoopSemStateFiniteExact.cutState_of_subset l { t with clock := t.clock + K } hsub]
      simp only [LoopSemStateFiniteExact.decClock, show ¬ t.clock + K = 0 by omega, ite_false]
      simp only [Prod.mk.injEq, true_and]
      congr 1
      omega
    have h2' : LoopSemStateFiniteExact.evaluate (compileHOLExact ctxt l c)
        { t with locals := sptInter t.locals l, clock := t.clock - 1 + ck' } =
          (res1', t1) := h2
    cases res' with
    | none =>
      have hr1 : res1' = none := by simpa [resultToLoop] using h2r
      subst hr1
      have h2l' : crepToLoopLocalsRelExact ctxt l s1'.locals t1.locals := h2l
      have he2 : evalCrepSemHOLProgExact s1' (.while e c) = (res, s1) := he
      rw [evalCrepSemHOLProgExact_eq_evaluate_def] at he2
      simp only at he2
      cases hev2 : evalCrepSemHOLExp s1' e with
      | none =>
        simp only [hev2, Prod.mk.injEq] at he2
        exact absurd he2.1.symm hne
      | some x =>
      cases x with
      | word w2 =>
      obtain ⟨ck2, n2, st2, g1s, g1m, g1g, g1c, g1l, hbr⟩ :=
        condBranch_eval ctxt l s1' e w2 t1 (.continue 0) (.break 0)
          hev2 h2s h2m h2g h2c h2l'
      have hbodyK : ∀ k, LoopSemStateFiniteExact.evaluate B
          { t with locals := sptInter t.locals l, clock := t.clock - 1 + (ck' + (ck2 + k)) } =
          cutResN l n2 (LoopSemStateFiniteExact.evaluate
            (if w2 ≠ 0 then (.continue 0 : HolLoopProg width) else .break 0)
            { st2 with clock := st2.clock + k }) := by
        intro k
        have h2k : LoopSemStateFiniteExact.evaluate (compileHOLExact ctxt l c)
            { t with locals := sptInter t.locals l, clock := t.clock - 1 + (ck' + (ck2 + k)) } =
              (none, { t1 with clock := t1.clock + (ck2 + k) }) := by
          have := LoopSemStateFiniteExact.evaluate_add_clock_eq _ _ _ _ (ck2 + k) h2' (by simp)
          simpa [Nat.add_assoc] using this
        have hsq : LoopSemStateFiniteExact.evaluate B
            { t with locals := sptInter t.locals l, clock := t.clock - 1 + (ck' + (ck2 + k)) } =
            LoopSemStateFiniteExact.evaluate Cnd { t1 with clock := t1.clock + (ck2 + k) } :=
          seq_none h2k
        rw [hsq]
        exact hbr k
      by_cases hw2 : w2 = 0
      · subst hw2
        simp only [hev2, ne_eq, not_true_eq_false, ite_false, Prod.mk.injEq] at he2
        obtain ⟨rfl, rfl⟩ := he2
        have hb : LoopSemStateFiniteExact.evaluate B
            { t with locals := sptInter t.locals l, clock := t.clock - 1 + (ck' + (ck2 + 1)) } =
            (some (.break 0), { st2 with clock := st2.clock + 1 }) := by
          rw [hbodyK 1, if_neg (fun h => h rfl)]
          simp only [LoopSemStateFiniteExact.evaluate]
          rw [cutResN_some]
        have hS : LoopSemStateFiniteExact.sptSubsetLive l st2.locals := g1l.2.2.1
        have hexit : LoopSemStateFiniteExact.cutRes l
            (none, { st2 with clock := st2.clock + 1 }) =
            (none, { st2 with locals := sptInter st2.locals l }) := by
          rw [LoopSemStateFiniteExact.cutRes]
          simp only
          rw [LoopSemStateFiniteExact.cutState_of_subset l { st2 with clock := st2.clock + 1 } hS]
          simp [LoopSemStateFiniteExact.decClock]
        exact ⟨ck' + (ck2 + 1), none, _, (loop_step_break (hentryK _) hb).trans hexit,
          g1s, g1m, g1g, g1c, rfl, locals_rel_inter ctxt l _ st2.locals g1l⟩
      · obtain ⟨ck3, res1, t2, h3, h3s, h3m, h3g, h3c, h3r, h3l⟩ :=
          ihn w s1' hev hw hz hbodyS w2 res s1 st2 ctxt l hev2 hw2 he hne g1s g1m g1g g1c g1l
        rw [hcomp] at h3
        have hb : LoopSemStateFiniteExact.evaluate B
            { t with locals := sptInter t.locals l, clock := t.clock - 1 + (ck' + (ck2 + ck3)) } =
            (some (.continue 0), { st2 with clock := st2.clock + ck3 }) := by
          rw [hbodyK ck3, if_pos hw2]
          simp only [LoopSemStateFiniteExact.evaluate]
          rw [cutResN_some]
        exact ⟨ck' + (ck2 + ck3), res1, t2, (loop_step_continue (hentryK _) hb).trans h3,
          h3s, h3m, h3g, h3c, h3r, h3l⟩
    | some r =>
      have hr0 : r ≠ .continue 0 := by
        rintro rfl
        have := crepNoContinue_sound c (decClockCrepSemHOL v1) hnc 0
        rw [hbodyS] at this
        exact this rfl
      by_cases hr1 : r = .break 0
      · subst hr1
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have hr : res1' = some (.break 0) := by simpa [resultToLoop] using h2r
        subst hr
        have h2l' : crepToLoopLocalsRelExact ctxt l s1'.locals t1.locals := h2l
        have h2k : LoopSemStateFiniteExact.evaluate (compileHOLExact ctxt l c)
            { t with locals := sptInter t.locals l, clock := t.clock - 1 + (ck' + 1) } =
              (some (.break 0), { t1 with clock := t1.clock + 1 }) := by
          have := LoopSemStateFiniteExact.evaluate_add_clock_eq _ _ _ _ 1 h2' (by simp)
          simpa [Nat.add_assoc] using this
        have hb : LoopSemStateFiniteExact.evaluate B
            { t with locals := sptInter t.locals l, clock := t.clock - 1 + (ck' + 1) } =
            (some (.break 0), { t1 with clock := t1.clock + 1 }) := seq_some h2k
        have hsub1 : LoopSemStateFiniteExact.sptSubsetLive l t1.locals := h2l'.2.2.1
        have hexit : LoopSemStateFiniteExact.cutRes l (none, { t1 with clock := t1.clock + 1 }) =
            (none, { t1 with locals := sptInter t1.locals l }) := by
          rw [LoopSemStateFiniteExact.cutRes]
          simp only
          rw [LoopSemStateFiniteExact.cutState_of_subset l { t1 with clock := t1.clock + 1 } hsub1]
          simp [LoopSemStateFiniteExact.decClock]
        exact ⟨ck' + 1, none, _, (loop_step_break (hentryK _) hb).trans hexit,
          h2s, h2m, h2g, h2c, rfl, locals_rel_inter ctxt l s1'.locals t1.locals h2l'⟩
      · have he' : (exitLoopCrepResult (some r), s1') = (res, s1) := by
          cases r with
          | «continue» n => cases n with
            | zero => exact absurd rfl hr0
            | succ n => exact he
          | «break» n => cases n with
            | zero => exact absurd rfl hr1
            | succ n => exact he
          | _ => exact he
        simp only [Prod.mk.injEq] at he'
        obtain ⟨rfl, rfl⟩ := he'
        obtain ⟨x, hx⟩ : ∃ x, res1' = some x := by
          cases r <;> simp only [resultToLoop] at h2r <;> exact ⟨_, h2r⟩
        subst hx
        have hx0 : x ≠ .continue 0 := by
          intro h; subst h; cases r <;> simp_all [resultToLoop]
        have hx1 : x ≠ .break 0 := by
          intro h; subst h; cases r <;> simp_all [resultToLoop]
        have hb : LoopSemStateFiniteExact.evaluate B
            { t with locals := sptInter t.locals l, clock := t.clock - 1 + ck' } =
            (some x, t1) := seq_some h2'
        refine ⟨ck', _, _, loop_step_exit (L' := l) hx0 hx1 (hentryK _) hb, h2s, h2m, h2g,
          h2c, ?_, localsResultRel_exitLoop ctxt l _ _ r h2l⟩
        rw [h2r]
        exact resultToLoop_exitLoop r hr0 hr1

/-- `ncompile_correct` for a `While` without `continue`: the first test, then the
rotated loop or nothing. -/
theorem crepToLoop_while_rot (e : CrepExpHOL width) (c : CrepProgHOL width)
    (v1 : CrepSemHOLState width σ) (hnc : crepNoContinue c = true)
    (hL : WhileLoopAt e c v1) : PropertyAt (.while e c) v1 := by
  intro res s1 t ctxt l he hne hs hm hg hc hl
  have hcomp : compileHOLExact ctxt l (.while e c) =
      condBranchHOLExact ctxt l e
        (rotLoopHOLExact ctxt l e (compileHOLExact ctxt l c)) .skip := by
    rw [compileHOLExact]
    simp only [hnc, if_true]
  rw [hcomp]
  have he0 := he
  rw [evalCrepSemHOLProgExact_eq_evaluate_def] at he0
  simp only at he0
  cases hev : evalCrepSemHOLExp v1 e with
  | none =>
    simp only [hev, Prod.mk.injEq] at he0
    exact absurd he0.1.symm hne
  | some x =>
  cases x with
  | word w =>
  obtain ⟨ck, n, st, h1s, h1m, h1g, h1c, h1l, hbr⟩ :=
    condBranch_eval ctxt l v1 e w t
      (rotLoopHOLExact ctxt l e (compileHOLExact ctxt l c)) .skip hev hs hm hg hc hl
  by_cases hw : w = 0
  · subst hw
    simp only [hev, ne_eq, not_true_eq_false, ite_false, Prod.mk.injEq] at he0
    obtain ⟨rfl, rfl⟩ := he0
    refine ⟨ck + n, none, { st with locals := interN l n st.locals }, ?_, h1s, h1m, h1g, h1c,
      rfl, locals_rel_interN ctxt l v1.locals st.locals n h1l⟩
    rw [hbr n, if_neg (fun h => h rfl)]
    simp only [LoopSemStateFiniteExact.evaluate]
    exact cutResN_none ctxt l v1.locals st h1l n 0
  · obtain ⟨ck', res1, t1, h2, h2s, h2m, h2g, h2c, h2r, h2l⟩ :=
      hL w res s1 st ctxt l hev hw he hne h1s h1m h1g h1c h1l
    cases res with
    | none =>
      have hr1 : res1 = none := by simpa [resultToLoop] using h2r
      subst hr1
      have h2l' : crepToLoopLocalsRelExact ctxt l s1.locals t1.locals := h2l
      have h2k : LoopSemStateFiniteExact.evaluate
          (rotLoopHOLExact ctxt l e (compileHOLExact ctxt l c))
          { st with clock := st.clock + (ck' + n) } =
            (none, { t1 with clock := t1.clock + n }) := by
        have := LoopSemStateFiniteExact.evaluate_add_clock_eq _ _ _ _ n h2 (by simp)
        simpa [Nat.add_assoc] using this
      refine ⟨ck + (ck' + n), none, { t1 with locals := interN l n t1.locals }, ?_, h2s, h2m,
        h2g, h2c, rfl, locals_rel_interN ctxt l s1.locals t1.locals n h2l'⟩
      rw [hbr, if_pos hw, h2k]
      exact cutResN_none ctxt l s1.locals t1 h2l' n 0
    | some r =>
      obtain ⟨x, hx⟩ : ∃ x, res1 = some x := by
        cases r <;> simp only [resultToLoop] at h2r <;> exact ⟨_, h2r⟩
      refine ⟨ck + ck', res1, t1, ?_, h2s, h2m, h2g, h2c, h2r, h2l⟩
      rw [hbr, if_pos hw, h2, hx, cutResN_some]

end Rotated

end Flapjack
