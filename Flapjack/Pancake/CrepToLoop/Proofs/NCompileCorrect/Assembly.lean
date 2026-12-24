module

public import Flapjack.Pancake.CrepToLoop.Proofs.NCompileCorrect.Leaf
public import Flapjack.Pancake.CrepToLoop.Proofs.NCompileCorrect.Seq
public import Flapjack.Pancake.CrepToLoop.Proofs.NCompileCorrect.Primitive
public import Flapjack.Pancake.CrepToLoop.Proofs.NCompileCorrect.Store
public import Flapjack.Pancake.CrepToLoop.Proofs.NCompileCorrect.Store32
public import Flapjack.Pancake.CrepToLoop.Proofs.NCompileCorrect.StoreByte
public import Flapjack.Pancake.CrepToLoop.Proofs.NCompileCorrect.Dec
public import Flapjack.Pancake.CrepToLoop.Proofs.NCompileCorrect.While
public import Flapjack.Pancake.CrepToLoop.Proofs.NCompileCorrect.Call
public import Flapjack.Pancake.CrepToLoop.Proofs.NCompileCorrect.ShMem
public import Flapjack.Pancake.Semantics.CrepSem.EvaluateInd
public import Flapjack.Pancake.Proofs.LoopLive.Optimise

@[expose] public section

/-!
# crep_to_loop `ncompile_correct`: assembly of the `evaluate_ind` cases

HOL proves `ncompile_correct` (`crep_to_loopProofScript.sml:110-154`) by
`recInduct crepSemTheory.evaluate_ind` and resumes each case.  This module applies
the tagged Lean port `evalCrepSemHOLProgExact_induct` (`evaluate_ind`) to the case
pieces, all stated over the canonical `NCompileCorrect.PropertyAt`.
-/

namespace Flapjack

open Pancake.CrepToLoop.Proofs.NCompileCorrect

/-! Owning carriers of the finite maps the statements traverse; same-module
witnesses for the `fmap_as_finite_support_relation` qualifier. -/
namespace CrepToLoopNcompileCorrectAssemblyWitnesses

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

end CrepToLoopNcompileCorrectAssemblyWitnesses

/-- Flapjack helper (no HOL declaration): HOL `ncompile_correct`'s
    `recInduct crepSemTheory.evaluate_ind` assembly of all nineteen case pieces
    into the canonical `PropertyAt` form; the tagged `crepToLoop_ncompile_correct`
    below restates it with HOL's bundled premises. -/
theorem crepToLoopNcompileCorrectOf {width : Nat} [NeZero width] {σ : Type} :
    ∀ (v : CrepProgHOL width) (s : CrepSemHOLState width σ), PropertyAt v s := by
  intro v s
  refine (?_ : PropertyAt (v, s).1 (v, s).2 ∧ WhileLoopOf (v, s).1 (v, s).2).1
  apply evalCrepSemHOLProgExact_induct (P := fun x => PropertyAt x.1 x.2 ∧ WhileLoopOf x.1 x.2)
  all_goals try simp only [crepExactEvalExpClassical_eq] at *
  · intro s
    refine ⟨?_, True.intro⟩
    intro res s1 t ctxt l
    exact ncompileCorrectSkipCase s res s1 t ctxt l
  · intro v e prog s ih
    refine ⟨?_, True.intro⟩
    intro res s1 t ctxt l he hne hs hm hg hc hl
    exact crepToLoop_ncompile_correct_dec v e prog s (fun a b => (ih a b).1) res s1 t ctxt l
      ⟨he, hne, hs, hm, hg, hc, hl⟩
  · intro lhss pop rhss s
    refine ⟨?_, True.intro⟩
    intro res s1 t ctxt l
    exact crepToLoop_ncompile_correct_primitive lhss pop rhss s res s1 t ctxt l
  · intro v src s
    refine ⟨?_, True.intro⟩
    intro res s1 t ctxt l he hne hs hm hg hc hl
    exact crepToLoop_ncompile_correct_assign v src s res s1 t ctxt l ⟨he, hne, hs, hm, hg, hc, hl⟩
  · intro dst src s
    refine ⟨?_, True.intro⟩
    intro res s1 t ctxt l he hne hs hm hg hc hl
    exact crepToLoop_ncompile_correct_store dst src s res s1 t ctxt l ⟨he, hne, hs, hm, hg, hc, hl⟩
  · intro dst src s
    refine ⟨?_, True.intro⟩
    intro res s1 t ctxt l he hne hs hm hg hc hl
    exact crepToLoop_ncompile_correct_store32 dst src s res s1 t ctxt l
      ⟨he, hne, hs, hm, hg, hc, hl⟩
  · intro dst src s
    refine ⟨?_, True.intro⟩
    intro res s1 t ctxt l he hne hs hm hg hc hl
    exact crepToLoop_ncompile_correct_storeByte dst src s res s1 t ctxt l
      ⟨he, hne, hs, hm, hg, hc, hl⟩
  · intro dst src s
    refine ⟨?_, True.intro⟩
    intro res s1 t ctxt l he hne hs hm hg hc hl
    exact crepToLoop_ncompile_correct_storeGlob dst src s res s1 t ctxt l
      ⟨he, hne, hs, hm, hg, hc, hl⟩
  · intro op v ad s
    refine ⟨?_, True.intro⟩
    intro res s1 t ctxt l he hne hs hm hg hc hl
    exact crepToLoop_ncompile_correct_shMem op v ad s res s1 t ctxt l ⟨he, hne, hs, hm, hg, hc, hl⟩
  · intro c1 c2 s ih2 ih1
    refine ⟨?_, True.intro⟩
    intro res s1 t ctxt l
    exact crepToLoop_ncompile_correct_seq ctxt l c1 c2 s (fun a b h1 h2 => (ih2 a b h1 h2).1) ih1.1 t res s1
  · intro e c1 c2 s ih
    refine ⟨?_, True.intro⟩
    intro res s1 t ctxt l he hne hs hm hg hc hl
    exact crepToLoop_ncompile_correct_if e c1 c2 s (fun w hw => (ih _ w hw rfl).1) res s1 t ctxt l
      ⟨he, hne, hs, hm, hg, hc, hl⟩
  · intro n s
    refine ⟨?_, True.intro⟩
    intro res s1 t ctxt l
    exact ncompileCorrectBreakCase n s res s1 t ctxt l
  · intro n s
    refine ⟨?_, True.intro⟩
    intro res s1 t ctxt l
    exact ncompileCorrectContinueCase n s res s1 t ctxt l
  · intro e c s ih1 ih2 ih3
    by_cases hnc : crepNoContinue c = true
    · have hL : WhileLoopAt e c s :=
        crepToLoop_while_rot_loop e c s hnc
          (fun w s1' h1 h2 h3 h4 => (ih2 _ w none s1' h1 rfl h2 h3 h4.symm rfl).2 hnc)
          (fun w ⟨h1, h2, h3⟩ => (ih3 _ w h1 rfl h2 h3).1)
      exact ⟨crepToLoop_while_rot e c s hnc hL, fun _ => hL⟩
    · refine ⟨?_, fun h => absurd h hnc⟩
      intro res s1 t ctxt l he hne hs hm hg hc hl
      exact crepToLoop_ncompile_correct_while e c s
        (fun w r s1' ⟨h1, h2, h3, h4, h5⟩ =>
          (ih1 _ w r s1' _ 0 h1 rfl h2 h3 h4.symm h5 rfl rfl).1)
        (fun w r s1' ⟨h1, h2, h3, h4, h5⟩ => (ih2 _ w r s1' h1 rfl h2 h3 h4.symm h5).1)
        (fun w ⟨h1, h2, h3⟩ => (ih3 _ w h1 rfl h2 h3).1)
        res s1 t ctxt l ⟨by simpa using hnc, he, hne, hs, hm, hg, hc, hl⟩
  · intro es s
    refine ⟨?_, True.intro⟩
    intro res s1 t ctxt l he hne hs hm hg hc hl
    exact crepToLoop_ncompile_correct_return es s res s1 t ctxt l ⟨he, hne, hs, hm, hg, hc, hl⟩
  · intro eid s
    refine ⟨?_, True.intro⟩
    intro res s1 t ctxt l he hne hs hm hg hc hl
    exact crepToLoop_ncompile_correct_raise eid s res s1 t ctxt l ⟨he, hne, hs, hm, hg, hc, hl⟩
  · intro s
    refine ⟨?_, True.intro⟩
    intro res s1 t ctxt l
    exact ncompileCorrectTickCase s res s1 t ctxt l
  · intro caltyp fname argexps s ihh ihb
    refine ⟨?_, True.intro⟩
    intro res s1 t ctxt l he hne hs hm hg hc hl
    have hfun : crepExactEvalExpClassical s = evalCrepSemHOLExp s :=
      funext (crepExactEvalExpClassical_eq s)
    exact crepToLoop_ncompile_correct_call caltyp fname argexps s
      (fun args prog newlocals st eid rts p ⟨h1, h2, h3, h4, h5, h6⟩ =>
        (ihh args (prog, newlocals) prog newlocals _ _ st _ eid _ _ _ _ eid p
          (by rw [hfun]; exact h1) (by rw [← lookupCodeFinite_eq_HOLFinite]; exact h2) rfl
          (by subst h6; simpa using h3) h4 h5.symm rfl rfl rfl h6 rfl rfl rfl rfl).1)
      (fun args prog newlocals ⟨h1, h2, h3, h4⟩ =>
        (ihb args (prog, newlocals) prog newlocals (by rw [hfun]; exact h1)
          (by rw [← lookupCodeFinite_eq_HOLFinite]; exact h2) rfl
          (by cases caltyp with
              | none => simp
              | some x => obtain ⟨rts, y⟩ := x; simpa using h3) h4).1)
      res s1 t ctxt l ⟨he, hne, hs, hm, hg, hc, hl⟩
  · intro f p1 l1 p2 l2 s
    refine ⟨?_, True.intro⟩
    intro res s1 t ctxt l he hne hs hm hg hc hl
    exact crepToLoop_ncompile_correct_extCall f p1 l1 p2 l2 s res s1 t ctxt l
      ⟨he, hne, hs, hm, hg, hc, hl⟩

/-- Flapjack helper (no HOL declaration): HOL `ocompile_correct`
    (`crep_to_loopProofScript.sml:3720-3750`) from the `ncompile_correct` property
    for every program, by HOL's own proof (`ncompile_correct` then
    `loop_liveProofTheory.optimise_correct`, `ocompile_def`).  The tagged
    `ocompile_correct` instantiates `hn` with the tagged `ncompile_correct`. -/
theorem crepToLoopOcompileCorrectOf {width : Nat} [NeZero width] {σ : Type}
    (hn : ∀ (v : CrepProgHOL width) (s : CrepSemHOLState width σ), PropertyAt v s) :
    ∀ (p : CrepProgHOL width) (s : CrepSemHOLState width σ)
      (res : Option (CrepResultHOLExact width)) (s1 : CrepSemHOLState width σ)
      (t : LoopSemStateFiniteExact width σ) (ctxt : CrepToLoopContextExact) (l : NumSet),
      evalCrepSemHOLProgExact s p = (res, s1) ∧ crepToLoopStateRelExact s t ∧
        crepToLoopMemRelHOLExact s.memory t.memory s.memaddrs ∧
        crepToLoopGlobalsRelHOLExact s.globals t.globals ∧
        crepToLoopCodeRelExact ctxt s.code t.code ∧
        crepToLoopLocalsRelExact ctxt l s.locals t.locals ∧ res ≠ some .error ∧
        (∀ n, res ≠ some (.break n)) ∧ (∀ n, res ≠ some (.continue n)) ∧ res ≠ none →
      ∃ (ck : Nat) (res1 : Option (LoopSemStateFiniteExact.LoopResultExact width))
        (t1 : LoopSemStateFiniteExact width σ),
        LoopSemStateFiniteExact.evaluate (ocompileHOLExact ctxt l p)
            { t with clock := t.clock + ck } = (res1, t1) ∧
        crepToLoopStateRelExact s1 t1 ∧
        crepToLoopMemRelHOLExact s1.memory t1.memory s1.memaddrs ∧
        crepToLoopGlobalsRelHOLExact s1.globals t1.globals ∧
        crepToLoopCodeRelExact ctxt s1.code t1.code ∧
        (match res with
         | none => False
         | some .error => False
         | some .timeOut => res1 = some .timeOut
         | some (.break _) => False
         | some (.continue _) => False
         | some (.return v) => res1 = some (.result (v.map wlabWlocExact))
         | some (.exception eid) => res1 = some (.exception (.word eid))
         | some (.finalFfi f) => res1 = some (.finalFfi f)) := by
  intro p s res s1 t ctxt l ⟨he, hs, hm, hg, hc, hl, hne, hnb, hnc, hnn⟩
  obtain ⟨ck, res1, t1, h1, h1s, h1m, h1g, h1c, h1r, _⟩ :=
    hn p s res s1 t ctxt l he hne hs hm hg hc hl
  subst h1r
  have hopt := optimise_correct _ _ _ _ ⟨h1,
    by rcases res with _ | r
       · exact absurd rfl hnn
       · cases r <;> simp_all [resultToLoop],
    by intro n; rcases res with _ | r
       · exact absurd rfl hnn
       · cases r <;> simp_all [resultToLoop],
    by intro n; rcases res with _ | r
       · exact absurd rfl hnn
       · cases r <;> simp_all [resultToLoop],
    by rcases res with _ | r
       · exact absurd rfl hnn
       · cases r <;> simp [resultToLoop]⟩
  refine ⟨ck, resultToLoop res, t1, hopt, h1s, h1m, h1g, h1c, ?_⟩
  rcases res with _ | r
  · exact absurd rfl hnn
  · cases r with
    | error => exact absurd rfl hne
    | «break» n => exact absurd rfl (hnb n)
    | «continue» n => exact absurd rfl (hnc n)
    | _ => rfl
/-- Exact HOL `ncompile_correct` (`crep_to_loopProofScript.sml:110-154`):
    `∀v v1 res s1 t ctxt l. evaluate (v,v1) = (res,s1) ∧ res ≠ SOME Error ∧
      state_rel v1 t ∧ mem_rel v1.memory t.memory v1.memaddrs ∧
      globals_rel v1.globals t.globals ∧ code_rel ctxt v1.code t.code ∧
      locals_rel ctxt l v1.locals t.locals ⇒
      ∃ck res1 t1. evaluate (compile ctxt l v, t with clock := t.clock + ck) = (res1,t1) ∧
        state_rel s1 t1 ∧ mem_rel s1.memory t1.memory s1.memaddrs ∧
        globals_rel s1.globals t1.globals ∧ code_rel ctxt s1.code t1.code ∧
        (res1 = case res of ...) ∧ case res of ...`, with HOL's two `case res`
    expressions as the canonical `resultToLoop` and `localsResultRel`; proved by
    `recInduct crepSemTheory.evaluate_ind` over the case pieces. -/
@[hol "cakeml/pancake/proofs/crep_to_loopProofScript.sml" "ncompile_correct"
  (fmap_as_finite_support_relation := [CrepToLoopContextExact.vars,
    CrepToLoopContextExact.funcs, CrepSemHOLState.locals, CrepSemHOLState.globals,
    CrepSemHOLState.code, LoopSemStateFiniteExact.globals])
  (words_as_type_indexed_bitvec)]
theorem crepToLoop_ncompile_correct {width : Nat} [NeZero width] {σ : Type} :
    ∀ (v : CrepProgHOL width) (v1 : CrepSemHOLState width σ)
      (res : Option (CrepResultHOLExact width)) (s1 : CrepSemHOLState width σ)
      (t : LoopSemStateFiniteExact width σ) (ctxt : CrepToLoopContextExact) (l : NumSet),
      evalCrepSemHOLProgExact v1 v = (res, s1) ∧ res ≠ some .error ∧
        crepToLoopStateRelExact v1 t ∧
        crepToLoopMemRelHOLExact v1.memory t.memory v1.memaddrs ∧
        crepToLoopGlobalsRelHOLExact v1.globals t.globals ∧
        crepToLoopCodeRelExact ctxt v1.code t.code ∧
        crepToLoopLocalsRelExact ctxt l v1.locals t.locals →
      ∃ (ck : Nat) (res1 : Option (LoopSemStateFiniteExact.LoopResultExact width))
        (t1 : LoopSemStateFiniteExact width σ),
        LoopSemStateFiniteExact.evaluate (compileHOLExact ctxt l v)
            { t with clock := t.clock + ck } = (res1, t1) ∧
        crepToLoopStateRelExact s1 t1 ∧
        crepToLoopMemRelHOLExact s1.memory t1.memory s1.memaddrs ∧
        crepToLoopGlobalsRelHOLExact s1.globals t1.globals ∧
        crepToLoopCodeRelExact ctxt s1.code t1.code ∧
        res1 = resultToLoop res ∧
        localsResultRel ctxt l res s1 t1 :=
  fun v v1 res s1 t ctxt l ⟨he, hne, hs, hm, hg, hc, hl⟩ =>
    crepToLoopNcompileCorrectOf v v1 res s1 t ctxt l he hne hs hm hg hc hl

/-- Exact HOL `ocompile_correct` (`crep_to_loopProofScript.sml:3720-3750`), proved
    as in HOL from `ncompile_correct` and `loop_liveProofTheory.optimise_correct`. -/
@[hol "cakeml/pancake/proofs/crep_to_loopProofScript.sml" "ocompile_correct"
  (fmap_as_finite_support_relation := [CrepToLoopContextExact.vars,
    CrepToLoopContextExact.funcs, CrepSemHOLState.locals, CrepSemHOLState.globals,
    CrepSemHOLState.code, LoopSemStateFiniteExact.globals])
  (words_as_type_indexed_bitvec)]
theorem crepToLoop_ocompile_correct {width : Nat} [NeZero width] {σ : Type} :
    ∀ (p : CrepProgHOL width) (s : CrepSemHOLState width σ)
      (res : Option (CrepResultHOLExact width)) (s1 : CrepSemHOLState width σ)
      (t : LoopSemStateFiniteExact width σ) (ctxt : CrepToLoopContextExact) (l : NumSet),
      evalCrepSemHOLProgExact s p = (res, s1) ∧ crepToLoopStateRelExact s t ∧
        crepToLoopMemRelHOLExact s.memory t.memory s.memaddrs ∧
        crepToLoopGlobalsRelHOLExact s.globals t.globals ∧
        crepToLoopCodeRelExact ctxt s.code t.code ∧
        crepToLoopLocalsRelExact ctxt l s.locals t.locals ∧ res ≠ some .error ∧
        (∀ n, res ≠ some (.break n)) ∧ (∀ n, res ≠ some (.continue n)) ∧ res ≠ none →
      ∃ (ck : Nat) (res1 : Option (LoopSemStateFiniteExact.LoopResultExact width))
        (t1 : LoopSemStateFiniteExact width σ),
        LoopSemStateFiniteExact.evaluate (ocompileHOLExact ctxt l p)
            { t with clock := t.clock + ck } = (res1, t1) ∧
        crepToLoopStateRelExact s1 t1 ∧
        crepToLoopMemRelHOLExact s1.memory t1.memory s1.memaddrs ∧
        crepToLoopGlobalsRelHOLExact s1.globals t1.globals ∧
        crepToLoopCodeRelExact ctxt s1.code t1.code ∧
        (match res with
         | none => False
         | some .error => False
         | some .timeOut => res1 = some .timeOut
         | some (.break _) => False
         | some (.continue _) => False
         | some (.return v) => res1 = some (.result (v.map wlabWlocExact))
         | some (.exception eid) => res1 = some (.exception (.word eid))
         | some (.finalFfi f) => res1 = some (.finalFfi f)) :=
  crepToLoopOcompileCorrectOf (fun v s res s1 t ctxt l he hne hs hm hg hc hl =>
    crepToLoop_ncompile_correct v s res s1 t ctxt l ⟨he, hne, hs, hm, hg, hc, hl⟩)
end Flapjack
