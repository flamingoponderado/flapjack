module

public import Flapjack.AltSemantics.BigSmallEquiv.Decs
public import Flapjack.AltSemantics.BigSmallEquiv.Timeout
public import Flapjack.AltSemantics.FunBigStepEquiv
public import Flapjack.EvaluateProps.ClockIoConsequences
import Flapjack.Misc.ProofTactics.Cases

@[expose] public section

/-!
# `bigSmallEquivScript`: declaration helpers, totality and io-event lemmas

Counterpart of the declaration-context, empty-context, totality, io-event
monotonicity and prefix-lub lemmas of
`cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml`.
-/

namespace Flapjack.AltSemantics

open Flapjack AstHOL SemanticPrimitivesHOL NamespaceHOL
open Flapjack.Misc.Location Flapjack.Basis.Pure.MlString

/-- HOL `combine_dec_result_alt`
    (`bigSmallEquivScript.sml:2068-2074`, `[local]`).
    Proof-length note: HOL's proof is 1 line; this port is 4 lines (about 4x),
    because Lean unfolds the two constructors and the environment extension
    separately. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "combine_dec_result_alt" 2068]
theorem combineDecResultAlt {α β : Type} :
    ∀ (env env' : SemEnv Value) (e : ErrorResult β),
      combineDecResult (α := α) env (.val env' : Result (SemEnv Value) α) =
          .val (extendDecEnv env' env) ∧
        combineDecResult (α := β) env (.err e) = .err e := by
  intro env env' e
  constructor
  · simp [combineDecResult, extendDecEnv]
  · rfl

/-- HOL `evaluate_state_no_ctxt_alt`
    (`bigSmallEquivScript.sml:2075-2082`, `[local]`).
    Proof-length note: HOL's proof is 2 lines; this port is 11 lines (about
    5.5x), because Lean cases the state and continuation constructors
    explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_state_no_ctxt_alt" 2075]
theorem evaluateStateNoCtxtAlt {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp)
      (r : State σ × Result Value Value),
      EvaluateState ck (env, s, .exp e, []) r ↔
        ∃ clk : Nat, BigStepEvaluate ck env { s with clock := clk } e r := by
  intro ck env s e r
  rcases r with ⟨st, res⟩
  constructor
  · intro h
    cases h with
    | exp env' s' st' clk e' c _res bv heval hctxts =>
        cases hctxts with
        | nil => exact ⟨clk, heval⟩
  · rintro ⟨clk, heval⟩
    exact EvaluateState.exp ck env s st clk e [] res (st, res) heval
      (EvaluateCtxts.nil ck st res)

/-- HOL `evaluate_state_val_no_ctxt_alt`
    (`bigSmallEquivScript.sml:2083-2089`, `[local]`).
    Proof-length note: HOL's proof is 1 line; this port is 13 lines (about
    13x), because Lean cases the value-state and empty-continuation
    constructors explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_state_val_no_ctxt_alt" 2083]
theorem evaluateStateValNoCtxtAlt {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (e : Value)
      (r : State σ × Result Value Value),
      EvaluateState ck (env, s, .val e, []) r ↔
        ∃ clk : Nat, r = ({ s with clock := clk }, .val e) := by
  intro ck env s e r
  rcases r with ⟨st, res⟩
  constructor
  · intro h
    cases h with
    | val env' s' clk e' c bv hctxts =>
        cases hctxts with
        | nil => exact ⟨clk, rfl⟩
  · rintro ⟨clk, h⟩
    cases h
    exact EvaluateState.val ck env s clk e []
      ({ s with clock := clk }, .val e)
      (EvaluateCtxts.nil ck { s with clock := clk } (.val e))

/-- HOL `evaluate_dec_ctxts_Rerr`
    (`bigSmallEquivScript.sml:2090-2095`, `[simp]`).
    Proof-length note: HOL's proof is 1 line; this port is 9 lines (about 9x),
    because Lean cases the empty and error continuation constructors explicitly.
    -/
@[simp, hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_dec_ctxts_Rerr" 2090]
theorem evaluateDecCtxtsRerr {σ : Type} :
    ∀ (ck : Bool) (benv : SemEnv Value) (s : State σ) (dcs : DeclCtxt)
      (err : ErrorResult Value) (r : State σ × Result (SemEnv Value) Value),
      EvaluateDecCtxts ck benv s dcs (.err err) r ↔ r = (s, .err err) := by
  intro ck benv s dcs err r
  constructor
  · intro h
    cases h with
    | nil => rfl
    | err => rfl
  · intro hr
    subst r
    exact EvaluateDecCtxts.err ck benv s dcs err

/-- HOL `combine_dec_result_simps`
    (`bigSmallEquivScript.sml:2096-2105`, `[simp]`).
    Proof-length note: HOL's proof is 2 lines; this port is 31 lines (about
    15.5x), because Lean separates the value and error cases and proves each
    direction of the two error equalities explicitly. -/
@[simp, hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "combine_dec_result_simps" 2096]
theorem combineDecResultSimps {α : Type} :
    ∀ (r : Result (SemEnv Value) α) (env : SemEnv Value)
      (err : ErrorResult α),
      combineDecResult emptyDecEnv r = r ∧
      (combineDecResult env r = (.err err : Result (SemEnv Value) α) ↔
        r = .err err) ∧
      ((.err err : Result (SemEnv Value) α) = combineDecResult env r ↔
        r = .err err) ∧
      combineDecResult env (.err err) = .err err := by
  intro r env err
  cases r with
  | val env' =>
      constructor
      · have h := extendDecEnvEmptyDecEnv.1 env'
        simpa [combineDecResult, extendDecEnv, emptyDecEnv] using h
      · constructor
        · constructor
          · intro h
            cases h
          · intro h
            cases h
        · constructor
          · constructor
            · intro h
              cases h
            · intro h
              cases h
          · rfl
  | err err' =>
      constructor
      · rfl
      · constructor
        · simp [combineDecResult]
        · constructor
          · constructor
            · intro h
              exact h.symm
            · intro h
              exact h.symm
          · rfl

private theorem combineDecResultVal {α : Type} (env newEnv : SemEnv Value) :
    combineDecResult (α := α) env (.val newEnv) =
      .val (extendDecEnv newEnv env) := rfl

private theorem combineDecResultEmpty (r : Result (SemEnv Value) Value) :
    combineDecResult emptyDecEnv r = r := by
  cases r with
  | val newEnv =>
      rw [combineDecResultVal (α := Value), extendDecEnvEmptyDecEnv.1]
  | err err => rfl

private theorem combineDecResultCombine (env0 env1 : SemEnv Value)
    (r : Result (SemEnv Value) Value) :
    combineDecResult env1 (combineDecResult env0 r) =
      combineDecResult (extendDecEnv env0 env1) r := by
  cases r with
  | val newEnv =>
      rw [combineDecResultVal (α := Value), combineDecResultVal (α := Value),
        combineDecResultVal (α := Value)]
      exact congrArg Result.val
        (Flapjack.SemanticPrimitivesProps.extendDecEnv_assoc
          newEnv env0 env1).symm
  | err err => rfl

private theorem expValStepBackward {σ : Type}
    (benv env env' : SemEnv Value) (st : State σ)
    (ev ev' : ExpValExn) (ec ec' : List SmallCtxt)
    (locs : Locs) (pat : Pat) (dcs : DeclCtxt)
    (refs' : Store Value) (ffi' : HolFfiState σ)
    (ck : Bool) (res : State σ × Result (SemEnv Value) Value)
    (hstep : smallEStep (env, (st.refs, st.ffi), ev, ec) =
      .estep (env', (refs', ffi'), ev', ec'))
    (hEval : EvaluateDecState ck benv
      ({ st with refs := refs', ffi := ffi' },
        .expVal env' ev' ec' locs pat, dcs) res) :
    EvaluateDecState ck benv (st, .expVal env ev ec locs pat, dcs) res := by
  have hback : ∀ (bv : State σ × Result Value Value),
      EvaluateState ck (env', { st with refs := refs', ffi := ffi' },
          ev', ec') bv →
        EvaluateState ck (env, st, ev, ec) bv := by
    intro bv hst
    have h := oneStepBackward env st ev ec env' ev' ec' ck bv
      st.refs st.ffi refs' ffi' ⟨hstep, hst⟩
    simpa using h
  cases hEval with
  | expValErr _ _ _ _ _ _ _ _ _ hstate =>
      exact EvaluateDecState.expValErr ck benv st _ env ev ec locs pat dcs _
        (hback _ hstate)
  | expValMatchTypeError _ _ _ _ _ _ _ _ _ hstate hmatch =>
      exact EvaluateDecState.expValMatchTypeError ck benv st _ env ev ec locs
        pat dcs _ (hback _ hstate) hmatch
  | expValNoMatch _ _ _ _ _ _ _ _ _ hstate hdistinct hmatch =>
      exact EvaluateDecState.expValNoMatch ck benv st _ env ev ec locs pat dcs
        _ (hback _ hstate) hdistinct hmatch
  | expValMatch _ _ _ _ _ _ _ _ _ _ _ hstate hdistinct hmatch hctxts =>
      exact EvaluateDecState.expValMatch ck benv st _ env ev ec locs pat dcs
        _ _ _ (hback _ hstate) hdistinct hmatch hctxts

/-- HOL `one_step_backward_dec`
    (`bigSmallEquivScript.sml:2106-2204`).
    Proof-length note: HOL's proof is 93 lines; this port is 803 lines with
    the private `combineDecResultVal`, `combineDecResultEmpty`,
    `combineDecResultCombine` and `expValStepBackward` helpers counted (about
    8.6x), because every declaration and expression-step case is expanded
    explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "one_step_backward_dec" 2106]
theorem oneStepBackwardDec {σ : Type} :
    ∀ (benv : SemEnv Value) (st : State σ) (dev : DeclEval)
      (dcs : DeclCtxt) (st' : State σ) (dev' : DeclEval)
      (dcs' : DeclCtxt) (ck : Bool)
      (res : State σ × Result (SemEnv Value) Value),
      smallDeclStep benv (st, dev, dcs) = .dstep (st', dev', dcs') ∧
      EvaluateDecState ck benv (st', dev', dcs') res →
      EvaluateDecState ck benv (st, dev, dcs) res := by
  intro benv st dev dcs st' dev' dcs' ck res h
  rcases h with ⟨hstep, hEval⟩
  cases dev with
  | decl d =>
      cases d with
      | dlet locs p e =>
          simp only [smallDeclStep] at hstep
          by_cases hgood : (patBindings p).Nodup ∧
              everyExp (oneConCheck (collapseEnv benv dcs).c) e = true
          · simp only [hgood] at hstep
            cases hstep
            cases hEval with
            | expValErr _ _ _ _ _ _ _ _ _ hstate =>
                rename_i st_res err_res
                obtain ⟨clk, hbig⟩ :=
                  (evaluateStateNoCtxtAlt ck (collapseEnv benv dcs) st e
                    (st_res, .err err_res)).mp hstate
                refine EvaluateDecState.decl ck benv st st_res clk
                  (.dlet locs p e) dcs (.err err_res)
                  (st_res, .err err_res) ?_ ?_
                · exact BigStepEvaluateDec.dletErr ck (collapseEnv benv dcs) p e
                    err_res {st with clock := clk} st_res locs hbig
                    hgood.1 hgood.2
                · exact EvaluateDecCtxts.err ck benv st_res dcs err_res
            | expValMatchTypeError _ _ _ _ _ _ _ _ _ hstate hmatch =>
                rename_i st_res v_res
                obtain ⟨clk, hbig⟩ :=
                  (evaluateStateNoCtxtAlt ck (collapseEnv benv dcs) st e
                    (st_res, .val v_res)).mp hstate
                have hmatch' := hmatch hgood.1
                refine EvaluateDecState.decl ck benv st st_res clk
                  (.dlet locs p e) dcs (.err (.abort .typeError))
                  (st_res, .err (.abort .typeError)) ?_ ?_
                · exact BigStepEvaluateDec.dletTypeError ck (collapseEnv benv dcs)
                    p e v_res {st with clock := clk} st_res locs hbig
                    hgood.1 hgood.2 hmatch'
                · exact EvaluateDecCtxts.err ck benv st_res dcs (.abort .typeError)
            | expValNoMatch _ _ _ _ _ _ _ _ _ hstate hdistinct hmatch =>
                rename_i st_res v_res
                obtain ⟨clk, hbig⟩ :=
                  (evaluateStateNoCtxtAlt ck (collapseEnv benv dcs) st e
                    (st_res, .val v_res)).mp hstate
                refine EvaluateDecState.decl ck benv st st_res clk
                  (.dlet locs p e) dcs (.err (.raise bindExnV))
                  (st_res, .err (.raise bindExnV)) ?_ ?_
                · exact BigStepEvaluateDec.dletNoMatch ck (collapseEnv benv dcs)
                    p e v_res {st with clock := clk} st_res locs hbig
                    hdistinct hgood.2 hmatch
                · exact EvaluateDecCtxts.err ck benv st_res dcs (.raise bindExnV)
            | expValMatch _ _ _ _ _ _ _ _ _ _ _ hstate hdistinct hmatch
                hctxts =>
                rename_i st_res v_res newVals_res
                obtain ⟨clk, hbig⟩ :=
                  (evaluateStateNoCtxtAlt ck (collapseEnv benv dcs) st e
                    (st_res, .val v_res)).mp hstate
                refine EvaluateDecState.decl ck benv st st_res clk
                  (.dlet locs p e) dcs
                  (.val { v := alistToNs newVals_res, c := nsEmpty }) res ?_ ?_
                · exact BigStepEvaluateDec.dletMatch ck (collapseEnv benv dcs)
                    p e v_res newVals_res {st with clock := clk} st_res locs
                    hbig hdistinct hgood.2 hmatch
                · exact hctxts
          · simp only [hgood] at hstep
            cases hstep
      | dletrec locs funs =>
          simp only [smallDeclStep] at hstep
          by_cases hgood : (funs.map Prod.fst).Nodup ∧
              (funs.all fun x =>
                everyExp (oneConCheck (collapseEnv benv dcs).c) x.2.snd) = true
          · simp only [hgood] at hstep
            cases hstep
            cases hEval with
            | env _ clk _ _ _ hctxts =>
                refine EvaluateDecState.decl ck benv st {st with clock := clk}
                  clk (.dletrec locs funs) dcs
                  (.val
                    { v := buildRecEnv funs (collapseEnv benv dcs) nsEmpty,
                      c := nsEmpty }) res ?_ ?_
                · exact BigStepEvaluateDec.dletrecOk ck (collapseEnv benv dcs)
                    funs {st with clock := clk} locs hgood.1
                    (by simpa using hgood.2)
                · exact hctxts
          · simp only [hgood] at hstep
            cases hstep
      | dtype locs tds =>
          simp only [smallDeclStep] at hstep
          by_cases hcheck : tds.all checkDupCtors = true
          · simp only [hcheck] at hstep
            cases hstep
            cases hEval with
            | env _ clk _ _ _ hctxts =>
                have hstEq :
                    ({ { st with nextTypeStamp :=
                          st.nextTypeStamp + tds.length }
                        with clock := clk } : State σ) =
                      { { st with clock := clk } with
                        nextTypeStamp :=
                          ({ st with clock := clk }).nextTypeStamp + tds.length } := by
                  cases st
                  rfl
                have hctxts' := hctxts
                rw [hstEq] at hctxts'
                refine EvaluateDecState.decl ck benv st
                  { { st with clock := clk } with
                    nextTypeStamp :=
                      ({ st with clock := clk }).nextTypeStamp + tds.length }
                  clk (.dtype locs tds) dcs
                  (.val { v := nsEmpty, c := buildTdefs st.nextTypeStamp tds })
                  res ?_ hctxts'
                · exact BigStepEvaluateDec.dtypeOk ck (collapseEnv benv dcs) tds
                    { st with clock := clk } locs hcheck
          · simp only [hcheck] at hstep
            cases hstep
      | dtabbrev locs tvs tn t =>
          simp only [smallDeclStep] at hstep
          cases hstep
          cases hEval with
          | env _ clk _ _ _ hctxts =>
              refine EvaluateDecState.decl ck benv st {st with clock := clk}
                clk (.dtabbrev locs tvs tn t) dcs (.val emptyDecEnv) res ?_ ?_
              · exact BigStepEvaluateDec.dtabbrev ck (collapseEnv benv dcs)
                  tvs tn t {st with clock := clk} locs
              · exact hctxts
      | dexn locs cn ts =>
          simp only [smallDeclStep] at hstep
          cases hstep
          cases hEval with
          | env _ clk _ _ _ hctxts =>
              have hstEq :
                  ({ { st with nextExnStamp :=
                        st.nextExnStamp + 1 }
                      with clock := clk } : State σ) =
                    { { st with clock := clk } with
                      nextExnStamp :=
                        ({ st with clock := clk }).nextExnStamp + 1 } := by
                cases st
                rfl
              have hctxts' := hctxts
              rw [hstEq] at hctxts'
              refine EvaluateDecState.decl ck benv st
                { { st with clock := clk } with
                  nextExnStamp :=
                    ({ st with clock := clk }).nextExnStamp + 1 }
                clk (.dexn locs cn ts) dcs
                (.val
                  { v := nsEmpty,
                    c := nsSing cn (ts.length, .exnStamp st.nextExnStamp) })
                res ?_ hctxts'
              · exact BigStepEvaluateDec.dexn ck (collapseEnv benv dcs) cn ts
                  { st with clock := clk } locs
      | dmod mn ds =>
          simp only [smallDeclStep] at hstep
          cases hstep
          cases hEval with
          | env _ clk _ _ _ hctxts =>
              cases hctxts with
              | cons _ st_res _ _ _ r_tail _ hctxt hrest =>
                  cases hctxt with
                  | cdmod _ _ _ _ _ r_res hdecs =>
                      have hdecs0 : BigStepEvaluateDecs ck
                          (collapseEnv benv dcs) { st with clock := clk }
                          ds (st_res, r_res) := by
                        simpa [extendDecEnvEmptyDecEnv] using hdecs
                      cases r_res with
                      | val newEnv =>
                          have hrest' : EvaluateDecCtxts ck benv st_res dcs
                              (.val (liftDecEnv mn newEnv)) res := by
                            simpa [combineDecResultVal, extendDecEnvEmptyDecEnv,
                              liftDecResult] using hrest
                          refine EvaluateDecState.decl ck benv st st_res clk
                            (.dmod mn ds) dcs (.val (liftDecEnv mn newEnv))
                            res ?_ hrest'
                          exact BigStepEvaluateDec.dmodVal ck
                            { st with clock := clk } st_res
                            (collapseEnv benv dcs) ds mn newEnv hdecs0
                      | err err =>
                          have hrest' : EvaluateDecCtxts ck benv st_res dcs
                              (.err err) res := by
                            simpa [liftDecResult, combineDecResult,
                              extendDecEnvEmptyDecEnv] using hrest
                          refine EvaluateDecState.decl ck benv st st_res clk
                            (.dmod mn ds) dcs (.err err) res ?_ hrest'
                          exact BigStepEvaluateDec.dmodErr ck
                            { st with clock := clk } st_res
                            (collapseEnv benv dcs) ds mn err hdecs0
      | dlocal lds gds =>
          simp only [smallDeclStep] at hstep
          cases hstep
          cases hEval with
          | env _ clk _ _ _ hctxts =>
              cases hctxts with
              | cons _ st_res _ _ _ r_tail _ hctxt hrest =>
                  cases hctxt with
                  | cdlocalLErr _ _ _ _ _ err hdecs =>
                      have hdecs0 : BigStepEvaluateDecs ck
                          (collapseEnv benv dcs) { st with clock := clk }
                          lds (st_res, .err err) := by
                        simpa [extendDecEnvEmptyDecEnv] using hdecs
                      refine EvaluateDecState.decl ck benv st st_res clk
                        (.dlocal lds gds) dcs (.err err) res ?_ hrest
                      exact BigStepEvaluateDec.dlocalErr ck
                        { st with clock := clk } st_res
                        (collapseEnv benv dcs) lds gds err hdecs0
                  | cdlocalLOk _ _ lenv' _ _ ls _ _ hlds hgds =>
                      have hlds0 : BigStepEvaluateDecs ck
                          (collapseEnv benv dcs) { st with clock := clk }
                          lds (ls, .val lenv') := by
                        simpa [extendDecEnvEmptyDecEnv] using hlds
                      have hgds0 : BigStepEvaluateDecs ck
                          (extendDecEnv lenv' (collapseEnv benv dcs))
                          ls gds (st_res, r_tail) := by
                        simpa [extendDecEnvEmptyDecEnv] using hgds
                      refine EvaluateDecState.decl ck benv st st_res clk
                        (.dlocal lds gds) dcs r_tail res ?_ hrest
                      exact BigStepEvaluateDec.dlocalOk ck
                        { st with clock := clk } ls
                        (collapseEnv benv dcs) lds gds lenv' (st_res, r_tail)
                        hlds0 hgds0
      | denv n =>
          simp only [smallDeclStep] at hstep
          cases hdecl : declareEnv st.evalState (collapseEnv benv dcs) with
          | none =>
              simp only [hdecl] at hstep
              cases hstep
          | some pair =>
              rcases pair with ⟨x, es'⟩
              simp only [hdecl] at hstep
              cases hstep
              cases hEval with
              | env _ clk _ _ _ hctxts =>
                  have hstEq :
                      ({ { st with evalState := es' } with clock := clk } :
                        State σ) =
                        { { st with clock := clk } with evalState := es' } := by
                    cases st
                    rfl
                  have hctxts' := hctxts
                  rw [hstEq] at hctxts'
                  refine EvaluateDecState.decl ck benv st
                    { { st with clock := clk } with evalState := es' }
                    clk (.denv n) dcs
                    (.val { v := nsSing n x, c := nsEmpty }) res ?_ hctxts'
                  exact BigStepEvaluateDec.denvSome ck (collapseEnv benv dcs)
                    { st with clock := clk } x es' n (by simpa using hdecl)
  | expVal env ev ec locs pat =>
      cases ev with
      | exp e =>
          simp only [smallDeclStep] at hstep
          cases hse : smallEStep (env, (st.refs, st.ffi), .exp e, ec) with
          | estep q =>
              rcases q with ⟨env', s', ev', ec'⟩
              rcases s' with ⟨refs', ffi'⟩
              simp only [hse] at hstep
              cases hstep
              exact expValStepBackward benv env env' st (.exp e) ev' ec ec'
                locs pat dcs refs' ffi' ck res hse hEval
          | eabort a =>
              simp only [hse] at hstep
              cases hstep
          | estuck =>
              simp only [hse] at hstep
              cases hstep
      | val v =>
          cases ec with
          | nil =>
              simp only [smallDeclStep] at hstep
              by_cases hdistinct : (patBindings pat).Nodup
              · simp only [hdistinct] at hstep
                cases hpm : pmatch (collapseEnv benv dcs).c st.refs pat v [] with
                | «match» newVals =>
                    simp only [hpm] at hstep
                    cases hstep
                    cases hEval with
                    | env _ clk _ _ _ hctxts =>
                        have hstate : EvaluateState ck (env, st, .val v, [])
                            ({ st with clock := clk }, .val v) :=
                          (evaluateStateValNoCtxtAlt ck env st v
                            ({ st with clock := clk }, .val v)).mpr ⟨clk, rfl⟩
                        have hmatch' : pmatch (collapseEnv benv dcs).c
                            ({ st with clock := clk }).refs pat v [] =
                            .match newVals := by
                          simpa using hpm
                        exact EvaluateDecState.expValMatch ck benv st
                          { st with clock := clk } env (.val v) [] locs pat dcs
                          v newVals res hstate hdistinct hmatch' hctxts
                | noMatch =>
                    simp only [hpm] at hstep
                    cases hstep
                | typeError =>
                    simp only [hpm] at hstep
                    cases hstep
              · simp only [hdistinct] at hstep
                cases hstep
          | cons frame rest =>
              simp only [smallDeclStep] at hstep
              cases hse : smallEStep (env, (st.refs, st.ffi), .val v,
                  frame :: rest) with
              | estep q =>
                  rcases q with ⟨env', s', ev', ec'⟩
                  rcases s' with ⟨refs', ffi'⟩
                  simp only [hse] at hstep
                  cases hstep
                  exact expValStepBackward benv env env' st (.val v) ev'
                    (frame :: rest) ec' locs pat dcs refs' ffi' ck res hse
                    hEval
              | eabort a =>
                  simp only [hse] at hstep
                  cases hstep
              | estuck =>
                  simp only [hse] at hstep
                  cases hstep
      | exn v =>
          cases ec with
          | nil =>
              simp only [smallDeclStep] at hstep
              cases hstep
          | cons frame rest =>
              simp only [smallDeclStep] at hstep
              cases hse : smallEStep (env, (st.refs, st.ffi), .exn v,
                  frame :: rest) with
              | estep q =>
                  rcases q with ⟨env', s', ev', ec'⟩
                  rcases s' with ⟨refs', ffi'⟩
                  simp only [hse] at hstep
                  cases hstep
                  exact expValStepBackward benv env env' st (.exn v) ev'
                    (frame :: rest) ec' locs pat dcs refs' ffi' ck res hse
                    hEval
              | eabort a =>
                  simp only [hse] at hstep
                  cases hstep
              | estuck =>
                  simp only [hse] at hstep
                  cases hstep
  | env env =>
      cases dcs with
      | nil =>
          simp only [smallDeclStep, smallDeclContinue] at hstep
          cases hstep
      | cons frame cs =>
          cases frame with
          | cdmod mn env0 ds =>
              cases ds with
              | nil =>
                  simp only [smallDeclStep, smallDeclContinue] at hstep
                  cases hstep
                  cases hEval with
                  | env _ clk _ _ _ hctxtsRest =>
                      refine EvaluateDecState.env ck benv st clk
                        (.cdmod mn env0 [] :: dcs') env res ?_
                      refine EvaluateDecCtxts.cons ck benv
                        { st with clock := clk } { st with clock := clk }
                        (.cdmod mn env0 []) dcs' env
                        (.val (liftDecEnv mn (extendDecEnv env env0))) res ?_ ?_
                      · have hraw := EvaluateDecCtxt.cdmod ck
                          (collapseEnv benv dcs') { st with clock := clk }
                          mn env0 env [] { st with clock := clk }
                          (.val emptyDecEnv)
                          (BigStepEvaluateDecs.nil ck
                            (extendDecEnv (extendDecEnv env env0)
                              (collapseEnv benv dcs'))
                            { st with clock := clk })
                        simpa [liftDecResult, combineDecResultVal,
                          extendDecEnvEmptyDecEnv] using hraw
                      · exact hctxtsRest
              | cons d ds =>
                  simp only [smallDeclStep, smallDeclContinue] at hstep
                  cases hstep
                  cases hEval with
                  | decl _ st1 clk _ _ r _ hdec hctxtsTarget =>
                      cases r with
                      | err err =>
                          have hresEq := (evaluateDecCtxtsRerr ck benv st1
                            (.cdmod mn (extendDecEnv env env0) ds :: cs)
                            err res).mp hctxtsTarget
                          subst hresEq
                          let envBig := extendDecEnv (extendDecEnv env env0)
                            (collapseEnv benv cs)
                          have hdecsFull : BigStepEvaluateDecs ck envBig
                              { st with clock := clk } (d :: ds)
                              (st1, .err err) :=
                            BigStepEvaluateDecs.consErr ck
                              { st with clock := clk } st1 envBig d ds err hdec
                          have hctxt : EvaluateDecCtxt ck
                              (collapseEnv benv cs) { st with clock := clk }
                              (.cdmod mn env0 (d :: ds)) env
                              (st1, .err err) := by
                            have hraw := EvaluateDecCtxt.cdmod ck
                              (collapseEnv benv cs) { st with clock := clk }
                              mn env0 env (d :: ds) st1 (.err err) hdecsFull
                            simpa [envBig, liftDecResult, combineDecResult]
                              using hraw
                          refine EvaluateDecState.env ck benv st clk
                            (.cdmod mn env0 (d :: ds) :: cs) env
                            (st1, .err err) ?_
                          refine EvaluateDecCtxts.cons ck benv
                            { st with clock := clk } st1
                            (.cdmod mn env0 (d :: ds)) cs env (.err err)
                            (st1, .err err) ?_ ?_
                          · exact hctxt
                          · exact EvaluateDecCtxts.err ck benv st1 cs err
                      | val newEnv =>
                          cases hctxtsTarget with
                          | cons _ s2 _ _ _ rTail _ hctxtTarget hrest =>
                              cases hctxtTarget with
                              | cdmod _ _ _ envNew _ r1 hdecs =>
                                  let benvTail := collapseEnv benv cs
                                  let envBig := extendDecEnv
                                    (extendDecEnv env env0) benvTail
                                  have hdecBig : BigStepEvaluateDec ck envBig
                                      { st with clock := clk } d
                                      (st1, .val newEnv) := by
                                    simpa [envBig, benvTail, collapseEnv] using hdec
                                  have hdecs' : BigStepEvaluateDecs ck
                                      (extendDecEnv newEnv envBig) st1 ds
                                      (s2, r1) := by
                                    rw [show extendDecEnv newEnv envBig =
                                        extendDecEnv (extendDecEnv newEnv
                                          (extendDecEnv env env0)) benvTail by
                                      simp [envBig, benvTail,
                                        Flapjack.SemanticPrimitivesProps.extendDecEnv_assoc]]
                                    simpa [benvTail] using hdecs
                                  have hdecsFull : BigStepEvaluateDecs ck
                                      envBig { st with clock := clk }
                                      (d :: ds) (s2, combineDecResult newEnv r1) :=
                                    BigStepEvaluateDecs.consVal ck
                                      { st with clock := clk } st1 s2 envBig d
                                      ds newEnv r1 hdecBig hdecs'
                                  let rSource := liftDecResult mn
                                    (combineDecResult (extendDecEnv env env0)
                                      (combineDecResult newEnv r1))
                                  have hctxtSource : EvaluateDecCtxt ck
                                      (collapseEnv benv cs) { st with clock := clk }
                                      (.cdmod mn env0 (d :: ds)) env
                                      (s2, rSource) := by
                                    have hraw := EvaluateDecCtxt.cdmod ck
                                      (collapseEnv benv cs)
                                      { st with clock := clk } mn env0 env
                                      (d :: ds) s2
                                      (combineDecResult newEnv r1) hdecsFull
                                    simpa [envBig, benvTail, rSource,
                                      liftDecResult] using hraw
                                  have hrEqR : rSource =
                                      liftDecResult mn
                                        (combineDecResult
                                          (extendDecEnv newEnv
                                            (extendDecEnv env env0)) r1) := by
                                    simp only [rSource, liftDecResult]
                                    rw [combineDecResultCombine]
                                  have hrest' : EvaluateDecCtxts ck benv s2 cs
                                      rSource res := by
                                    rw [hrEqR]
                                    exact hrest
                                  refine EvaluateDecState.env ck benv st clk
                                    (.cdmod mn env0 (d :: ds) :: cs) env
                                    res ?_
                                  refine EvaluateDecCtxts.cons ck benv
                                    { st with clock := clk } s2
                                    (.cdmod mn env0 (d :: ds)) cs env
                                    rSource res hctxtSource hrest'
          | cdlocalL lenv lds gds =>
              cases lds with
              | nil =>
                  simp only [smallDeclStep, smallDeclContinue] at hstep
                  cases hstep
                  cases hEval with
                  | env _ clk _ _ _ hctxts =>
                      cases hctxts with
                      | cons _ st_res _ _ _ _ _ hctxt hrest =>
                          cases hctxt with
                          | cdlocalG _ _ _ _ _ r hgds =>
                              let benvTail := collapseEnv benv cs
                              have hgds0 : BigStepEvaluateDecs ck
                                  (extendDecEnv (extendDecEnv env lenv) benvTail)
                                  { st with clock := clk } gds (st_res, r) := by
                                simpa [benvTail, extendDecEnvEmptyDecEnv] using hgds
                              have hrest0 : EvaluateDecCtxts ck benv st_res cs r res := by
                                simpa [extendDecEnvEmptyDecEnv,
                                  combineDecResultEmpty] using hrest
                              have hlds : BigStepEvaluateDecs ck
                                  (extendDecEnv (extendDecEnv env lenv) benvTail)
                                  { st with clock := clk } []
                                  ({ st with clock := clk }, .val emptyDecEnv) :=
                                BigStepEvaluateDecs.nil ck
                                  (extendDecEnv (extendDecEnv env lenv) benvTail)
                                  { st with clock := clk }
                              have hctxt : EvaluateDecCtxt ck benvTail
                                  { st with clock := clk } (.cdlocalL lenv [] gds)
                                  env (st_res, r) := by
                                refine EvaluateDecCtxt.cdlocalLOk ck benvTail
                                  { st with clock := clk } lenv env emptyDecEnv
                                  [] gds { st with clock := clk } st_res r hlds ?_
                                simpa [benvTail, extendDecEnvEmptyDecEnv]
                                  using hgds0
                              refine EvaluateDecState.env ck benv st clk
                                (.cdlocalL lenv [] gds :: cs) env res ?_
                              refine EvaluateDecCtxts.cons ck benv
                                { st with clock := clk } st_res (.cdlocalL lenv [] gds)
                                cs env r res ?_ hrest0
                              simpa [benvTail] using hctxt
              | cons ld lds =>
                  simp only [smallDeclStep, smallDeclContinue] at hstep
                  cases hstep
                  cases hEval with
                  | decl _ st1 clk _ _ r _ hdec hctxtsTarget =>
                      cases r with
                      | err err =>
                          have hresEq := (evaluateDecCtxtsRerr ck benv st1
                            (.cdlocalL (extendDecEnv env lenv) lds gds :: cs)
                            err res).mp hctxtsTarget
                          subst hresEq
                          let benvTail := collapseEnv benv cs
                          let envBig := extendDecEnv
                            (extendDecEnv env lenv) benvTail
                          have hdecBig : BigStepEvaluateDec ck envBig
                              { st with clock := clk } ld (st1, .err err) := by
                            simpa [envBig, benvTail, collapseEnv] using hdec
                          have hdecsFull : BigStepEvaluateDecs ck envBig
                              { st with clock := clk } (ld :: lds)
                              (st1, .err err) :=
                            BigStepEvaluateDecs.consErr ck
                              { st with clock := clk } st1 envBig ld lds err hdecBig
                          have hctxt : EvaluateDecCtxt ck
                              (collapseEnv benv cs) { st with clock := clk }
                              (.cdlocalL lenv (ld :: lds) gds) env
                              (st1, .err err) := by
                            have hraw := EvaluateDecCtxt.cdlocalLErr ck
                              (collapseEnv benv cs) { st with clock := clk }
                              lenv env (ld :: lds) gds st1 err hdecsFull
                            simpa [envBig, benvTail] using hraw
                          refine EvaluateDecState.env ck benv st clk
                            (.cdlocalL lenv (ld :: lds) gds :: cs) env
                            (st1, .err err) ?_
                          refine EvaluateDecCtxts.cons ck benv
                            { st with clock := clk } st1
                            (.cdlocalL lenv (ld :: lds) gds) cs env
                            (.err err) (st1, .err err) hctxt ?_
                          exact EvaluateDecCtxts.err ck benv st1 cs err
                      | val newEnv =>
                          cases hctxtsTarget with
                          | cons _ s2 _ _ _ rTail _ hctxtTarget hrest =>
                              cases hctxtTarget with
                              | cdlocalLErr _ _ _ _ _ err hdecs =>
                                  let benvTail := collapseEnv benv cs
                                  let envNew := extendDecEnv env lenv
                                  let envBig := extendDecEnv envNew benvTail
                                  have hdecBig : BigStepEvaluateDec ck envBig
                                      { st with clock := clk } ld
                                      (st1, .val newEnv) := by
                                    simpa [envBig, envNew, benvTail, collapseEnv]
                                      using hdec
                                  have hdecs' : BigStepEvaluateDecs ck
                                      (extendDecEnv newEnv envBig) st1 lds
                                      (s2, .err err) := by
                                    rw [show extendDecEnv newEnv envBig =
                                        extendDecEnv (extendDecEnv newEnv envNew)
                                          benvTail by
                                      simp [envBig, benvTail,
                                        Flapjack.SemanticPrimitivesProps.extendDecEnv_assoc]]
                                    simpa [envNew, benvTail] using hdecs
                                  have hdecsFull : BigStepEvaluateDecs ck
                                      envBig { st with clock := clk }
                                      (ld :: lds) (s2, .err err) :=
                                    BigStepEvaluateDecs.consVal ck
                                      { st with clock := clk } st1 s2 envBig ld
                                      lds newEnv (.err err) hdecBig hdecs'
                                  have hctxt : EvaluateDecCtxt ck
                                      (collapseEnv benv cs) { st with clock := clk }
                                      (.cdlocalL lenv (ld :: lds) gds) env
                                      (s2, .err err) := by
                                    have hraw := EvaluateDecCtxt.cdlocalLErr ck
                                      (collapseEnv benv cs)
                                      { st with clock := clk } lenv env
                                      (ld :: lds) gds s2 err hdecsFull
                                    simpa [envBig, envNew, benvTail] using hraw
                                  refine EvaluateDecState.env ck benv st clk
                                    (.cdlocalL lenv (ld :: lds) gds :: cs) env
                                    res ?_
                                  refine EvaluateDecCtxts.cons ck benv
                                    { st with clock := clk } s2
                                    (.cdlocalL lenv (ld :: lds) gds) cs env
                                    (.err err) res hctxt ?_
                                  exact hrest
                              | cdlocalLOk _ _ lenv' _ _ ls _ _ hlds hgds =>
                                  let benvTail := collapseEnv benv cs
                                  let envNew := extendDecEnv env lenv
                                  let envBig := extendDecEnv envNew benvTail
                                  have hdecBig : BigStepEvaluateDec ck envBig
                                      { st with clock := clk } ld
                                      (st1, .val newEnv) := by
                                    simpa [envBig, envNew, benvTail, collapseEnv]
                                      using hdec
                                  have hlds' : BigStepEvaluateDecs ck
                                      (extendDecEnv newEnv envBig) st1 lds
                                      (ls, .val lenv') := by
                                    rw [show extendDecEnv newEnv envBig =
                                        extendDecEnv (extendDecEnv newEnv envNew)
                                          benvTail by
                                      simp [envBig, benvTail,
                                        Flapjack.SemanticPrimitivesProps.extendDecEnv_assoc]]
                                    simpa [envNew, benvTail] using hlds
                                  have hdecsFull : BigStepEvaluateDecs ck
                                      envBig { st with clock := clk }
                                      (ld :: lds)
                                      (ls, .val (extendDecEnv lenv' newEnv)) :=
                                    BigStepEvaluateDecs.consVal ck
                                      { st with clock := clk } st1 ls envBig ld
                                      lds newEnv (.val lenv') hdecBig hlds'
                                  have hgds' : BigStepEvaluateDecs ck
                                      (extendDecEnv (extendDecEnv
                                        (extendDecEnv (extendDecEnv lenv' newEnv)
                                          env) lenv) benvTail)
                                      ls gds (s2, rTail) := by
                                    rw [show extendDecEnv (extendDecEnv
                                        (extendDecEnv lenv' newEnv)
                                        (extendDecEnv env lenv))
                                        (collapseEnv benv cs) =
                                        extendDecEnv (extendDecEnv
                                          (extendDecEnv
                                            (extendDecEnv lenv' newEnv) env) lenv)
                                          (collapseEnv benv cs) by
                                      rw [Flapjack.SemanticPrimitivesProps.extendDecEnv_assoc
                                        (extendDecEnv lenv' newEnv) env lenv]] at hgds
                                    simpa [envNew, benvTail] using hgds
                                  have hctxt : EvaluateDecCtxt ck
                                      (collapseEnv benv cs) { st with clock := clk }
                                      (.cdlocalL lenv (ld :: lds) gds) env
                                      (s2, rTail) := by
                                    have hraw := EvaluateDecCtxt.cdlocalLOk ck
                                      (collapseEnv benv cs)
                                      { st with clock := clk } lenv env
                                      (extendDecEnv lenv' newEnv) (ld :: lds) gds
                                      ls s2 rTail ?_ ?_
                                    · simpa [envBig, envNew, benvTail] using hraw
                                    · simpa [envNew, benvTail] using hdecsFull
                                    · simpa [envNew, benvTail] using hgds'
                                  refine EvaluateDecState.env ck benv st clk
                                    (.cdlocalL lenv (ld :: lds) gds :: cs) env
                                    res ?_
                                  refine EvaluateDecCtxts.cons ck benv
                                    { st with clock := clk } s2
                                    (.cdlocalL lenv (ld :: lds) gds) cs env
                                    rTail res hctxt hrest
          | cdlocalG lenv genv gds =>
              cases gds with
              | nil =>
                  simp only [smallDeclStep, smallDeclContinue] at hstep
                  cases hstep
                  cases hEval with
                  | env _ clk _ _ _ hctxtsRest =>
                      let envR := extendDecEnv env genv
                      have hctxts' : EvaluateDecCtxts ck benv
                          { st with clock := clk } dcs' (.val envR) res := by
                        simpa [envR] using hctxtsRest
                      refine EvaluateDecState.env ck benv st clk
                        (.cdlocalG lenv genv [] :: dcs') env res ?_
                      refine EvaluateDecCtxts.cons ck benv
                        { st with clock := clk } { st with clock := clk }
                        (.cdlocalG lenv genv []) dcs' env
                        (.val envR) res ?_ ?_
                      · let benvTail := collapseEnv benv dcs'
                        have hgds := BigStepEvaluateDecs.nil ck
                          (extendDecEnv (extendDecEnv (extendDecEnv env genv)
                            lenv) benvTail) { st with clock := clk }
                        have hraw := EvaluateDecCtxt.cdlocalG ck
                          (collapseEnv benv dcs') { st with clock := clk }
                          lenv genv env [] { st with clock := clk }
                          (.val emptyDecEnv) hgds
                        simpa [envR, benvTail, combineDecResultVal,
                          extendDecEnvEmptyDecEnv] using hraw
                      · exact hctxts'
              | cons gd gds =>
                  simp only [smallDeclStep, smallDeclContinue] at hstep
                  cases hstep
                  cases hEval with
                  | decl _ st1 clk _ _ r _ hdec hctxtsTarget =>
                      cases r with
                      | err err =>
                          have hresEq := (evaluateDecCtxtsRerr ck benv st1
                            (.cdlocalG lenv (extendDecEnv env genv) gds :: cs)
                            err res).mp hctxtsTarget
                          subst hresEq
                          let benvTail := collapseEnv benv cs
                          let envBig := extendDecEnv
                            (extendDecEnv (extendDecEnv env genv) lenv) benvTail
                          have hdecBig : BigStepEvaluateDec ck envBig
                              { st with clock := clk } gd (st1, .err err) := by
                            simpa [envBig, benvTail, collapseEnv] using hdec
                          have hdecsFull : BigStepEvaluateDecs ck envBig
                              { st with clock := clk } (gd :: gds)
                              (st1, .err err) :=
                            BigStepEvaluateDecs.consErr ck
                              { st with clock := clk } st1 envBig gd gds err hdecBig
                          have hctxt : EvaluateDecCtxt ck
                              (collapseEnv benv cs) { st with clock := clk }
                              (.cdlocalG lenv genv (gd :: gds)) env
                              (st1, .err err) := by
                            have hraw := EvaluateDecCtxt.cdlocalG ck
                              (collapseEnv benv cs) { st with clock := clk }
                              lenv genv env (gd :: gds) st1 (.err err) hdecsFull
                            simpa [envBig, benvTail, combineDecResult] using hraw
                          refine EvaluateDecState.env ck benv st clk
                            (.cdlocalG lenv genv (gd :: gds) :: cs) env
                            (st1, .err err) ?_
                          refine EvaluateDecCtxts.cons ck benv
                            { st with clock := clk } st1
                            (.cdlocalG lenv genv (gd :: gds)) cs env
                            (.err err) (st1, .err err) hctxt ?_
                          exact EvaluateDecCtxts.err ck benv st1 cs err
                      | val newEnv =>
                          cases hctxtsTarget with
                          | cons _ s2 _ _ _ rTail _ hctxtTarget hrest =>
                              cases hctxtTarget with
                              | cdlocalG _ _ _ _ _ r1 hgds =>
                                  let benvTail := collapseEnv benv cs
                                  let envNew := extendDecEnv env genv
                                  let envBig := extendDecEnv
                                    (extendDecEnv envNew lenv) benvTail
                                  have hdecBig : BigStepEvaluateDec ck envBig
                                      { st with clock := clk } gd
                                      (st1, .val newEnv) := by
                                    simpa [envBig, envNew, benvTail, collapseEnv]
                                      using hdec
                                  have hgds' : BigStepEvaluateDecs ck
                                      (extendDecEnv newEnv envBig) st1 gds
                                      (s2, r1) := by
                                    rw [show extendDecEnv newEnv envBig =
                                        extendDecEnv (extendDecEnv
                                          (extendDecEnv newEnv envNew) lenv)
                                          benvTail by
                                      simp [envBig, benvTail,
                                        Flapjack.SemanticPrimitivesProps.extendDecEnv_assoc]]
                                    simpa [envNew, benvTail] using hgds
                                  have hgdsFull : BigStepEvaluateDecs ck
                                      envBig { st with clock := clk }
                                      (gd :: gds)
                                      (s2, combineDecResult newEnv r1) :=
                                    BigStepEvaluateDecs.consVal ck
                                      { st with clock := clk } st1 s2 envBig gd
                                      gds newEnv r1 hdecBig hgds'
                                  let rSource := combineDecResult envNew
                                    (combineDecResult newEnv r1)
                                  have hctxtSource : EvaluateDecCtxt ck
                                      (collapseEnv benv cs) { st with clock := clk }
                                      (.cdlocalG lenv genv (gd :: gds)) env
                                      (s2, rSource) := by
                                    have hraw := EvaluateDecCtxt.cdlocalG ck
                                      (collapseEnv benv cs)
                                      { st with clock := clk } lenv genv env
                                      (gd :: gds) s2
                                      (combineDecResult newEnv r1) hgdsFull
                                    simpa [envBig, envNew, benvTail, rSource]
                                      using hraw
                                  have hrEqR : rSource =
                                      combineDecResult
                                        (extendDecEnv newEnv envNew) r1 := by
                                    simp only [rSource]
                                    rw [combineDecResultCombine]
                                  have hrest' : EvaluateDecCtxts ck benv s2 cs
                                      rSource res := by
                                    rw [hrEqR]
                                    exact hrest
                                  refine EvaluateDecState.env ck benv st clk
                                    (.cdlocalG lenv genv (gd :: gds) :: cs) env
                                    res ?_
                                  refine EvaluateDecCtxts.cons ck benv
                                    { st with clock := clk } s2
                                    (.cdlocalG lenv genv (gd :: gds)) cs env
                                    rSource res hctxtSource hrest'

/-- HOL `small_dec_to_big_dec` (`bigSmallEquivScript.sml:2206-2214`).
    Proof-length note: HOL's proof is 2 lines; this port is 22 lines (about
    11x), because closure induction and the one-step backward application
    are written explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "small_dec_to_big_dec" 2206]
theorem smallDecToBigDec {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (dev : DeclEval)
      (dcs : DeclCtxt) (st' : State σ) (dev' : DeclEval)
      (dcs' : DeclCtxt) (ck : Bool)
      (r : State σ × Result (SemEnv Value) Value),
      Relation.ReflTransGen (smallDeclStepReln env) (st, dev, dcs)
          (st', dev', dcs') →
        EvaluateDecState ck env (st', dev', dcs') r →
          EvaluateDecState ck env (st, dev, dcs) r := by
  intro env st dev dcs st' dev' dcs' ck r hrtc hEval
  let P : SmallDeclState σ → SmallDeclState σ → Prop :=
    fun a b => ∀ (ck : Bool) (r : State σ × Result (SemEnv Value) Value),
      EvaluateDecState ck env b r → EvaluateDecState ck env a r
  have hP : ∀ a b,
      Relation.ReflTransGen (smallDeclStepReln env) a b → P a b := by
    intro a b h
    induction h with
    | refl =>
        intro ck r hE
        exact hE
    | @tail mid last hrtc hstep ih =>
        intro ck r hE
        rcases mid with ⟨stm, devm, dcsm⟩
        rcases last with ⟨stl, devl, dcsl⟩
        have hstep' : smallDeclStep env (stm, devm, dcsm) =
            .dstep (stl, devl, dcsl) := by
          simpa [smallDeclStepReln] using hstep
        have hmid := oneStepBackwardDec env stm devm dcsm stl devl dcsl ck r
          ⟨hstep', hE⟩
        exact ih ck r hmid
  exact hP (st, dev, dcs) (st', dev', dcs') hrtc ck r hEval

private theorem evaluateDecCtxtsNil {σ : Type} {ck : Bool}
    {benv : SemEnv Value} {s : State σ}
    {res : Result (SemEnv Value) Value}
    {r : State σ × Result (SemEnv Value) Value}
    (h : EvaluateDecCtxts ck benv s [] res r) :
    r = (s, res) := by
  cases h with
  | nil => rfl
  | err => rfl

/-- HOL `evaluate_dec_state_no_ctxt`
    (`bigSmallEquivScript.sml:2216-2224`).
    Proof-length note: HOL's proof is 4 lines; this port is 17 lines with the
    private `evaluateDecCtxtsNil` helper counted (about 4.2x), because the
    empty-context and declaration constructors are expanded explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_dec_state_no_ctxt" 2216]
theorem evaluateDecStateNoCtxt {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (d : Dec)
      (r : State σ × Result (SemEnv Value) Value),
      EvaluateDecState ck env (st, .decl d, []) r ↔
        ∃ clk : Nat, BigStepEvaluateDec ck env { st with clock := clk } d r := by
  intro ck env st d r
  constructor
  · intro h
    cases h with
    | decl _ _ clk _ _ _ _ hdec hctxts =>
        rename_i st_res rdec
        have hres := evaluateDecCtxtsNil hctxts
        rw [hres]
        exact ⟨clk, by simpa [collapseEnv] using hdec⟩
  · rintro ⟨clk, hdec⟩
    rcases r with ⟨st', res⟩
    exact EvaluateDecState.decl ck env st st' clk d [] res (st', res)
      (by simpa [collapseEnv] using hdec)
      (EvaluateDecCtxts.nil ck env st' res)

private theorem doAppEvalNone {σ : Type}
    (state : Store Value × HolFfiState σ) (vs : List Value) :
    doApp state .eval vs = none := by
  simp [doApp, doAppNumericCore, doAppBasic]

/-- HOL `evaluate_match_T_total`
    (`bigSmallEquivScript.sml:2226-2233`).
    Proof-length note: HOL's proof is 4 lines; this port is 26 lines (about
    6.5x), because each match-list constructor and pattern-check case is
    written explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_match_T_total" 2226]
theorem evaluateMatchTTotal {σ : Type} :
    ∀ (pes : List (Pat × AstHOL.Exp)) (env : SemEnv Value)
      (s : State σ) (v err : Value),
      ∃ r : State σ × Result Value Value,
        BigStepEvaluateMatch true env s v pes err r := by
  intro pes
  induction pes with
  | nil =>
      intro env s v err
      exact ⟨(s, .err (.raise err)),
        BigStepEvaluateMatch.nil true env v err s⟩
  | cons head tail ih =>
      rcases head with ⟨p, e⟩
      intro env s v err
      by_cases hdistinct : (patBindings p).Nodup
      · cases hpm : pmatch env.c s.refs p v [] with
        | «match» env' =>
            obtain ⟨s', r, heval⟩ := bigClockedTotal s
              { env with v := nsAppend (alistToNs env') env.v } e
            exact ⟨(s', r), BigStepEvaluateMatch.consMatch true env env' v p
              tail e (s', r) err s hdistinct hpm heval⟩
        | noMatch =>
            obtain ⟨r, htail⟩ := ih env s v err
            exact ⟨r, BigStepEvaluateMatch.consNoMatch true env v p e tail
              r s err hdistinct hpm htail⟩
        | typeError =>
            exact ⟨(s, .err (.abort .typeError)),
              BigStepEvaluateMatch.consTypeError true env v p e tail s err hpm⟩
      · exact ⟨(s, .err (.abort .typeError)),
          BigStepEvaluateMatch.consBadBindings true env v p e tail s err
            hdistinct⟩

/-- HOL `evaluate_ctxt_T_total`
    (`bigSmallEquivScript.sml:2235-2293`).
    Proof-length note: HOL's proof is 55 lines; this port is 204 lines (about
    3.7x), because each context-frame constructor and its total result
    witness are written out explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_ctxt_T_total" 2235]
theorem evaluateCtxtTTotal {σ : Type} :
    ∀ (env : SemEnv Value) (s : State σ) (c : SmallCtxtFrame) (v : Value),
      ∃ r : State σ × Result Value Value,
        EvaluateCtxt true env s c v r := by
  intro env s c v
  cases c with
  | craise _ =>
      exact ⟨(s, .err (.raise v)), EvaluateCtxt.craise true env s v⟩
  | chandle _ pes =>
      exact ⟨(s, .val v), EvaluateCtxt.chandle true env pes s v⟩
  | capp op vs1 _ es =>
      obtain ⟨rlist, hlist⟩ := bigClockedListTotal es env s
      rcases rlist with ⟨s2, resList⟩
      cases resList with
      | err err =>
          exact ⟨(s2, .err err),
            EvaluateCtxt.appErr true env op es v vs1 s s2 err hlist⟩
      | val vs2 =>
          by_cases hfun : BigStepOpClass op .funApp
          · cases hdo : doOpApp (vs2.reverse ++ [v] ++ vs1) with
            | none =>
                exact ⟨(s2, .err (.abort .typeError)),
                  EvaluateCtxt.appFunAppNone true env op es v vs1 vs2 s s2
                    hlist hdo hfun⟩
            | some pair =>
                rcases pair with ⟨env', e⟩
                by_cases hzero : s2.clock = 0
                · exact ⟨(s2, .err (.abort .timeoutError)),
                    EvaluateCtxt.appFunAppTimeout env op es v vs1 vs2 env' e
                      s s2 hlist hdo hzero hfun⟩
                · obtain ⟨s3, r3, heval⟩ := bigClockedTotal
                    { s2 with clock := s2.clock - 1 } env' e
                  exact ⟨(s3, r3),
                    EvaluateCtxt.appFunApp true env op es v vs1 vs2 env' e
                      s s2 (s3, r3) hlist hdo (fun _ => hzero) hfun heval⟩
          · by_cases hsimple : BigStepOpClass op .simple
            · cases hdo : doApp (s2.refs, s2.ffi) op
                  (vs2.reverse ++ [v] ++ vs1) with
              | none =>
                  have hbad := (opClass11 op).1 hsimple
                  exact ⟨(s2, .err (.abort .typeError)),
                    EvaluateCtxt.appBad true env op es v vs1 vs2 s s2
                      ⟨hbad.2, hbad.1⟩ hlist hdo⟩
              | some result =>
                  rcases result with ⟨⟨newRefs, newFfi⟩, res⟩
                  exact ⟨({ s2 with ffi := newFfi, refs := newRefs }, res),
                    EvaluateCtxt.appSimple true env op es v vs1 vs2 s s2
                      newRefs newFfi res hsimple hlist hdo⟩
            · by_cases hforce : BigStepOpClass op .force
              · cases hdest : destThunk (vs2.reverse ++ [v] ++ vs1) s2.refs with
                | badRef =>
                    exact ⟨(s2, .err (.abort .typeError)),
                      EvaluateCtxt.appForceBad true env op es v vs1 vs2 s s2
                        v hforce hlist (Or.inl hdest)⟩
                | notThunk =>
                    exact ⟨(s2, .err (.abort .typeError)),
                      EvaluateCtxt.appForceBad true env op es v vs1 vs2 s s2
                        v hforce hlist (Or.inr (Or.inl hdest))⟩
                | isThunk mode f =>
                    cases mode with
                    | evaluated =>
                        exact ⟨(s2, .val f),
                          EvaluateCtxt.appForceEvaluated true env op es v f vs1
                            vs2 s s2 hforce hlist hdest⟩
                    | notEvaluated =>
                        cases happ : doOpApp [f, .conv none []] with
                        | none =>
                            exact ⟨(s2, .err (.abort .typeError)),
                              EvaluateCtxt.appForceBad true env op es v vs1 vs2
                                s s2 f hforce hlist
                                (Or.inr (Or.inr ⟨hdest, happ⟩))⟩
                        | some pair =>
                            rcases pair with ⟨env', e⟩
                            by_cases hzero : s2.clock = 0
                            · exact ⟨(s2, .err (.abort .timeoutError)),
                                EvaluateCtxt.appForceTimeout env op es v vs1 vs2
                                  s s2 f (env', e) hforce hlist hdest happ
                                  hzero⟩
                            · obtain ⟨s3, r3, heval⟩ := bigClockedTotal
                                { s2 with clock := s2.clock - 1 } env' e
                              cases r3 with
                              | err err =>
                                  exact ⟨(s3, .err err),
                                    EvaluateCtxt.appForceErr true env op es v
                                      vs1 vs2 s s2 f env' e s3 err hforce hlist
                                      hdest happ (fun _ => hzero) heval⟩
                              | val vsPrime =>
                                  cases hup : updateThunk
                                      (vs2.reverse ++ [v] ++ vs1) s3.refs
                                      [vsPrime] with
                                  | none =>
                                      exact ⟨(s3, .err (.abort .typeError)),
                                        EvaluateCtxt.appForceUpdateNone true env op
                                          es v vs1 vs2 s s2 f env' e s3
                                          vsPrime hforce hlist hdest happ
                                          (fun _ => hzero) heval hup⟩
                                  | some refs =>
                                      exact ⟨({ s3 with refs := refs },
                                          .val vsPrime),
                                        EvaluateCtxt.appForceUpdateSome true env op
                                          es v vs1 vs2 s s2 f env' e s3
                                          vsPrime refs hforce hlist hdest happ
                                          (fun _ => hzero) heval hup⟩
              · have hnone : doApp (s2.refs, s2.ffi) op
                    (vs2.reverse ++ [v] ++ vs1) = none := by
                  cases op with
                  | eval =>
                      simp [doApp, doAppNumericCore, doAppBasic]
                  | thunkOp t =>
                      cases t with
                      | forceThunk =>
                          exact absurd BigStepOpClass.forceThunk hforce
                      | allocThunk _ =>
                          exact absurd (BigStepOpClass.thunkSimple _
                            (by simp)) hsimple
                      | updateThunk _ =>
                          exact absurd (BigStepOpClass.thunkSimple _
                            (by simp)) hsimple
                  | opapp => exact absurd BigStepOpClass.opapp hfun
                  | _ =>
                      exfalso
                      grind [BigStepOpClass]
                exact ⟨(s2, .err (.abort .typeError)),
                  EvaluateCtxt.appBad true env op es v vs1 vs2 s s2
                    ⟨hfun, hforce⟩ hlist hnone⟩
  | cforce loc =>
      cases hdest : destThunk [v] s.refs with
      | badRef =>
          exact ⟨(s, .err (.abort .typeError)),
            EvaluateCtxt.forceBad true env s loc v .evaluated v
              (Or.inl hdest)⟩
      | notThunk =>
          cases hassign : storeAssign loc (.thunk .evaluated v) s.refs with
          | none =>
              exact ⟨(s, .err (.abort .typeError)),
                EvaluateCtxt.forceBad true env s loc v .evaluated v
                  (Or.inr (Or.inr ⟨hdest, hassign⟩))⟩
          | some refs =>
              exact ⟨({ s with refs := refs }, .val v),
                EvaluateCtxt.forceOk true env s loc v refs hdest hassign⟩
      | isThunk mode f =>
          exact ⟨(s, .err (.abort .typeError)),
            EvaluateCtxt.forceBad true env s loc v mode f
              (Or.inr (Or.inl hdest))⟩
  | clog lop _ e2 =>
      cases hlog : doLog lop v e2 with
      | none =>
          exact ⟨(s, .err (.abort .typeError)),
            EvaluateCtxt.logNone true env lop e2 s v hlog⟩
      | some x =>
          cases x with
          | exp e' =>
              obtain ⟨s', r, heval⟩ := bigClockedTotal s env e'
              exact ⟨(s', r), EvaluateCtxt.logExp true env lop e2 e' s v
                (s', r) hlog heval⟩
          | val v' =>
              exact ⟨(s, .val v'),
                EvaluateCtxt.logVal true env lop e2 s v v' hlog⟩
  | cif _ e2 e3 =>
      cases hif : doIf v e2 e3 with
      | none =>
          exact ⟨(s, .err (.abort .typeError)),
            EvaluateCtxt.ifNone true env e2 e3 s v hif⟩
      | some e' =>
          obtain ⟨s', r, heval⟩ := bigClockedTotal s env e'
          exact ⟨(s', r), EvaluateCtxt.ifExp true env e2 e3 e' s v
            (s', r) hif heval⟩
  | cmatCheck _ pes errV =>
      obtain ⟨rm, hmatch⟩ := evaluateMatchTTotal pes env s v errV
      by_cases hcan : canPmatchAll env.c s.refs (pes.map Prod.fst) v = true
      · exact ⟨rm, EvaluateCtxt.matCheck true env pes errV s v rm hmatch hcan⟩
      · exact ⟨(s, .err (.abort .typeError)),
          EvaluateCtxt.matCheckFail true env pes errV s v hcan⟩
  | cmat _ pes errV =>
      obtain ⟨rm, hmatch⟩ := evaluateMatchTTotal pes env s v errV
      exact ⟨rm, EvaluateCtxt.mat true env pes errV s v rm hmatch⟩
  | clet n _ e2 =>
      obtain ⟨s', r, heval⟩ := bigClockedTotal s
        { env with v := nsOptBind n v env.v } e2
      exact ⟨(s', r), EvaluateCtxt.letExp true env n e2 s v
        (s', r) heval⟩
  | ccon cn vs _ es =>
      cases hcheck : doConCheck env.c cn (vs.length + es.length + 1) with
      | false =>
          have hbad : ¬ doConCheck env.c cn (vs.length + es.length + 1) = true := by
            rw [hcheck]
            decide
          exact ⟨(s, .err (.abort .typeError)),
            EvaluateCtxt.conBad true env cn es s v vs hbad⟩
      | true =>
          obtain ⟨rlist, hlist⟩ := bigClockedListTotal es env s
          rcases rlist with ⟨s2, resList⟩
          cases resList with
          | err err =>
              exact ⟨(s2, .err err),
                EvaluateCtxt.conErr true env cn es s s2 v vs err hcheck hlist⟩
          | val vs' =>
              obtain ⟨v', hbuild⟩ :=
                Flapjack.SemanticPrimitivesProps.doConCheck_buildConv env.c cn
                  (vs'.reverse ++ [v] ++ vs) (vs.length + es.length + 1)
                  hcheck
              exact ⟨(s2, .val v'),
                EvaluateCtxt.conOk true env cn es s s2 v v' vs vs'
                  hcheck hbuild hlist⟩
  | ctannot _ t =>
      exact ⟨(s, .val v), EvaluateCtxt.ctannot true env s t v⟩
  | clannot _ l =>
      exact ⟨(s, .val v), EvaluateCtxt.clannot true env s l v⟩

/-- HOL `evaluate_ctxts_T_total`
    (`bigSmallEquivScript.sml:2295-2305`).
    Proof-length note: HOL's proof is 7 lines; this port is 40 lines (about
    5.7x), because the empty list, value and error result cases are written
    out separately. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_ctxts_T_total" 2295]
theorem evaluateCtxtsTTotal {σ : Type} :
    ∀ (cs : List SmallCtxt) (s : State σ)
      (res : Result Value Value),
      ∃ r : State σ × Result Value Value,
        EvaluateCtxts true s cs res r := by
  intro cs
  induction cs with
  | nil =>
      intro s res
      exact ⟨(s, res), EvaluateCtxts.nil true s res⟩
  | cons frame rest ih =>
      rcases frame with ⟨c, env⟩
      intro s res
      cases res with
      | val v =>
          obtain ⟨r1, hctxt⟩ := evaluateCtxtTTotal env s c v
          rcases r1 with ⟨s2, res2⟩
          obtain ⟨r2, hrest⟩ := ih s2 res2
          exact ⟨r2, EvaluateCtxts.cons true env s s2 c v rest res2 r2
            hctxt hrest⟩
      | err err =>
          by_cases hch : ∃ pes, c = .chandle () pes
          · rcases hch with ⟨pes, rfl⟩
            cases err with
            | raise v =>
                by_cases hcan : canPmatchAll env.c s.refs (pes.map Prod.fst) v =
                    true
                · obtain ⟨rm, hmatch⟩ := evaluateMatchTTotal pes env s v v
                  rcases rm with ⟨s', res1⟩
                  obtain ⟨r2, hrest⟩ := ih s' res1
                  exact ⟨r2, EvaluateCtxts.handleMatch true env pes s s' v
                    res1 rest r2 hmatch hcan hrest⟩
                · obtain ⟨r2, hrest⟩ := ih s (.err (.abort .typeError))
                  exact ⟨r2, EvaluateCtxts.handleNoMatch true env pes s v
                    rest r2 hcan hrest⟩
            | abort a =>
                obtain ⟨r2, hrest⟩ := ih s (.err (.abort a))
                exact ⟨r2, EvaluateCtxts.err true env s (.chandle () pes)
                  rest (.abort a) r2 hrest
                  (Or.inr (fun v hv => by cases hv))⟩
          · have hnot : (∀ pes : List (Pat × AstHOL.Exp),
                c ≠ .chandle () pes) ∨ (∀ v : Value, err ≠ .raise v) :=
              Or.inl (fun pes hp => hch ⟨pes, hp⟩)
            obtain ⟨r2, hrest⟩ := ih s (.err err)
            exact ⟨r2, EvaluateCtxts.err true env s c rest err r2 hrest hnot⟩

/-- HOL `evaluate_state_T_total`
    (`bigSmallEquivScript.sml:2307-2313`).
    Proof-length note: HOL's proof is 3 lines; this port is 19 lines (about
    6.3x), because the expression, value and exception cases construct the
    total witnesses explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_state_T_total" 2307]
theorem evaluateStateTTotal {σ : Type} :
    ∀ (env : SemEnv Value) (s : State σ) (ev : ExpValExn)
      (cs : List SmallCtxt),
      ∃ r : State σ × Result Value Value,
        EvaluateState true (env, s, ev, cs) r := by
  intro env s ev cs
  cases ev with
  | exp e =>
      obtain ⟨s', res, heval⟩ := bigClockedTotal s env e
      obtain ⟨bv, hctxts⟩ := evaluateCtxtsTTotal cs s' res
      have heval' : BigStepEvaluate true env { s with clock := s.clock } e
          (s', res) := by
        rw [withSameClock s]
        exact heval
      exact ⟨bv, EvaluateState.exp true env s s' s.clock e cs res bv
        heval' hctxts⟩
  | val v =>
      obtain ⟨bv, hctxts⟩ := evaluateCtxtsTTotal cs { s with clock := 0 }
        (.val v)
      exact ⟨bv, EvaluateState.val true env s 0 v cs bv hctxts⟩
  | exn v =>
      obtain ⟨bv, hctxts⟩ := evaluateCtxtsTTotal cs { s with clock := 0 }
        (.err (.raise v))
      exact ⟨bv, EvaluateState.exn true env s 0 v cs bv hctxts⟩

/-- HOL `evaluate_dec_ctxt_T_total`
    (`bigSmallEquivScript.sml:2315-2321`).
    Proof-length note: HOL's proof is 3 lines; this port is 31 lines (about
    10.3x), because the three declaration-context frames and their nested
    success/error cases are written out explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_dec_ctxt_T_total" 2315]
theorem evaluateDecCtxtTTotal {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (dc : DeclCtxtFrame)
      (env' : SemEnv Value),
      ∃ r : State σ × Result (SemEnv Value) Value,
        EvaluateDecCtxt true env st dc env' r := by
  intro env st dc env'
  cases dc with
  | cdmod mn env0 ds =>
      obtain ⟨r, hdecs⟩ := bigClockedDecsTotal ds
        (extendDecEnv (extendDecEnv env' env0) env) st
      rcases r with ⟨s', res⟩
      exact ⟨(s', liftDecResult mn
          (combineDecResult (extendDecEnv env' env0) res)),
        EvaluateDecCtxt.cdmod true env st mn env0 env' ds s' res hdecs⟩
  | cdlocalL lenv lds gds =>
      obtain ⟨r, hlds⟩ := bigClockedDecsTotal lds
        (extendDecEnv (extendDecEnv env' lenv) env) st
      rcases r with ⟨ls, res⟩
      cases res with
      | err err =>
          exact ⟨(ls, .err err),
            EvaluateDecCtxt.cdlocalLErr true env st lenv env' lds gds ls err
              hlds⟩
      | val lenv' =>
          obtain ⟨r2, hgds⟩ := bigClockedDecsTotal gds
            (extendDecEnv (extendDecEnv (extendDecEnv lenv' env') lenv) env) ls
          rcases r2 with ⟨gs, rres⟩
          exact ⟨(gs, rres),
            EvaluateDecCtxt.cdlocalLOk true env st lenv env' lenv' lds gds ls
              gs rres hlds hgds⟩
  | cdlocalG lenv genv gds =>
      obtain ⟨r, hgds⟩ := bigClockedDecsTotal gds
        (extendDecEnv (extendDecEnv (extendDecEnv env' genv) lenv) env) st
      rcases r with ⟨gs, res⟩
      exact ⟨(gs, combineDecResult (extendDecEnv env' genv) res),
        EvaluateDecCtxt.cdlocalG true env st lenv genv env' gds gs res hgds⟩

/-- HOL `evaluate_dec_ctxts_T_total`
    (`bigSmallEquivScript.sml:2323-2331`).
    Proof-length note: HOL's proof is 5 lines; this port is 18 lines (about
    3.6x), because the list induction and the value/error constructors are
    written explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_dec_ctxts_T_total" 2323]
theorem evaluateDecCtxtsTTotal {σ : Type} :
    ∀ (dcs : List DeclCtxtFrame) (env : SemEnv Value) (st : State σ)
      (res : Result (SemEnv Value) Value),
      ∃ r : State σ × Result (SemEnv Value) Value,
        EvaluateDecCtxts true env st dcs res r := by
  intro dcs
  induction dcs with
  | nil =>
      intro env st res
      exact ⟨(st, res), EvaluateDecCtxts.nil true env st res⟩
  | cons c cs ih =>
      intro env st res
      cases res with
      | val e =>
          obtain ⟨r1, hctxt⟩ := evaluateDecCtxtTTotal (collapseEnv env cs)
            st c e
          rcases r1 with ⟨s2, r⟩
          obtain ⟨r2, hrest⟩ := ih env s2 r
          exact ⟨r2, EvaluateDecCtxts.cons true env st s2 c cs e r r2
            hctxt hrest⟩
      | err e =>
          exact ⟨(st, .err e),
            EvaluateDecCtxts.err true env st (c :: cs) e⟩

/-- HOL `evaluate_dec_state_T_total`
    (`bigSmallEquivScript.sml:2333-2351`).
    Proof-length note: HOL's proof is 15 lines; this port is 45 lines (about
    3x), because each declaration-evaluation constructor and pattern-match
    outcome is written out explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_dec_state_T_total" 2333]
theorem evaluateDecStateTTotal {σ : Type} :
    ∀ (env : SemEnv Value)
      (s : State σ × DeclEval × List DeclCtxtFrame),
      ∃ r : State σ × Result (SemEnv Value) Value,
        EvaluateDecState true env s r := by
  intro env s
  rcases s with ⟨st, dev, dcs⟩
  cases dev with
  | decl d =>
      obtain ⟨rdec, hdec⟩ := bigClockedDecTotal (collapseEnv env dcs) st d
      rcases rdec with ⟨st1, res⟩
      obtain ⟨r2, hctxts⟩ := evaluateDecCtxtsTTotal dcs env st1 res
      have hdec' : BigStepEvaluateDec true (collapseEnv env dcs)
          { st with clock := st.clock } d (st1, res) := by
        rw [withSameClock st]
        exact hdec
      exact ⟨r2, EvaluateDecState.decl true env st st1 st.clock d dcs res
        r2 hdec' hctxts⟩
  | expVal env0 ev cs locs pat =>
      obtain ⟨rstate, hstate⟩ := evaluateStateTTotal env0 st ev cs
      rcases rstate with ⟨st1, res⟩
      cases res with
      | err err =>
          exact ⟨(st1, .err err),
            EvaluateDecState.expValErr true env st st1 env0 ev cs locs pat
              dcs err hstate⟩
      | val v =>
          by_cases hdistinct : (patBindings pat).Nodup
          · cases hpm : pmatch (collapseEnv env dcs).c st1.refs pat v [] with
            | typeError =>
                exact ⟨(st1, .err (.abort .typeError)),
                  EvaluateDecState.expValMatchTypeError true env st st1 env0
                    ev cs locs pat dcs v hstate (fun _ => hpm)⟩
            | noMatch =>
                exact ⟨(st1, .err (.raise bindExnV)),
                  EvaluateDecState.expValNoMatch true env st st1 env0 ev cs
                    locs pat dcs v hstate hdistinct hpm⟩
            | «match» newVals =>
                obtain ⟨r2, hctxts⟩ := evaluateDecCtxtsTTotal dcs env st1
                  (.val { v := alistToNs newVals, c := nsEmpty })
                exact ⟨r2,
                  EvaluateDecState.expValMatch true env st st1 env0 ev cs
                    locs pat dcs v newVals r2 hstate hdistinct hpm hctxts⟩
          · exact ⟨(st1, .err (.abort .typeError)),
              EvaluateDecState.expValMatchTypeError true env st st1 env0 ev cs
                locs pat dcs v hstate (fun hd => absurd hd hdistinct)⟩
  | env env0 =>
      obtain ⟨r2, hctxts⟩ := evaluateDecCtxtsTTotal dcs env
        { st with clock := 0 } (.val env0)
      exact ⟨r2, EvaluateDecState.env true env st 0 dcs env0 r2 hctxts⟩

private theorem bigEvalIoMono {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (e : AstHOL.Exp)
      (r : State σ × Result Value Value),
      BigStepEvaluate ck env st e r → ioEventsMonoHOL st.ffi r.1.ffi :=
  (bigEvaluateIoEventsMono (σ := σ)).1

private theorem bigListIoMono {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ)
      (es : List AstHOL.Exp) (r : State σ × Result (List Value) Value),
      BigStepEvaluateList ck env st es r →
        ioEventsMonoHOL st.ffi r.1.ffi :=
  (bigEvaluateIoEventsMono (σ := σ)).2.1

private theorem bigMatchIoMono {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err : Value)
      (r : State σ × Result Value Value),
      BigStepEvaluateMatch ck env st v pes err r →
        ioEventsMonoHOL st.ffi r.1.ffi :=
  (bigEvaluateIoEventsMono (σ := σ)).2.2

private theorem decIoMono {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (d : Dec)
      (r : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDec ck env st d r → ioEventsMonoHOL st.ffi r.1.ffi :=
  (evaluateDecIoEventsMono (σ := σ)).1

private theorem decsIoMono {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (ds : List Dec)
      (r : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDecs ck env st ds r → ioEventsMonoHOL st.ffi r.1.ffi :=
  (evaluateDecIoEventsMono (σ := σ)).2

private theorem stateClockDecFfi {σ : Type} (ck : Bool) (s : State σ) :
    (if ck = true then ({ s with clock := s.clock - 1 } : State σ)
      else s).ffi = s.ffi := by
  cases ck
  all_goals rfl

private theorem stateClockUpdateFfi {σ : Type} (s : State σ) (clk : Nat) :
    ({ s with clock := clk } : State σ).ffi = s.ffi := rfl

private theorem bigEvalIoMonoPair {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (e : AstHOL.Exp)
      (st' : State σ) (res : Result Value Value),
      BigStepEvaluate ck env st e (st', res) →
        ioEventsMonoHOL st.ffi st'.ffi :=
  fun ck env st e st' res h => bigEvalIoMono ck env st e (st', res) h

private theorem bigEvalIoMonoClock {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (e : AstHOL.Exp)
      (st' : State σ) (res : Result Value Value),
      BigStepEvaluate ck env
        (if ck then { st with clock := st.clock - 1 } else st) e (st', res) →
        ioEventsMonoHOL st.ffi st'.ffi := by
  intro ck env st e st' res h
  have h' := bigEvalIoMono ck env
    (if ck then { st with clock := st.clock - 1 } else st) e (st', res) h
  simpa [stateClockDecFfi] using h'

private theorem bigEvalIoMonoClockR {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (e : AstHOL.Exp)
      (r : State σ × Result Value Value),
      BigStepEvaluate ck env
        (if ck then { st with clock := st.clock - 1 } else st) e r →
        ioEventsMonoHOL st.ffi r.1.ffi := by
  intro ck env st e r h
  have h' := bigEvalIoMono ck env
    (if ck then { st with clock := st.clock - 1 } else st) e r h
  simpa [stateClockDecFfi] using h'

private theorem bigEvalIoMonoClockParam {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (clk : Nat)
      (e : AstHOL.Exp) (st' : State σ) (res : Result Value Value),
      BigStepEvaluate ck env { st with clock := clk } e (st', res) →
        ioEventsMonoHOL st.ffi st'.ffi := by
  intro ck env st clk e st' res h
  have h' := bigEvalIoMonoPair ck env { st with clock := clk } e st' res h
  simpa [stateClockUpdateFfi] using h'

private theorem bigListIoMonoPair {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ)
      (es : List AstHOL.Exp) (st' : State σ)
      (res : Result (List Value) Value),
      BigStepEvaluateList ck env st es (st', res) →
        ioEventsMonoHOL st.ffi st'.ffi :=
  fun ck env st es st' res h => bigListIoMono ck env st es (st', res) h

private theorem bigMatchIoMonoPair {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err : Value)
      (st' : State σ) (res : Result Value Value),
      BigStepEvaluateMatch ck env st v pes err (st', res) →
        ioEventsMonoHOL st.ffi st'.ffi :=
  fun ck env st v pes err st' res h =>
    bigMatchIoMono ck env st v pes err (st', res) h

private theorem decIoMonoPair {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (d : Dec)
      (st' : State σ) (res : Result (SemEnv Value) Value),
      BigStepEvaluateDec ck env st d (st', res) →
        ioEventsMonoHOL st.ffi st'.ffi :=
  fun ck env st d st' res h => decIoMono ck env st d (st', res) h

private theorem decIoMonoClockParam {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (clk : Nat)
      (d : Dec) (st' : State σ) (res : Result (SemEnv Value) Value),
      BigStepEvaluateDec ck env { st with clock := clk } d (st', res) →
        ioEventsMonoHOL st.ffi st'.ffi := by
  intro ck env st clk d st' res h
  have h' := decIoMonoPair ck env { st with clock := clk } d st' res h
  simpa [stateClockUpdateFfi] using h'

private theorem decsIoMonoPair {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (ds : List Dec)
      (st' : State σ) (res : Result (SemEnv Value) Value),
      BigStepEvaluateDecs ck env st ds (st', res) →
        ioEventsMonoHOL st.ffi st'.ffi :=
  fun ck env st ds st' res h => decsIoMono ck env st ds (st', res) h

/-- HOL `evaluate_ctxt_io_events_mono`
    (`bigSmallEquivScript.sml:2353-2362`).
    Proof-length note: HOL's proof is 4 lines; this port is 87 lines with the
    private `bigEvalIoMono`, `bigEvalIoMonoClock`, `bigEvalIoMonoClockR`,
    `bigListIoMono`, `bigListIoMonoPair`, `bigMatchIoMono` and
    `stateClockDecFfi` helpers counted (about 21.8x), because each of the 30
    context constructors is written out explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_ctxt_io_events_mono" 2353]
theorem evaluateCtxtIoEventsMono {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (c : SmallCtxtFrame)
      (v : Value) (r : State σ × Result Value Value),
      EvaluateCtxt ck env s c v r →
        ioEventsMonoHOL s.ffi r.1.ffi := by
  intro ck env s c v r h
  induction h
  close_cases leaving appFunApp appFunAppTimeout appFunAppNone appSimple
      appForceBad appForceEvaluated appForceTimeout appForceErr
      appForceUpdateNone appForceUpdateSome appBad appErr logExp ifExp mat
      matCheck letExp conOk conErr =>
    exact ioEventsMonoHOL_refl _
  case appFunApp ck env op es v vs1 vs2 env' e s1 s2 bv hlist happ hclock
      hclass heval =>
    have h1 : ioEventsMonoHOL s1.ffi s2.ffi :=
      bigListIoMonoPair ck env s1 es s2 (.val vs2) hlist
    have h2 : ioEventsMonoHOL s2.ffi bv.1.ffi :=
      bigEvalIoMonoClockR ck env' s2 e bv heval
    exact ioEventsMonoHOL_trans _ _ _ ⟨h1, h2⟩
  case appFunAppTimeout env op es v vs1 vs2 env' e s1 s2 hlist happ hclock
      hclass =>
    exact bigListIoMonoPair true env s1 es s2 (.val vs2) hlist
  case appFunAppNone ck env op es v vs1 vs2 s1 s2 hlist happ hclass =>
    exact bigListIoMonoPair ck env s1 es s2 (.val vs2) hlist
  case appSimple ck env op es v vs1 vs2 s1 s2 newRefs newFfi res hclass hlist
      happ =>
    have h1 : ioEventsMonoHOL s1.ffi s2.ffi :=
      bigListIoMonoPair ck env s1 es s2 (.val vs2) hlist
    have h2 : ioEventsMonoHOL s2.ffi newFfi :=
      Flapjack.EvaluateProps.doApp_ioEventsMono s2.refs s2.ffi op
        (vs2.reverse ++ [v] ++ vs1) newRefs newFfi res happ
    exact ioEventsMonoHOL_trans _ _ _ ⟨h1, h2⟩
  case appForceBad ck env op es v vs1 vs2 s1 s2 f hclass hlist hthunk =>
    exact bigListIoMonoPair ck env s1 es s2 (.val vs2) hlist
  case appForceEvaluated ck env op es v vsPrime vs1 vs2 s1 s2 hclass hlist
      hthunk =>
    exact bigListIoMonoPair ck env s1 es s2 (.val vs2) hlist
  case appForceTimeout env op es v vs1 vs2 s1 s2 f envE hclass hlist hthunk
      happ hclock =>
    exact bigListIoMonoPair true env s1 es s2 (.val vs2) hlist
  case appForceErr ck env op es v vs1 vs2 s1 s2 f env' e s3 err hclass hlist
      hthunk happ hclock heval =>
    have h1 : ioEventsMonoHOL s1.ffi s2.ffi :=
      bigListIoMonoPair ck env s1 es s2 (.val vs2) hlist
    have h2 : ioEventsMonoHOL s2.ffi s3.ffi :=
      bigEvalIoMonoClock ck env' s2 e s3 (.err err) heval
    exact ioEventsMonoHOL_trans _ _ _ ⟨h1, h2⟩
  case appForceUpdateNone ck env op es v vs1 vs2 s1 s2 f env' e s3 vsPrime
      hclass hlist hthunk happ hclock heval hupdate =>
    have h1 : ioEventsMonoHOL s1.ffi s2.ffi :=
      bigListIoMonoPair ck env s1 es s2 (.val vs2) hlist
    have h2 : ioEventsMonoHOL s2.ffi s3.ffi :=
      bigEvalIoMonoClock ck env' s2 e s3 (.val vsPrime) heval
    exact ioEventsMonoHOL_trans _ _ _ ⟨h1, h2⟩
  case appForceUpdateSome ck env op es v vs1 vs2 s1 s2 f env' e s3 vsPrime
      refs hclass hlist hthunk happ hclock heval hupdate =>
    have h1 : ioEventsMonoHOL s1.ffi s2.ffi :=
      bigListIoMonoPair ck env s1 es s2 (.val vs2) hlist
    have h2 : ioEventsMonoHOL s2.ffi s3.ffi :=
      bigEvalIoMonoClock ck env' s2 e s3 (.val vsPrime) heval
    exact ioEventsMonoHOL_trans _ _ _ ⟨h1, h2⟩
  case appBad ck env op es v vs1 vs2 s1 s2 hclass hlist happ =>
    exact bigListIoMonoPair ck env s1 es s2 (.val vs2) hlist
  case appErr ck env op es v vs s s' err hlist =>
    exact bigListIoMonoPair ck env s es s' (.err err) hlist
  case logExp ck env lop e2 e' s v bv hlog heval =>
    exact bigEvalIoMono ck env s e' bv heval
  case ifExp ck env e2 e3 e' s v bv hif heval =>
    exact bigEvalIoMono ck env s e' bv heval
  case mat ck env pes errV s v bv hmatch =>
    exact bigMatchIoMono ck env s v pes errV bv hmatch
  case matCheck ck env pes errV s v bv hmatch hcan =>
    exact bigMatchIoMono ck env s v pes errV bv hmatch
  case letExp ck env n e2 s v bv heval =>
    exact bigEvalIoMono ck { env with v := nsOptBind n v env.v } s e2 bv heval
  case conOk ck env cn es s1 s2 v v' vs vs' hcheck hbuild hlist =>
    exact bigListIoMonoPair ck env s1 es s2 (.val vs') hlist
  case conErr ck env cn es s s' v vs err hcheck hlist =>
    exact bigListIoMonoPair ck env s es s' (.err err) hlist

private theorem evaluateCtxtIoMonoPair {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (c : SmallCtxtFrame)
      (v : Value) (st' : State σ) (res : Result Value Value),
      EvaluateCtxt ck env st c v (st', res) →
        ioEventsMonoHOL st.ffi st'.ffi :=
  fun ck env st c v st' res h =>
    evaluateCtxtIoEventsMono ck env st c v (st', res) h

/-- HOL `evaluate_ctxts_io_events_mono`
    (`bigSmallEquivScript.sml:2364-2373`).
    Proof-length note: HOL's proof is 4 lines; this port is 21 lines with the
    private `bigMatchIoMono`, `bigMatchIoMonoPair` and
    `evaluateCtxtIoMonoPair` helpers counted (about 5.2x), because the
    context-list cases and transitive composition are explicit. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_ctxts_io_events_mono" 2364]
theorem evaluateCtxtsIoEventsMono {σ : Type} :
    ∀ (ck : Bool) (s : State σ) (cs : List SmallCtxt)
      (v : Result Value Value) (r : State σ × Result Value Value),
      EvaluateCtxts ck s cs v r →
        ioEventsMonoHOL s.ffi r.1.ffi := by
  intro ck s cs v r h
  induction h
  close_cases leaving cons handleMatch =>
    first
    | exact ioEventsMonoHOL_refl _
    | assumption
  case cons env s1 s2 c v cs res bv hctxt hrest ih =>
    have h1 : ioEventsMonoHOL s1.ffi s2.ffi :=
      evaluateCtxtIoMonoPair ck env s1 c v s2 res hctxt
    have h2 : ioEventsMonoHOL s2.ffi bv.1.ffi := ih
    exact ioEventsMonoHOL_trans _ _ _ ⟨h1, h2⟩
  case handleMatch env pes st s' v res1 cs res2 hmatch hcan hrest ih =>
    have h1 : ioEventsMonoHOL st.ffi s'.ffi :=
      bigMatchIoMonoPair ck env st v pes v s' res1 hmatch
    have h2 : ioEventsMonoHOL s'.ffi res2.1.ffi := ih
    exact ioEventsMonoHOL_trans _ _ _ ⟨h1, h2⟩

private theorem evaluateCtxtsIoMonoPair {σ : Type} :
    ∀ (ck : Bool) (st : State σ) (cs : List SmallCtxt)
      (v : Result Value Value) (st' : State σ) (res : Result Value Value),
      EvaluateCtxts ck st cs v (st', res) →
        ioEventsMonoHOL st.ffi st'.ffi :=
  fun ck st cs v st' res h =>
    evaluateCtxtsIoEventsMono ck st cs v (st', res) h

private theorem evaluateCtxtsIoMonoClock {σ : Type} :
    ∀ (ck : Bool) (st : State σ) (clk : Nat) (cs : List SmallCtxt)
      (v : Result Value Value) (r : State σ × Result Value Value),
      EvaluateCtxts ck { st with clock := clk } cs v r →
        ioEventsMonoHOL st.ffi r.1.ffi := by
  intro ck st clk cs v r h
  have h' := evaluateCtxtsIoEventsMono ck { st with clock := clk } cs v r h
  simpa [stateClockUpdateFfi] using h'

/-- HOL `evaluate_state_io_events_mono`
    (`bigSmallEquivScript.sml:2375-2384`).
    Proof-length note: HOL's proof is 4 lines; this port is 21 lines with the
    private `bigEvalIoMono`, `bigEvalIoMonoClockParam`, `bigEvalIoMonoPair`,
    `evaluateCtxtsIoMonoClock` and `stateClockUpdateFfi` helpers counted
    (about 5.2x), because the three state constructors and transitions are
    explicit. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_state_io_events_mono" 2375]
theorem evaluateStateIoEventsMono {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (ev : ExpValExn)
      (cs : List SmallCtxt) (r : State σ × Result Value Value),
      EvaluateState ck (env, st, ev, cs) r →
        ioEventsMonoHOL st.ffi r.1.ffi := by
  intro ck env st ev cs r h
  cases h
  case exp st' clk e res heval hctxts =>
    have h1 : ioEventsMonoHOL st.ffi st'.ffi :=
      bigEvalIoMonoClockParam ck env st clk e st' res heval
    have h2 : ioEventsMonoHOL st'.ffi r.1.ffi :=
      evaluateCtxtsIoEventsMono ck st' cs res r hctxts
    exact ioEventsMonoHOL_trans _ _ _ ⟨h1, h2⟩
  case val clk v hctxts =>
    exact evaluateCtxtsIoMonoClock ck st clk cs (.val v) r hctxts
  case exn clk v hctxts =>
    exact evaluateCtxtsIoMonoClock ck st clk cs (.err (.raise v)) r hctxts

private theorem evaluateStateIoMonoPair {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (ev : ExpValExn)
      (cs : List SmallCtxt) (st' : State σ) (res : Result Value Value),
      EvaluateState ck (env, st, ev, cs) (st', res) →
        ioEventsMonoHOL st.ffi st'.ffi :=
  fun ck env st ev cs st' res h =>
    evaluateStateIoEventsMono ck env st ev cs (st', res) h

/-- HOL `evaluate_dec_ctxt_io_events_mono`
    (`bigSmallEquivScript.sml:2386-2394`).
    Proof-length note: HOL's proof is 3 lines; this port is 24 lines with the
    private `decsIoMono` and `decsIoMonoPair` helpers counted (about 8x),
    because the four declaration-context constructors and transitive
    composition are explicit. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_dec_ctxt_io_events_mono" 2386]
theorem evaluateDecCtxtIoEventsMono {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ)
      (c : DeclCtxtFrame) (v : SemEnv Value)
      (r : State σ × Result (SemEnv Value) Value),
      EvaluateDecCtxt ck env s c v r →
        ioEventsMonoHOL s.ffi r.1.ffi := by
  intro ck env s c v r h
  cases h
  case cdmod mn env0 ds s' rTail hdecs =>
    exact decsIoMonoPair ck (extendDecEnv (extendDecEnv v env0) env)
      s ds s' rTail hdecs
  case cdlocalLErr lenv lds gds ls err hdecs =>
    exact decsIoMonoPair ck
      (extendDecEnv (extendDecEnv v lenv) env) s lds ls (.err err) hdecs
  case cdlocalLOk lenv lenv' lds gds ls gs rTail hlds hgds =>
    have h1 : ioEventsMonoHOL s.ffi ls.ffi :=
      decsIoMonoPair ck
        (extendDecEnv (extendDecEnv v lenv) env) s lds ls
        (.val lenv') hlds
    have h2 : ioEventsMonoHOL ls.ffi gs.ffi :=
      decsIoMonoPair ck
        (extendDecEnv (extendDecEnv (extendDecEnv lenv' v) lenv) env)
        ls gds gs rTail hgds
    exact ioEventsMonoHOL_trans _ _ _ ⟨h1, h2⟩
  case cdlocalG lenv genv gds gs rTail hgds =>
    exact decsIoMonoPair ck
      (extendDecEnv (extendDecEnv (extendDecEnv v genv) lenv) env)
      s gds gs rTail hgds

private theorem evaluateDecCtxtIoMonoPair {σ : Type} :
    ∀ (ck : Bool) (benv : SemEnv Value) (st : State σ) (c : DeclCtxtFrame)
      (v : SemEnv Value) (st' : State σ)
      (res : Result (SemEnv Value) Value),
      EvaluateDecCtxt ck benv st c v (st', res) →
        ioEventsMonoHOL st.ffi st'.ffi :=
  fun ck benv st c v st' res h =>
    evaluateDecCtxtIoEventsMono ck benv st c v (st', res) h

/-- HOL `evaluate_dec_ctxts_io_events_mono`
    (`bigSmallEquivScript.sml:2396-2404`).
    Proof-length note: HOL's proof is 3 lines; this port is 11 lines with the
    private `evaluateDecCtxtIoMonoPair` helper counted (about 3.7x), because
    the list induction and transitive composition are explicit. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_dec_ctxts_io_events_mono" 2396]
theorem evaluateDecCtxtsIoEventsMono {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ)
      (cs : List DeclCtxtFrame) (v : Result (SemEnv Value) Value)
      (r : State σ × Result (SemEnv Value) Value),
      EvaluateDecCtxts ck env s cs v r →
        ioEventsMonoHOL s.ffi r.1.ffi := by
  intro ck env s cs v r h
  induction h
  close_cases leaving cons => exact ioEventsMonoHOL_refl _
  case cons st1 st2 c csTail envFrame rTail res hctxt hrest ih =>
    have h1 : ioEventsMonoHOL st1.ffi st2.ffi :=
      evaluateDecCtxtIoMonoPair ck (collapseEnv env csTail) st1 c envFrame
        st2 rTail hctxt
    have h2 : ioEventsMonoHOL st2.ffi res.1.ffi := ih
    exact ioEventsMonoHOL_trans _ _ _ ⟨h1, h2⟩

private theorem evaluateDecCtxtsIoMonoClock {σ : Type} :
    ∀ (ck : Bool) (benv : SemEnv Value) (st : State σ) (clk : Nat)
      (cs : List DeclCtxtFrame) (v : Result (SemEnv Value) Value)
      (r : State σ × Result (SemEnv Value) Value),
      EvaluateDecCtxts ck benv { st with clock := clk } cs v r →
        ioEventsMonoHOL st.ffi r.1.ffi := by
  intro ck benv st clk cs v r h
  have h' := evaluateDecCtxtsIoEventsMono ck benv { st with clock := clk }
    cs v r h
  simpa [stateClockUpdateFfi] using h'

/-- HOL `evaluate_dec_state_io_events_mono`
    (`bigSmallEquivScript.sml:2406-2417`).
    Proof-length note: HOL's proof is 6 lines; this port is 37 lines with the
    private `decIoMono`, `decIoMonoClockParam`, `decIoMonoPair`,
    `evaluateDecCtxtsIoMonoClock`, `evaluateStateIoMonoPair` and
    `stateClockUpdateFfi` helpers counted (about 6.2x), because each
    declaration-state constructor and clock update is explicit. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_dec_state_io_events_mono" 2406]
theorem evaluateDecStateIoEventsMono {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value)
      (s : State σ × DeclEval × List DeclCtxtFrame)
      (r : State σ × Result (SemEnv Value) Value),
      EvaluateDecState ck env s r →
        ioEventsMonoHOL s.1.ffi r.1.ffi := by
  intro ck env s r h
  cases h
  case env st clk dcs env0 hctxts =>
    exact evaluateDecCtxtsIoMonoClock ck env st clk dcs (.val env0) r hctxts
  case decl st st' clk d dcs rTail hdec hctxts =>
    have h1 : ioEventsMonoHOL st.ffi st'.ffi :=
      decIoMonoClockParam ck (collapseEnv env dcs) st clk d st' rTail hdec
    have h2 : ioEventsMonoHOL st'.ffi r.1.ffi :=
      evaluateDecCtxtsIoEventsMono ck env st' dcs rTail r hctxts
    exact ioEventsMonoHOL_trans _ _ _ ⟨h1, h2⟩
  case expValErr st st' env0 ev cs locs pat dcs err hstate =>
    exact evaluateStateIoMonoPair ck env0 st ev cs st' (.err err) hstate
  case expValMatchTypeError st st' env0 ev cs locs pats dcs v hstate hmatch =>
    exact evaluateStateIoMonoPair ck env0 st ev cs st' (.val v) hstate
  case expValNoMatch st st' env0 ev cs locs pats dcs v hstate hdistinct
      hmatch =>
    exact evaluateStateIoMonoPair ck env0 st ev cs st' (.val v) hstate
  case expValMatch st st' env0 ev cs locs pats dcs v newVals hstate
      hdistinct hmatch hctxts =>
    have h1 : ioEventsMonoHOL st.ffi st'.ffi :=
      evaluateStateIoMonoPair ck env0 st ev cs st' (.val v) hstate
    have h2 : ioEventsMonoHOL st'.ffi r.1.ffi :=
      evaluateDecCtxtsIoEventsMono ck env st' dcs
        (.val { v := alistToNs newVals, c := nsEmpty }) r hctxts
    exact ioEventsMonoHOL_trans _ _ _ ⟨h1, h2⟩

private theorem bigDecDlocalNil {σ : Type} {ck : Bool}
    {env : SemEnv Value} {st : State σ} {prog : List Dec}
    {r : State σ × Result (SemEnv Value) Value}
    (h : BigStepEvaluateDec ck env st (.dlocal [] prog) r) :
    BigStepEvaluateDecs ck env st prog r := by
  cases h with
  | @dlocalOk s1 s2 env lds ds newEnv r hlds hds =>
      cases hlds with
      | nil =>
          change BigStepEvaluateDecs ck (extendDecEnv emptyDecEnv env) st
            prog r at hds
          rw [extendDecEnvEmptyDecEnv.2 env] at hds
          exact hds
  | @dlocalErr s1 s2 env lds ds err hlds => cases hlds

/-- HOL `lprefix_chain_evaluate_decs`
    (`bigSmallEquivScript.sml:2419-2440`).
    Proof-length note: HOL's proof is 15 lines; this port is 33 lines (about
    2.2x), because the membership existentials, the functional-evaluation
    bridge and both clock-order cases are written explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "lprefix_chain_evaluate_decs" 2419]
theorem lprefixChainEvaluateDecs {σ : Type} :
    ∀ (st : State σ) (env : SemEnv Value) (prog : List Dec),
      st.evalState = none →
        HolLList.lprefixChain (fun l : HolLList HolIoEvent =>
          ∃ (s : State σ),
            l = HolLList.fromList s.ffi.ioEvents ∧
              ∃ (k : Nat) (r : Result (SemEnv Value) Value),
                BigStepEvaluateDecs true env { st with clock := k } prog
                  (s, r)) := by
  intro st env prog hnone l1 l2 h
  rcases h with ⟨h1, h2⟩
  rcases h1 with ⟨s1, hl1, k1, r1, hev1⟩
  rcases h2 with ⟨s2, hl2, k2, r2, hev2⟩
  have hnone1 : ({ st with clock := k1 } : State σ).evalState = none := by
    simpa using hnone
  have hnone2 : ({ st with clock := k2 } : State σ).evalState = none := by
    simpa using hnone
  have heq1 : Flapjack.EvaluateHOL.evaluateDecs { st with clock := k1 } env
      prog = (s1, r1) :=
    (functionalEvaluateDecs { st with clock := k1 } env prog s1 r1 hnone1).mpr
      hev1
  have heq2 : Flapjack.EvaluateHOL.evaluateDecs { st with clock := k2 } env
      prog = (s2, r2) :=
    (functionalEvaluateDecs { st with clock := k2 } env prog s2 r2 hnone2).mpr
      hev2
  rcases Nat.le_total k1 k2 with hle | hle
  · left
    rw [hl1, hl2]
    apply (HolLList.lprefix_fromList _ _).mpr
    have hmono := Flapjack.EvaluateProps.evaluateDecs_ffiMonoClock
      k1 k2 st env prog hle
    have hpref : s1.ffi.ioEvents <+: s2.ffi.ioEvents := by
      simpa [heq1, heq2] using hmono.1
    exact hpref
  · right
    rw [hl2, hl1]
    apply (HolLList.lprefix_fromList _ _).mpr
    have hmono := Flapjack.EvaluateProps.evaluateDecs_ffiMonoClock
      k2 k1 st env prog hle
    have hpref : s2.ffi.ioEvents <+: s1.ffi.ioEvents := by
      simpa [heq1, heq2] using hmono.1
    exact hpref

/-- HOL `lprefix_lub_big_small`
    (`bigSmallEquivScript.sml:2442-2475`).
    Proof-length note: HOL's proof is 22 lines; this port is 87 lines with the
    private `bigDecDlocalNil` helper counted (about 4x), because both
    prefix-relation directions, timeout determinism, clock-ignoring closure
    and evaluation-clock conversion are explicit. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "lprefix_lub_big_small" 2442]
theorem lprefixLubBigSmall {σ : Type} (st : State σ) (env : SemEnv Value)
    (prog : List Dec) :
    st.evalState = none ∧ BigStepDecsDiverges env st prog →
      HolLList.lprefixLub (fun l : HolLList HolIoEvent =>
          ∃ (s : State σ),
            l = HolLList.fromList s.ffi.ioEvents ∧
              ∃ (k : Nat) (r : Result (SemEnv Value) Value),
                BigStepEvaluateDecs true env { st with clock := k } prog
                  (s, r)) =
        HolLList.lprefixLub (fun l : HolLList HolIoEvent =>
          ∃ (s : SmallDeclState σ),
            l = HolLList.fromList s.1.ffi.ioEvents ∧
              Relation.ReflTransGen (smallDeclStepReln env)
                (st, .decl (.dlocal [] prog), []) s) := by
  intro h
  let ls1 : HolLList HolIoEvent → Prop := fun l =>
    ∃ (s : State σ),
      l = HolLList.fromList s.ffi.ioEvents ∧
        ∃ (k : Nat) (r : Result (SemEnv Value) Value),
          BigStepEvaluateDecs true env { st with clock := k } prog (s, r)
  let ls2 : HolLList HolIoEvent → Prop := fun l =>
    ∃ (s : SmallDeclState σ),
      l = HolLList.fromList s.1.ffi.ioEvents ∧
        Relation.ReflTransGen (smallDeclStepReln env)
          (st, .decl (.dlocal [] prog), []) s
  change HolLList.lprefixLub ls1 = HolLList.lprefixLub ls2
  have hc1 : HolLList.lprefixChain ls1 :=
    lprefixChainEvaluateDecs st env prog h.1
  have hc2 : HolLList.lprefixChain ls2 := by
    simpa [ls2] using
      lprefixChainRTCDeclStepReln (α := σ) env
        (st, .decl (.dlocal [] prog), [])
  have hr12 : HolLList.lprefixRel ls1 ls2 := by
    intro l1 hl1
    rcases hl1 with ⟨s1, hl1, k1, r1, hev1⟩
    have hclocked := (decsDivergesBigClocked (σ := σ) env st prog).mp h.2 k1
    rcases hclocked with ⟨st1, htimeout⟩
    have hdet := ((decsDeterm (σ := σ)).2 true env
      { st with clock := k1 } prog (s1, r1) hev1
      (st1, .err (.abort .timeoutError)) htimeout)
    have hs1 : s1 = st1 := congrArg Prod.fst hdet
    have htimeout' : BigStepEvaluateDecs true env
        { st with clock := k1 } prog (s1, .err (.abort .timeoutError)) := by
      simpa [← hs1] using htimeout
    obtain ⟨dev, dcs, hrtc⟩ := bigDecsToSmallDecsTimeout (σ := σ) env
      { st with clock := k1 } prog s1 htimeout'
    rw [withClockWithClock] at hrtc
    have hrtc' : Relation.ReflTransGen (smallDeclStepReln env)
        ({ st with clock := s1.clock }, .decl (.dlocal [] prog), [])
        (s1, dev, dcs) := hrtc
    have hclock := rtcDeclStepRelnIgnoreClock (σ := σ) env st.clock
      { st with clock := s1.clock } (.decl (.dlocal [] prog)) []
      s1 dev dcs hrtc'
    have hst : ({ { st with clock := s1.clock } with clock := st.clock } :
        State σ) = st := by
      rw [withClockWithClock]
    have hrtcFinal : Relation.ReflTransGen (smallDeclStepReln env)
        (st, .decl (.dlocal [] prog), [])
        ({ s1 with clock := st.clock }, dev, dcs) := by
      simpa [hst] using hclock
    refine ⟨HolLList.fromList s1.ffi.ioEvents, ?_, ?_⟩
    · refine ⟨({ s1 with clock := st.clock }, dev, dcs), ?_, hrtcFinal⟩
      rfl
    · rw [hl1]
      exact HolLList.lprefix_refl _
  have hr21 : HolLList.lprefixRel ls2 ls1 := by
    intro l2 hl2
    rcases hl2 with ⟨s, hl2, hrtc⟩
    rcases s with ⟨s0, dev, dcs⟩
    obtain ⟨r, hEvalState⟩ :=
      evaluateDecStateTTotal (σ := σ) env (s0, dev, dcs)
    have hEvalStart := smallDecToBigDec (σ := σ) env st
      (.decl (.dlocal [] prog)) [] s0 dev dcs true r hrtc hEvalState
    obtain ⟨clk, hdec⟩ :=
      (evaluateDecStateNoCtxt (σ := σ) true env st (.dlocal [] prog) r).mp
        hEvalStart
    rcases r with ⟨st', res⟩
    have hdecs : BigStepEvaluateDecs true env { st with clock := clk } prog
        (st', res) :=
      bigDecDlocalNil hdec
    refine ⟨HolLList.fromList st'.ffi.ioEvents, ?_, ?_⟩
    · refine ⟨st', rfl, clk, res, hdecs⟩
    · rw [hl2]
      apply (HolLList.lprefix_fromList _ _).mpr
      have hmono := evaluateDecStateIoEventsMono (σ := σ) true env
        (s0, dev, dcs) (st', res) hEvalState
      simpa using hmono.1
  have hlubEq := HolLList.IMP_build_lprefix_lub_EQ hc1 hc2 hr12 hr21
  funext ll
  apply propext
  rw [HolLList.build_prefix_lub_intro (ls := ls1) hc1,
    HolLList.build_prefix_lub_intro (ls := ls2) hc2, hlubEq]

end Flapjack.AltSemantics
