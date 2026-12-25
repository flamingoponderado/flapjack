module

public import Flapjack.AltSemantics.SmallStep
public import Flapjack.AltSemantics.BigStep

@[expose] public section

/-!
# `bigSmallInvariantsScript`: auxiliary big-step/small-step relations

Counterpart of `cakeml/semantics/alt_semantics/proofs/bigSmallInvariantsScript.sml`.
-/

namespace Flapjack.AltSemantics

open Flapjack AstHOL SemanticPrimitivesHOL NamespaceHOL
open Flapjack.Misc.Location Flapjack.Basis.Pure.MlString

/-- HOL `Inductive evaluate_ctxt`
    (`bigSmallInvariantsScript.sml:13-163`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallInvariantsScript.sml"
  "evaluate_ctxt" 13]
inductive EvaluateCtxt {σ : Type} :
    Bool → SemEnv Value → State σ → SmallCtxtFrame → Value →
      State σ × Result Value Value → Prop where
  | craise (ck : Bool) (env : SemEnv Value) (st : State σ) (v : Value) :
      EvaluateCtxt ck env st (.craise ()) v (st, .err (.raise v))
  | chandle (ck : Bool) (env : SemEnv Value) (pes : List (Pat × AstHOL.Exp))
      (st : State σ) (v : Value) :
      EvaluateCtxt ck env st (.chandle () pes) v (st, .val v)
  | appFunApp (ck : Bool) (env : SemEnv Value) (op : Op)
      (es : List AstHOL.Exp) (v : Value) (vs1 vs2 : List Value)
      (env' : SemEnv Value) (e : AstHOL.Exp) (s1 s2 : State σ)
      (bv : State σ × Result Value Value)
      (hlist : BigStepEvaluateList ck env s1 es (s2, .val vs2))
      (happ : doOpApp (vs2.reverse ++ [v] ++ vs1) = some (env', e))
      (hclock : ck → s2.clock ≠ 0)
      (hclass : BigStepOpClass op .funApp)
      (heval : BigStepEvaluate ck env'
        (if ck then { s2 with clock := s2.clock - 1 } else s2) e bv) :
      EvaluateCtxt ck env s1 (.capp op vs1 () es) v bv
  | appFunAppTimeout (env : SemEnv Value) (op : Op)
      (es : List AstHOL.Exp) (v : Value) (vs1 vs2 : List Value)
      (env' : SemEnv Value) (e : AstHOL.Exp) (s1 s2 : State σ)
      (hlist : BigStepEvaluateList true env s1 es (s2, .val vs2))
      (happ : doOpApp (vs2.reverse ++ [v] ++ vs1) = some (env', e))
      (hclock : s2.clock = 0)
      (hclass : BigStepOpClass op .funApp) :
      EvaluateCtxt true env s1 (.capp op vs1 () es) v
        (s2, .err (.abort .timeoutError))
  | appFunAppNone (ck : Bool) (env : SemEnv Value) (op : Op)
      (es : List AstHOL.Exp) (v : Value) (vs1 vs2 : List Value)
      (s1 s2 : State σ)
      (hlist : BigStepEvaluateList ck env s1 es (s2, .val vs2))
      (happ : doOpApp (vs2.reverse ++ [v] ++ vs1) = none)
      (hclass : BigStepOpClass op .funApp) :
      EvaluateCtxt ck env s1 (.capp op vs1 () es) v
        (s2, .err (.abort .typeError))
  | appSimple (ck : Bool) (env : SemEnv Value) (op : Op)
      (es : List AstHOL.Exp) (v : Value) (vs1 vs2 : List Value)
      (s1 s2 : State σ) (newRefs : Store Value) (newFfi : HolFfiState σ)
      (res : Result Value Value)
      (hclass : BigStepOpClass op .simple)
      (hlist : BigStepEvaluateList ck env s1 es (s2, .val vs2))
      (happ : doApp (s2.refs, s2.ffi) op (vs2.reverse ++ [v] ++ vs1) =
        some ((newRefs, newFfi), res)) :
      EvaluateCtxt ck env s1 (.capp op vs1 () es) v
        ({ s2 with ffi := newFfi, refs := newRefs }, res)
  | appForceBad (ck : Bool) (env : SemEnv Value) (op : Op)
      (es : List AstHOL.Exp) (v : Value) (vs1 vs2 : List Value)
      (s1 s2 : State σ) (f : Value)
      (hclass : BigStepOpClass op .force)
      (hlist : BigStepEvaluateList ck env s1 es (s2, .val vs2))
      (hthunk : destThunk (vs2.reverse ++ [v] ++ vs1) s2.refs = .badRef ∨
        destThunk (vs2.reverse ++ [v] ++ vs1) s2.refs = .notThunk ∨
        (destThunk (vs2.reverse ++ [v] ++ vs1) s2.refs =
            .isThunk .notEvaluated f ∧
          doOpApp [f, .conv none []] = none)) :
      EvaluateCtxt ck env s1 (.capp op vs1 () es) v
        (s2, .err (.abort .typeError))
  | appForceEvaluated (ck : Bool) (env : SemEnv Value) (op : Op)
      (es : List AstHOL.Exp) (v vsPrime : Value) (vs1 vs2 : List Value)
      (s1 s2 : State σ)
      (hclass : BigStepOpClass op .force)
      (hlist : BigStepEvaluateList ck env s1 es (s2, .val vs2))
      (hthunk : destThunk (vs2.reverse ++ [v] ++ vs1) s2.refs =
        .isThunk .evaluated vsPrime) :
      EvaluateCtxt ck env s1 (.capp op vs1 () es) v (s2, .val vsPrime)
  | appForceTimeout (env : SemEnv Value) (op : Op)
      (es : List AstHOL.Exp) (v : Value) (vs1 vs2 : List Value)
      (s1 s2 : State σ) (f : Value) (envE : SemEnv Value × AstHOL.Exp)
      (hclass : BigStepOpClass op .force)
      (hlist : BigStepEvaluateList true env s1 es (s2, .val vs2))
      (hthunk : destThunk (vs2.reverse ++ [v] ++ vs1) s2.refs =
        .isThunk .notEvaluated f)
      (happ : doOpApp [f, .conv none []] = some envE)
      (hclock : s2.clock = 0) :
      EvaluateCtxt true env s1 (.capp op vs1 () es) v
        (s2, .err (.abort .timeoutError))
  | appForceErr (ck : Bool) (env : SemEnv Value) (op : Op)
      (es : List AstHOL.Exp) (v : Value) (vs1 vs2 : List Value)
      (s1 s2 : State σ) (f : Value) (env' : SemEnv Value) (e : AstHOL.Exp)
      (s3 : State σ) (err : ErrorResult Value)
      (hclass : BigStepOpClass op .force)
      (hlist : BigStepEvaluateList ck env s1 es (s2, .val vs2))
      (hthunk : destThunk (vs2.reverse ++ [v] ++ vs1) s2.refs =
        .isThunk .notEvaluated f)
      (happ : doOpApp [f, .conv none []] = some (env', e))
      (hclock : ck → s2.clock ≠ 0)
      (heval : BigStepEvaluate ck env'
        (if ck then { s2 with clock := s2.clock - 1 } else s2) e
        (s3, .err err)) :
      EvaluateCtxt ck env s1 (.capp op vs1 () es) v (s3, .err err)
  | appForceUpdateNone (ck : Bool) (env : SemEnv Value) (op : Op)
      (es : List AstHOL.Exp) (v : Value) (vs1 vs2 : List Value)
      (s1 s2 : State σ) (f : Value) (env' : SemEnv Value) (e : AstHOL.Exp)
      (s3 : State σ) (vsPrime : Value)
      (hclass : BigStepOpClass op .force)
      (hlist : BigStepEvaluateList ck env s1 es (s2, .val vs2))
      (hthunk : destThunk (vs2.reverse ++ [v] ++ vs1) s2.refs =
        .isThunk .notEvaluated f)
      (happ : doOpApp [f, .conv none []] = some (env', e))
      (hclock : ck → s2.clock ≠ 0)
      (heval : BigStepEvaluate ck env'
        (if ck then { s2 with clock := s2.clock - 1 } else s2) e
        (s3, .val vsPrime))
      (hupdate : updateThunk (vs2.reverse ++ [v] ++ vs1) s3.refs [vsPrime] = none) :
      EvaluateCtxt ck env s1 (.capp op vs1 () es) v
        (s3, .err (.abort .typeError))
  | appForceUpdateSome (ck : Bool) (env : SemEnv Value) (op : Op)
      (es : List AstHOL.Exp) (v : Value) (vs1 vs2 : List Value)
      (s1 s2 : State σ) (f : Value) (env' : SemEnv Value) (e : AstHOL.Exp)
      (s3 : State σ) (vsPrime : Value) (refs : Store Value)
      (hclass : BigStepOpClass op .force)
      (hlist : BigStepEvaluateList ck env s1 es (s2, .val vs2))
      (hthunk : destThunk (vs2.reverse ++ [v] ++ vs1) s2.refs =
        .isThunk .notEvaluated f)
      (happ : doOpApp [f, .conv none []] = some (env', e))
      (hclock : ck → s2.clock ≠ 0)
      (heval : BigStepEvaluate ck env'
        (if ck then { s2 with clock := s2.clock - 1 } else s2) e
        (s3, .val vsPrime))
      (hupdate : updateThunk (vs2.reverse ++ [v] ++ vs1) s3.refs [vsPrime] =
        some refs) :
      EvaluateCtxt ck env s1 (.capp op vs1 () es) v
        ({ s3 with refs := refs }, .val vsPrime)
  | forceBad (ck : Bool) (env : SemEnv Value) (st : State σ)
      (loc : Nat) (v : Value) (a : ThunkMode) (b : Value)
      (hbad : destThunk [v] st.refs = .badRef ∨
        destThunk [v] st.refs = .isThunk a b ∨
        (destThunk [v] st.refs = .notThunk ∧
          storeAssign loc (.thunk .evaluated v) st.refs = none)) :
      EvaluateCtxt ck env st (.cforce loc) v (st, .err (.abort .typeError))
  | forceOk (ck : Bool) (env : SemEnv Value) (st : State σ)
      (loc : Nat) (v : Value) (refs : Store Value)
      (hdest : destThunk [v] st.refs = .notThunk)
      (hassign : storeAssign loc (.thunk .evaluated v) st.refs = some refs) :
      EvaluateCtxt ck env st (.cforce loc) v ({ st with refs := refs }, .val v)
  | appBad (ck : Bool) (env : SemEnv Value) (op : Op)
      (es : List AstHOL.Exp) (v : Value) (vs1 vs2 : List Value)
      (s1 s2 : State σ)
      (hclass : ¬ BigStepOpClass op .funApp ∧ ¬ BigStepOpClass op .force)
      (hlist : BigStepEvaluateList ck env s1 es (s2, .val vs2))
      (happ : doApp (s2.refs, s2.ffi) op (vs2.reverse ++ [v] ++ vs1) = none) :
      EvaluateCtxt ck env s1 (.capp op vs1 () es) v
        (s2, .err (.abort .typeError))
  | appErr (ck : Bool) (env : SemEnv Value) (op : Op)
      (es : List AstHOL.Exp) (v : Value) (vs : List Value)
      (s s' : State σ) (err : ErrorResult Value)
      (hlist : BigStepEvaluateList ck env s es (s', .err err)) :
      EvaluateCtxt ck env s (.capp op vs () es) v (s', .err err)
  | logExp (ck : Bool) (env : SemEnv Value) (lop : Lop)
      (e2 e' : AstHOL.Exp) (s : State σ) (v : Value)
      (bv : State σ × Result Value Value)
      (hlog : doLog lop v e2 = some (.exp e'))
      (heval : BigStepEvaluate ck env s e' bv) :
      EvaluateCtxt ck env s (.clog lop () e2) v bv
  | logVal (ck : Bool) (env : SemEnv Value) (lop : Lop)
      (e2 : AstHOL.Exp) (s : State σ) (v v' : Value)
      (hlog : doLog lop v e2 = some (.val v')) :
      EvaluateCtxt ck env s (.clog lop () e2) v (s, .val v')
  | logNone (ck : Bool) (env : SemEnv Value) (lop : Lop)
      (e2 : AstHOL.Exp) (s : State σ) (v : Value)
      (hlog : doLog lop v e2 = none) :
      EvaluateCtxt ck env s (.clog lop () e2) v
        (s, .err (.abort .typeError))
  | ifExp (ck : Bool) (env : SemEnv Value) (e2 e3 e' : AstHOL.Exp)
      (s : State σ) (v : Value) (bv : State σ × Result Value Value)
      (hif : doIf v e2 e3 = some e')
      (heval : BigStepEvaluate ck env s e' bv) :
      EvaluateCtxt ck env s (.cif () e2 e3) v bv
  | ifNone (ck : Bool) (env : SemEnv Value) (e2 e3 : AstHOL.Exp)
      (s : State σ) (v : Value) (hif : doIf v e2 e3 = none) :
      EvaluateCtxt ck env s (.cif () e2 e3) v (s, .err (.abort .typeError))
  | mat (ck : Bool) (env : SemEnv Value) (pes : List (Pat × AstHOL.Exp))
      (errV : Value) (s : State σ) (v : Value)
      (bv : State σ × Result Value Value)
      (hmatch : BigStepEvaluateMatch ck env s v pes errV bv) :
      EvaluateCtxt ck env s (.cmat () pes errV) v bv
  | matCheck (ck : Bool) (env : SemEnv Value) (pes : List (Pat × AstHOL.Exp))
      (errV : Value) (s : State σ) (v : Value)
      (bv : State σ × Result Value Value)
      (hmatch : BigStepEvaluateMatch ck env s v pes errV bv)
      (hcan : canPmatchAll env.c s.refs (pes.map Prod.fst) v = true) :
      EvaluateCtxt ck env s (.cmatCheck () pes errV) v bv
  | matCheckFail (ck : Bool) (env : SemEnv Value)
      (pes : List (Pat × AstHOL.Exp)) (errV : Value) (s : State σ)
      (v : Value)
      (hcan : ¬ canPmatchAll env.c s.refs (pes.map Prod.fst) v = true) :
      EvaluateCtxt ck env s (.cmatCheck () pes errV) v
        (s, .err (.abort .typeError))
  | letExp (ck : Bool) (env : SemEnv Value) (n : Option VarN)
      (e2 : AstHOL.Exp) (s : State σ) (v : Value)
      (bv : State σ × Result Value Value)
      (heval : BigStepEvaluate ck
        { env with v := nsOptBind n v env.v } s e2 bv) :
      EvaluateCtxt ck env s (.clet n () e2) v bv
  | conOk (ck : Bool) (env : SemEnv Value)
      (cn : Option (Ident ModN ConN)) (es : List AstHOL.Exp)
      (s1 s2 : State σ) (v v' : Value) (vs vs' : List Value)
      (hcheck : doConCheck env.c cn (vs.length + es.length + 1) = true)
      (hbuild : buildConv env.c cn (vs'.reverse ++ [v] ++ vs) = some v')
      (hlist : BigStepEvaluateList ck env s1 es (s2, .val vs')) :
      EvaluateCtxt ck env s1 (.ccon cn vs () es) v (s2, .val v')
  | conBad (ck : Bool) (env : SemEnv Value)
      (cn : Option (Ident ModN ConN)) (es : List AstHOL.Exp)
      (s : State σ) (v : Value) (vs : List Value)
      (hcheck : ¬ doConCheck env.c cn (vs.length + es.length + 1) = true) :
      EvaluateCtxt ck env s (.ccon cn vs () es) v
        (s, .err (.abort .typeError))
  | conErr (ck : Bool) (env : SemEnv Value)
      (cn : Option (Ident ModN ConN)) (es : List AstHOL.Exp)
      (s s' : State σ) (v : Value) (vs : List Value)
      (err : ErrorResult Value)
      (hcheck : doConCheck env.c cn (vs.length + es.length + 1) = true)
      (hlist : BigStepEvaluateList ck env s es (s', .err err)) :
      EvaluateCtxt ck env s (.ccon cn vs () es) v (s', .err err)
  | ctannot (ck : Bool) (env : SemEnv Value) (s : State σ)
      (t : AstT) (v : Value) :
      EvaluateCtxt ck env s (.ctannot () t) v (s, .val v)
  | clannot (ck : Bool) (env : SemEnv Value) (s : State σ)
      (l : Locs) (v : Value) :
      EvaluateCtxt ck env s (.clannot () l) v (s, .val v)

/-- HOL `Inductive evaluate_ctxts`
    (`bigSmallInvariantsScript.sml:165-184`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallInvariantsScript.sml"
  "evaluate_ctxts" 165]
inductive EvaluateCtxts {σ : Type} :
    Bool → State σ → List SmallCtxt → Result Value Value →
      State σ × Result Value Value → Prop where
  | nil (ck : Bool) (st : State σ) (res : Result Value Value) :
      EvaluateCtxts ck st [] res (st, res)
  | cons (ck : Bool) (env : SemEnv Value) (s1 s2 : State σ)
      (c : SmallCtxtFrame) (v : Value) (cs : List SmallCtxt)
      (res : Result Value Value) (bv : State σ × Result Value Value)
      (hctxt : EvaluateCtxt ck env s1 c v (s2, res))
      (hrest : EvaluateCtxts ck s2 cs res bv) :
      EvaluateCtxts ck s1 ((c, env) :: cs) (.val v) bv
  | err (ck : Bool) (env : SemEnv Value) (st : State σ)
      (c : SmallCtxtFrame) (cs : List SmallCtxt)
      (err : ErrorResult Value) (bv : State σ × Result Value Value)
      (hrest : EvaluateCtxts ck st cs (.err err) bv)
      (hnot : (∀ pes : List (Pat × AstHOL.Exp), c ≠ .chandle () pes) ∨
        (∀ v : Value, err ≠ .raise v)) :
      EvaluateCtxts ck st ((c, env) :: cs) (.err err) bv
  | handleNoMatch (ck : Bool) (env : SemEnv Value)
      (pes : List (Pat × AstHOL.Exp)) (st : State σ) (v : Value)
      (cs : List SmallCtxt) (res2 : State σ × Result Value Value)
      (hcan : ¬ canPmatchAll env.c st.refs (pes.map Prod.fst) v = true)
      (hrest : EvaluateCtxts ck st cs (.err (.abort .typeError)) res2) :
      EvaluateCtxts ck st ((.chandle () pes, env) :: cs)
        (.err (.raise v)) res2
  | handleMatch (ck : Bool) (env : SemEnv Value)
      (pes : List (Pat × AstHOL.Exp)) (st s' : State σ) (v : Value)
      (res1 : Result Value Value) (cs : List SmallCtxt)
      (res2 : State σ × Result Value Value)
      (hmatch : BigStepEvaluateMatch ck env st v pes v (s', res1))
      (hcan : canPmatchAll env.c st.refs (pes.map Prod.fst) v = true)
      (hrest : EvaluateCtxts ck s' cs res1 res2) :
      EvaluateCtxts ck st ((.chandle () pes, env) :: cs)
        (.err (.raise v)) res2

/-- HOL `Inductive evaluate_state`
    (`bigSmallInvariantsScript.sml:186-196`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallInvariantsScript.sml"
  "evaluate_state" 186]
inductive EvaluateState {σ : Type} :
    Bool → SemEnv Value × State σ × ExpValExn × List SmallCtxt →
      State σ × Result Value Value → Prop where
  | exp (ck : Bool) (env : SemEnv Value) (s st : State σ) (clk : Nat)
      (e : AstHOL.Exp) (c : List SmallCtxt) (res : Result Value Value)
      (bv : State σ × Result Value Value)
      (heval : BigStepEvaluate ck env { s with clock := clk } e (st, res))
      (hctxts : EvaluateCtxts ck st c res bv) :
      EvaluateState ck (env, s, .exp e, c) bv
  | val (ck : Bool) (env : SemEnv Value) (s : State σ) (clk : Nat)
      (v : Value) (c : List SmallCtxt) (bv : State σ × Result Value Value)
      (hctxts : EvaluateCtxts ck { s with clock := clk } c (.val v) bv) :
      EvaluateState ck (env, s, .val v, c) bv
  | exn (ck : Bool) (env : SemEnv Value) (s : State σ) (clk : Nat)
      (v : Value) (c : List SmallCtxt) (bv : State σ × Result Value Value)
      (hctxts : EvaluateCtxts ck { s with clock := clk } c (.err (.raise v)) bv) :
      EvaluateState ck (env, s, .exn v, c) bv

/-- HOL `lift_dec_result_def` (`bigSmallInvariantsScript.sml:198-201`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallInvariantsScript.sml"
  "lift_dec_result_def" 198]
def liftDecResult {α β : Type} (mn : ModN) :
    Result (SemEnv α) β → Result (SemEnv α) β
  | .val env => .val (liftDecEnv mn env)
  | .err r => .err r

/-- HOL `Inductive evaluate_dec_ctxt`
    (`bigSmallInvariantsScript.sml:203-218`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallInvariantsScript.sml"
  "evaluate_dec_ctxt" 203]
inductive EvaluateDecCtxt {σ : Type} :
    Bool → SemEnv Value → State σ → DeclCtxtFrame → SemEnv Value →
      State σ × Result (SemEnv Value) Value → Prop where
  | cdmod (ck : Bool) (benv : SemEnv Value) (st : State σ)
      (mn : ModN) (env env' : SemEnv Value) (ds : List Dec)
      (s' : State σ) (r : Result (SemEnv Value) Value)
      (hdecs : BigStepEvaluateDecs ck
        (extendDecEnv (extendDecEnv env' env) benv) st ds (s', r)) :
      EvaluateDecCtxt ck benv st (.cdmod mn env ds) env'
        (s', liftDecResult mn (combineDecResult (extendDecEnv env' env) r))
  | cdlocalLErr (ck : Bool) (benv : SemEnv Value) (st : State σ)
      (lenv env' : SemEnv Value) (lds gds : List Dec) (ls : State σ)
      (err : ErrorResult Value)
      (hdecs : BigStepEvaluateDecs ck
        (extendDecEnv (extendDecEnv env' lenv) benv) st lds
        (ls, .err err)) :
      EvaluateDecCtxt ck benv st (.cdlocalL lenv lds gds) env'
        (ls, .err err)
  | cdlocalLOk (ck : Bool) (benv : SemEnv Value) (st : State σ)
      (lenv env' lenv' : SemEnv Value) (lds gds : List Dec)
      (ls gs : State σ) (r : Result (SemEnv Value) Value)
      (hlds : BigStepEvaluateDecs ck
        (extendDecEnv (extendDecEnv env' lenv) benv) st lds
        (ls, .val lenv'))
      (hgds : BigStepEvaluateDecs ck
        (extendDecEnv (extendDecEnv (extendDecEnv lenv' env') lenv) benv)
        ls gds (gs, r)) :
      EvaluateDecCtxt ck benv st (.cdlocalL lenv lds gds) env' (gs, r)
  | cdlocalG (ck : Bool) (benv : SemEnv Value) (st : State σ)
      (lenv genv env' : SemEnv Value) (gds : List Dec) (gs : State σ)
      (r : Result (SemEnv Value) Value)
      (hgds : BigStepEvaluateDecs ck
        (extendDecEnv (extendDecEnv (extendDecEnv env' genv) lenv) benv)
        st gds (gs, r)) :
      EvaluateDecCtxt ck benv st (.cdlocalG lenv genv gds) env'
        (gs, combineDecResult (extendDecEnv env' genv) r)

/-- HOL `Inductive evaluate_dec_ctxts`
    (`bigSmallInvariantsScript.sml:220-228`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallInvariantsScript.sml"
  "evaluate_dec_ctxts" 220]
inductive EvaluateDecCtxts {σ : Type} :
    Bool → SemEnv Value → State σ → List DeclCtxtFrame →
      Result (SemEnv Value) Value → State σ × Result (SemEnv Value) Value →
      Prop where
  | nil (ck : Bool) (benv : SemEnv Value) (st : State σ)
      (r : Result (SemEnv Value) Value) :
      EvaluateDecCtxts ck benv st [] r (st, r)
  | cons (ck : Bool) (benv : SemEnv Value) (st1 st2 : State σ)
      (c : DeclCtxtFrame) (cs : List DeclCtxtFrame) (env : SemEnv Value)
      (r : Result (SemEnv Value) Value)
      (res : State σ × Result (SemEnv Value) Value)
      (hctxt : EvaluateDecCtxt ck (collapseEnv benv cs) st1 c env (st2, r))
      (hrest : EvaluateDecCtxts ck benv st2 cs r res) :
      EvaluateDecCtxts ck benv st1 (c :: cs) (.val env) res
  | err (ck : Bool) (benv : SemEnv Value) (st : State σ)
      (cs : List DeclCtxtFrame) (err : ErrorResult Value) :
      EvaluateDecCtxts ck benv st cs (.err err) (st, .err err)

/-- HOL `Inductive evaluate_dec_state`
    (`bigSmallInvariantsScript.sml:230-259`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallInvariantsScript.sml"
  "evaluate_dec_state" 230]
inductive EvaluateDecState {σ : Type} :
    Bool → SemEnv Value → State σ × DeclEval × List DeclCtxtFrame →
      State σ × Result (SemEnv Value) Value → Prop where
  | env (ck : Bool) (benv : SemEnv Value) (st : State σ) (clk : Nat)
      (dcs : List DeclCtxtFrame) (env : SemEnv Value)
      (res : State σ × Result (SemEnv Value) Value)
      (hctxts : EvaluateDecCtxts ck benv { st with clock := clk } dcs
        (.val env) res) :
      EvaluateDecState ck benv (st, .env env, dcs) res
  | decl (ck : Bool) (benv : SemEnv Value) (st st' : State σ) (clk : Nat)
      (d : Dec) (dcs : List DeclCtxtFrame)
      (r : Result (SemEnv Value) Value)
      (res : State σ × Result (SemEnv Value) Value)
      (hdec : BigStepEvaluateDec ck (collapseEnv benv dcs)
        { st with clock := clk } d (st', r))
      (hctxts : EvaluateDecCtxts ck benv st' dcs r res) :
      EvaluateDecState ck benv (st, .decl d, dcs) res
  | expValErr (ck : Bool) (benv : SemEnv Value) (st st' : State σ)
      (env : SemEnv Value) (ev : ExpValExn) (cs : List SmallCtxt)
      (locs : Locs) (pat : Pat) (dcs : List DeclCtxtFrame)
      (err : ErrorResult Value)
      (hstate : EvaluateState ck (env, st, ev, cs) (st', .err err)) :
      EvaluateDecState ck benv (st, .expVal env ev cs locs pat, dcs)
        (st', .err err)
  | expValMatchTypeError (ck : Bool) (benv : SemEnv Value)
      (st st' : State σ) (env : SemEnv Value) (ev : ExpValExn)
      (cs : List SmallCtxt) (locs : Locs) (pats : Pat)
      (dcs : List DeclCtxtFrame) (v : Value)
      (hstate : EvaluateState ck (env, st, ev, cs) (st', .val v))
      (hmatch : ((patBindings pats).Nodup →
        pmatch (collapseEnv benv dcs).c st'.refs pats v [] = .typeError)) :
      EvaluateDecState ck benv (st, .expVal env ev cs locs pats, dcs)
        (st', .err (.abort .typeError))
  | expValNoMatch (ck : Bool) (benv : SemEnv Value) (st st' : State σ)
      (env : SemEnv Value) (ev : ExpValExn) (cs : List SmallCtxt)
      (locs : Locs) (pats : Pat) (dcs : List DeclCtxtFrame) (v : Value)
      (hstate : EvaluateState ck (env, st, ev, cs) (st', .val v))
      (hdistinct : (patBindings pats).Nodup)
      (hmatch : pmatch (collapseEnv benv dcs).c st'.refs pats v [] = .noMatch) :
      EvaluateDecState ck benv (st, .expVal env ev cs locs pats, dcs)
        (st', .err (.raise bindExnV))
  | expValMatch (ck : Bool) (benv : SemEnv Value) (st st' : State σ)
      (env : SemEnv Value) (ev : ExpValExn) (cs : List SmallCtxt)
      (locs : Locs) (pats : Pat) (dcs : List DeclCtxtFrame) (v : Value)
      (newVals : List (VarN × Value))
      (res : State σ × Result (SemEnv Value) Value)
      (hstate : EvaluateState ck (env, st, ev, cs) (st', .val v))
      (hdistinct : (patBindings pats).Nodup)
      (hmatch : pmatch (collapseEnv benv dcs).c st'.refs pats v [] = .match newVals)
      (hctxts : EvaluateDecCtxts ck benv st' dcs
        (.val { v := alistToNs newVals, c := nsEmpty }) res) :
      EvaluateDecState ck benv (st, .expVal env ev cs locs pats, dcs) res

end Flapjack.AltSemantics
