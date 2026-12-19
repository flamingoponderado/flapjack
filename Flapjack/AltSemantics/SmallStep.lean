module

public import Flapjack.SemanticPrimitivesHOL
public import Flapjack.SemanticPrimitivesHOL.Control
public import Flapjack.SemanticPrimitivesHOL.ApplyNumeric
public import Flapjack.SemanticPrimitivesHOL.PatternMatch
public import Flapjack.SemanticPrimitivesHOL.Operations
public import Flapjack.SemanticPrimitivesHOL.EvalState
public import Flapjack.AstHOL.Syntax
public import Flapjack.Misc.Location
public import Mathlib.Logic.Relation

@[expose] public section

/-!
# `smallStepScript` declarations reused by `itree_semantics`

These are the declaration-level and expression-state carriers that
`cakeml/semantics/alt_semantics/itree_semanticsScript.sml` takes from
`smallStepScript.sml`: `exp_val_exn`, the declaration context frames and
`decl_ctxt`, together with `empty_dec_env`, `lift_dec_env` and `collapse_env`.
-/

namespace Flapjack.AltSemantics

open Flapjack.AstHOL Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL
open Flapjack.Misc.Location Flapjack.Basis.Pure.MlString

/-- HOL `Datatype exp_val_exn = Exp exp | Val v | Exn v`
    (`smallStepScript.sml:41`). -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "exp_val_exn" 41]
inductive ExpValExn where
  | exp : AstHOL.Exp → ExpValExn
  | val : Value → ExpValExn
  | exn : Value → ExpValExn

/-- HOL `Datatype decl_ctxt_frame` (`smallStepScript.sml:287-292`): the
    declaration continuation frames. -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "decl_ctxt_frame" 287]
inductive DeclCtxtFrame where
  | cdmod : ModN → SemEnv Value → List Dec → DeclCtxtFrame
  | cdlocalL : SemEnv Value → List Dec → List Dec → DeclCtxtFrame
  | cdlocalG : SemEnv Value → SemEnv Value → List Dec → DeclCtxtFrame

/-- HOL `Type decl_ctxt = decl_ctxt_frame list` (`smallStepScript.sml:294`). -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "decl_ctxt" 294]
abbrev DeclCtxt := List DeclCtxtFrame

/-- HOL `empty_dec_env_def` (`smallStepScript.sml:317-319`): the empty
    declaration environment, polymorphic in the value type as in HOL. -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "empty_dec_env_def" 317]
def emptyDecEnv {α : Type} : SemEnv α :=
  { v := nsEmpty, c := nsEmpty }

/-- HOL `lift_dec_env_def` (`smallStepScript.sml:323-325`), polymorphic in the
    environment value type as in HOL. -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "lift_dec_env_def" 323]
def liftDecEnv {α : Type} (mn : ModN) (env : SemEnv α) : SemEnv α :=
  { v := nsLift mn env.v, c := nsLift mn env.c }

/-- HOL `collapse_env_def` (`smallStepScript.sml:330-341`): collect the
    environment contributed by the declaration continuation stack. -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "collapse_env_def" 330]
def collapseEnv (base : SemEnv Value) : DeclCtxt → SemEnv Value
  | [] => base
  | .cdmod _ env _ :: cs => extendDecEnv env (collapseEnv base cs)
  | .cdlocalL lenv _ _ :: cs => extendDecEnv lenv (collapseEnv base cs)
  | .cdlocalG lenv genv _ :: cs =>
      extendDecEnv (extendDecEnv genv lenv) (collapseEnv base cs)

/-- HOL `Datatype ctxt_frame = ...` (`smallStepScript.sml:20-35`), the
    declaration-level context frames carrying the smallStep unit holes. -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "ctxt_frame" 20]
inductive SmallCtxtFrame where
  | craise : Unit → SmallCtxtFrame
  | chandle : Unit → List (Pat × AstHOL.Exp) → SmallCtxtFrame
  | capp : Op → List Value → Unit → List AstHOL.Exp → SmallCtxtFrame
  | cforce : Nat → SmallCtxtFrame
  | clog : Lop → Unit → AstHOL.Exp → SmallCtxtFrame
  | cif : Unit → AstHOL.Exp → AstHOL.Exp → SmallCtxtFrame
  | cmatCheck : Unit → List (Pat × AstHOL.Exp) → Value → SmallCtxtFrame
  | cmat : Unit → List (Pat × AstHOL.Exp) → Value → SmallCtxtFrame
  | clet : Option VarN → Unit → AstHOL.Exp → SmallCtxtFrame
  | ccon : Option (Ident ModN ConN) → List Value → Unit →
      List AstHOL.Exp → SmallCtxtFrame
  | ctannot : Unit → AstT → SmallCtxtFrame
  | clannot : Unit → Locs → SmallCtxtFrame

/-- HOL `Type ctxt = ctxt_frame # v sem_env` (`smallStepScript.sml:38`). -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "ctxt" 38]
abbrev SmallCtxt := SmallCtxtFrame × SemEnv Value

/-- HOL `Type small_state` (`smallStepScript.sml:52`):
    `v sem_env # ('ffi, v) store_ffi # exp_val_exn # ctxt list`. -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "small_state" 52]
abbrev SmallStepState (σ : Type) :=
  SemEnv Value × (Store Value × HolFfiState σ) × ExpValExn × List SmallCtxt

/-- HOL `Datatype e_step_result` (`smallStepScript.sml:55-58`). -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "e_step_result" 55]
inductive EStepResult (σ : Type) where
  | estep : SmallStepState σ → EStepResult σ
  | eabort : Abort → EStepResult σ
  | estuck : EStepResult σ

/-- HOL `push_def` (`smallStepScript.sml:68-71`). -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "push_def" 68]
def smallPush {σ : Type} (env : SemEnv Value) (s : Store Value × HolFfiState σ)
    (e : AstHOL.Exp) (c : SmallCtxtFrame) (cs : List SmallCtxt) : EStepResult σ :=
  .estep (env, s, .exp e, (c, env) :: cs)

/-- HOL `return_def` (`smallStepScript.sml:76-77`). -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "return_def" 76]
def smallReturn {σ : Type} (env : SemEnv Value) (s : Store Value × HolFfiState σ)
    (v : Value) (c : List SmallCtxt) : EStepResult σ :=
  .estep (env, s, .val v, c)

/-- HOL `application_def` (`smallStepScript.sml:80-105`). -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "application_def" 80]
noncomputable def smallApplication {σ : Type} (op : Op) (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (vs : List Value)
    (c : List SmallCtxt) : EStepResult σ :=
  match getOpClass op with
  | .funApp =>
      match doOpApp vs with
      | some (env', e) => .estep (env', s, .exp e, c)
      | none => .eabort .typeError
  | .force =>
      match vs with
      | [.loc b n] =>
          match destThunk [.loc b n] s.1 with
          | .badRef => .eabort .typeError
          | .notThunk => .eabort .typeError
          | .isThunk .evaluated v => .estep (env, s, .val v, c)
          | .isThunk .notEvaluated f =>
              .estep (env, s, .val f,
                ((.capp .opapp [.conv none []] () [], env) ::
                  ((.cforce n, env) :: c)))
      | _ => .eabort .typeError
  | _ =>
      match doApp s op vs with
      | none => .eabort .typeError
      | some (s', .val v) => smallReturn env s' v c
      | some (s', .err (.raise v)) => .estep (env, s', .exn v, c)
      | some (_s', .err (.abort a)) => .eabort a

/-- HOL `continue_def` (`smallStepScript.sml:112-186`). -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "continue_def" 112]
noncomputable def smallContinue {σ : Type} (s : Store Value × HolFfiState σ)
    (v : Value) : List SmallCtxt → EStepResult σ
  | [] => .estuck
  | (.craise (), env) :: c => .estep (env, s, .exn v, c)
  | (.chandle () _, env) :: c => smallReturn env s v c
  | (.capp op vs () [], env) :: c => smallApplication op env s (v :: vs) c
  | (.capp op vs () (e :: es), env) :: c =>
      smallPush env s e (.capp op (v :: vs) () es) c
  | (.cforce n, env) :: c =>
      match destThunk [v] s.1 with
      | .badRef => .eabort .typeError
      | .notThunk =>
          match storeAssign n (.thunk .evaluated v) s.1 with
          | some s' => smallReturn env (s', s.2) v c
          | none => .eabort .typeError
      | .isThunk _ _ => .eabort .typeError
  | (.clog l () e, env) :: c =>
      match doLog l v e with
      | some (.exp e') => .estep (env, s, .exp e', c)
      | some (.val v') => smallReturn env s v' c
      | none => .eabort .typeError
  | (.cif () e1 e2, env) :: c =>
      match doIf v e1 e2 with
      | some e => .estep (env, s, .exp e, c)
      | none => .eabort .typeError
  | (.cmatCheck () pes errV, env) :: c =>
      if canPmatchAll env.c s.1 (pes.map Prod.fst) v then
        .estep (env, s, .val v, (.cmat () pes errV, env) :: c)
      else .eabort .typeError
  | (.cmat () [] errV, env) :: c => .estep (env, s, .exn errV, c)
  | (.cmat () ((p, e) :: pes) errV, env) :: c =>
      if (patBindings p).Nodup then
        match pmatch env.c s.1 p v [] with
        | .typeError => .eabort .typeError
        | .noMatch => .estep (env, s, .val v, (.cmat () pes errV, env) :: c)
        | .match env' =>
            .estep ({ env with v := nsAppend (alistToNs env') env.v },
              s, .exp e, c)
      else .eabort .typeError
  | (.clet n () e, env) :: c =>
      .estep ({ env with v := nsOptBind n v env.v }, s, .exp e, c)
  | (.ccon n vs () [], env) :: c =>
      if doConCheck env.c n (vs.length + 1) then
        match buildConv env.c n (v :: vs) with
        | none => .eabort .typeError
        | some v' => smallReturn env s v' c
      else .eabort .typeError
  | (.ccon n vs () (e :: es), env) :: c =>
      if doConCheck env.c n (vs.length + 1 + 1 + es.length) then
        smallPush env s e (.ccon n (v :: vs) () es) c
      else .eabort .typeError
  | (.ctannot () _, env) :: c => smallReturn env s v c
  | (.clannot () _, env) :: c => smallReturn env s v c

/-- HOL `e_step_def` (`smallStepScript.sml:188-251`). -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "e_step_def" 188]
noncomputable def smallEStep {σ : Type} (state : SmallStepState σ) : EStepResult σ :=
  match state with
  | (_, s, .val v, c) => smallContinue s v c
  | (env, s, .exp e, c) =>
      match e with
      | .lit l => smallReturn env s (.litv l) c
      | .raise e => smallPush env s e (.craise ()) c
      | .handle e pes => smallPush env s e (.chandle () pes) c
      | .con n es =>
          if doConCheck env.c n es.length then
            match es.reverse with
            | [] =>
                match buildConv env.c n [] with
                | none => .eabort .typeError
                | some v => smallReturn env s v c
            | e :: es' => smallPush env s e (.ccon n [] () es') c
          else .eabort .typeError
      | .var n =>
          match nsLookup env.v n with
          | none => .eabort .typeError
          | some v => smallReturn env s v c
      | .fn n e => smallReturn env s (.closure env n e) c
      | .app op es =>
          match es.reverse with
          | [] => smallApplication op env s [] c
          | e :: es' => smallPush env s e (.capp op [] () es') c
      | .log l e1 e2 => smallPush env s e1 (.clog l () e2) c
      | .if_ e1 e2 e3 => smallPush env s e1 (.cif () e2 e3) c
      | .mat e pes => smallPush env s e (.cmatCheck () pes bindExnV) c
      | .let_ n e1 e2 => smallPush env s e1 (.clet n () e2) c
      | .letrec funs e =>
          if ¬ (funs.map Prod.fst).Nodup then .eabort .typeError
          else .estep ({ env with v := buildRecEnv funs env env.v },
            s, .exp e, c)
      | .tannot e t => smallPush env s e (.ctannot () t) c
      | .lannot e l => smallPush env s e (.clannot () l) c
  | (env, s, .exn v, c) =>
      match c with
      | [] => .estuck
      | (.chandle () pes, env') :: c =>
          .estep (env, s, .val v, (.cmatCheck () pes v, env') :: c)
      | _ :: c => .estep (env, s, .exn v, c)

/-- HOL `e_step_reln_def` (`smallStepScript.sml:253-255`): rendered as a
    propositional relation `e_step st1 = Estep st2`. -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "e_step_reln_def" 253]
def smallEStepReln {σ : Type} (st1 st2 : SmallStepState σ) : Prop :=
  smallEStep st1 = .estep st2

/-- HOL `small_eval_def` (`smallStepScript.sml:258-270`), rendered as a Prop. -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "small_eval_def" 258]
def smallEval {σ : Type} (env : SemEnv Value) (s : Store Value × HolFfiState σ)
    (e : AstHOL.Exp) (c : List SmallCtxt)
    (r : (Store Value × HolFfiState σ) × Result Value Value) : Prop :=
  match r with
  | (s', .val v) =>
      ∃ env', Relation.ReflTransGen smallEStepReln
        (env, s, .exp e, c) (env', s', .val v, [])
  | (s', .err (.raise v)) =>
      ∃ env', Relation.ReflTransGen smallEStepReln
        (env, s, .exp e, c) (env', s', .exn v, [])
  | (s', .err (.abort a)) =>
      ∃ env' e' c', Relation.ReflTransGen smallEStepReln
        (env, s, .exp e, c) (env', s', e', c') ∧
        smallEStep (env', s', e', c') = .eabort a

/-- HOL `e_diverges_def` (`smallStepScript.sml:273-280`), rendered as a Prop. -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "e_diverges_def" 273]
def smallEDiverges {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (e : AstHOL.Exp) : Prop :=
  ∀ env' s' e' c',
    Relation.ReflTransGen smallEStepReln
      (env, s, .exp e, []) (env', s', e', c') →
    ∃ env'' s'' e'' c'',
      smallEStepReln (env', s', e', c') (env'', s'', e'', c'')

/-- HOL `Datatype decl_eval` (`smallStepScript.sml:297-302`). -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "decl_eval" 297]
inductive DeclEval where
  | decl : Dec → DeclEval
  | expVal : SemEnv Value → ExpValExn → List SmallCtxt → Locs → Pat → DeclEval
  | env : SemEnv Value → DeclEval

/-- HOL `Type small_decl_state = 'ffi state # decl_eval # decl_ctxt`
    (`smallStepScript.sml:304`). -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "small_decl_state" 304]
abbrev SmallDeclState (σ : Type) := State σ × DeclEval × DeclCtxt

/-- HOL `Datatype decl_step_result` (`smallStepScript.sml:307-312`). -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "decl_step_result" 307]
inductive DeclStepResult (σ : Type) where
  | dstep : SmallDeclState σ → DeclStepResult σ
  | dabort : Abort → DeclStepResult σ
  | ddone : DeclStepResult σ
  | draise : Value → DeclStepResult σ

/-- HOL `decl_continue_def` (`smallStepScript.sml:346-365`). -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "decl_continue_def" 346]
def smallDeclContinue {σ : Type} (env' : SemEnv Value) (st : State σ) :
    DeclCtxt → DeclStepResult σ
  | [] => .ddone
  | .cdmod mn env [] :: cs =>
      .dstep (st, .env (liftDecEnv mn (extendDecEnv env' env)), cs)
  | .cdmod mn env (d :: ds) :: cs =>
      .dstep (st, .decl d, .cdmod mn (extendDecEnv env' env) ds :: cs)
  | .cdlocalL lenv [] gds :: cs =>
      .dstep (st, .env emptyDecEnv,
        .cdlocalG (extendDecEnv env' lenv) emptyDecEnv gds :: cs)
  | .cdlocalL lenv (ld :: lds) gds :: cs =>
      .dstep (st, .decl ld,
        .cdlocalL (extendDecEnv env' lenv) lds gds :: cs)
  | .cdlocalG _lenv genv [] :: cs =>
      .dstep (st, .env (extendDecEnv env' genv), cs)
  | .cdlocalG lenv genv (gd :: gds) :: cs =>
      .dstep (st, .decl gd,
        .cdlocalG lenv (extendDecEnv env' genv) gds :: cs)

/-- HOL `decl_step_def` (`smallStepScript.sml:367-441`). -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "decl_step_def" 367]
noncomputable def smallDeclStep {σ : Type} (benv : SemEnv Value)
    (state : SmallDeclState σ) : DeclStepResult σ :=
  match state with
  | (st, dev, c) =>
    match dev with
    | .decl (.dlet locs p e) =>
        if (patBindings p).Nodup ∧
            everyExp (oneConCheck (collapseEnv benv c).c) e then
          .dstep (st, .expVal (collapseEnv benv c) (.exp e) [] locs p, c)
        else .dabort .typeError
    | .decl (.dletrec _locs funs) =>
        if (funs.map Prod.fst).Nodup ∧
            funs.all (fun (_, _, z) =>
              everyExp (oneConCheck (collapseEnv benv c).c) z) then
          .dstep (st, .env
            { v := buildRecEnv funs (collapseEnv benv c) nsEmpty,
              c := nsEmpty }, c)
        else .dabort .typeError
    | .decl (.dtype _locs tds) =>
        if tds.all checkDupCtors then
          .dstep ({ st with nextTypeStamp := st.nextTypeStamp + tds.length },
            .env { v := nsEmpty, c := buildTdefs st.nextTypeStamp tds }, c)
        else .dabort .typeError
    | .decl (.dtabbrev _locs _tvs _n _t) =>
        .dstep (st, .env emptyDecEnv, c)
    | .decl (.dexn _locs cn ts) =>
        let cns := nsSing cn (ts.length, .exnStamp st.nextExnStamp)
        .dstep ({ st with nextExnStamp := st.nextExnStamp + 1 },
          .env { v := nsEmpty, c := cns }, c)
    | .decl (.dmod mn ds) =>
        .dstep (st, .env emptyDecEnv, .cdmod mn emptyDecEnv ds :: c)
    | .decl (.dlocal lds gds) =>
        .dstep (st, .env emptyDecEnv, .cdlocalL emptyDecEnv lds gds :: c)
    | .decl (.denv n) =>
        match declareEnv st.evalState (collapseEnv benv c) with
        | some (x, es') =>
            .dstep ({ st with evalState := es' },
              .env { v := nsSing n x, c := nsEmpty }, c)
        | none => .dabort .typeError
    | .env env => smallDeclContinue env st c
    | .expVal env ev ec locs p =>
        match ev, ec with
        | .val v, [] =>
            if (patBindings p).Nodup then
              match pmatch (collapseEnv benv c).c st.refs p v [] with
              | .match newVals =>
                  .dstep (st, .env
                    { v := alistToNs newVals, c := nsEmpty }, c)
              | .noMatch => .draise bindExnV
              | .typeError => .dabort .typeError
            else .dabort .typeError
        | .exn v, [] => .draise v
        | _, _ =>
            match smallEStep (env, (st.refs, st.ffi), ev, ec) with
            | .estep (env', s', ev', ec') =>
                .dstep ({ st with refs := s'.1, ffi := s'.2 },
                  .expVal env' ev' ec' locs p, c)
            | .eabort a => .dabort a
            | .estuck => .ddone

/-- HOL `decl_step_reln_def` (`smallStepScript.sml:444-446`), rendered as a
    propositional relation `decl_step env st1 = Dstep st2`. -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "decl_step_reln_def" 444]
def smallDeclStepReln {σ : Type} (env : SemEnv Value)
    (st1 st2 : SmallDeclState σ) : Prop :=
  smallDeclStep env st1 = .dstep st2

/-- HOL `small_eval_dec_def` (`smallStepScript.sml:450-465`), rendered as a
    Prop. -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "small_eval_dec_def" 450]
def smallEvalDec {σ : Type} (env : SemEnv Value) (dst : SmallDeclState σ)
    (r : State σ × Result (SemEnv Value) Value) : Prop :=
  match r with
  | (st, .val e) =>
      Relation.ReflTransGen (smallDeclStepReln env) dst (st, .env e, [])
  | (st, .err (.raise v)) =>
      ∃ dev' dcs', Relation.ReflTransGen (smallDeclStepReln env)
        dst (st, dev', dcs') ∧
        smallDeclStep env (st, dev', dcs') = .draise v
  | (st, .err (.abort v)) =>
      ∃ dev' dcs', Relation.ReflTransGen (smallDeclStepReln env)
        dst (st, dev', dcs') ∧
        smallDeclStep env (st, dev', dcs') = .dabort v

/-- HOL `small_decl_diverges_def` (`smallStepScript.sml:467-472`), rendered
    as a Prop. -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "small_decl_diverges_def" 467]
def smallDeclDiverges {σ : Type} (env : SemEnv Value) (a : SmallDeclState σ) :
    Prop :=
  ∀ b, Relation.ReflTransGen (smallDeclStepReln env) a b →
    ∃ c, smallDeclStepReln env b c

end Flapjack.AltSemantics
