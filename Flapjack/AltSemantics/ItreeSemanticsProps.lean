module

public import Flapjack.AltSemantics.SmallStep
public import Flapjack.AltSemantics.ItreeSemantics
public import Flapjack.Misc.LprefixLub
public import Flapjack.Misc.Option
public import Flapjack.EvaluateProps
public import Flapjack.Misc.Rtc

@[expose] public section

/-!
# `itree_semanticsPropsScript`: properties of the itree-based CakeML semantics

Counterpart of
`cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml`.
The two semantics carriers use `HolDivItree` and the reviewed source smallStep
definitions from `Flapjack.AltSemantics.SmallStep`.
-/

namespace Flapjack.AltSemantics

open Flapjack Flapjack.AstHOL Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL
open Flapjack.Misc.Location Flapjack.Basis.Pure.MlString

/-! ## Step-counting definitions -/

/-- HOL `step_n_cml_def` (`itree_semanticsPropsScript.sml:17-20`), the
    expression-state version shadowed in HOL by the declaration rebinding. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "step_n_cml_def" 17]
noncomputable def stepNCmlExpr {σ : Type} : Nat → EStepResult σ → EStepResult σ
  | 0, e => e
  | n + 1, .estep st => stepNCmlExpr n (smallEStep st)
  | _, e => e

/-- HOL `is_halt_cml_def` (`itree_semanticsPropsScript.sml:23-27`), the
    expression-state version shadowed in HOL by the declaration rebinding. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "is_halt_cml_def" 23]
def isHaltCmlExpr {σ : Type} : EStepResult σ → Bool
  | .estep (_, _, .val _, []) => true
  | .estep (_, _, .exn _, []) => true
  | .eabort _ => true
  | _ => false

/-- HOL `step_to_halt_cml_def` (`itree_semanticsPropsScript.sml:30-34`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "step_to_halt_cml_def" 30]
noncomputable def stepToHaltCmlExpr {σ : Type} (e : EStepResult σ) :
    Option (EStepResult σ) :=
  match holOptionSome (fun n => isHaltCmlExpr (stepNCmlExpr n e) = true) with
  | none => none
  | some n => some (stepNCmlExpr n e)

/-- HOL `step_n_cml_def` (`itree_semanticsPropsScript.sml:37-40`), the
    declaration-state definition exported by the theory. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "step_n_cml_def" 37]
noncomputable def stepNCml {σ : Type} (env : SemEnv Value) :
    Nat → DeclStepResult σ → DeclStepResult σ
  | 0, d => d
  | n + 1, .dstep st => stepNCml env n (smallDeclStep env st)
  | _, d => d

/-- HOL `is_halt_cml_def` (`itree_semanticsPropsScript.sml:43-47`), the
    declaration-state definition exported by the theory. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "is_halt_cml_def" 43]
def isHaltCml {σ : Type} : DeclStepResult σ → Bool
  | .dstep _ => false
  | .dabort _ => true
  | .ddone => true
  | .draise _ => true

/-- HOL `dstep_to_halt_cml_def` (`itree_semanticsPropsScript.sml:50-54`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "dstep_to_halt_cml_def" 50]
noncomputable def dstepToHaltCml {σ : Type} (env : SemEnv Value)
    (e : DeclStepResult σ) : Option (DeclStepResult σ) :=
  match holOptionSome (fun n => isHaltCml (stepNCml env n e) = true) with
  | none => none
  | some n => some (stepNCml env n e)

/-! ## Expression and declaration relations -/

/-- HOL `Inductive result_rel` (`itree_semanticsPropsScript.sml:60-63`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "result_rel" 60]
inductive ResultRel : AppResult → Result Value Value → Prop where
  | rval (v : Value) : ResultRel (.rval v) (.val v)
  | rraise (v : Value) : ResultRel (.rraise v) (.err (.raise v))

/-- HOL `Inductive ctxt_frame_rel` (`itree_semanticsPropsScript.sml:65-78`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "ctxt_frame_rel" 65]
inductive CtxtFrameRel : CtxtFrame → SmallCtxtFrame → Prop where
  | craise : CtxtFrameRel .craise (.craise ())
  | chandle (pes : List (Pat × AstHOL.Exp)) :
      CtxtFrameRel (.chandle pes) (.chandle () pes)
  | capp (op : Op) (vs : List Value) (es : List AstHOL.Exp) :
      CtxtFrameRel (.capp op vs es) (.capp op vs () es)
  | cforce (n : Nat) : CtxtFrameRel (.cforce n) (.cforce n)
  | clog (lop : Lop) (e : AstHOL.Exp) :
      CtxtFrameRel (.clog lop e) (.clog lop () e)
  | cif (e1 e2 : AstHOL.Exp) :
      CtxtFrameRel (.cif e1 e2) (.cif () e1 e2)
  | cmatCheck (pes : List (Pat × AstHOL.Exp)) (v : Value) :
      CtxtFrameRel (.cmatCheck pes v) (.cmatCheck () pes v)
  | cmat (pes : List (Pat × AstHOL.Exp)) (v : Value) :
      CtxtFrameRel (.cmat pes v) (.cmat () pes v)
  | clet (vopt : Option VarN) (e : AstHOL.Exp) :
      CtxtFrameRel (.clet vopt e) (.clet vopt () e)
  | ccon (idopt : Option (Ident ModN ConN)) (vs : List Value)
      (es : List AstHOL.Exp) :
      CtxtFrameRel (.ccon idopt vs es) (.ccon idopt vs () es)
  | ctannot (ty : AstT) : CtxtFrameRel (.ctannot ty) (.ctannot () ty)
  | clannot (ls : Locs) : CtxtFrameRel (.clannot ls) (.clannot () ls)

/-- HOL `ctxt_rel_def` (`itree_semanticsPropsScript.sml:80-82`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "ctxt_rel_def" 80]
def ctxtRel {α : Type} (cs1 : List (CtxtFrame × α))
    (cs2 : List (SmallCtxtFrame × α)) : Prop :=
  List.Forall₂ (fun (c1, env1) (c2, env2) =>
    CtxtFrameRel c1 c2 ∧ env1 = env2) cs1 cs2

/-- HOL `Inductive step_result_rel`
    (`itree_semanticsPropsScript.sml:85-89`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "step_result_rel" 85]
inductive StepResultRel {σ : Type} : EstepResult → EStepResult σ → Prop where
  | estep {cs1 cs2 env ev ffi st} :
      ctxtRel cs1 cs2 →
      StepResultRel (.estep (env, st, ev, cs1))
        (.estep (env, (st, ffi), ev, cs2))
  | edone : StepResultRel .edone .estuck
  | etype_error : StepResultRel .etypeError (.eabort .typeError)

/-- HOL `dstate_rel_def` (`itree_semanticsPropsScript.sml:94-98`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "dstate_rel_def" 94]
def dstateRel {σ : Type} (dst : Dstate) (st : State σ) : Prop :=
  dst.refs = st.refs ∧ dst.nextTypeStamp = st.nextTypeStamp ∧
  dst.nextExnStamp = st.nextExnStamp ∧ dst.evalState = st.evalState

/-- HOL `Inductive deval_rel` (`itree_semanticsPropsScript.sml:102-106`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "deval_rel" 102]
inductive DevalRel : Deval → DeclEval → Prop where
  | decl (d : Dec) : DevalRel (.decl d) (.decl d)
  | env (e : SemEnv Value) : DevalRel (.env e) (.env e)
  | expVal {cs scs env ev l p} : ctxtRel cs scs →
      DevalRel (.expVal env ev cs l p) (.expVal env ev scs l p)

/-- HOL `Inductive dstep_result_rel`
    (`itree_semanticsPropsScript.sml:109-115`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "dstep_result_rel" 109]
inductive DstepResultRel {σ : Type} :
    DstepResult → DeclStepResult σ → Prop where
  | dstep {dcs dev1 dev2 dst st} :
      dstateRel dst st → DevalRel dev1 dev2 →
      DstepResultRel (.dstep dst dev1 dcs) (.dstep (st, dev2, dcs))
  | ddone : DstepResultRel .ddone .ddone
  | draise (v : Value) : DstepResultRel (.draise v) (.draise v)
  | dtypeError : DstepResultRel .dtypeError (.dabort .typeError)

/-! ## Trace prefix observation and FFI predicates -/

/-- HOL `trace_prefix_def` (`itree_semanticsPropsScript.sml:120-133`): play
    out an FFI trace prefix from the tree, using the path-function carrier
    `HolDivItree`.  The `invalid` root branch is unreachable by the carrier
    invariant and returns `([], NONE)`. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "trace_prefix_def" 120]
noncomputable def tracePrefix {α β : Type} :
    Nat → (HolOracle β × β) →
    HolDivItree (HolFfiOutcome ⊕ List (BitVec 8)) FfiEvent α →
    List HolIoEvent × Option α
  | 0, _, _ => ([], none)
  | n + 1, (oracle, ffiSt), t =>
      match h : t.rep [] with
      | .ret r => ([], some r)
      | .stuck => ([], none)
      | .invalid => ([], none)
      | .event e =>
          let s := e.1
          let conf := e.2.1
          let ws := e.2.2
          match oracle s ffiSt conf ws with
          | .ret ffiSt' ws' =>
              let (io, res) := tracePrefix n (oracle, ffiSt')
                (holDivTail t (.inr ws') e h)
              if ws.length ≠ ws'.length then (io, res)
              else ({ name := s, configuration := conf,
                      bytes := ws.zip ws' } :: io, res)
          | .final outcome =>
              tracePrefix n (oracle, ffiSt)
                (holDivTail t (.inl outcome) e h)

/-- HOL `is_Effi_def` (`itree_semanticsPropsScript.sml:136-138`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "is_Effi_def" 136]
def isEffi : EstepResult → Bool
  | .effi (.extCall _) _ _ _ _ _ _ => true
  | _ => false

/-- HOL `is_Dffi_def` (`itree_semanticsPropsScript.sml:141-143`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "is_Dffi_def" 141]
def isDffi : DstepResult → Bool
  | .dffi _ (.extCall _, _) _ _ _ => true
  | _ => false

/-- HOL `get_ffi_def` (`itree_semanticsPropsScript.sml:146-148`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "get_ffi_def" 146]
def getFfi {σ : Type} : EStepResult σ → Option (HolFfiState σ)
  | .estep (_, (_, ffi), _, _) => some ffi
  | _ => none

/-- HOL `dget_ffi_def` (`itree_semanticsPropsScript.sml:151-153`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "dget_ffi_def" 151]
def dgetFfi {σ : Type} : DeclStepResult σ → Option (HolFfiState σ)
  | .dstep (st, _, _) => some st.ffi
  | _ => none

/-! ## Simple relation and predicate results -/

/-- HOL `step_n_same` (`itree_semanticsPropsScript.sml:190-201`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "step_n_same" 190]
theorem holStepNSame :
    (∀ (env : SemEnv Value) (n : Nat), holStepN env n .ddone = .ddone) ∧
    (∀ (env : SemEnv Value) (n : Nat),
      holStepN env n .dtypeError = .dtypeError) ∧
    (∀ (env : SemEnv Value) (n : Nat) (st : Dstate)
      (ev : HolFfiName × List (BitVec 8) × List (BitVec 8) × Nat ×
        SemEnv Value × List Ctxt)
      (l : Locs) (p : Pat) (dcs : List DeclCtxtFrame),
      holStepN env n (.dffi st ev l p dcs) = .dffi st ev l p dcs) ∧
    (∀ (env : SemEnv Value) (n : Nat) (v : Value),
      holStepN env n (.draise v) = .draise v) ∧
    (∀ {σ : Type} (env : SemEnv Value) (n : Nat),
      stepNCml env n (.ddone : DeclStepResult σ) = .ddone) ∧
    (∀ {σ : Type} (env : SemEnv Value) (n : Nat) (err : Abort),
      stepNCml env n (.dabort err : DeclStepResult σ) = .dabort err) ∧
    ∀ {σ : Type} (env : SemEnv Value) (n : Nat) (v : Value),
      stepNCml env n (.draise v : DeclStepResult σ) = .draise v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro env n
    cases n with
    | zero => simp [holStepN]
    | succ n => simp [holStepN]
  · intro env n
    cases n with
    | zero => simp [holStepN]
    | succ n => simp [holStepN]
  · intro env n st ev l p dcs
    cases n with
    | zero => simp [holStepN]
    | succ n => simp [holStepN]
  · intro env n v
    cases n with
    | zero => simp [holStepN]
    | succ n => simp [holStepN]
  · intro σ env n
    cases n with
    | zero => simp [stepNCml]
    | succ n => simp [stepNCml]
  · intro σ env n err
    cases n with
    | zero => simp [stepNCml]
    | succ n => simp [stepNCml]
  · intro σ env n v
    cases n with
    | zero => simp [stepNCml]
    | succ n => simp [stepNCml]

/-- HOL `is_Effi_def` rebinding theorem
    (`itree_semanticsPropsScript.sml:203-208`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "is_Effi_def" 203]
theorem holIsEffiDef (e : EstepResult) :
    (isEffi e = true) ↔
      ∃ (s : MlString) (ws1 ws2 : List (BitVec 8)) (n : Nat)
        (env : SemEnv Value) (st : Store Value) (cs : List Ctxt),
        e = .effi (.extCall s) ws1 ws2 n env st cs := by
  cases e with
  | estep st => simp [isEffi]
  | effi name ws1 ws2 n env st cs =>
      cases name with
      | extCall s => simp [isEffi]
      | sharedMem op => simp [isEffi]
  | edone => simp [isEffi]
  | etypeError => simp [isEffi]

/-- HOL `is_Dffi_def` rebinding theorem
    (`itree_semanticsPropsScript.sml:210-215`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "is_Dffi_def" 210]
theorem holIsDffiDef (d : DstepResult) :
    (isDffi d = true) ↔
      ∃ (st : Dstate) (s : MlString)
        (ev0 : List (BitVec 8) × List (BitVec 8) × Nat ×
          SemEnv Value × List Ctxt)
        (l : Locs) (p : Pat) (dcs : List DeclCtxtFrame),
        d = .dffi st (.extCall s, ev0) l p dcs := by
  cases d with
  | dstep st dev dcs => simp [isDffi]
  | dtypeError => simp [isDffi]
  | ddone => simp [isDffi]
  | draise v => simp [isDffi]
  | dffi st ev l p dcs =>
      cases ev with
      | mk name rest =>
          cases name with
          | extCall s => simp [isDffi]
          | sharedMem op => simp [isDffi]

/-- HOL `step_result_rel_not_Effi`
    (`itree_semanticsPropsScript.sml:217-221`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "step_result_rel_not_Effi" 217]
theorem holStepResultRelNotEffi {σ : Type} :
    ∀ (e1 : EstepResult) (e2 : EStepResult σ),
      StepResultRel e1 e2 → ¬ (isEffi e1 = true) := by
  intro e1 e2 h
  cases h with
  | estep =>
      simp [isEffi]
  | edone =>
      simp [isEffi]
  | etype_error =>
      simp [isEffi]

/-- HOL `dstep_result_rel_not_Dffi`
    (`itree_semanticsPropsScript.sml:223-227`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "dstep_result_rel_not_Dffi" 223]
theorem holDstepResultRelNotDffi {σ : Type} :
    ∀ (a : DstepResult) (b : DeclStepResult σ),
      DstepResultRel a b → ¬ (isDffi a = true) := by
  intro a b h
  cases h with
  | dstep =>
      simp [isDffi]
  | ddone =>
      simp [isDffi]
  | draise =>
      simp [isDffi]
  | dtypeError =>
      simp [isDffi]

/-! ## Relating smallStep and itree step counting -/

/-- HOL `cml_application_thm`
    (`itree_semanticsPropsScript.sml:234`), the smallStep application
    definition equation. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "cml_application_thm" 234]
theorem holCmlApplicationThm {σ : Type} (op : Op) (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (vs : List Value)
    (c : List SmallCtxt) :
    smallApplication op env s vs c =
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
          | some (_s', .err (.abort a)) => .eabort a := by
  rfl

private theorem smallApplication_not_estuck {σ : Type} (op : Op)
    (env : SemEnv Value) (s : Store Value × HolFfiState σ) (vs : List Value)
    (c : List SmallCtxt) : smallApplication op env s vs c ≠ .estuck := by
  unfold smallApplication
  cases getOpClass op with
  | funApp =>
      cases doOpApp vs with
      | none => simp
      | some p =>
          cases p with
          | mk env' e => simp
  | force =>
      cases vs with
      | nil => simp
      | cons v rest =>
          cases rest with
          | nil =>
              cases v with
              | litv l => simp
              | conv st vals => simp
              | closure env' n e => simp
              | recclosure env' funs n => simp
              | loc b n =>
                  cases hd : destThunk [.loc b n] s.1 with
                  | badRef => simp [hd]
                  | notThunk => simp [hd]
                  | isThunk mode val =>
                      cases mode with
                      | evaluated => simp [hd]
                      | notEvaluated => simp [hd]
              | vectorv vals => simp
              | env st id => simp
          | cons w rest' => simp
  | evalOp =>
      cases doApp s op vs with
      | none => simp
      | some p =>
          cases p with
          | mk sp r =>
              cases r with
              | val v => simp [smallReturn]
              | err e =>
                  cases e with
                  | raise v => simp
                  | abort a => simp
  | simple =>
      cases doApp s op vs with
      | none => simp
      | some p =>
          cases p with
          | mk sp r =>
              cases r with
              | val v => simp [smallReturn]
              | err e =>
                  cases e with
                  | raise v => simp
                  | abort a => simp

/-- HOL `application_not_Estuck`
    (`itree_semanticsPropsScript.sml:236-241`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "application_not_Estuck" 236]
theorem holApplicationNotEstuck {σ : Type} (op : Op) (env : SemEnv Value)
    (stFfi : Store Value × HolFfiState σ) (vs : List Value)
    (cs : List SmallCtxt) : smallApplication op env stFfi vs cs ≠ .estuck :=
  smallApplication_not_estuck op env stFfi vs cs

private theorem smallContinue_eq_estuck {σ : Type}
    (s : Store Value × HolFfiState σ) (v : Value) (cs : List SmallCtxt) :
    smallContinue s v cs = .estuck ↔ cs = [] := by
  constructor
  · intro h
    cases cs with
    | nil => rfl
    | cons frame rest =>
        cases frame with
        | mk f env' =>
            cases f with
            | craise _ =>
                simp [smallContinue] at h
            | chandle _ pes =>
                simp [smallContinue, smallReturn] at h
            | capp op vs u es =>
                cases es with
                | nil =>
                    simp [smallContinue] at h
                    exact False.elim
                      (smallApplication_not_estuck op env' s (v :: vs) rest h)
                | cons e es' =>
                    simp [smallContinue, smallPush] at h
            | cforce n =>
                cases hd : destThunk [v] s.1 with
                | badRef =>
                    simp [smallContinue, hd] at h
                | notThunk =>
                    cases hs : storeAssign n (.thunk .evaluated v) s.1 with
                    | none =>
                        simp [smallContinue, hd, hs] at h
                    | some s' =>
                        simp [smallContinue, hd, hs, smallReturn] at h
                | isThunk mode val =>
                    simp [smallContinue, hd] at h
            | clog l _ e =>
                cases hl : doLog l v e with
                | none =>
                    simp [smallContinue, hl] at h
                | some res =>
                    cases res with
                    | exp e' =>
                        simp [smallContinue, hl] at h
                    | val v' =>
                        simp [smallContinue, hl, smallReturn] at h
            | cif _ e1 e2 =>
                cases hi : doIf v e1 e2 with
                | none =>
                    simp [smallContinue, hi] at h
                | some e =>
                    simp [smallContinue, hi] at h
            | cmatCheck _ pes errV =>
                by_cases hp : canPmatchAll env'.c s.1 (pes.map Prod.fst) v = true
                · simp [smallContinue, hp] at h
                · simp [smallContinue, hp] at h
            | cmat _ pes errV =>
                cases pes with
                | nil => simp [smallContinue] at h
                | cons pe restPes =>
                    cases pe with
                    | mk p e =>
                        by_cases hb : (patBindings p).Nodup
                        · simp only [smallContinue, hb, if_true] at h
                          cases hp : pmatch env'.c s.1 p v [] with
                          | typeError => simp [hp] at h
                          | noMatch => simp [hp] at h
                          | «match» env'' => simp [hp] at h
                        · simp [smallContinue, hb] at h
            | clet n _ e =>
                simp [smallContinue] at h
            | ccon n vs _ es =>
                cases es with
                | nil =>
                    by_cases hc : doConCheck env'.c n (vs.length + 1) = true
                    · simp only [smallContinue, hc, if_true] at h
                      cases hb : buildConv env'.c n (v :: vs) with
                      | none => simp [hb] at h
                      | some v' => simp [hb, smallReturn] at h
                    · simp [smallContinue, hc] at h
                | cons e es' =>
                    by_cases hc : doConCheck env'.c n
                        (vs.length + 1 + 1 + es'.length) = true
                    · simp [smallContinue, hc, smallPush] at h
                    · simp [smallContinue, hc] at h
            | ctannot _ _ =>
                simp [smallContinue, smallReturn] at h
            | clannot _ _ =>
                simp [smallContinue, smallReturn] at h
  · intro hc
    cases hc
    simp [smallContinue]

private theorem smallEStep_exp_ne_estuck {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (e : AstHOL.Exp)
    (c : List SmallCtxt) :
    smallEStep (env, s, .exp e, c) ≠ .estuck := by
  cases e with
  | lit l =>
      simp [smallEStep, smallReturn]
  | raise e =>
      simp [smallEStep, smallPush]
  | handle e pes =>
      simp [smallEStep, smallPush]
  | con n es =>
      by_cases hc : doConCheck env.c n es.length = true
      · cases hr : es.reverse with
        | nil =>
            cases hb : buildConv env.c n [] with
            | none =>
                simp [smallEStep, hc, hr, hb]
            | some v =>
                simp [smallEStep, hc, hr, hb, smallReturn]
        | cons e es' =>
            simp [smallEStep, hc, hr, smallPush]
      · simp [smallEStep, hc]
  | var n =>
      cases h : nsLookup env.v n with
      | none =>
          simp [smallEStep, h]
      | some v =>
          simp [smallEStep, h, smallReturn]
  | fn n e =>
      simp [smallEStep, smallReturn]
  | app op es =>
      cases h : es.reverse with
      | nil =>
          simp [smallEStep, h, smallApplication_not_estuck]
      | cons e es' =>
          simp [smallEStep, h, smallPush]
  | log l e1 e2 =>
      simp [smallEStep, smallPush]
  | if_ e1 e2 e3 =>
      simp [smallEStep, smallPush]
  | mat e pes =>
      simp [smallEStep, smallPush]
  | let_ n e1 e2 =>
      simp [smallEStep, smallPush]
  | letrec funs e =>
      by_cases hd : (funs.map Prod.fst).Nodup
      · simp [smallEStep, hd]
      · simp [smallEStep, hd]
  | tannot e t =>
      simp [smallEStep, smallPush]
  | lannot e l =>
      simp [smallEStep, smallPush]

private theorem smallEStep_exn_eq_estuck {σ : Type} (env : SemEnv Value)
    (s : Store Value × HolFfiState σ) (v : Value) (c : List SmallCtxt) :
    smallEStep (env, s, .exn v, c) = .estuck ↔ c = [] := by
  constructor
  · intro h
    cases c with
    | nil => rfl
    | cons frame rest =>
        cases frame with
        | mk f env' =>
            cases f
            all_goals simp [smallEStep] at h
  · intro hc
    subst hc
    simp [smallEStep]

/-- HOL `e_step_to_Estuck` (`itree_semanticsPropsScript.sml:243-253`).  The
    source's unconstrained existential `env'` in the second disjunct is
    vacuous and omitted; every payload type is already fixed by `ev = Exn v`. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "e_step_to_Estuck" 243]
theorem holEStepToEstuck {σ : Type} (env : SemEnv Value)
    (stFfi : Store Value × HolFfiState σ) (ev : ExpValExn)
    (cs : List SmallCtxt) :
    smallEStep (env, stFfi, ev, cs) = .estuck ↔
      (∃ v, ev = .val v ∧ cs = []) ∨
      (∃ v, ev = .exn v ∧ cs = []) := by
  constructor
  · intro h
    cases ev with
    | val v =>
        left
        have hc := (smallContinue_eq_estuck stFfi v cs).mp h
        exact ⟨v, rfl, hc⟩
    | exp e =>
        exact False.elim (smallEStep_exp_ne_estuck env stFfi e cs h)
    | exn v =>
        by_cases hc : cs = []
        · exact Or.inr ⟨v, rfl, hc⟩
        · have heq := (smallEStep_exn_eq_estuck env stFfi v cs).mp h
          exact False.elim (hc heq)
  · intro h
    rcases h with ⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩
    · simp [smallEStep, smallContinue]
    · simp [smallEStep]

/-- HOL `step_n_cml_eq_Dstep`
    (`itree_semanticsPropsScript.sml:255-263`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "step_n_cml_eq_Dstep" 255]
theorem holStepNCmlEqDstep {σ : Type} (env : SemEnv Value) (n : Nat)
    (e : DeclStepResult σ) (st : SmallDeclState σ)
    (h : stepNCml env n e = .dstep st) :
    ∀ m, m < n → ∃ st' : SmallDeclState σ,
      stepNCml env m e = .dstep st' := by
  intro m hm
  induction n generalizing e m with
  | zero =>
      exact (Nat.not_lt_zero m hm).elim
  | succ n ih =>
      cases e with
      | dstep st0 =>
          cases m with
          | zero =>
              exact ⟨st0, by simp [stepNCml]⟩
          | succ m' =>
              simp [stepNCml] at h
              obtain ⟨st', h'⟩ :=
                ih (smallDeclStep env st0) h m' (Nat.lt_of_succ_lt_succ hm)
              exact ⟨st', by simpa [stepNCml] using h'⟩
      | dabort err =>
          simp [stepNCml] at h
      | ddone =>
          simp [stepNCml] at h
      | draise v =>
          simp [stepNCml] at h

/-- HOL `step_n_cml_alt_def`
    (`itree_semanticsPropsScript.sml:265-275`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "step_n_cml_alt_def" 265]
theorem holStepNCmlAltDef {σ : Type} (env : SemEnv Value)
    (e : DeclStepResult σ) (n : Nat) :
    stepNCml env 0 e = e ∧
      stepNCml env (n + 1) e =
        match stepNCml env n e with
        | .dstep st => smallDeclStep env st
        | .dabort err => .dabort err
        | .ddone => .ddone
        | .draise v => .draise v := by
  constructor
  · simp [stepNCml]
  · induction n generalizing e with
    | zero =>
        cases e
        all_goals simp [stepNCml]
    | succ n ih =>
        cases e with
        | dstep st =>
            have hd : stepNCml env (n + 1 + 1) (.dstep st) =
                stepNCml env (n + 1) (smallDeclStep env st) := by
              simp [stepNCml]
            have hr : stepNCml env (n + 1) (.dstep st) =
                stepNCml env n (smallDeclStep env st) := by
              simp [stepNCml]
            rw [hd, ih (smallDeclStep env st), hr]
        | dabort err =>
            simp [stepNCml]
        | ddone =>
            simp [stepNCml]
        | draise v =>
            simp [stepNCml]

/-- HOL `step_n_cml_add` (`itree_semanticsPropsScript.sml:277-282`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "step_n_cml_add" 277]
theorem holStepNCmlAdd {σ : Type} (env : SemEnv Value)
    (a b : Nat) (e : DeclStepResult σ) :
    stepNCml env (a + b) e = stepNCml env a (stepNCml env b e) := by
  induction a generalizing e with
  | zero =>
      simp [stepNCml]
  | succ a ih =>
      rw [Nat.succ_add]
      rw [(holStepNCmlAltDef env e (a + b)).2]
      rw [(holStepNCmlAltDef env (stepNCml env b e) a).2]
      rw [ih e]

private theorem stepNCml_dabort {σ : Type} (env : SemEnv Value) (n : Nat)
    (err : Abort) :
    stepNCml env n (.dabort err : DeclStepResult σ) = .dabort err :=
  holStepNSame.2.2.2.2.2.1 env n err

private theorem stepNCml_ddone {σ : Type} (env : SemEnv Value) (n : Nat) :
    stepNCml env n (.ddone : DeclStepResult σ) = .ddone :=
  holStepNSame.2.2.2.2.1 env n

private theorem stepNCml_draise {σ : Type} (env : SemEnv Value) (n : Nat)
    (v : Value) :
    stepNCml env n (.draise v : DeclStepResult σ) = .draise v :=
  holStepNSame.2.2.2.2.2.2 env n v

private theorem isHaltCml_stepNCml_add {σ : Type} (env : SemEnv Value)
    (n k : Nat) (e : DeclStepResult σ)
    (h : isHaltCml (stepNCml env n e) = true) :
    stepNCml env (n + k) e = stepNCml env n e := by
  rw [Nat.add_comm n k, holStepNCmlAdd]
  cases hstep : stepNCml env n e with
  | dstep st =>
      simp [isHaltCml, hstep] at h
  | dabort err =>
      simp [stepNCml_dabort]
  | ddone =>
      simp [stepNCml_ddone]
  | draise v =>
      simp [stepNCml_draise]

/-- HOL `is_halt_cml_step_n_cml_eq`
    (`itree_semanticsPropsScript.sml:284-295`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "is_halt_cml_step_n_cml_eq" 284]
theorem holIsHaltCmlStepNCmlEq {σ : Type} :
    ∀ (n m : Nat) (e : DeclStepResult σ) (env : SemEnv Value),
      isHaltCml (stepNCml env n e) = true ∧
      isHaltCml (stepNCml env m e) = true →
      stepNCml env n e = stepNCml env m e := by
  intro n m e env h
  rcases lt_trichotomy n m with hlt | heq | hgt
  · have hm : m = n + (m - n) := by omega
    have hstep := isHaltCml_stepNCml_add env n (m - n) e h.1
    rw [← hm] at hstep
    exact hstep.symm
  · subst heq
    rfl
  · have hn : n = m + (n - m) := by omega
    have hstep := isHaltCml_stepNCml_add env m (n - m) e h.2
    rw [← hn] at hstep
    exact hstep

/-- HOL `decl_step_reln_eq_step_n_cml`
    (`itree_semanticsPropsScript.sml:300-317`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "decl_step_reln_eq_step_n_cml" 300]
theorem holDeclStepRelnEqStepNCml {σ : Type} (env : SemEnv Value)
    (st1 st2 : SmallDeclState σ) :
    Relation.ReflTransGen (smallDeclStepReln env) st1 st2 ↔
      ∃ n, stepNCml env n (.dstep st1) = .dstep st2 := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, by simp [stepNCml]⟩
    | @tail middle last hsteps hstep ih =>
        obtain ⟨n, hn⟩ := ih
        refine ⟨n + 1, ?_⟩
        rw [(holStepNCmlAltDef env (.dstep st1) n).2, hn]
        exact hstep
  · rintro ⟨n, hn⟩
    induction n generalizing st1 st2 with
    | zero =>
        have hst : st1 = st2 := by
          simpa [stepNCml] using hn
        subst hst
        exact Relation.ReflTransGen.refl
    | succ n ih =>
        rw [(holStepNCmlAltDef env (.dstep st1) n).2] at hn
        cases hmid : stepNCml env n (.dstep st1) with
        | dstep mid =>
            simp only [hmid] at hn
            exact Relation.ReflTransGen.tail (ih st1 mid hmid) hn
        | dabort err =>
            simp [hmid] at hn
        | ddone =>
            simp [hmid] at hn
        | draise v =>
            simp [hmid] at hn

/-- HOL `small_eval_dec_eq_step_n_cml`
    (`itree_semanticsPropsScript.sml:319-333`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "small_eval_dec_eq_step_n_cml" 319]
theorem holSmallEvalDecEqStepNCml {σ : Type} (env : SemEnv Value)
    (dst : SmallDeclState σ) (st : State σ) (e : SemEnv Value)
    (v : Value) (err : Abort) :
    (smallEvalDec env dst (st, .val e) ↔
      ∃ n, stepNCml env n (.dstep dst) = .dstep (st, .env e, [])) ∧
    (smallEvalDec env dst (st, .err (.raise v)) ↔
      ∃ (n : Nat) (dev : DeclEval) (dcs : DeclCtxt),
        stepNCml env n (.dstep dst) = .dstep (st, dev, dcs) ∧
        smallDeclStep env (st, dev, dcs) = .draise v) ∧
    (smallEvalDec env dst (st, .err (.abort err)) ↔
      ∃ (n : Nat) (dev : DeclEval) (dcs : DeclCtxt),
        stepNCml env n (.dstep dst) = .dstep (st, dev, dcs) ∧
        smallDeclStep env (st, dev, dcs) = .dabort err) := by
  constructor
  · simp only [smallEvalDec]
    exact holDeclStepRelnEqStepNCml env dst (st, .env e, [])
  · constructor
    · constructor
      · intro h
        rcases h with ⟨dev, dcs, hrtc, hstep⟩
        obtain ⟨n, hn⟩ :=
          (holDeclStepRelnEqStepNCml env dst (st, dev, dcs)).mp hrtc
        exact ⟨n, dev, dcs, hn, hstep⟩
      · rintro ⟨n, dev, dcs, hn, hstep⟩
        exact ⟨dev, dcs,
          (holDeclStepRelnEqStepNCml env dst (st, dev, dcs)).mpr ⟨n, hn⟩,
          hstep⟩
    · constructor
      · intro h
        rcases h with ⟨dev, dcs, hrtc, hstep⟩
        obtain ⟨n, hn⟩ :=
          (holDeclStepRelnEqStepNCml env dst (st, dev, dcs)).mp hrtc
        exact ⟨n, dev, dcs, hn, hstep⟩
      · rintro ⟨n, dev, dcs, hn, hstep⟩
        exact ⟨dev, dcs,
          (holDeclStepRelnEqStepNCml env dst (st, dev, dcs)).mpr ⟨n, hn⟩,
          hstep⟩

private theorem exists_dstep_iff_isHaltCml_false {σ : Type}
    (r : DeclStepResult σ) :
    (∃ st : SmallDeclState σ, r = .dstep st) ↔ isHaltCml r = false := by
  cases r with
  | dstep st => simp [isHaltCml]
  | dabort err => simp [isHaltCml]
  | ddone => simp [isHaltCml]
  | draise v => simp [isHaltCml]

private theorem dstepToHaltCml_dstep_eq_none_iff {σ : Type}
    (env : SemEnv Value) (dst : SmallDeclState σ) :
    dstepToHaltCml env (.dstep dst : DeclStepResult σ) = none ↔
      ∀ n, ∃ st : SmallDeclState σ,
        stepNCml env n (.dstep dst : DeclStepResult σ) = .dstep st := by
  unfold dstepToHaltCml
  cases h : holOptionSome
      (fun n => isHaltCml (stepNCml env n (.dstep dst)) = true) with
  | none =>
      have hall := holOptionSome_none h
      constructor
      · intro _ n
        have hnf := exists_dstep_iff_isHaltCml_false
          (stepNCml env n (.dstep dst))
        apply hnf.mpr
        cases hv : isHaltCml (stepNCml env n (.dstep dst)) with
        | false => rfl
        | true => exact absurd hv (hall n)
      · intro _
        rfl
  | some k =>
      have hk := holOptionSome_some h
      constructor
      · intro hcontra
        cases hcontra
      · intro hall
        obtain ⟨st, hst⟩ := hall k
        have htrue : isHaltCml (.dstep st) = true := by
          rw [← hst]
          exact hk
        simp [isHaltCml] at htrue

/-- HOL `dec_diverges_eq_step_to_halt_cml`
    (`itree_semanticsPropsScript.sml:335-353`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "dec_diverges_eq_step_to_halt_cml" 335]
theorem holDecDivergesEqStepToHaltCml {σ : Type} (env : SemEnv Value)
    (dst : SmallDeclState σ) :
    smallDeclDiverges env dst ↔
      dstepToHaltCml env (.dstep dst : DeclStepResult σ) = none := by
  rw [dstepToHaltCml_dstep_eq_none_iff]
  constructor
  · intro hdiv n
    induction n with
    | zero => exact ⟨dst, by simp [stepNCml]⟩
    | succ n ih =>
        obtain ⟨st, hst⟩ := ih
        have hrtc : Relation.ReflTransGen (smallDeclStepReln env) dst st :=
          (holDeclStepRelnEqStepNCml env dst st).mpr ⟨n, hst⟩
        obtain ⟨c, hc⟩ := hdiv st hrtc
        refine ⟨c, ?_⟩
        rw [(holStepNCmlAltDef env (.dstep dst) n).2, hst]
        exact hc
  · intro hall b hrtc
    obtain ⟨n, hn⟩ := (holDeclStepRelnEqStepNCml env dst b).mp hrtc
    obtain ⟨st, hst⟩ := hall n
    have hb : b = st := by
      have hEq : DeclStepResult.dstep b = DeclStepResult.dstep st :=
        hn.symm.trans hst
      exact (DeclStepResult.dstep.injEq b st).mp hEq
    subst b
    obtain ⟨c, hc⟩ := hall (n + 1)
    rw [(holStepNCmlAltDef env (.dstep dst) n).2, hn] at hc
    exact ⟨c, hc⟩


private theorem holDivTail_vis {α ε ρ : Type} (e : ε)
    (g : α → HolDivItree α ε ρ) (a : α) :
    holDivTail (holDivVis e g) a e (holDivVis_rep_nil e g) = g a := by
  apply holDivItree_ext_rep
  funext p
  simp [holDivTail, holDivVis_rep_cons]

private theorem tracePrefix_succ_ret {α β : Type} (n : Nat)
    (oracle : HolOracle β) (ffi : β) (r : α) :
    tracePrefix (n + 1) (oracle, ffi)
      (holDivTreeRet (α := HolFfiOutcome ⊕ List (BitVec 8))
        (ε := FfiEvent) (ρ := α) r) = ([], some r) := by
  unfold tracePrefix
  simp [holDivRet_rep_nil]

private theorem tracePrefix_succ_div {α β : Type} (n : Nat)
    (oracle : HolOracle β) (ffi : β) :
    tracePrefix (n + 1) (oracle, ffi)
      (holDivDiv (α := HolFfiOutcome ⊕ List (BitVec 8))
        (ε := FfiEvent) (ρ := α)) = ([], none) := by
  unfold tracePrefix
  simp [holDivDiv_rep_nil]

private theorem tracePrefix_succ_vis {α β : Type} (n : Nat)
    (oracle : HolOracle β) (ffi : β)
    (s : HolFfiName) (conf ws : List (BitVec 8))
    (f : HolFfiOutcome ⊕ List (BitVec 8) →
      HolDivItree (HolFfiOutcome ⊕ List (BitVec 8)) FfiEvent α) :
    tracePrefix (n + 1) (oracle, ffi)
      (holDivVis (α := HolFfiOutcome ⊕ List (BitVec 8)) (ε := FfiEvent)
        (ρ := α) (s, conf, ws) f) =
      match oracle s ffi conf ws with
      | .ret ffiSt' ws' =>
          let (io, res) := tracePrefix n (oracle, ffiSt') (f (.inr ws'))
          if ws.length ≠ ws'.length then (io, res)
          else ({ name := s, configuration := conf,
                  bytes := ws.zip ws' } :: io, res)
      | .final outcome =>
          tracePrefix n (oracle, ffi) (f (.inl outcome)) := by
  conv_lhs => unfold tracePrefix
  simp [holDivTail_vis]


/-- HOL `trace_prefix_Div` (`itree_semanticsPropsScript.sml:382-386`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "trace_prefix_Div" 382]
theorem holTracePrefixDiv {α β : Type} (n : Nat) (oracle : HolOracle β)
    (ffiSt : β) :
    tracePrefix n (oracle, ffiSt)
      (holDivDiv (α := HolFfiOutcome ⊕ List (BitVec 8))
        (ε := FfiEvent) (ρ := α)) = ([], none) := by
  cases n with
  | zero => rfl
  | succ n => exact tracePrefix_succ_div n oracle ffiSt

/-- HOL `trace_prefix_prefix`
    (`itree_semanticsPropsScript.sml:360-372`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "trace_prefix_prefix" 360]
theorem holTracePrefixPrefix {α β : Type} :
    ∀ (n m : Nat) (oracle : HolOracle α) (ffi : α)
      (t : HolDivItree (HolFfiOutcome ⊕ List (BitVec 8)) FfiEvent β)
      (io : List HolIoEvent) (res : Option β)
      (io' : List HolIoEvent) (res' : Option β),
      n ≤ m ∧ tracePrefix n (oracle, ffi) t = (io, res) ∧
        tracePrefix m (oracle, ffi) t = (io', res') → io <+: io' := by
  intro n
  induction n with
  | zero =>
      intro m oracle ffi t io res io' res' h
      have hio : io = [] := by
        have hfst := congrArg Prod.fst h.2.1
        simpa [tracePrefix] using hfst
      subst hio
      simp
  | succ n ih =>
      intro m oracle ffi t io res io' res' h
      rcases h with ⟨hle, h1, h2⟩
      cases m with
      | zero => omega
      | succ m =>
          have hle' : n ≤ m := Nat.le_of_succ_le_succ hle
          rcases holDivItree_cases t with ⟨r, rfl⟩ | hdiv | ⟨e, g, rfl⟩
          · rw [tracePrefix_succ_ret n oracle ffi r] at h1
            rw [tracePrefix_succ_ret m oracle ffi r] at h2
            have hio : io = [] := by
              injection h1 with h1f _
              exact h1f.symm
            have hio' : io' = [] := by
              injection h2 with h2f _
              exact h2f.symm
            subst hio
            subst hio'
            simp
          · subst hdiv
            rw [tracePrefix_succ_div n oracle ffi] at h1
            rw [tracePrefix_succ_div m oracle ffi] at h2
            have hio : io = [] := by
              injection h1 with h1f _
              exact h1f.symm
            have hio' : io' = [] := by
              injection h2 with h2f _
              exact h2f.symm
            subst hio
            subst hio'
            simp
          · rcases e with ⟨s, conf, ws⟩
            rw [tracePrefix_succ_vis n oracle ffi s conf ws g] at h1
            rw [tracePrefix_succ_vis m oracle ffi s conf ws g] at h2
            cases hor : oracle s ffi conf ws with
            | final outcome =>
                simp only [hor] at h1 h2
                exact ih m oracle ffi (g (.inl outcome)) io res io' res'
                  ⟨hle', h1, h2⟩
            | ret ffiSt' ws' =>
                simp only [hor] at h1 h2
                cases hpn : tracePrefix n (oracle, ffiSt') (g (.inr ws')) with
                | mk ion resn =>
                    cases hpm : tracePrefix m (oracle, ffiSt') (g (.inr ws')) with
                    | mk iom resm =>
                        simp only [hpn, hpm] at h1 h2
                        have hpref := ih m oracle ffiSt' (g (.inr ws'))
                          ion resn iom resm ⟨hle', hpn, hpm⟩
                        by_cases hlen : ws.length = ws'.length
                        · have hne : ¬ (ws.length ≠ ws'.length) := by
                            simp [hlen]
                          rw [if_neg hne] at h1 h2
                          have h1f :
                              (({ name := s, configuration := conf,
                                  bytes := ws.zip ws' } : HolIoEvent) :: ion) =
                                io := by
                            injection h1 with hf _
                          have h2f :
                              (({ name := s, configuration := conf,
                                  bytes := ws.zip ws' } : HolIoEvent) :: iom) =
                                io' := by
                            injection h2 with hf _
                          rw [← h1f, ← h2f]
                          exact List.cons_prefix_cons.mpr ⟨rfl, hpref⟩
                        · rw [if_pos hlen] at h1 h2
                          have h1f : ion = io := by
                            injection h1 with hf _
                          have h2f : iom = io' := by
                            injection h2 with hf _
                          rw [← h1f, ← h2f]
                          exact hpref


/-- HOL `trace_prefix_SOME_mono`
    (`itree_semanticsPropsScript.sml:388-400`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "trace_prefix_SOME_mono" 388]
theorem holTracePrefixSomeMono {α β : Type} :
    ∀ (m n : Nat) (oracle : HolOracle α) (ffiSt : α)
      (t : HolDivItree (HolFfiOutcome ⊕ List (BitVec 8)) FfiEvent β)
      (io : List HolIoEvent) (res : β),
      tracePrefix n (oracle, ffiSt) t = (io, some res) ∧ n ≤ m →
      tracePrefix m (oracle, ffiSt) t = (io, some res) := by
  intro m
  induction m with
  | zero =>
      intro n oracle ffiSt t io res h
      have hn : n = 0 := Nat.eq_zero_of_le_zero h.2
      subst hn
      have hval := h.1
      simp [tracePrefix] at hval
  | succ m ih =>
      intro n oracle ffiSt t io res h
      rcases h with ⟨hval, hle⟩
      cases n with
      | zero =>
          simp [tracePrefix] at hval
      | succ n =>
          have hle' : n ≤ m := Nat.le_of_succ_le_succ hle
          rcases holDivItree_cases t with ⟨r, rfl⟩ | hdiv | ⟨e, g, rfl⟩
          · rw [tracePrefix_succ_ret n oracle ffiSt r] at hval
            have hpair := Prod.mk.injEq _ _ _ _ |>.mp hval
            obtain ⟨rfl, hreseq⟩ := hpair
            have hres : r = res := Option.some.inj hreseq
            subst hres
            exact tracePrefix_succ_ret m oracle ffiSt r
          · subst hdiv
            rw [tracePrefix_succ_div n oracle ffiSt] at hval
            simp at hval
          · rcases e with ⟨s, conf, ws⟩
            rw [tracePrefix_succ_vis n oracle ffiSt s conf ws g] at hval
            cases hor : oracle s ffiSt conf ws with
            | final outcome =>
                simp only [hor] at hval
                have hih := ih n oracle ffiSt (g (.inl outcome)) io res
                  ⟨hval, hle'⟩
                rw [tracePrefix_succ_vis m oracle ffiSt s conf ws g, hor]
                exact hih
            | ret ffiSt' ws' =>
                simp only [hor] at hval
                cases hpn : tracePrefix n (oracle, ffiSt') (g (.inr ws')) with
                | mk ion resn =>
                    simp only [hpn] at hval
                    by_cases hlen : ws.length = ws'.length
                    · have hne : ¬ (ws.length ≠ ws'.length) := by
                        simp [hlen]
                      rw [if_neg hne] at hval
                      have hpair := Prod.mk.injEq _ _ _ _ |>.mp hval
                      obtain ⟨hioeq, hreseq⟩ := hpair
                      have hnval :
                          tracePrefix n (oracle, ffiSt') (g (.inr ws')) =
                            (ion, some res) := by
                        rw [hpn]
                        exact Prod.ext rfl hreseq
                      have htail :
                          tracePrefix m (oracle, ffiSt') (g (.inr ws')) =
                            (ion, some res) :=
                        ih n oracle ffiSt' (g (.inr ws')) ion res
                          ⟨hnval, hle'⟩
                      rw [tracePrefix_succ_vis m oracle ffiSt s conf ws g]
                      simp only [hor]
                      rw [if_neg hne]
                      rw [htail]
                      exact Prod.ext hioeq rfl
                    · have hne : ws.length ≠ ws'.length := hlen
                      rw [if_pos hne] at hval
                      have hpair := Prod.mk.injEq _ _ _ _ |>.mp hval
                      obtain ⟨hioeq, hreseq⟩ := hpair
                      have hnval :
                          tracePrefix n (oracle, ffiSt') (g (.inr ws')) =
                            (ion, some res) := by
                        rw [hpn]
                        exact Prod.ext rfl hreseq
                      have htail :
                          tracePrefix m (oracle, ffiSt') (g (.inr ws')) =
                            (ion, some res) :=
                        ih n oracle ffiSt' (g (.inr ws')) ion res
                          ⟨hnval, hle'⟩
                      rw [tracePrefix_succ_vis m oracle ffiSt s conf ws g]
                      simp only [hor]
                      rw [if_pos hne]
                      rw [htail]
                      exact Prod.ext hioeq rfl

/-- HOL `trace_prefix_NONE_mono`
    (`itree_semanticsPropsScript.sml:402-413`).  The source's unconstrained
    existential `res` type variable is vacuous and omitted. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "trace_prefix_NONE_mono" 402]
theorem holTracePrefixNoneMono {α β : Type} :
    ∀ (m n : Nat) (oracle : HolOracle α) (ffiSt : α)
      (t : HolDivItree (HolFfiOutcome ⊕ List (BitVec 8)) FfiEvent β)
      (io : List HolIoEvent),
      tracePrefix m (oracle, ffiSt) t = (io, none) ∧ n ≤ m →
      ∃ io', io' <+: io ∧ tracePrefix n (oracle, ffiSt) t = (io', none) := by
  intro m
  induction m with
  | zero =>
      intro n oracle ffiSt t io h
      have hn : n = 0 := Nat.eq_zero_of_le_zero h.2
      subst hn
      have hio : io = [] := by
        have hfst := congrArg Prod.fst h.1
        simpa [tracePrefix] using hfst
      subst hio
      exact ⟨[], by simp, rfl⟩
  | succ m ih =>
      intro n oracle ffiSt t io h
      rcases h with ⟨hval, hle⟩
      cases n with
      | zero =>
          exact ⟨[], by simp, rfl⟩
      | succ n =>
          have hle' : n ≤ m := Nat.le_of_succ_le_succ hle
          rcases holDivItree_cases t with ⟨r, rfl⟩ | hdiv | ⟨e, g, rfl⟩
          · rw [tracePrefix_succ_ret m oracle ffiSt r] at hval
            simp at hval
          · subst hdiv
            rw [tracePrefix_succ_div m oracle ffiSt] at hval
            have hio : io = [] := by
              have hfst := congrArg Prod.fst hval
              simpa using hfst.symm
            subst hio
            exact ⟨[], by simp, tracePrefix_succ_div n oracle ffiSt⟩
          · rcases e with ⟨s, conf, ws⟩
            rw [tracePrefix_succ_vis m oracle ffiSt s conf ws g] at hval
            cases hor : oracle s ffiSt conf ws with
            | final outcome =>
                simp only [hor] at hval
                obtain ⟨io', hpref, hk⟩ :=
                  ih n oracle ffiSt (g (.inl outcome)) io ⟨hval, hle'⟩
                refine ⟨io', hpref, ?_⟩
                rw [tracePrefix_succ_vis n oracle ffiSt s conf ws g, hor]
                exact hk
            | ret ffiSt' ws' =>
                simp only [hor] at hval
                cases hpm :
                    tracePrefix m (oracle, ffiSt') (g (.inr ws')) with
                | mk iom resm =>
                    simp only [hpm] at hval
                    by_cases hlen : ws.length = ws'.length
                    · have hne : ¬ (ws.length ≠ ws'.length) := by
                        simp [hlen]
                      rw [if_neg hne] at hval
                      have hpair := Prod.mk.injEq _ _ _ _ |>.mp hval
                      obtain ⟨hioeq, hresm⟩ := hpair
                      have hpmnone :
                          tracePrefix m (oracle, ffiSt') (g (.inr ws')) =
                            (iom, none) := by
                        rw [hpm, hresm]
                      obtain ⟨io', hpref, hk⟩ :=
                        ih n oracle ffiSt' (g (.inr ws')) iom ⟨hpmnone, hle'⟩
                      let ev : HolIoEvent := ⟨s, conf, ws.zip ws'⟩
                      refine ⟨ev :: io', ?_, ?_⟩
                      · rw [← hioeq]
                        exact List.cons_prefix_cons.mpr ⟨rfl, hpref⟩
                      · rw [tracePrefix_succ_vis n oracle ffiSt s conf ws g]
                        simp only [hor]
                        rw [if_neg hne]
                        rw [hk]
                    · have hne : ws.length ≠ ws'.length := hlen
                      rw [if_pos hne] at hval
                      have hpair := Prod.mk.injEq _ _ _ _ |>.mp hval
                      obtain ⟨hioeq, hresm⟩ := hpair
                      have hpmnone :
                          tracePrefix m (oracle, ffiSt') (g (.inr ws')) =
                            (iom, none) := by
                        rw [hpm, hresm]
                      obtain ⟨io', hpref, hk⟩ :=
                        ih n oracle ffiSt' (g (.inr ws')) iom ⟨hpmnone, hle'⟩
                      refine ⟨io', ?_, ?_⟩
                      · rw [← hioeq]
                        exact hpref
                      · rw [tracePrefix_succ_vis n oracle ffiSt s conf ws g]
                        simp only [hor]
                        rw [if_pos hne]
                        rw [hk]


/-- HOL `lprefix_chain_trace_prefix`
    (`itree_semanticsPropsScript.sml:374-380`).  The HOL set abstraction over
    `io` is rendered as the predicate existential over the same list. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "lprefix_chain_trace_prefix" 374]
theorem holLprefixChainTracePrefix {α β : Type}
    (a : List HolIoEvent) (oracle : HolOracle β) (ffi : β)
    (t : HolDivItree (HolFfiOutcome ⊕ List (BitVec 8)) FfiEvent α) :
    HolLList.lprefixChain (fun l : HolLList HolIoEvent =>
      ∃ (n : Nat) (res : Option α) (io : List HolIoEvent),
        l = HolLList.fromList (a ++ io) ∧
        tracePrefix n (oracle, ffi) t = (io, res)) := by
  intro l1 l2 h
  rcases h with ⟨h1, h2⟩
  rcases h1 with ⟨n1, res1, io1, rfl, htr1⟩
  rcases h2 with ⟨n2, res2, io2, rfl, htr2⟩
  rcases Nat.le_total n1 n2 with hle | hle
  · left
    apply (HolLList.lprefix_fromList _ _).mpr
    have hpref := holTracePrefixPrefix n1 n2 oracle ffi t io1 res1 io2 res2
      ⟨hle, htr1, htr2⟩
    rcases hpref with ⟨z, hz⟩
    exact ⟨z, by rw [List.append_assoc, hz]⟩
  · right
    apply (HolLList.lprefix_fromList _ _).mpr
    have hpref := holTracePrefixPrefix n2 n1 oracle ffi t io2 res2 io1 res1
      ⟨hle, htr2, htr1⟩
    rcases hpref with ⟨z, hz⟩
    exact ⟨z, by rw [List.append_assoc, hz]⟩

private theorem lprefix_lnil_iff {α : Type} (ll : HolLList α) :
    HolLList.lprefix ll HolLList.lnil ↔ ll = HolLList.lnil := by
  constructor
  · intro h
    apply HolLList.eq_lnil_of_rep_none
    intro n
    by_contra hne
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hne
    have hxln : HolLList.lnth n ll = some x := by
      rw [HolLList.lnth_eq_rep]
      exact hx
    have hln := (HolLList.lprefix_lnth_iff ll HolLList.lnil).mp h n x hxln
    have hnil : HolLList.lnth n (HolLList.lnil : HolLList α) = none := by
      rw [HolLList.lnth_eq_rep]
      rfl
    rw [hnil] at hln
    cases hln
  · intro h
    subst h
    exact HolLList.lprefix_refl _

private theorem lprefix_lnil_prefix {α : Type} (ll : HolLList α) :
    HolLList.lprefix HolLList.lnil ll := by
  unfold HolLList.lprefix
  have hto : HolLList.toList (HolLList.lnil : HolLList α) = some [] := by
    have hfrom := HolLList.toList_fromList ([] : List α)
    simpa [HolLList.fromList] using hfrom
  rw [hto]
  cases HolLList.toList ll with
  | none => rfl
  | some ys => simp

private theorem lprefix_ltl_of_lprefix_lcons {α : Type}
    {a a' : HolLList α} {h : α} {t : HolLList α}
    (hp : HolLList.lprefix a (HolLList.lcons h t))
    (hltl : a.ltl = some a') : HolLList.lprefix a' t := by
  cases hlhd : a.lhd with
  | none => simp [HolLList.ltl, hlhd] at hltl
  | some hd =>
      have hltail : a.ltl = some (HolLList.ltail a) :=
        HolLList.ltl_eq_some_ltail hlhd
      rw [hltl] at hltail
      have ha' : a' = HolLList.ltail a := Option.some.inj hltail
      have hrep : a.rep 0 = some hd := by simpa [HolLList.lhd] using hlhd
      have haeq : a = HolLList.lcons hd a' := by
        have h := HolLList.lcons_lhd_ltail hrep
        rw [← ha'] at h
        exact h
      apply (HolLList.lprefix_lnth_iff a' t).mpr
      intro i y hy
      have hp' : HolLList.lprefix (HolLList.lcons hd a')
          (HolLList.lcons h t) := by
        rw [← haeq]
        exact hp
      have hli : HolLList.lnth (i + 1) (HolLList.lcons hd a') = some y := by
        rw [HolLList.lnth_eq_rep] at hy ⊢
        simpa [HolLList.lcons] using hy
      have hlu := HolLList.lprefix_lnth hp' hli
      rw [HolLList.lnth_eq_rep] at hlu ⊢
      simpa [HolLList.lcons] using hlu

/-- HOL `lprefix_lub_SING` (`itree_semanticsPropsScript.sml:418-423`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "lprefix_lub_SING" 418]
theorem holLprefixLubSing {α : Type} (a l : HolLList α) :
    HolLList.lprefixLub (fun x => x = a) l ↔ l = a := by
  constructor
  · intro h
    have h1 : HolLList.lprefix a l := h.1 a rfl
    have h2 : HolLList.lprefix l a := by
      apply h.2 a
      intro ll hll
      rw [hll]
      exact HolLList.lprefix_refl a
    exact (HolLList.lprefix_antisym h1 h2).symm
  · intro h
    subst l
    constructor
    · intro ll hll
      rw [hll]
      exact HolLList.lprefix_refl a
    · intro ub hub
      exact hub a rfl

/-- HOL `lprefix_lub_LNIL` (`itree_semanticsPropsScript.sml:425-431`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "lprefix_lub_LNIL" 425]
theorem holLprefixLubLnil {α : Type} (l : HolLList HolIoEvent)
    (ll : HolLList α → Prop) :
    (HolLList.lprefixLub
        (fun x : HolLList HolIoEvent =>
          ∃ io : List HolIoEvent, x = HolLList.fromList io ∧ io = []) l ↔
      l = HolLList.lnil) ∧
    (HolLList.lprefixLub ll HolLList.lnil ↔
      ∀ x : HolLList α, ll x → x = HolLList.lnil) := by
  constructor
  · constructor
    · intro h
      have h2 : HolLList.lprefix l HolLList.lnil := by
        apply h.2 HolLList.lnil
        intro x hx
        rcases hx with ⟨io, rfl, rfl⟩
        exact HolLList.lprefix_refl _
      exact (lprefix_lnil_iff l).mp h2
    · intro h
      subst l
      constructor
      · intro x hx
        rcases hx with ⟨io, rfl, rfl⟩
        exact HolLList.lprefix_refl _
      · intro ub _hub
        exact lprefix_lnil_prefix ub
  · constructor
    · intro h x hx
      have h1 := h.1 x hx
      exact (lprefix_lnil_iff x).mp h1
    · intro hall
      constructor
      · intro x hx
        rw [hall x hx]
        exact HolLList.lprefix_refl _
      · intro ub _hub
        exact lprefix_lnil_prefix ub

/-- HOL `lprefix_lub_LCONS`
    (`itree_semanticsPropsScript.sml:433-439`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "lprefix_lub_LCONS" 433]
theorem holLprefixLubLcons {α : Type} (ls : HolLList α → Prop) (h : α)
    (t : HolLList α) :
    HolLList.lprefixLub ls (HolLList.lcons h t) →
      ∀ l : HolLList α, ls l → l.lhd = none ∨ l.lhd = some h := by
  intro hLub l hl
  have hp := hLub.1 l hl
  cases hd : l.lhd with
  | none => exact Or.inl rfl
  | some x =>
      right
      have hx : HolLList.lnth 0 l = some x := by
        simpa [HolLList.lnth] using hd
      have hln := HolLList.lprefix_lnth hp hx
      have hlh : HolLList.lnth 0 (HolLList.lcons h t) = some h := by
        simpa [HolLList.lnth] using HolLList.lhd_lcons h t
      rw [hlh] at hln
      have hxh : h = x := Option.some.inj hln
      rw [hxh]

/-- HOL `lprefix_lub_LTL`
    (`itree_semanticsPropsScript.sml:441-452`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml"
  "lprefix_lub_LTL" 441]
theorem holLprefixLubLtl {α : Type} (ls : HolLList α → Prop) (h : α)
    (t : HolLList α) (ltls : HolLList α → Prop)
    (hprem : HolLList.lprefixLub ls (HolLList.lcons h t) ∧
      ltls = fun ltl => ∃ l, ls l ∧ l.ltl = some ltl) :
    HolLList.lprefixLub ltls t := by
  rcases hprem with ⟨hLub, hdef⟩
  subst hdef
  constructor
  · intro ltl hltl
    rcases hltl with ⟨l, hl, hlltl⟩
    exact lprefix_ltl_of_lprefix_lcons (hLub.1 l hl) hlltl
  · intro ub hub
    have hpref_lcons :
        HolLList.lprefix (HolLList.lcons h t) (HolLList.lcons h ub) := by
      apply hLub.2 (HolLList.lcons h ub)
      intro ll hll
      apply (HolLList.lprefix_lnth_iff ll (HolLList.lcons h ub)).mpr
      intro j x hx
      have hllp := hLub.1 ll hll
      cases j with
      | zero =>
          have hlx := HolLList.lprefix_lnth hllp hx
          have hlh : HolLList.lnth 0 (HolLList.lcons h t) = some h := by
            simpa [HolLList.lnth] using HolLList.lhd_lcons h t
          rw [hlh] at hlx
          have hxh : x = h := (Option.some.inj hlx).symm
          rw [hxh]
          simpa [HolLList.lnth] using HolLList.lhd_lcons h ub
      | succ j =>
          have hrep : ll.rep (j + 1) = some x := by
            rw [← HolLList.lnth_eq_rep]
            exact hx
          have hnone0 : ll.rep 0 ≠ none := by
            intro h0
            have hzero := HolLList.rep_none_of_le ll h0
              (Nat.zero_le (j + 1))
            rw [hzero] at hrep
            cases hrep
          obtain ⟨hd, hhd⟩ := Option.ne_none_iff_exists'.mp hnone0
          have hlltl : ll.ltl = some (HolLList.ltail ll) :=
            HolLList.ltl_eq_some_ltail (by simpa [HolLList.lhd] using hhd)
          have hmem : (fun ltl : HolLList α =>
              ∃ l, ls l ∧ l.ltl = some ltl)
              (HolLList.ltail ll) :=
            ⟨ll, hll, hlltl⟩
          have hpref_tail : HolLList.lprefix (HolLList.ltail ll) ub :=
            hub _ hmem
          have htail_lnth :
              HolLList.lnth j (HolLList.ltail ll) = some x := by
            rw [HolLList.lnth_eq_rep]
            simpa [HolLList.ltail] using hrep
          have hub_lnth := HolLList.lprefix_lnth hpref_tail htail_lnth
          rw [HolLList.lnth_eq_rep] at hub_lnth ⊢
          simpa [HolLList.lcons] using hub_lnth
    apply (HolLList.lprefix_lnth_iff t ub).mpr
    intro i y hy
    have hli :
        HolLList.lnth (i + 1) (HolLList.lcons h t) = some y := by
      rw [HolLList.lnth_eq_rep] at hy ⊢
      simpa [HolLList.lcons] using hy
    have hlu := HolLList.lprefix_lnth hpref_lcons hli
    rw [HolLList.lnth_eq_rep] at hlu ⊢
    simpa [HolLList.lcons] using hlu

end Flapjack.AltSemantics





