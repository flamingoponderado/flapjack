module

public import Flapjack.AltSemantics.ItreeSemanticsProps
public import Flapjack.AltSemantics.SmallStepProps
public import Flapjack.AltSemantics.BigStep
public import Flapjack.Misc.Option.Rel
public import Flapjack.PrimSemEnv
public import Flapjack.EvaluateProps.FfiIntro

@[expose] public section

/-!
# `itree_semanticsEquivScript`: relating the itree and FFI-state semantics

Counterpart of
`cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml`.
-/

namespace Flapjack.AltSemantics

open Flapjack Flapjack.AstHOL Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL
open Flapjack.Misc.Location Flapjack.Basis.Pure.MlString

set_option linter.unusedVariables false in
/-- HOL `FST_THM` (`itree_semanticsEquivScript.sml:174`, `[local]`):
    `FST` on the right-associated triple is the first component, as the
    captured term `(FST : α # β # γ -> α) = λ((x : α), (y : β), (z : γ)). x`
    confirms. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "FST_THM" 174]
theorem holFST_thm {α β γ : Type} :
    (Prod.fst : (α × β × γ) → α) = fun ((x : α), (y : β), (z : γ)) => x :=
  rfl

/-- HOL `dstep_ExpVal_Exp`
    (`itree_semanticsEquivScript.sml:144-155`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "dstep_ExpVal_Exp" 144]
theorem holDstepExpValExp (env : SemEnv Value) (st : Dstate)
    (env' : SemEnv Value) (e : AstHOL.Exp) (cs : List Ctxt) (locs : Locs)
    (p : Pat) (dcs : List DeclCtxtFrame) :
    holDstep env st (.expVal env' (.exp e) cs locs p) dcs =
      match holEstep (env', st.refs, .exp e, cs) with
      | .estep (env'', refs', ev', ec') =>
          holDreturn { st with refs := refs' } dcs
            (.expVal env'' ev' ec' locs p)
      | .effi s ws1 ws2 n env'' refs'' ec'' =>
          .dffi { st with refs := refs'' } (s, ws1, ws2, n, env'', ec'')
            locs p dcs
      | .edone => .ddone
      | .etypeError => .dtypeError := by
  rfl

/-- HOL `decl_step_ExpVal_Exp`
    (`itree_semanticsEquivScript.sml:157-172`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "decl_step_ExpVal_Exp" 157]
theorem holDeclStepExpValExp {σ : Type} (env : SemEnv Value) (st : State σ)
    (env' : SemEnv Value) (e : AstHOL.Exp) (ec : List SmallCtxt)
    (locs : Locs) (p : Pat) (c : DeclCtxt) :
    smallDeclStep env (st, .expVal env' (.exp e) ec locs p, c) =
      match smallEStep (env', (st.refs, st.ffi), .exp e, ec) with
      | .estep (env'', (refs', ffi'), ev', ec') =>
          .dstep ({ st with refs := refs', ffi := ffi' },
            .expVal env'' ev' ec' locs p, c)
      | .eabort a => .dabort a
      | .estuck => .ddone := by
  simp only [smallDeclStep]
  cases hs : smallEStep (env', (st.refs, st.ffi), .exp e, ec) with
  | estep p =>
      rcases p with ⟨env'', s', ev', ec'⟩
      rcases s' with ⟨refs', ffi'⟩
      rfl
  | eabort a => rfl
  | estuck => rfl

private theorem isDffi_step_of_estep (st : Dstate) (locs : Locs) (p : Pat)
    (dcs : List DeclCtxtFrame) (r : EstepResult) :
    (isDffi (match r with
      | .estep (env', refs', ev', ec') =>
          holDreturn { st with refs := refs' } dcs
            (.expVal env' ev' ec' locs p)
      | .effi s ws1 ws2 n env' refs' ec' =>
          .dffi { st with refs := refs' } (s, ws1, ws2, n, env', ec')
            locs p dcs
      | .edone => .ddone
      | .etypeError => .dtypeError) = true) ↔ isEffi r = true := by
  cases r with
  | estep p' =>
      rcases p' with ⟨env', refs', ev', ec'⟩
      simp [holDreturn, isDffi, isEffi]
  | effi name ws1 ws2 n env' refs' ec' =>
      cases name with
      | extCall s => simp [isDffi, isEffi]
      | sharedMem op => simp [isDffi, isEffi]
  | edone => simp [isDffi, isEffi]
  | etypeError => simp [isDffi, isEffi]

/-- HOL `is_Dffi_eq_is_Effi_single`
    (`itree_semanticsEquivScript.sml:276-283`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "is_Dffi_eq_is_Effi_single" 276]
theorem holIsDffiEqIsEffiSingle (env : SemEnv Value) (dsta : Dstate)
    (env' : SemEnv Value) (ev : ExpValExn) (cs : List Ctxt) (l : Locs)
    (p : Pat) (dcs : List DeclCtxtFrame) :
    (isDffi (holDstep env dsta (.expVal env' ev cs l p) dcs) = true) ↔
      isEffi (holEstep (env', dsta.refs, ev, cs)) = true := by
  cases ev with
  | exp e =>
      simp only [holDstep]
      exact isDffi_step_of_estep dsta l p dcs
        (holEstep (env', dsta.refs, .exp e, cs))
  | val v =>
      cases cs with
      | nil =>
          by_cases hb : (patBindings p).Nodup
          · cases hp : pmatch (collapseEnv env dcs).c dsta.refs p v [] with
            | typeError =>
                simp [holDstep, holEstep, holContinue, hb, hp,
                  isDffi, isEffi]
            | noMatch =>
                simp [holDstep, holEstep, holContinue, hb, hp,
                  isDffi, isEffi]
            | «match» newVals =>
                simp [holDstep, holDreturn, holEstep, holContinue, hb, hp,
                  isDffi, isEffi]
          · simp [holDstep, holEstep, holContinue, hb, isDffi, isEffi]
      | cons frame rest =>
          simp only [holDstep]
          exact isDffi_step_of_estep dsta l p dcs
            (holEstep (env', dsta.refs, .val v, frame :: rest))
  | exn v =>
      cases cs with
      | nil => simp [holDstep, holEstep, holExnContinue, isDffi, isEffi]
      | cons frame rest =>
          simp only [holDstep]
          exact isDffi_step_of_estep dsta l p dcs
            (holEstep (env', dsta.refs, .exn v, frame :: rest))

/-- HOL `dstate_of_def`
    (`itree_semanticsEquivScript.sml:1637-1644`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "dstate_of_def" 1637]
def holDstateOf {σ : Type} (st : State σ) : Dstate :=
  { refs := st.refs, nextTypeStamp := st.nextTypeStamp,
    nextExnStamp := st.nextExnStamp, evalState := st.evalState }

/-- HOL `dstate_rel_dstate_of`
    (`itree_semanticsEquivScript.sml:1646-1651`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "dstate_rel_dstate_of" 1646]
theorem holDstateRelDstateOf {σ : Type} (dst : Dstate) (st : State σ) :
    dstateRel dst st ↔ holDstateOf st = dst := by
  constructor
  · rintro ⟨hrefs, hts, hes, hev⟩
    cases dst with
    | mk refs nextTypeStamp nextExnStamp evalState =>
        simp_all [holDstateOf]
  · intro h
    cases dst with
    | mk refs nextTypeStamp nextExnStamp evalState =>
        simp_all [dstateRel, holDstateOf]

/-- HOL `itree_of_def` (`itree_semanticsEquivScript.sml:1653-1656`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "itree_of_def" 1653]
noncomputable def holItreeOf {σ : Type} (st : State σ) (env : SemEnv Value)
    (prog : List Dec) :
    HolDivItree (HolFfiOutcome ⊕ List (BitVec 8)) FfiEvent ItreeResult :=
  holInterp env (.dstep (holDstateOf st) (.decl (.dlocal [] prog)) [])

/-- HOL `Overload itree_ffi` (`itree_semanticsEquivScript.sml:1658`). -/
def itreeFfi {σ : Type} (st : State σ) : HolOracle σ × σ :=
  (st.ffi.oracle, st.ffi.ffiState)

/-- `THE (prim_sem_env ffi)` with the inhabitedness witness supplied by `ffi`.
    Every HOL type is inhabited; this witness is built from the supplied FFI
    state and the empty declaration environment. -/
noncomputable def primSemEnvThe {σ : Type} (ffi : HolFfiState σ) :
    State σ × SemEnv Value :=
  letI : Nonempty (State σ × SemEnv Value) :=
    ⟨({ clock := 0, refs := [], ffi := ffi, nextTypeStamp := 0,
         nextExnStamp := 0, evalState := none }, emptyDecEnv)⟩
  holThe (Flapjack.PrimTypesHOL.primSemEnv ffi)

/-- HOL `start_dstate` (`itree_semanticsEquivScript.sml:1855-1859`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "start_dstate" 1855]
theorem holStartDstateThm {σ : Type} (ffi : HolFfiState σ) :
    holDstateOf (primSemEnvThe ffi).1 = holStartDstate := by
  unfold primSemEnvThe
  rw [Flapjack.PrimSemEnv.primSemEnvEq]
  simp [holThe, holDstateOf, holStartDstate]

/-- HOL `start_env` (`itree_semanticsEquivScript.sml:1861-1865`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "start_env" 1861]
theorem holStartEnvThe {σ : Type} (ffi : HolFfiState σ) :
    (primSemEnvThe ffi).2 = holStartEnv := by
  unfold primSemEnvThe
  rw [Flapjack.PrimSemEnv.primSemEnvEq]
  simp [holThe, holStartEnv]

/-- HOL `prim_sem_env_change_ffi`
    (`itree_semanticsEquivScript.sml:1867-1871`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "prim_sem_env_change_ffi" 1867]
theorem holPrimSemEnvChangeFfi {α β : Type} (f : HolFfiState β)
    (f' : HolFfiState α) :
    Flapjack.EvaluateProps.stateWithFfi (primSemEnvThe f).1 f' =
      (primSemEnvThe f').1 := by
  unfold primSemEnvThe
  rw [Flapjack.PrimSemEnv.primSemEnvEq, Flapjack.PrimSemEnv.primSemEnvEq]
  simp [holThe, Flapjack.EvaluateProps.stateWithFfi]

/-- HOL `itree_semantics_itree_of`
    (`itree_semanticsEquivScript.sml:1873-1881`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "itree_semantics_itree_of" 1873]
theorem holItreeSemanticsItreeOf {σ : Type} (ffi : HolFfiState σ)
    (prog : List Dec) :
    holItreeOf (primSemEnvThe ffi).1 holStartEnv prog =
      holItreeSemantics prog := by
  unfold holItreeOf holItreeSemantics
  rw [holStartDstateThm]

private theorem holApplication_nil_ne_effi (op : Op) (env : SemEnv Value)
    (s : Store Value) (cs : List Ctxt) (name : MlString)
    (conf ws : List (BitVec 8)) (lnum : Nat) (env' : SemEnv Value)
    (st' : Store Value) (cs' : List Ctxt) :
    holApplication op env s [] cs ≠
      .effi (.extCall name) conf ws lnum env' st' cs' := by
  intro h
  have hf := holApplicationEqEffiFields op env s [] cs name conf ws lnum
    env' st' cs' h
  rcases hf with ⟨_, _, _, _, conf', b, hvs, _⟩
  simp at hvs

private theorem holEstep_exp_ne_effi (env : SemEnv Value) (s : Store Value)
    (e : AstHOL.Exp) (cs : List Ctxt) (name : MlString)
    (conf ws : List (BitVec 8)) (lnum : Nat) (env' : SemEnv Value)
    (st' : Store Value) (cs' : List Ctxt) :
    holEstep (env, s, .exp e, cs) ≠
      .effi (.extCall name) conf ws lnum env' st' cs' := by
  intro h
  cases e with
  | lit l => simp [holEstep, holReturn] at h
  | raise e => simp [holEstep, holPush] at h
  | handle e pes => simp [holEstep, holPush] at h
  | con n es =>
      simp only [holEstep] at h
      by_cases hc : doConCheck env.c n es.length = true
      · simp only [hc, ite_true] at h
        cases hre : es.reverse with
        | nil =>
            rw [hre] at h
            cases hb : buildConv env.c n [] with
            | none => simp [hb] at h
            | some v => simp [hb, holReturn] at h
        | cons e es' =>
            rw [hre] at h
            simp [holPush] at h
      · simp_all
  | var n =>
      simp only [holEstep] at h
      cases hlook : nsLookup env.v n with
      | none => simp [hlook] at h
      | some v => simp [hlook, holReturn] at h
  | fn n e => simp [holEstep, holReturn] at h
  | app op es =>
      simp only [holEstep] at h
      cases hrev : es.reverse with
      | nil =>
          rw [hrev] at h
          exact holApplication_nil_ne_effi op env s cs name conf ws lnum
            env' st' cs' h
      | cons e es' =>
          rw [hrev] at h
          simp [holPush] at h
  | log l e1 e2 => simp [holEstep, holPush] at h
  | if_ e1 e2 e3 => simp [holEstep, holPush] at h
  | mat e pes => simp [holEstep, holPush] at h
  | let_ n e1 e2 => simp [holEstep, holPush] at h
  | letrec funs e =>
      simp only [holEstep] at h
      by_cases hc : (funs.map Prod.fst).Nodup
      · simp [hc] at h
      · simp [hc] at h
  | tannot e t => simp [holEstep, holPush] at h
  | lannot e l => simp [holEstep, holPush] at h

/-- HOL `estep_to_Effi` (`itree_semanticsEquivScript.sml:377-386`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "estep_to_Effi" 377]
theorem holEstepToEffi (ea : SmallState) (s : MlString)
    (conf : List (BitVec 8)) (ws : List (BitVec 8)) (lnum : Nat)
    (env : SemEnv Value) (st : Store Value) (cs : List Ctxt) :
    holEstep ea = .effi (.extCall s) conf ws lnum env st cs ↔
      ∃ (env' : SemEnv Value) (conf' : MlString) (b : Bool),
        conf = conf'.explode ∧
        ea = (env', st, .val (.litv (.strLit conf')),
          ((.capp (.ffi s) [.loc b lnum] [], env) :: cs)) ∧
        storeLookup lnum st = some (.w8array ws) ∧
        s ≠ MlString.implode [] := by
  rcases ea with ⟨env0, st0, ev, cs0⟩
  constructor
  · intro h
    cases ev with
    | exp e =>
        exact False.elim (holEstep_exp_ne_effi env0 st0 e cs0 s conf ws lnum
          env st cs h)
    | val v =>
        cases cs0 with
        | nil =>
            simp [holEstep, holContinue] at h
        | cons frame rest =>
            rcases frame with ⟨f, envf⟩
            cases f with
            | craise =>
                simp [holEstep, holContinue] at h
            | chandle pes =>
                simp [holEstep, holContinue, holReturn] at h
            | capp op vs es =>
                cases es with
                | nil =>
                    simp only [holEstep, holContinue] at h
                    have hf := holApplicationEqEffiFields op envf st0
                      (v :: vs) rest s conf ws lnum env st cs h
                    rcases hf with ⟨hop, henv, hst, hcs, conf', b, hvs, hconf⟩
                    have hvvs : v = .litv (.strLit conf') ∧ vs = [.loc b lnum] := by
                      simpa using hvs
                    rcases hvvs with ⟨rfl, rfl⟩
                    rw [hop, henv, hst, hcs, holApplicationThm] at h
                    have hnotfun : getOpClass (.ffi s) ≠ .funApp := by simp [getOpClass]
                    have hyes : ∃ n : MlString, Op.ffi s = .ffi n := ⟨s, rfl⟩
                    rw [ite_eq_right hnotfun, ite_eq_left hyes] at h
                    simp only at h
                    cases hlook : storeLookup lnum st with
                    | none => simp [hlook] at h
                    | some sv =>
                        cases sv with
                        | w8array ws' =>
                            simp only [hlook] at h
                            by_cases hne : s = MlString.implode []
                            · rw [ite_eq_left hne] at h
                              cases h
                            · rw [ite_eq_right hne] at h
                              injection h with hname hconfEq hws hlnum henvEq hstEq hcsEq
                              rw [hws] at hlook ⊢
                              have heaEq :
                                  (env0, st0,
                                    ExpValExn.val (Value.litv (Lit.strLit conf')),
                                    (CtxtFrame.capp op [Value.loc b lnum] [],
                                      envf) :: rest) =
                                    (env0, st,
                                      ExpValExn.val (Value.litv (Lit.strLit conf')),
                                      (CtxtFrame.capp (.ffi s) [Value.loc b lnum] [],
                                        env) :: cs) := by
                                rw [hop, hst, henv, hcs]
                              refine ⟨env0, conf', b, hconf, heaEq, ?_, hne⟩
                              simp
                        | refv _ => simp [hlook] at h
                        | varray _ => simp [hlook] at h
                        | thunk _ _ => simp [hlook] at h
                | cons e es' =>
                    simp [holEstep, holContinue, holPush] at h
            | cforce n =>
                simp only [holEstep, holContinue] at h
                cases hd : destThunk [v] st0 with
                | badRef =>
                    simp [hd] at h
                | isThunk _ _ =>
                    simp [hd] at h
                | notThunk =>
                    simp only [hd] at h
                    cases hs : storeAssign n (.thunk .evaluated v) st0 with
                    | none =>
                        simp [hs] at h
                    | some s' =>
                        simp [hs, holReturn] at h
            | clog l e =>
                simp only [holEstep, holContinue] at h
                cases hlog : doLog l v e with
                | none =>
                    simp only [hlog] at h
                    cases h
                | some r =>
                    simp only [hlog] at h
                    cases r with
                    | exp e' =>
                        cases h
                    | val v' =>
                        simp only [holReturn] at h
                        cases h
            | cif e1 e2 =>
                simp only [holEstep, holContinue] at h
                cases hif : doIf v e1 e2 with
                | none =>
                    simp only [hif] at h
                    cases h
                | some e =>
                    simp only [hif] at h
                    cases h
            | cmatCheck pes errV =>
                simp only [holEstep, holContinue] at h
                by_cases hc : canPmatchAll envf.c st0
                    (pes.map Prod.fst) v = true
                · rw [ite_eq_left hc] at h
                  cases h
                · rw [ite_eq_right hc] at h
                  cases h
            | cmat pes errV =>
                cases pes with
                | nil =>
                    simp [holEstep, holContinue] at h
                | cons p pes =>
                    rcases p with ⟨pat, e⟩
                    simp only [holEstep, holContinue] at h
                    by_cases hc : (patBindings pat).Nodup
                    · rw [ite_eq_left hc] at h
                      cases hp : pmatch envf.c st0 pat v [] with
                      | typeError =>
                          simp only [hp] at h
                          cases h
                      | noMatch =>
                          simp only [hp] at h
                          cases h
                      | «match» _ =>
                          simp only [hp] at h
                          cases h
                    · rw [ite_eq_right hc] at h
                      cases h
            | clet n e =>
                simp [holEstep, holContinue] at h
            | ccon n vs es =>
                cases es with
                | nil =>
                    simp only [holEstep, holContinue] at h
                    by_cases hc : doConCheck envf.c n (vs.length + 1) = true
                    · rw [ite_eq_left hc] at h
                      cases hb : buildConv envf.c n (v :: vs) with
                      | none =>
                          simp only [hb] at h
                          cases h
                      | some _ =>
                          simp [hb, holReturn] at h
                    · rw [ite_eq_right hc] at h
                      cases h
                | cons e es' =>
                    simp only [holEstep, holContinue] at h
                    by_cases hc : doConCheck envf.c n
                        (vs.length + 1 + 1 + es'.length) = true
                    · rw [ite_eq_left hc] at h
                      simp [holPush] at h
                    · rw [ite_eq_right hc] at h
                      cases h
            | ctannot ty =>
                simp [holEstep, holContinue, holReturn] at h
            | clannot ls =>
                simp [holEstep, holContinue, holReturn] at h
    | exn v =>
        cases cs0 with
        | nil =>
            simp [holEstep, holExnContinue] at h
        | cons frame rest =>
            rcases frame with ⟨f, envf⟩
            cases f
            all_goals simp [holEstep, holExnContinue, holReturn] at h
  · intro h
    rcases h with ⟨env', conf', b, hconf, hea, hlook, hne⟩
    subst hconf
    simp only [Prod.mk.injEq] at hea
    rcases hea with ⟨rfl, rfl, rfl, rfl⟩
    simp only [holEstep, holContinue] at ⊢
    rw [holApplicationThm]
    have hnotfun : getOpClass (.ffi s) ≠ .funApp := by simp [getOpClass]
    have hyes : ∃ n : MlString, Op.ffi s = .ffi n := ⟨s, rfl⟩
    rw [ite_eq_right hnotfun, ite_eq_left hyes]
    simp [hlook, hne]

private theorem holDstep_decl_ne_dffi (env : SemEnv Value) (dst : Dstate)
    (d : Dec) (dcs : List DeclCtxtFrame) :
    ∀ (st : Dstate) (ev : HolFfiName × List (BitVec 8) × List (BitVec 8) ×
        Nat × SemEnv Value × List Ctxt) (l : Locs) (p : Pat)
        (c : List DeclCtxtFrame),
      holDstep env dst (.decl d) dcs ≠ .dffi st ev l p c := by
  intro st ev l p c h
  cases d with
  | dlet locs pat e =>
      by_cases hc : (patBindings pat).Nodup ∧
          everyExp (oneConCheck (collapseEnv env dcs).c) e
      · simp [holDstep, hc, holDreturn] at h
      · simp [holDstep, hc] at h
  | dletrec locs funs =>
      simp only [holDstep] at h
      split_ifs at h
      simp [holDreturn] at h
  | dtype locs tds =>
      by_cases hc : tds.all checkDupCtors = true
      · simp [holDstep, hc, holDreturn] at h
      · simp [holDstep, hc] at h
  | dtabbrev locs tvs n t =>
      simp [holDstep, holDreturn] at h
  | dexn locs cn ts =>
      simp [holDstep, holDreturn] at h
  | dmod mn ds =>
      simp [holDstep, holDpush] at h
  | dlocal lds gds =>
      simp [holDstep, holDpush] at h
  | denv n =>
      cases hdecl : declareEnv dst.evalState (collapseEnv env dcs) with
      | none => simp [holDstep, hdecl] at h
      | some p =>
          rcases p with ⟨x, es'⟩
          simp [holDstep, hdecl, holDreturn] at h

private theorem holDstep_env_ne_dffi (env : SemEnv Value) (dst : Dstate)
    (e : SemEnv Value) (dcs : List DeclCtxtFrame) :
    ∀ (st : Dstate) (ev : HolFfiName × List (BitVec 8) × List (BitVec 8) ×
        Nat × SemEnv Value × List Ctxt) (l : Locs) (p : Pat)
        (c : List DeclCtxtFrame),
      holDstep env dst (.env e) dcs ≠ .dffi st ev l p c := by
  intro st ev l p c h
  simp only [holDstep] at h
  cases dcs with
  | nil => simp [holDcontinue] at h
  | cons frame rest =>
      cases frame with
      | cdmod mn env' ds =>
          cases ds with
          | nil => simp [holDcontinue, holDreturn] at h
          | cons d ds' => simp [holDcontinue, holDpush] at h
      | cdlocalL lenv lds gds =>
          cases lds with
          | nil => simp [holDcontinue, holDpush] at h
          | cons ld lds' => simp [holDcontinue, holDpush] at h
      | cdlocalG lenv genv gds =>
          cases gds with
          | nil => simp [holDcontinue, holDreturn] at h
          | cons gd gds' => simp [holDcontinue, holDpush] at h

/-- HOL `dstep_to_Dffi` (`itree_semanticsEquivScript.sml:412-430`).
    Longer than 2x HOL's 19-line proof (about 7x) because the decl/env
    non-Dffi cases are spelled out in private helpers above. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "dstep_to_Dffi" 412]
theorem holDstepToDffi (env : SemEnv Value) (dst : Dstate) (dev : Deval)
    (dcs : List DeclCtxtFrame) (dst' : Dstate) (s : MlString)
    (ws1 ws2 : List (BitVec 8)) (lnum : Nat) (env' : SemEnv Value)
    (cs : List Ctxt) (locs : Locs) (pat : Pat) (dcs' : List DeclCtxtFrame) :
    holDstep env dst dev dcs =
      .dffi dst' (.extCall s, ws1, ws2, lnum, env', cs) locs pat dcs' ↔
      ∃ (env'' : SemEnv Value) (conf : MlString) (b : Bool),
        dst = dst' ∧ dcs = dcs' ∧
        dev = .expVal env'' (.val (.litv (.strLit conf)))
          ((.capp (.ffi s) [.loc b lnum] [], env') :: cs) locs pat ∧
        ws1 = conf.explode ∧
        storeLookup lnum dst.refs = some (.w8array ws2) ∧
        s ≠ MlString.implode [] := by
  cases dev with
  | decl d =>
      constructor
      · intro h
        exact absurd h
          (holDstep_decl_ne_dffi env dst d dcs dst'
            (.extCall s, ws1, ws2, lnum, env', cs) locs pat dcs')
      · rintro ⟨env'', conf, b, _, _, hdev, _, _, _⟩
        cases hdev
  | env e =>
      constructor
      · intro h
        exact absurd h
          (holDstep_env_ne_dffi env dst e dcs dst'
            (.extCall s, ws1, ws2, lnum, env', cs) locs pat dcs')
      · rintro ⟨env'', conf, b, _, _, hdev, _, _, _⟩
        cases hdev
  | expVal env0 ev cs0 locs0 p0 =>
      constructor
      · intro h
        have hD : isDffi (holDstep env dst
            (.expVal env0 ev cs0 locs0 p0) dcs) = true := by
          rw [h]
          simp [isDffi]
        have hEffi :=
          (holIsDffiEqIsEffiSingle env dst env0 ev cs0 locs0 p0 dcs).mp hD
        obtain ⟨s0, ws10, ws20, lnum0, env10, st10, cs10, hstep⟩ :=
          (holIsEffiDef _).mp hEffi
        obtain ⟨enva, confa, ba, hconfA, heaA, hlookA, hneA⟩ :=
          (holEstepToEffi (env0, dst.refs, ev, cs0) s0 ws10 ws20 lnum0
            env10 st10 cs10).mp hstep
        simp only [Prod.mk.injEq] at heaA
        rcases heaA with ⟨henv0, hrefs0, hev0, hcs0⟩
        rw [henv0, hev0, hcs0] at hstep h
        rw [← hrefs0] at hstep
        simp only [holDstep, hstep] at h
        injection h with hst hev hlocs hpat hdcs
        simp only [Prod.mk.injEq] at hev
        rcases hev with ⟨hs0, hws10, hws20, hlnum0, henv10, hcs10⟩
        have hs : s0 = s := by
          cases hs0
          rfl
        refine ⟨enva, confa, ba, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [← hst]
        · exact hdcs
        · rw [hev0, hcs0, hlocs, hpat, henv0, hs, hlnum0, henv10, hcs10]
        · rw [← hws10, hconfA]
        · rw [hlnum0, hws20] at hlookA
          rw [← hrefs0] at hlookA
          exact hlookA
        · rw [← hs]
          exact hneA
      · rintro ⟨enva, conf, b, hdst, hdcs0, hdev, hws1, hlook, hne⟩
        subst hdst
        subst hdcs0
        subst hws1
        rw [hdev]
        have hstep :
            holEstep (enva, dst.refs, .val (.litv (.strLit conf)),
              ((.capp (.ffi s) [.loc b lnum] [], env') :: cs)) =
              .effi (.extCall s) conf.explode ws2 lnum env' dst.refs cs := by
          simp only [holEstep, holContinue]
          rw [holApplicationThm]
          have hnotfun : getOpClass (.ffi s) ≠ .funApp := by simp [getOpClass]
          have hyes : ∃ n : MlString, Op.ffi s = .ffi n := ⟨s, rfl⟩
          rw [ite_eq_right hnotfun, ite_eq_left hyes]
          simp [hlook, hne]
        simp only [holDstep, hstep]

/-- HOL `decl_step_ffi_changed_dstep_to_Dffi`
    (`itree_semanticsEquivScript.sml:437-455`).
    About 3x HOL's 19-line proof because the DevalRel/ctxtRel destruct is
    spelled out explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "decl_step_ffi_changed_dstep_to_Dffi" 437]
theorem holDeclStepFfiChangedDstepToDffi {σ : Type}
    (env : SemEnv Value) (dst2 : State σ) (dev2 : DeclEval)
    (dcs : List DeclCtxtFrame) (dst2' : State σ) (dev2' : DeclEval)
    (dcs' : List DeclCtxtFrame) (dst1 : Dstate) (dev1 : Deval) :
    smallDeclStep env (dst2, dev2, dcs) = .dstep (dst2', dev2', dcs') ∧
      dst2.ffi ≠ dst2'.ffi ∧ dstateRel dst1 dst2 ∧ DevalRel dev1 dev2 →
    ∃ (env' env'' : SemEnv Value) (conf s : MlString) (lnum : Nat)
      (ccs : List Ctxt) (locs : Locs) (pat : Pat)
      (ws : List (BitVec 8)) (b : Bool),
      dev1 = .expVal env' (.val (.litv (.strLit conf)))
        ((.capp (.ffi s) [.loc b lnum] [], env'') :: ccs) locs pat ∧
      storeLookup lnum dst1.refs = some (.w8array ws) ∧
      holDstep env dst1 dev1 dcs =
        .dffi dst1 (.extCall s, conf.explode, ws, lnum, env'', ccs)
          locs pat dcs' := by
  intro h
  rcases h with ⟨hstep, hneffi, hdrel, hdevrel⟩
  obtain ⟨env', conf, s, lnum, env'', ccsSmall, locs, pat, ws, ffiSt, ws', b,
      hdev2, hlook2, hsne, hor2, hlen2, hdev2', hst2', hdcsEq⟩ :=
    holDeclStepFfiChanged env dst2 dev2 dcs dst2' dev2' dcs' ⟨hstep, hneffi⟩
  have hdrefs : dst1.refs = dst2.refs := hdrel.1
  have hlook1 : storeLookup lnum dst1.refs = some (.w8array ws) := by
    rw [hdrefs]
    exact hlook2
  cases hdevrel with
  | decl d => cases hdev2
  | env e => cases hdev2
  | expVal hctxt =>
      rename_i cs scs env0 ev l0 p0
      injection hdev2 with henv0 hev0 hcs2 hlocs0 hpat0
      rw [hcs2] at hctxt
      rw [henv0, hev0, hlocs0, hpat0]
      cases cs with
      | nil =>
          cases hctxt
      | cons head csTail =>
          rcases head with ⟨c1, env1⟩
          unfold ctxtRel at hctxt
          cases hctxt with
          | cons hhead htail =>
              rcases hhead with ⟨hframe, henveq⟩
              cases hframe with
              | capp op vs es =>
                  rw [henveq]
                  refine ⟨env', env'', conf, s, lnum, csTail, locs, pat, ws,
                    b, rfl, hlook1, ?_⟩
                  apply (holDstepToDffi env dst1 _ dcs dst1 s conf.explode ws
                    lnum env'' csTail locs pat dcs').mpr
                  refine ⟨env', conf, b, rfl, hdcsEq, rfl, rfl, hlook1,
                    hsne⟩

private theorem callFFIHOL_final_name {σ : Type} (state : HolFfiState σ)
    (name : HolFfiName) (conf bytes : List (BitVec 8)) (ev : HolFinalEvent)
    (h : callFFIHOL state name conf bytes = .final ev) :
    ev.name = name := by
  unfold callFFIHOL at h
  by_cases hempty : name = .extCall (MlString.implode [])
  · rw [ite_eq_left hempty] at h
    cases h
  · rw [ite_eq_right hempty] at h
    cases hor : state.oracle name state.ffiState conf bytes with
    | final outcome =>
        simp only [hor] at h
        cases h
        rfl
    | ret next retBytes =>
        simp only [hor] at h
        by_cases hlen : retBytes.length = bytes.length
        · rw [ite_eq_left hlen] at h
          cases h
        · rw [ite_eq_right hlen] at h
          cases h
          rfl

private theorem doAppBasic_not_SharedMem {σ : Type}
    (state : Store Value × HolFfiState σ) (op : Op) (values : List Value)
    (x : Store Value × HolFfiState σ) (mop : HolShmemOp)
    (conf ws : List (BitVec 8)) (outcome : HolFfiOutcome) :
    (doAppBasic state op values).getD none ≠
      some (x, .err (.abort (.ffiError
        { name := .sharedMem mop, configuration := conf, bytes := ws,
          outcome := outcome }))) := by
  intro h
  unfold doAppBasic at h
  repeat' first
    | split at h
    | simp only [Option.some.injEq] at h
    | simp [Option.bind_eq_some_iff] at h
    | simp [boundsFailure, readIndexed, updateIndexed, thunkOp] at h
  case h_2 =>
    have hname := callFFIHOL_final_name _ _ _ _ _ (by assumption)
    rcases h with ⟨_, hEvent⟩
    rw [hEvent] at hname
    cases hname

/-- HOL `do_app_not_SharedMem`
    (`itree_semanticsEquivScript.sml:802-813`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "do_app_not_SharedMem" 802]
theorem holDoAppNotSharedMem {σ : Type} (s : Store Value × HolFfiState σ)
    (op : Op) (vs : List Value) (v : Store Value × HolFfiState σ)
    (s' : HolShmemOp) (conf ws : List (BitVec 8)) (outcome : HolFfiOutcome) :
    doApp s op vs ≠ some (v, .err (.abort (.ffiError
      { name := .sharedMem s', configuration := conf, bytes := ws,
        outcome := outcome }))) := by
  intro h
  unfold doApp at h
  repeat' first
    | split at h
    | simp only [Option.some.injEq] at h
    | simp only [Option.map_eq_some_iff] at h
    | simp [Option.bind_eq_some_iff] at h
    | simp [doAppBasic, boundsFailure, readIndexed, updateIndexed,
        thunkOp] at h
  case h_1 =>
    rcases h with rfl
    exact doAppNumericCore_noAbort s op vs v _ (by assumption)
  case h_2 =>
    have hname := callFFIHOL_final_name _ _ _ _ _ (by assumption)
    rcases h with ⟨_, hEvent⟩
    rw [hEvent] at hname
    cases hname

/-- HOL `application_not_SharedMem`
    (`itree_semanticsEquivScript.sml:815-823`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "application_not_SharedMem" 815]
theorem holApplicationNotSharedMem {σ : Type} (op : Op) (env : SemEnv Value)
    (refs : Store Value) (ffi : HolFfiState σ) (vs : List Value)
    (vs' : List SmallCtxt) (s' : HolShmemOp) (conf ws : List (BitVec 8))
    (outcome : HolFfiOutcome) :
    smallApplication op env (refs, ffi) vs vs' ≠
      .eabort (.ffiError
        { name := .sharedMem s', configuration := conf, bytes := ws,
          outcome := outcome }) := by
  intro h
  unfold smallApplication at h
  repeat' first
    | split at h

    | simp at h
  case h_2 =>
    simp [smallReturn] at h
  case h_4 =>
    cases h
    have hdo :=
      holDoAppNotSharedMem (refs, ffi) op vs _ s' conf ws outcome
        (by assumption)
    exact hdo

private theorem smallDeclContinue_ne_sharedMem {σ : Type}
    (env' : SemEnv Value) (st : State σ) (c : DeclCtxt)
    (s' : HolShmemOp) (conf ws : List (BitVec 8)) (outcome : HolFfiOutcome) :
    smallDeclContinue env' st c ≠
      .dabort (.ffiError
        { name := .sharedMem s', configuration := conf, bytes := ws,
          outcome := outcome }) := by
  intro h
  cases c with
  | nil => simp [smallDeclContinue] at h
  | cons frame rest =>
      cases frame with
      | cdmod mn env ds =>
          cases ds with
          | nil => simp [smallDeclContinue] at h
          | cons d ds' => simp [smallDeclContinue] at h
      | cdlocalL lenv lds gds =>
          cases lds with
          | nil => simp [smallDeclContinue] at h
          | cons ld lds' => simp [smallDeclContinue] at h
      | cdlocalG lenv genv gds =>
          cases gds with
          | nil => simp [smallDeclContinue] at h
          | cons gd gds' => simp [smallDeclContinue] at h

private theorem smallEStep_ne_sharedMem {σ : Type} (state : SmallStepState σ)
    (s' : HolShmemOp) (conf ws : List (BitVec 8)) (outcome : HolFfiOutcome) :
    smallEStep state ≠
      .eabort (.ffiError
        { name := .sharedMem s', configuration := conf, bytes := ws,
          outcome := outcome }) := by
  intro h
  unfold smallEStep at h
  repeat' first
    | split at h
    | simp [smallReturn, smallPush, smallContinue, smallApplication] at h
  all_goals
    cases h
    exact (holDoAppNotSharedMem _ _ _ _ s' conf ws outcome) (by assumption)

/-- HOL `decl_step_not_SharedMem`
    (`itree_semanticsEquivScript.sml:825-833`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "decl_step_not_SharedMem" 825]
theorem holDeclStepNotSharedMem {σ : Type} (env : SemEnv Value)
    (st : State σ) (devb : DeclEval) (dcs : List DeclCtxtFrame)
    (s' : HolShmemOp) (conf ws : List (BitVec 8)) (outcome : HolFfiOutcome) :
    smallDeclStep env (st, devb, dcs) ≠
      .dabort (.ffiError
        { name := .sharedMem s', configuration := conf, bytes := ws,
          outcome := outcome }) := by
  intro h
  unfold smallDeclStep at h
  repeat' first
    | split at h
    | simp at h
  case h_9 =>
    exact smallDeclContinue_ne_sharedMem _ _ _ s' conf ws outcome
      (by assumption)
  case h_2 =>
    cases h
    exact smallEStep_ne_sharedMem _ s' conf ws outcome (by assumption)

private theorem holApplication_ne_sharedMem (op : Op) (env : SemEnv Value)
    (st : Store Value) (vs : List Value) (cs : List Ctxt)
    (mop : HolShmemOp) (ws1 ws2 : List (BitVec 8)) (n : Nat)
    (env' : SemEnv Value) (st' : Store Value) (cs' : List Ctxt) :
    holApplication op env st vs cs ≠
      .effi (.sharedMem mop) ws1 ws2 n env' st' cs' := by
  intro h
  rw [holApplicationThm] at h
  repeat' first
    | split at h
    | simp [holReturn] at h
  case h_2 =>
    simp_all

private theorem holContinue_ne_sharedMem (st : Store Value) (v : Value)
    (cs : List Ctxt) (mop : HolShmemOp) (ws1 ws2 : List (BitVec 8)) (n : Nat)
    (env' : SemEnv Value) (st' : Store Value) (cs' : List Ctxt) :
    holContinue st v cs ≠
      .effi (.sharedMem mop) ws1 ws2 n env' st' cs' := by
  intro h
  unfold holContinue at h
  repeat' first
    | split at h
    | simp [holReturn, holPush, holApplication_ne_sharedMem] at h

private theorem holEstep_ne_sharedMem (ea : SmallState) (mop : HolShmemOp)
    (ws1 ws2 : List (BitVec 8)) (n : Nat) (env' : SemEnv Value)
    (st' : Store Value) (cs' : List Ctxt) :
    holEstep ea ≠ .effi (.sharedMem mop) ws1 ws2 n env' st' cs' := by
  intro h
  unfold holEstep at h
  repeat' first
    | split at h
    | simp [holReturn, holPush, holContinue_ne_sharedMem,
        holApplication_ne_sharedMem, holExnContinue] at h

/-- HOL `dstep_not_SharedMem`
    (`itree_semanticsEquivScript.sml:782-800`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "dstep_not_SharedMem" 782]
theorem holDstepNotSharedMem (benv : SemEnv Value) (st : Dstate)
    (decl : Deval) (c : List DeclCtxtFrame) (st' : Dstate)
    (ffiname : HolFfiName) (ws1 ws2 : List (BitVec 8)) (n : Nat)
    (env' : SemEnv Value) (ec : List Ctxt) (locs : Locs) (p : Pat)
    (c' : List DeclCtxtFrame) (mop : HolShmemOp) :
    holDstep benv st decl c =
      .dffi st' (ffiname, ws1, ws2, n, env', ec) locs p c' →
    ffiname ≠ .sharedMem mop := by
  intro h hname
  cases hname
  unfold holDstep at h
  repeat' first
    | split at h
    | simp [holDreturn, holDpush, holDcontinue] at h
  case h_2 =>
    have hname := h.2.1.1
    cases hname
    exact (holEstep_ne_sharedMem _ mop _ _ _ _ _ _) (by assumption)

/-- HOL `dstep_result_rel_single_FFI`
    (`itree_semanticsEquivScript.sml:459-482`).  HOL's `ffi_call : β` ∀ binder
    is wholly unused in the statement; it is retained as `_ffi_call` with the
    independent type `β` for binder-order fidelity.  About 4x HOL's 24-line
    proof because the ctxtRel and callFFIHOL result cases are explicit. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "dstep_result_rel_single_FFI" 459]
theorem holDstepResultRelSingleFFI {α β : Type} :
    ∀ (dsta : Dstate) (deva : Deval) (dcsa : List DeclCtxtFrame)
      (db : SmallDeclState α) (env : SemEnv Value) (dsta' : Dstate)
      (s : MlString) (ws1 ws2 : List (BitVec 8)) (n : Nat)
      (env' : SemEnv Value) (cs : List Ctxt) (_ffi_call : β) (locs : Locs)
      (pat : Pat) (dcsa' : List DeclCtxtFrame),
      DstepResultRel (.dstep dsta deva dcsa) (.dstep db) ∧
        holDstep env dsta deva dcsa =
          .dffi dsta' (.extCall s, ws1, ws2, n, env', cs) locs pat dcsa' →
      ∃ (ffi : HolFfiState α),
        dgetFfi (.dstep db) = some ffi ∧
        ((∃ ffi', dgetFfi (smallDeclStep env db) = some ffi' ∧ ffi' ≠ ffi) ∨
         ∃ outcome : HolFfiOutcome, smallDeclStep env db =
           .dabort (.ffiError
             { name := .extCall s, configuration := ws1, bytes := ws2,
               outcome := outcome })) := by
  intro dsta deva dcsa db env dsta' s ws1 ws2 n env' cs _ffi_call locs pat
    dcsa' h
  rcases h with ⟨hrel, hstep⟩
  rcases db with ⟨st, dev2, dcs⟩
  cases hrel with
  | dstep hdrel hdevrel =>
      obtain ⟨env'', conf, b, hdst, hdcs, hdev, hws1, hlook, hne⟩ :=
        (holDstepToDffi env dsta deva dcsa dsta' s ws1 ws2 n env' cs locs pat
          dcsa').mp hstep
      have hstRefs : dsta.refs = st.refs := hdrel.1
      have hlookSt : storeLookup n st.refs = some (.w8array ws2) := by
        rw [← hstRefs]
        exact hlook
      have hnameNe : (.extCall s : HolFfiName) ≠ .extCall (MlString.implode []) := by
        intro hc
        exact hne (HolFfiName.extCall.inj hc)
      have hlookStore : st.refs[n]? = some (.w8array ws2) := by
        simpa [storeLookup] using hlookSt
      have hassign (bytes : List (BitVec 8)) :
          storeAssign n (.w8array bytes) st.refs =
            some (st.refs.set n (.w8array bytes)) := by
        simp [storeAssign, hlookStore, storeValueSameType]
      cases hdevrel with
      | decl d => cases hdev
      | env e => cases hdev
      | expVal hctxt =>
          rename_i ctx1 scs env0 ev0 l0 p0
          injection hdev with henv0 hev0 hctxEq hlocs0 hpat0
          rw [hctxEq] at hctxt
          cases scs with
          | nil =>
              unfold ctxtRel at hctxt
              cases hctxt
          | cons head scsTail =>
              rcases head with ⟨sframe, senv⟩
              unfold ctxtRel at hctxt
              cases hctxt with
              | cons hhead htail =>
                  rcases hhead with ⟨hframe, henveq⟩
                  cases hframe with
                  | capp op vs es =>
                      rw [← henveq]
                      rw [henv0, hev0, hlocs0, hpat0]
                      subst hws1
                      refine ⟨st.ffi, rfl, ?_⟩
                      cases hor : st.ffi.oracle (.extCall s) st.ffi.ffiState
                          conf.explode ws2 with
                      | final outcome =>
                          right
                          refine ⟨outcome, ?_⟩
                          simp [smallDeclStep, smallEStep, smallContinue,
                            smallApplication, getOpClass, doApp,
                            doAppNumericCore, doAppBasic, hlookSt,
                            callFFIHOL, hnameNe, hor]
                      | ret ffiSt ws' =>
                          by_cases hlen : ws'.length = ws2.length
                          · refine Or.inl ⟨{ st.ffi with
                                ffiState := ffiSt,
                                ioEvents := st.ffi.ioEvents ++
                                  [{ name := .extCall s,
                                     configuration := conf.explode,
                                     bytes := ws2.zip ws' }] }, ?_, ?_⟩
                            · simp [smallDeclStep, smallEStep,
                                smallContinue, smallApplication, smallReturn,
                                getOpClass, doApp, doAppNumericCore, doAppBasic,
                                hlookSt, callFFIHOL, hnameNe, hor, hlen,
                                hassign, dgetFfi]
                            · intro heq
                              have hio := congrArg HolFfiState.ioEvents heq
                              have hlenio := congrArg List.length hio
                              simp only [List.length_append,
                                List.length_singleton] at hlenio
                              omega
                          · refine Or.inr ⟨.failed, ?_⟩
                            simp [smallDeclStep, smallEStep,
                              smallContinue, smallApplication, getOpClass,
                              doApp, doAppNumericCore, doAppBasic, hlookSt,
                              callFFIHOL, hnameNe, hor, hlen]

/-- HOL `dstep_result_rel_single_FFI_strong`
    (`itree_semanticsEquivScript.sml:500-542`).
    About 2.5x HOL's 43-line proof because the ctxtRel and oracle-result
    branches are explicit. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "dstep_result_rel_single_FFI_strong" 500]
theorem holDstepResultRelSingleFFIStrong {α : Type} :
    ∀ (dsta : Dstate) (deva : Deval) (dcsa : List DeclCtxtFrame)
      (dstb : State α) (devb : DeclEval) (dcsb : List DeclCtxtFrame)
      (env : SemEnv Value) (dsta' : Dstate) (s : MlString)
      (conf ws : List (BitVec 8)) (lnum : Nat) (eenv : SemEnv Value)
      (cs1 : List Ctxt) (locs : Locs) (pat : Pat)
      (dcsa' : List DeclCtxtFrame),
      DstepResultRel (.dstep dsta deva dcsa) (.dstep (dstb, devb, dcsb)) ∧
        holDstep env dsta deva dcsa =
          .dffi dsta' (.extCall s, conf, ws, lnum, eenv, cs1) locs pat dcsa' →
      ∃ (env' : SemEnv Value) (ffi : HolFfiState α) (conf' : MlString)
        (cs2 : List SmallCtxt) (b : Bool),
        conf = conf'.explode ∧
        deva = .expVal env' (.val (.litv (.strLit conf')))
          ((.capp (.ffi s) [.loc b lnum] [], eenv) :: cs1) locs pat ∧
        devb = .expVal env' (.val (.litv (.strLit conf')))
          ((.capp (.ffi s) [.loc b lnum] () [], eenv) :: cs2) locs pat ∧
        storeLookup lnum dsta.refs = some (.w8array ws) ∧
        s ≠ MlString.implode [] ∧
        dgetFfi (.dstep (dstb, devb, dcsb)) = some ffi ∧
        smallDeclStep env (dstb, devb, dcsb) =
          match ffi.oracle (.extCall s) ffi.ffiState conf ws with
          | .ret ffi' ws' =>
              if ws'.length ≠ ws.length then
                .dabort (.ffiError
                  { name := .extCall s, configuration := conf, bytes := ws,
                    outcome := .failed })
              else
                .dstep ({ dstb with
                    refs := dstb.refs.set lnum (.w8array ws'),
                    ffi := { dstb.ffi with
                      ffiState := ffi'
                      ioEvents := dstb.ffi.ioEvents ++
                        [{ name := .extCall s, configuration := conf,
                           bytes := ws.zip ws' }] } },
                  .expVal eenv (.val (.conv none [])) cs2 locs pat, dcsb)
          | .final outcome =>
              .dabort (.ffiError
                { name := .extCall s, configuration := conf, bytes := ws,
                  outcome := outcome }) := by
  intro dsta deva dcsa dstb devb dcsb env dsta' s conf ws lnum eenv cs1
    locs pat dcsa' h
  rcases h with ⟨hrel, hstep⟩
  cases hrel with
  | dstep hdrel hdevrel =>
      obtain ⟨envA, confA, b, hdst, hdcs, hdeva, hconf, hlook, hne⟩ :=
        (holDstepToDffi env dsta deva dcsa dsta' s conf ws lnum eenv cs1
          locs pat dcsa').mp hstep
      have hstRefs : dsta.refs = dstb.refs := hdrel.1
      have hlookSt : storeLookup lnum dstb.refs = some (.w8array ws) := by
        rw [← hstRefs]
        exact hlook
      have hnameNe : (.extCall s : HolFfiName) ≠ .extCall (MlString.implode []) := by
        intro hc
        exact hne (HolFfiName.extCall.inj hc)
      have hlookStore : dstb.refs[lnum]? = some (.w8array ws) := by
        simpa [storeLookup] using hlookSt
      have hassign (bytes : List (BitVec 8)) :
          storeAssign lnum (.w8array bytes) dstb.refs =
            some (dstb.refs.set lnum (.w8array bytes)) := by
        simp [storeAssign, hlookStore, storeValueSameType]
      cases hdevrel with
      | decl d => cases hdeva
      | env e => cases hdeva
      | expVal hctxt =>
          rename_i ctx1 scs env0 ev0 l0 p0
          injection hdeva with henv0 hev0 hctxEq hlocs0 hpat0
          rw [hctxEq] at hctxt
          cases scs with
          | nil =>
              unfold ctxtRel at hctxt
              cases hctxt
          | cons head cs2 =>
              rcases head with ⟨sframe, senv⟩
              unfold ctxtRel at hctxt
              cases hctxt with
              | cons hhead htail =>
                  rcases hhead with ⟨hframe, henveq⟩
                  cases hframe with
                  | capp op vs es =>
                      rw [← henveq]
                      rw [henv0, hev0, hlocs0, hpat0]
                      subst conf
                      refine ⟨envA, dstb.ffi, confA, cs2, b, rfl, ?_, ?_,
                        hlook, hne, rfl, ?_⟩
                      · rw [hctxEq]
                      · rfl
                      · cases hor : dstb.ffi.oracle (.extCall s)
                            dstb.ffi.ffiState confA.explode ws with
                        | final outcome =>
                            simp [smallDeclStep, smallEStep, smallContinue,
                              smallApplication, getOpClass, doApp,
                              doAppNumericCore, doAppBasic, hlookSt,
                              callFFIHOL, hnameNe, hor]
                        | ret ffiSt ws' =>
                            by_cases hlen : ws'.length = ws.length
                            · simp [smallDeclStep, smallEStep, smallContinue,
                                smallApplication, smallReturn, getOpClass, doApp,
                                doAppNumericCore, doAppBasic, hlookSt, callFFIHOL,
                                hnameNe, hor, hlen, hassign]
                            · simp [smallDeclStep, smallEStep, smallContinue,
                                smallApplication, getOpClass, doApp,
                                doAppNumericCore, doAppBasic, hlookSt,
                                callFFIHOL, hnameNe, hor, hlen]

/-- Flapjack-only equation helper for the itree FFI application dispatch;
    HOL has no separate declaration (it is `application_def` specialized to
    an FFI operation). -/
private theorem holApplication_ffi_eq (s : MlString)
    (env : SemEnv Value) (st : Store Value) (vs : List Value)
    (cs : List Ctxt) :
    holApplication (.ffi s) env st vs cs =
      match vs with
      | [.litv (.strLit conf), .loc _ lnum] =>
          match storeLookup lnum st with
          | some (.w8array ws) =>
              if s = MlString.implode [] then
                .estep (env, st, .val (.conv none []), cs)
              else .effi (.extCall s) conf.explode ws lnum env st cs
          | _ => .etypeError
      | _ => .etypeError := by
  rw [holApplicationThm]
  have hnotfun : getOpClass (.ffi s) ≠ .funApp := by simp [getOpClass]
  have hyes : ∃ n, Op.ffi s = .ffi n := ⟨s, rfl⟩
  rw [ite_eq_right hnotfun, ite_eq_left hyes]
  rfl

/-- Flapjack-only equation helper for the smallStep FFI application dispatch;
    HOL has no separate declaration (it is `application_def`/`do_app_def`
    specialized to an FFI operation). -/
private theorem smallApplication_ffi_eq {α : Type} (s : MlString)
    (env : SemEnv Value) (st : Store Value × HolFfiState α)
    (vs : List Value) (cs : List SmallCtxt) :
    smallApplication (.ffi s) env st vs cs =
      match vs with
      | [.litv (.strLit conf), .loc _ lnum] =>
          match storeLookup lnum st.1 with
          | some (.w8array ws) =>
              match callFFIHOL st.2 (.extCall s) conf.explode ws with
              | .ret ffi' bytes =>
                  match storeAssign lnum (.w8array bytes) st.1 with
                  | some store =>
                      .estep (env, (store, ffi'), .val (.conv none []), cs)
                  | none => .eabort .typeError
              | .final event => .eabort (.ffiError event)
          | _ => .eabort .typeError
      | _ => .eabort .typeError := by
  unfold smallApplication doApp doAppNumericCore doAppBasic
  simp [getOpClass, smallReturn, Option.getD, Option.bind, Bind.bind]
  repeat' first
    | split
    | simp_all

/-- HOL `application_rel_FFI_type_error`
    (`itree_semanticsEquivScript.sml:122-131`).
    Longer than 2x HOL's 10-line proof (about 8x) because the two FFI
    application equation helpers and the shape/store/callFFIHOL cases are
    explicit. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "application_rel_FFI_type_error" 122]
theorem holApplicationRelFfiTypeError {α : Type} (s : MlString)
    (env : SemEnv Value) (st : Store Value) (vs : List Value)
    (cs1 : List Ctxt) (ffi : HolFfiState α) (cs2 : List SmallCtxt) :
    holApplication (.ffi s) env st vs cs1 = .etypeError ↔
      smallApplication (.ffi s) env (st, ffi) vs cs2 = .eabort .typeError := by
  rw [holApplication_ffi_eq, smallApplication_ffi_eq]
  cases vs with
  | nil => simp
  | cons v rest =>
      cases rest with
      | nil => simp
      | cons v2 rest2 =>
          cases rest2 with
          | cons _ _ => simp
          | nil =>
              cases v with
              | litv l =>
                  cases l with
                  | strLit conf =>
                      cases v2 with
                      | loc b lnum =>
                          cases hstore : storeLookup lnum st with
                          | none => simp [hstore]
                          | some sv =>
                              cases sv with
                              | w8array ws =>
                                  cases hcall : callFFIHOL ffi (.extCall s)
                                      conf.explode ws with
                                  | ret ffi' bytes =>
                                      rcases storeAssign_w8array_some lnum st ws
                                        bytes hstore with ⟨store, hassign⟩
                                      rcases storeAssign_w8array_some lnum st ws
                                        ws hstore with ⟨storeW, hassignW⟩
                                      by_cases hs : s = MlString.implode []
                                      · subst hs
                                        simp [callFFIHOL, hstore, hassignW]
                                      · simp [hstore, hcall, hassign, hs]
                                  | final event =>
                                      rcases storeAssign_w8array_some lnum st ws
                                        ws hstore with ⟨storeW, hassignW⟩
                                      by_cases hs : s = MlString.implode []
                                      · subst hs
                                        simp [callFFIHOL, hstore, hassignW]
                                      · simp [hstore, hcall, hs]
                              | _ => simp [hstore]
                      | _ => simp
                  | _ => simp
              | _ => simp

/-- HOL `application_rel_FFI_step`
    (`itree_semanticsEquivScript.sml:132-142`).
    Longer than 2x HOL's 11-line proof because the FFI application equations
    and store/oracle branches are explicit. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "application_rel_FFI_step" 132]
theorem holApplicationRelFfiStep {α : Type} (s : MlString)
    (env : SemEnv Value) (st : Store Value) (vs : List Value)
    (cs1 : List Ctxt) (v : Value) (ffi : HolFfiState α)
    (cs2 : List SmallCtxt) :
    holApplication (.ffi s) env st vs cs1 =
      .estep (env, st, .val v, cs1) ↔
    smallApplication (.ffi s) env (st, ffi) vs cs2 =
      .estep (env, (st, ffi), .val v, cs2) := by
  rw [holApplication_ffi_eq, smallApplication_ffi_eq]
  cases vs with
  | nil => simp
  | cons v1 rest =>
      cases rest with
      | nil => simp
      | cons v2 rest2 =>
          cases rest2 with
          | cons _ _ => simp
          | nil =>
              cases v1 with
              | litv l =>
                  cases l with
                  | strLit conf =>
                      cases v2 with
                      | loc b lnum =>
                          cases hstore : storeLookup lnum st with
                          | none => simp [hstore]
                          | some sv =>
                              cases sv with
                              | w8array ws =>
                                  by_cases hs : s = MlString.implode []
                                  · subst hs
                                    have hstore' : st[lnum]? = some (.w8array ws) := by
                                      simpa [storeLookup] using hstore
                                    obtain ⟨hln, hget⟩ :=
                                      List.getElem?_eq_some_iff.mp hstore'
                                    have hset : st.set lnum (.w8array ws) = st := by
                                      rw [← hget]
                                      exact List.set_getElem_self hln
                                    have hassign :
                                        storeAssign lnum (.w8array ws) st = some st := by
                                      simp [storeAssign, hstore', storeValueSameType,
                                        hset]
                                    simp [callFFIHOL, hstore, hassign]
                                  · cases hcall : callFFIHOL ffi (.extCall s)
                                        conf.explode ws with
                                    | ret ffi' bytes =>
                                        rcases storeAssign_w8array_some lnum st ws
                                          bytes hstore with ⟨store, hassign⟩
                                        have hnameNe :
                                            (.extCall s : HolFfiName) ≠
                                              .extCall (MlString.implode []) := by
                                          intro hc
                                          exact hs (HolFfiName.extCall.inj hc)
                                        have hffiNe : ffi' ≠ ffi := by
                                          intro heqffi
                                          unfold callFFIHOL at hcall
                                          rw [ite_eq_right hnameNe] at hcall
                                          cases hor : ffi.oracle (.extCall s)
                                              ffi.ffiState conf.explode ws with
                                          | final outcome =>
                                              simp [hor] at hcall
                                          | ret ffiSt ws' =>
                                              simp only [hor] at hcall
                                              by_cases hlen :
                                                  ws'.length = ws.length
                                              · rw [ite_eq_left hlen] at hcall
                                                injection hcall with hstate _
                                                have hio := congrArg
                                                  HolFfiState.ioEvents
                                                  (hstate.trans heqffi)
                                                dsimp only at hio
                                                have hlenio := congrArg List.length hio
                                                simp only [List.length_append,
                                                  List.length_singleton] at hlenio
                                                omega
                                              · rw [ite_eq_right hlen] at hcall
                                                cases hcall
                                        simp [hstore, hcall, hassign, hffiNe, hs]
                                    | final event =>
                                        simp [hstore, hcall, hs]
                              | _ => simp [hstore]
                      | _ => simp
                  | _ => simp
              | _ => simp

private theorem doAppBasic_abort_ffi {σ : Type}
    (state : Store Value × HolFfiState σ) (op : Op) (values : List Value)
    (x : Store Value × HolFfiState σ) (a : Abort)
    (h : (doAppBasic state op values).getD none =
      some (x, .err (.abort a))) :
    ∃ (s : MlString) (ev : HolFinalEvent), op = .ffi s ∧ a = .ffiError ev := by
  unfold doAppBasic at h
  repeat' first
    | split at h
    | simp only [Option.some.injEq] at h
    | simp [Option.bind_eq_some_iff] at h
    | simp [boundsFailure, readIndexed, updateIndexed, thunkOp] at h
  case h_2 =>
    rename_i op0 name0 values0 configuration0 b0 address0 x10 items0 hlook0 result0 event0 hcall0
    refine ⟨name0, event0, rfl, h.2.symm⟩

private theorem doApp_abort_ffi {σ : Type}
    (state : Store Value × HolFfiState σ) (op : Op) (values : List Value)
    (x : Store Value × HolFfiState σ) (a : Abort)
    (h : doApp state op values = some (x, .err (.abort a))) :
    ∃ (name : MlString) (ev : HolFinalEvent), op = .ffi name ∧ a = .ffiError ev := by
  unfold doApp at h
  repeat' first
    | split at h
    | simp only [Option.some.injEq] at h
    | simp only [Option.map_eq_some_iff] at h
    | simp [Option.bind_eq_some_iff] at h
    | simp [doAppBasic, boundsFailure, readIndexed, updateIndexed,
        thunkOp] at h
  case h_1 =>
    rcases h with rfl
    exact False.elim
      (doAppNumericCore_noAbort state op values x a (by assumption))
  case h_2 =>
    rename_i op0 optFinal opB name0 hyp1 hyp2 hyp3 values0 configuration0 b0
      address0 hcore opt0 items0 hlook0 result0 event0 hcall0
    refine ⟨name0, event0, rfl, h.2.symm⟩

private theorem callFFIHOL_final_ne_empty {σ : Type} (state : HolFfiState σ)
    (name : MlString) (conf ws : List (BitVec 8)) (ev : HolFinalEvent)
    (h : callFFIHOL state (.extCall name) conf ws = .final ev) :
    name ≠ MlString.implode [] := by
  intro hname
  subst hname
  unfold callFFIHOL at h
  simp at h

private theorem smallApplication_ffiError {σ : Type} (op : Op)
    (env : SemEnv Value) (st : Store Value) (ffi : HolFfiState σ)
    (vs : List Value) (c : List SmallCtxt) (event : HolFinalEvent)
    (h : smallApplication op env (st, ffi) vs c =
      .eabort (.ffiError event)) :
    ∃ (name configuration : MlString) (b : Bool) (address : Nat)
      (ws : List (BitVec 8)),
      op = .ffi name ∧
      vs = [.litv (.strLit configuration), .loc b address] ∧
      storeLookup address st = some (.w8array ws) ∧
      callFFIHOL ffi (.extCall name) configuration.explode ws = .final event := by
  have hdo : ∃ (s' : Store Value × HolFfiState σ),
      doApp (st, ffi) op vs = some (s', .err (.abort (.ffiError event))) := by
    unfold smallApplication at h
    cases hgc : getOpClass op with
    | funApp =>
        simp only [hgc] at h
        cases hop : doOpApp vs with
        | none => simp [hop] at h
        | some p =>
            rcases p with ⟨env', e⟩
            simp [hop] at h
    | force =>
        simp only [hgc] at h
        repeat' first
          | split at h
          | simp at h
    | evalOp =>
        simp only [hgc] at h
        cases hd : doApp (st, ffi) op vs with
        | none => simp [hd] at h
        | some p =>
            rcases p with ⟨s', res⟩
            cases res with
            | val v => simp [hd, smallReturn] at h
            | err e =>
                cases e with
                | raise v => simp [hd] at h
                | abort a =>
                    simp only [hd] at h
                    injection h with ha
                    subst ha
                    exact ⟨s', rfl⟩
    | simple =>
        simp only [hgc] at h
        cases hd : doApp (st, ffi) op vs with
        | none => simp [hd] at h
        | some p =>
            rcases p with ⟨s', res⟩
            cases res with
            | val v => simp [hd, smallReturn] at h
            | err e =>
                cases e with
                | raise v => simp [hd] at h
                | abort a =>
                    simp only [hd] at h
                    injection h with ha
                    subst ha
                    exact ⟨s', rfl⟩
  rcases hdo with ⟨s', hdo⟩
  obtain ⟨name, ev, hop, ha⟩ :=
    doApp_abort_ffi (st, ffi) op vs s' (.ffiError event) hdo
  have hev : event = ev := by
    injection ha
  subst hev
  subst hop
  rw [smallApplication_ffi_eq] at h
  cases vs with
  | nil => simp at h
  | cons v rest =>
      cases rest with
      | nil => simp at h
      | cons v2 rest2 =>
          cases rest2 with
          | cons _ _ => simp at h
          | nil =>
              cases v with
              | litv l =>
                  cases l with
                  | strLit configuration =>
                      cases v2 with
                      | loc b address =>
                          cases hl : storeLookup address st with
                          | none => simp [hl] at h
                          | some sv =>
                              cases sv with
                              | w8array ws =>
                                  cases hcall : callFFIHOL ffi
                                      (.extCall name) configuration.explode ws with
                                  | ret ffi' bytes =>
                                      cases hs : storeAssign address
                                          (StoreValue.w8array bytes) st with
                                      | none => simp [hl, hcall, hs] at h
                                      | some store =>
                                          simp [hl, hcall, hs] at h
                                  | final ev =>
                                      simp only [hl, hcall] at h
                                      injection h with habort
                                      injection habort with hev
                                      subst hev
                                      exact ⟨name, configuration, b, address,
                                        ws, rfl, rfl, hl, hcall⟩
                              | refv v => simp [hl] at h
                              | varray vs => simp [hl] at h
                              | thunk m v => simp [hl] at h
                      | litv l => simp at h
                      | conv s vs => simp at h
                      | closure env' n e => simp at h
                      | recclosure env' funs n => simp at h
                      | vectorv vs => simp at h
                      | env st' id => simp at h
                  | intLit i => simp at h
                  | char c => simp at h
                  | word8 w => simp at h
                  | word64 w => simp at h
                  | float64 w => simp at h
              | conv s vs => simp at h
              | closure env' n e => simp at h
              | recclosure env' funs n => simp at h
              | loc b n => simp at h
              | vectorv vs => simp at h
              | env st' id => simp at h

private theorem smallContinue_ffiError {σ : Type} (s : Store Value × HolFfiState σ)
    (v : Value) (cs : List SmallCtxt) (event : HolFinalEvent)
    (h : smallContinue s v cs = .eabort (.ffiError event)) :
    ∃ (frameEnv : SemEnv Value) (rest : List SmallCtxt) (op : Op)
      (vs : List Value) (name configuration : MlString) (b : Bool)
      (address : Nat) (ws : List (BitVec 8)),
      cs = ((.capp op vs () [], frameEnv) :: rest) ∧
      op = .ffi name ∧
      v :: vs = [.litv (.strLit configuration), .loc b address] ∧
      storeLookup address s.1 = some (.w8array ws) ∧
      callFFIHOL s.2 (.extCall name) configuration.explode ws = .final event := by
  rcases s with ⟨st, ffi⟩
  cases cs with
  | nil => simp [smallContinue] at h
  | cons frame rest =>
      rcases frame with ⟨f, frameEnv⟩
      cases f with
      | craise _ => simp [smallContinue] at h
      | chandle _ _ => simp [smallContinue, smallReturn] at h
      | capp op vs _ es =>
          cases es with
          | nil =>
              simp only [smallContinue] at h
              obtain ⟨name, configuration, b, address, ws, hop, hvs, hlook,
                hcall⟩ := smallApplication_ffiError op frameEnv st ffi (v :: vs)
                  rest event h
              exact ⟨frameEnv, rest, op, vs, name, configuration, b, address,
                ws, rfl, hop, hvs, hlook, hcall⟩
          | cons e es' => simp [smallContinue, smallPush] at h
      | cforce n =>
          simp only [smallContinue] at h
          cases hd : destThunk [v] st with
          | badRef => simp [hd] at h
          | isThunk _ _ => simp [hd] at h
          | notThunk =>
              cases hs : storeAssign n (.thunk .evaluated v) st with
              | none => simp [hd, hs] at h
              | some s' => simp [hd, hs, smallReturn] at h
      | clog l _ e =>
          simp only [smallContinue] at h
          cases hlog : doLog l v e with
          | none => simp [hlog] at h
          | some r =>
              cases r with
              | exp e' => simp [hlog] at h
              | val v' => simp [hlog, smallReturn] at h
      | cif _ e1 e2 =>
          simp only [smallContinue] at h
          cases hif : doIf v e1 e2 with
          | none => simp [hif] at h
          | some e => simp [hif] at h
      | cmatCheck _ pes errV =>
          simp only [smallContinue] at h
          by_cases hc : canPmatchAll frameEnv.c st (pes.map Prod.fst) v = true
          · simp [hc] at h
          · simp [hc] at h
      | cmat _ pes errV =>
          simp only [smallContinue] at h
          cases pes with
          | nil => simp at h
          | cons pe restPes =>
              rcases pe with ⟨pat, e⟩
              by_cases hb : (patBindings pat).Nodup
              · simp only [hb, ite_true] at h
                cases hp : pmatch frameEnv.c st pat v [] with
                | typeError => simp [hp] at h
                | noMatch => simp [hp] at h
                | «match» env' => simp [hp] at h
              · simp [hb] at h
      | clet n _ e => simp [smallContinue] at h
      | ccon n vs _ es =>
          cases es with
          | nil =>
              simp only [smallContinue] at h
              by_cases hc : doConCheck frameEnv.c n (vs.length + 1) = true
              · simp only [ite_eq_left hc] at h
                cases hb : buildConv frameEnv.c n (v :: vs) with
                | none => simp [hb] at h
                | some v' => simp [hb, smallReturn] at h
              · simp [hc] at h
          | cons e es' =>
              simp only [smallContinue] at h
              by_cases hc : doConCheck frameEnv.c n
                  (vs.length + 1 + 1 + es'.length) = true
              · simp [hc, smallPush] at h
              · simp [hc] at h
      | ctannot _ _ => simp [smallContinue, smallReturn] at h
      | clannot _ _ => simp [smallContinue, smallReturn] at h

private theorem smallEStep_exn_ne_ffiError {σ : Type} (env : SemEnv Value)
    (st : Store Value) (ffi : HolFfiState σ) (v : Value)
    (cs : List SmallCtxt) (event : HolFinalEvent)
    (h : smallEStep (env, (st, ffi), .exn v, cs) =
      .eabort (.ffiError event)) : False := by
  unfold smallEStep at h
  cases cs with
  | nil => simp at h
  | cons frame rest =>
      rcases frame with ⟨f, frameEnv⟩
      cases f with
      | craise _ => simp at h
      | chandle _ _ => simp at h
      | capp _ _ _ _ => simp at h
      | cforce _ => simp at h
      | clog _ _ _ => simp at h
      | cif _ _ _ => simp at h
      | cmatCheck _ _ _ => simp at h
      | cmat _ _ _ => simp at h
      | clet _ _ _ => simp at h
      | ccon _ _ _ _ => simp at h
      | ctannot _ _ => simp at h
      | clannot _ _ => simp at h

private theorem smallEStep_exp_ne_ffiError {σ : Type} (env : SemEnv Value)
    (st : Store Value) (ffi : HolFfiState σ) (e : AstHOL.Exp)
    (cs : List SmallCtxt) (event : HolFinalEvent)
    (h : smallEStep (env, (st, ffi), .exp e, cs) =
      .eabort (.ffiError event)) : False := by
  unfold smallEStep at h
  cases e with
  | lit l => simp [smallReturn] at h
  | raise e => simp [smallPush] at h
  | handle e pes => simp [smallPush] at h
  | con n es =>
      simp only at h
      by_cases hc : doConCheck env.c n es.length = true
      · simp only [ite_eq_left hc] at h
        cases hrev : es.reverse with
        | nil =>
            rw [hrev] at h
            cases hb : buildConv env.c n [] with
            | none => simp [hb] at h
            | some v => simp [hb, smallReturn] at h
        | cons e es' => simp [hrev, smallPush] at h
      · simp [hc] at h
  | var n =>
      simp only at h
      cases hlook : nsLookup env.v n with
      | none => simp [hlook] at h
      | some v => simp [hlook, smallReturn] at h
  | fn n e => simp [smallReturn] at h
  | app op es =>
      simp only at h
      cases hrev : es.reverse with
      | nil =>
          rw [hrev] at h
          obtain ⟨name, configuration, b, address, ws, hop, hvs, hlook,
            hcall⟩ := smallApplication_ffiError op env st ffi [] cs event h
          simp at hvs
      | cons e es' => simp [hrev, smallPush] at h
  | log l e1 e2 => simp [smallPush] at h
  | if_ e1 e2 e3 => simp [smallPush] at h
  | mat e pes => simp [smallPush] at h
  | let_ n e1 e2 => simp [smallPush] at h
  | letrec funs e =>
      simp only at h
      by_cases hd : (funs.map Prod.fst).Nodup
      · simp [hd] at h
      · simp [hd] at h
  | tannot e t => simp [smallPush] at h
  | lannot e l => simp [smallPush] at h

private theorem callFFIHOL_final_conf_bytes {σ : Type} (state : HolFfiState σ)
    (name : HolFfiName) (conf bytes : List (BitVec 8)) (ev : HolFinalEvent)
    (h : callFFIHOL state name conf bytes = .final ev) :
    ev.configuration = conf ∧ ev.bytes = bytes := by
  unfold callFFIHOL at h
  by_cases hempty : name = .extCall (MlString.implode [])
  · rw [ite_eq_left hempty] at h
    cases h
  · rw [ite_eq_right hempty] at h
    cases hor : state.oracle name state.ffiState conf bytes with
    | final outcome =>
        simp only [hor] at h
        cases h
        exact ⟨rfl, rfl⟩
    | ret next retBytes =>
        simp only [hor] at h
        by_cases hlen : retBytes.length = bytes.length
        · rw [ite_eq_left hlen] at h
          cases h
        · rw [ite_eq_right hlen] at h
          cases h
          exact ⟨rfl, rfl⟩

/-- HOL `step_result_rel_single_FFI_error`
    (`itree_semanticsEquivScript.sml:483-499`).
    Longer than 2x HOL's short proof because the smallStep FFI application
    and continuation cases are explicit helpers above. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "step_result_rel_single_FFI_error" 483]
theorem holStepResultRelSingleFfiError {σ : Type}
    (ea : SmallState) (eb : SmallStepState σ) (s : HolFfiName)
    (conf ws : List (BitVec 8)) (outcome : HolFfiOutcome)
    (h : StepResultRel (.estep ea) (.estep eb) ∧
      smallEStep eb = .eabort (.ffiError
        (HolFinalEvent.mk s conf ws outcome))) :
    ∃ (lnum : Nat) (env : SemEnv Value),
      holEstep ea = .effi s conf ws lnum env ea.2.1 ea.2.2.2.tail := by
  rcases h with ⟨hrel, hestep⟩
  cases hrel with
  | estep hctxt =>
      rename_i cs1 cs2 env ev ffi st
      cases ev with
      | exp e =>
          exact False.elim
            (smallEStep_exp_ne_ffiError env st ffi e cs2
              { name := s, configuration := conf, bytes := ws,
                outcome := outcome } hestep)
      | exn v =>
          exact False.elim
            (smallEStep_exn_ne_ffiError env st ffi v cs2
              { name := s, configuration := conf, bytes := ws,
                outcome := outcome } hestep)
      | val v =>
          simp only [smallEStep] at hestep
          obtain ⟨frameEnv, rest, op, vs, name, configuration, b, address,
            ws', hcs2, hop, hvs, hlook, hcall⟩ :=
            smallContinue_ffiError (st, ffi) v cs2
              { name := s, configuration := conf, bytes := ws,
                outcome := outcome } hestep
          rw [hcs2] at hctxt
          cases cs1 with
          | nil =>
              unfold ctxtRel at hctxt
              cases hctxt
          | cons head rest1 =>
              rcases head with ⟨hframe, henv⟩
              unfold ctxtRel at hctxt
              cases hctxt with
              | cons hhead htail =>
                  rcases hhead with ⟨hframeRel, henvEq⟩
                  cases hframeRel with
                  | capp =>
                      have hsEq : s = .extCall name := by
                        have hname := callFFIHOL_final_name ffi
                          (.extCall name) configuration.explode ws'
                          { name := s, configuration := conf, bytes := ws,
                            outcome := outcome } hcall
                        simpa using hname
                      have hfields := callFFIHOL_final_conf_bytes ffi
                        (.extCall name) configuration.explode ws'
                        { name := s, configuration := conf, bytes := ws,
                          outcome := outcome } hcall
                      rcases hfields with ⟨hconf, hbytes⟩
                      have hconfEq : conf = configuration.explode := by
                        simpa using hconf
                      have hwsEq : ws = ws' := by
                        simpa using hbytes
                      have hnameNe : name ≠ MlString.implode [] :=
                        callFFIHOL_final_ne_empty ffi name
                          configuration.explode ws'
                          { name := s, configuration := conf, bytes := ws,
                            outcome := outcome } hcall
                      injection hvs with hv hvsTail
                      subst hv
                      subst hvsTail
                      subst hop
                      subst hsEq
                      subst hconfEq
                      subst hwsEq
                      refine ⟨address, henv, ?_⟩
                      apply (holEstepToEffi
                        (env, st, .val (.litv (.strLit configuration)),
                          ((.capp (.ffi name) [.loc b address] [], henv) ::
                            rest1))
                        name configuration.explode ws address henv st
                        rest1).mpr
                      refine ⟨env, configuration, b, rfl, ?_, hlook, hnameNe⟩
                      rfl

private theorem smallDeclContinue_ne_ffiError {σ : Type}
    (env' : SemEnv Value) (st : State σ) (c : DeclCtxt)
    (event : HolFinalEvent) :
    smallDeclContinue env' st c ≠ .dabort (.ffiError event) := by
  intro h
  cases c with
  | nil => simp [smallDeclContinue] at h
  | cons frame rest =>
      cases frame with
      | cdmod mn env ds =>
          cases ds with
          | nil => simp [smallDeclContinue] at h
          | cons d ds' => simp [smallDeclContinue] at h
      | cdlocalL lenv lds gds =>
          cases lds with
          | nil => simp [smallDeclContinue] at h
          | cons ld lds' => simp [smallDeclContinue] at h
      | cdlocalG lenv genv gds =>
          cases gds with
          | nil => simp [smallDeclContinue] at h
          | cons gd gds' => simp [smallDeclContinue] at h

private theorem smallDeclStep_decl_ne_ffiError {σ : Type}
    (env : SemEnv Value) (st : State σ) (d : Dec) (dcs : DeclCtxt)
    (event : HolFinalEvent) :
    smallDeclStep env (st, .decl d, dcs) ≠ .dabort (.ffiError event) := by
  intro h
  cases d with
  | dlet locs pat e =>
      by_cases hc : (patBindings pat).Nodup ∧
          everyExp (oneConCheck (collapseEnv env dcs).c) e
      · simp [smallDeclStep, hc] at h
      · simp [smallDeclStep, hc] at h
  | dletrec locs funs =>
      simp only [smallDeclStep] at h
      split_ifs at h
      simp at h
  | dtype locs tds =>
      by_cases hc : tds.all checkDupCtors = true
      · simp [smallDeclStep, hc] at h
      · simp [smallDeclStep, hc] at h
  | dtabbrev locs tvs n t =>
      simp [smallDeclStep] at h
  | dexn locs cn ts =>
      simp [smallDeclStep] at h
  | dmod mn ds =>
      simp [smallDeclStep] at h
  | dlocal lds gds =>
      simp [smallDeclStep] at h
  | denv n =>
      cases hdecl : declareEnv st.evalState (collapseEnv env dcs) with
      | none => simp [smallDeclStep, hdecl] at h
      | some p =>
          rcases p with ⟨x, es'⟩
          simp [smallDeclStep, hdecl] at h

private theorem smallDeclStep_env_ne_ffiError {σ : Type}
    (env : SemEnv Value) (st : State σ) (e : SemEnv Value)
    (dcs : DeclCtxt) (event : HolFinalEvent) :
    smallDeclStep env (st, .env e, dcs) ≠ .dabort (.ffiError event) := by
  intro h
  simp only [smallDeclStep] at h
  exact smallDeclContinue_ne_ffiError e st dcs event h

private theorem smallEStep_of_smallDeclStep_expVal_abort {σ : Type}
    (env : SemEnv Value) (st : State σ) (env0 : SemEnv Value)
    (ev : ExpValExn) (scs : List SmallCtxt) (locs : Locs) (pat : Pat)
    (dcs : DeclCtxt) (a : Abort)
    (h : smallDeclStep env (st, .expVal env0 ev scs locs pat, dcs) =
      .dabort a)
    (hbase : ¬ (∃ v, ev = .val v ∧ scs = []) ∧
      ¬ (∃ v, ev = .exn v ∧ scs = [])) :
    smallEStep (env0, (st.refs, st.ffi), ev, scs) = .eabort a := by
  rcases hbase with ⟨hval, hexn⟩
  cases ev with
  | exp e =>
      cases hs : smallEStep (env0, (st.refs, st.ffi), .exp e, scs) with
      | estep p => simp [smallDeclStep, hs] at h
      | eabort a' =>
          simp only [smallDeclStep, hs] at h
          injection h with ha
          rw [← ha]
      | estuck => simp [smallDeclStep, hs] at h
  | val v =>
      cases scs with
      | nil => exact absurd ⟨v, rfl, rfl⟩ hval
      | cons frame rest =>
          cases hs : smallEStep (env0, (st.refs, st.ffi), .val v,
              frame :: rest) with
          | estep p => simp [smallDeclStep, hs] at h
          | eabort a' =>
              simp only [smallDeclStep, hs] at h
              injection h with ha
              rw [← ha]
          | estuck => simp [smallDeclStep, hs] at h
  | exn v =>
      cases scs with
      | nil => exact absurd ⟨v, rfl, rfl⟩ hexn
      | cons frame rest =>
          cases hs : smallEStep (env0, (st.refs, st.ffi), .exn v,
              frame :: rest) with
          | estep p => simp [smallDeclStep, hs] at h
          | eabort a' =>
              simp only [smallDeclStep, hs] at h
              injection h with ha
              rw [← ha]
          | estuck => simp [smallDeclStep, hs] at h

private theorem smallDeclStep_expVal_val_nil_ne_ffiError {σ : Type}
    (benv : SemEnv Value) (st : State σ) (env0 : SemEnv Value)
    (v : Value) (locs : Locs) (pat : Pat) (dcs : DeclCtxt)
    (event : HolFinalEvent)
    (h : smallDeclStep benv
      (st, .expVal env0 (.val v) [] locs pat, dcs) =
      .dabort (.ffiError event)) : False := by
  simp only [smallDeclStep] at h
  by_cases hb : (patBindings pat).Nodup
  · rw [ite_eq_left hb] at h
    cases hp : pmatch (collapseEnv benv dcs).c st.refs pat v [] with
    | typeError => simp [hp] at h
    | noMatch => simp [hp] at h
    | «match» newVals => simp [hp] at h
  · rw [ite_eq_right hb] at h
    simp at h

private theorem smallDeclStep_expVal_exn_nil_ne_ffiError {σ : Type}
    (benv : SemEnv Value) (st : State σ) (env0 : SemEnv Value)
    (v : Value) (locs : Locs) (pat : Pat) (dcs : DeclCtxt)
    (event : HolFinalEvent)
    (h : smallDeclStep benv
      (st, .expVal env0 (.exn v) [] locs pat, dcs) =
      .dabort (.ffiError event)) : False := by
  simp [smallDeclStep] at h

/-- HOL `dstep_result_rel_single_FFI_error`
    (`itree_semanticsEquivScript.sml:543-582`).
    Longer than 2x HOL's 40-line proof because the decl/env non-abort cases
    and the smallStep FFI-error extraction are explicit helpers above. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "dstep_result_rel_single_FFI_error" 543]
theorem holDstepResultRelSingleFfiError {σ : Type}
    (dsta : Dstate) (deva : Deval) (dcsa : List DeclCtxtFrame)
    (dstb : State σ) (devb : DeclEval) (dcsb : List DeclCtxtFrame)
    (env : SemEnv Value) (s : MlString) (conf ws : List (BitVec 8))
    (outcome : HolFfiOutcome)
    (h : DstepResultRel (.dstep dsta deva dcsa)
          (.dstep (dstb, devb, dcsb)) ∧
      smallDeclStep env (dstb, devb, dcsb) =
        .dabort (.ffiError (HolFinalEvent.mk (.extCall s) conf ws outcome))) :
    ∃ (lnum : Nat) (env' : SemEnv Value) (cs : List Ctxt) (locs : Locs)
      (pat : Pat),
      holDstep env dsta deva dcsa =
        .dffi dsta (.extCall s, conf, ws, lnum, env', cs) locs pat dcsa := by
  rcases h with ⟨hrel, hstep⟩
  cases hrel with
  | dstep hdrel hdevrel =>
      cases hdevrel with
      | decl d =>
          exact False.elim
            (smallDeclStep_decl_ne_ffiError env dstb d dcsa
              (HolFinalEvent.mk (.extCall s) conf ws outcome) hstep)
      | env e =>
          exact False.elim
            (smallDeclStep_env_ne_ffiError env dstb e dcsa
              (HolFinalEvent.mk (.extCall s) conf ws outcome) hstep)
      | expVal hctxt =>
          rename_i ctx1 scs env0 ev0 l0 p0
          have hbase : ¬ (∃ v, ev0 = .val v ∧ scs = []) ∧
              ¬ (∃ v, ev0 = .exn v ∧ scs = []) := by
            constructor
            · rintro ⟨v, rfl, rfl⟩
              exact smallDeclStep_expVal_val_nil_ne_ffiError env dstb env0 v
                l0 p0 dcsa
                (HolFinalEvent.mk (.extCall s) conf ws outcome) hstep
            · rintro ⟨v, rfl, rfl⟩
              exact smallDeclStep_expVal_exn_nil_ne_ffiError env dstb env0 v
                l0 p0 dcsa
                (HolFinalEvent.mk (.extCall s) conf ws outcome) hstep
          have hsmall :=
            smallEStep_of_smallDeclStep_expVal_abort env dstb env0 ev0 scs
              l0 p0 dcsa
              (.ffiError (HolFinalEvent.mk (.extCall s) conf ws outcome))
              hstep hbase
          have hrelStep : StepResultRel
              (.estep (env0, dstb.refs, ev0, ctx1))
              (.estep (env0, (dstb.refs, dstb.ffi), ev0, scs)) :=
            StepResultRel.estep hctxt
          obtain ⟨lnum, envEffi, hhol⟩ :=
            holStepResultRelSingleFfiError
              (ea := (env0, dstb.refs, ev0, ctx1))
              (eb := (env0, (dstb.refs, dstb.ffi), ev0, scs))
              (s := .extCall s) conf ws outcome ⟨hrelStep, hsmall⟩
          obtain ⟨_, conf', b, hconf, heaEq, hlook, hnameNe⟩ :=
            (holEstepToEffi (env0, dstb.refs, ev0, ctx1) s conf ws lnum
              envEffi dstb.refs ctx1.tail).mp hhol
          simp only [Prod.mk.injEq, true_and] at heaEq
          rcases heaEq with ⟨_, hevEq, hcsEq⟩
          have hdrefs : dsta.refs = dstb.refs := hdrel.1
          have hdevaEq : Deval.expVal env0 ev0 ctx1 l0 p0 =
              Deval.expVal env0 (.val (.litv (.strLit conf')))
                ((.capp (.ffi s) [.loc b lnum] [], envEffi) :: ctx1.tail)
                l0 p0 := by
            rw [hevEq, hcsEq, List.tail_cons]
          refine ⟨lnum, envEffi, ctx1.tail, l0, p0, ?_⟩
          rw [hdevaEq]
          apply (holDstepToDffi env dsta _ dcsa dsta s conf ws lnum
            envEffi ctx1.tail l0 p0 dcsa).mpr
          refine ⟨env0, conf', b, rfl, rfl, rfl, hconf, ?_, hnameNe⟩
          rw [hdrefs]
          exact hlook

abbrev PairRel :
    (Store Value × AppResult) → (Store Value × Result Value Value) → Prop :=
  fun p q => p.1 = q.1 ∧ ResultRel p.2 q.2

def resMap : AppResult → Result Value Value
  | .rval v => .val v
  | .rraise v => .err (.raise v)

@[simp] theorem resMap_rval (v : Value) : resMap (.rval v) = .val v := rfl

@[simp] theorem resMap_rraise (v : Value) :
    resMap (.rraise v) = .err (.raise v) := rfl

private theorem appBoundsFailure_rel {σ : Type} (st : Store Value)
    (ffi : HolFfiState σ) (isUnsafe : Bool) :
    Option.map (fun p => (p.1, resMap p.2)) (appBoundsFailure st isUnsafe) =
      Option.map (fun p => (p.1.1, p.2))
        (boundsFailure (st, ffi) isUnsafe) := by
  unfold appBoundsFailure boundsFailure
  cases isUnsafe with
  | false => simp [resMap]
  | true => simp

private theorem appReadIndexed_rel {σ α : Type} (st : Store Value)
    (ffi : HolFfiState σ) (isUnsafe : Bool) (items : List α)
    (index : Int) (toValue : α → Value) :
    Option.map (fun p => (p.1, resMap p.2))
      (appReadIndexed st isUnsafe items index toValue) =
      Option.map (fun p => (p.1.1, p.2))
        (readIndexed (st, ffi) isUnsafe items index toValue) := by
  unfold appReadIndexed readIndexed
  split_ifs with hi
  · exact appBoundsFailure_rel st ffi isUnsafe
  · cases hget : items[index.toNat]? with
    | none => exact appBoundsFailure_rel st ffi isUnsafe
    | some value => simp [resMap]

private theorem appUpdateIndexed_rel {σ α : Type} (st : Store Value)
    (ffi : HolFfiState σ) (isUnsafe : Bool) (address : Nat)
    (items : List α) (index : Int) (value : α)
    (asStore : List α → StoreValue Value) :
    Option.map (fun p => (p.1, resMap p.2))
      (appUpdateIndexed st isUnsafe address items index value asStore) =
      Option.map (fun p => (p.1.1, p.2))
        (updateIndexed (st, ffi) isUnsafe address items index value asStore) := by
  unfold appUpdateIndexed updateIndexed
  split_ifs with hb
  · exact appBoundsFailure_rel st ffi isUnsafe
  · cases hs : storeAssign address (asStore (items.set index.toNat value)) st with
    | none => simp
    | some store => simp [resMap]

@[simp] private theorem resultRel_rval_iff (v : Value)
    (r : Result Value Value) :
    ResultRel (.rval v) r ↔ .val v = r := by
  cases r with
  | val w =>
      constructor
      · intro h
        cases h
        rfl
      · intro h
        cases h
        exact ResultRel.rval v
  | err e =>
      cases e with
      | raise w =>
          constructor
          · intro h
            cases h
          · intro h
            cases h
      | abort a =>
          constructor
          · intro h
            cases h
          · intro h
            cases h

@[simp] private theorem resultRel_rraise_iff (v : Value)
    (r : Result Value Value) :
    ResultRel (.rraise v) r ↔ .err (.raise v) = r := by
  cases r with
  | val w =>
      constructor
      · intro h
        cases h
      · intro h
        cases h
  | err e =>
      cases e with
      | raise w =>
          constructor
          · intro h
            cases h
            rfl
          · intro h
            cases h
            exact ResultRel.rraise v
      | abort a =>
          constructor
          · intro h
            cases h
          · intro h
            cases h

set_option linter.unusedSimpArgs false in
private theorem optionRel_pairRel_iff_eq
    (a : Option (Store Value × AppResult))
    (b : Option (Store Value × Result Value Value)) :
    optionRel PairRel a b ↔
      Option.map (fun p => (p.1, resMap p.2)) a = b := by
  cases a with
  | none =>
      cases b with
      | none => simp [optionRel]
      | some q =>
          rcases q with ⟨store, res⟩
          cases res with
          | val v => simp [optionRel]
          | err e =>
              cases e with
              | raise v => simp [optionRel]
              | abort a => simp [optionRel]
  | some p =>
      rcases p with ⟨store, r⟩
      cases r with
      | rval v =>
          cases b with
          | none => simp [optionRel]
          | some q =>
              rcases q with ⟨store', res⟩
              cases res with
              | val w =>
                  simp [optionRel, PairRel, resMap, Prod.mk.injEq,
                    resultRel_rval_iff, eq_comm]
              | err e =>
                  cases e with
                  | raise w =>
                      simp [optionRel, PairRel, resMap, Prod.mk.injEq,
                        resultRel_rval_iff]
                  | abort a =>
                      simp [optionRel, PairRel, resMap, Prod.mk.injEq,
                        resultRel_rval_iff]
      | rraise v =>
          cases b with
          | none => simp [optionRel]
          | some q =>
              rcases q with ⟨store', res⟩
              cases res with
              | val w =>
                  simp [optionRel, PairRel, resMap, Prod.mk.injEq,
                    resultRel_rraise_iff, eq_comm]
              | err e =>
                  cases e with
                  | raise w =>
                      simp [optionRel, PairRel, resMap, Prod.mk.injEq,
                        resultRel_rraise_iff]
                  | abort a =>
                      simp [optionRel, PairRel, resMap, Prod.mk.injEq,
                        resultRel_rraise_iff]

private theorem thunkOpStore_rel_thunkOp {σ : Type}
    (st : Store Value) (ffi : HolFfiState σ) (th : ThunkOp) (vs : List Value) :
    optionRel PairRel (thunkOpStore st th vs)
      (Option.map (fun p => (p.1.1, p.2)) (thunkOp (st, ffi) th vs)) := by
  cases th with
  | allocThunk mode =>
      cases vs with
      | nil => simp [thunkOpStore, thunkOp, optionRel]
      | cons v rest =>
          cases rest with
          | nil =>
              by_cases hb : badThunkUpdate mode v st
              · simp [thunkOpStore, thunkOp, optionRel, hb]
              · simp [thunkOpStore, thunkOp, optionRel, hb, PairRel]
          | cons v2 rest2 => simp [thunkOpStore, thunkOp, optionRel]
  | updateThunk mode =>
      cases vs with
      | nil => simp [thunkOpStore, thunkOp, optionRel]
      | cons v rest =>
          cases rest with
          | nil => simp [thunkOpStore, thunkOp, optionRel]
          | cons v2 rest2 =>
              cases rest2 with
              | cons _ _ => simp [thunkOpStore, thunkOp, optionRel]
              | nil =>
                  cases v with
                  | loc b index =>
                      cases b
                      · by_cases hb : badThunkUpdate mode v2 st
                        · simp [thunkOpStore, thunkOp, optionRel, hb]
                        · cases hs : storeAssign index (.thunk mode v2) st with
                          | none =>
                              simp [thunkOpStore, thunkOp, optionRel, hb, hs]
                          | some s' =>
                              simp [thunkOpStore, thunkOp, optionRel, hb, hs,
                                PairRel]
                      · simp [thunkOpStore, thunkOp, optionRel]
                  | litv l => simp [thunkOpStore, thunkOp, optionRel]
                  | conv st' vals => simp [thunkOpStore, thunkOp, optionRel]
                  | closure env n e => simp [thunkOpStore, thunkOp, optionRel]
                  | recclosure env funs n =>
                      simp [thunkOpStore, thunkOp, optionRel]
                  | vectorv vals => simp [thunkOpStore, thunkOp, optionRel]
                  | env st' id => simp [thunkOpStore, thunkOp, optionRel]
  | forceThunk => simp [thunkOpStore, thunkOp, optionRel]

local macro "doAppRelEq" : tactic =>
  `(tactic| (
    try simp only [Option.getD_some]
    repeat' first
      | simp_all [resMap, appReadIndexed, readIndexed, appUpdateIndexed,
          updateIndexed, appBoundsFailure, boundsFailure,
          appBoundsFailure_rel, appReadIndexed_rel, appUpdateIndexed_rel,
          Option.bind_eq_some_iff, Option.bind, wordsToChars, charsToWords,
          Option.some.injEq, Prod.mk.injEq]
      | split_ifs at *
      | split at *
      | split_ifs
      | split
    all_goals try simp_all [resMap, appBoundsFailure_rel,
      appReadIndexed_rel, appUpdateIndexed_rel, Option.bind_eq_some_iff,
      Option.bind, wordsToChars, charsToWords, Option.some.injEq,
      Prod.mk.injEq]
    all_goals try subst_vars
    all_goals try simp_all [resMap, Prod.mk.injEq]
    all_goals try grind))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
private theorem doAppStore_rel_basic {σ : Type} (st : Store Value)
    (ffi : HolFfiState σ) (op : Op) (vs : List Value)
    (hne : ∀ s : MlString, op ≠ .ffi s) :
    Option.map (fun p => (p.1, resMap p.2)) (doAppStore st op vs) =
      Option.map (fun p => (p.1.1, p.2)) (doApp (st, ffi) op vs) := by
  cases op with
  | arith action typ =>
      simp only [doApp]
      rw [doAppStore.eq_5]
      doAppRelEq
  | fromTo ty1 ty2 =>
      by_cases h : ∃ v : Value, vs = [v]
      · rcases h with ⟨v, rfl⟩
        simp only [doApp]
        rw [doAppStore.eq_6]
        doAppRelEq
      · have hne' : ∀ v : Value, vs ≠ [v] := by
          intro v heq
          exact h ⟨v, heq⟩
        have hstore : doAppStore st (.fromTo ty1 ty2) vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hdo : doApp (st, ffi) (.fromTo ty1 ty2) vs = none := by
          cases vs with
          | nil => simp [doApp]
          | cons v rest =>
              cases rest with
              | nil => exact absurd rfl (hne' v)
              | cons w rest2 => simp [doApp]
        simp [hstore, hdo, optionRel]
  | shift ws shift amount =>
      cases ws with
      | w8 =>
          by_cases h : ∃ word : BitVec 8,
              vs = [.litv (.word8 word)]
          · rcases h with ⟨word, rfl⟩
            simp only [doApp, doAppNumericCore]
            rw [doAppStore.eq_2, doAppBasic.eq_3]
            doAppRelEq
          · have hne' : ∀ word : BitVec 8,
                vs ≠ [.litv (.word8 word)] := by
              intro word heq
              exact h ⟨word, heq⟩
            have hstore : doAppStore st (.shift .w8 shift amount) vs = none := by
              rw [doAppStore.eq_43]
              all_goals simp [hne']
            have hbasic : doAppBasic (st, ffi)
                (.shift .w8 shift amount) vs = some none := by
              rw [doAppBasic.eq_4]
              exact hne'
            simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
      | w64 =>
          by_cases h : ∃ word : BitVec 64,
              vs = [.litv (.word64 word)]
          · rcases h with ⟨word, rfl⟩
            simp only [doApp, doAppNumericCore]
            rw [doAppStore.eq_3, doAppBasic.eq_5]
            doAppRelEq
          · have hne' : ∀ word : BitVec 64,
                vs ≠ [.litv (.word64 word)] := by
              intro word heq
              exact h ⟨word, heq⟩
            have hstore : doAppStore st (.shift .w64 shift amount) vs = none := by
              rw [doAppStore.eq_43]
              all_goals simp [hne']
            have hbasic : doAppBasic (st, ffi)
                (.shift .w64 shift amount) vs = some none := by
              rw [doAppBasic.eq_6]
              exact hne'
            simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | equality =>
      by_cases h : ∃ v1 v2 : Value, vs = [v1, v2]
      · rcases h with ⟨v1, v2, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_4, doAppBasic.eq_7]
        doAppRelEq
      · have hne' : ∀ v1 v2 : Value, vs ≠ [v1, v2] := by
          intro v1 v2 heq
          exact h ⟨v1, v2, heq⟩
        have hstore : doAppStore st .equality vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .equality vs = some none := by
          rw [doAppBasic.eq_8]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | test test typ =>
      by_cases h : ∃ v1 v2 : Value, vs = [v1, v2]
      · rcases h with ⟨v1, v2, rfl⟩
        simp only [doApp]
        rw [doAppStore.eq_7]
        doAppRelEq
      · have hne' : ∀ v1 v2 : Value, vs ≠ [v1, v2] := by
          intro v1 v2 heq
          exact h ⟨v1, v2, heq⟩
        have hstore : doAppStore st (.test test typ) vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hdo : doApp (st, ffi) (.test test typ) vs = none := by
          cases vs with
          | nil => simp [doApp]
          | cons v1 rest =>
              cases rest with
              | nil => simp [doApp]
              | cons v2 rest2 =>
                  cases rest2 with
                  | nil => exact absurd rfl (hne' v1 v2)
                  | cons v3 rest3 => simp [doApp]
        simp [hstore, hdo, optionRel]
  | opapp =>
      have hstore : doAppStore st .opapp vs = none := by
        rw [doAppStore.eq_43]
        all_goals simp
      have hbasic : doAppBasic (st, ffi) .opapp vs = none := by
        rw [doAppBasic.eq_78]
        all_goals simp
      simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | opassign =>
      by_cases h : ∃ (a : Bool) (lnum : Nat) (v : Value),
          vs = [.loc a lnum, v]
      · rcases h with ⟨a, lnum, v, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_8, doAppBasic.eq_9]
        doAppRelEq
      · have hne' : ∀ (a : Bool) (lnum : Nat) (v : Value),
            vs ≠ [.loc a lnum, v] := by
          intro a lnum v heq
          exact h ⟨a, lnum, v, heq⟩
        have hstore : doAppStore st .opassign vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .opassign vs = some none := by
          rw [doAppBasic.eq_10]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | opref =>
      by_cases h : ∃ v : Value, vs = [v]
      · rcases h with ⟨v, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_9, doAppBasic.eq_11]
        doAppRelEq
      · have hne' : ∀ v : Value, vs ≠ [v] := by
          intro v heq
          exact h ⟨v, heq⟩
        have hstore : doAppStore st .opref vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .opref vs = some none := by
          rw [doAppBasic.eq_12]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | opderef =>
      by_cases h : ∃ (a : Bool) (n : Nat), vs = [.loc a n]
      · rcases h with ⟨a, n, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_10, doAppBasic.eq_13]
        doAppRelEq
      · have hne' : ∀ (a : Bool) (n : Nat), vs ≠ [.loc a n] := by
          intro a n heq
          exact h ⟨a, n, heq⟩
        have hstore : doAppStore st .opderef vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .opderef vs = some none := by
          rw [doAppBasic.eq_14]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | aw8alloc =>
      by_cases h : ∃ (n : Int) (w : BitVec 8),
          vs = [.litv (.intLit n), .litv (.word8 w)]
      · rcases h with ⟨n, w, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_11, doAppBasic.eq_15]
        doAppRelEq
      · have hne' : ∀ (n : Int) (w : BitVec 8),
            vs ≠ [.litv (.intLit n), .litv (.word8 w)] := by
          intro n w heq
          exact h ⟨n, w, heq⟩
        have hstore : doAppStore st .aw8alloc vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .aw8alloc vs = some none := by
          rw [doAppBasic.eq_16]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | aw8sub =>
      by_cases h : ∃ (a : Bool) (lnum : Nat) (i : Int),
          vs = [.loc a lnum, .litv (.intLit i)]
      · rcases h with ⟨a, lnum, i, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_12, doAppBasic.eq_17]
        doAppRelEq
      · have hne' : ∀ (a : Bool) (lnum : Nat) (i : Int),
            vs ≠ [.loc a lnum, .litv (.intLit i)] := by
          intro a lnum i heq
          exact h ⟨a, lnum, i, heq⟩
        have hstore : doAppStore st .aw8sub vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .aw8sub vs = some none := by
          rw [doAppBasic.eq_18]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | aw8subUnsafe =>
      by_cases h : ∃ (a : Bool) (lnum : Nat) (i : Int),
          vs = [.loc a lnum, .litv (.intLit i)]
      · rcases h with ⟨a, lnum, i, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_13, doAppBasic.eq_19]
        doAppRelEq
      · have hne' : ∀ (a : Bool) (lnum : Nat) (i : Int),
            vs ≠ [.loc a lnum, .litv (.intLit i)] := by
          intro a lnum i heq
          exact h ⟨a, lnum, i, heq⟩
        have hstore : doAppStore st .aw8subUnsafe vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .aw8subUnsafe vs = some none := by
          rw [doAppBasic.eq_20]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | aw8length =>
      by_cases h : ∃ (a : Bool) (n : Nat), vs = [.loc a n]
      · rcases h with ⟨a, n, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_14, doAppBasic.eq_21]
        doAppRelEq
      · have hne' : ∀ (a : Bool) (n : Nat), vs ≠ [.loc a n] := by
          intro a n heq
          exact h ⟨a, n, heq⟩
        have hstore : doAppStore st .aw8length vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .aw8length vs = some none := by
          rw [doAppBasic.eq_22]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | aw8update =>
      by_cases h : ∃ (a : Bool) (lnum : Nat) (i : Int) (w : BitVec 8),
          vs = [.loc a lnum, .litv (.intLit i), .litv (.word8 w)]
      · rcases h with ⟨a, lnum, i, w, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_15, doAppBasic.eq_23]
        doAppRelEq
      · have hne' : ∀ (a : Bool) (lnum : Nat) (i : Int) (w : BitVec 8),
            vs ≠ [.loc a lnum, .litv (.intLit i), .litv (.word8 w)] := by
          intro a lnum i w heq
          exact h ⟨a, lnum, i, w, heq⟩
        have hstore : doAppStore st .aw8update vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .aw8update vs = some none := by
          rw [doAppBasic.eq_24]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | aw8updateUnsafe =>
      by_cases h : ∃ (a : Bool) (lnum : Nat) (i : Int) (w : BitVec 8),
          vs = [.loc a lnum, .litv (.intLit i), .litv (.word8 w)]
      · rcases h with ⟨a, lnum, i, w, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_16, doAppBasic.eq_25]
        doAppRelEq
      · have hne' : ∀ (a : Bool) (lnum : Nat) (i : Int) (w : BitVec 8),
            vs ≠ [.loc a lnum, .litv (.intLit i), .litv (.word8 w)] := by
          intro a lnum i w heq
          exact h ⟨a, lnum, i, w, heq⟩
        have hstore : doAppStore st .aw8updateUnsafe vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .aw8updateUnsafe vs = some none := by
          rw [doAppBasic.eq_26]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | copyStrStr =>
      by_cases h : ∃ (str : MlString) (off len : Int),
          vs = [.litv (.strLit str), .litv (.intLit off),
            .litv (.intLit len)]
      · rcases h with ⟨str, off, len, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_17, doAppBasic.eq_27]
        doAppRelEq
      · have hne' : ∀ (str : MlString) (off len : Int),
            vs ≠ [.litv (.strLit str), .litv (.intLit off),
              .litv (.intLit len)] := by
          intro str off len heq
          exact h ⟨str, off, len, heq⟩
        have hstore : doAppStore st .copyStrStr vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .copyStrStr vs = some none := by
          rw [doAppBasic.eq_28]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | copyStrAw8 =>
      by_cases h : ∃ (str : MlString) (off len : Int) (a : Bool)
          (dst : Nat) (dstoff : Int),
          vs = [.litv (.strLit str), .litv (.intLit off),
            .litv (.intLit len), .loc a dst, .litv (.intLit dstoff)]
      · rcases h with ⟨str, off, len, a, dst, dstoff, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_18, doAppBasic.eq_29]
        doAppRelEq
      · have hne' : ∀ (str : MlString) (off len : Int) (a : Bool)
            (dst : Nat) (dstoff : Int),
            vs ≠ [.litv (.strLit str), .litv (.intLit off),
              .litv (.intLit len), .loc a dst, .litv (.intLit dstoff)] := by
          intro str off len a dst dstoff heq
          exact h ⟨str, off, len, a, dst, dstoff, heq⟩
        have hstore : doAppStore st .copyStrAw8 vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .copyStrAw8 vs = some none := by
          rw [doAppBasic.eq_30]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | copyAw8Str =>
      by_cases h : ∃ (a : Bool) (src : Nat) (off len : Int),
          vs = [.loc a src, .litv (.intLit off), .litv (.intLit len)]
      · rcases h with ⟨a, src, off, len, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_19, doAppBasic.eq_31]
        doAppRelEq
      · have hne' : ∀ (a : Bool) (src : Nat) (off len : Int),
            vs ≠ [.loc a src, .litv (.intLit off), .litv (.intLit len)] := by
          intro a src off len heq
          exact h ⟨a, src, off, len, heq⟩
        have hstore : doAppStore st .copyAw8Str vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .copyAw8Str vs = some none := by
          rw [doAppBasic.eq_32]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | copyAw8Aw8 =>
      by_cases h : ∃ (a : Bool) (src : Nat) (off len : Int) (a' : Bool)
          (dst : Nat) (dstoff : Int),
          vs = [.loc a src, .litv (.intLit off), .litv (.intLit len),
            .loc a' dst, .litv (.intLit dstoff)]
      · rcases h with ⟨a, src, off, len, a', dst, dstoff, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_20, doAppBasic.eq_33]
        doAppRelEq
      · have hne' : ∀ (a : Bool) (src : Nat) (off len : Int) (a' : Bool)
            (dst : Nat) (dstoff : Int),
            vs ≠ [.loc a src, .litv (.intLit off), .litv (.intLit len),
              .loc a' dst, .litv (.intLit dstoff)] := by
          intro a src off len a' dst dstoff heq
          exact h ⟨a, src, off, len, a', dst, dstoff, heq⟩
        have hstore : doAppStore st .copyAw8Aw8 vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .copyAw8Aw8 vs = some none := by
          rw [doAppBasic.eq_34]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | xorAw8StrUnsafe =>
      by_cases h : ∃ (a : Bool) (dst : Nat) (strArg : MlString),
          vs = [.loc a dst, .litv (.strLit strArg)]
      · rcases h with ⟨a, dst, strArg, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_21, doAppBasic.eq_35]
        doAppRelEq
      · have hne' : ∀ (a : Bool) (dst : Nat) (strArg : MlString),
            vs ≠ [.loc a dst, .litv (.strLit strArg)] := by
          intro a dst strArg heq
          exact h ⟨a, dst, strArg, heq⟩
        have hstore : doAppStore st .xorAw8StrUnsafe vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .xorAw8StrUnsafe vs = some none := by
          rw [doAppBasic.eq_36]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | implode =>
      by_cases h : ∃ v : Value, vs = [v]
      · rcases h with ⟨v, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_22, doAppBasic.eq_37]
        doAppRelEq
      · have hne' : ∀ v : Value, vs ≠ [v] := by
          intro v heq
          exact h ⟨v, heq⟩
        have hstore : doAppStore st .implode vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .implode vs = some none := by
          rw [doAppBasic.eq_38]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | explode =>
      by_cases h : ∃ str : MlString, vs = [.litv (.strLit str)]
      · rcases h with ⟨str, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_23, doAppBasic.eq_39]
        doAppRelEq
        simp [Function.comp_def]
      · have hne' : ∀ str : MlString, vs ≠ [.litv (.strLit str)] := by
          intro str heq
          exact h ⟨str, heq⟩
        have hstore : doAppStore st .explode vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .explode vs = some none := by
          rw [doAppBasic.eq_40]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | strsub =>
      by_cases h : ∃ (str : MlString) (i : Int),
          vs = [.litv (.strLit str), .litv (.intLit i)]
      · rcases h with ⟨str, i, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_24, doAppBasic.eq_41]
        doAppRelEq
      · have hne' : ∀ (str : MlString) (i : Int),
            vs ≠ [.litv (.strLit str), .litv (.intLit i)] := by
          intro str i heq
          exact h ⟨str, i, heq⟩
        have hstore : doAppStore st .strsub vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .strsub vs = some none := by
          rw [doAppBasic.eq_42]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | strlen =>
      by_cases h : ∃ str : MlString, vs = [.litv (.strLit str)]
      · rcases h with ⟨str, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_25, doAppBasic.eq_43]
        doAppRelEq
      · have hne' : ∀ str : MlString, vs ≠ [.litv (.strLit str)] := by
          intro str heq
          exact h ⟨str, heq⟩
        have hstore : doAppStore st .strlen vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .strlen vs = some none := by
          rw [doAppBasic.eq_44]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | strcat =>
      by_cases h : ∃ v : Value, vs = [v]
      · rcases h with ⟨v, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_26, doAppBasic.eq_45]
        doAppRelEq
      · have hne' : ∀ v : Value, vs ≠ [v] := by
          intro v heq
          exact h ⟨v, heq⟩
        have hstore : doAppStore st .strcat vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .strcat vs = some none := by
          rw [doAppBasic.eq_46]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | vfromList =>
      by_cases h : ∃ v : Value, vs = [v]
      · rcases h with ⟨v, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_27, doAppBasic.eq_47]
        doAppRelEq
      · have hne' : ∀ v : Value, vs ≠ [v] := by
          intro v heq
          exact h ⟨v, heq⟩
        have hstore : doAppStore st .vfromList vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .vfromList vs = some none := by
          rw [doAppBasic.eq_48]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | vsub =>
      by_cases h : ∃ (items : List Value) (i : Int),
          vs = [.vectorv items, .litv (.intLit i)]
      · rcases h with ⟨items, i, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_28, doAppBasic.eq_49]
        doAppRelEq
      · have hne' : ∀ (items : List Value) (i : Int),
            vs ≠ [.vectorv items, .litv (.intLit i)] := by
          intro items i heq
          exact h ⟨items, i, heq⟩
        have hstore : doAppStore st .vsub vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .vsub vs = some none := by
          rw [doAppBasic.eq_50]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | vsubUnsafe =>
      by_cases h : ∃ (items : List Value) (i : Int),
          vs = [.vectorv items, .litv (.intLit i)]
      · rcases h with ⟨items, i, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_29, doAppBasic.eq_51]
        doAppRelEq
      · have hne' : ∀ (items : List Value) (i : Int),
            vs ≠ [.vectorv items, .litv (.intLit i)] := by
          intro items i heq
          exact h ⟨items, i, heq⟩
        have hstore : doAppStore st .vsubUnsafe vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .vsubUnsafe vs = some none := by
          rw [doAppBasic.eq_52]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | vlength =>
      by_cases h : ∃ items : List Value, vs = [.vectorv items]
      · rcases h with ⟨items, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_30, doAppBasic.eq_53]
        doAppRelEq
      · have hne' : ∀ items : List Value, vs ≠ [.vectorv items] := by
          intro items heq
          exact h ⟨items, heq⟩
        have hstore : doAppStore st .vlength vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .vlength vs = some none := by
          rw [doAppBasic.eq_54]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | aalloc =>
      by_cases h : ∃ (n : Int) (v : Value),
          vs = [.litv (.intLit n), v]
      · rcases h with ⟨n, v, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_31, doAppBasic.eq_55]
        doAppRelEq
      · have hne' : ∀ (n : Int) (v : Value),
            vs ≠ [.litv (.intLit n), v] := by
          intro n v heq
          exact h ⟨n, v, heq⟩
        have hstore : doAppStore st .aalloc vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .aalloc vs = some none := by
          rw [doAppBasic.eq_56]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | aallocEmpty =>
      by_cases h : vs = [.conv none []]
      · subst h
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_32, doAppBasic.eq_57]
        doAppRelEq
      · have hne' : vs ≠ [.conv none []] := h
        have hstore : doAppStore st .aallocEmpty vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .aallocEmpty vs = some none := by
          rw [doAppBasic.eq_58]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | aallocFixed =>
      simp only [doApp, doAppNumericCore]
      rw [doAppStore.eq_33, doAppBasic.eq_59]
      doAppRelEq
  | asub =>
      by_cases h : ∃ (a : Bool) (lnum : Nat) (i : Int),
          vs = [.loc a lnum, .litv (.intLit i)]
      · rcases h with ⟨a, lnum, i, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_34, doAppBasic.eq_60]
        doAppRelEq
      · have hne' : ∀ (a : Bool) (lnum : Nat) (i : Int),
            vs ≠ [.loc a lnum, .litv (.intLit i)] := by
          intro a lnum i heq
          exact h ⟨a, lnum, i, heq⟩
        have hstore : doAppStore st .asub vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .asub vs = some none := by
          rw [doAppBasic.eq_61]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | alength =>
      by_cases h : ∃ (a : Bool) (n : Nat), vs = [.loc a n]
      · rcases h with ⟨a, n, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_36, doAppBasic.eq_64]
        doAppRelEq
      · have hne' : ∀ (a : Bool) (n : Nat), vs ≠ [.loc a n] := by
          intro a n heq
          exact h ⟨a, n, heq⟩
        have hstore : doAppStore st .alength vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .alength vs = some none := by
          rw [doAppBasic.eq_65]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | aupdate =>
      by_cases h : ∃ (a : Bool) (lnum : Nat) (i : Int) (v : Value),
          vs = [.loc a lnum, .litv (.intLit i), v]
      · rcases h with ⟨a, lnum, i, v, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_37, doAppBasic.eq_66]
        doAppRelEq
      · have hne' : ∀ (a : Bool) (lnum : Nat) (i : Int) (v : Value),
            vs ≠ [.loc a lnum, .litv (.intLit i), v] := by
          intro a lnum i v heq
          exact h ⟨a, lnum, i, v, heq⟩
        have hstore : doAppStore st .aupdate vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .aupdate vs = some none := by
          rw [doAppBasic.eq_67]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | asubUnsafe =>
      by_cases h : ∃ (a : Bool) (lnum : Nat) (i : Int),
          vs = [.loc a lnum, .litv (.intLit i)]
      · rcases h with ⟨a, lnum, i, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_35, doAppBasic.eq_62]
        doAppRelEq
      · have hne' : ∀ (a : Bool) (lnum : Nat) (i : Int),
            vs ≠ [.loc a lnum, .litv (.intLit i)] := by
          intro a lnum i heq
          exact h ⟨a, lnum, i, heq⟩
        have hstore : doAppStore st .asubUnsafe vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .asubUnsafe vs = some none := by
          rw [doAppBasic.eq_63]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | aupdateUnsafe =>
      by_cases h : ∃ (a : Bool) (lnum : Nat) (i : Int) (v : Value),
          vs = [.loc a lnum, .litv (.intLit i), v]
      · rcases h with ⟨a, lnum, i, v, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_38, doAppBasic.eq_68]
        doAppRelEq
      · have hne' : ∀ (a : Bool) (lnum : Nat) (i : Int) (v : Value),
            vs ≠ [.loc a lnum, .litv (.intLit i), v] := by
          intro a lnum i v heq
          exact h ⟨a, lnum, i, v, heq⟩
        have hstore : doAppStore st .aupdateUnsafe vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .aupdateUnsafe vs = some none := by
          rw [doAppBasic.eq_69]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | configGC =>
      by_cases h : ∃ (a a1 : Int),
          vs = [.litv (.intLit a), .litv (.intLit a1)]
      · rcases h with ⟨a, a1, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_39, doAppBasic.eq_70]
        doAppRelEq
      · have hne' : ∀ (a a1 : Int),
            vs ≠ [.litv (.intLit a), .litv (.intLit a1)] := by
          intro a a1 heq
          exact h ⟨a, a1, heq⟩
        have hstore : doAppStore st .configGC vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .configGC vs = some none := by
          rw [doAppBasic.eq_71]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | thunkOp th =>
      simp only [doApp, doAppNumericCore]
      rw [doAppStore.eq_42, doAppBasic.eq_75]
      simp only [Option.getD_some]
      exact (optionRel_pairRel_iff_eq _ _).mp
        (thunkOpStore_rel_thunkOp st ffi th vs)
  | listAppend =>
      by_cases h : ∃ v1 v2 : Value, vs = [v1, v2]
      · rcases h with ⟨v1, v2, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_1, doAppBasic.eq_1]
        doAppRelEq
      · have hne' : ∀ v1 v2 : Value, vs ≠ [v1, v2] := by
          intro v1 v2 heq
          exact h ⟨v1, v2, heq⟩
        have hstore : doAppStore st .listAppend vs = none := by
          rw [doAppStore.eq_43]
          all_goals simp [hne']
        have hbasic : doAppBasic (st, ffi) .listAppend vs = some none := by
          rw [doAppBasic.eq_2]
          exact hne'
        simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | ffi name =>
      exact absurd rfl (hne name)
  | eval =>
      have hstore : doAppStore st .eval vs = none := by
        rw [doAppStore.eq_43]
        all_goals simp
      have hbasic : doAppBasic (st, ffi) .eval vs = none := by
        rw [doAppBasic.eq_78]
        all_goals simp
      simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]
  | envId =>
      by_cases h1 : ∃ (a : SemEnv Value) (gen id : Nat),
          vs = [.env a (gen, id)]
      · rcases h1 with ⟨a, gen, id, rfl⟩
        simp only [doApp, doAppNumericCore]
        rw [doAppStore.eq_40, doAppBasic.eq_72]
        doAppRelEq
      · by_cases h2 : ∃ (gen id : Value),
            vs = [.conv none [gen, id]]
        · rcases h2 with ⟨gen, id, rfl⟩
          simp only [doApp, doAppNumericCore]
          rw [doAppStore.eq_41, doAppBasic.eq_73]
          doAppRelEq
        · have hne1 : ∀ (a : SemEnv Value) (gen id : Nat),
              vs ≠ [.env a (gen, id)] := by
            intro a gen id heq
            exact h1 ⟨a, gen, id, heq⟩
          have hne2 : ∀ (gen id : Value),
              vs ≠ [.conv none [gen, id]] := by
            intro gen id heq
            exact h2 ⟨gen, id, heq⟩
          have hstore : doAppStore st .envId vs = none := by
            rw [doAppStore.eq_43]
            all_goals simp [hne1, hne2]
          have hbasic : doAppBasic (st, ffi) .envId vs = some none := by
            rw [doAppBasic.eq_74]
            all_goals try exact hne1
            exact hne2
          simp [doApp, doAppNumericCore, hstore, hbasic, optionRel]

/-- HOL `do_app_rel` (`itree_semanticsEquivScript.sml:53-71`).
    Longer than 2x HOL's 18-line proof because the paired source dispatchers
    are compared clause by clause with explicit pattern and fallback cases. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "do_app_rel" 53]
theorem holDoAppRel {σ : Type} (op : Op) (st : Store Value)
    (vs : List Value) (ffi : HolFfiState σ)
    (h : ∀ s : MlString, op ≠ .ffi s) :
    optionRel PairRel (doAppStore st op vs)
      (Option.map (fun p => (p.1.1, p.2)) (doApp (st, ffi) op vs)) :=
  (optionRel_pairRel_iff_eq (doAppStore st op vs)
    (Option.map (fun p => (p.1.1, p.2)) (doApp (st, ffi) op vs))).mpr
    (doAppStore_rel_basic st ffi op vs h)

private theorem ctxtRel_cons {α : Type} (frame1 : CtxtFrame)
    (frame2 : SmallCtxtFrame) (env : α)
    (cs1 : List (CtxtFrame × α)) (cs2 : List (SmallCtxtFrame × α))
    (hframe : CtxtFrameRel frame1 frame2) (h : ctxtRel cs1 cs2) :
    ctxtRel ((frame1, env) :: cs1) ((frame2, env) :: cs2) := by
  unfold ctxtRel at h ⊢
  exact List.Forall₂.cons ⟨hframe, rfl⟩ h

private theorem optionRel_PairRel_cases
    (a : Option (Store Value × AppResult))
    (b : Option (Store Value × Result Value Value))
    (h : optionRel PairRel a b) :
    (a = none ∧ b = none) ∨
    (∃ (s : Store Value) (v : Value),
      a = some (s, .rval v) ∧ b = some (s, .val v)) ∨
    ∃ (s : Store Value) (v : Value),
      a = some (s, .rraise v) ∧ b = some (s, .err (.raise v)) := by
  cases a with
  | none =>
      cases b with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some q =>
          rcases q with ⟨s, res⟩
          cases res with
          | val v => simp [optionRel] at h
          | err e =>
              cases e with
              | raise v => simp [optionRel] at h
              | abort a => simp [optionRel] at h
  | some p =>
      rcases p with ⟨s, r⟩
      cases b with
      | none => simp [optionRel] at h
      | some q =>
          rcases q with ⟨s', res⟩
          simp only [optionRel] at h
          rcases h with ⟨rfl, hrel⟩
          cases r with
          | rval v =>
              cases res with
              | val w =>
                  cases hrel
                  exact Or.inr (Or.inl ⟨s, v, rfl, rfl⟩)
              | err e =>
                  cases e with
                  | raise w => cases hrel
                  | abort a => cases hrel
          | rraise v =>
              cases res with
              | val w => cases hrel
              | err e =>
                  cases e with
                  | raise w =>
                      cases hrel
                      exact Or.inr (Or.inr ⟨s, v, rfl, rfl⟩)
                  | abort a => cases hrel

private theorem option_map_proj_none {σ : Type}
    (res : Option (BasicAppResult σ)) :
    Option.map (fun p => (p.1.1, p.2)) res = none → res = none := by
  cases res with
  | none =>
      intro _
      rfl
  | some p =>
      rcases p with ⟨⟨store, ffi⟩, r⟩
      intro h
      simp at h

private theorem option_map_proj_some {σ : Type}
    (res : Option (BasicAppResult σ)) (store : Store Value)
    (r : Result Value Value) :
    Option.map (fun p => (p.1.1, p.2)) res = some (store, r) →
    ∃ ffi : HolFfiState σ, res = some ((store, ffi), r) := by
  cases res with
  | none =>
      intro h
      simp at h
  | some p =>
      rcases p with ⟨⟨store', ffi⟩, r'⟩
      intro h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨ffi, rfl⟩

/-- HOL `application_rel` (`itree_semanticsEquivScript.sml:73-121`).
    Longer than 2x HOL's 40-line proof because the getOpClass branches and
    the related doApp result cases are spelled out explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "application_rel" 73]
theorem holApplicationRel {α : Type} (op : Op) (cs1 : List Ctxt)
    (cs2 : List SmallCtxt) (env : SemEnv Value) (st : Store Value)
    (vs : List Value) (ffi : HolFfiState α)
    (h : (∀ s : MlString, op ≠ .ffi s) ∧ ctxtRel cs1 cs2) :
    StepResultRel (holApplication op env st vs cs1)
      (smallApplication op env (st, ffi) vs cs2) := by
  rcases h with ⟨hne, hctxt⟩
  have hdoapp := holDoAppRel op st vs ffi hne
  have hnotffi : ¬ ∃ n : MlString, op = .ffi n := by
    rintro ⟨n, hEq⟩
    exact hne n hEq
  cases hc : getOpClass op with
  | funApp =>
      simp only [holApplicationThm, holCmlApplicationThm, hc]
      simp only [ite_true]
      cases hdo : doOpApp vs with
      | none =>
          simp only
          exact StepResultRel.etype_error
      | some p =>
          rcases p with ⟨env', e⟩
          simp only
          exact StepResultRel.estep hctxt
  | force =>
      simp only [holApplicationThm, holCmlApplicationThm, hc]
      simp only [ite_eq_right (by decide : ¬ (OpClass.force = OpClass.funApp)),
        ite_eq_right hnotffi]
      cases vs with
      | nil =>
          simp only
          exact StepResultRel.etype_error
      | cons v rest =>
          cases rest with
          | cons _ _ =>
              simp only
              exact StepResultRel.etype_error
          | nil =>
              cases v with
              | litv l =>
                  simp only
                  exact StepResultRel.etype_error
              | conv st vals =>
                  simp only
                  exact StepResultRel.etype_error
              | closure env' n e =>
                  simp only
                  exact StepResultRel.etype_error
              | recclosure env' funs n =>
                  simp only
                  exact StepResultRel.etype_error
              | vectorv vals =>
                  simp only
                  exact StepResultRel.etype_error
              | env st' id =>
                  simp only
                  exact StepResultRel.etype_error
              | loc b n =>
                  cases hd : destThunk [.loc b n] st with
                  | badRef =>
                      simp only [hd]
                      exact StepResultRel.etype_error
                  | notThunk =>
                      simp only [hd]
                      exact StepResultRel.etype_error
                  | isThunk mode val =>
                      cases mode with
                      | evaluated =>
                          simp only [hd, holReturn]
                          exact StepResultRel.estep hctxt
                      | notEvaluated =>
                          have hctxt' : ctxtRel
                              (((.capp .opapp [.conv none []] [],
                                env) :: ((.cforce n, env) :: cs1)))
                              (((.capp .opapp [.conv none []] () [],
                                env) :: ((.cforce n, env) :: cs2))) :=
                            ctxtRel_cons _ _ env _ _
                              (CtxtFrameRel.capp .opapp [.conv none []] [])
                              (ctxtRel_cons _ _ env _ _
                                (CtxtFrameRel.cforce n) hctxt)
                          simp only [hd, holReturn]
                          exact StepResultRel.estep hctxt'
  | evalOp =>
      simp only [holApplicationThm, holCmlApplicationThm, hc]
      simp only [ite_eq_right (by decide : ¬ (OpClass.evalOp = OpClass.funApp)),
        ite_eq_right hnotffi]
      rcases optionRel_PairRel_cases _ _ hdoapp with
        ⟨hleft, hright⟩ | ⟨s, v, hleft, hright⟩ |
          ⟨s, v, hleft, hright⟩
      · rw [hleft]
        have hdo := option_map_proj_none _ hright
        rw [hdo]
        simp only
        exact StepResultRel.etype_error
      · rw [hleft]
        obtain ⟨ffi', hdo⟩ := option_map_proj_some _ s (.val v) hright
        rw [hdo]
        simp only [holReturn, smallReturn]
        exact StepResultRel.estep hctxt
      · rw [hleft]
        obtain ⟨ffi', hdo⟩ := option_map_proj_some _ s (.err (.raise v)) hright
        rw [hdo]
        simp only
        exact StepResultRel.estep hctxt
  | simple =>
      simp only [holApplicationThm, holCmlApplicationThm, hc]
      simp only [ite_eq_right (by decide : ¬ (OpClass.simple = OpClass.funApp)),
        ite_eq_right hnotffi]
      rcases optionRel_PairRel_cases _ _ hdoapp with
        ⟨hleft, hright⟩ | ⟨s, v, hleft, hright⟩ |
          ⟨s, v, hleft, hright⟩
      · rw [hleft]
        have hdo := option_map_proj_none _ hright
        rw [hdo]
        simp only
        exact StepResultRel.etype_error
      · rw [hleft]
        obtain ⟨ffi', hdo⟩ := option_map_proj_some _ s (.val v) hright
        rw [hdo]
        simp only [holReturn, smallReturn]
        exact StepResultRel.estep hctxt
      · rw [hleft]
        obtain ⟨ffi', hdo⟩ := option_map_proj_some _ s (.err (.raise v)) hright
        rw [hdo]
        simp only
        exact StepResultRel.estep hctxt

private theorem application_step_result_rel_single {α : Type}
    (op : Op) (env : SemEnv Value) (st : Store Value)
    (vs : List Value) (cs1 : List Ctxt) (cs2 : List SmallCtxt)
    (ffi : HolFfiState α)
    (hctxt : ctxtRel cs1 cs2)
    (hnot : ¬ (isEffi (holApplication op env st vs cs1) = true)) :
    StepResultRel (holApplication op env st vs cs1)
      (smallApplication op env (st, ffi) vs cs2) ∧
      ∀ ffi' : HolFfiState α,
        getFfi (smallApplication op env (st, ffi) vs cs2) = some ffi' →
          ffi = ffi' := by
  by_cases hex : ∃ s : MlString, op = .ffi s
  · rcases hex with ⟨s, rfl⟩
    rcases holApplicationFfiResults s env st vs cs1 with
      htype | hstep | ⟨conf, ws, lnum, heffi⟩
    · have hsmall :=
        (holApplicationRelFfiTypeError s env st vs cs1 ffi cs2).mp htype
      refine ⟨?_, ?_⟩
      · rw [htype, hsmall]
        exact StepResultRel.etype_error
      · intro ffi' hget
        rw [hsmall] at hget
        simp [getFfi] at hget
    · have hsmall :=
        (holApplicationRelFfiStep s env st vs cs1 (.conv none []) ffi cs2).mp
          hstep
      refine ⟨?_, ?_⟩
      · rw [hstep, hsmall]
        exact StepResultRel.estep hctxt
      · intro ffi' hget
        rw [hsmall] at hget
        simpa [getFfi] using hget
    · exfalso
      apply hnot
      rw [heffi]
      rfl
  · have hne : ∀ s : MlString, op ≠ .ffi s := by
      intro s heq
      exact hex ⟨s, heq⟩
    have hrel := holApplicationRel op cs1 cs2 env st vs ffi ⟨hne, hctxt⟩
    refine ⟨hrel, ?_⟩
    intro ffi' hget
    cases hres : smallApplication op env (st, ffi) vs cs2 with
    | estuck => simp [getFfi, hres] at hget
    | eabort a => simp [getFfi, hres] at hget
    | estep p =>
        rcases p with ⟨env', s', ev', cs'⟩
        rcases s' with ⟨st', ffi''⟩
        have hun := holApplicationFfiUnchanged op env st ffi vs cs2 env'
          st' ffi'' ev' cs' ⟨hne, hres⟩
        rw [hres] at hget
        simp [getFfi] at hget
        rw [hun]
        exact hget

private theorem stepResultRel_single_exn {α : Type}
    (env : SemEnv Value) (st : Store Value) (ffi : HolFfiState α)
    (v : Value) (cs1 : List Ctxt) (cs2 : List SmallCtxt)
    (hctxt : ctxtRel cs1 cs2) :
    StepResultRel (holEstep (env, st, .exn v, cs1))
        (smallEStep (env, (st, ffi), .exn v, cs2)) ∧
      ∀ (ffi' : HolFfiState α),
        getFfi (smallEStep (env, (st, ffi), .exn v, cs2)) = some ffi' →
          getFfi (.estep (env, (st, ffi), .exn v, cs2)) = some ffi' := by
  cases cs2 with
  | nil =>
      have hcs1 : cs1 = [] := by
        unfold ctxtRel at hctxt
        cases cs1 with
        | nil => rfl
        | cons _ _ => cases hctxt
      rw [hcs1]
      refine ⟨?_, ?_⟩
      · simp only [holEstep, smallEStep, holExnContinue]
        exact StepResultRel.edone
      · intro ffi' hget
        have hfalse : False := by
          simp [smallEStep, getFfi] at hget
        exact hfalse.elim
  | cons head2 rest2 =>
      cases cs1 with
      | nil =>
          unfold ctxtRel at hctxt
          cases hctxt
      | cons head1 rest1 =>
          rcases head1 with ⟨f1, e1⟩
          rcases head2 with ⟨f2, e2⟩
          unfold ctxtRel at hctxt
          cases hctxt with
          | cons hhead htail =>
              rcases hhead with ⟨hframe, heq⟩
              subst e1
              cases hframe with
              | chandle pes =>
                  refine ⟨?_, ?_⟩
                  · simp only [holEstep, smallEStep, holExnContinue,
                      holReturn]
                    exact StepResultRel.estep
                      (ctxtRel_cons (.cmatCheck pes v)
                        (.cmatCheck () pes v) e2 rest1 rest2
                        (CtxtFrameRel.cmatCheck pes v) htail)
                  · intro ffi' hget
                    simpa [holEstep, smallEStep, holExnContinue, holReturn,
                      getFfi] using hget
              | craise =>
                  refine ⟨?_, ?_⟩
                  · simp only [holEstep, smallEStep, holExnContinue]
                    exact StepResultRel.estep htail
                  · intro ffi' hget
                    simpa [holEstep, smallEStep, holExnContinue, getFfi]
                      using hget
              | capp op vs es =>
                  refine ⟨?_, ?_⟩
                  · simp only [holEstep, smallEStep, holExnContinue]
                    exact StepResultRel.estep htail
                  · intro ffi' hget
                    simpa [holEstep, smallEStep, holExnContinue, getFfi]
                      using hget
              | cforce n =>
                  refine ⟨?_, ?_⟩
                  · simp only [holEstep, smallEStep, holExnContinue]
                    exact StepResultRel.estep htail
                  · intro ffi' hget
                    simpa [holEstep, smallEStep, holExnContinue, getFfi]
                      using hget
              | clog lop e =>
                  refine ⟨?_, ?_⟩
                  · simp only [holEstep, smallEStep, holExnContinue]
                    exact StepResultRel.estep htail
                  · intro ffi' hget
                    simpa [holEstep, smallEStep, holExnContinue, getFfi]
                      using hget
              | cif e1 e2 =>
                  refine ⟨?_, ?_⟩
                  · simp only [holEstep, smallEStep, holExnContinue]
                    exact StepResultRel.estep htail
                  · intro ffi' hget
                    simpa [holEstep, smallEStep, holExnContinue, getFfi]
                      using hget
              | cmatCheck pes v' =>
                  refine ⟨?_, ?_⟩
                  · simp only [holEstep, smallEStep, holExnContinue]
                    exact StepResultRel.estep htail
                  · intro ffi' hget
                    simpa [holEstep, smallEStep, holExnContinue, getFfi]
                      using hget
              | cmat pes v' =>
                  refine ⟨?_, ?_⟩
                  · simp only [holEstep, smallEStep, holExnContinue]
                    exact StepResultRel.estep htail
                  · intro ffi' hget
                    simpa [holEstep, smallEStep, holExnContinue, getFfi]
                      using hget
              | clet vopt e =>
                  refine ⟨?_, ?_⟩
                  · simp only [holEstep, smallEStep, holExnContinue]
                    exact StepResultRel.estep htail
                  · intro ffi' hget
                    simpa [holEstep, smallEStep, holExnContinue, getFfi]
                      using hget
              | ccon idopt vs es =>
                  refine ⟨?_, ?_⟩
                  · simp only [holEstep, smallEStep, holExnContinue]
                    exact StepResultRel.estep htail
                  · intro ffi' hget
                    simpa [holEstep, smallEStep, holExnContinue, getFfi]
                      using hget
              | ctannot ty =>
                  refine ⟨?_, ?_⟩
                  · simp only [holEstep, smallEStep, holExnContinue]
                    exact StepResultRel.estep htail
                  · intro ffi' hget
                    simpa [holEstep, smallEStep, holExnContinue, getFfi]
                      using hget
              | clannot ls =>
                  refine ⟨?_, ?_⟩
                  · simp only [holEstep, smallEStep, holExnContinue]
                    exact StepResultRel.estep htail
                  · intro ffi' hget
                    simpa [holEstep, smallEStep, holExnContinue, getFfi]
                      using hget

private theorem stepResultRel_single_val {α : Type}
    (env : SemEnv Value) (st : Store Value) (ffi : HolFfiState α)
    (v : Value) (cs1 : List Ctxt) (cs2 : List SmallCtxt)
    (hctxt : ctxtRel cs1 cs2)
    (hnot : ¬ (isEffi (holEstep (env, st, .val v, cs1)) = true)) :
    StepResultRel (holEstep (env, st, .val v, cs1))
        (smallEStep (env, (st, ffi), .val v, cs2)) ∧
      ∀ (ffi' : HolFfiState α),
        getFfi (smallEStep (env, (st, ffi), .val v, cs2)) = some ffi' →
          getFfi (.estep (env, (st, ffi), .val v, cs2)) = some ffi' := by
  cases cs2 with
  | nil =>
      have hcs1 : cs1 = [] := by
        unfold ctxtRel at hctxt
        cases cs1 with
        | nil => rfl
        | cons _ _ => cases hctxt
      rw [hcs1]
      refine ⟨?_, ?_⟩
      · simp only [holEstep, smallEStep, holContinue, smallContinue]
        exact StepResultRel.edone
      · intro ffi' hget
        have hfalse : False := by
          simp [smallEStep, smallContinue, getFfi] at hget
        exact hfalse.elim
  | cons head2 rest2 =>
      cases cs1 with
      | nil =>
          unfold ctxtRel at hctxt
          cases hctxt
      | cons head1 rest1 =>
          rcases head1 with ⟨f1, e1⟩
          rcases head2 with ⟨f2, e2⟩
          unfold ctxtRel at hctxt
          cases hctxt with
          | cons hhead htail =>
              rcases hhead with ⟨hframe, heq⟩
              subst e1
              cases hframe with
              | craise =>
                  refine ⟨?_, ?_⟩
                  · simp only [holEstep, smallEStep, holContinue,
                      smallContinue]
                    exact StepResultRel.estep htail
                  · intro ffi' hget
                    simpa [holEstep, smallEStep, holContinue, smallContinue,
                      getFfi] using hget
              | chandle pes =>
                  refine ⟨?_, ?_⟩
                  · simp only [holEstep, smallEStep, holContinue,
                      smallContinue, holReturn, smallReturn]
                    exact StepResultRel.estep htail
                  · intro ffi' hget
                    simpa [holEstep, smallEStep, holContinue, smallContinue,
                      holReturn, smallReturn, getFfi] using hget
              | capp op vs es =>
                  cases es with
                  | nil =>
                      have hnotApp : ¬ (isEffi
                          (holApplication op e2 st (v :: vs) rest1)
                            = true) := by
                        simpa [holEstep, holContinue] using hnot
                      obtain ⟨hrelApp, hffiApp⟩ :=
                        application_step_result_rel_single op e2 st (v :: vs)
                          rest1 rest2 ffi htail hnotApp
                      refine ⟨?_, ?_⟩
                      · simpa only [holEstep, smallEStep, holContinue,
                          smallContinue] using hrelApp
                      · intro ffi' hget
                        simp only [smallEStep, smallContinue] at hget
                        have heq := hffiApp ffi' hget
                        simp [getFfi, heq]
                  | cons e es' =>
                      refine ⟨?_, ?_⟩
                      · simp only [holEstep, smallEStep, holContinue,
                          smallContinue, holPush, smallPush]
                        exact StepResultRel.estep
                          (ctxtRel_cons (.capp op (v :: vs) es')
                            (.capp op (v :: vs) () es') e2 rest1 rest2
                            (CtxtFrameRel.capp op (v :: vs) es') htail)
                      · intro ffi' hget
                        simpa [holEstep, smallEStep, holContinue,
                          smallContinue, holPush, smallPush, getFfi]
                          using hget
              | cforce n =>
                  cases hd : destThunk [v] st with
                  | badRef =>
                      refine ⟨?_, ?_⟩
                      · simp only [holEstep, smallEStep, holContinue,
                          smallContinue, hd]
                        exact StepResultRel.etype_error
                      · intro ffi' hget
                        have hfalse : False := by
                          simp [smallEStep, smallContinue, hd,
                            getFfi] at hget
                        exact hfalse.elim
                  | notThunk =>
                      cases hs : storeAssign n (.thunk .evaluated v) st with
                      | none =>
                          refine ⟨?_, ?_⟩
                          · simp only [holEstep, smallEStep, holContinue,
                              smallContinue, hd, hs]
                            exact StepResultRel.etype_error
                          · intro ffi' hget
                            have hfalse : False := by
                              simp [smallEStep, smallContinue, hd, hs,
                                getFfi] at hget
                            exact hfalse.elim
                      | some s' =>
                          refine ⟨?_, ?_⟩
                          · simp only [holEstep, smallEStep, holContinue,
                              smallContinue, hd, hs, holReturn, smallReturn]
                            exact StepResultRel.estep htail
                          · intro ffi' hget
                            simpa [holEstep, smallEStep, holContinue,
                              smallContinue, hd, hs, holReturn, smallReturn,
                              getFfi] using hget
                  | isThunk mode val =>
                      refine ⟨?_, ?_⟩
                      · simp only [holEstep, smallEStep, holContinue,
                          smallContinue, hd]
                        exact StepResultRel.etype_error
                      · intro ffi' hget
                        have hfalse : False := by
                          simp [smallEStep, smallContinue, hd,
                            getFfi] at hget
                        exact hfalse.elim
              | clog l e =>
                  cases hl : doLog l v e with
                  | none =>
                      refine ⟨?_, ?_⟩
                      · simp only [holEstep, smallEStep, holContinue,
                          smallContinue, hl]
                        exact StepResultRel.etype_error
                      · intro ffi' hget
                        have hfalse : False := by
                          simp [smallEStep, smallContinue, hl, getFfi] at hget
                        exact hfalse.elim
                  | some res =>
                      cases res with
                      | exp e' =>
                          refine ⟨?_, ?_⟩
                          · simp only [holEstep, smallEStep, holContinue,
                              smallContinue, hl]
                            exact StepResultRel.estep htail
                          · intro ffi' hget
                            simpa [holEstep, smallEStep, holContinue,
                              smallContinue, hl, getFfi] using hget
                      | val v' =>
                          refine ⟨?_, ?_⟩
                          · simp only [holEstep, smallEStep, holContinue,
                              smallContinue, hl, holReturn, smallReturn]
                            exact StepResultRel.estep htail
                          · intro ffi' hget
                            simpa [holEstep, smallEStep, holContinue,
                              smallContinue, hl, holReturn, smallReturn,
                              getFfi] using hget
              | cif e1 e2 =>
                  cases hi : doIf v e1 e2 with
                  | none =>
                      refine ⟨?_, ?_⟩
                      · simp only [holEstep, smallEStep, holContinue,
                          smallContinue, hi]
                        exact StepResultRel.etype_error
                      · intro ffi' hget
                        have hfalse : False := by
                          simp [smallEStep, smallContinue, hi, getFfi] at hget
                        exact hfalse.elim
                  | some e =>
                      refine ⟨?_, ?_⟩
                      · simp only [holEstep, smallEStep, holContinue,
                          smallContinue, hi]
                        exact StepResultRel.estep htail
                      · intro ffi' hget
                        simpa [holEstep, smallEStep, holContinue,
                          smallContinue, hi, getFfi] using hget
              | cmatCheck pes errV =>
                  by_cases hc : canPmatchAll e2.c st
                      (pes.map Prod.fst) v = true
                  · refine ⟨?_, ?_⟩
                    · simp only [holEstep, smallEStep, holContinue,
                        smallContinue]
                      simp only [ite_eq_left hc]
                      exact StepResultRel.estep
                        (ctxtRel_cons (.cmat pes errV) (.cmat () pes errV)
                          e2 rest1 rest2 (CtxtFrameRel.cmat pes errV) htail)
                    · intro ffi' hget
                      simpa [holEstep, smallEStep, holContinue,
                        smallContinue, ite_eq_left hc, getFfi] using hget
                  · refine ⟨?_, ?_⟩
                    · simp only [holEstep, smallEStep, holContinue,
                        smallContinue]
                      simp only [ite_eq_right hc]
                      exact StepResultRel.etype_error
                    · intro ffi' hget
                      have hfalse : False := by
                        simp [smallEStep, smallContinue, ite_eq_right hc,
                          getFfi] at hget
                      exact hfalse.elim
              | cmat pes errV =>
                  cases pes with
                  | nil =>
                      refine ⟨?_, ?_⟩
                      · simp only [holEstep, smallEStep, holContinue,
                          smallContinue]
                        exact StepResultRel.estep htail
                      · intro ffi' hget
                        simpa [holEstep, smallEStep, holContinue,
                          smallContinue, getFfi] using hget
                  | cons pe pes =>
                      rcases pe with ⟨p, e⟩
                      by_cases hb : (patBindings p).Nodup
                      · simp only [holEstep, smallEStep, holContinue,
                          smallContinue]
                        simp only [ite_eq_left hb]
                        cases hp : pmatch e2.c st p v [] with
                        | typeError =>
                            refine ⟨?_, ?_⟩
                            · exact StepResultRel.etype_error
                            · intro ffi' hget
                              have hfalse : False := by
                                simp [getFfi] at hget
                              exact hfalse.elim
                        | noMatch =>
                            refine ⟨?_, ?_⟩
                            · exact StepResultRel.estep
                                (ctxtRel_cons (.cmat pes errV)
                                  (.cmat () pes errV) e2 rest1 rest2
                                  (CtxtFrameRel.cmat pes errV) htail)
                            · intro ffi' hget
                              simpa [holEstep, smallEStep, holContinue,
                                smallContinue, ite_eq_left hb, hp, getFfi]
                                using hget
                        | «match» env' =>
                            refine ⟨?_, ?_⟩
                            · exact StepResultRel.estep htail
                            · intro ffi' hget
                              simpa [holEstep, smallEStep, holContinue,
                                smallContinue, ite_eq_left hb, hp, getFfi]
                                using hget
                      · simp only [holEstep, smallEStep, holContinue,
                          smallContinue]
                        simp only [ite_eq_right hb]
                        refine ⟨?_, ?_⟩
                        · exact StepResultRel.etype_error
                        · intro ffi' hget
                          have hfalse : False := by
                            simp [getFfi] at hget
                          exact hfalse.elim
              | clet n e =>
                  refine ⟨?_, ?_⟩
                  · simp only [holEstep, smallEStep, holContinue,
                      smallContinue]
                    exact StepResultRel.estep htail
                  · intro ffi' hget
                    simpa [holEstep, smallEStep, holContinue,
                      smallContinue, getFfi] using hget
              | ccon n vs es =>
                  cases es with
                  | nil =>
                      by_cases hc : doConCheck e2.c n (vs.length + 1) = true
                      · simp only [holEstep, smallEStep, holContinue,
                          smallContinue]
                        simp only [ite_eq_left hc]
                        cases hb : buildConv e2.c n (v :: vs) with
                        | none =>
                            refine ⟨?_, ?_⟩
                            · exact StepResultRel.etype_error
                            · intro ffi' hget
                              have hfalse : False := by
                                simp [getFfi] at hget
                              exact hfalse.elim
                        | some v' =>
                            refine ⟨?_, ?_⟩
                            · simp only [holReturn, smallReturn]
                              exact StepResultRel.estep htail
                            · intro ffi' hget
                              simpa [holEstep, smallEStep, holContinue,
                                smallContinue, ite_eq_left hc, hb, holReturn,
                                smallReturn, getFfi] using hget
                      · simp only [holEstep, smallEStep, holContinue,
                          smallContinue]
                        simp only [ite_eq_right hc]
                        refine ⟨?_, ?_⟩
                        · exact StepResultRel.etype_error
                        · intro ffi' hget
                          have hfalse : False := by
                            simp [getFfi] at hget
                          exact hfalse.elim
                  | cons e es' =>
                      by_cases hc : doConCheck e2.c n
                          (vs.length + 1 + 1 + es'.length) = true
                      · simp only [holEstep, smallEStep, holContinue,
                          smallContinue, holPush, smallPush]
                        simp only [ite_eq_left hc]
                        refine ⟨?_, ?_⟩
                        · exact StepResultRel.estep
                            (ctxtRel_cons (.ccon n (v :: vs) es')
                              (.ccon n (v :: vs) () es') e2 rest1 rest2
                              (CtxtFrameRel.ccon n (v :: vs) es') htail)
                        · intro ffi' hget
                          simpa [holEstep, smallEStep, holContinue,
                            smallContinue, ite_eq_left hc, holPush, smallPush,
                            getFfi] using hget
                      · simp only [holEstep, smallEStep, holContinue,
                          smallContinue]
                        simp only [ite_eq_right hc]
                        refine ⟨?_, ?_⟩
                        · exact StepResultRel.etype_error
                        · intro ffi' hget
                          have hfalse : False := by
                            simp [getFfi] at hget
                          exact hfalse.elim
              | ctannot ty =>
                  refine ⟨?_, ?_⟩
                  · simp only [holEstep, smallEStep, holContinue,
                      smallContinue, holReturn, smallReturn]
                    exact StepResultRel.estep htail
                  · intro ffi' hget
                    simpa [holEstep, smallEStep, holContinue, smallContinue,
                      holReturn, smallReturn, getFfi] using hget
              | clannot ls =>
                  refine ⟨?_, ?_⟩
                  · simp only [holEstep, smallEStep, holContinue,
                      smallContinue, holReturn, smallReturn]
                    exact StepResultRel.estep htail
                  · intro ffi' hget
                    simpa [holEstep, smallEStep, holContinue, smallContinue,
                      holReturn, smallReturn, getFfi] using hget

private theorem stepResultRel_single_exp {α : Type}
    (env : SemEnv Value) (st : Store Value) (ffi : HolFfiState α)
    (e : AstHOL.Exp) (cs1 : List Ctxt) (cs2 : List SmallCtxt)
    (hctxt : ctxtRel cs1 cs2)
    (hnot : ¬ (isEffi (holEstep (env, st, .exp e, cs1)) = true)) :
    StepResultRel (holEstep (env, st, .exp e, cs1))
        (smallEStep (env, (st, ffi), .exp e, cs2)) ∧
      ∀ (ffi' : HolFfiState α),
        getFfi (smallEStep (env, (st, ffi), .exp e, cs2)) = some ffi' →
          getFfi (.estep (env, (st, ffi), .exp e, cs2)) = some ffi' := by
  cases e with
  | lit l =>
      refine ⟨?_, ?_⟩
      · simp only [holEstep, smallEStep, holReturn, smallReturn]
        exact StepResultRel.estep hctxt
      · intro ffi' hget
        simpa [holEstep, smallEStep, holReturn, smallReturn, getFfi]
          using hget
  | raise e =>
      refine ⟨?_, ?_⟩
      · simp only [holEstep, smallEStep, holPush, smallPush]
        exact StepResultRel.estep
          (ctxtRel_cons .craise (.craise ()) env cs1 cs2
            CtxtFrameRel.craise hctxt)
      · intro ffi' hget
        simpa [holEstep, smallEStep, holPush, smallPush, getFfi] using hget
  | handle e pes =>
      refine ⟨?_, ?_⟩
      · simp only [holEstep, smallEStep, holPush, smallPush]
        exact StepResultRel.estep
          (ctxtRel_cons (.chandle pes) (.chandle () pes) env cs1 cs2
            (CtxtFrameRel.chandle pes) hctxt)
      · intro ffi' hget
        simpa [holEstep, smallEStep, holPush, smallPush, getFfi] using hget
  | con n es =>
      simp only [holEstep, smallEStep]
      by_cases hc : doConCheck env.c n es.length = true
      · simp only [ite_eq_left hc]
        cases hrev : es.reverse with
        | nil =>
            cases hb : buildConv env.c n [] with
            | none =>
                refine ⟨?_, ?_⟩
                · exact StepResultRel.etype_error
                · intro ffi' hget
                  have hfalse : False := by
                    simp [getFfi] at hget
                  exact hfalse.elim
            | some v =>
                refine ⟨?_, ?_⟩
                · simp only [holReturn, smallReturn]
                  exact StepResultRel.estep hctxt
                · intro ffi' hget
                  simpa [hb, holReturn, smallReturn, getFfi] using hget
        | cons e es' =>
            refine ⟨?_, ?_⟩
            · simp only [holPush, smallPush]
              exact StepResultRel.estep
                (ctxtRel_cons (.ccon n [] es') (.ccon n [] () es')
                  env cs1 cs2 (CtxtFrameRel.ccon n [] es') hctxt)
            · intro ffi' hget
              simpa [holPush, smallPush, getFfi] using hget
      · simp only [ite_eq_right hc]
        refine ⟨?_, ?_⟩
        · exact StepResultRel.etype_error
        · intro ffi' hget
          have hfalse : False := by
            simp [getFfi] at hget
          exact hfalse.elim
  | var n =>
      simp only [holEstep, smallEStep]
      cases hlook : nsLookup env.v n with
      | none =>
          refine ⟨?_, ?_⟩
          · exact StepResultRel.etype_error
          · intro ffi' hget
            have hfalse : False := by
              simp [getFfi] at hget
            exact hfalse.elim
      | some v =>
          refine ⟨?_, ?_⟩
          · simp only [holReturn, smallReturn]
            exact StepResultRel.estep hctxt
          · intro ffi' hget
            simpa [hlook, holReturn, smallReturn, getFfi] using hget
  | fn n e =>
      refine ⟨?_, ?_⟩
      · simp only [holEstep, smallEStep, holReturn, smallReturn]
        exact StepResultRel.estep hctxt
      · intro ffi' hget
        simpa [holEstep, smallEStep, holReturn, smallReturn, getFfi]
          using hget
  | app op es =>
      simp only [holEstep, smallEStep]
      cases hrev : es.reverse with
      | nil =>
          have hnotApp : ¬ (isEffi
              (holApplication op env st [] cs1) = true) := by
            simpa [holEstep, hrev] using hnot
          obtain ⟨hrelApp, hffiApp⟩ :=
            application_step_result_rel_single op env st [] cs1 cs2 ffi
              hctxt hnotApp
          refine ⟨?_, ?_⟩
          · exact hrelApp
          · intro ffi' hget
            have heq := hffiApp ffi' hget
            simp [getFfi, heq]
      | cons e es' =>
          refine ⟨?_, ?_⟩
          · simp only [holPush, smallPush]
            exact StepResultRel.estep
              (ctxtRel_cons (.capp op [] es') (.capp op [] () es')
                env cs1 cs2 (CtxtFrameRel.capp op [] es') hctxt)
          · intro ffi' hget
            simpa [holPush, smallPush, getFfi] using hget
  | log l e1 e2 =>
      refine ⟨?_, ?_⟩
      · simp only [holEstep, smallEStep, holPush, smallPush]
        exact StepResultRel.estep
          (ctxtRel_cons (.clog l e2) (.clog l () e2) env cs1 cs2
            (CtxtFrameRel.clog l e2) hctxt)
      · intro ffi' hget
        simpa [holEstep, smallEStep, holPush, smallPush, getFfi]
          using hget
  | if_ e1 e2 e3 =>
      refine ⟨?_, ?_⟩
      · simp only [holEstep, smallEStep, holPush, smallPush]
        exact StepResultRel.estep
          (ctxtRel_cons (.cif e2 e3) (.cif () e2 e3) env cs1 cs2
            (CtxtFrameRel.cif e2 e3) hctxt)
      · intro ffi' hget
        simpa [holEstep, smallEStep, holPush, smallPush, getFfi]
          using hget
  | mat e pes =>
      refine ⟨?_, ?_⟩
      · simp only [holEstep, smallEStep, holPush, smallPush]
        exact StepResultRel.estep
          (ctxtRel_cons (.cmatCheck pes bindExnV)
            (.cmatCheck () pes bindExnV) env cs1 cs2
            (CtxtFrameRel.cmatCheck pes bindExnV) hctxt)
      · intro ffi' hget
        simpa [holEstep, smallEStep, holPush, smallPush, getFfi]
          using hget
  | let_ n e1 e2 =>
      refine ⟨?_, ?_⟩
      · simp only [holEstep, smallEStep, holPush, smallPush]
        exact StepResultRel.estep
          (ctxtRel_cons (.clet n e2) (.clet n () e2) env cs1 cs2
            (CtxtFrameRel.clet n e2) hctxt)
      · intro ffi' hget
        simpa [holEstep, smallEStep, holPush, smallPush, getFfi]
          using hget
  | letrec funs e =>
      simp only [holEstep, smallEStep]
      by_cases hc : (funs.map Prod.fst).Nodup
      · have hn : ¬ ¬ (funs.map Prod.fst).Nodup := by
          simp [hc]
        simp only [ite_eq_right hn]
        refine ⟨?_, ?_⟩
        · exact StepResultRel.estep hctxt
        · intro ffi' hget
          simpa [getFfi] using hget
      · simp only [ite_eq_left hc]
        refine ⟨?_, ?_⟩
        · exact StepResultRel.etype_error
        · intro ffi' hget
          have hfalse : False := by
            simp [getFfi] at hget
          exact hfalse.elim
  | tannot e t =>
      refine ⟨?_, ?_⟩
      · simp only [holEstep, smallEStep, holPush, smallPush]
        exact StepResultRel.estep
          (ctxtRel_cons (.ctannot t) (.ctannot () t) env cs1 cs2
            (CtxtFrameRel.ctannot t) hctxt)
      · intro ffi' hget
        simpa [holEstep, smallEStep, holPush, smallPush, getFfi]
          using hget
  | lannot e l =>
      refine ⟨?_, ?_⟩
      · simp only [holEstep, smallEStep, holPush, smallPush]
        exact StepResultRel.estep
          (ctxtRel_cons (.clannot l) (.clannot () l) env cs1 cs2
            (CtxtFrameRel.clannot l) hctxt)
      · intro ffi' hget
        simpa [holEstep, smallEStep, holPush, smallPush, getFfi]
          using hget

/-- HOL `step_result_rel_single`
    (`itree_semanticsEquivScript.sml:180-274`).
    Longer than 2x HOL's 95-line proof because the expression and
    continuation-frame cases are spelled out explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "step_result_rel_single" 180]
theorem holStepResultRelSingle {α : Type} :
    ∀ (ea : SmallState) (eb : SmallStepState α),
      StepResultRel (.estep ea) (.estep eb) ∧
        ¬ (isEffi (holEstep ea) = true) →
      StepResultRel (holEstep ea) (smallEStep eb) ∧
        ∀ (ffi : HolFfiState α),
          getFfi (smallEStep eb) = some ffi →
            getFfi (.estep eb) = some ffi := by
  intro ea eb h
  rcases h with ⟨hrel, hnot⟩
  cases hrel with
  | estep hctxt =>
      rename_i cs1 cs2 env ev ffi st
      cases ev with
      | exn v => exact stepResultRel_single_exn env st ffi v cs1 cs2 hctxt
      | val v => exact stepResultRel_single_val env st ffi v cs1 cs2 hctxt hnot
      | exp e => exact stepResultRel_single_exp env st ffi e cs1 cs2 hctxt hnot

private def holExpValStep (dsta : Dstate) (locs : Locs) (pat : Pat)
    (dcs : List DeclCtxtFrame) : EstepResult → DstepResult
  | .estep (env', refs', ev', ec') =>
      holDreturn { dsta with refs := refs' } dcs
        (.expVal env' ev' ec' locs pat)
  | .effi s ws1 ws2 n env' refs' ec' =>
      .dffi { dsta with refs := refs' } (s, ws1, ws2, n, env', ec')
        locs pat dcs
  | .edone => .ddone
  | .etypeError => .dtypeError

private def smallExpValStep {α : Type} (st : State α) (locs : Locs)
    (pat : Pat) (dcs : List DeclCtxtFrame) :
    EStepResult α → DeclStepResult α
  | .estep (env', s', ev', ec') =>
      .dstep ({ st with refs := s'.1, ffi := s'.2 },
        .expVal env' ev' ec' locs pat, dcs)
  | .eabort a => .dabort a
  | .estuck => .ddone

private theorem expValStep_rel {α : Type}
    (dsta : Dstate) (st : State α) (hdrel : dstateRel dsta st)
    (locs : Locs) (pat : Pat) (dcs : List DeclCtxtFrame)
    (r1 : EstepResult) (r2 : EStepResult α) (hrel : StepResultRel r1 r2)
    (hffi : ∀ ffi' : HolFfiState α,
      getFfi r2 = some ffi' → st.ffi = ffi') :
    DstepResultRel (holExpValStep dsta locs pat dcs r1)
        (smallExpValStep st locs pat dcs r2) ∧
      ∀ ffi' : HolFfiState α,
        dgetFfi (smallExpValStep st locs pat dcs r2) = some ffi' →
          st.ffi = ffi' := by
  cases hrel with
  | estep hctxt =>
      rename_i cs1 cs2 env ev ffi st0
      have hdrel' : dstateRel { dsta with refs := st0 }
          { st with refs := st0, ffi := ffi } := by
        rcases hdrel with ⟨_hrefs, hts, hes, hev⟩
        exact ⟨rfl, hts, hes, hev⟩
      refine ⟨?_, ?_⟩
      · simpa only [holExpValStep, smallExpValStep, holDreturn] using
          (DstepResultRel.dstep hdrel' (DevalRel.expVal hctxt))
      · intro ffi' hget
        simp only [smallExpValStep, dgetFfi, Option.some.injEq] at hget
        rw [← hget]
        exact hffi ffi rfl
  | edone =>
      refine ⟨?_, ?_⟩
      · simpa only [holExpValStep, smallExpValStep] using
          DstepResultRel.ddone
      · intro ffi' hget
        simp [smallExpValStep, dgetFfi] at hget
  | etype_error =>
      refine ⟨?_, ?_⟩
      · simpa only [holExpValStep, smallExpValStep] using
          DstepResultRel.dtypeError
      · intro ffi' hget
        simp [smallExpValStep, dgetFfi] at hget

private theorem dstepResultRel_expVal_generic {α : Type}
    (dsta : Dstate) (st : State α)
    (hdrel : dstateRel dsta st) (env' : SemEnv Value) (ev : ExpValExn)
    (cs : List Ctxt) (scs : List SmallCtxt) (locs : Locs) (pat : Pat)
    (dcs : List DeclCtxtFrame) (hctxt : ctxtRel cs scs)
    (hnotEffi : ¬ (isEffi (holEstep (env', dsta.refs, ev, cs)) = true)) :
    DstepResultRel (holExpValStep dsta locs pat dcs
        (holEstep (env', dsta.refs, ev, cs)))
      (smallExpValStep st locs pat dcs
        (smallEStep (env', (st.refs, st.ffi), ev, scs))) ∧
      ∀ ffi' : HolFfiState α,
        dgetFfi (smallExpValStep st locs pat dcs
          (smallEStep (env', (st.refs, st.ffi), ev, scs))) = some ffi' →
            st.ffi = ffi' := by
  have hrefs : dsta.refs = st.refs := hdrel.1
  have hrelStep : StepResultRel
      (.estep (env', st.refs, ev, cs))
      (.estep (env', (st.refs, st.ffi), ev, scs)) :=
    StepResultRel.estep hctxt
  have hnotEffiSt : ¬ (isEffi
      (holEstep (env', st.refs, ev, cs)) = true) := by
    rwa [hrefs] at hnotEffi
  obtain ⟨hstepRel, hffiStep⟩ :=
    holStepResultRelSingle (env', st.refs, ev, cs)
      (env', (st.refs, st.ffi), ev, scs) ⟨hrelStep, hnotEffiSt⟩
  have hffiRel : ∀ ffi' : HolFfiState α,
      getFfi (smallEStep (env', (st.refs, st.ffi), ev, scs)) = some ffi' →
        st.ffi = ffi' := by
    intro ffi' hget
    have h := hffiStep ffi' hget
    simpa [getFfi] using h
  have hgoal := expValStep_rel dsta st hdrel locs pat dcs
    (holEstep (env', st.refs, ev, cs))
    (smallEStep (env', (st.refs, st.ffi), ev, scs)) hstepRel hffiRel
  simpa only [hrefs] using hgoal

private theorem dstepResultRel_decl {α : Type}
    (env : SemEnv Value) (dst : Dstate) (st : State α)
    (hdrel : dstateRel dst st) (d : Dec) (dcs : List DeclCtxtFrame) :
    DstepResultRel (holDstep env dst (.decl d) dcs)
        (smallDeclStep env (st, .decl d, dcs)) ∧
      ∀ ffi' : HolFfiState α,
        dgetFfi (smallDeclStep env (st, .decl d, dcs)) = some ffi' →
          st.ffi = ffi' := by
  rcases hdrel with ⟨hrefs, hts, hes, hev⟩
  have hdrel0 : dstateRel dst st := ⟨hrefs, hts, hes, hev⟩
  cases d with
  | dlet locs p e =>
      by_cases hc : (patBindings p).Nodup ∧
          everyExp (oneConCheck (collapseEnv env dcs).c) e
      · simp only [holDstep, smallDeclStep, ite_eq_left hc]
        refine ⟨?_, ?_⟩
        · refine DstepResultRel.dstep hdrel0 ?_
          exact DevalRel.expVal (by simp [ctxtRel])
        · intro ffi' hget
          simpa [dgetFfi] using hget
      · simp only [holDstep, smallDeclStep, ite_eq_right hc]
        refine ⟨?_, ?_⟩
        · exact DstepResultRel.dtypeError
        · intro ffi' hget
          have hfalse : False := by
            simp [dgetFfi] at hget
          exact hfalse.elim
  | dletrec locs funs =>
      by_cases hc : (funs.map Prod.fst).Nodup ∧
          funs.all (fun (_, _, z) =>
            everyExp (oneConCheck (collapseEnv env dcs).c) z)
      · simp only [holDstep, smallDeclStep, ite_eq_left hc]
        refine ⟨?_, ?_⟩
        · exact DstepResultRel.dstep hdrel0 (DevalRel.env _)
        · intro ffi' hget
          simpa [dgetFfi] using hget
      · simp only [holDstep, smallDeclStep, ite_eq_right hc]
        refine ⟨?_, ?_⟩
        · exact DstepResultRel.dtypeError
        · intro ffi' hget
          have hfalse : False := by
            simp [dgetFfi] at hget
          exact hfalse.elim
  | dtype locs tds =>
      by_cases hc : tds.all checkDupCtors = true
      · simp only [holDstep, smallDeclStep, ite_eq_left hc]
        rw [hts]
        refine ⟨?_, ?_⟩
        · refine DstepResultRel.dstep
            ⟨hrefs, rfl, hes, hev⟩ (DevalRel.env _)
        · intro ffi' hget
          simpa [dgetFfi] using hget
      · simp only [holDstep, smallDeclStep, ite_eq_right hc]
        refine ⟨?_, ?_⟩
        · exact DstepResultRel.dtypeError
        · intro ffi' hget
          have hfalse : False := by
            simp [dgetFfi] at hget
          exact hfalse.elim
  | dtabbrev locs tvs n t =>
      simp only [holDstep, smallDeclStep]
      refine ⟨?_, ?_⟩
      · exact DstepResultRel.dstep hdrel0 (DevalRel.env _)
      · intro ffi' hget
        simpa [dgetFfi] using hget
  | dexn locs cn ts =>
      simp only [holDstep, smallDeclStep]
      rw [hes]
      refine ⟨?_, ?_⟩
      · refine DstepResultRel.dstep
          ⟨hrefs, hts, rfl, hev⟩ (DevalRel.env _)
      · intro ffi' hget
        simpa [dgetFfi] using hget
  | dmod mn ds =>
      simp only [holDstep, smallDeclStep]
      refine ⟨?_, ?_⟩
      · exact DstepResultRel.dstep hdrel0 (DevalRel.env _)
      · intro ffi' hget
        simpa [dgetFfi] using hget
  | dlocal lds gds =>
      simp only [holDstep, smallDeclStep]
      refine ⟨?_, ?_⟩
      · exact DstepResultRel.dstep hdrel0 (DevalRel.env _)
      · intro ffi' hget
        simpa [dgetFfi] using hget
  | denv n =>
      simp only [holDstep, smallDeclStep]
      rw [hev]
      cases hdecl : declareEnv st.evalState (collapseEnv env dcs) with
      | none =>
          refine ⟨?_, ?_⟩
          · exact DstepResultRel.dtypeError
          · intro ffi' hget
            have hfalse : False := by
              simp [dgetFfi] at hget
            exact hfalse.elim
      | some p =>
          rcases p with ⟨x, es'⟩
          refine ⟨?_, ?_⟩
          · refine DstepResultRel.dstep ?_ (DevalRel.env _)
            exact ⟨hrefs, hts, hes, rfl⟩
          · intro ffi' hget
            simpa [dgetFfi] using hget

private theorem dstepResultRel_env {α : Type}
    (env : SemEnv Value) (dst : Dstate) (st : State α)
    (hdrel : dstateRel dst st) (e : SemEnv Value)
    (dcs : List DeclCtxtFrame) :
    DstepResultRel (holDstep env dst (.env e) dcs)
        (smallDeclStep env (st, .env e, dcs)) ∧
      ∀ ffi' : HolFfiState α,
        dgetFfi (smallDeclStep env (st, .env e, dcs)) = some ffi' →
          st.ffi = ffi' := by
  simp only [holDstep, smallDeclStep]
  cases dcs with
  | nil =>
      simp only [holDcontinue, smallDeclContinue]
      refine ⟨?_, ?_⟩
      · exact DstepResultRel.ddone
      · intro ffi' hget
        have hfalse : False := by
          simp [dgetFfi] at hget
        exact hfalse.elim
  | cons frame rest =>
      cases frame with
      | cdmod mn env' ds =>
          cases ds with
          | nil =>
              simp only [holDcontinue, smallDeclContinue]
              refine ⟨?_, ?_⟩
              · exact DstepResultRel.dstep hdrel (DevalRel.env _)
              · intro ffi' hget
                simpa [dgetFfi] using hget
          | cons d ds' =>
              simp only [holDcontinue, smallDeclContinue, holDpush]
              refine ⟨?_, ?_⟩
              · exact DstepResultRel.dstep hdrel (DevalRel.decl d)
              · intro ffi' hget
                simpa [dgetFfi] using hget
      | cdlocalL lenv lds gds =>
          cases lds with
          | nil =>
              simp only [holDcontinue, smallDeclContinue, holDpush]
              refine ⟨?_, ?_⟩
              · exact DstepResultRel.dstep hdrel (DevalRel.env _)
              · intro ffi' hget
                simpa [dgetFfi] using hget
          | cons ld lds' =>
              simp only [holDcontinue, smallDeclContinue, holDpush]
              refine ⟨?_, ?_⟩
              · exact DstepResultRel.dstep hdrel (DevalRel.decl ld)
              · intro ffi' hget
                simpa [dgetFfi] using hget
      | cdlocalG lenv genv gds =>
          cases gds with
          | nil =>
              simp only [holDcontinue, smallDeclContinue, holDreturn]
              refine ⟨?_, ?_⟩
              · exact DstepResultRel.dstep hdrel (DevalRel.env _)
              · intro ffi' hget
                simpa [dgetFfi] using hget
          | cons gd gds' =>
              simp only [holDcontinue, smallDeclContinue, holDpush]
              refine ⟨?_, ?_⟩
              · exact DstepResultRel.dstep hdrel (DevalRel.decl gd)
              · intro ffi' hget
                simpa [dgetFfi] using hget

private theorem dstepResultRel_expVal_exp {α : Type}
    (env : SemEnv Value) (dsta : Dstate) (st : State α)
    (hdrel : dstateRel dsta st) (env' : SemEnv Value) (e : AstHOL.Exp)
    (cs : List Ctxt) (scs : List SmallCtxt) (locs : Locs) (pat : Pat)
    (dcs : List DeclCtxtFrame) (hctxt : ctxtRel cs scs)
    (hnot : ¬ (isDffi (holDstep env dsta
      (.expVal env' (.exp e) cs locs pat) dcs) = true)) :
    DstepResultRel (holDstep env dsta
        (.expVal env' (.exp e) cs locs pat) dcs)
      (smallDeclStep env (st, .expVal env' (.exp e) scs locs pat, dcs)) ∧
      ∀ ffi' : HolFfiState α,
        dgetFfi (smallDeclStep env
          (st, .expVal env' (.exp e) scs locs pat, dcs)) = some ffi' →
            st.ffi = ffi' := by
  have hnotEffi : ¬ (isEffi
      (holEstep (env', dsta.refs, .exp e, cs)) = true) := by
    rwa [holIsDffiEqIsEffiSingle env dsta env' (.exp e) cs locs pat dcs] at hnot
  simp only [holDstep, smallDeclStep]
  obtain ⟨hrel, hffi⟩ := dstepResultRel_expVal_generic dsta st hdrel env'
    (.exp e) cs scs locs pat dcs hctxt hnotEffi
  refine ⟨?_, ?_⟩
  · exact hrel
  · intro ffi' hget
    have hget' : dgetFfi (smallExpValStep st locs pat dcs
        (smallEStep (env', (st.refs, st.ffi), .exp e, scs))) = some ffi' := hget
    have hffi' := hffi ffi' hget'
    simp [hffi']

private theorem dstepResultRel_expVal_val {α : Type}
    (env : SemEnv Value) (dsta : Dstate) (st : State α)
    (hdrel : dstateRel dsta st) (env' : SemEnv Value) (v : Value)
    (cs : List Ctxt) (scs : List SmallCtxt) (locs : Locs) (pat : Pat)
    (dcs : List DeclCtxtFrame) (hctxt : ctxtRel cs scs)
    (hnot : ¬ (isDffi (holDstep env dsta
      (.expVal env' (.val v) cs locs pat) dcs) = true)) :
    DstepResultRel (holDstep env dsta
        (.expVal env' (.val v) cs locs pat) dcs)
      (smallDeclStep env (st, .expVal env' (.val v) scs locs pat, dcs)) ∧
      ∀ ffi' : HolFfiState α,
        dgetFfi (smallDeclStep env
          (st, .expVal env' (.val v) scs locs pat, dcs)) = some ffi' →
            st.ffi = ffi' := by
  have hrefs : dsta.refs = st.refs := hdrel.1
  cases cs with
  | nil =>
      have hscs : scs = [] := by
        unfold ctxtRel at hctxt
        cases scs with
        | nil => rfl
        | cons _ _ => cases hctxt
      rw [hscs]
      simp only [holDstep, smallDeclStep, hrefs]
      by_cases hb : (patBindings pat).Nodup
      · simp only [ite_eq_left hb]
        cases hp : pmatch (collapseEnv env dcs).c st.refs pat v [] with
        | typeError =>
            refine ⟨?_, ?_⟩
            · exact DstepResultRel.dtypeError
            · intro ffi' hget
              have hfalse : False := by
                simp [dgetFfi] at hget
              exact hfalse.elim
        | noMatch =>
            refine ⟨?_, ?_⟩
            · exact DstepResultRel.draise bindExnV
            · intro ffi' hget
              have hfalse : False := by
                simp [dgetFfi] at hget
              exact hfalse.elim
        | «match» newVals =>
            refine ⟨?_, ?_⟩
            · refine DstepResultRel.dstep hdrel ?_
              exact DevalRel.env _
            · intro ffi' hget
              simpa [dgetFfi] using hget
      · simp only [ite_eq_right hb]
        refine ⟨?_, ?_⟩
        · exact DstepResultRel.dtypeError
        · intro ffi' hget
          have hfalse : False := by
            simp [dgetFfi] at hget
          exact hfalse.elim
  | cons c csTail =>
      cases scs with
      | nil =>
          unfold ctxtRel at hctxt
          cases hctxt
      | cons sframe scsTail =>
          have hnotEffi : ¬ (isEffi
              (holEstep (env', dsta.refs, .val v, c :: csTail)) = true) := by
            rwa [holIsDffiEqIsEffiSingle env dsta env' (.val v)
              (c :: csTail) locs pat dcs] at hnot
          obtain ⟨hrel, hffi⟩ :=
            dstepResultRel_expVal_generic dsta st hdrel env' (.val v)
              (c :: csTail) (sframe :: scsTail) locs pat dcs hctxt hnotEffi
          simp only [holDstep, smallDeclStep]
          refine ⟨?_, ?_⟩
          · exact hrel
          · intro ffi' hget
            have hget' : dgetFfi (smallExpValStep st locs pat dcs
                (smallEStep (env', (st.refs, st.ffi), .val v,
                  sframe :: scsTail))) = some ffi' := by
              exact hget
            have hffi' := hffi ffi' hget'
            simp [hffi']

private theorem dstepResultRel_expVal_exn {α : Type}
    (env : SemEnv Value) (dsta : Dstate) (st : State α)
    (hdrel : dstateRel dsta st) (env' : SemEnv Value) (v : Value)
    (cs : List Ctxt) (scs : List SmallCtxt) (locs : Locs) (pat : Pat)
    (dcs : List DeclCtxtFrame) (hctxt : ctxtRel cs scs)
    (hnot : ¬ (isDffi (holDstep env dsta
      (.expVal env' (.exn v) cs locs pat) dcs) = true)) :
    DstepResultRel (holDstep env dsta
        (.expVal env' (.exn v) cs locs pat) dcs)
      (smallDeclStep env (st, .expVal env' (.exn v) scs locs pat, dcs)) ∧
      ∀ ffi' : HolFfiState α,
        dgetFfi (smallDeclStep env
          (st, .expVal env' (.exn v) scs locs pat, dcs)) = some ffi' →
            st.ffi = ffi' := by
  cases cs with
  | nil =>
      have hscs : scs = [] := by
        unfold ctxtRel at hctxt
        cases scs with
        | nil => rfl
        | cons _ _ => cases hctxt
      rw [hscs]
      simp only [holDstep, smallDeclStep]
      refine ⟨?_, ?_⟩
      · exact DstepResultRel.draise v
      · intro ffi' hget
        have hfalse : False := by
          simp [dgetFfi] at hget
        exact hfalse.elim
  | cons c csTail =>
      cases scs with
      | nil =>
          unfold ctxtRel at hctxt
          cases hctxt
      | cons sframe scsTail =>
          have hnotEffi : ¬ (isEffi
              (holEstep (env', dsta.refs, .exn v, c :: csTail)) = true) := by
            rwa [holIsDffiEqIsEffiSingle env dsta env' (.exn v)
              (c :: csTail) locs pat dcs] at hnot
          obtain ⟨hrel, hffi⟩ :=
            dstepResultRel_expVal_generic dsta st hdrel env' (.exn v)
              (c :: csTail) (sframe :: scsTail) locs pat dcs hctxt hnotEffi
          simp only [holDstep, smallDeclStep]
          refine ⟨?_, ?_⟩
          · exact hrel
          · intro ffi' hget
            have hget' : dgetFfi (smallExpValStep st locs pat dcs
                (smallEStep (env', (st.refs, st.ffi), .exn v,
                  sframe :: scsTail))) = some ffi' := by
              exact hget
            have hffi' := hffi ffi' hget'
            simp [hffi']

/-- HOL `dstep_result_rel_single`
    (`itree_semanticsEquivScript.sml:285-353`).
    Longer than 2x HOL's 68-line proof because the declaration, environment and
    expVal continuation cases are spelled out in private helpers. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "dstep_result_rel_single" 285]
theorem holDstepResultRelSingle {α : Type} :
    ∀ (dsta : Dstate) (deva : Deval) (dcsa : List DeclCtxtFrame)
      (db : SmallDeclState α) (env : SemEnv Value),
      DstepResultRel (.dstep dsta deva dcsa) (.dstep db) ∧
        ¬ (isDffi (holDstep env dsta deva dcsa) = true) →
      DstepResultRel (holDstep env dsta deva dcsa) (smallDeclStep env db) ∧
        ∀ (ffi : HolFfiState α),
          dgetFfi (smallDeclStep env db) = some ffi →
            dgetFfi (.dstep db) = some ffi := by
  intro dsta deva dcsa db env h
  rcases h with ⟨hrel, hnot⟩
  rcases db with ⟨st, dev2, dcs⟩
  cases hrel with
  | dstep hdrel hdevrel =>
      cases hdevrel with
      | decl d =>
          obtain ⟨hstep, hffi⟩ :=
            dstepResultRel_decl env dsta st hdrel d dcsa
          refine ⟨hstep, ?_⟩
          intro ffi' hget
          simpa [dgetFfi] using congrArg some (hffi ffi' hget)
      | env e =>
          obtain ⟨hstep, hffi⟩ :=
            dstepResultRel_env env dsta st hdrel e dcsa
          refine ⟨hstep, ?_⟩
          intro ffi' hget
          simpa [dgetFfi] using congrArg some (hffi ffi' hget)
      | expVal hctxt =>
          rename_i cs scs env' ev locs pat
          cases ev with
          | exp e =>
              obtain ⟨hstep, hffi⟩ :=
                dstepResultRel_expVal_exp env dsta st hdrel env' e cs scs
                  locs pat dcsa hctxt hnot
              refine ⟨hstep, ?_⟩
              intro ffi' hget
              simpa [dgetFfi] using congrArg some (hffi ffi' hget)
          | val v =>
              obtain ⟨hstep, hffi⟩ :=
                dstepResultRel_expVal_val env dsta st hdrel env' v cs scs
                  locs pat dcsa hctxt hnot
              refine ⟨hstep, ?_⟩
              intro ffi' hget
              simpa [dgetFfi] using congrArg some (hffi ffi' hget)
          | exn v =>
              obtain ⟨hstep, hffi⟩ :=
                dstepResultRel_expVal_exn env dsta st hdrel env' v cs scs
                  locs pat dcsa hctxt hnot
              refine ⟨hstep, ?_⟩
              intro ffi' hget
              simpa [dgetFfi] using congrArg some (hffi ffi' hget)

private theorem dstepResultRel_cases {α : Type} {a : DstepResult}
    {b : DeclStepResult α} (h : DstepResultRel a b) :
    (∃ (dcs : List DeclCtxtFrame) (dev1 : Deval) (dev2 : DeclEval)
      (dst : Dstate) (st : State α),
      a = .dstep dst dev1 dcs ∧ b = .dstep (st, dev2, dcs) ∧
      dstateRel dst st ∧ DevalRel dev1 dev2) ∨
    (a = .ddone ∧ b = .ddone) ∨
    (∃ v : Value, a = .draise v ∧ b = .draise v) ∨
    (a = .dtypeError ∧ b = .dabort .typeError) := by
  cases h with
  | dstep hdrel hdevrel =>
      exact Or.inl ⟨_, _, _, _, _, rfl, rfl, hdrel, hdevrel⟩
  | ddone => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | draise v => exact Or.inr (Or.inr (Or.inl ⟨v, rfl, rfl⟩))
  | dtypeError => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- HOL `dstep_result_rel_n`
    (`itree_semanticsEquivScript.sml:355-375`).
    Longer than 2x HOL's 20-line proof because the induction step spells out
    the DstepResultRel result cases and the FFI-preservation chain. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "dstep_result_rel_n" 355]
theorem holDstepResultRelN {α : Type} :
    ∀ (n : Nat) (dsta : Dstate) (deva : Deval) (dcsa : List DeclCtxtFrame)
      (db : SmallDeclState α) (env : SemEnv Value),
      DstepResultRel (.dstep dsta deva dcsa) (.dstep db) ∧
        ¬ (isDffi (holStepN env n (.dstep dsta deva dcsa)) = true) →
      DstepResultRel (holStepN env n (.dstep dsta deva dcsa))
          (stepNCml env n (.dstep db)) ∧
        ∀ (ffi : HolFfiState α),
          dgetFfi (stepNCml env n (.dstep db)) = some ffi →
            dgetFfi (.dstep db) = some ffi := by
  intro n
  induction n with
  | zero =>
      intro dsta deva dcsa db env h
      rcases h with ⟨hrel, _hnot⟩
      exact ⟨hrel, fun _ffi hget => hget⟩
  | succ n ih =>
      intro dsta deva dcsa db env h
      rcases h with ⟨hrel, hnot⟩
      have hnot_n : ¬ (isDffi (holStepN env n
          (.dstep dsta deva dcsa)) = true) := by
        intro hbad
        obtain ⟨st', s, ev0, l, p, dcs', hEq⟩ :=
          (holIsDffiDef _).mp hbad
        have hSucc : holStepN env (n + 1) (.dstep dsta deva dcsa) =
            .dffi st' (.extCall s, ev0) l p dcs' := by
          rw [(holStepNAtDef env (.dstep dsta deva dcsa) n).2, hEq]
        rw [hSucc] at hnot
        exact hnot (by simp [isDffi])
      obtain ⟨hrel_n, hffi_n⟩ :=
        ih dsta deva dcsa db env ⟨hrel, hnot_n⟩
      have hSuccN := (holStepNAtDef env (.dstep dsta deva dcsa) n).2
      have hSuccC := (holStepNCmlAltDef env (.dstep db) n).2
      rcases dstepResultRel_cases hrel_n with
        ⟨dcs', dev1, dev2, dst, st', hA, hB, hdrel, hdevrel⟩ |
        ⟨hA, hB⟩ | ⟨v, hA, hB⟩ | ⟨hA, hB⟩
      · have hnotDstep : ¬ (isDffi
            (holDstep env dst dev1 dcs') = true) := by
          simpa [hSuccN, hA] using hnot
        obtain ⟨hstep, hffiStep⟩ :=
          holDstepResultRelSingle dst dev1 dcs' (st', dev2, dcs') env
            ⟨DstepResultRel.dstep hdrel hdevrel, hnotDstep⟩
        rw [hSuccN, hSuccC, hA, hB]
        refine ⟨?_, ?_⟩
        · simpa using hstep
        · intro ffi hget
          have hget' : dgetFfi
              (smallDeclStep env (st', dev2, dcs')) = some ffi := by
            simpa using hget
          exact hffi_n ffi
            (by simpa [hB] using hffiStep ffi hget')
      · rw [hSuccN, hSuccC, hA, hB]
        refine ⟨?_, ?_⟩
        · simpa using (DstepResultRel.ddone : DstepResultRel .ddone .ddone)
        · intro ffi hget
          have hfalse : False := by
            simp [dgetFfi] at hget
          exact hfalse.elim
      · rw [hSuccN, hSuccC, hA, hB]
        refine ⟨?_, ?_⟩
        · simpa using (DstepResultRel.draise v)
        · intro ffi hget
          have hfalse : False := by
            simp [dgetFfi] at hget
          exact hfalse.elim
      · rw [hSuccN, hSuccC, hA, hB]
        refine ⟨?_, ?_⟩
        · simpa using (DstepResultRel.dtypeError :
            DstepResultRel .dtypeError (.dabort .typeError))
        · intro ffi hget
          have hfalse : False := by
            simp [dgetFfi] at hget
          exact hfalse.elim

/-- HOL `dstep_result_rel_single'`
    (`itree_semanticsEquivScript.sml:583-595`).
    Longer than 2x HOL's 13-line proof because the FFI-abort contradiction is
    spelled out explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "dstep_result_rel_single'" 583]
theorem holDstepResultRelSingle' {α : Type} :
    ∀ (dsta : Dstate) (deva : Deval) (dcsa : List DeclCtxtFrame)
      (d2 : SmallDeclState α) (env : SemEnv Value),
      (∀ (ffi : HolFfiState α),
        dgetFfi (smallDeclStep env d2) = some ffi →
          dgetFfi (.dstep d2) = some ffi) ∧
      (∀ a : HolFinalEvent,
        smallDeclStep env d2 ≠ .dabort (.ffiError a)) ∧
      DstepResultRel (.dstep dsta deva dcsa) (.dstep d2) →
      DstepResultRel (holDstep env dsta deva dcsa)
        (smallDeclStep env d2) := by
  intro dsta deva dcsa d2 env h
  rcases h with ⟨hpres, hnoerr, hrel⟩
  have hnot : ¬ (isDffi (holDstep env dsta deva dcsa) = true) := by
    intro hbad
    obtain ⟨st', s, ev0, locs', pat', dcs', hstep⟩ :=
      (holIsDffiDef _).mp hbad
    rcases ev0 with ⟨ws1, ws2, lnum, env', cs⟩
    obtain ⟨ffi0, hffi0, hdisj⟩ :=
      holDstepResultRelSingleFFI (α := α) (β := Unit)
        dsta deva dcsa d2 env st' s ws1 ws2 lnum env' cs ()
        locs' pat' dcs' ⟨hrel, hstep⟩
    rcases hdisj with ⟨ffi', hget', hne⟩ | ⟨outcome, hstepSmall⟩
    · exact hne (Option.some.inj
        (hffi0.symm.trans (hpres ffi' hget'))).symm
    · exact hnoerr _ hstepSmall
  exact (holDstepResultRelSingle dsta deva dcsa d2 env
    ⟨hrel, hnot⟩).1

/-- HOL `dstep_result_rel_n'`
    (`itree_semanticsEquivScript.sml:596-625`).
    Longer than 2x HOL's 30-line proof because the FFI-preservation derivation
    and the DstepResultRel result cases are spelled out explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "dstep_result_rel_n'" 596]
theorem holDstepResultRelN' {α : Type} :
    ∀ (n : Nat) (dsta : Dstate) (deva : Deval) (dcsa : List DeclCtxtFrame)
      (db : SmallDeclState α) (env : SemEnv Value),
      dgetFfi (stepNCml env n (.dstep db)) = dgetFfi (.dstep db) ∧
        DstepResultRel (.dstep dsta deva dcsa) (.dstep db) →
      DstepResultRel (holStepN env n (.dstep dsta deva dcsa))
        (stepNCml env n (.dstep db)) := by
  intro n
  induction n with
  | zero =>
      intro dsta deva dcsa db env h
      rcases h with ⟨_hpres, hrel⟩
      exact hrel
  | succ n ih =>
      intro dsta deva dcsa db env h
      rcases h with ⟨hpresSucc, hrel⟩
      have hSuccC := (holStepNCmlAltDef env (.dstep db) n).2
      have hpres_n : dgetFfi (stepNCml env n (.dstep db)) =
          dgetFfi (.dstep db) := by
        cases hstepSucc : stepNCml env (n + 1) (.dstep db) with
        | dstep e' =>
            have hffiEq : dgetFfi (.dstep e') = dgetFfi (.dstep db) := by
              rw [← hstepSucc]
              exact hpresSucc
            have hpresAll := holStepNCmlPreservedFfi (n + 1) (.dstep db) e'
              env ⟨hstepSucc, hffiEq⟩ n (by omega)
            simpa [hffiEq] using hpresAll
        | dabort err =>
            have hfalse : False := by
              simp [dgetFfi, hstepSucc] at hpresSucc
            exact hfalse.elim
        | ddone =>
            have hfalse : False := by
              simp [dgetFfi, hstepSucc] at hpresSucc
            exact hfalse.elim
        | draise v =>
            have hfalse : False := by
              simp [dgetFfi, hstepSucc] at hpresSucc
            exact hfalse.elim
      have hrel_n := ih dsta deva dcsa db env ⟨hpres_n, hrel⟩
      have hSuccN := (holStepNAtDef env (.dstep dsta deva dcsa) n).2
      rcases dstepResultRel_cases hrel_n with
        ⟨dcs', dev1, dev2, dst, st', hA, hB, hdrel, hdevrel⟩ |
        ⟨hA, hB⟩ | ⟨v, hA, hB⟩ | ⟨hA, hB⟩
      · have hEq2 : dgetFfi (.dstep (st', dev2, dcs')) =
            dgetFfi (.dstep db) := by
          simpa [hB] using hpres_n
        have hsm : dgetFfi (smallDeclStep env (st', dev2, dcs')) =
            dgetFfi (.dstep db) := by
          simpa [hSuccC, hB] using hpresSucc
        have hpresSingle : ∀ ffi : HolFfiState α,
            dgetFfi (smallDeclStep env (st', dev2, dcs')) = some ffi →
              dgetFfi (.dstep (st', dev2, dcs')) = some ffi := by
          intro ffi hget
          have hEq1 : dgetFfi (.dstep db) = some ffi := by
            rw [← hsm]
            exact hget
          rw [hEq2]
          exact hEq1
        have hnoerr : ∀ a : HolFinalEvent,
            smallDeclStep env (st', dev2, dcs') ≠ .dabort (.ffiError a) := by
          intro a ha
          have hnone : dgetFfi (smallDeclStep env (st', dev2, dcs')) = none := by
            rw [ha]
            rfl
          rw [hnone] at hsm
          simp [dgetFfi] at hsm
        simpa [hSuccN, hSuccC, hA, hB] using
          holDstepResultRelSingle' dst dev1 dcs' (st', dev2, dcs') env
            ⟨hpresSingle, hnoerr, DstepResultRel.dstep hdrel hdevrel⟩
      · exfalso
        simp [dgetFfi, hSuccC, hB] at hpresSucc
      · exfalso
        simp [dgetFfi, hSuccC, hB] at hpresSucc
      · exfalso
        simp [dgetFfi, hSuccC, hB] at hpresSucc

private theorem holStepUntilHalt_ret_iff (env : SemEnv Value)
    (e : DstepResult) :
    holStepUntilHalt env e = .ret ↔
      ∃ n, holStepN env n e = .ddone ∨
        ∃ v, holStepN env n e = .draise v := by
  unfold holStepUntilHalt
  cases hopt : holOptionSome
      (fun n => holIsHalt (holStepN env n e) = true) with
  | none =>
      have hn := holOptionSome_none hopt
      dsimp only
      constructor
      · intro h
        cases h
      · rintro ⟨n, hddone | ⟨v, hdra⟩⟩
        · exact (hn n (by simp [hddone, holIsHalt])).elim
        · exact (hn n (by simp [hdra, holIsHalt])).elim
  | some k =>
      have hk := holOptionSome_some hopt
      dsimp only
      cases hr : holStepN env k e with
      | dstep dst dev dcs =>
          simp only [hr] at hk
          simp [holIsHalt] at hk
      | dtypeError =>
          constructor
          · intro h
            cases h
          · rintro ⟨n, hddone | ⟨v, hdra⟩⟩
            · have hP : holIsHalt (holStepN env n e) = true := by
                rw [hddone]
                rfl
              have heq := holIsHaltStepNEq k n env e ⟨hk, hP⟩
              simp only [hr] at heq
              rw [hddone] at heq
              cases heq
            · have hP : holIsHalt (holStepN env n e) = true := by
                rw [hdra]
                rfl
              have heq := holIsHaltStepNEq k n env e ⟨hk, hP⟩
              simp only [hr] at heq
              rw [hdra] at heq
              cases heq
      | ddone =>
          constructor
          · intro _h
            exact ⟨k, Or.inl hr⟩
          · intro _h
            trivial
      | draise v =>
          constructor
          · intro _h
            exact ⟨k, Or.inr ⟨v, hr⟩⟩
          · intro _h
            trivial
      | dffi st ev l p c =>
          constructor
          · intro h
            cases h
          · rintro ⟨n, hddone | ⟨v, hdra⟩⟩
            · have hP : holIsHalt (holStepN env n e) = true := by
                rw [hddone]
                rfl
              have heq := holIsHaltStepNEq k n env e ⟨hk, hP⟩
              simp only [hr] at heq
              rw [hddone] at heq
              cases heq
            · have hP : holIsHalt (holStepN env n e) = true := by
                rw [hdra]
                rfl
              have heq := holIsHaltStepNEq k n env e ⟨hk, hP⟩
              simp only [hr] at heq
              rw [hdra] at heq
              cases heq

private theorem holStepUntilHalt_err_iff (env : SemEnv Value)
    (e : DstepResult) :
    holStepUntilHalt env e = .err ↔ ∃ n, holStepN env n e = .dtypeError := by
  unfold holStepUntilHalt
  cases hopt : holOptionSome
      (fun n => holIsHalt (holStepN env n e) = true) with
  | none =>
      have hn := holOptionSome_none hopt
      dsimp only
      constructor
      · intro h
        cases h
      · rintro ⟨n, hdtype⟩
        exact (hn n (by simp [hdtype, holIsHalt])).elim
  | some k =>
      have hk := holOptionSome_some hopt
      dsimp only
      cases hr : holStepN env k e with
      | dtypeError =>
          constructor
          · intro _h
            exact ⟨k, hr⟩
          · intro _h
            trivial
      | dstep dst dev dcs =>
          have hfalse : False := by
            rw [hr] at hk
            simp [holIsHalt] at hk
          exact hfalse.elim
      | ddone =>
          constructor
          · intro h
            cases h
          · rintro ⟨n, hdtype⟩
            have hP : holIsHalt (holStepN env n e) = true := by
              rw [hdtype]
              rfl
            have heq := holIsHaltStepNEq k n env e ⟨hk, hP⟩
            simp only [hr] at heq
            rw [hdtype] at heq
            cases heq
      | draise v =>
          constructor
          · intro h
            cases h
          · rintro ⟨n, hdtype⟩
            have hP : holIsHalt (holStepN env n e) = true := by
              rw [hdtype]
              rfl
            have heq := holIsHaltStepNEq k n env e ⟨hk, hP⟩
            simp only [hr] at heq
            rw [hdtype] at heq
            cases heq
      | dffi st ev l p c =>
          constructor
          · intro h
            cases h
          · rintro ⟨n, hdtype⟩
            have hP : holIsHalt (holStepN env n e) = true := by
              rw [hdtype]
              rfl
            have heq := holIsHaltStepNEq k n env e ⟨hk, hP⟩
            simp only [hr] at heq
            rw [hdtype] at heq
            cases heq

private theorem holStepUntilHalt_div_iff (env : SemEnv Value)
    (e : DstepResult) :
    holStepUntilHalt env e = .div ↔
      ∀ n, holIsHalt (holStepN env n e) = false := by
  unfold holStepUntilHalt
  cases hopt : holOptionSome
      (fun n => holIsHalt (holStepN env n e) = true) with
  | none =>
      have hn := holOptionSome_none hopt
      dsimp only
      constructor
      · intro _h n
        cases hb : holIsHalt (holStepN env n e) with
        | false => rfl
        | true => exact absurd hb (hn n)
      · intro _h
        rfl
  | some k =>
      have hk := holOptionSome_some hopt
      dsimp only
      cases hr : holStepN env k e with
      | dtypeError =>
          constructor
          · intro h
            cases h
          · intro hall
            have hfalse := hall k
            rw [hk] at hfalse
            cases hfalse
      | dstep dst dev dcs =>
          constructor
          · intro h
            cases h
          · intro hall
            have hfalse := hall k
            rw [hk] at hfalse
            cases hfalse
      | ddone =>
          constructor
          · intro h
            cases h
          · intro hall
            have hfalse := hall k
            rw [hk] at hfalse
            cases hfalse
      | draise v =>
          constructor
          · intro h
            cases h
          · intro hall
            have hfalse := hall k
            rw [hk] at hfalse
            cases hfalse
      | dffi st ev l p c =>
          constructor
          · intro h
            cases h
          · intro hall
            have hfalse := hall k
            rw [hk] at hfalse
            cases hfalse

private theorem holInterp_div_iff (env : SemEnv Value) (e : DstepResult) :
    holInterp env e = holDivDiv ↔ holStepUntilHalt env e = .div := by
  rw [holInterpEq env e]
  cases h : holStepUntilHalt env e with
  | ret =>
      dsimp only
      constructor
      · intro hEq
        exact absurd hEq
          (holDivItree_distinct.1 ItreeResult.termination)
      · intro hEq
        cases hEq
  | div =>
      dsimp only
      simp
  | err =>
      dsimp only
      constructor
      · intro hEq
        exact absurd hEq
          (holDivItree_distinct.1 ItreeResult.error)
      · intro hEq
        cases hEq
  | act dst ev locs pat dcs =>
      dsimp only
      constructor
      · intro hEq
        exact absurd hEq.symm (holDivItree_distinct.2.2 _ _)
      · intro hEq
        cases hEq

/-- HOL `interp_Div` (`itree_semanticsEquivScript.sml:748-780`).
    Longer than 2x HOL's 35-line proof because the step-result cases and FFI
    preservation chains are spelled out explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "interp_Div" 748]
theorem holInterpDiv {α : Type} (dst : Dstate) (st : State α) (deva : Deval)
    (devb : DeclEval) (env : SemEnv Value)
    (dcs : List DeclCtxtFrame)
    (h : dstateRel dst st ∧ DevalRel deva devb) :
    holInterp env (.dstep dst deva dcs) = holDivDiv ↔
      ∀ n, ∃ st2 : SmallDeclState α,
        stepNCml env n (.dstep (st, devb, dcs)) = .dstep st2 ∧
        ¬ (isHaltCml (.dstep st2) = true) ∧
        dgetFfi (.dstep st2) = some st.ffi := by
  rcases h with ⟨hdrel, hdevrel⟩
  rw [holInterp_div_iff, holStepUntilHalt_div_iff]
  constructor
  · intro hall n
    have hnotHalt := hall n
    have hstep_forms : ∃ dst' dev' dcs',
        holStepN env n (.dstep dst deva dcs) = .dstep dst' dev' dcs' := by
      cases hs : holStepN env n (.dstep dst deva dcs) with
      | dstep dst' dev' dcs' => exact ⟨dst', dev', dcs', rfl⟩
      | dtypeError => simp [hs, holIsHalt] at hnotHalt
      | ddone => simp [hs, holIsHalt] at hnotHalt
      | draise v => simp [hs, holIsHalt] at hnotHalt
      | dffi st' ev l p c => simp [hs, holIsHalt] at hnotHalt
    obtain ⟨dst', dev', dcs', hstepN⟩ := hstep_forms
    have hnotDffi : ¬ (isDffi
        (holStepN env n (.dstep dst deva dcs)) = true) := by
      rw [hstepN]
      simp [isDffi]
    obtain ⟨hrel_n, hffi_n⟩ :=
      holDstepResultRelN n dst deva dcs (st, devb, dcs) env
        ⟨DstepResultRel.dstep hdrel hdevrel, hnotDffi⟩
    rcases dstepResultRel_cases hrel_n with
      ⟨dcs2, _dev1, dev2', _dst2, stState, _hA, hB, _hdrel2, _hdevrel2⟩ |
      ⟨hA, _hB⟩ | ⟨_v, hA, _hB⟩ | ⟨hA, _hB⟩
    · refine ⟨(stState, dev2', dcs2), hB, ?_, ?_⟩
      · simp [isHaltCml]
      · have hffi := hffi_n stState.ffi (by simp [hB, dgetFfi])
        simpa [dgetFfi] using hffi.symm
    · rw [hstepN] at hA
      cases hA
    · rw [hstepN] at hA
      cases hA
    · rw [hstepN] at hA
      cases hA
  · intro hdiv n
    obtain ⟨st2, hstep, _hnotHalt, hffi⟩ := hdiv n
    have hffiEq : dgetFfi (stepNCml env n (.dstep (st, devb, dcs))) =
        dgetFfi (.dstep (st, devb, dcs)) := by
      rw [hstep]
      simpa [dgetFfi] using hffi
    have hrelN := holDstepResultRelN' n dst deva dcs (st, devb, dcs) env
      ⟨hffiEq, DstepResultRel.dstep hdrel hdevrel⟩
    rw [hstep] at hrelN
    rcases dstepResultRel_cases hrelN with
      ⟨_dcs', _dev1, _dev2, _dst', _st', hA, _hB, _hdrel', _hdevrel'⟩ |
      ⟨_hA, hB⟩ | ⟨_v, _hA, hB⟩ | ⟨_hA, hB⟩
    · rw [hA]
      rfl
    · cases hB
    · cases hB
    · cases hB

private theorem holInterp_ret_termination_iff (env : SemEnv Value)
    (e : DstepResult) :
    holInterp env e = holDivTreeRet .termination ↔
      holStepUntilHalt env e = .ret := by
  rw [holInterpEq env e]
  cases h : holStepUntilHalt env e with
  | ret => simp
  | err =>
      simp only [reduceCtorEq, iff_false]
      intro hEq
      have hR : (ItreeResult.error : ItreeResult) = .termination :=
        (holDivRet_inj _ _).mp hEq
      cases hR
  | div =>
      simp only [reduceCtorEq, iff_false]
      intro hEq
      exact (holDivItree_distinct.1 ItreeResult.termination) hEq.symm
  | act dst ev locs pat dcs =>
      simp only [reduceCtorEq, iff_false]
      intro hEq
      exact (holDivItree_distinct.2.1 ItreeResult.termination _ _) hEq.symm

private theorem dstepResultRel_dstep_cases {α : Type} {dst : Dstate}
    {dev : Deval} {dcs : List DeclCtxtFrame} {b : DeclStepResult α}
    (h : DstepResultRel (.dstep dst dev dcs) b) :
    ∃ (st : State α) (dev2 : DeclEval),
      b = .dstep (st, dev2, dcs) ∧ dstateRel dst st ∧ DevalRel dev dev2 := by
  cases h with
  | dstep hd hdv => exact ⟨_, _, rfl, hd, hdv⟩

private theorem dstepResultRel_dstep_eq {α : Type} {a : DstepResult}
    {st : State α} {dev2 : DeclEval} {dcs : List DeclCtxtFrame}
    (h : DstepResultRel a (.dstep (st, dev2, dcs))) :
    ∃ (dst : Dstate) (dev1 : Deval),
      a = .dstep dst dev1 dcs ∧ dstateRel dst st ∧ DevalRel dev1 dev2 := by
  cases h with
  | dstep hd hdv => exact ⟨_, _, rfl, hd, hdv⟩

private theorem dstepResultRel_draise_out {α : Type} {v : Value}
    {b : DeclStepResult α} (h : DstepResultRel (.draise v) b) :
    b = .draise v := by
  cases h with
  | draise _ => rfl

private theorem dstepResultRel_draise_in {α : Type} {a : DstepResult}
    {v : Value} (h : DstepResultRel a (.draise v : DeclStepResult α)) :
    a = .draise v := by
  cases h with
  | draise _ => rfl

private theorem dstepResultRel_dtypeError_out {α : Type}
    {b : DeclStepResult α} (h : DstepResultRel .dtypeError b) :
    b = .dabort .typeError := by
  cases h with
  | dtypeError => rfl

private theorem dstepResultRel_dtypeError_in {α : Type} {a : DstepResult}
    (h : DstepResultRel a (.dabort .typeError : DeclStepResult α)) :
    a = .dtypeError := by
  cases h with
  | dtypeError => rfl

private theorem holStepUntilHalt_act_iff (env : SemEnv Value)
    (e : DstepResult) (dst : Dstate)
    (ev : HolFfiName × List (BitVec 8) × List (BitVec 8) × Nat ×
      SemEnv Value × List Ctxt)
    (locs : Locs) (pat : Pat) (dcs : List DeclCtxtFrame) :
    holStepUntilHalt env e = .act dst ev locs pat dcs ↔
      ∃ n, holStepN env n e = .dffi dst ev locs pat dcs := by
  unfold holStepUntilHalt
  cases hopt : holOptionSome
      (fun n => holIsHalt (holStepN env n e) = true) with
  | none =>
      constructor
      · intro h
        cases h
      · rintro ⟨n, hn⟩
        have hnHalt : holIsHalt (holStepN env n e) = true := by
          rw [hn]
          rfl
        exact (holOptionSome_none hopt n hnHalt).elim
  | some k =>
      have hk := holOptionSome_some hopt
      dsimp only
      cases hs : holStepN env k e with
      | dstep dst' dev dcs' =>
          simp only [hs] at hk
          simp [holIsHalt] at hk
      | dtypeError =>
          constructor
          · intro h
            cases h
          · rintro ⟨n, hn⟩
            have hnHalt : holIsHalt (holStepN env n e) = true := by
              rw [hn]
              rfl
            have hEq := holIsHaltStepNEq k n env e ⟨hk, hnHalt⟩
            simp only [hs] at hEq
            rw [hn] at hEq
            cases hEq
      | ddone =>
          constructor
          · intro h
            cases h
          · rintro ⟨n, hn⟩
            have hnHalt : holIsHalt (holStepN env n e) = true := by
              rw [hn]
              rfl
            have hEq := holIsHaltStepNEq k n env e ⟨hk, hnHalt⟩
            simp only [hs] at hEq
            rw [hn] at hEq
            cases hEq
      | draise v =>
          constructor
          · intro h
            cases h
          · rintro ⟨n, hn⟩
            have hnHalt : holIsHalt (holStepN env n e) = true := by
              rw [hn]
              rfl
            have hEq := holIsHaltStepNEq k n env e ⟨hk, hnHalt⟩
            simp only [hs] at hEq
            rw [hn] at hEq
            cases hEq
      | dffi st ev' l p c =>
          constructor
          · intro h
            cases h
            exact ⟨k, hs⟩
          · rintro ⟨n, hn⟩
            have hnHalt : holIsHalt (holStepN env n e) = true := by
              rw [hn]
              rfl
            have hEq := holIsHaltStepNEq k n env e ⟨hk, hnHalt⟩
            rw [hs, hn] at hEq
            cases hEq
            simp

private theorem holStepUntilHalt_act_step (env : SemEnv Value)
    (dsta : Dstate) (deva : Deval) (dcs : List DeclCtxtFrame)
    (dstA : Dstate)
    (ev : HolFfiName × List (BitVec 8) × List (BitVec 8) × Nat ×
      SemEnv Value × List Ctxt)
    (locs : Locs) (pat : Pat) (dcsA : List DeclCtxtFrame)
    (hact : holStepUntilHalt env (.dstep dsta deva dcs) =
      .act dstA ev locs pat dcsA) :
    ∃ (k : Nat) (dstK : Dstate) (devK : Deval)
      (dcsK : List DeclCtxtFrame),
      holStepN env k (.dstep dsta deva dcs) = .dstep dstK devK dcsK ∧
      holDstep env dstK devK dcsK = .dffi dstA ev locs pat dcsA ∧
      ∀ l, l < k →
        ¬ (holIsHalt (holStepN env l (.dstep dsta deva dcs)) = true) := by
  obtain ⟨n, hn⟩ := (holStepUntilHalt_act_iff env _ _ _ _ _ _).mp hact
  have hhaltn : holIsHalt (holStepN env n (.dstep dsta deva dcs)) = true := by
    rw [hn]
    rfl
  obtain ⟨m, _hmn, hstepSame, hmin⟩ :=
    holIsHaltStepNMin n env (.dstep dsta deva dcs) hhaltn
  have hm0 : m ≠ 0 := by
    intro hm
    subst hm
    have hstep0 : holStepN env 0 (.dstep dsta deva dcs) =
        .dstep dsta deva dcs := rfl
    rw [hstep0, hn] at hstepSame
    cases hstepSame
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hnotHaltK : ¬ (holIsHalt (holStepN env k
      (.dstep dsta deva dcs)) = true) := hmin k (Nat.lt_succ_self k)
  have hkform : ∃ (dstK : Dstate) (devK : Deval)
      (dcsK : List DeclCtxtFrame),
      holStepN env k (.dstep dsta deva dcs) = .dstep dstK devK dcsK := by
    cases hk : holStepN env k (.dstep dsta deva dcs) with
    | dstep dstK devK dcsK => exact ⟨dstK, devK, dcsK, rfl⟩
    | dtypeError => simp [holIsHalt, hk] at hnotHaltK
    | ddone => simp [holIsHalt, hk] at hnotHaltK
    | draise v => simp [holIsHalt, hk] at hnotHaltK
    | dffi st ev l p c => simp [holIsHalt, hk] at hnotHaltK
  obtain ⟨dstK, devK, dcsK, hK⟩ := hkform
  refine ⟨k, dstK, devK, dcsK, hK, ?_, ?_⟩
  · have hSucc : holStepN env (k + 1) (.dstep dsta deva dcs) =
        holDstep env dstK devK dcsK := by
      rw [(holStepNAtDef env (.dstep dsta deva dcs) k).2, hK]
    rw [← hSucc, hstepSame, hn]
  · intro l hl
    exact hmin l (by omega)

private theorem dstateRel_setFfi {α : Type} (dst : Dstate) (st : State α)
    (ffi : HolFfiState α) (h : dstateRel dst st) :
    dstateRel dst { st with ffi := ffi } := by
  simpa [dstateRel] using h

private theorem tracePrefixDec_err_forward {α : Type} (dsta : Dstate)
    (st : State α) (deva : Deval) (devb : DeclEval)
    (oracle : HolOracle α) (ffiSt : α) (env : SemEnv Value)
    (dcs : List DeclCtxtFrame)
    (hdrel : dstateRel dsta st) (hdevrel : DevalRel deva devb)
    (hErr : holStepUntilHalt env (.dstep dsta deva dcs) = .err) :
    ∃ (dst : SmallDeclState α) (ffi' : HolFfiState α),
      Relation.ReflTransGen (smallDeclStepReln env)
        ({ st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents },
          devb, dcs) dst ∧
      dgetFfi (.dstep dst) = some ffi' ∧
      ffi'.ioEvents = st.ffi.ioEvents ∧
      smallDeclStep env dst = .dabort .typeError := by
  let st0 : State α :=
    { st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents }
  have hdrel0 : dstateRel dsta st0 := dstateRel_setFfi dsta st _ hdrel
  have hrel0 : DstepResultRel (.dstep dsta deva dcs)
      (.dstep (st0, devb, dcs)) := DstepResultRel.dstep hdrel0 hdevrel
  obtain ⟨n, hh⟩ := (holStepUntilHalt_err_iff env _).mp hErr
  have hhalt : holIsHalt (holStepN env n (.dstep dsta deva dcs)) = true := by
    rw [hh]
    rfl
  obtain ⟨m, _hmn, hstepSame, hmin⟩ :=
    holIsHaltStepNMin n env (.dstep dsta deva dcs) hhalt
  have hm0 : m ≠ 0 := by
    intro hm
    subst hm
    have hstep0 : holStepN env 0 (.dstep dsta deva dcs) =
        .dstep dsta deva dcs := rfl
    rw [hstep0, hh] at hstepSame
    cases hstepSame
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hnotHaltK : ¬ (holIsHalt (holStepN env k
      (.dstep dsta deva dcs)) = true) := hmin k (Nat.lt_succ_self k)
  have hkform : ∃ (dstK : Dstate) (devK : Deval)
      (dcsK : List DeclCtxtFrame),
      holStepN env k (.dstep dsta deva dcs) = .dstep dstK devK dcsK := by
    cases hk : holStepN env k (.dstep dsta deva dcs) with
    | dstep dstK devK dcsK => exact ⟨dstK, devK, dcsK, rfl⟩
    | dtypeError => simp [holIsHalt, hk] at hnotHaltK
    | ddone => simp [holIsHalt, hk] at hnotHaltK
    | draise v => simp [holIsHalt, hk] at hnotHaltK
    | dffi st ev l p c => simp [holIsHalt, hk] at hnotHaltK
  obtain ⟨dstK, devK, dcsK, hK⟩ := hkform
  have hnotDffiK : ¬ (isDffi (holStepN env k
      (.dstep dsta deva dcs)) = true) := by
    rw [hK]
    simp [isDffi]
  obtain ⟨hrelK, hffiK⟩ :=
    holDstepResultRelN k dsta deva dcs (st0, devb, dcs) env
      ⟨hrel0, hnotDffiK⟩
  rw [hK] at hrelK
  obtain ⟨stK, dev2K, hsmallK, hdrelK, hdevK⟩ :=
    dstepResultRel_dstep_cases hrelK
  have hSucc : holStepN env (k + 1) (.dstep dsta deva dcs) =
      holDstep env dstK devK dcsK := by
    rw [(holStepNAtDef env (.dstep dsta deva dcs) k).2, hK]
  have hDtype : holDstep env dstK devK dcsK = .dtypeError := by
    rw [← hSucc, hstepSame, hh]
  have hnot : ¬ (isDffi (holDstep env dstK devK dcsK) = true) := by
    rw [hDtype]
    simp [isDffi]
  obtain ⟨hrelStep, _⟩ :=
    holDstepResultRelSingle dstK devK dcsK (stK, dev2K, dcsK) env
      ⟨DstepResultRel.dstep hdrelK hdevK, hnot⟩
  rw [hDtype] at hrelStep
  have hsm : smallDeclStep env (stK, dev2K, dcsK) =
      .dabort .typeError := dstepResultRel_dtypeError_out hrelStep
  have hrtc : Relation.ReflTransGen (smallDeclStepReln env)
      (st0, devb, dcs) (stK, dev2K, dcsK) :=
    (holDeclStepRelnEqStepNCml env (st0, devb, dcs)
      (stK, dev2K, dcsK)).mpr ⟨k, hsmallK⟩
  have hget : dgetFfi (stepNCml env k (.dstep (st0, devb, dcs))) =
      some stK.ffi := by
    rw [hsmallK]
    rfl
  have hffi0 := hffiK stK.ffi hget
  have hffiEq : stK.ffi = st0.ffi := by
    have hsome : some st0.ffi = some stK.ffi := hffi0
    exact (Option.some.inj hsome).symm
  refine ⟨(stK, dev2K, dcsK), stK.ffi, ?_, rfl, ?_, hsm⟩
  · simpa [st0] using hrtc
  · rw [hffiEq]

private theorem tracePrefixDecError_forward {α : Type} :
    ∀ (n : Nat) (dsta : Dstate) (st : State α) (deva : Deval)
      (devb : DeclEval) (oracle : HolOracle α) (ffiSt : α)
      (env : SemEnv Value) (dcs : List DeclCtxtFrame)
      (io : List HolIoEvent),
      dstateRel dsta st → DevalRel deva devb →
      tracePrefix n (oracle, ffiSt)
          (holInterp env (.dstep dsta deva dcs)) =
        (io, some ItreeResult.error) →
      ∃ (dst : SmallDeclState α) (ffi' : HolFfiState α),
        Relation.ReflTransGen (smallDeclStepReln env)
          ({ st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents },
            devb, dcs) dst ∧
        dgetFfi (.dstep dst) = some ffi' ∧
        ffi'.ioEvents = st.ffi.ioEvents ++ io ∧
        smallDeclStep env dst = .dabort .typeError := by
  intro n
  induction n with
  | zero =>
      intro dsta st deva devb oracle ffiSt env dcs io hdrel hdevrel hn
      simp [tracePrefix] at hn
  | succ k ih =>
      intro dsta st deva devb oracle ffiSt env dcs io hdrel hdevrel hn
      let st0 : State α :=
        { st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents }
      have hdrel0 : dstateRel dsta st0 := dstateRel_setFfi dsta st _ hdrel
      have hrel0 : DstepResultRel (.dstep dsta deva dcs)
          (.dstep (st0, devb, dcs)) := DstepResultRel.dstep hdrel0 hdevrel
      rw [(holTracePrefixInterp oracle ffiSt env
        (.dstep dsta deva dcs) k).2] at hn
      cases hs : holStepUntilHalt env (.dstep dsta deva dcs) with
      | ret =>
          simp [hs] at hn
      | div =>
          simp [hs] at hn
      | err =>
          simp [hs] at hn
          obtain ⟨dst, ffi', hrtc, hget, hioeq, hsm⟩ :=
            tracePrefixDec_err_forward dsta st deva devb oracle ffiSt env dcs
              hdrel hdevrel hs
          exact ⟨dst, ffi', hrtc, hget, by simpa [hn] using hioeq, hsm⟩
      | act dstA ev locsA patA dcsA =>
          rcases ev with ⟨s0, conf, ws, lnum, env', cs⟩
          simp only [hs] at hn
          cases hor : oracle s0 ffiSt conf ws with
          | final outcome =>
              by_cases hk0 : k = 0
              · subst hk0
                simp [hor] at hn
              · simp [hor, hk0] at hn
          | ret ffiSt' ws' =>
              by_cases hlen : ws.length = ws'.length
              · cases htail : tracePrefix k (oracle, ffiSt')
                    (holInterp env (.dstep { dstA with
                      refs := dstA.refs.set lnum (.w8array ws') }
                      (.expVal env' (.val (.conv none [])) cs locsA patA)
                      dcsA)) with
                | mk iot rest =>
                    simp [hor, hlen, htail] at hn
                    obtain ⟨hioEq, hrest⟩ := hn
                    have hiotail : io =
                        HolIoEvent.mk s0 conf (ws.zip ws') :: iot :=
                      hioEq.symm
                    rw [hrest] at htail
                    obtain ⟨j, dstK, devK, dcsK, hstepK, hDffi, hminJ⟩ :=
                      holStepUntilHalt_act_step env dsta deva dcs dstA
                        (s0, conf, ws, lnum, env', cs) locsA patA dcsA hs
                    have hnotDffiK : ¬ (isDffi (holStepN env j
                        (.dstep dsta deva dcs)) = true) := by
                      rw [hstepK]
                      simp [isDffi]
                    obtain ⟨hrelK, hffiK⟩ :=
                      holDstepResultRelN j dsta deva dcs (st0, devb, dcs) env
                        ⟨hrel0, hnotDffiK⟩
                    rw [hstepK] at hrelK
                    obtain ⟨stL, dev2L, hsmallK, hdrelL, hdevL⟩ :=
                      dstepResultRel_dstep_cases hrelK
                    have hrtc1 : Relation.ReflTransGen
                        (smallDeclStepReln env) (st0, devb, dcs)
                        (stL, dev2L, dcsK) :=
                      (holDeclStepRelnEqStepNCml env (st0, devb, dcs)
                        (stL, dev2L, dcsK)).mpr ⟨j, hsmallK⟩
                    cases s0 with
                    | sharedMem mop =>
                        exact absurd rfl
                          (holDstepNotSharedMem env dstK devK dcsK dstA
                            (.sharedMem mop) conf ws lnum env' cs locsA
                            patA dcsA mop hDffi)
                    | extCall sName =>
                        obtain ⟨envA, ffi, confA, cs2, b, hconfEq,
                            hdevKEq, hdev2LEq, hlook, hsne, hdgetL,
                            hsmStep⟩ :=
                          holDstepResultRelSingleFFIStrong
                            (α := α) dstK devK dcsK stL dev2L dcsK env
                            dstA sName conf ws lnum env' cs locsA patA
                            dcsA
                            ⟨DstepResultRel.dstep hdrelL hdevL, hDffi⟩
                        obtain ⟨_envA', _confA', _b', hdstEq, hdcsEq,
                            _hdevEq', _hconfEq', _hlookEq', _hsneEq'⟩ :=
                          (holDstepToDffi env dstK devK dcsK dstA sName conf
                            ws lnum env' cs locsA patA dcsA).mp hDffi
                        subst dstA
                        subst dcsA
                        have hget : dgetFfi (stepNCml env j
                            (.dstep (st0, devb, dcs))) = some stL.ffi := by
                          rw [hsmallK]
                          rfl
                        have hget0 := hffiK stL.ffi hget
                        have hffiStL : stL.ffi = st0.ffi := by
                          have hsome : some st0.ffi = some stL.ffi := hget0
                          exact (Option.some.inj hsome).symm
                        have hffiEq : ffi = st0.ffi := by
                          have hsome : some stL.ffi = some ffi := hdgetL
                          have h1 : stL.ffi = ffi :=
                            Option.some.inj hsome
                          exact h1.symm.trans hffiStL
                        let evt : HolIoEvent :=
                          HolIoEvent.mk (.extCall sName) conf (ws.zip ws')
                        let ffi2 : HolFfiState α :=
                          HolFfiState.mk stL.ffi.oracle ffiSt'
                            (stL.ffi.ioEvents ++ [evt])
                        let st2 : State α :=
                          { stL with refs := stL.refs.set lnum (.w8array ws'), ffi := ffi2 }
                        let deva2 : DeclEval :=
                          .expVal env' (.val (.conv none [])) cs2 locsA patA
                        have hsmStep2 : smallDeclStep env (stL, dev2L, dcsK) =
                            .dstep (st2, deva2, dcsK) := by
                          rw [hsmStep, hffiEq]
                          dsimp only [st0]
                          rw [hor]
                          dsimp only
                          have hlen' : ¬ ws'.length ≠ ws.length := by
                            omega
                          rw [ite_eq_right hlen']
                        have hrtc12 : Relation.ReflTransGen
                            (smallDeclStepReln env) (st0, devb, dcs)
                            (st2, deva2, dcsK) :=
                          Relation.ReflTransGen.tail hrtc1 hsmStep2
                        let dsta' : Dstate :=
                          { dstK with refs := dstK.refs.set lnum (.w8array ws') }
                        let deva' : Deval :=
                          .expVal env' (.val (.conv none [])) cs locsA patA
                        rw [hdevKEq, hdev2LEq] at hdevL
                        have hctxtTail : ctxtRel cs cs2 := by
                          cases hdevL with
                          | expVal hctxt =>
                              unfold ctxtRel at hctxt ⊢
                              cases hctxt with
                              | cons _ htail => exact htail
                        have hdrel' : dstateRel dsta' st2 := by
                          unfold dstateRel at hdrelL
                          rcases hdrelL with ⟨hr, h1, h2, h3⟩
                          simp [dstateRel, dsta', st2, hr, h1, h2, h3]
                        have hdevrel' : DevalRel deva' deva2 :=
                          DevalRel.expVal hctxtTail
                        have htail' : tracePrefix k (oracle, ffiSt')
                            (holInterp env (.dstep dsta' deva' dcsK)) =
                              (iot, some ItreeResult.error) := by
                          simpa [dsta', deva'] using htail
                        obtain ⟨dstF, ffiF, hrtcIH, hgetIH, hioIH,
                            hsmIH⟩ :=
                          ih dsta' st2 deva' deva2 oracle ffiSt' env
                            dcsK iot hdrel' hdevrel' htail'
                        have hst2Start :
                            { st2 with ffi :=
                              HolFfiState.mk oracle ffiSt' st2.ffi.ioEvents } =
                              st2 := by
                          simp [st2, ffi2, hffiStL, st0]
                        have hrtcIH' : Relation.ReflTransGen
                            (smallDeclStepReln env) (st2, deva2, dcsK)
                            dstF := by
                          simpa [hst2Start] using hrtcIH
                        have hrtcAll : Relation.ReflTransGen
                            (smallDeclStepReln env) (st0, devb, dcs)
                            dstF := hrtc12.trans hrtcIH'
                        have hst2io : st2.ffi.ioEvents =
                            st.ffi.ioEvents ++ [evt] := by
                          simp [st2, ffi2, hffiStL, st0]
                        have hioTarget : ffiF.ioEvents =
                            st.ffi.ioEvents ++ io := by
                          rw [hioIH, hst2io, hiotail]
                          simp [List.append_assoc, evt]
                        exact ⟨dstF, ffiF, hrtcAll, hgetIH, hioTarget,
                          hsmIH⟩
              · have hne : ws.length ≠ ws'.length := hlen
                by_cases hk0 : k = 0
                · subst hk0
                  simp [hor, hne] at hn
                · simp [hor, hne] at hn
                  rw [ite_eq_right hk0] at hn
                  simp at hn

private theorem holInterp_ret_error_iff (env : SemEnv Value)
    (e : DstepResult) :
    holInterp env e = holDivTreeRet .error ↔
      holStepUntilHalt env e = .err := by
  rw [holInterpEq env e]
  cases h : holStepUntilHalt env e with
  | err => simp
  | ret =>
      simp only [reduceCtorEq, iff_false]
      intro hEq
      have hR : (ItreeResult.termination : ItreeResult) = .error :=
        (holDivRet_inj _ _).mp hEq
      cases hR
  | div =>
      simp only [reduceCtorEq, iff_false]
      intro hEq
      exact (holDivItree_distinct.1 ItreeResult.error) hEq.symm
  | act dst ev locs pat dcs =>
      simp only [reduceCtorEq, iff_false]
      intro hEq
      exact (holDivItree_distinct.2.1 ItreeResult.error _ _) hEq.symm

/-- HOL `interp_Ret_Termination`
    (`itree_semanticsEquivScript.sml:626-700`).
    Longer than 2x HOL's 66-line proof because the halt-index minimality and
    FFI-preservation chains are spelled out explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "interp_Ret_Termination" 626]
theorem holInterpRetTermination {α : Type} (dst : Dstate) (st : State α)
    (deva : Deval) (devb : DeclEval) (env : SemEnv Value)
    (dcs : List DeclCtxtFrame)
    (h : dstateRel dst st ∧ DevalRel deva devb) :
    (holInterp env (.dstep dst deva dcs) =
        holDivTreeRet .termination ↔
      (∃ (v : SemEnv Value) (st' : State α),
        smallEvalDec env (st, devb, dcs) (st', .val v) ∧
        st.ffi = st'.ffi) ∨
      (∃ (v : Value) (st' : State α),
        smallEvalDec env (st, devb, dcs) (st', .err (.raise v)) ∧
        st.ffi = st'.ffi)) := by
  rcases h with ⟨hdrel, hdevrel⟩
  have hrel0 : DstepResultRel (.dstep dst deva dcs)
      (.dstep (st, devb, dcs)) := DstepResultRel.dstep hdrel hdevrel
  constructor
  · intro hInterp
    have hret := (holInterp_ret_termination_iff env _).mp hInterp
    obtain ⟨n, hh⟩ := (holStepUntilHalt_ret_iff env _).mp hret
    have hhalt : holIsHalt (holStepN env n (.dstep dst deva dcs)) = true := by
      rcases hh with hd | ⟨v, hr⟩
      · rw [hd]
        rfl
      · rw [hr]
        rfl
    obtain ⟨m, _hmn, hstepSame, hmin⟩ :=
      holIsHaltStepNMin n env (.dstep dst deva dcs) hhalt
    have hm0 : m ≠ 0 := by
      intro hm
      subst hm
      have hstep0 : holStepN env 0 (.dstep dst deva dcs) =
          .dstep dst deva dcs := rfl
      rw [hstep0] at hstepSame
      rcases hh with hd | ⟨v, hr⟩
      · rw [hd] at hstepSame
        cases hstepSame
      · rw [hr] at hstepSame
        cases hstepSame
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have hnotHaltK : ¬ (holIsHalt (holStepN env k
        (.dstep dst deva dcs)) = true) := hmin k (Nat.lt_succ_self k)
    have hkform : ∃ (dstK : Dstate) (devK : Deval)
        (dcsK : List DeclCtxtFrame),
        holStepN env k (.dstep dst deva dcs) = .dstep dstK devK dcsK := by
      cases hk : holStepN env k (.dstep dst deva dcs) with
      | dstep dstK devK dcsK => exact ⟨dstK, devK, dcsK, rfl⟩
      | dtypeError => simp [holIsHalt, hk] at hnotHaltK
      | ddone => simp [holIsHalt, hk] at hnotHaltK
      | draise v => simp [holIsHalt, hk] at hnotHaltK
      | dffi stK ev l p c => simp [holIsHalt, hk] at hnotHaltK
    obtain ⟨dstK, devK, dcsK, hK⟩ := hkform
    have hnotDffiK : ¬ (isDffi (holStepN env k
        (.dstep dst deva dcs)) = true) := by
      rw [hK]
      simp [isDffi]
    obtain ⟨hrelK, hffiK⟩ :=
      holDstepResultRelN k dst deva dcs (st, devb, dcs) env
        ⟨hrel0, hnotDffiK⟩
    rw [hK] at hrelK
    obtain ⟨stK, dev2K, hsmallK, hdrelK, hdevK⟩ :=
      dstepResultRel_dstep_cases hrelK
    have hSucc : holStepN env (k + 1) (.dstep dst deva dcs) =
        holDstep env dstK devK dcsK := by
      rw [(holStepNAtDef env (.dstep dst deva dcs) k).2, hK]
    rcases hh with hd | ⟨v, hr⟩
    · have hDdone : holDstep env dstK devK dcsK = .ddone := by
        rw [← hSucc, hstepSame, hd]
      obtain ⟨eEnv, hdevKEnv, hdcsK⟩ :=
        (holDstepToDdone env dstK devK dcsK).mp hDdone
      have hdev2K : dev2K = .env eEnv := by
        rw [hdevKEnv] at hdevK
        cases hdevK
        rfl
      have hsmallKEnv : stepNCml env k (.dstep (st, devb, dcs)) =
          .dstep (stK, .env eEnv, []) := by
        rw [hsmallK, hdcsK, hdev2K]
      have hffiEq : st.ffi = stK.ffi := by
        have hget : dgetFfi (stepNCml env k (.dstep (st, devb, dcs))) =
            some stK.ffi := by
          rw [hsmallKEnv]
          rfl
        have hget0 := hffiK stK.ffi hget
        simpa [dgetFfi] using hget0
      have hsmallEval : smallEvalDec env (st, devb, dcs) (stK, .val eEnv) := by
        have h1 := (holSmallEvalDecEqStepNCml env (st, devb, dcs) stK eEnv
          bindExnV .typeError).1
        exact h1.mpr ⟨k, hsmallKEnv⟩
      exact Or.inl ⟨eEnv, stK, hsmallEval, hffiEq⟩
    · have hDra : holDstep env dstK devK dcsK = .draise v := by
        rw [← hSucc, hstepSame, hr]
      have hnot : ¬ (isDffi (holDstep env dstK devK dcsK) = true) := by
        rw [hDra]
        simp [isDffi]
      obtain ⟨hrelStep, _⟩ :=
        holDstepResultRelSingle dstK devK dcsK (stK, dev2K, dcsK) env
          ⟨DstepResultRel.dstep hdrelK hdevK, hnot⟩
      rw [hDra] at hrelStep
      have hsmRaise : smallDeclStep env (stK, dev2K, dcsK) = .draise v :=
        dstepResultRel_draise_out hrelStep
      have hsmallEval : smallEvalDec env (st, devb, dcs)
          (stK, .err (.raise v)) := by
        have h2 := (holSmallEvalDecEqStepNCml env (st, devb, dcs) stK
          emptyDecEnv v .typeError).2.1
        exact h2.mpr ⟨k, dev2K, dcsK, hsmallK, hsmRaise⟩
      have hffiEq : st.ffi = stK.ffi := by
        have hget : dgetFfi (stepNCml env k (.dstep (st, devb, dcs))) =
            some stK.ffi := by
          rw [hsmallK]
          rfl
        have hget0 := hffiK stK.ffi hget
        simpa [dgetFfi] using hget0
      exact Or.inr ⟨v, stK, hsmallEval, hffiEq⟩
  · rintro (⟨vEnv, st', hsmall, hffi⟩ | ⟨v, st', hsmall, hffi⟩)
    · obtain ⟨n, hn⟩ :=
        (holSmallEvalDecEqStepNCml env (st, devb, dcs) st' vEnv
          bindExnV .typeError).1.mp hsmall
      have hffiEq : dgetFfi (stepNCml env n (.dstep (st, devb, dcs))) =
          dgetFfi (.dstep (st, devb, dcs)) := by
        rw [hn]
        simp [dgetFfi, hffi]
      have hrelN := holDstepResultRelN' n dst deva dcs (st, devb, dcs) env
        ⟨hffiEq, hrel0⟩
      rw [hn] at hrelN
      obtain ⟨dstK, dev1K, hstepN, _hdrelK, hdevK⟩ :=
        dstepResultRel_dstep_eq hrelN
      have hdev1K : dev1K = .env vEnv := by
        cases hdevK
        rfl
      have hSucc : holStepN env (n + 1) (.dstep dst deva dcs) = .ddone := by
        rw [(holStepNAtDef env (.dstep dst deva dcs) n).2, hstepN, hdev1K]
        simp [holDstep, holDcontinue]
      have hret := (holStepUntilHalt_ret_iff env (.dstep dst deva dcs)).mpr
        ⟨n + 1, Or.inl hSucc⟩
      exact (holInterp_ret_termination_iff env (.dstep dst deva dcs)).mpr hret
    · obtain ⟨n, dev', dcs', hn, hsm⟩ :=
        (holSmallEvalDecEqStepNCml env (st, devb, dcs) st' emptyDecEnv
          v .typeError).2.1.mp hsmall
      have hffiEq : dgetFfi (stepNCml env n (.dstep (st, devb, dcs))) =
          dgetFfi (.dstep (st, devb, dcs)) := by
        rw [hn]
        simp [dgetFfi, hffi]
      have hrelN := holDstepResultRelN' n dst deva dcs (st, devb, dcs) env
        ⟨hffiEq, hrel0⟩
      rw [hn] at hrelN
      obtain ⟨dstK, dev1K, hstepN, hdrelK, hdevK⟩ :=
        dstepResultRel_dstep_eq hrelN
      have hnot : ¬ (isDffi (holDstep env dstK dev1K dcs') = true) := by
        intro hbad
        obtain ⟨dstF, s, ev0, l, p, dcsF, hstepDffi⟩ :=
          (holIsDffiDef _).mp hbad
        rcases ev0 with ⟨ws1, ws2, lnum, env'', cs⟩
        obtain ⟨_ffi0, _hffi0, hdisj⟩ :=
          holDstepResultRelSingleFFI (α := α) (β := Unit)
            dstK dev1K dcs' (st', dev', dcs') env dstF s ws1 ws2 lnum
            env'' cs () l p dcsF
            ⟨DstepResultRel.dstep hdrelK hdevK, hstepDffi⟩
        rcases hdisj with ⟨_ffi', hget', _⟩ | ⟨_, hstepAbort⟩
        · rw [hsm] at hget'
          simp [dgetFfi] at hget'
        · rw [hsm] at hstepAbort
          cases hstepAbort
      obtain ⟨hrelStep, _⟩ :=
        holDstepResultRelSingle dstK dev1K dcs' (st', dev', dcs') env
          ⟨DstepResultRel.dstep hdrelK hdevK, hnot⟩
      rw [hsm] at hrelStep
      have hDra : holDstep env dstK dev1K dcs' = .draise v :=
        dstepResultRel_draise_in hrelStep
      have hSucc : holStepN env (n + 1) (.dstep dst deva dcs) = .draise v := by
        rw [(holStepNAtDef env (.dstep dst deva dcs) n).2, hstepN]
        simp [hDra]
      have hret := (holStepUntilHalt_ret_iff env (.dstep dst deva dcs)).mpr
        ⟨n + 1, Or.inr ⟨v, hSucc⟩⟩
      exact (holInterp_ret_termination_iff env (.dstep dst deva dcs)).mpr hret

/-- HOL `interp_Ret_Error`
    (`itree_semanticsEquivScript.sml:702-746`).
    Longer than 2x HOL's 44-line proof because the halt-index minimality and
    FFI-preservation chains are spelled out explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "interp_Ret_Error" 702]
theorem holInterpRetError {α : Type} (dst : Dstate) (st : State α)
    (deva : Deval) (devb : DeclEval) (env : SemEnv Value)
    (dcs : List DeclCtxtFrame)
    (h : dstateRel dst st ∧ DevalRel deva devb) :
    (holInterp env (.dstep dst deva dcs) = holDivTreeRet .error ↔
      ∃ st' : State α,
        smallEvalDec env (st, devb, dcs) (st', .err (.abort .typeError)) ∧
        st.ffi = st'.ffi) := by
  rcases h with ⟨hdrel, hdevrel⟩
  have hrel0 : DstepResultRel (.dstep dst deva dcs)
      (.dstep (st, devb, dcs)) := DstepResultRel.dstep hdrel hdevrel
  constructor
  · intro hInterp
    have herr := (holInterp_ret_error_iff env _).mp hInterp
    obtain ⟨n, hh⟩ := (holStepUntilHalt_err_iff env _).mp herr
    have hhalt : holIsHalt (holStepN env n (.dstep dst deva dcs)) = true := by
      rw [hh]
      rfl
    obtain ⟨m, _hmn, hstepSame, hmin⟩ :=
      holIsHaltStepNMin n env (.dstep dst deva dcs) hhalt
    have hm0 : m ≠ 0 := by
      intro hm
      subst hm
      have hstep0 : holStepN env 0 (.dstep dst deva dcs) =
          .dstep dst deva dcs := rfl
      rw [hstep0] at hstepSame
      rw [hh] at hstepSame
      cases hstepSame
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have hnotHaltK : ¬ (holIsHalt (holStepN env k
        (.dstep dst deva dcs)) = true) := hmin k (Nat.lt_succ_self k)
    have hkform : ∃ (dstK : Dstate) (devK : Deval)
        (dcsK : List DeclCtxtFrame),
        holStepN env k (.dstep dst deva dcs) = .dstep dstK devK dcsK := by
      cases hk : holStepN env k (.dstep dst deva dcs) with
      | dstep dstK devK dcsK => exact ⟨dstK, devK, dcsK, rfl⟩
      | dtypeError => simp [holIsHalt, hk] at hnotHaltK
      | ddone => simp [holIsHalt, hk] at hnotHaltK
      | draise v => simp [holIsHalt, hk] at hnotHaltK
      | dffi stK ev l p c => simp [holIsHalt, hk] at hnotHaltK
    obtain ⟨dstK, devK, dcsK, hK⟩ := hkform
    have hnotDffiK : ¬ (isDffi (holStepN env k
        (.dstep dst deva dcs)) = true) := by
      rw [hK]
      simp [isDffi]
    obtain ⟨hrelK, hffiK⟩ :=
      holDstepResultRelN k dst deva dcs (st, devb, dcs) env
        ⟨hrel0, hnotDffiK⟩
    rw [hK] at hrelK
    obtain ⟨stK, dev2K, hsmallK, hdrelK, hdevK⟩ :=
      dstepResultRel_dstep_cases hrelK
    have hSucc : holStepN env (k + 1) (.dstep dst deva dcs) =
        holDstep env dstK devK dcsK := by
      rw [(holStepNAtDef env (.dstep dst deva dcs) k).2, hK]
    have hErr : holDstep env dstK devK dcsK = .dtypeError := by
      rw [← hSucc, hstepSame, hh]
    have hnot : ¬ (isDffi (holDstep env dstK devK dcsK) = true) := by
      rw [hErr]
      simp [isDffi]
    obtain ⟨hrelStep, _⟩ :=
      holDstepResultRelSingle dstK devK dcsK (stK, dev2K, dcsK) env
        ⟨DstepResultRel.dstep hdrelK hdevK, hnot⟩
    rw [hErr] at hrelStep
    have hsmAbort : smallDeclStep env (stK, dev2K, dcsK) =
        .dabort .typeError := dstepResultRel_dtypeError_out hrelStep
    have hffiEq : st.ffi = stK.ffi := by
      have hget : dgetFfi (stepNCml env k (.dstep (st, devb, dcs))) =
          some stK.ffi := by
        rw [hsmallK]
        rfl
      have hget0 := hffiK stK.ffi hget
      simpa [dgetFfi] using hget0
    have hsmallEval : smallEvalDec env (st, devb, dcs)
        (stK, .err (.abort .typeError)) := by
      have h3 := (holSmallEvalDecEqStepNCml env (st, devb, dcs) stK
        emptyDecEnv bindExnV .typeError).2.2
      exact h3.mpr ⟨k, dev2K, dcsK, hsmallK, hsmAbort⟩
    exact ⟨stK, hsmallEval, hffiEq⟩
  · rintro ⟨st', hsmall, hffi⟩
    obtain ⟨n, dev', dcs', hn, hsm⟩ :=
      (holSmallEvalDecEqStepNCml env (st, devb, dcs) st' emptyDecEnv
        bindExnV .typeError).2.2.mp hsmall
    have hffiEq : dgetFfi (stepNCml env n (.dstep (st, devb, dcs))) =
        dgetFfi (.dstep (st, devb, dcs)) := by
      rw [hn]
      simp [dgetFfi, hffi]
    have hrelN := holDstepResultRelN' n dst deva dcs (st, devb, dcs) env
      ⟨hffiEq, hrel0⟩
    rw [hn] at hrelN
    obtain ⟨dstK, dev1K, hstepN, hdrelK, hdevK⟩ :=
      dstepResultRel_dstep_eq hrelN
    have hnot : ¬ (isDffi (holDstep env dstK dev1K dcs') = true) := by
      intro hbad
      obtain ⟨dstF, s, ev0, l, p, dcsF, hstepDffi⟩ :=
        (holIsDffiDef _).mp hbad
      rcases ev0 with ⟨ws1, ws2, lnum, env'', cs⟩
      obtain ⟨_ffi0, _hffi0, hdisj⟩ :=
        holDstepResultRelSingleFFI (α := α) (β := Unit)
          dstK dev1K dcs' (st', dev', dcs') env dstF s ws1 ws2 lnum
          env'' cs () l p dcsF
          ⟨DstepResultRel.dstep hdrelK hdevK, hstepDffi⟩
      rcases hdisj with ⟨_ffi', hget', _⟩ | ⟨_, hstepAbort⟩
      · rw [hsm] at hget'
        simp [dgetFfi] at hget'
      · rw [hsm] at hstepAbort
        cases hstepAbort
    obtain ⟨hrelStep, _⟩ :=
      holDstepResultRelSingle dstK dev1K dcs' (st', dev', dcs') env
        ⟨DstepResultRel.dstep hdrelK hdevK, hnot⟩
    rw [hsm] at hrelStep
    have hErr : holDstep env dstK dev1K dcs' = .dtypeError :=
      dstepResultRel_dtypeError_in hrelStep
    have hSucc : holStepN env (n + 1) (.dstep dst deva dcs) = .dtypeError := by
      rw [(holStepNAtDef env (.dstep dst deva dcs) n).2, hstepN]
      simp [hErr]
    have herr := (holStepUntilHalt_err_iff env (.dstep dst deva dcs)).mpr
      ⟨n + 1, hSucc⟩
    exact (holInterp_ret_error_iff env (.dstep dst deva dcs)).mpr herr

private theorem list_eq_append_of_prefix {α : Type} {a b : List α}
    (h : a <+: b) : ∃ c, b = a ++ c := by
  refine ⟨List.drop a.length b, ?_⟩
  have ht := (List.prefix_iff_eq_take).mp h
  calc
    b = List.take a.length b ++ List.drop a.length b :=
      (List.take_append_drop a.length b).symm
    _ = a ++ List.drop a.length b :=
      (congrArg (fun x => x ++ List.drop a.length b) ht).symm

private theorem list_prefix_append_left_cancel {α : Type}
    (a b c : List α) (h : a ++ b <+: a ++ c) : b <+: c := by
  induction a with
  | nil => simpa using h
  | cons x xs ih =>
      rw [List.cons_append, List.cons_append, List.prefix_cons_inj] at h
      exact ih h

private theorem holInterp_dstep_eq (env : SemEnv Value) (dst : Dstate)
    (deva : Deval) (dcs : List DeclCtxtFrame) :
    holInterp env (.dstep dst deva dcs) =
      holInterp env (holDstep env dst deva dcs) := by
  rw [holInterpEq env (.dstep dst deva dcs),
    holInterpEq env (holDstep env dst deva dcs)]
  rw [holStepUntilHaltTakeStep dst deva dcs env (by simp [holIsHalt])]

private theorem dstepResultRel_ddone_out {α : Type} {b : DeclStepResult α}
    (h : DstepResultRel .ddone b) : b = .ddone := by
  cases h with
  | ddone => rfl

private theorem dstepResultRel_ddone_in {α : Type} {a : DstepResult}
    (h : DstepResultRel a (.ddone : DeclStepResult α)) : a = .ddone := by
  cases h with
  | ddone => rfl

private theorem tracePrefixDec_ret_forward {α : Type} (dsta : Dstate)
    (st : State α) (deva : Deval) (devb : DeclEval)
    (oracle : HolOracle α) (ffiSt : α) (env : SemEnv Value)
    (dcs : List DeclCtxtFrame)
    (hdrel : dstateRel dsta st) (hdevrel : DevalRel deva devb)
    (hRet : holStepUntilHalt env (.dstep dsta deva dcs) = .ret) :
    ∃ (dst : SmallDeclState α) (ffi' : HolFfiState α),
      Relation.ReflTransGen (smallDeclStepReln env)
        ({ st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents },
          devb, dcs) dst ∧
      dgetFfi (.dstep dst) = some ffi' ∧
      ffi'.ioEvents = st.ffi.ioEvents ∧
      (smallDeclStep env dst = .ddone ∨
        ∃ v : Value, smallDeclStep env dst = .draise v) := by
  let st0 : State α :=
    { st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents }
  have hdrel0 : dstateRel dsta st0 := dstateRel_setFfi dsta st _ hdrel
  have hrel0 : DstepResultRel (.dstep dsta deva dcs)
      (.dstep (st0, devb, dcs)) := DstepResultRel.dstep hdrel0 hdevrel
  obtain ⟨n, hh⟩ := (holStepUntilHalt_ret_iff env _).mp hRet
  have hhalt : holIsHalt (holStepN env n (.dstep dsta deva dcs)) = true := by
    rcases hh with hd | ⟨v, hr⟩
    · rw [hd]
      rfl
    · rw [hr]
      rfl
  obtain ⟨m, _hmn, hstepSame, hmin⟩ :=
    holIsHaltStepNMin n env (.dstep dsta deva dcs) hhalt
  have hm0 : m ≠ 0 := by
    intro hm
    subst hm
    have hstep0 : holStepN env 0 (.dstep dsta deva dcs) =
        .dstep dsta deva dcs := rfl
    rw [hstep0] at hstepSame
    rcases hh with hd | ⟨v, hr⟩
    · rw [hd] at hstepSame
      cases hstepSame
    · rw [hr] at hstepSame
      cases hstepSame
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hnotHaltK : ¬ (holIsHalt (holStepN env k
      (.dstep dsta deva dcs)) = true) := hmin k (Nat.lt_succ_self k)
  have hkform : ∃ (dstK : Dstate) (devK : Deval)
      (dcsK : List DeclCtxtFrame),
      holStepN env k (.dstep dsta deva dcs) = .dstep dstK devK dcsK := by
    cases hk : holStepN env k (.dstep dsta deva dcs) with
    | dstep dstK devK dcsK => exact ⟨dstK, devK, dcsK, rfl⟩
    | dtypeError => simp [holIsHalt, hk] at hnotHaltK
    | ddone => simp [holIsHalt, hk] at hnotHaltK
    | draise v => simp [holIsHalt, hk] at hnotHaltK
    | dffi stK ev l p c => simp [holIsHalt, hk] at hnotHaltK
  obtain ⟨dstK, devK, dcsK, hK⟩ := hkform
  have hnotDffiK : ¬ (isDffi (holStepN env k
      (.dstep dsta deva dcs)) = true) := by
    rw [hK]
    simp [isDffi]
  obtain ⟨hrelK, hffiK⟩ :=
    holDstepResultRelN k dsta deva dcs (st0, devb, dcs) env
      ⟨hrel0, hnotDffiK⟩
  rw [hK] at hrelK
  obtain ⟨stK, dev2K, hsmallK, hdrelK, hdevK⟩ :=
    dstepResultRel_dstep_cases hrelK
  have hSucc : holStepN env (k + 1) (.dstep dsta deva dcs) =
      holDstep env dstK devK dcsK := by
    rw [(holStepNAtDef env (.dstep dsta deva dcs) k).2, hK]
  have hget : dgetFfi (stepNCml env k (.dstep (st0, devb, dcs))) =
      some stK.ffi := by
    rw [hsmallK]
    rfl
  have hffi0 := hffiK stK.ffi hget
  have hffiEq : stK.ffi = st0.ffi := by
    have hsome : some st0.ffi = some stK.ffi := hffi0
    exact (Option.some.inj hsome).symm
  have hrtc : Relation.ReflTransGen (smallDeclStepReln env)
      (st0, devb, dcs) (stK, dev2K, dcsK) :=
    (holDeclStepRelnEqStepNCml env (st0, devb, dcs)
      (stK, dev2K, dcsK)).mpr ⟨k, hsmallK⟩
  have hioeq : stK.ffi.ioEvents = st.ffi.ioEvents := by
    rw [hffiEq]
  rcases hh with hd | ⟨v, hr⟩
  · have hDdone : holDstep env dstK devK dcsK = .ddone := by
      rw [← hSucc, hstepSame, hd]
    have hnot : ¬ (isDffi (holDstep env dstK devK dcsK) = true) := by
      rw [hDdone]
      simp [isDffi]
    obtain ⟨hrelStep, _⟩ :=
      holDstepResultRelSingle dstK devK dcsK (stK, dev2K, dcsK) env
        ⟨DstepResultRel.dstep hdrelK hdevK, hnot⟩
    rw [hDdone] at hrelStep
    have hsm : smallDeclStep env (stK, dev2K, dcsK) = .ddone :=
      dstepResultRel_ddone_out hrelStep
    refine ⟨(stK, dev2K, dcsK), stK.ffi, ?_, rfl, hioeq, Or.inl hsm⟩
    simpa [st0] using hrtc
  · have hDra : holDstep env dstK devK dcsK = .draise v := by
      rw [← hSucc, hstepSame, hr]
    have hnot : ¬ (isDffi (holDstep env dstK devK dcsK) = true) := by
      rw [hDra]
      simp [isDffi]
    obtain ⟨hrelStep, _⟩ :=
      holDstepResultRelSingle dstK devK dcsK (stK, dev2K, dcsK) env
        ⟨DstepResultRel.dstep hdrelK hdevK, hnot⟩
    rw [hDra] at hrelStep
    have hsm : smallDeclStep env (stK, dev2K, dcsK) = .draise v :=
      dstepResultRel_draise_out hrelStep
    refine ⟨(stK, dev2K, dcsK), stK.ffi, ?_, rfl, hioeq, Or.inr ⟨v, hsm⟩⟩
    simpa [st0] using hrtc

private theorem tracePrefixDecTermination_forward {α : Type} :
    ∀ (n : Nat) (dsta : Dstate) (st : State α) (deva : Deval)
      (devb : DeclEval) (oracle : HolOracle α) (ffiSt : α)
      (env : SemEnv Value) (dcs : List DeclCtxtFrame)
      (io : List HolIoEvent),
      dstateRel dsta st → DevalRel deva devb →
      tracePrefix n (oracle, ffiSt)
          (holInterp env (.dstep dsta deva dcs)) =
        (io, some ItreeResult.termination) →
      ∃ (dst : SmallDeclState α) (ffi' : HolFfiState α),
        Relation.ReflTransGen (smallDeclStepReln env)
          ({ st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents },
            devb, dcs) dst ∧
        dgetFfi (.dstep dst) = some ffi' ∧
        ffi'.ioEvents = st.ffi.ioEvents ++ io ∧
        (smallDeclStep env dst = .ddone ∨
          ∃ v : Value, smallDeclStep env dst = .draise v) := by
  intro n
  induction n with
  | zero =>
      intro dsta st deva devb oracle ffiSt env dcs io hdrel hdevrel hn
      simp [tracePrefix] at hn
  | succ k ih =>
      intro dsta st deva devb oracle ffiSt env dcs io hdrel hdevrel hn
      let st0 : State α :=
        { st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents }
      have hdrel0 : dstateRel dsta st0 := dstateRel_setFfi dsta st _ hdrel
      have hrel0 : DstepResultRel (.dstep dsta deva dcs)
          (.dstep (st0, devb, dcs)) := DstepResultRel.dstep hdrel0 hdevrel
      rw [(holTracePrefixInterp oracle ffiSt env
        (.dstep dsta deva dcs) k).2] at hn
      cases hs : holStepUntilHalt env (.dstep dsta deva dcs) with
      | ret =>
          simp [hs] at hn
          obtain ⟨dst, ffi', hrtc, hget, hioeq, hdisj⟩ :=
            tracePrefixDec_ret_forward dsta st deva devb oracle ffiSt env dcs
              hdrel hdevrel hs
          exact ⟨dst, ffi', hrtc, hget, by simpa [hn] using hioeq, hdisj⟩
      | div =>
          simp [hs] at hn
      | err =>
          simp [hs] at hn
      | act dstA ev locsA patA dcsA =>
          rcases ev with ⟨s0, conf, ws, lnum, env', cs⟩
          simp only [hs] at hn
          cases hor : oracle s0 ffiSt conf ws with
          | final outcome =>
              by_cases hk0 : k = 0
              · subst hk0
                simp [hor] at hn
              · simp [hor, hk0] at hn
          | ret ffiSt' ws' =>
              by_cases hlen : ws.length = ws'.length
              · cases htail : tracePrefix k (oracle, ffiSt')
                    (holInterp env (.dstep { dstA with
                      refs := dstA.refs.set lnum (.w8array ws') }
                      (.expVal env' (.val (.conv none [])) cs locsA patA)
                      dcsA)) with
                | mk iot rest =>
                    simp [hor, hlen, htail] at hn
                    obtain ⟨hioEq, hrest⟩ := hn
                    have hiotail : io =
                        HolIoEvent.mk s0 conf (ws.zip ws') :: iot :=
                      hioEq.symm
                    rw [hrest] at htail
                    obtain ⟨j, dstK, devK, dcsK, hstepK, hDffi, hminJ⟩ :=
                      holStepUntilHalt_act_step env dsta deva dcs dstA
                        (s0, conf, ws, lnum, env', cs) locsA patA dcsA hs
                    have hnotDffiK : ¬ (isDffi (holStepN env j
                        (.dstep dsta deva dcs)) = true) := by
                      rw [hstepK]
                      simp [isDffi]
                    obtain ⟨hrelK, hffiK⟩ :=
                      holDstepResultRelN j dsta deva dcs (st0, devb, dcs) env
                        ⟨hrel0, hnotDffiK⟩
                    rw [hstepK] at hrelK
                    obtain ⟨stL, dev2L, hsmallK, hdrelL, hdevL⟩ :=
                      dstepResultRel_dstep_cases hrelK
                    have hrtc1 : Relation.ReflTransGen
                        (smallDeclStepReln env) (st0, devb, dcs)
                        (stL, dev2L, dcsK) :=
                      (holDeclStepRelnEqStepNCml env (st0, devb, dcs)
                        (stL, dev2L, dcsK)).mpr ⟨j, hsmallK⟩
                    cases s0 with
                    | sharedMem mop =>
                        exact absurd rfl
                          (holDstepNotSharedMem env dstK devK dcsK dstA
                            (.sharedMem mop) conf ws lnum env' cs locsA
                            patA dcsA mop hDffi)
                    | extCall sName =>
                        obtain ⟨envA, ffi, confA, cs2, b, hconfEq,
                            hdevKEq, hdev2LEq, hlook, hsne, hdgetL,
                            hsmStep⟩ :=
                          holDstepResultRelSingleFFIStrong
                            (α := α) dstK devK dcsK stL dev2L dcsK env
                            dstA sName conf ws lnum env' cs locsA patA
                            dcsA
                            ⟨DstepResultRel.dstep hdrelL hdevL, hDffi⟩
                        obtain ⟨_envA', _confA', _b', hdstEq, hdcsEq,
                            _hdevEq', _hconfEq', _hlookEq', _hsneEq'⟩ :=
                          (holDstepToDffi env dstK devK dcsK dstA sName conf
                            ws lnum env' cs locsA patA dcsA).mp hDffi
                        subst dstA
                        subst dcsA
                        have hget : dgetFfi (stepNCml env j
                            (.dstep (st0, devb, dcs))) = some stL.ffi := by
                          rw [hsmallK]
                          rfl
                        have hget0 := hffiK stL.ffi hget
                        have hffiStL : stL.ffi = st0.ffi := by
                          have hsome : some st0.ffi = some stL.ffi := hget0
                          exact (Option.some.inj hsome).symm
                        have hffiEq : ffi = st0.ffi := by
                          have hsome : some stL.ffi = some ffi := hdgetL
                          have h1 : stL.ffi = ffi :=
                            Option.some.inj hsome
                          exact h1.symm.trans hffiStL
                        let evt : HolIoEvent :=
                          HolIoEvent.mk (.extCall sName) conf (ws.zip ws')
                        let ffi2 : HolFfiState α :=
                          HolFfiState.mk stL.ffi.oracle ffiSt'
                            (stL.ffi.ioEvents ++ [evt])
                        let st2 : State α :=
                          { stL with refs := stL.refs.set lnum (.w8array ws'), ffi := ffi2 }
                        let deva2 : DeclEval :=
                          .expVal env' (.val (.conv none [])) cs2 locsA patA
                        have hsmStep2 : smallDeclStep env (stL, dev2L, dcsK) =
                            .dstep (st2, deva2, dcsK) := by
                          rw [hsmStep, hffiEq]
                          dsimp only [st0]
                          rw [hor]
                          dsimp only
                          have hlen' : ¬ ws'.length ≠ ws.length := by
                            omega
                          rw [ite_eq_right hlen']
                        have hrtc12 : Relation.ReflTransGen
                            (smallDeclStepReln env) (st0, devb, dcs)
                            (st2, deva2, dcsK) :=
                          Relation.ReflTransGen.tail hrtc1 hsmStep2
                        let dsta' : Dstate :=
                          { dstK with refs := dstK.refs.set lnum (.w8array ws') }
                        let deva' : Deval :=
                          .expVal env' (.val (.conv none [])) cs locsA patA
                        rw [hdevKEq, hdev2LEq] at hdevL
                        have hctxtTail : ctxtRel cs cs2 := by
                          cases hdevL with
                          | expVal hctxt =>
                              unfold ctxtRel at hctxt ⊢
                              cases hctxt with
                              | cons _ htail => exact htail
                        have hdrel' : dstateRel dsta' st2 := by
                          unfold dstateRel at hdrelL
                          rcases hdrelL with ⟨hr, h1, h2, h3⟩
                          simp [dstateRel, dsta', st2, hr, h1, h2, h3]
                        have hdevrel' : DevalRel deva' deva2 :=
                          DevalRel.expVal hctxtTail
                        have htail' : tracePrefix k (oracle, ffiSt')
                            (holInterp env (.dstep dsta' deva' dcsK)) =
                              (iot, some ItreeResult.termination) := by
                          simpa [dsta', deva'] using htail
                        obtain ⟨dstF, ffiF, hrtcIH, hgetIH, hioIH,
                            hsmIH⟩ :=
                          ih dsta' st2 deva' deva2 oracle ffiSt' env
                            dcsK iot hdrel' hdevrel' htail'
                        have hst2Start :
                            { st2 with ffi :=
                              HolFfiState.mk oracle ffiSt' st2.ffi.ioEvents } =
                              st2 := by
                          simp [st2, ffi2, hffiStL, st0]
                        have hrtcIH' : Relation.ReflTransGen
                            (smallDeclStepReln env) (st2, deva2, dcsK)
                            dstF := by
                          simpa [hst2Start] using hrtcIH
                        have hrtcAll : Relation.ReflTransGen
                            (smallDeclStepReln env) (st0, devb, dcs)
                            dstF := hrtc12.trans hrtcIH'
                        have hst2io : st2.ffi.ioEvents =
                            st.ffi.ioEvents ++ [evt] := by
                          simp [st2, ffi2, hffiStL, st0]
                        have hioTarget : ffiF.ioEvents =
                            st.ffi.ioEvents ++ io := by
                          rw [hioIH, hst2io, hiotail]
                          simp [List.append_assoc, evt]
                        exact ⟨dstF, ffiF, hrtcAll, hgetIH, hioTarget,
                          hsmIH⟩
              · have hne : ws.length ≠ ws'.length := hlen
                by_cases hk0 : k = 0
                · subst hk0
                  simp [hor, hne] at hn
                · simp [hor, hne] at hn
                  rw [ite_eq_right hk0] at hn
                  simp at hn

private theorem tracePrefixDec_act_abort_forward {α : Type}
    (dsta : Dstate) (st : State α) (deva : Deval) (devb : DeclEval)
    (oracle : HolOracle α) (ffiSt : α) (env : SemEnv Value)
    (dcs : List DeclCtxtFrame) (hdrel : dstateRel dsta st)
    (hdevrel : DevalRel deva devb) (dstA : Dstate) (sName : MlString)
    (conf0 ws0 : List (BitVec 8)) (lnum : Nat) (env' : SemEnv Value)
    (cs : List Ctxt) (locsA : Locs) (patA : Pat)
    (dcsA : List DeclCtxtFrame) (outcome0 : HolFfiOutcome)
    (hs : holStepUntilHalt env (.dstep dsta deva dcs) =
      .act dstA (.extCall sName, conf0, ws0, lnum, env', cs)
        locsA patA dcsA)
    (hOracle :
      (match oracle (.extCall sName) ffiSt conf0 ws0 with
        | .ret _ffi' ws' => ws0.length ≠ ws'.length ∧
            outcome0 = HolFfiOutcome.failed
        | .final o => outcome0 = o)) :
    ∃ (dst : SmallDeclState α) (ffi' : HolFfiState α),
      Relation.ReflTransGen (smallDeclStepReln env)
        ({ st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents },
          devb, dcs) dst ∧
      dgetFfi (.dstep dst) = some ffi' ∧
      ffi'.ioEvents = st.ffi.ioEvents ∧
      smallDeclStep env dst =
        .dabort (.ffiError
          (HolFinalEvent.mk (.extCall sName) conf0 ws0 outcome0)) := by
  let st0 : State α :=
    { st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents }
  have hdrel0 : dstateRel dsta st0 := dstateRel_setFfi dsta st _ hdrel
  have hrel0 : DstepResultRel (.dstep dsta deva dcs)
      (.dstep (st0, devb, dcs)) := DstepResultRel.dstep hdrel0 hdevrel
  obtain ⟨j, dstK, devK, dcsK, hstepK, hDffi, _hminJ⟩ :=
    holStepUntilHalt_act_step env dsta deva dcs dstA
      (.extCall sName, conf0, ws0, lnum, env', cs) locsA patA dcsA hs
  have hnotDffiK : ¬ (isDffi (holStepN env j
      (.dstep dsta deva dcs)) = true) := by
    rw [hstepK]
    simp [isDffi]
  obtain ⟨hrelK, hffiK⟩ :=
    holDstepResultRelN j dsta deva dcs (st0, devb, dcs) env
      ⟨hrel0, hnotDffiK⟩
  rw [hstepK] at hrelK
  obtain ⟨stL, dev2L, hsmallK, hdrelL, hdevL⟩ :=
    dstepResultRel_dstep_cases hrelK
  have hrtc : Relation.ReflTransGen (smallDeclStepReln env)
      (st0, devb, dcs) (stL, dev2L, dcsK) :=
    (holDeclStepRelnEqStepNCml env (st0, devb, dcs)
      (stL, dev2L, dcsK)).mpr ⟨j, hsmallK⟩
  obtain ⟨envA, ffi, confA, cs2, b, _hconfEq, hdevKEq, hdev2LEq,
      _hlook, _hsne, hdgetL, hsmStep⟩ :=
    holDstepResultRelSingleFFIStrong (α := α) dstK devK dcsK stL dev2L
      dcsK env dstA sName conf0 ws0 lnum env' cs locsA patA dcsA
      ⟨DstepResultRel.dstep hdrelL hdevL, hDffi⟩
  have hget : dgetFfi (stepNCml env j (.dstep (st0, devb, dcs))) =
      some stL.ffi := by
    rw [hsmallK]
    rfl
  have hget0 := hffiK stL.ffi hget
  have hffiStL : stL.ffi = st0.ffi := by
    have hsome : some st0.ffi = some stL.ffi := hget0
    exact (Option.some.inj hsome).symm
  have hffiEq : ffi = st0.ffi := by
    have hsome : some stL.ffi = some ffi := hdgetL
    have h1 : stL.ffi = ffi := Option.some.inj hsome
    exact h1.symm.trans hffiStL
  have hsm : smallDeclStep env (stL, dev2L, dcsK) =
      .dabort (.ffiError
        (HolFinalEvent.mk (.extCall sName) conf0 ws0 outcome0)) := by
    rw [hsmStep, hffiEq]
    dsimp only [st0]
    cases hor : oracle (.extCall sName) ffiSt conf0 ws0 with
    | final o =>
        rw [hor] at hOracle
        have ho : o = outcome0 := hOracle.symm
        dsimp only
        rw [ho]
    | ret ffi' ws' =>
        rw [hor] at hOracle
        obtain ⟨hne, hout⟩ := hOracle
        have hne' : ws'.length ≠ ws0.length := fun h => hne h.symm
        dsimp only
        rw [ite_eq_left hne']
        rw [hout]
  have hioeq : stL.ffi.ioEvents = st.ffi.ioEvents := by
    rw [hffiStL]
  refine ⟨(stL, dev2L, dcsK), stL.ffi, ?_, rfl, hioeq, hsm⟩
  simpa [st0] using hrtc

private theorem tracePrefixDecFinalFFI_forward {α : Type} :
    ∀ (n : Nat) (dsta : Dstate) (st : State α) (deva : Deval)
      (devb : DeclEval) (oracle : HolOracle α) (ffiSt : α)
      (env : SemEnv Value) (dcs : List DeclCtxtFrame)
      (io : List HolIoEvent) (s : HolFfiName)
      (conf ws : List (BitVec 8)) (outcome : HolFfiOutcome),
      dstateRel dsta st → DevalRel deva devb →
      tracePrefix n (oracle, ffiSt)
          (holInterp env (.dstep dsta deva dcs)) =
        (io, some (ItreeResult.finalFFI (s, conf, ws) outcome)) →
      ∃ (dst : SmallDeclState α) (ffi' : HolFfiState α),
        Relation.ReflTransGen (smallDeclStepReln env)
          ({ st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents },
            devb, dcs) dst ∧
        dgetFfi (.dstep dst) = some ffi' ∧
        ffi'.ioEvents = st.ffi.ioEvents ++ io ∧
        smallDeclStep env dst =
          .dabort (.ffiError (HolFinalEvent.mk s conf ws outcome)) := by
  intro n
  induction n with
  | zero =>
      intro dsta st deva devb oracle ffiSt env dcs io s conf ws outcome
        hdrel hdevrel hn
      simp [tracePrefix] at hn
  | succ k ih =>
      intro dsta st deva devb oracle ffiSt env dcs io s conf ws outcome
        hdrel hdevrel hn
      let st0 : State α :=
        { st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents }
      have hdrel0 : dstateRel dsta st0 := dstateRel_setFfi dsta st _ hdrel
      have hrel0 : DstepResultRel (.dstep dsta deva dcs)
          (.dstep (st0, devb, dcs)) := DstepResultRel.dstep hdrel0 hdevrel
      rw [(holTracePrefixInterp oracle ffiSt env
        (.dstep dsta deva dcs) k).2] at hn
      cases hs : holStepUntilHalt env (.dstep dsta deva dcs) with
      | ret =>
          simp [hs] at hn
      | div =>
          simp [hs] at hn
      | err =>
          simp [hs] at hn
      | act dstA ev locsA patA dcsA =>
          rcases ev with ⟨s0, conf0, ws0, lnum, env', cs⟩
          simp only [hs] at hn
          cases s0 with
          | sharedMem mop =>
              obtain ⟨j, dstK, devK, dcsK, _hstepK, hDffi, _⟩ :=
                holStepUntilHalt_act_step env dsta deva dcs dstA
                  (.sharedMem mop, conf0, ws0, lnum, env', cs)
                  locsA patA dcsA hs
              exact absurd rfl
                (holDstepNotSharedMem env dstK devK dcsK dstA
                  (.sharedMem mop) conf0 ws0 lnum env' cs locsA patA
                  dcsA mop hDffi)
          | extCall sName =>
              cases hor : oracle (.extCall sName) ffiSt conf0 ws0 with
              | final outcome0 =>
                  by_cases hk0 : k = 0
                  · subst hk0
                    simp [hor] at hn
                  · simp [hor, hk0] at hn
                    have hio : io = [] := hn.1
                    obtain ⟨⟨hsEq, hconfEq, hwsEq⟩, hout⟩ := hn.2
                    have hOracle :
                        (match oracle (.extCall sName) ffiSt conf0 ws0 with
                          | .ret _ffi' ws' => ws0.length ≠ ws'.length ∧
                              outcome0 = HolFfiOutcome.failed
                          | .final o => outcome0 = o) := by
                      simp [hor]
                    obtain ⟨dst, ffi', hrtc, hget, hioeq, hsm⟩ :=
                      tracePrefixDec_act_abort_forward dsta st deva devb
                        oracle ffiSt env dcs hdrel hdevrel dstA sName
                        conf0 ws0 lnum env' cs locsA patA dcsA outcome0
                        hs hOracle
                    refine ⟨dst, ffi', hrtc, hget, ?_, ?_⟩
                    · simpa [hio] using hioeq
                    · simpa [hsEq, hconfEq, hwsEq, hout] using hsm
              | ret ffiSt' ws' =>
                  by_cases hlen : ws0.length = ws'.length
                  · cases htail : tracePrefix k (oracle, ffiSt')
                        (holInterp env (.dstep { dstA with
                          refs := dstA.refs.set lnum (.w8array ws') }
                          (.expVal env' (.val (.conv none [])) cs locsA patA)
                          dcsA)) with
                    | mk iot rest =>
                        simp [hor, hlen, htail] at hn
                        obtain ⟨hioEq, hrest⟩ := hn
                        have hiotail : io =
                            HolIoEvent.mk (.extCall sName) conf0
                              (ws0.zip ws') :: iot := hioEq.symm
                        rw [hrest] at htail
                        obtain ⟨j, dstK, devK, dcsK, hstepK, hDffi,
                            _hminJ⟩ :=
                          holStepUntilHalt_act_step env dsta deva dcs dstA
                            (.extCall sName, conf0, ws0, lnum, env', cs)
                            locsA patA dcsA hs
                        have hnotDffiK : ¬ (isDffi (holStepN env j
                            (.dstep dsta deva dcs)) = true) := by
                          rw [hstepK]
                          simp [isDffi]
                        obtain ⟨hrelK, hffiK⟩ :=
                          holDstepResultRelN j dsta deva dcs (st0, devb, dcs)
                            env ⟨hrel0, hnotDffiK⟩
                        rw [hstepK] at hrelK
                        obtain ⟨stL, dev2L, hsmallK, hdrelL, hdevL⟩ :=
                          dstepResultRel_dstep_cases hrelK
                        have hrtc1 : Relation.ReflTransGen
                            (smallDeclStepReln env) (st0, devb, dcs)
                            (stL, dev2L, dcsK) :=
                          (holDeclStepRelnEqStepNCml env (st0, devb, dcs)
                            (stL, dev2L, dcsK)).mpr ⟨j, hsmallK⟩
                        obtain ⟨envA, ffi, confA, cs2, b, hconfEq,
                            hdevKEq, hdev2LEq, hlook, hsne, hdgetL,
                            hsmStep⟩ :=
                          holDstepResultRelSingleFFIStrong
                            (α := α) dstK devK dcsK stL dev2L dcsK env
                            dstA sName conf0 ws0 lnum env' cs locsA patA
                            dcsA
                            ⟨DstepResultRel.dstep hdrelL hdevL, hDffi⟩
                        obtain ⟨_envA', _confA', _b', hdstEq, hdcsEq,
                            _hdevEq', _hconfEq', _hlookEq', _hsneEq'⟩ :=
                          (holDstepToDffi env dstK devK dcsK dstA sName conf0
                            ws0 lnum env' cs locsA patA dcsA).mp hDffi
                        subst dstA
                        subst dcsA
                        have hget : dgetFfi (stepNCml env j
                            (.dstep (st0, devb, dcs))) = some stL.ffi := by
                          rw [hsmallK]
                          rfl
                        have hget0 := hffiK stL.ffi hget
                        have hffiStL : stL.ffi = st0.ffi := by
                          have hsome : some st0.ffi = some stL.ffi := hget0
                          exact (Option.some.inj hsome).symm
                        have hffiEq : ffi = st0.ffi := by
                          have hsome : some stL.ffi = some ffi := hdgetL
                          have h1 : stL.ffi = ffi :=
                            Option.some.inj hsome
                          exact h1.symm.trans hffiStL
                        let evt : HolIoEvent :=
                          HolIoEvent.mk (.extCall sName) conf0 (ws0.zip ws')
                        let ffi2 : HolFfiState α :=
                          HolFfiState.mk stL.ffi.oracle ffiSt'
                            (stL.ffi.ioEvents ++ [evt])
                        let st2 : State α :=
                          { stL with refs := stL.refs.set lnum (.w8array ws'), ffi := ffi2 }
                        let deva2 : DeclEval :=
                          .expVal env' (.val (.conv none [])) cs2 locsA patA
                        have hsmStep2 : smallDeclStep env (stL, dev2L, dcsK) =
                            .dstep (st2, deva2, dcsK) := by
                          rw [hsmStep, hffiEq]
                          dsimp only [st0]
                          rw [hor]
                          dsimp only
                          have hlen' : ¬ ws'.length ≠ ws0.length := by
                            omega
                          rw [ite_eq_right hlen']
                        have hrtc12 : Relation.ReflTransGen
                            (smallDeclStepReln env) (st0, devb, dcs)
                            (st2, deva2, dcsK) :=
                          Relation.ReflTransGen.tail hrtc1 hsmStep2
                        let dsta' : Dstate :=
                          { dstK with refs := dstK.refs.set lnum (.w8array ws') }
                        let deva' : Deval :=
                          .expVal env' (.val (.conv none [])) cs locsA patA
                        rw [hdevKEq, hdev2LEq] at hdevL
                        have hctxtTail : ctxtRel cs cs2 := by
                          cases hdevL with
                          | expVal hctxt =>
                              unfold ctxtRel at hctxt ⊢
                              cases hctxt with
                              | cons _ htail => exact htail
                        have hdrel' : dstateRel dsta' st2 := by
                          unfold dstateRel at hdrelL
                          rcases hdrelL with ⟨hr, h1, h2, h3⟩
                          simp [dstateRel, dsta', st2, hr, h1, h2, h3]
                        have hdevrel' : DevalRel deva' deva2 :=
                          DevalRel.expVal hctxtTail
                        have htail' : tracePrefix k (oracle, ffiSt')
                            (holInterp env (.dstep dsta' deva' dcsK)) =
                              (iot, some (ItreeResult.finalFFI
                                (s, conf, ws) outcome)) := by
                          simpa [dsta', deva'] using htail
                        obtain ⟨dstF, ffiF, hrtcIH, hgetIH, hioIH,
                            hsmIH⟩ :=
                          ih dsta' st2 deva' deva2 oracle ffiSt' env
                            dcsK iot s conf ws outcome hdrel' hdevrel'
                            htail'
                        have hst2Start :
                            { st2 with ffi :=
                              HolFfiState.mk oracle ffiSt' st2.ffi.ioEvents } =
                              st2 := by
                          simp [st2, ffi2, hffiStL, st0]
                        have hrtcIH' : Relation.ReflTransGen
                            (smallDeclStepReln env) (st2, deva2, dcsK)
                            dstF := by
                          simpa [hst2Start] using hrtcIH
                        have hrtcAll : Relation.ReflTransGen
                            (smallDeclStepReln env) (st0, devb, dcs)
                            dstF := hrtc12.trans hrtcIH'
                        have hst2io : st2.ffi.ioEvents =
                            st.ffi.ioEvents ++ [evt] := by
                          simp [st2, ffi2, hffiStL, st0]
                        have hioTarget : ffiF.ioEvents =
                            st.ffi.ioEvents ++ io := by
                          rw [hioIH, hst2io, hiotail]
                          simp [List.append_assoc, evt]
                        exact ⟨dstF, ffiF, hrtcAll, hgetIH, hioTarget,
                          hsmIH⟩
                  · have hne : ws0.length ≠ ws'.length := hlen
                    by_cases hk0 : k = 0
                    · subst hk0
                      simp [hor, hne] at hn
                    · simp [hor, hne] at hn
                      rw [ite_eq_right hk0] at hn
                      simp at hn
                      have hio : io = [] := hn.1
                      obtain ⟨⟨hsEq, hconfEq, hwsEq⟩, hout⟩ := hn.2
                      have hOracle :
                          (match oracle (.extCall sName) ffiSt conf0 ws0 with
                            | .ret _ffi' ws' => ws0.length ≠ ws'.length ∧
                                HolFfiOutcome.failed = HolFfiOutcome.failed
                            | .final o =>
                                HolFfiOutcome.failed = o) := by
                        simp [hor, hne]
                      obtain ⟨dst, ffi', hrtc, hget, hioeq, hsm⟩ :=
                        tracePrefixDec_act_abort_forward dsta st deva devb
                          oracle ffiSt env dcs hdrel hdevrel dstA sName
                          conf0 ws0 lnum env' cs locsA patA dcsA
                          HolFfiOutcome.failed hs hOracle
                      refine ⟨dst, ffi', hrtc, hget, ?_, ?_⟩
                      · simpa [hio] using hioeq
                      · simpa [hsEq, hconfEq, hwsEq, hout] using hsm

private theorem tracePrefixDecError_reverse {α : Type} :
    ∀ (n : Nat) (dsta : Dstate) (st : State α) (deva : Deval)
      (devb : DeclEval) (oracle : HolOracle α) (ffiSt : α)
      (env : SemEnv Value) (dcs : List DeclCtxtFrame)
      (io : List HolIoEvent) (dst : SmallDeclState α) (ffi' : HolFfiState α),
      dstateRel dsta st → DevalRel deva devb →
      stepNCml env n
          (.dstep ({ st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents },
            devb, dcs)) = .dstep dst →
      dgetFfi (.dstep dst) = some ffi' →
      ffi'.ioEvents = st.ffi.ioEvents ++ io →
      smallDeclStep env dst = .dabort .typeError →
      ∃ m, tracePrefix m (oracle, ffiSt)
        (holInterp env (.dstep dsta deva dcs)) =
          (io, some ItreeResult.error) := by
  intro n
  induction n with
  | zero =>
      intro dsta st deva devb oracle ffiSt env dcs io dst ffi'
        hdrel hdevrel hstep hget hio hsm
      let st0 : State α :=
        { st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents }
      have hdstEq : dst = (st0, devb, dcs) := by
        have h0 : stepNCml env 0 (.dstep (st0, devb, dcs)) =
            .dstep (st0, devb, dcs) := rfl
        rw [h0] at hstep
        injection hstep with hp
        exact hp.symm
      rw [hdstEq] at hget hsm
      have hffiSome : some st0.ffi = some ffi' := by
        simpa [dgetFfi] using hget
      have hffi' : ffi' = st0.ffi := (Option.some.inj hffiSome).symm
      have hio' : st0.ffi.ioEvents = st.ffi.ioEvents ++ io := by
        rw [← hffi']
        exact hio
      have hioEmpty : io = [] := by
        have hio'' : st.ffi.ioEvents = st.ffi.ioEvents ++ io := by
          simpa [st0] using hio'
        have hcancel : st.ffi.ioEvents ++ io = st.ffi.ioEvents ++ [] := by
          rw [List.append_nil]
          exact hio''.symm
        exact List.append_cancel_left hcancel
      have hdrel0 : dstateRel dsta st0 := dstateRel_setFfi dsta st _ hdrel
      have hrel0 : DstepResultRel (.dstep dsta deva dcs)
          (.dstep (st0, devb, dcs)) := DstepResultRel.dstep hdrel0 hdevrel
      have hpres : ∀ ffi0 : HolFfiState α,
          dgetFfi (smallDeclStep env (st0, devb, dcs)) = some ffi0 →
            dgetFfi (.dstep (st0, devb, dcs)) = some ffi0 := by
        intro ffi0 hget0
        rw [hsm] at hget0
        simp [dgetFfi] at hget0
      have hnoerr : ∀ a : HolFinalEvent,
          smallDeclStep env (st0, devb, dcs) ≠ .dabort (.ffiError a) := by
        intro a ha
        rw [hsm] at ha
        cases ha
      have hrelStep :=
        holDstepResultRelSingle' dsta deva dcs (st0, devb, dcs) env
          ⟨hpres, hnoerr, hrel0⟩
      rw [hsm] at hrelStep
      have hDtype : holDstep env dsta deva dcs = .dtypeError :=
        dstepResultRel_dtypeError_in hrelStep
      have hStepN1 : holStepN env 1 (.dstep dsta deva dcs) =
          .dtypeError := by
        simp [holStepN, hDtype]
      have herr := (holStepUntilHalt_err_iff env
        (.dstep dsta deva dcs)).mpr ⟨1, hStepN1⟩
      have htrace := (holTracePrefixInterp oracle ffiSt env
        (.dstep dsta deva dcs) 0).2
      rw [herr] at htrace
      simp at htrace
      refine ⟨1, ?_⟩
      simpa [hioEmpty] using htrace
  | succ k ih =>
      intro dsta st deva devb oracle ffiSt env dcs io dst ffi'
        hdrel hdevrel hstep hget hio hsm
      let st0 : State α :=
        { st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents }
      have hdrel0 : dstateRel dsta st0 := dstateRel_setFfi dsta st _ hdrel
      have hrel0 : DstepResultRel (.dstep dsta deva dcs)
          (.dstep (st0, devb, dcs)) := DstepResultRel.dstep hdrel0 hdevrel
      have hstep' : stepNCml env k (smallDeclStep env (st0, devb, dcs)) =
          .dstep dst := by
        have hdef : stepNCml env (k + 1) (.dstep (st0, devb, dcs)) =
            stepNCml env k (smallDeclStep env (st0, devb, dcs)) := rfl
        rwa [hdef] at hstep
      cases hfirst : smallDeclStep env (st0, devb, dcs) with
      | dabort err =>
          rw [hfirst, holStepNSame.2.2.2.2.2.1 env k err] at hstep'
          cases hstep'
      | ddone =>
          rw [hfirst, holStepNSame.2.2.2.2.1 env k] at hstep'
          cases hstep'
      | draise v =>
          rw [hfirst, holStepNSame.2.2.2.2.2.2 env k v] at hstep'
          cases hstep'
      | dstep p =>
          rcases p with ⟨st2, dev2, dcs2⟩
          have hfirst' : smallDeclStep env (st0, devb, dcs) =
              .dstep (st2, dev2, dcs2) := hfirst
          rw [hfirst'] at hstep'
          by_cases hsame : st2.ffi = st0.ffi
          · have hpres : ∀ ffi0 : HolFfiState α,
                dgetFfi (smallDeclStep env (st0, devb, dcs)) = some ffi0 →
                  dgetFfi (.dstep (st0, devb, dcs)) = some ffi0 := by
              intro ffi0 hget0
              rw [hfirst'] at hget0
              have hEq : st2.ffi = ffi0 := by
                simpa [dgetFfi] using hget0
              rw [← hEq, hsame]
              simp [dgetFfi]
            have hnoerr : ∀ a : HolFinalEvent,
                smallDeclStep env (st0, devb, dcs) ≠
                  .dabort (.ffiError a) := by
              intro a ha
              rw [hfirst'] at ha
              cases ha
            have hrelStep :=
              holDstepResultRelSingle' dsta deva dcs (st0, devb, dcs) env
                ⟨hpres, hnoerr, hrel0⟩
            rw [hfirst'] at hrelStep
            obtain ⟨dstHol, devHol, hHolDstep, hdrelHol,
                hdevrelHol⟩ := dstepResultRel_dstep_eq hrelStep
            let nextFfi := HolFfiState.mk oracle ffiSt st2.ffi.ioEvents
            have hst2Eq : { st2 with ffi := nextFfi } = st2 := by
              cases st2 with
              | mk clock refs ffi nts nes es =>
                  dsimp [nextFfi] at *
                  rw [hsame]
            have hstepNew : stepNCml env k (.dstep
                ({ st2 with ffi := nextFfi }, dev2, dcs2)) = .dstep dst := by
              simpa [hst2Eq] using hstep'
            have hio2 : ffi'.ioEvents = st2.ffi.ioEvents ++ io := by
              simpa [hsame, st0] using hio
            obtain ⟨m0, hm0⟩ :=
              ih dstHol st2 devHol dev2 oracle ffiSt env dcs2 io dst ffi'
                hdrelHol hdevrelHol hstepNew hget hio2 hsm
            refine ⟨m0, ?_⟩
            rw [holInterp_dstep_eq env dsta deva dcs, hHolDstep]
            exact hm0
          · have hneffi : st0.ffi ≠ st2.ffi :=
              fun h => hsame h.symm
            obtain ⟨envB, confM, sF, lnumF, envInner, ccsF, locsF,
                patF, wsF, ffiStF, wsF', bF, hdevB, hlookF, hsneF,
                horF, hlenF, hdev2F, hst2F, hdcsF⟩ :=
              holDeclStepFfiChanged env st0 devb dcs st2 dev2 dcs2
                ⟨hfirst', hneffi⟩
            subst dcs2
            have hor : oracle (.extCall sF) ffiSt confM.explode wsF =
                .ret ffiStF wsF' := by
              simpa [st0] using horF
            have hdevaData : ∃ csHol : List Ctxt,
                deva = .expVal envB (.val (.litv (.strLit confM)))
                  ((.capp (.ffi sF) [.loc bF lnumF] [], envInner) ::
                    csHol) locsF patF ∧
                ctxtRel csHol ccsF := by
              rw [hdevB] at hdevrel
              cases hdevrel with
              | expVal hctxt =>
                  rename_i csHol
                  cases csHol with
                  | nil => cases hctxt
                  | cons head csTail =>
                      rcases head with ⟨holFrame, holEnv⟩
                      unfold ctxtRel at hctxt
                      cases hctxt with
                      | cons hhead htail =>
                          rcases hhead with ⟨hframe, henveq⟩
                          cases hframe with
                          | capp op vs es =>
                              refine ⟨csTail, ?_, ?_⟩
                              · simp [henveq]
                              · unfold ctxtRel
                                exact htail
            obtain ⟨csHol, hdevaEq, hctxtTail⟩ := hdevaData
            have hlookD : storeLookup lnumF dsta.refs =
                some (.w8array wsF) := by
              rw [hdrel0.1]
              exact hlookF
            have hHolDffi : holDstep env dsta deva dcs =
                .dffi dsta (.extCall sF, confM.explode, wsF, lnumF,
                  envInner, csHol) locsF patF dcs := by
              apply (holDstepToDffi env dsta deva dcs dsta sF confM.explode
                wsF lnumF envInner csHol locsF patF dcs).mpr
              refine ⟨envB, confM, bF, rfl, rfl, hdevaEq, rfl, hlookD,
                hsneF⟩
            have hHolStep1 : holStepN env 1 (.dstep dsta deva dcs) =
                .dffi dsta (.extCall sF, confM.explode, wsF, lnumF,
                  envInner, csHol) locsF patF dcs := by
              simpa [holStepN] using hHolDffi
            have hsAct : holStepUntilHalt env (.dstep dsta deva dcs) =
                .act dsta (.extCall sF, confM.explode, wsF, lnumF,
                  envInner, csHol) locsF patF dcs :=
              (holStepUntilHalt_act_iff env _ dsta _ locsF patF dcs).mpr
                ⟨1, hHolStep1⟩
            let dsta' : Dstate :=
              { dsta with refs := dsta.refs.set lnumF (.w8array wsF') }
            let deva' : Deval :=
              .expVal envInner (.val (.conv none [])) csHol locsF patF
            let evtSmall : HolIoEvent :=
              HolIoEvent.mk (.extCall sF) confM.explode (wsF.zip wsF')
            have hst2io : st2.ffi.ioEvents = st.ffi.ioEvents ++ [evtSmall] := by
              rw [hst2F]
            have hmono := holIoEventsMonoStepNCml env k
              (st2, dev2, dcs) dst hstep'
            have hffi'eq : dst.1.ffi = ffi' := by
              have hsome : some dst.1.ffi = some ffi' := by
                simpa [dgetFfi] using hget
              exact Option.some.inj hsome
            have hprefix2 : st.ffi.ioEvents ++ [evtSmall] <+:
                st.ffi.ioEvents ++ io := by
              have hpref := hmono.1
              rw [hffi'eq, hst2io, hio] at hpref
              exact hpref
            have hprefix3 : [evtSmall] <+: io :=
              list_prefix_append_left_cancel _ _ _ hprefix2
            cases io with
            | nil => simp at hprefix3
            | cons ihead itail =>
                obtain ⟨hheadEq, _⟩ := List.cons_prefix_cons.mp hprefix3
                subst ihead
                have hioIH : ffi'.ioEvents = st2.ffi.ioEvents ++ itail := by
                  rw [hst2io, hio]
                  simp [List.append_assoc]
                let nextFfi2 := HolFfiState.mk oracle ffiStF st2.ffi.ioEvents
                have hst2Eq2 : { st2 with ffi := nextFfi2 } = st2 := by
                  simp [nextFfi2, hst2F, st0]
                have hstepIH : stepNCml env k (.dstep
                    ({ st2 with ffi := nextFfi2 }, dev2, dcs)) =
                    .dstep dst := by
                  simpa [hst2Eq2] using hstep'
                have hdevrel2 : DevalRel deva' dev2 := by
                  rw [hdev2F]
                  exact DevalRel.expVal hctxtTail
                have hdrel2 : dstateRel dsta' st2 := by
                  have hr : dsta.refs = st0.refs := hdrel0.1
                  have hts : dsta.nextTypeStamp = st0.nextTypeStamp :=
                    hdrel0.2.1
                  have hes : dsta.nextExnStamp = st0.nextExnStamp :=
                    hdrel0.2.2.1
                  have hev : dsta.evalState = st0.evalState :=
                    hdrel0.2.2.2
                  rw [hst2F]
                  simp [dstateRel, dsta', hr, hts, hes, hev]
                obtain ⟨m0, hm0⟩ :=
                  ih dsta' st2 deva' dev2 oracle ffiStF env dcs itail
                    dst ffi' hdrel2 hdevrel2 hstepIH hget hioIH hsm
                have htrace := (holTracePrefixInterp oracle ffiSt env
                  (.dstep dsta deva dcs) m0).2
                rw [hsAct] at htrace
                simp [hor, hlenF, dsta', deva', hm0] at htrace
                refine ⟨m0 + 1, ?_⟩
                simpa [evtSmall] using htrace

/-- HOL `trace_prefix_dec_Error`
    (`itree_semanticsEquivScript.sml:835-1009`).
    Longer than 2x HOL's 174-line proof because the forward and reverse
    step relations, FFI preservation, and minimal-halting-index arguments are
    spelled out as helper lemmas. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "trace_prefix_dec_Error" 835]
theorem holTracePrefixDecError {α : Type} (dsta : Dstate) (st : State α)
    (deva : Deval) (devb : DeclEval) (oracle : HolOracle α)
    (ffiSt : α) (env : SemEnv Value) (dcs : List DeclCtxtFrame)
    (io : List HolIoEvent)
    (h : dstateRel dsta st ∧ DevalRel deva devb) :
    (∃ n, tracePrefix n (oracle, ffiSt)
        (holInterp env (.dstep dsta deva dcs)) =
          (io, some ItreeResult.error)) ↔
      ∃ (dst : SmallDeclState α) (ffi' : HolFfiState α),
        Relation.ReflTransGen (smallDeclStepReln env)
          ({ st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents },
            devb, dcs) dst ∧
        dgetFfi (.dstep dst) = some ffi' ∧
        ffi'.ioEvents = st.ffi.ioEvents ++ io ∧
        smallDeclStep env dst = .dabort .typeError := by
  rcases h with ⟨hdrel, hdevrel⟩
  constructor
  · intro htrace
    obtain ⟨n, hn⟩ := htrace
    exact tracePrefixDecError_forward n dsta st deva devb oracle ffiSt env
      dcs io hdrel hdevrel hn
  · intro hsto
    obtain ⟨dst, ffi', hrtc, hget, hio, hsm⟩ := hsto
    obtain ⟨n, hn⟩ :=
      (holDeclStepRelnEqStepNCml env
        ({ st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents },
          devb, dcs) dst).mp hrtc
    exact tracePrefixDecError_reverse n dsta st deva devb oracle ffiSt env
      dcs io dst ffi' hdrel hdevrel hn hget hio hsm

private theorem tracePrefixDecTermination_reverse {α : Type} :
    ∀ (n : Nat) (dsta : Dstate) (st : State α) (deva : Deval)
      (devb : DeclEval) (oracle : HolOracle α) (ffiSt : α)
      (env : SemEnv Value) (dcs : List DeclCtxtFrame)
      (io : List HolIoEvent) (dst : SmallDeclState α) (ffi' : HolFfiState α),
      dstateRel dsta st → DevalRel deva devb →
      stepNCml env n
          (.dstep ({ st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents },
            devb, dcs)) = .dstep dst →
      dgetFfi (.dstep dst) = some ffi' →
      ffi'.ioEvents = st.ffi.ioEvents ++ io →
      (smallDeclStep env dst = .ddone ∨
        ∃ v : Value, smallDeclStep env dst = .draise v) →
      ∃ m, tracePrefix m (oracle, ffiSt)
        (holInterp env (.dstep dsta deva dcs)) =
          (io, some ItreeResult.termination) := by
  intro n
  induction n with
  | zero =>
      intro dsta st deva devb oracle ffiSt env dcs io dst ffi'
        hdrel hdevrel hstep hget hio hsm
      let st0 : State α :=
        { st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents }
      have hdstEq : dst = (st0, devb, dcs) := by
        have h0 : stepNCml env 0 (.dstep (st0, devb, dcs)) =
            .dstep (st0, devb, dcs) := rfl
        rw [h0] at hstep
        injection hstep with hp
        exact hp.symm
      rw [hdstEq] at hget hsm
      have hffiSome : some st0.ffi = some ffi' := by
        simpa [dgetFfi] using hget
      have hffi' : ffi' = st0.ffi := (Option.some.inj hffiSome).symm
      have hio' : st0.ffi.ioEvents = st.ffi.ioEvents ++ io := by
        rw [← hffi']
        exact hio
      have hioEmpty : io = [] := by
        have hio'' : st.ffi.ioEvents = st.ffi.ioEvents ++ io := by
          simpa [st0] using hio'
        have hcancel : st.ffi.ioEvents ++ io = st.ffi.ioEvents ++ [] := by
          rw [List.append_nil]
          exact hio''.symm
        exact List.append_cancel_left hcancel
      have hrel0 : DstepResultRel (.dstep dsta deva dcs)
          (.dstep (st0, devb, dcs)) :=
        DstepResultRel.dstep (dstateRel_setFfi dsta st _ hdrel) hdevrel
      have hpres : ∀ ffi0 : HolFfiState α,
          dgetFfi (smallDeclStep env (st0, devb, dcs)) = some ffi0 →
            dgetFfi (.dstep (st0, devb, dcs)) = some ffi0 := by
        intro ffi0 hget0
        rcases hsm with hdone | ⟨v, hdra⟩
        · rw [hdone] at hget0
          simp [dgetFfi] at hget0
        · rw [hdra] at hget0
          simp [dgetFfi] at hget0
      have hnoerr : ∀ a : HolFinalEvent,
          smallDeclStep env (st0, devb, dcs) ≠ .dabort (.ffiError a) := by
        intro a ha
        rcases hsm with hdone | ⟨v, hdra⟩
        · rw [hdone] at ha
          cases ha
        · rw [hdra] at ha
          cases ha
      have hrelStep :=
        holDstepResultRelSingle' dsta deva dcs (st0, devb, dcs) env
          ⟨hpres, hnoerr, hrel0⟩
      rcases hsm with hdone | ⟨v, hdra⟩
      · have hrel := hrelStep
        rw [hdone] at hrel
        have hHolDstep : holDstep env dsta deva dcs = .ddone :=
          dstepResultRel_ddone_in hrel
        have hStepN1 : holStepN env 1 (.dstep dsta deva dcs) = .ddone := by
          simp [holStepN, hHolDstep]
        have hret := (holStepUntilHalt_ret_iff env
          (.dstep dsta deva dcs)).mpr ⟨1, Or.inl hStepN1⟩
        have htrace := (holTracePrefixInterp oracle ffiSt env
          (.dstep dsta deva dcs) 0).2
        rw [hret] at htrace
        simp at htrace
        refine ⟨1, ?_⟩
        simpa [hioEmpty] using htrace
      · have hrel := hrelStep
        rw [hdra] at hrel
        have hHolDstep : holDstep env dsta deva dcs = .draise v :=
          dstepResultRel_draise_in hrel
        have hStepN1 : holStepN env 1 (.dstep dsta deva dcs) = .draise v := by
          simp [holStepN, hHolDstep]
        have hret := (holStepUntilHalt_ret_iff env
          (.dstep dsta deva dcs)).mpr ⟨1, Or.inr ⟨v, hStepN1⟩⟩
        have htrace := (holTracePrefixInterp oracle ffiSt env
          (.dstep dsta deva dcs) 0).2
        rw [hret] at htrace
        simp at htrace
        refine ⟨1, ?_⟩
        simpa [hioEmpty] using htrace
  | succ k ih =>
      intro dsta st deva devb oracle ffiSt env dcs io dst ffi'
        hdrel hdevrel hstep hget hio hsm
      let st0 : State α :=
        { st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents }
      have hdrel0 : dstateRel dsta st0 := dstateRel_setFfi dsta st _ hdrel
      have hrel0 : DstepResultRel (.dstep dsta deva dcs)
          (.dstep (st0, devb, dcs)) := DstepResultRel.dstep hdrel0 hdevrel
      have hstep' : stepNCml env k (smallDeclStep env (st0, devb, dcs)) =
          .dstep dst := by
        have hdef : stepNCml env (k + 1) (.dstep (st0, devb, dcs)) =
            stepNCml env k (smallDeclStep env (st0, devb, dcs)) := rfl
        rwa [hdef] at hstep
      cases hfirst : smallDeclStep env (st0, devb, dcs) with
      | dabort err =>
          rw [hfirst, holStepNSame.2.2.2.2.2.1 env k err] at hstep'
          cases hstep'
      | ddone =>
          rw [hfirst, holStepNSame.2.2.2.2.1 env k] at hstep'
          cases hstep'
      | draise v =>
          rw [hfirst, holStepNSame.2.2.2.2.2.2 env k v] at hstep'
          cases hstep'
      | dstep p =>
          rcases p with ⟨st2, dev2, dcs2⟩
          have hfirst' : smallDeclStep env (st0, devb, dcs) =
              .dstep (st2, dev2, dcs2) := hfirst
          rw [hfirst'] at hstep'
          by_cases hsame : st2.ffi = st0.ffi
          · have hpres : ∀ ffi0 : HolFfiState α,
                dgetFfi (smallDeclStep env (st0, devb, dcs)) = some ffi0 →
                  dgetFfi (.dstep (st0, devb, dcs)) = some ffi0 := by
              intro ffi0 hget0
              rw [hfirst'] at hget0
              have hEq : st2.ffi = ffi0 := by
                simpa [dgetFfi] using hget0
              rw [← hEq, hsame]
              simp [dgetFfi]
            have hnoerr : ∀ a : HolFinalEvent,
                smallDeclStep env (st0, devb, dcs) ≠
                  .dabort (.ffiError a) := by
              intro a ha
              rw [hfirst'] at ha
              cases ha
            have hrelStep :=
              holDstepResultRelSingle' dsta deva dcs (st0, devb, dcs) env
                ⟨hpres, hnoerr, hrel0⟩
            rw [hfirst'] at hrelStep
            obtain ⟨dstHol, devHol, hHolDstep, hdrelHol,
                hdevrelHol⟩ := dstepResultRel_dstep_eq hrelStep
            let nextFfi := HolFfiState.mk oracle ffiSt st2.ffi.ioEvents
            have hst2Eq : { st2 with ffi := nextFfi } = st2 := by
              cases st2 with
              | mk clock refs ffi nts nes es =>
                  dsimp [nextFfi] at *
                  rw [hsame]
            have hstepNew : stepNCml env k (.dstep
                ({ st2 with ffi := nextFfi }, dev2, dcs2)) = .dstep dst := by
              simpa [hst2Eq] using hstep'
            have hio2 : ffi'.ioEvents = st2.ffi.ioEvents ++ io := by
              simpa [hsame, st0] using hio
            obtain ⟨m0, hm0⟩ :=
              ih dstHol st2 devHol dev2 oracle ffiSt env dcs2 io dst ffi'
                hdrelHol hdevrelHol hstepNew hget hio2 hsm
            refine ⟨m0, ?_⟩
            rw [holInterp_dstep_eq env dsta deva dcs, hHolDstep]
            exact hm0
          · have hneffi : st0.ffi ≠ st2.ffi :=
              fun h => hsame h.symm
            obtain ⟨envB, confM, sF, lnumF, envInner, ccsF, locsF,
                patF, wsF, ffiStF, wsF', bF, hdevB, hlookF, hsneF,
                horF, hlenF, hdev2F, hst2F, hdcsF⟩ :=
              holDeclStepFfiChanged env st0 devb dcs st2 dev2 dcs2
                ⟨hfirst', hneffi⟩
            subst dcs2
            have hor : oracle (.extCall sF) ffiSt confM.explode wsF =
                .ret ffiStF wsF' := by
              simpa [st0] using horF
            have hdevaData : ∃ csHol : List Ctxt,
                deva = .expVal envB (.val (.litv (.strLit confM)))
                  ((.capp (.ffi sF) [.loc bF lnumF] [], envInner) ::
                    csHol) locsF patF ∧
                ctxtRel csHol ccsF := by
              rw [hdevB] at hdevrel
              cases hdevrel with
              | expVal hctxt =>
                  rename_i csHol
                  cases csHol with
                  | nil => cases hctxt
                  | cons head csTail =>
                      rcases head with ⟨holFrame, holEnv⟩
                      unfold ctxtRel at hctxt
                      cases hctxt with
                      | cons hhead htail =>
                          rcases hhead with ⟨hframe, henveq⟩
                          cases hframe with
                          | capp op vs es =>
                              refine ⟨csTail, ?_, ?_⟩
                              · simp [henveq]
                              · unfold ctxtRel
                                exact htail
            obtain ⟨csHol, hdevaEq, hctxtTail⟩ := hdevaData
            have hlookD : storeLookup lnumF dsta.refs =
                some (.w8array wsF) := by
              rw [hdrel0.1]
              exact hlookF
            have hHolDffi : holDstep env dsta deva dcs =
                .dffi dsta (.extCall sF, confM.explode, wsF, lnumF,
                  envInner, csHol) locsF patF dcs := by
              apply (holDstepToDffi env dsta deva dcs dsta sF confM.explode
                wsF lnumF envInner csHol locsF patF dcs).mpr
              refine ⟨envB, confM, bF, rfl, rfl, hdevaEq, rfl, hlookD,
                hsneF⟩
            have hHolStep1 : holStepN env 1 (.dstep dsta deva dcs) =
                .dffi dsta (.extCall sF, confM.explode, wsF, lnumF,
                  envInner, csHol) locsF patF dcs := by
              simpa [holStepN] using hHolDffi
            have hsAct : holStepUntilHalt env (.dstep dsta deva dcs) =
                .act dsta (.extCall sF, confM.explode, wsF, lnumF,
                  envInner, csHol) locsF patF dcs :=
              (holStepUntilHalt_act_iff env _ dsta _ locsF patF dcs).mpr
                ⟨1, hHolStep1⟩
            let dsta' : Dstate :=
              { dsta with refs := dsta.refs.set lnumF (.w8array wsF') }
            let deva' : Deval :=
              .expVal envInner (.val (.conv none [])) csHol locsF patF
            let evtSmall : HolIoEvent :=
              HolIoEvent.mk (.extCall sF) confM.explode (wsF.zip wsF')
            have hst2io : st2.ffi.ioEvents = st.ffi.ioEvents ++ [evtSmall] := by
              rw [hst2F]
            have hmono := holIoEventsMonoStepNCml env k
              (st2, dev2, dcs) dst hstep'
            have hffi'eq : dst.1.ffi = ffi' := by
              have hsome : some dst.1.ffi = some ffi' := by
                simpa [dgetFfi] using hget
              exact Option.some.inj hsome
            have hprefix2 : st.ffi.ioEvents ++ [evtSmall] <+:
                st.ffi.ioEvents ++ io := by
              have hpref := hmono.1
              rw [hffi'eq, hst2io, hio] at hpref
              exact hpref
            have hprefix3 : [evtSmall] <+: io :=
              list_prefix_append_left_cancel _ _ _ hprefix2
            cases io with
            | nil => simp at hprefix3
            | cons ihead itail =>
                obtain ⟨hheadEq, _⟩ := List.cons_prefix_cons.mp hprefix3
                subst ihead
                have hioIH : ffi'.ioEvents = st2.ffi.ioEvents ++ itail := by
                  rw [hst2io, hio]
                  simp [List.append_assoc]
                let nextFfi2 := HolFfiState.mk oracle ffiStF st2.ffi.ioEvents
                have hst2Eq2 : { st2 with ffi := nextFfi2 } = st2 := by
                  simp [nextFfi2, hst2F, st0]
                have hstepIH : stepNCml env k (.dstep
                    ({ st2 with ffi := nextFfi2 }, dev2, dcs)) =
                    .dstep dst := by
                  simpa [hst2Eq2] using hstep'
                have hdevrel2 : DevalRel deva' dev2 := by
                  rw [hdev2F]
                  exact DevalRel.expVal hctxtTail
                have hdrel2 : dstateRel dsta' st2 := by
                  have hr : dsta.refs = st0.refs := hdrel0.1
                  have hts : dsta.nextTypeStamp = st0.nextTypeStamp :=
                    hdrel0.2.1
                  have hes : dsta.nextExnStamp = st0.nextExnStamp :=
                    hdrel0.2.2.1
                  have hev : dsta.evalState = st0.evalState :=
                    hdrel0.2.2.2
                  rw [hst2F]
                  simp [dstateRel, dsta', hr, hts, hes, hev]
                obtain ⟨m0, hm0⟩ :=
                  ih dsta' st2 deva' dev2 oracle ffiStF env dcs itail
                    dst ffi' hdrel2 hdevrel2 hstepIH hget hioIH hsm
                have htrace := (holTracePrefixInterp oracle ffiSt env
                  (.dstep dsta deva dcs) m0).2
                rw [hsAct] at htrace
                simp [hor, hlenF, dsta', deva', hm0] at htrace
                refine ⟨m0 + 1, ?_⟩
                simpa [evtSmall] using htrace

/-- HOL `trace_prefix_dec_Termination`
    (`itree_semanticsEquivScript.sml:1011-1288`).
    Longer than 2x HOL's 277-line proof because the forward and reverse
    step relations, FFI preservation, and minimal-halting-index arguments are
    spelled out as helper lemmas. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "trace_prefix_dec_Termination" 1011]
theorem holTracePrefixDecTermination {α : Type} (dsta : Dstate)
    (st : State α) (deva : Deval) (devb : DeclEval)
    (oracle : HolOracle α) (ffiSt : α) (env : SemEnv Value)
    (dcs : List DeclCtxtFrame) (io : List HolIoEvent)
    (h : dstateRel dsta st ∧ DevalRel deva devb) :
    (∃ n, tracePrefix n (oracle, ffiSt)
        (holInterp env (.dstep dsta deva dcs)) =
          (io, some ItreeResult.termination)) ↔
      ∃ (dst : SmallDeclState α) (ffi' : HolFfiState α),
        Relation.ReflTransGen (smallDeclStepReln env)
          ({ st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents },
            devb, dcs) dst ∧
        dgetFfi (.dstep dst) = some ffi' ∧
        ffi'.ioEvents = st.ffi.ioEvents ++ io ∧
        (smallDeclStep env dst = .ddone ∨
          ∃ v : Value, smallDeclStep env dst = .draise v) := by
  rcases h with ⟨hdrel, hdevrel⟩
  constructor
  · intro htrace
    obtain ⟨n, hn⟩ := htrace
    exact tracePrefixDecTermination_forward n dsta st deva devb oracle ffiSt
      env dcs io hdrel hdevrel hn
  · intro hsto
    obtain ⟨dst, ffi', hrtc, hget, hio, hsm⟩ := hsto
    obtain ⟨n, hn⟩ :=
      (holDeclStepRelnEqStepNCml env
        ({ st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents },
          devb, dcs) dst).mp hrtc
    exact tracePrefixDecTermination_reverse n dsta st deva devb oracle ffiSt
      env dcs io dst ffi' hdrel hdevrel hn hget hio hsm

private theorem tracePrefixDecFinalFFI_reverse {α : Type} :
    ∀ (n : Nat) (dsta : Dstate) (st : State α) (deva : Deval)
      (devb : DeclEval) (oracle : HolOracle α) (ffiSt : α)
      (env : SemEnv Value) (dcs : List DeclCtxtFrame)
      (io : List HolIoEvent) (s : HolFfiName)
      (conf ws : List (BitVec 8)) (outcome : HolFfiOutcome)
      (dst : SmallDeclState α) (ffi' : HolFfiState α),
      dstateRel dsta st → DevalRel deva devb →
      stepNCml env n
          (.dstep ({ st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents },
            devb, dcs)) = .dstep dst →
      dgetFfi (.dstep dst) = some ffi' →
      ffi'.ioEvents = st.ffi.ioEvents ++ io →
      smallDeclStep env dst =
        .dabort (.ffiError (HolFinalEvent.mk s conf ws outcome)) →
      ∃ m, tracePrefix m (oracle, ffiSt)
        (holInterp env (.dstep dsta deva dcs)) =
          (io, some (ItreeResult.finalFFI (s, conf, ws) outcome)) := by
  intro n
  induction n with
  | zero =>
      intro dsta st deva devb oracle ffiSt env dcs io s conf ws outcome
        dst ffi' hdrel hdevrel hstep hget hio hsm
      let st0 : State α :=
        { st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents }
      have hdstEq : dst = (st0, devb, dcs) := by
        have h0 : stepNCml env 0 (.dstep (st0, devb, dcs)) =
            .dstep (st0, devb, dcs) := rfl
        rw [h0] at hstep
        injection hstep with hp
        exact hp.symm
      rw [hdstEq] at hget hsm
      have hffiSome : some st0.ffi = some ffi' := by
        simpa [dgetFfi] using hget
      have hffi' : ffi' = st0.ffi := (Option.some.inj hffiSome).symm
      have hio' : st0.ffi.ioEvents = st.ffi.ioEvents ++ io := by
        rw [← hffi']
        exact hio
      have hioEmpty : io = [] := by
        have hio'' : st.ffi.ioEvents = st.ffi.ioEvents ++ io := by
          simpa [st0] using hio'
        have hcancel : st.ffi.ioEvents ++ io = st.ffi.ioEvents ++ [] := by
          rw [List.append_nil]
          exact hio''.symm
        exact List.append_cancel_left hcancel
      cases s with
      | sharedMem mop =>
          exact absurd hsm
            (holDeclStepNotSharedMem env st0 devb dcs mop conf ws outcome)
      | extCall sName =>
          have hrel0 : DstepResultRel (.dstep dsta deva dcs)
              (.dstep (st0, devb, dcs)) :=
            DstepResultRel.dstep (dstateRel_setFfi dsta st _ hdrel) hdevrel
          obtain ⟨lnum, env', cs, locs, pat, hHolDffi⟩ :=
            holDstepResultRelSingleFfiError dsta deva dcs st0 devb dcs env
              sName conf ws outcome ⟨hrel0, hsm⟩
          obtain ⟨_envA, ffi, _confA, cs2, b, _hconfEq, _hdevKEq,
              _hdev2LEq, _hlook, _hsne, hdgetL, hsmStep⟩ :=
            holDstepResultRelSingleFFIStrong (α := α) dsta deva dcs st0
              devb dcs env dsta sName conf ws lnum env' cs locs pat dcs
              ⟨hrel0, hHolDffi⟩
          have hffiEq : ffi = st0.ffi := by
            have hsome : some st0.ffi = some ffi := by
              simpa [dgetFfi] using hdgetL
            exact (Option.some.inj hsome).symm
          rw [hsmStep, hffiEq] at hsm
          dsimp only [st0] at hsm
          have hHolStep1 : holStepN env 1 (.dstep dsta deva dcs) =
              .dffi dsta (.extCall sName, conf, ws, lnum, env', cs)
                locs pat dcs := by
            simpa [holStepN] using hHolDffi
          have hsAct : holStepUntilHalt env (.dstep dsta deva dcs) =
              .act dsta (.extCall sName, conf, ws, lnum, env', cs)
                locs pat dcs :=
            (holStepUntilHalt_act_iff env _ dsta _ locs pat dcs).mpr
              ⟨1, hHolStep1⟩
          cases hor : oracle (.extCall sName) ffiSt conf ws with
          | final o =>
              rw [hor] at hsm
              dsimp only at hsm
              cases hsm
              have htrace := (holTracePrefixInterp oracle ffiSt env
                (.dstep dsta deva dcs) 1).2
              rw [hsAct] at htrace
              simp [hor] at htrace
              refine ⟨2, ?_⟩
              simpa [hioEmpty] using htrace
          | ret ffiSt' ws' =>
              by_cases hlen : ws.length = ws'.length
              · have hne' : ¬ ws'.length ≠ ws.length := by
                  intro h
                  exact h hlen.symm
                rw [hor] at hsm
                dsimp only at hsm
                rw [ite_eq_right hne'] at hsm
                cases hsm
              · have hne' : ws'.length ≠ ws.length := fun h => hlen h.symm
                rw [hor] at hsm
                dsimp only at hsm
                rw [ite_eq_left hne'] at hsm
                cases hsm
                have htrace := (holTracePrefixInterp oracle ffiSt env
                  (.dstep dsta deva dcs) 1).2
                rw [hsAct] at htrace
                simp [hor, hlen] at htrace
                refine ⟨2, ?_⟩
                simpa [hioEmpty] using htrace
  | succ k ih =>
      intro dsta st deva devb oracle ffiSt env dcs io s conf ws outcome
        dst ffi' hdrel hdevrel hstep hget hio hsm
      let st0 : State α :=
        { st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents }
      have hdrel0 : dstateRel dsta st0 := dstateRel_setFfi dsta st _ hdrel
      have hrel0 : DstepResultRel (.dstep dsta deva dcs)
          (.dstep (st0, devb, dcs)) := DstepResultRel.dstep hdrel0 hdevrel
      have hstep' : stepNCml env k (smallDeclStep env (st0, devb, dcs)) =
          .dstep dst := by
        have hdef : stepNCml env (k + 1) (.dstep (st0, devb, dcs)) =
            stepNCml env k (smallDeclStep env (st0, devb, dcs)) := rfl
        rwa [hdef] at hstep
      cases hfirst : smallDeclStep env (st0, devb, dcs) with
      | dabort err =>
          rw [hfirst, holStepNSame.2.2.2.2.2.1 env k err] at hstep'
          cases hstep'
      | ddone =>
          rw [hfirst, holStepNSame.2.2.2.2.1 env k] at hstep'
          cases hstep'
      | draise v =>
          rw [hfirst, holStepNSame.2.2.2.2.2.2 env k v] at hstep'
          cases hstep'
      | dstep p =>
          rcases p with ⟨st2, dev2, dcs2⟩
          have hfirst' : smallDeclStep env (st0, devb, dcs) =
              .dstep (st2, dev2, dcs2) := hfirst
          rw [hfirst'] at hstep'
          by_cases hsame : st2.ffi = st0.ffi
          · have hpres : ∀ ffi0 : HolFfiState α,
                dgetFfi (smallDeclStep env (st0, devb, dcs)) = some ffi0 →
                  dgetFfi (.dstep (st0, devb, dcs)) = some ffi0 := by
              intro ffi0 hget0
              rw [hfirst'] at hget0
              have hEq : st2.ffi = ffi0 := by
                simpa [dgetFfi] using hget0
              rw [← hEq, hsame]
              simp [dgetFfi]
            have hnoerr : ∀ a : HolFinalEvent,
                smallDeclStep env (st0, devb, dcs) ≠
                  .dabort (.ffiError a) := by
              intro a ha
              rw [hfirst'] at ha
              cases ha
            have hrelStep :=
              holDstepResultRelSingle' dsta deva dcs (st0, devb, dcs) env
                ⟨hpres, hnoerr, hrel0⟩
            rw [hfirst'] at hrelStep
            obtain ⟨dstHol, devHol, hHolDstep, hdrelHol,
                hdevrelHol⟩ := dstepResultRel_dstep_eq hrelStep
            let nextFfi := HolFfiState.mk oracle ffiSt st2.ffi.ioEvents
            have hst2Eq : { st2 with ffi := nextFfi } = st2 := by
              cases st2 with
              | mk clock refs ffi nts nes es =>
                  dsimp [nextFfi] at *
                  rw [hsame]
            have hstepNew : stepNCml env k (.dstep
                ({ st2 with ffi := nextFfi }, dev2, dcs2)) = .dstep dst := by
              simpa [hst2Eq] using hstep'
            have hio2 : ffi'.ioEvents = st2.ffi.ioEvents ++ io := by
              simpa [hsame, st0] using hio
            obtain ⟨m0, hm0⟩ :=
              ih dstHol st2 devHol dev2 oracle ffiSt env dcs2 io s conf ws
                outcome dst ffi' hdrelHol hdevrelHol hstepNew hget hio2 hsm
            refine ⟨m0, ?_⟩
            rw [holInterp_dstep_eq env dsta deva dcs, hHolDstep]
            exact hm0
          · have hneffi : st0.ffi ≠ st2.ffi :=
              fun h => hsame h.symm
            obtain ⟨envB, confM, sF, lnumF, envInner, ccsF, locsF,
                patF, wsF, ffiStF, wsF', bF, hdevB, hlookF, hsneF,
                horF, hlenF, hdev2F, hst2F, hdcsF⟩ :=
              holDeclStepFfiChanged env st0 devb dcs st2 dev2 dcs2
                ⟨hfirst', hneffi⟩
            subst dcs2
            have hor : oracle (.extCall sF) ffiSt confM.explode wsF =
                .ret ffiStF wsF' := by
              simpa [st0] using horF
            have hdevaData : ∃ csHol : List Ctxt,
                deva = .expVal envB (.val (.litv (.strLit confM)))
                  ((.capp (.ffi sF) [.loc bF lnumF] [], envInner) ::
                    csHol) locsF patF ∧
                ctxtRel csHol ccsF := by
              rw [hdevB] at hdevrel
              cases hdevrel with
              | expVal hctxt =>
                  rename_i csHol
                  cases csHol with
                  | nil => cases hctxt
                  | cons head csTail =>
                      rcases head with ⟨holFrame, holEnv⟩
                      unfold ctxtRel at hctxt
                      cases hctxt with
                      | cons hhead htail =>
                          rcases hhead with ⟨hframe, henveq⟩
                          cases hframe with
                          | capp op vs es =>
                              refine ⟨csTail, ?_, ?_⟩
                              · simp [henveq]
                              · unfold ctxtRel
                                exact htail
            obtain ⟨csHol, hdevaEq, hctxtTail⟩ := hdevaData
            have hlookD : storeLookup lnumF dsta.refs =
                some (.w8array wsF) := by
              rw [hdrel0.1]
              exact hlookF
            have hHolDffi : holDstep env dsta deva dcs =
                .dffi dsta (.extCall sF, confM.explode, wsF, lnumF,
                  envInner, csHol) locsF patF dcs := by
              apply (holDstepToDffi env dsta deva dcs dsta sF confM.explode
                wsF lnumF envInner csHol locsF patF dcs).mpr
              refine ⟨envB, confM, bF, rfl, rfl, hdevaEq, rfl, hlookD,
                hsneF⟩
            have hHolStep1 : holStepN env 1 (.dstep dsta deva dcs) =
                .dffi dsta (.extCall sF, confM.explode, wsF, lnumF,
                  envInner, csHol) locsF patF dcs := by
              simpa [holStepN] using hHolDffi
            have hsAct : holStepUntilHalt env (.dstep dsta deva dcs) =
                .act dsta (.extCall sF, confM.explode, wsF, lnumF,
                  envInner, csHol) locsF patF dcs :=
              (holStepUntilHalt_act_iff env _ dsta _ locsF patF dcs).mpr
                ⟨1, hHolStep1⟩
            let dsta' : Dstate :=
              { dsta with refs := dsta.refs.set lnumF (.w8array wsF') }
            let deva' : Deval :=
              .expVal envInner (.val (.conv none [])) csHol locsF patF
            let evtSmall : HolIoEvent :=
              HolIoEvent.mk (.extCall sF) confM.explode (wsF.zip wsF')
            have hst2io : st2.ffi.ioEvents = st.ffi.ioEvents ++ [evtSmall] := by
              rw [hst2F]
            have hmono := holIoEventsMonoStepNCml env k
              (st2, dev2, dcs) dst hstep'
            have hffi'eq : dst.1.ffi = ffi' := by
              have hsome : some dst.1.ffi = some ffi' := by
                simpa [dgetFfi] using hget
              exact Option.some.inj hsome
            have hprefix2 : st.ffi.ioEvents ++ [evtSmall] <+:
                st.ffi.ioEvents ++ io := by
              have hpref := hmono.1
              rw [hffi'eq, hst2io, hio] at hpref
              exact hpref
            have hprefix3 : [evtSmall] <+: io :=
              list_prefix_append_left_cancel _ _ _ hprefix2
            cases io with
            | nil => simp at hprefix3
            | cons ihead itail =>
                obtain ⟨hheadEq, _⟩ := List.cons_prefix_cons.mp hprefix3
                subst ihead
                have hioIH : ffi'.ioEvents = st2.ffi.ioEvents ++ itail := by
                  rw [hst2io, hio]
                  simp [List.append_assoc]
                let nextFfi2 := HolFfiState.mk oracle ffiStF st2.ffi.ioEvents
                have hst2Eq2 : { st2 with ffi := nextFfi2 } = st2 := by
                  simp [nextFfi2, hst2F, st0]
                have hstepIH : stepNCml env k (.dstep
                    ({ st2 with ffi := nextFfi2 }, dev2, dcs)) =
                    .dstep dst := by
                  simpa [hst2Eq2] using hstep'
                have hdevrel2 : DevalRel deva' dev2 := by
                  rw [hdev2F]
                  exact DevalRel.expVal hctxtTail
                have hdrel2 : dstateRel dsta' st2 := by
                  have hr : dsta.refs = st0.refs := hdrel0.1
                  have hts : dsta.nextTypeStamp = st0.nextTypeStamp :=
                    hdrel0.2.1
                  have hes : dsta.nextExnStamp = st0.nextExnStamp :=
                    hdrel0.2.2.1
                  have hev : dsta.evalState = st0.evalState :=
                    hdrel0.2.2.2
                  rw [hst2F]
                  simp [dstateRel, dsta', hr, hts, hes, hev]
                obtain ⟨m0, hm0⟩ :=
                  ih dsta' st2 deva' dev2 oracle ffiStF env dcs itail
                    s conf ws outcome dst ffi' hdrel2 hdevrel2 hstepIH
                    hget hioIH hsm
                have htrace := (holTracePrefixInterp oracle ffiSt env
                  (.dstep dsta deva dcs) m0).2
                rw [hsAct] at htrace
                simp [hor, hlenF, dsta', deva', hm0] at htrace
                refine ⟨m0 + 1, ?_⟩
                simpa [evtSmall] using htrace

/-- HOL `trace_prefix_dec_FinalFFI`
    (`itree_semanticsEquivScript.sml:1289-1492`).
    Longer than 2x HOL's 203-line proof because the forward and reverse
    step relations, FFI preservation, and minimal-halting-index arguments are
    spelled out as helper lemmas. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "trace_prefix_dec_FinalFFI" 1289]
theorem holTracePrefixDecFinalFFI {α : Type} (dsta : Dstate) (st : State α)
    (deva : Deval) (devb : DeclEval) (oracle : HolOracle α)
    (ffiSt : α) (env : SemEnv Value) (dcs : List DeclCtxtFrame)
    (io : List HolIoEvent) (s : HolFfiName) (conf ws : List (BitVec 8))
    (outcome : HolFfiOutcome)
    (h : dstateRel dsta st ∧ DevalRel deva devb) :
    (∃ n, tracePrefix n (oracle, ffiSt)
        (holInterp env (.dstep dsta deva dcs)) =
          (io, some (ItreeResult.finalFFI (s, conf, ws) outcome))) ↔
      ∃ (dst : SmallDeclState α) (ffi' : HolFfiState α),
        Relation.ReflTransGen (smallDeclStepReln env)
          ({ st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents },
            devb, dcs) dst ∧
        dgetFfi (.dstep dst) = some ffi' ∧
        ffi'.ioEvents = st.ffi.ioEvents ++ io ∧
        smallDeclStep env dst =
          .dabort (.ffiError (HolFinalEvent.mk s conf ws outcome)) := by
  rcases h with ⟨hdrel, hdevrel⟩
  constructor
  · intro htrace
    obtain ⟨n, hn⟩ := htrace
    exact tracePrefixDecFinalFFI_forward n dsta st deva devb oracle ffiSt
      env dcs io s conf ws outcome hdrel hdevrel hn
  · intro hsto
    obtain ⟨dst, ffi', hrtc, hget, hio, hsm⟩ := hsto
    obtain ⟨n, hn⟩ :=
      (holDeclStepRelnEqStepNCml env
        ({ st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents },
          devb, dcs) dst).mp hrtc
    exact tracePrefixDecFinalFFI_reverse n dsta st deva devb oracle ffiSt
      env dcs io s conf ws outcome dst ffi' hdrel hdevrel hn hget hio hsm

private theorem declStepTracePrefixIoEvents_forward {α : Type} :
    ∀ (n : Nat) (dsta : Dstate) (st : State α) (deva : Deval)
      (devb : DeclEval) (dcs : List DeclCtxtFrame)
      (env : SemEnv Value) (dst : SmallDeclState α)
      (io : List HolIoEvent),
      dstateRel dsta st → DevalRel deva devb →
      stepNCml env n (.dstep (st, devb, dcs)) = .dstep dst →
      dst.1.ffi.ioEvents = st.ffi.ioEvents ++ io →
      ∃ m, tracePrefix m (itreeFfi st)
        (holInterp env (.dstep dsta deva dcs)) = (io, none) := by
  intro n
  induction n with
  | zero =>
      intro dsta st deva devb dcs env dst io hdrel hdevrel hstep hio
      have hdst : dst = (st, devb, dcs) := by
        have h0 : stepNCml env 0 (.dstep (st, devb, dcs)) =
            .dstep (st, devb, dcs) := rfl
        rw [h0] at hstep
        injection hstep with hp
        exact hp.symm
      subst hdst
      have hio' : io = [] := by
        have hcancel : st.ffi.ioEvents ++ io = st.ffi.ioEvents ++ [] := by
          rw [List.append_nil]
          exact hio.symm
        exact List.append_cancel_left hcancel
      subst hio'
      exact ⟨0, by simp [tracePrefix]⟩
  | succ n ih =>
      intro dsta st deva devb dcs env dst io hdrel hdevrel hstep hio
      have hstep' : stepNCml env n (smallDeclStep env (st, devb, dcs)) =
          .dstep dst := by
        rwa [show stepNCml env (n + 1) (.dstep (st, devb, dcs)) =
          stepNCml env n (smallDeclStep env (st, devb, dcs)) from rfl] at hstep
      cases hfirst : smallDeclStep env (st, devb, dcs) with
      | dabort err =>
          rw [hfirst, holStepNSame.2.2.2.2.2.1 env n err] at hstep'
          cases hstep'
      | ddone =>
          rw [hfirst, holStepNSame.2.2.2.2.1 env n] at hstep'
          cases hstep'
      | draise v =>
          rw [hfirst, holStepNSame.2.2.2.2.2.2 env n v] at hstep'
          cases hstep'
      | dstep p =>
          rcases p with ⟨st2, dev2, dcs2⟩
          rw [hfirst] at hstep'
          by_cases hsame : st2.ffi = st.ffi
          · have hpres : ∀ ffi : HolFfiState α,
                dgetFfi (smallDeclStep env (st, devb, dcs)) = some ffi →
                  dgetFfi (.dstep (st, devb, dcs)) = some ffi := by
              intro ffi hget
              rw [hfirst] at hget
              have hEq : st2.ffi = ffi := by simpa [dgetFfi] using hget
              rw [← hEq, hsame]
              rfl
            have hnoerr : ∀ a : HolFinalEvent,
                smallDeclStep env (st, devb, dcs) ≠ .dabort (.ffiError a) := by
              intro a ha
              rw [hfirst] at ha
              cases ha
            have hrel0 : DstepResultRel (.dstep dsta deva dcs)
                (.dstep (st, devb, dcs)) := DstepResultRel.dstep hdrel hdevrel
            have hrelStep0 := holDstepResultRelSingle' dsta deva dcs
              (st, devb, dcs) env ⟨hpres, hnoerr, hrel0⟩
            have hrelStep : DstepResultRel (holDstep env dsta deva dcs)
                (.dstep (st2, dev2, dcs2)) := by
              simpa [hfirst] using hrelStep0
            obtain ⟨dsta', dev1, hDstepEq, hdrel', hdevrel'⟩ :=
              dstepResultRel_dstep_eq hrelStep
            have hio' : dst.1.ffi.ioEvents = st2.ffi.ioEvents ++ io := by
              rw [hio, ← hsame]
            obtain ⟨m, hm⟩ := ih dsta' st2 dev1 dev2 dcs2 env dst io
              hdrel' hdevrel' hstep' hio'
            have hit : itreeFfi st2 = itreeFfi st := by
              simp [itreeFfi, hsame]
            have hm' : tracePrefix m (itreeFfi st)
                (holInterp env (.dstep dsta' dev1 dcs2)) = (io, none) := by
              rw [← hit]
              exact hm
            cases m with
            | zero =>
                have hio0 : io = [] := by
                  have hfst := congrArg Prod.fst hm'
                  simpa [tracePrefix] using hfst.symm
                subst hio0
                exact ⟨0, by simp [tracePrefix]⟩
            | succ k =>
                have hstepEq : holStepUntilHalt env (.dstep dsta deva dcs) =
                    holStepUntilHalt env (.dstep dsta' dev1 dcs2) := by
                  rw [holStepUntilHaltTakeStep dsta deva dcs env
                    (by simp [holIsHalt]), hDstepEq]
                have hgoalEq : tracePrefix (k + 1) (itreeFfi st)
                    (holInterp env (.dstep dsta deva dcs)) =
                      tracePrefix (k + 1) (itreeFfi st)
                        (holInterp env (.dstep dsta' dev1 dcs2)) := by
                  have hLHS := (holTracePrefixInterp st.ffi.oracle
                    st.ffi.ffiState env (.dstep dsta deva dcs) k).2
                  have hRHS := (holTracePrefixInterp st.ffi.oracle
                    st.ffi.ffiState env (.dstep dsta' dev1 dcs2) k).2
                  simp only [itreeFfi]
                  rw [hLHS, hRHS, hstepEq]
                refine ⟨k + 1, ?_⟩
                rw [hgoalEq]
                simpa using hm'
          · have hneffi : st.ffi ≠ st2.ffi := by
              intro h
              exact hsame h.symm
            obtain ⟨envSmall, conf, sName, lnum, envInner, ccsSmall, locs,
                pat, ws, ffiStNew, wsRet, b, hdevb, hlook, hsne, hor, hlen,
                hdev2, hst2, hdcsEq⟩ :=
              holDeclStepFfiChanged env st devb dcs st2 dev2 dcs2
                ⟨hfirst, hneffi⟩
            have hdevaShape : ∃ (csHol : List Ctxt),
                deva = .expVal envSmall (.val (.litv (.strLit conf)))
                  ((.capp (.ffi sName) [.loc b lnum] [], envInner) :: csHol)
                  locs pat ∧
                ctxtRel csHol ccsSmall := by
              cases hdevrel with
              | decl d => cases hdevb
              | env e => cases hdevb
              | expVal hctxt =>
                  rename_i csHol scs envD evD locsD patD
                  injection hdevb with henv hev hscs hlocs hpat
                  rw [hscs] at hctxt
                  cases csHol with
                  | nil =>
                      unfold ctxtRel at hctxt
                      cases hctxt
                  | cons head csTail =>
                      rcases head with ⟨holFrame, holEnv⟩
                      unfold ctxtRel at hctxt
                      cases hctxt with
                      | cons hhead htail =>
                          rcases hhead with ⟨hframe, henveq⟩
                          cases hframe with
                          | capp op vs es =>
                              refine ⟨csTail, ?_, htail⟩
                              rw [henv, hev, hlocs, hpat, henveq]
            obtain ⟨csHol, hdevaEq, hctxtTail⟩ := hdevaShape
            have hlookD : storeLookup lnum dsta.refs = some (.w8array ws) := by
              rw [hdrel.1]
              exact hlook
            have hDffi : holDstep env dsta deva dcs =
                .dffi dsta (.extCall sName, conf.explode, ws, lnum,
                  envInner, csHol) locs pat dcs2 := by
              apply (holDstepToDffi env dsta deva dcs dsta sName
                conf.explode ws lnum envInner csHol locs pat dcs2).mpr
              refine ⟨envSmall, conf, b, rfl, hdcsEq, hdevaEq, rfl,
                hlookD, hsne⟩
            have hHolStep1 : holStepN env 1 (.dstep dsta deva dcs) =
                .dffi dsta (.extCall sName, conf.explode, ws, lnum,
                  envInner, csHol) locs pat dcs2 := by
              simpa [holStepN] using hDffi
            have hAct : holStepUntilHalt env (.dstep dsta deva dcs) =
                .act dsta (.extCall sName, conf.explode, ws, lnum,
                  envInner, csHol) locs pat dcs2 :=
              (holStepUntilHalt_act_iff env _ dsta _ locs pat dcs2).mpr
                ⟨1, hHolStep1⟩
            let evt : HolIoEvent :=
              HolIoEvent.mk (.extCall sName) conf.explode (ws.zip wsRet)
            have hst2io : st2.ffi.ioEvents = st.ffi.ioEvents ++ [evt] := by
              rw [hst2]
            have hmono : ioEventsMonoHOL st2.ffi dst.1.ffi :=
              holIoEventsMonoStepNCml env n (st2, dev2, dcs2) dst hstep'
            have hpref : st.ffi.ioEvents ++ [evt] <+:
                st.ffi.ioEvents ++ io := by
              have hp := hmono.1
              rw [hst2io] at hp
              rw [hio] at hp
              exact hp
            have hprefix : [evt] <+: io :=
              list_prefix_append_left_cancel _ _ _ hpref
            let dsta1 : Dstate :=
              { dsta with refs := dsta.refs.set lnum (.w8array wsRet) }
            let deva1 : Deval :=
              .expVal envInner (.val (.conv none [])) csHol locs pat
            have hdrel1 : dstateRel dsta1 st2 := by
              unfold dstateRel at hdrel ⊢
              rcases hdrel with ⟨hr, hts, hes, hev⟩
              simp [dsta1, hst2, hr, hts, hes, hev]
            have hdevrel1 : DevalRel deva1 dev2 := by
              rw [hdev2]
              exact DevalRel.expVal hctxtTail
            cases io with
            | nil => simp at hprefix
            | cons head tail =>
                obtain ⟨hhead, _⟩ := List.cons_prefix_cons.mp hprefix
                subst hhead
                have hioTail : dst.1.ffi.ioEvents = st2.ffi.ioEvents ++ tail := by
                  rw [hio, hst2io, List.append_assoc]
                  simp
                obtain ⟨m, hm⟩ := ih dsta1 st2 deva1 dev2 dcs2 env dst tail
                  hdrel1 hdevrel1 hstep' hioTail
                have hm' : tracePrefix m (st.ffi.oracle, ffiStNew)
                    (holInterp env (.dstep dsta1 deva1 dcs2)) =
                      (tail, none) := by
                  simpa [itreeFfi, hst2, dsta1, deva1] using hm
                have htrace := (holTracePrefixInterp st.ffi.oracle
                  st.ffi.ffiState env (.dstep dsta deva dcs) m).2
                rw [hAct] at htrace
                dsimp only at htrace
                rw [hor] at htrace
                dsimp only at htrace
                have hne1 : ¬ (ws.length ≠ wsRet.length ∧ m = 0) := by
                  intro hh
                  exact hh.1 hlen
                have hne2 : ¬ (ws.length ≠ wsRet.length) := by
                  intro hh
                  exact hh hlen
                rw [ite_eq_right hne1, ite_eq_right hne2] at htrace
                rw [hm'] at htrace
                exact ⟨m + 1, by simpa [itreeFfi, evt] using htrace⟩

/-- HOL `decl_step_trace_prefix_io_events_lemma`
    (`itree_semanticsEquivScript.sml:1494-1549`).
    Longer than 2x HOL's 56-line proof because the step-relation cases and
    FFI-preservation arguments are spelled out explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "decl_step_trace_prefix_io_events_lemma" 1494]
theorem holDeclStepTracePrefixIoEventsLemma {α : Type}
    (dsta : Dstate) (st : State α) (deva : Deval) (devb : DeclEval)
    (env : SemEnv Value) (dcs : List DeclCtxtFrame)
    (dst : SmallDeclState α) (io : List HolIoEvent)
    (h : dstateRel dsta st ∧ DevalRel deva devb ∧
      Relation.ReflTransGen (smallDeclStepReln env) (st, devb, dcs) dst ∧
      dst.1.ffi.ioEvents = st.ffi.ioEvents ++ io) :
    ∃ n, tracePrefix n (itreeFfi st)
      (holInterp env (.dstep dsta deva dcs)) = (io, none) := by
  rcases h with ⟨hdrel, hdevrel, hrtc, hio⟩
  obtain ⟨n, hn⟩ :=
    (holDeclStepRelnEqStepNCml env (st, devb, dcs) dst).mp hrtc
  exact declStepTracePrefixIoEvents_forward n dsta st deva devb dcs env dst io
    hdrel hdevrel hn hio

private theorem tracePrefixDeclStepIoEvents_reverse {α : Type}
    (env : SemEnv Value) :
    ∀ (n : Nat) (io : List HolIoEvent) (oracle : HolOracle α)
      (ffiSt : α) (dsta : Dstate) (st : State α) (deva : Deval)
      (devb : DeclEval) (dcs : List DeclCtxtFrame),
      dstateRel dsta st ∧ DevalRel deva devb ∧
        tracePrefix n (oracle, ffiSt)
          (holInterp env (.dstep dsta deva dcs)) = (io, none) →
      ∃ (st' : State α) (devb' : DeclEval) (dcs' : List DeclCtxtFrame),
        Relation.ReflTransGen (smallDeclStepReln env)
          ({ st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents },
            devb, dcs) (st', devb', dcs') ∧
        st'.ffi.ioEvents = st.ffi.ioEvents ++ io := by
  intro n
  induction n with
  | zero =>
      intro io oracle ffiSt dsta st deva devb dcs h
      rcases h with ⟨hdrel, hdevrel, htrace⟩
      have hio : io = [] := by
        have hfst := congrArg Prod.fst htrace
        simpa [tracePrefix] using hfst.symm
      subst hio
      refine ⟨{ st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents },
        devb, dcs, Relation.ReflTransGen.refl, ?_⟩
      simp
  | succ n ih =>
      intro io oracle ffiSt dsta st deva devb dcs h
      rcases h with ⟨hdrel, hdevrel, htrace⟩
      let st0 : State α :=
        { st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents }
      have htr := htrace
      rw [(holTracePrefixInterp oracle ffiSt env
        (.dstep dsta deva dcs) n).2] at htr
      cases hs : holStepUntilHalt env (.dstep dsta deva dcs) with
      | ret =>
          simp [hs] at htr
      | div =>
          simp [hs] at htr
          subst io
          exact ⟨st0, devb, dcs, Relation.ReflTransGen.refl, by simp [st0]⟩
      | err =>
          simp [hs] at htr
      | act dstA ev locsA patA dcsA =>
          rcases ev with ⟨s0, conf, ws, lnum, envAct, cs⟩
          simp only [hs] at htr
          cases hor : oracle s0 ffiSt conf ws with
          | final outcome =>
              by_cases hn0 : n = 0
              · subst hn0
                simp [hor] at htr
                subst io
                exact ⟨st0, devb, dcs, Relation.ReflTransGen.refl,
                  by simp [st0]⟩
              · simp [hor, hn0] at htr
          | ret ffiStRet wsRet =>
              let evt : HolIoEvent :=
                HolIoEvent.mk s0 conf (ws.zip wsRet)
              by_cases hlen : ws.length = wsRet.length
              · have hne1 : ¬ (ws.length ≠ wsRet.length ∧ n = 0) := by
                  intro hh
                  exact hh.1 hlen
                have hne2 : ¬ (ws.length ≠ wsRet.length) := by
                  intro hh
                  exact hh hlen
                rw [hor] at htr
                dsimp only at htr
                rw [ite_eq_right hne1, ite_eq_right hne2] at htr
                cases htail : tracePrefix n (oracle, ffiStRet)
                    (holInterp env (.dstep { dstA with
                      refs := dstA.refs.set lnum (.w8array wsRet) }
                      (.expVal envAct (.val (.conv none [])) cs locsA patA)
                      dcsA)) with
                | mk ioT resT =>
                    rw [htail] at htr
                    dsimp only at htr
                    have hioEq : io = evt :: ioT := by
                      have hfst := congrArg Prod.fst htr
                      simpa [evt] using hfst.symm
                    have hres : resT = none := by
                      have hsnd := congrArg Prod.snd htr
                      simpa using hsnd
                    obtain ⟨j, dstK, devK, dcsK, hstepK, hDffi, _⟩ :=
                      holStepUntilHalt_act_step env dsta deva dcs dstA
                        (s0, conf, ws, lnum, envAct, cs) locsA patA dcsA hs
                    cases s0 with
                    | sharedMem mop =>
                        exact absurd rfl
                          (holDstepNotSharedMem env dstK devK dcsK dstA
                            (.sharedMem mop) conf ws lnum envAct cs
                            locsA patA dcsA mop hDffi)
                    | extCall sName =>
                        have hrel0 : DstepResultRel (.dstep dsta deva dcs)
                            (.dstep (st0, devb, dcs)) :=
                          DstepResultRel.dstep (dstateRel_setFfi dsta st _ hdrel)
                            hdevrel
                        have hnotDffiK : ¬ (isDffi (holStepN env j
                            (.dstep dsta deva dcs)) = true) := by
                          rw [hstepK]
                          simp [isDffi]
                        obtain ⟨hrelK, hffiK⟩ :=
                          holDstepResultRelN j dsta deva dcs
                            (st0, devb, dcs) env ⟨hrel0, hnotDffiK⟩
                        rw [hstepK] at hrelK
                        obtain ⟨stL, dev2L, hsmallK, hdrelL, hdevL⟩ :=
                          dstepResultRel_dstep_cases hrelK
                        have hrtc1 : Relation.ReflTransGen
                            (smallDeclStepReln env) (st0, devb, dcs)
                            (stL, dev2L, dcsK) :=
                          (holDeclStepRelnEqStepNCml env (st0, devb, dcs)
                            (stL, dev2L, dcsK)).mpr ⟨j, hsmallK⟩
                        obtain ⟨envA, ffi, confA, cs2, b, _hconfEq,
                            hdevKEq, hdev2LEq, _hlook, _hsne, hdgetL,
                            hsmStep⟩ :=
                          holDstepResultRelSingleFFIStrong (α := α) dstK devK
                            dcsK stL dev2L dcsK env dstA sName conf ws lnum
                            envAct cs locsA patA dcsA
                            ⟨DstepResultRel.dstep hdrelL hdevL, hDffi⟩
                        obtain ⟨_envA', _confA', _b', hdstEq, hdcsEq,
                            _hdevEq', _hconfEq', _hlookEq', _hsneEq'⟩ :=
                          (holDstepToDffi env dstK devK dcsK dstA sName conf
                            ws lnum envAct cs locsA patA dcsA).mp hDffi
                        subst dstA
                        subst dcsA
                        have hget : dgetFfi (stepNCml env j
                            (.dstep (st0, devb, dcs))) = some stL.ffi := by
                          rw [hsmallK]
                          rfl
                        have hget0 := hffiK stL.ffi hget
                        have hffiStL : stL.ffi = st0.ffi := by
                          have hsome : some st0.ffi = some stL.ffi := hget0
                          exact (Option.some.inj hsome).symm
                        have hffiEq : ffi = st0.ffi := by
                          have hsome : some stL.ffi = some ffi := hdgetL
                          have h1 : stL.ffi = ffi := Option.some.inj hsome
                          exact h1.symm.trans hffiStL
                        have hsmStep' : smallDeclStep env (stL, dev2L, dcsK) =
                            .dstep ({ stL with
                                refs := stL.refs.set lnum (.w8array wsRet),
                                ffi := { stL.ffi with
                                  ffiState := ffiStRet
                                  ioEvents := stL.ffi.ioEvents ++ [evt] } },
                              .expVal envAct (.val (.conv none [])) cs2
                                locsA patA, dcsK) := by
                          rw [hsmStep, hffiEq]
                          dsimp only [st0]
                          rw [hor]
                          dsimp only
                          have hneLen : ¬ wsRet.length ≠ ws.length := by
                            intro hh
                            exact hh hlen.symm
                          rw [ite_eq_right hneLen]
                        let st2 : State α :=
                          { stL with
                            refs := stL.refs.set lnum (.w8array wsRet),
                            ffi := { stL.ffi with
                              ffiState := ffiStRet
                              ioEvents := stL.ffi.ioEvents ++ [evt] } }
                        let dev2Next : DeclEval :=
                          .expVal envAct (.val (.conv none [])) cs2 locsA patA
                        have hsmStep2 : smallDeclStep env (stL, dev2L, dcsK) =
                            .dstep (st2, dev2Next, dcsK) := by
                          simpa [st2, dev2Next] using hsmStep'
                        rw [hdevKEq, hdev2LEq] at hdevL
                        have hctxtTail : ctxtRel cs cs2 := by
                          cases hdevL with
                          | expVal hctxt =>
                              unfold ctxtRel at hctxt ⊢
                              cases hctxt with
                              | cons _ htail => exact htail
                        let dsta1 : Dstate :=
                          { dstK with
                            refs := dstK.refs.set lnum (.w8array wsRet) }
                        let deva1 : Deval :=
                          .expVal envAct (.val (.conv none [])) cs locsA patA
                        have hdrel1 : dstateRel dsta1 st2 := by
                          unfold dstateRel at hdrelL ⊢
                          rcases hdrelL with ⟨hr, hts, hes, hev⟩
                          simp [dsta1, st2, hr, hts, hes, hev]
                        have hdevrel1 : DevalRel deva1 dev2Next :=
                          DevalRel.expVal hctxtTail
                        have htailNone : tracePrefix n (oracle, ffiStRet)
                            (holInterp env (.dstep dsta1 deva1 dcsK)) =
                              (ioT, none) := by
                          simpa [dsta1, deva1, hres] using htail
                        obtain ⟨stF, devbF, dcsF, hrtcIH, hioIH⟩ :=
                          ih ioT oracle ffiStRet dsta1 st2 deva1 dev2Next dcsK
                            ⟨hdrel1, hdevrel1, htailNone⟩
                        let ffi2 : HolFfiState α :=
                          HolFfiState.mk oracle ffiStRet st2.ffi.ioEvents
                        have hst2Start : { st2 with ffi := ffi2 } = st2 := by
                          simp [st2, ffi2, hffiStL, st0]
                        have hrtcIH' : Relation.ReflTransGen
                            (smallDeclStepReln env) (st2, dev2Next, dcsK)
                            (stF, devbF, dcsF) := by
                          rw [← hst2Start]
                          exact hrtcIH
                        have hrtc12 : Relation.ReflTransGen
                            (smallDeclStepReln env) (st0, devb, dcs)
                            (st2, dev2Next, dcsK) :=
                          Relation.ReflTransGen.tail hrtc1 hsmStep2
                        have hrtcAll : Relation.ReflTransGen
                            (smallDeclStepReln env) (st0, devb, dcs)
                            (stF, devbF, dcsF) :=
                          hrtc12.trans hrtcIH'
                        have hst2io : st2.ffi.ioEvents =
                            st.ffi.ioEvents ++ [evt] := by
                          simp [st2, hffiStL, st0]
                        have hioTarget : stF.ffi.ioEvents =
                            st.ffi.ioEvents ++ io := by
                          rw [hioIH, hst2io, hioEq, List.append_assoc]
                          simp
                        exact ⟨stF, devbF, dcsF, by simpa [st0] using hrtcAll,
                          hioTarget⟩
              · have hne : ws.length ≠ wsRet.length := hlen
                by_cases hn0 : n = 0
                · subst hn0
                  simp [hor, hne] at htr
                  subst io
                  exact ⟨st0, devb, dcs, Relation.ReflTransGen.refl,
                    by simp [st0]⟩
                · simp [hor, hne, hn0] at htr

/-- HOL `trace_prefix_decl_step_io_events_lemma`
    (`itree_semanticsEquivScript.sml:1551-1632`).
    Longer than 2x HOL's 82-line proof because the step-relation,
    FFI-preservation and trace-event arguments are spelled out explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "trace_prefix_decl_step_io_events_lemma" 1551]
theorem holTracePrefixDeclStepIoEventsLemma {α : Type}
    (env : SemEnv Value) (n : Nat) (io : List HolIoEvent)
    (oracle : HolOracle α) (ffiSt : α) (dsta : Dstate) (st : State α)
    (deva : Deval) (devb : DeclEval) (dcs : List DeclCtxtFrame)
    (h : dstateRel dsta st ∧ DevalRel deva devb ∧
      tracePrefix n (oracle, ffiSt)
        (holInterp env (.dstep dsta deva dcs)) = (io, none)) :
    ∃ (st' : State α) (devb' : DeclEval) (dcs' : List DeclCtxtFrame),
      Relation.ReflTransGen (smallDeclStepReln env)
        ({ st with ffi := HolFfiState.mk oracle ffiSt st.ffi.ioEvents },
          devb, dcs) (st', devb', dcs') ∧
      st'.ffi.ioEvents = st.ffi.ioEvents ++ io := by
  exact tracePrefixDeclStepIoEvents_reverse env n io oracle ffiSt dsta st
    deva devb dcs h

/-- HOL `decl_step_trace_prefix_io_events`
    (`itree_semanticsEquivScript.sml:1810-1829`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "decl_step_trace_prefix_io_events" 1821]
theorem holDeclStepTracePrefixIoEvents {α : Type}
    (env : SemEnv Value) (st : State α) (ds : List Dec)
    (st' : State α) (dev : DeclEval) (dcs : List DeclCtxtFrame)
    (h : Relation.ReflTransGen (smallDeclStepReln env)
      (st, .decl (.dlocal [] ds), []) (st', dev, dcs)) :
    ∃ (n : Nat) (io : List HolIoEvent),
      tracePrefix n (itreeFfi st) (holItreeOf st env ds) = (io, none) ∧
      st'.ffi.ioEvents = st.ffi.ioEvents ++ io := by
  obtain ⟨n, hn⟩ := (holDeclStepRelnEqStepNCml env
    (st, .decl (.dlocal [] ds), []) (st', dev, dcs)).mp h
  have hdrel : dstateRel (holDstateOf st) st :=
    (holDstateRelDstateOf (holDstateOf st) st).mpr rfl
  have hdevrel : DevalRel (.decl (.dlocal [] ds)) (.decl (.dlocal [] ds)) :=
    DevalRel.decl _
  have hmono : ioEventsMonoHOL st.ffi st'.ffi :=
    holIoEventsMonoStepNCml env n (st, .decl (.dlocal [] ds), [])
      (st', dev, dcs) hn
  obtain ⟨io, hio⟩ := list_eq_append_of_prefix hmono.1
  obtain ⟨m, hm⟩ := holDeclStepTracePrefixIoEventsLemma (holDstateOf st) st
    (.decl (.dlocal [] ds)) (.decl (.dlocal [] ds)) env [] (st', dev, dcs) io
    ⟨hdrel, hdevrel, h, hio⟩
  exact ⟨m, io, by simpa [holItreeOf] using hm, hio⟩

/-- HOL `trace_prefix_decl_step_io_events`
    (`itree_semanticsEquivScript.sml:1831-1852`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "trace_prefix_decl_step_io_events" 1836]
theorem holTracePrefixDeclStepIoEvents {α : Type}
    (n : Nat) (st : State α) (env : SemEnv Value) (ds : List Dec)
    (io : List HolIoEvent)
    (h : tracePrefix n (itreeFfi st) (holItreeOf st env ds) = (io, none)) :
    ∃ (st' : State α) (dev : DeclEval) (dcs : List DeclCtxtFrame),
      Relation.ReflTransGen (smallDeclStepReln env)
        (st, .decl (.dlocal [] ds), []) (st', dev, dcs) ∧
      st'.ffi.ioEvents = st.ffi.ioEvents ++ io := by
  have hdrel : dstateRel (holDstateOf st) st :=
    (holDstateRelDstateOf (holDstateOf st) st).mpr rfl
  have hdevrel : DevalRel (.decl (.dlocal [] ds)) (.decl (.dlocal [] ds)) :=
    DevalRel.decl _
  have htrace : tracePrefix n (st.ffi.oracle, st.ffi.ffiState)
      (holInterp env (.dstep (holDstateOf st) (.decl (.dlocal [] ds)) [])) =
        (io, none) := by
    simpa [holItreeOf, itreeFfi] using h
  obtain ⟨st', dev, dcs, hrtc, hio⟩ :=
    holTracePrefixDeclStepIoEventsLemma env n io st.ffi.oracle
      st.ffi.ffiState (holDstateOf st) st (.decl (.dlocal [] ds))
      (.decl (.dlocal [] ds)) [] ⟨hdrel, hdevrel, htrace⟩
  exact ⟨st', dev, dcs, by simpa using hrtc, hio⟩


private theorem extendDecEnv_empty_left (env : SemEnv Value) :
    extendDecEnv emptyDecEnv env = env := by
  cases env with
  | mk v c =>
      cases v with
      | bind vv vm =>
          cases c with
          | bind cv cm =>
              simp [extendDecEnv, emptyDecEnv, nsAppend, nsEmpty]

private theorem extendDecEnv_empty_right (env : SemEnv Value) :
    extendDecEnv env emptyDecEnv = env := by
  cases env with
  | mk v c =>
      cases v with
      | bind vv vm =>
          cases c with
          | bind cv cm =>
              simp [extendDecEnv, emptyDecEnv, nsAppend, nsEmpty]

private theorem collapseEnv_append (benv : SemEnv Value)
    (c1 c2 : DeclCtxt) :
    collapseEnv benv (c1 ++ c2) = collapseEnv (collapseEnv benv c2) c1 := by
  induction c1 with
  | nil => simp [collapseEnv]
  | cons frame rest ih =>
      cases frame with
      | cdmod mn env ds => simp only [List.cons_append, collapseEnv, ih]
      | cdlocalL lenv lds gds => simp only [List.cons_append, collapseEnv, ih]
      | cdlocalG lenv genv gds => simp only [List.cons_append, collapseEnv, ih]

private def appendCtxtResult {α : Type} (extra : DeclCtxt) :
    DeclStepResult α → DeclStepResult α
  | .dstep (st, dev, c) => .dstep (st, dev, c ++ extra)
  | .dabort a => .dabort a
  | .ddone => .ddone
  | .draise v => .draise v

private theorem smallDeclContinue_append {α : Type} (env : SemEnv Value)
    (st : State α) (c extra : DeclCtxt) (r : DeclStepResult α)
    (h : smallDeclContinue env st c = r) (hne : r ≠ .ddone) :
    smallDeclContinue env st (c ++ extra) = appendCtxtResult extra r := by
  subst r
  cases c with
  | nil =>
      simp [smallDeclContinue] at hne
  | cons frame rest =>
      cases frame with
      | cdmod mn env0 ds =>
          cases ds with
          | nil =>
              simp only [List.cons_append, smallDeclContinue, appendCtxtResult]
          | cons d ds =>
              simp only [List.cons_append, smallDeclContinue, appendCtxtResult]
      | cdlocalL lenv lds gds =>
          cases lds with
          | nil =>
              simp only [List.cons_append, smallDeclContinue, appendCtxtResult]
          | cons ld lds =>
              simp only [List.cons_append, smallDeclContinue, appendCtxtResult]
      | cdlocalG lenv genv gds =>
          cases gds with
          | nil =>
              simp only [List.cons_append, smallDeclContinue, appendCtxtResult]
          | cons gd gds =>
              simp only [List.cons_append, smallDeclContinue, appendCtxtResult]

private theorem smallDeclContinue_cons_ne_ddone {α : Type}
    (env : SemEnv Value) (st : State α) (frame : DeclCtxtFrame)
    (rest : DeclCtxt) :
    smallDeclContinue env st (frame :: rest) ≠ .ddone := by
  cases frame with
  | cdmod mn env0 ds =>
      cases ds with
      | nil => simp [smallDeclContinue]
      | cons d ds => simp [smallDeclContinue]
  | cdlocalL lenv lds gds =>
      cases lds with
      | nil => simp [smallDeclContinue]
      | cons ld lds => simp [smallDeclContinue]
  | cdlocalG lenv genv gds =>
      cases gds with
      | nil => simp [smallDeclContinue]
      | cons gd gds => simp [smallDeclContinue]

private theorem smallDeclStep_ctxtWeaken {α : Type} (benv : SemEnv Value)
    (extra : DeclCtxt) (st : State α) (dev : DeclEval) (c : DeclCtxt)
    (hnb : ¬ (c = [] ∧ ∃ e, dev = .env e)) :
    smallDeclStep benv (st, dev, c ++ extra) =
      appendCtxtResult extra
        (smallDeclStep (collapseEnv benv extra) (st, dev, c)) := by
  have hcol : collapseEnv benv (c ++ extra) =
      collapseEnv (collapseEnv benv extra) c := collapseEnv_append benv c extra
  cases dev with
  | decl d =>
      cases d with
      | dlet locs p e =>
          simp only [smallDeclStep, hcol]
          split_ifs with hc
          · simp [appendCtxtResult]
          · simp [appendCtxtResult]
      | dletrec locs funs =>
          simp only [smallDeclStep, hcol]
          split_ifs with hc
          · simp [appendCtxtResult]
          · simp [appendCtxtResult]
      | dtype locs tds =>
          simp only [smallDeclStep]
          split_ifs with hc
          · simp [appendCtxtResult]
          · simp [appendCtxtResult]
      | dtabbrev locs tvs n t =>
          simp [smallDeclStep, appendCtxtResult]
      | dexn locs cn ts =>
          simp [smallDeclStep, appendCtxtResult]
      | dmod mn ds =>
          simp [smallDeclStep, appendCtxtResult, List.cons_append]
      | dlocal lds gds =>
          simp [smallDeclStep, appendCtxtResult, List.cons_append]
      | denv n =>
          simp only [smallDeclStep, hcol]
          cases h : declareEnv st.evalState (collapseEnv (collapseEnv benv extra) c) with
          | none =>
              simp [appendCtxtResult]
          | some res =>
              rcases res with ⟨x, es'⟩
              simp [appendCtxtResult]
  | env env0 =>
      simp only [smallDeclStep] at ⊢
      cases c with
      | nil => exact (hnb ⟨rfl, ⟨env0, rfl⟩⟩).elim
      | cons frame rest =>
          exact smallDeclContinue_append env0 st (frame :: rest) extra
            (smallDeclContinue env0 st (frame :: rest)) rfl
            (smallDeclContinue_cons_ne_ddone env0 st frame rest)
  | expVal env0 ev ec locs p =>
      cases ev with
      | exp e =>
          cases ec with
          | nil =>
              cases hs : smallEStep (env0, (st.refs, st.ffi),
                  .exp e, []) with
              | estep q =>
                  rcases q with ⟨env1, s1, ev1, ec1⟩
                  rcases s1 with ⟨refs1, ffi1⟩
                  simp [smallDeclStep, hs, appendCtxtResult]
              | eabort a =>
                  simp [smallDeclStep, hs, appendCtxtResult]
              | estuck =>
                  simp [smallDeclStep, hs, appendCtxtResult]
          | cons frame rest =>
              cases hs : smallEStep (env0, (st.refs, st.ffi),
                  .exp e, frame :: rest) with
              | estep q =>
                  rcases q with ⟨env1, s1, ev1, ec1⟩
                  rcases s1 with ⟨refs1, ffi1⟩
                  simp [smallDeclStep, hs, appendCtxtResult]
              | eabort a =>
                  simp [smallDeclStep, hs, appendCtxtResult]
              | estuck =>
                  simp [smallDeclStep, hs, appendCtxtResult]
      | val v =>
          cases ec with
          | nil =>
              by_cases hb : (patBindings p).Nodup
              · cases hp : pmatch (collapseEnv (collapseEnv benv extra) c).c
                    st.refs p v [] with
                | typeError =>
                    simp [smallDeclStep, hcol, hb, hp, appendCtxtResult]
                | noMatch =>
                    simp [smallDeclStep, hcol, hb, hp, appendCtxtResult]
                | «match» newVals =>
                    simp [smallDeclStep, hcol, hb, hp, appendCtxtResult]
              · simp [smallDeclStep, hb, appendCtxtResult]
          | cons frame rest =>
              cases hs : smallEStep (env0, (st.refs, st.ffi),
                  .val v, frame :: rest) with
              | estep q =>
                  rcases q with ⟨env1, s1, ev1, ec1⟩
                  rcases s1 with ⟨refs1, ffi1⟩
                  simp [smallDeclStep, hs, appendCtxtResult]
              | eabort a =>
                  simp [smallDeclStep, hs, appendCtxtResult]
              | estuck =>
                  simp [smallDeclStep, hs, appendCtxtResult]
      | exn v =>
          cases ec with
          | nil =>
              simp [smallDeclStep, appendCtxtResult]
          | cons frame rest =>
              cases hs : smallEStep (env0, (st.refs, st.ffi),
                  .exn v, frame :: rest) with
              | estep q =>
                  rcases q with ⟨env1, s1, ev1, ec1⟩
                  rcases s1 with ⟨refs1, ffi1⟩
                  simp [smallDeclStep, hs, appendCtxtResult]
              | eabort a =>
                  simp [smallDeclStep, hs, appendCtxtResult]
              | estuck =>
                  simp [smallDeclStep, hs, appendCtxtResult]


private theorem extendDecEnv_assoc_private (a b c : SemEnv Value) :
    extendDecEnv a (extendDecEnv b c) = extendDecEnv (extendDecEnv a b) c := by
  cases a with
  | mk av ac =>
      cases b with
      | mk bv bc =>
          cases c with
          | mk cv cc =>
              cases av with
              | bind avv avm =>
                  cases bv with
                  | bind bvv bvm =>
                      cases cv with
                      | bind cvv cvm =>
                          cases ac with
                          | bind acv acm =>
                              cases bc with
                              | bind bcv bcm =>
                                  cases cc with
                                  | bind ccv ccm =>
                                      simp [extendDecEnv, nsAppend,
                                        List.append_assoc]

private theorem smallDeclStepReln_ctxtWeaken {α : Type}
    (benv : SemEnv Value) (extra : DeclCtxt)
    (a b : SmallDeclState α)
    (h : smallDeclStepReln (collapseEnv benv extra) a b) :
    smallDeclStepReln benv
      (a.1, a.2.1, a.2.2 ++ extra)
      (b.1, b.2.1, b.2.2 ++ extra) := by
  rcases a with ⟨st, dev, c⟩
  rcases b with ⟨st', dev', c'⟩
  have hstep : smallDeclStep (collapseEnv benv extra) (st, dev, c) =
      .dstep (st', dev', c') := h
  have hnb : ¬ (c = [] ∧ ∃ e, dev = .env e) := by
    rintro ⟨rfl, ⟨e, rfl⟩⟩
    simp [smallDeclStep, smallDeclContinue] at hstep
  have hw := smallDeclStep_ctxtWeaken benv extra st dev c hnb
  rw [hstep, appendCtxtResult] at hw
  exact hw

private theorem smallDeclStepReln_rtc_ctxtWeaken {α : Type}
    (benv : SemEnv Value) (extra : DeclCtxt)
    (a b : SmallDeclState α)
    (h : Relation.ReflTransGen (smallDeclStepReln (collapseEnv benv extra)) a b) :
    Relation.ReflTransGen (smallDeclStepReln benv)
      (a.1, a.2.1, a.2.2 ++ extra)
      (b.1, b.2.1, b.2.2 ++ extra) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail middle last hsteps hstep ih =>
      exact Relation.ReflTransGen.tail ih
        (smallDeclStepReln_ctxtWeaken benv extra middle last hstep)

private def mapEnvResult (genv : SemEnv Value) :
    Result (SemEnv Value) Value → Result (SemEnv Value) Value
  | .val e => .val (extendDecEnv e genv)
  | .err e => .err e

private theorem mapEnvResult_combine (genv env1 : SemEnv Value)
    (r : Result (SemEnv Value) Value) :
    mapEnvResult genv (combineDecResult env1 r) =
      mapEnvResult (extendDecEnv env1 genv) r := by
  cases r with
  | val e =>
      have hcomb :
          combineDecResult env1 (.val e : Result (SemEnv Value) Value) =
            .val (extendDecEnv e env1) := rfl
      rw [hcomb]
      simp [mapEnvResult, extendDecEnv_assoc_private]
  | err e => simp [mapEnvResult, combineDecResult]

private theorem mapEnvResult_empty (r : Result (SemEnv Value) Value) :
    mapEnvResult emptyDecEnv r = r := by
  cases r with
  | val e => simp [mapEnvResult, extendDecEnv_empty_right]
  | err e => rfl

private theorem smallEvalDec_prefix {α : Type} (env : SemEnv Value)
    (dst dst' : SmallDeclState α)
    (res : State α × Result (SemEnv Value) Value)
    (hrtc : Relation.ReflTransGen (smallDeclStepReln env) dst dst')
    (h : smallEvalDec env dst' res) : smallEvalDec env dst res := by
  rcases res with ⟨st, res⟩
  cases res with
  | val e =>
      have hrc : Relation.ReflTransGen (smallDeclStepReln env)
          dst' (st, .env e, []) := h
      exact hrtc.trans hrc
  | err err =>
      cases err with
      | «raise» v =>
          rcases h with ⟨dev', dcs', hrc2, hstep⟩
          exact ⟨dev', dcs', hrtc.trans hrc2, hstep⟩
      | abort a =>
          rcases h with ⟨dev', dcs', hrc2, hstep⟩
          exact ⟨dev', dcs', hrtc.trans hrc2, hstep⟩

private theorem smallEvalDec_ctxtWeaken_err {α : Type}
    (benv : SemEnv Value) (extra : DeclCtxt)
    (dst : SmallDeclState α) (st' : State α) (err : ErrorResult Value)
    (h : smallEvalDec (collapseEnv benv extra) dst (st', .err err)) :
    smallEvalDec benv
      (dst.1, dst.2.1, dst.2.2 ++ extra)
      (st', .err err) := by
  rcases dst with ⟨st, dev, c⟩
  cases err with
  | «raise» v =>
      rcases h with ⟨dev', dcs', hrtc, hstep⟩
      have hrtcW := smallDeclStepReln_rtc_ctxtWeaken benv extra
        (st, dev, c) (st', dev', dcs') hrtc
      have hnb : ¬ (dcs' = [] ∧ ∃ e, dev' = .env e) := by
        rintro ⟨rfl, ⟨e, rfl⟩⟩
        simp [smallDeclStep, smallDeclContinue] at hstep
      have hw := smallDeclStep_ctxtWeaken benv extra st' dev' dcs' hnb
      rw [hstep, appendCtxtResult] at hw
      exact ⟨dev', dcs' ++ extra, hrtcW, hw⟩
  | abort a =>
      rcases h with ⟨dev', dcs', hrtc, hstep⟩
      have hrtcW := smallDeclStepReln_rtc_ctxtWeaken benv extra
        (st, dev, c) (st', dev', dcs') hrtc
      have hnb : ¬ (dcs' = [] ∧ ∃ e, dev' = .env e) := by
        rintro ⟨rfl, ⟨e, rfl⟩⟩
        simp [smallDeclStep, smallDeclContinue] at hstep
      have hw := smallDeclStep_ctxtWeaken benv extra st' dev' dcs' hnb
      rw [hstep, appendCtxtResult] at hw
      exact ⟨dev', dcs' ++ extra, hrtcW, hw⟩


private theorem smallEvalDecs_at_global_decl {α : Type} :
    ∀ (ds : List Dec) (benv genv : SemEnv Value)
      (st st' : State α) (d : Dec)
      (res : Result (SemEnv Value) Value),
      SmallEvalDecs (extendDecEnv genv benv) st (d :: ds) (st', res) →
      smallEvalDec benv (st, .decl d, [.cdlocalG emptyDecEnv genv ds])
        (st', mapEnvResult genv res) := by
  intro ds
  induction ds with
  | nil =>
      intro benv genv st st' d res h
      let extra : DeclCtxt := [.cdlocalG emptyDecEnv genv []]
      have hcolExtra : collapseEnv benv extra = extendDecEnv genv benv := by
        simp [extra, collapseEnv, extendDecEnv_empty_right]
      have hdRtc : ∀ (st1 : State α) (env1 : SemEnv Value),
          smallEvalDec (extendDecEnv genv benv) (st, .decl d, [])
              (st1, .val env1) →
          Relation.ReflTransGen (smallDeclStepReln benv)
            (st, .decl d, extra) (st1, .env env1, extra) := by
        intro st1 env1 hd
        have hrtc : Relation.ReflTransGen
            (smallDeclStepReln (extendDecEnv genv benv))
            (st, .decl d, []) (st1, .env env1, []) := hd
        rw [← hcolExtra] at hrtc
        exact smallDeclStepReln_rtc_ctxtWeaken benv extra
          (st, .decl d, []) (st1, .env env1, []) hrtc
      cases h with
      | consErr hd =>
          rename_i err
          have hd' : smallEvalDec (collapseEnv benv extra)
              (st, .decl d, []) (st', .err err) := by
            rw [hcolExtra]
            exact hd
          have hw := smallEvalDec_ctxtWeaken_err benv extra
            (st, .decl d, []) st' err hd'
          simpa [mapEnvResult, extra] using hw
      | consVal hd ht =>
          cases ht with
          | nil =>
              rename_i env1
              have hrtc := hdRtc st' env1 hd
              have hstep : smallDeclStepReln benv
                  (st', .env env1, extra)
                  (st', .env (extendDecEnv env1 genv), []) := by
                simp [smallDeclStepReln, smallDeclStep, smallDeclContinue,
                  extra]
              have hrtcTotal := Relation.ReflTransGen.tail hrtc hstep
              have hgoal : smallEvalDec benv
                  (st, .decl d, [.cdlocalG emptyDecEnv genv []])
                  (st', mapEnvResult genv
                    (combineDecResult env1 (.val emptyDecEnv))) := by
                have hmap : mapEnvResult genv
                    (combineDecResult env1 (.val emptyDecEnv)) =
                    .val (extendDecEnv env1 genv) := by
                  have hcomb :
                      combineDecResult env1 (.val emptyDecEnv :
                        Result (SemEnv Value) Value) =
                        .val (extendDecEnv emptyDecEnv env1) := rfl
                  rw [hcomb]
                  simp [mapEnvResult, extendDecEnv_empty_left]
                rw [hmap]
                exact hrtcTotal
              exact hgoal
  | cons d1 ds' ih =>
      intro benv genv st st' d res h
      let extra : DeclCtxt := [.cdlocalG emptyDecEnv genv (d1 :: ds')]
      have hcolExtra : collapseEnv benv extra = extendDecEnv genv benv := by
        simp [extra, collapseEnv, extendDecEnv_empty_right]
      have hdRtc : ∀ (st1 : State α) (env1 : SemEnv Value),
          smallEvalDec (extendDecEnv genv benv) (st, .decl d, [])
              (st1, .val env1) →
          Relation.ReflTransGen (smallDeclStepReln benv)
            (st, .decl d, extra) (st1, .env env1, extra) := by
        intro st1 env1 hd
        have hrtc : Relation.ReflTransGen
            (smallDeclStepReln (extendDecEnv genv benv))
            (st, .decl d, []) (st1, .env env1, []) := hd
        rw [← hcolExtra] at hrtc
        exact smallDeclStepReln_rtc_ctxtWeaken benv extra
          (st, .decl d, []) (st1, .env env1, []) hrtc
      cases h with
      | consErr hd =>
          rename_i err
          have hd' : smallEvalDec (collapseEnv benv extra)
              (st, .decl d, []) (st', .err err) := by
            rw [hcolExtra]
            exact hd
          have hw := smallEvalDec_ctxtWeaken_err benv extra
            (st, .decl d, []) st' err hd'
          simpa [mapEnvResult, extra] using hw
      | consVal hd ht =>
          rename_i env1 resTail st1
          have hrtc := hdRtc st1 env1 hd
          have hstep : smallDeclStepReln benv
              (st1, .env env1, extra)
              (st1, .decl d1,
                [.cdlocalG emptyDecEnv (extendDecEnv env1 genv) ds']) := by
            simp [smallDeclStepReln, smallDeclStep, smallDeclContinue, extra]
          have hrtcPrefix := Relation.ReflTransGen.tail hrtc hstep
          have htBase : SmallEvalDecs
              (extendDecEnv (extendDecEnv env1 genv) benv)
              st1 (d1 :: ds') (st', resTail) := by
            rw [← extendDecEnv_assoc_private]
            exact ht
          have hrec := ih benv (extendDecEnv env1 genv) st1 st' d1 resTail htBase
          have hprefix := smallEvalDec_prefix benv
            (st, .decl d, extra)
            (st1, .decl d1,
              [.cdlocalG emptyDecEnv (extendDecEnv env1 genv) ds'])
            (st', mapEnvResult (extendDecEnv env1 genv) resTail)
            hrtcPrefix hrec
          have hgoal : smallEvalDec benv
              (st, .decl d, [.cdlocalG emptyDecEnv genv (d1 :: ds')])
              (st', mapEnvResult genv
                (combineDecResult env1 resTail)) := by
            rw [mapEnvResult_combine]
            exact hprefix
          exact hgoal


private theorem smallEvalDecs_to_smallEvalDec_Dlocal {α : Type}
    (env : SemEnv Value) (st st' : State α) (ds : List Dec)
    (res : Result (SemEnv Value) Value)
    (h : SmallEvalDecs env st ds (st', res)) :
    smallEvalDec env (st, .decl (.dlocal [] ds), []) (st', res) := by
  cases ds with
  | nil =>
      cases h with
      | nil =>
          have h1 : smallDeclStepReln env
              (st, .decl (.dlocal [] []), [])
              (st, .env emptyDecEnv, [.cdlocalL emptyDecEnv [] []]) := by
            simp [smallDeclStepReln, smallDeclStep]
          have h2 : smallDeclStepReln env
              (st, .env emptyDecEnv, [.cdlocalL emptyDecEnv [] []])
              (st, .env emptyDecEnv, [.cdlocalG emptyDecEnv emptyDecEnv []]) := by
            simp [smallDeclStepReln, smallDeclStep, smallDeclContinue,
              extendDecEnv_empty_left]
          have h3 : smallDeclStepReln env
              (st, .env emptyDecEnv, [.cdlocalG emptyDecEnv emptyDecEnv []])
              (st, .env emptyDecEnv, []) := by
            simp [smallDeclStepReln, smallDeclStep, smallDeclContinue,
              extendDecEnv_empty_left]
          have h12 := Relation.ReflTransGen.tail
            (Relation.ReflTransGen.single h1) h2
          have h123 := Relation.ReflTransGen.tail h12 h3
          exact h123
  | cons d ds =>
      have h1 : smallDeclStepReln env
          (st, .decl (.dlocal [] (d :: ds)), [])
          (st, .env emptyDecEnv, [.cdlocalL emptyDecEnv [] (d :: ds)]) := by
        simp [smallDeclStepReln, smallDeclStep]
      have h2 : smallDeclStepReln env
          (st, .env emptyDecEnv, [.cdlocalL emptyDecEnv [] (d :: ds)])
          (st, .env emptyDecEnv,
            [.cdlocalG emptyDecEnv emptyDecEnv (d :: ds)]) := by
        simp [smallDeclStepReln, smallDeclStep, smallDeclContinue,
          extendDecEnv_empty_left]
      have h3 : smallDeclStepReln env
          (st, .env emptyDecEnv,
            [.cdlocalG emptyDecEnv emptyDecEnv (d :: ds)])
          (st, .decl d, [.cdlocalG emptyDecEnv emptyDecEnv ds]) := by
        simp [smallDeclStepReln, smallDeclStep, smallDeclContinue,
          extendDecEnv_empty_left]
      have h12 := Relation.ReflTransGen.tail
        (Relation.ReflTransGen.single h1) h2
      have h123 := Relation.ReflTransGen.tail h12 h3
      have hbase : SmallEvalDecs (extendDecEnv emptyDecEnv env)
          st (d :: ds) (st', res) := by
        simpa [extendDecEnv_empty_left] using h
      have hsmall := smallEvalDecs_at_global_decl ds env emptyDecEnv
        st st' d res hbase
      have hsmall' : smallEvalDec env
          (st, .decl d, [.cdlocalG emptyDecEnv emptyDecEnv ds])
          (st', res) := by
        simpa [mapEnvResult_empty] using hsmall
      exact smallEvalDec_prefix env
        (st, .decl (.dlocal [] (d :: ds)), [])
        (st, .decl d, [.cdlocalG emptyDecEnv emptyDecEnv ds])
        (st', res) h123 hsmall'


private theorem state_ffi_mk_self {α : Type} (st : State α) :
    { st with
      ffi := HolFfiState.mk st.ffi.oracle st.ffi.ffiState st.ffi.ioEvents } = st := by
  cases st with
  | mk clock refs ffi nextTypeStamp nextExnStamp evalState =>
      cases ffi with
      | mk oracle ffiState ioEvents => rfl

private theorem smallEvalDec_rtc_io_prefix {α : Type} (env : SemEnv Value)
    (st : State α) (devb : DeclEval) (dcs : List DeclCtxtFrame)
    (dst : SmallDeclState α)
    (hrtc : Relation.ReflTransGen (smallDeclStepReln env)
      (st, devb, dcs) dst) :
    ∃ io : List HolIoEvent,
      dst.1.ffi.ioEvents = st.ffi.ioEvents ++ io := by
  obtain ⟨n, hn⟩ :=
    (holDeclStepRelnEqStepNCml env (st, devb, dcs) dst).mp hrtc
  have hmono := holIoEventsMonoStepNCml env n (st, devb, dcs) dst hn
  obtain ⟨io, hio⟩ := list_eq_append_of_prefix hmono.1
  exact ⟨io, hio⟩

/-- HOL `small_eval_decs_trace_prefix_termination`
    (`itree_semanticsEquivScript.sml:1676-1699`).
    Longer than 2x HOL's 23-line proof because the forward small-step
    Dlocal simulation and context-weakening helpers are spelled out directly
    (the unported bigSmallEquiv route is avoided). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "small_eval_decs_trace_prefix_termination" 1676]
theorem holSmallEvalDecsTracePrefixTermination {α : Type}
    (env : SemEnv Value) (st : State α) (ds : List Dec)
    (st' : State α) (e : SemEnv Value) (v : Value)
    (h : SmallEvalDecs env st ds (st', .val e) ∨
      SmallEvalDecs env st ds (st', .err (.raise v))) :
    ∃ (n : Nat) (io : List HolIoEvent),
      tracePrefix n (itreeFfi st) (holItreeOf st env ds) =
        (io, some ItreeResult.termination) ∧
      st'.ffi.ioEvents = st.ffi.ioEvents ++ io := by
  have hdrel : dstateRel (holDstateOf st) st :=
    (holDstateRelDstateOf (holDstateOf st) st).mpr rfl
  have hdevrel : DevalRel (.decl (.dlocal [] ds)) (.decl (.dlocal [] ds)) :=
    DevalRel.decl _
  rcases h with hval | herr
  · have hsmall := smallEvalDecs_to_smallEvalDec_Dlocal env st st' ds
      (.val e) hval
    have hrtc : Relation.ReflTransGen (smallDeclStepReln env)
        (st, .decl (.dlocal [] ds), []) (st', .env e, []) := hsmall
    obtain ⟨io, hio⟩ := smallEvalDec_rtc_io_prefix env st
      (.decl (.dlocal [] ds)) [] (st', .env e, []) hrtc
    have hsm : smallDeclStep env (st', .env e, []) = .ddone := by
      simp [smallDeclStep, smallDeclContinue]
    have hrtc' : Relation.ReflTransGen (smallDeclStepReln env)
        ({ st with
          ffi := HolFfiState.mk st.ffi.oracle st.ffi.ffiState st.ffi.ioEvents },
          (.decl (.dlocal [] ds) : DeclEval), []) (st', .env e, []) := by
      simpa [state_ffi_mk_self] using hrtc
    have hiff := holTracePrefixDecTermination (holDstateOf st) st
      (.decl (.dlocal [] ds)) (.decl (.dlocal [] ds)) st.ffi.oracle
      st.ffi.ffiState env [] io ⟨hdrel, hdevrel⟩
    obtain ⟨n, hn⟩ := hiff.mpr ⟨(st', .env e, []), st'.ffi,
      hrtc', rfl, hio, Or.inl hsm⟩
    exact ⟨n, io, by simpa [holItreeOf, itreeFfi] using hn, hio⟩
  · have hsmall := smallEvalDecs_to_smallEvalDec_Dlocal env st st' ds
      (.err (.raise v)) herr
    rcases hsmall with ⟨dev', dcs', hrtc, hstep⟩
    obtain ⟨io, hio⟩ := smallEvalDec_rtc_io_prefix env st
      (.decl (.dlocal [] ds)) [] (st', dev', dcs') hrtc
    have hrtc' : Relation.ReflTransGen (smallDeclStepReln env)
        ({ st with
          ffi := HolFfiState.mk st.ffi.oracle st.ffi.ffiState st.ffi.ioEvents },
          (.decl (.dlocal [] ds) : DeclEval), []) (st', dev', dcs') := by
      simpa [state_ffi_mk_self] using hrtc
    have hiff := holTracePrefixDecTermination (holDstateOf st) st
      (.decl (.dlocal [] ds)) (.decl (.dlocal [] ds)) st.ffi.oracle
      st.ffi.ffiState env [] io ⟨hdrel, hdevrel⟩
    obtain ⟨n, hn⟩ := hiff.mpr ⟨(st', dev', dcs'), st'.ffi,
      hrtc', rfl, hio, Or.inr ⟨v, hstep⟩⟩
    exact ⟨n, io, by simpa [holItreeOf, itreeFfi] using hn, hio⟩

/-- HOL `small_eval_decs_trace_prefix_type_error`
    (`itree_semanticsEquivScript.sml:1729-1751`).
    Longer than 2x HOL's 22-line proof because the forward small-step
    Dlocal simulation and context-weakening helpers are spelled out directly
    (the unported bigSmallEquiv route is avoided). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "small_eval_decs_trace_prefix_type_error" 1729]
theorem holSmallEvalDecsTracePrefixTypeError {α : Type}
    (env : SemEnv Value) (st : State α) (ds : List Dec)
    (st' : State α)
    (h : SmallEvalDecs env st ds (st', .err (.abort .typeError))) :
    ∃ (n : Nat) (io : List HolIoEvent),
      tracePrefix n (itreeFfi st) (holItreeOf st env ds) =
        (io, some ItreeResult.error) ∧
      st'.ffi.ioEvents = st.ffi.ioEvents ++ io := by
  have hdrel : dstateRel (holDstateOf st) st :=
    (holDstateRelDstateOf (holDstateOf st) st).mpr rfl
  have hdevrel : DevalRel (.decl (.dlocal [] ds)) (.decl (.dlocal [] ds)) :=
    DevalRel.decl _
  have hsmall := smallEvalDecs_to_smallEvalDec_Dlocal env st st' ds
    (.err (.abort .typeError)) h
  rcases hsmall with ⟨dev', dcs', hrtc, hstep⟩
  obtain ⟨io, hio⟩ := smallEvalDec_rtc_io_prefix env st
    (.decl (.dlocal [] ds)) [] (st', dev', dcs') hrtc
  have hrtc' : Relation.ReflTransGen (smallDeclStepReln env)
      ({ st with
        ffi := HolFfiState.mk st.ffi.oracle st.ffi.ffiState st.ffi.ioEvents },
        (.decl (.dlocal [] ds) : DeclEval), []) (st', dev', dcs') := by
    simpa [state_ffi_mk_self] using hrtc
  have hiff := holTracePrefixDecError (holDstateOf st) st
    (.decl (.dlocal [] ds)) (.decl (.dlocal [] ds)) st.ffi.oracle
    st.ffi.ffiState env [] io ⟨hdrel, hdevrel⟩
  obtain ⟨n, hn⟩ := hiff.mpr ⟨(st', dev', dcs'), st'.ffi,
    hrtc', rfl, hio, hstep⟩
  exact ⟨n, io, by simpa [holItreeOf, itreeFfi] using hn, hio⟩

/-- HOL `small_eval_decs_trace_prefix_ffi_error`
    (`itree_semanticsEquivScript.sml:1773-1797`).
    Longer than 2x HOL's 24-line proof because the forward small-step
    Dlocal simulation and context-weakening helpers are spelled out directly
    (the unported bigSmallEquiv route is avoided). -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "small_eval_decs_trace_prefix_ffi_error" 1773]
theorem holSmallEvalDecsTracePrefixFfiError {α : Type}
    (env : SemEnv Value) (st : State α) (ds : List Dec)
    (st' : State α) (s : HolFfiName) (conf ws : List (BitVec 8))
    (outcome : HolFfiOutcome)
    (h : SmallEvalDecs env st ds
      (st', .err (.abort (.ffiError (HolFinalEvent.mk s conf ws outcome))))) :
    ∃ (n : Nat) (io : List HolIoEvent),
      tracePrefix n (itreeFfi st) (holItreeOf st env ds) =
        (io, some (ItreeResult.finalFFI (s, conf, ws) outcome)) ∧
      st'.ffi.ioEvents = st.ffi.ioEvents ++ io := by
  have hdrel : dstateRel (holDstateOf st) st :=
    (holDstateRelDstateOf (holDstateOf st) st).mpr rfl
  have hdevrel : DevalRel (.decl (.dlocal [] ds)) (.decl (.dlocal [] ds)) :=
    DevalRel.decl _
  have hsmall := smallEvalDecs_to_smallEvalDec_Dlocal env st st' ds
    (.err (.abort (.ffiError (HolFinalEvent.mk s conf ws outcome)))) h
  rcases hsmall with ⟨dev', dcs', hrtc, hstep⟩
  obtain ⟨io, hio⟩ := smallEvalDec_rtc_io_prefix env st
    (.decl (.dlocal [] ds)) [] (st', dev', dcs') hrtc
  have hrtc' : Relation.ReflTransGen (smallDeclStepReln env)
      ({ st with
        ffi := HolFfiState.mk st.ffi.oracle st.ffi.ffiState st.ffi.ioEvents },
        (.decl (.dlocal [] ds) : DeclEval), []) (st', dev', dcs') := by
    simpa [state_ffi_mk_self] using hrtc
  have hiff := holTracePrefixDecFinalFFI (holDstateOf st) st
    (.decl (.dlocal [] ds)) (.decl (.dlocal [] ds)) st.ffi.oracle
    st.ffi.ffiState env [] io s conf ws outcome ⟨hdrel, hdevrel⟩
  obtain ⟨n, hn⟩ := hiff.mpr ⟨(st', dev', dcs'), st'.ffi,
    hrtc', rfl, hio, hstep⟩
  exact ⟨n, io, by simpa [holItreeOf, itreeFfi] using hn, hio⟩

private theorem stepNCml_suffix_projection {α : Type}
    (benv : SemEnv Value) (extra : DeclCtxt) :
    ∀ (n : Nat) (st : State α) (dev : DeclEval) (c : DeclCtxt)
      (B : SmallDeclState α),
      stepNCml benv n (.dstep (st, dev, c ++ extra)) = .dstep B →
      (∃ cB : DeclCtxt,
        stepNCml (collapseEnv benv extra) n (.dstep (st, dev, c)) =
          .dstep (B.1, B.2.1, cB) ∧
        B.2.2 = cB ++ extra) ∨
      ∃ (m : Nat) (st1 : State α) (env1 : SemEnv Value),
        m + 1 ≤ n ∧
        stepNCml (collapseEnv benv extra) m (.dstep (st, dev, c)) =
          .dstep (st1, .env env1, []) ∧
        stepNCml benv m (.dstep (st, dev, c ++ extra)) =
          .dstep (st1, .env env1, extra) ∧
        stepNCml benv (n - m) (.dstep (st1, .env env1, extra)) = .dstep B := by
  intro n
  induction n with
  | zero =>
      intro st dev c B h
      simp only [stepNCml] at h
      cases h
      refine Or.inl ⟨c, ?_, rfl⟩
      simp [stepNCml]
  | succ n ih =>
      intro st dev c B h
      by_cases hbound : c = [] ∧ ∃ e, dev = .env e
      · rcases hbound with ⟨rfl, ⟨env0, rfl⟩⟩
        refine Or.inr ⟨0, st, env0, ?_, ?_, ?_, ?_⟩
        · omega
        · simp [stepNCml]
        · simp [stepNCml]
        · simpa using h
      · have hnb : ¬ (c = [] ∧ ∃ e, dev = .env e) := hbound
        have hsucc : stepNCml benv (n + 1) (.dstep (st, dev, c ++ extra)) =
            stepNCml benv n
              (smallDeclStep benv (st, dev, c ++ extra)) := rfl
        rw [hsucc] at h
        cases hs : smallDeclStep benv (st, dev, c ++ extra) with
        | dstep s1 =>
            rw [hs] at h
            have hw := smallDeclStep_ctxtWeaken benv extra st dev c hnb
            rw [hs] at hw
            cases hsbase : smallDeclStep (collapseEnv benv extra)
                (st, dev, c) with
            | dstep s0 =>
                rw [hsbase] at hw
                simp only [appendCtxtResult] at hw
                cases hw
                rcases s0 with ⟨stp, devp, cp⟩
                rcases ih stp devp cp B h with
                  ⟨cB, hproj, hsuf⟩ | ⟨m, st2, env2, hmle, hprojM, hactM, hrem⟩
                · refine Or.inl ⟨cB, ?_, hsuf⟩
                  rw [show stepNCml (collapseEnv benv extra) (n + 1)
                      (.dstep (st, dev, c)) =
                    stepNCml (collapseEnv benv extra) n
                      (smallDeclStep (collapseEnv benv extra)
                        (st, dev, c)) from rfl]
                  rw [hsbase]
                  exact hproj
                · refine Or.inr ⟨m + 1, st2, env2, ?_, ?_, ?_, ?_⟩
                  · omega
                  · rw [show stepNCml (collapseEnv benv extra) (m + 1)
                        (.dstep (st, dev, c)) =
                      stepNCml (collapseEnv benv extra) m
                        (smallDeclStep (collapseEnv benv extra)
                          (st, dev, c)) from rfl]
                    rw [hsbase]
                    exact hprojM
                  · rw [show stepNCml benv (m + 1)
                        (.dstep (st, dev, c ++ extra)) =
                      stepNCml benv m
                        (smallDeclStep benv
                          (st, dev, c ++ extra)) from rfl]
                    rw [hs]
                    exact hactM
                  · have hsub : n + 1 - (m + 1) = n - m := by omega
                    rw [hsub]
                    exact hrem
            | dabort err =>
                rw [hsbase] at hw
                simp [appendCtxtResult] at hw
            | ddone =>
                rw [hsbase] at hw
                simp [appendCtxtResult] at hw
            | draise v =>
                rw [hsbase] at hw
                simp [appendCtxtResult] at hw
        | dabort err =>
            rw [hs] at h
            rw [holStepNSame.2.2.2.2.2.1 benv n err] at h
            cases h
        | ddone =>
            rw [hs] at h
            rw [holStepNSame.2.2.2.2.1 benv n] at h
            cases h
        | draise v =>
            rw [hs] at h
            rw [holStepNSame.2.2.2.2.2.2 benv n v] at h
            cases h

private theorem stepNCml_env_nil_eq {α : Type} (env : SemEnv Value)
    (st : State α) (e : SemEnv Value) (k : Nat) :
    stepNCml env k (.dstep (st, .env e, [])) =
      if k = 0 then .dstep (st, .env e, []) else .ddone := by
  cases k with
  | zero => simp [stepNCml]
  | succ k =>
      have hs : smallDeclStep env (st, .env e, []) = .ddone := by
        simp [smallDeclStep, smallDeclContinue]
      rw [show stepNCml env (k + 1) (.dstep (st, .env e, [])) =
          stepNCml env k (smallDeclStep env (st, .env e, [])) from rfl, hs]
      have hd : stepNCml env k (.ddone : DeclStepResult α) = .ddone :=
        holStepNSame.2.2.2.2.1 env k
      rw [hd]
      simp

private theorem stepNCml_env_nil_eq_dstep {α : Type} (env : SemEnv Value)
    (st st' : State α) (e e' : SemEnv Value) (k : Nat)
    (h : stepNCml env k (.dstep (st, .env e, [])) =
      .dstep (st', .env e', [])) :
    k = 0 ∧ st' = st ∧ e' = e := by
  rw [stepNCml_env_nil_eq] at h
  cases k with
  | zero =>
      simp only [ite_true] at h
      cases h
      exact ⟨rfl, rfl, rfl⟩
  | succ k' =>
      simp only [ite_eq_right (Nat.succ_ne_zero k')] at h
      cases h

private theorem smallEvalDec_cdlocalG_val_to_smallEvalDecs {α : Type} :
    ∀ (ds : List Dec) (benv genv : SemEnv Value)
      (st st' : State α) (d : Dec) (e : SemEnv Value),
      smallEvalDec benv (st, .decl d, [.cdlocalG emptyDecEnv genv ds])
        (st', .val e) →
      ∃ resBase : Result (SemEnv Value) Value,
        SmallEvalDecs (extendDecEnv genv benv) st (d :: ds) (st', resBase) ∧
        mapEnvResult genv resBase = .val e := by
  intro ds
  induction ds with
  | nil =>
      intro benv genv st st' d e h
      let extra : DeclCtxt := [.cdlocalG emptyDecEnv genv []]
      have hbase : collapseEnv benv extra = extendDecEnv genv benv := by
        simp [extra, collapseEnv, extendDecEnv_empty_right]
      have hrtc : Relation.ReflTransGen (smallDeclStepReln benv)
          (st, .decl d, extra) (st', .env e, []) := h
      obtain ⟨n, hn⟩ := (holDeclStepRelnEqStepNCml benv _ _).mp hrtc
      rcases stepNCml_suffix_projection benv extra n st (.decl d) []
          (st', .env e, []) hn with
        ⟨cB, _hproj, hsuf⟩ | ⟨m, st1, env1, hmle, hprojM, _hactM, hrem⟩
      · exfalso
        have hlen := congrArg List.length hsuf
        simp [extra] at hlen
      · rw [hbase] at hprojM
        have hd : smallEvalDec (extendDecEnv genv benv) (st, .decl d, [])
            (st1, .val env1) := by
          exact (holDeclStepRelnEqStepNCml _ _ _).mpr ⟨m, hprojM⟩
        have hkpos : 1 ≤ n - m := by omega
        cases hk : n - m with
        | zero => omega
        | succ k' =>
            let env2 : SemEnv Value := extendDecEnv env1 genv
            have hsbound : smallDeclStep benv
                (st1, .env env1, [.cdlocalG emptyDecEnv genv []]) =
                .dstep (st1, .env env2, []) := by
              simp [smallDeclStep, smallDeclContinue, env2]
            have hrem' : stepNCml benv (k' + 1)
                (.dstep (st1, .env env1, [.cdlocalG emptyDecEnv genv []])) =
                .dstep (st', .env e, []) := by
              simpa [hk] using hrem
            rw [show stepNCml benv (k' + 1)
                  (.dstep (st1, .env env1,
                    [.cdlocalG emptyDecEnv genv []])) =
                stepNCml benv k'
                  (smallDeclStep benv
                    (st1, .env env1, [.cdlocalG emptyDecEnv genv []]))
                from rfl, hsbound] at hrem'
            obtain ⟨hk'zero, hstEq, heEq⟩ :=
              stepNCml_env_nil_eq_dstep benv st1 st' env2 e k' hrem'
            subst k'
            rw [hstEq, heEq]
            have hnil : SmallEvalDecs
                (extendDecEnv env1 (extendDecEnv genv benv))
                st1 [] (st1, .val emptyDecEnv) :=
              SmallEvalDecs.nil _ st1
            have hcomb : combineDecResult env1
                (.val emptyDecEnv : Result (SemEnv Value) Value) = .val env1 := by
              rw [show combineDecResult env1
                  (.val emptyDecEnv : Result (SemEnv Value) Value) =
                  .val (extendDecEnv emptyDecEnv env1) from rfl,
                extendDecEnv_empty_left]
            refine ⟨.val env1, ?_, ?_⟩
            · rw [← hcomb]
              exact SmallEvalDecs.consVal hd hnil
            · simp [mapEnvResult, env2]
  | cons d1 ds' ih =>
      intro benv genv st st' d e h
      let extra : DeclCtxt := [.cdlocalG emptyDecEnv genv (d1 :: ds')]
      have hbase : collapseEnv benv extra = extendDecEnv genv benv := by
        simp [extra, collapseEnv, extendDecEnv_empty_right]
      have hrtc : Relation.ReflTransGen (smallDeclStepReln benv)
          (st, .decl d, extra) (st', .env e, []) := h
      obtain ⟨n, hn⟩ := (holDeclStepRelnEqStepNCml benv _ _).mp hrtc
      rcases stepNCml_suffix_projection benv extra n st (.decl d) []
          (st', .env e, []) hn with
        ⟨cB, _hproj, hsuf⟩ | ⟨m, st1, env1, hmle, hprojM, _hactM, hrem⟩
      · exfalso
        have hlen := congrArg List.length hsuf
        simp [extra] at hlen
      · rw [hbase] at hprojM
        have hd : smallEvalDec (extendDecEnv genv benv) (st, .decl d, [])
            (st1, .val env1) := by
          exact (holDeclStepRelnEqStepNCml _ _ _).mpr ⟨m, hprojM⟩
        have hkpos : 1 ≤ n - m := by omega
        cases hk : n - m with
        | zero => omega
        | succ k' =>
            let genv' : SemEnv Value := extendDecEnv env1 genv
            have hsbound : smallDeclStep benv
                (st1, .env env1,
                  [.cdlocalG emptyDecEnv genv (d1 :: ds')]) =
                .dstep (st1, .decl d1,
                  [.cdlocalG emptyDecEnv genv' ds']) := by
              simp [smallDeclStep, smallDeclContinue, genv']
            have hrem' : stepNCml benv (k' + 1)
                (.dstep (st1, .env env1,
                  [.cdlocalG emptyDecEnv genv (d1 :: ds')])) =
                .dstep (st', .env e, []) := by
              simpa [hk] using hrem
            rw [show stepNCml benv (k' + 1)
                  (.dstep (st1, .env env1,
                    [.cdlocalG emptyDecEnv genv (d1 :: ds')])) =
                stepNCml benv k'
                  (smallDeclStep benv
                    (st1, .env env1,
                      [.cdlocalG emptyDecEnv genv (d1 :: ds')]))
                from rfl, hsbound] at hrem'
            have htailSmall : smallEvalDec benv
                (st1, .decl d1, [.cdlocalG emptyDecEnv genv' ds'])
                (st', .val e) := by
              exact (holDeclStepRelnEqStepNCml _ _ _).mpr ⟨k', hrem'⟩
            obtain ⟨resBaseTail, htailEval, hmapTail⟩ :=
              ih benv genv' st1 st' d1 e htailSmall
            have htailEval' : SmallEvalDecs
                (extendDecEnv env1 (extendDecEnv genv benv))
                st1 (d1 :: ds') (st', resBaseTail) := by
              have htailEval2 := htailEval
              dsimp only [genv'] at htailEval2
              rw [← extendDecEnv_assoc_private env1 genv benv] at htailEval2
              exact htailEval2
            refine ⟨combineDecResult env1 resBaseTail, ?_, ?_⟩
            · exact SmallEvalDecs.consVal hd htailEval'
            · rw [mapEnvResult_combine]
              simpa [genv'] using hmapTail

private theorem appendCtxtResult_eq_draise_iff {α : Type} (extra : DeclCtxt)
    (r : DeclStepResult α) (v : Value) :
    appendCtxtResult extra r = .draise v ↔ r = .draise v := by
  cases r with
  | dstep s => simp [appendCtxtResult]
  | dabort a => simp [appendCtxtResult]
  | ddone => simp [appendCtxtResult]
  | draise w => simp [appendCtxtResult]

private theorem appendCtxtResult_eq_dabort_iff {α : Type} (extra : DeclCtxt)
    (r : DeclStepResult α) (a : Abort) :
    appendCtxtResult extra r = .dabort a ↔ r = .dabort a := by
  cases r with
  | dstep s => simp [appendCtxtResult]
  | dabort b => simp [appendCtxtResult]
  | ddone => simp [appendCtxtResult]
  | draise w => simp [appendCtxtResult]

private theorem smallEvalDec_cdlocalG_err_to_smallEvalDecs {α : Type} :
    ∀ (ds : List Dec) (benv genv : SemEnv Value)
      (st st' : State α) (d : Dec) (err : ErrorResult Value),
      smallEvalDec benv (st, .decl d, [.cdlocalG emptyDecEnv genv ds])
        (st', .err err) →
      SmallEvalDecs (extendDecEnv genv benv) st (d :: ds) (st', .err err) := by
  intro ds
  induction ds with
  | nil =>
      intro benv genv st st' d err h
      let extra : DeclCtxt := [.cdlocalG emptyDecEnv genv []]
      have hbase : collapseEnv benv extra = extendDecEnv genv benv := by
        simp [extra, collapseEnv, extendDecEnv_empty_right]
      cases err with
      | «raise» v =>
          rcases h with ⟨dev', dcs', hrtc, hstep⟩
          obtain ⟨n, hn⟩ :=
            (holDeclStepRelnEqStepNCml benv _ _).mp hrtc
          rcases stepNCml_suffix_projection benv extra n st (.decl d) []
              (st', dev', dcs') hn with
            ⟨cB, hproj, hsuf⟩ |
              ⟨m, st1, env1, hmle, hprojM, _hactM, hrem⟩
          · have hstep' : smallDeclStep benv (st', dev', cB ++ extra) =
                .draise v := by
              rw [← hsuf]
              exact hstep
            by_cases hnb : cB = [] ∧ ∃ e, dev' = .env e
            · rcases hnb with ⟨rfl, ⟨e, rfl⟩⟩
              simp [smallDeclStep, smallDeclContinue, extra] at hstep'
            · have hw := smallDeclStep_ctxtWeaken benv extra st' dev' cB hnb
              rw [hstep'] at hw
              have hbaseStep : smallDeclStep (collapseEnv benv extra)
                  (st', dev', cB) = .draise v :=
                (appendCtxtResult_eq_draise_iff extra _ v).mp hw.symm
              rw [hbase] at hbaseStep
              rw [hbase] at hproj
              have hbaseRtc : Relation.ReflTransGen
                  (smallDeclStepReln (extendDecEnv genv benv))
                  (st, .decl d, []) (st', dev', cB) :=
                (holDeclStepRelnEqStepNCml _ _ _).mpr ⟨n, hproj⟩
              exact SmallEvalDecs.consErr ⟨dev', cB, hbaseRtc, hbaseStep⟩
          · rw [hbase] at hprojM
            have hd : smallEvalDec (extendDecEnv genv benv)
                (st, .decl d, []) (st1, .val env1) :=
              (holDeclStepRelnEqStepNCml _ _ _).mpr ⟨m, hprojM⟩
            have hkpos : 1 ≤ n - m := by omega
            cases hk : n - m with
            | zero => omega
            | succ k' =>
                have hrem' : stepNCml benv (k' + 1)
                    (.dstep (st1, .env env1, extra)) =
                    .dstep (st', dev', dcs') := by
                  simpa [hk] using hrem
                rw [show stepNCml benv (k' + 1)
                      (.dstep (st1, .env env1, extra)) =
                    stepNCml benv k'
                      (smallDeclStep benv (st1, .env env1, extra))
                    from rfl] at hrem'
                have hs : smallDeclStep benv
                    (st1, .env env1, [.cdlocalG emptyDecEnv genv []]) =
                    .dstep (st1, .env (extendDecEnv env1 genv), []) := by
                  simp [smallDeclStep, smallDeclContinue]
                rw [hs] at hrem'
                rw [stepNCml_env_nil_eq] at hrem'
                cases k' with
                | zero =>
                    simp only [ite_true] at hrem'
                    cases hrem'
                    simp [smallDeclStep, smallDeclContinue] at hstep
                | succ k'' =>
                    simp only [ite_eq_right (Nat.succ_ne_zero k'')] at hrem'
                    cases hrem'
      | abort a =>
          rcases h with ⟨dev', dcs', hrtc, hstep⟩
          obtain ⟨n, hn⟩ :=
            (holDeclStepRelnEqStepNCml benv _ _).mp hrtc
          rcases stepNCml_suffix_projection benv extra n st (.decl d) []
              (st', dev', dcs') hn with
            ⟨cB, hproj, hsuf⟩ |
              ⟨m, st1, env1, hmle, hprojM, _hactM, hrem⟩
          · have hstep' : smallDeclStep benv (st', dev', cB ++ extra) =
                .dabort a := by
              rw [← hsuf]
              exact hstep
            by_cases hnb : cB = [] ∧ ∃ e, dev' = .env e
            · rcases hnb with ⟨rfl, ⟨e, rfl⟩⟩
              simp [smallDeclStep, smallDeclContinue, extra] at hstep'
            · have hw := smallDeclStep_ctxtWeaken benv extra st' dev' cB hnb
              rw [hstep'] at hw
              have hbaseStep : smallDeclStep (collapseEnv benv extra)
                  (st', dev', cB) = .dabort a :=
                (appendCtxtResult_eq_dabort_iff extra _ a).mp hw.symm
              rw [hbase] at hbaseStep
              rw [hbase] at hproj
              have hbaseRtc : Relation.ReflTransGen
                  (smallDeclStepReln (extendDecEnv genv benv))
                  (st, .decl d, []) (st', dev', cB) :=
                (holDeclStepRelnEqStepNCml _ _ _).mpr ⟨n, hproj⟩
              exact SmallEvalDecs.consErr ⟨dev', cB, hbaseRtc, hbaseStep⟩
          · rw [hbase] at hprojM
            have hd : smallEvalDec (extendDecEnv genv benv)
                (st, .decl d, []) (st1, .val env1) :=
              (holDeclStepRelnEqStepNCml _ _ _).mpr ⟨m, hprojM⟩
            have hkpos : 1 ≤ n - m := by omega
            cases hk : n - m with
            | zero => omega
            | succ k' =>
                have hrem' : stepNCml benv (k' + 1)
                    (.dstep (st1, .env env1, extra)) =
                    .dstep (st', dev', dcs') := by
                  simpa [hk] using hrem
                rw [show stepNCml benv (k' + 1)
                      (.dstep (st1, .env env1, extra)) =
                    stepNCml benv k'
                      (smallDeclStep benv (st1, .env env1, extra))
                    from rfl] at hrem'
                have hs : smallDeclStep benv
                    (st1, .env env1, [.cdlocalG emptyDecEnv genv []]) =
                    .dstep (st1, .env (extendDecEnv env1 genv), []) := by
                  simp [smallDeclStep, smallDeclContinue]
                rw [hs] at hrem'
                rw [stepNCml_env_nil_eq] at hrem'
                cases k' with
                | zero =>
                    simp only [ite_true] at hrem'
                    cases hrem'
                    simp [smallDeclStep, smallDeclContinue] at hstep
                | succ k'' =>
                    simp only [ite_eq_right (Nat.succ_ne_zero k'')] at hrem'
                    cases hrem'
  | cons d1 ds' ih =>
      intro benv genv st st' d err h
      let extra : DeclCtxt := [.cdlocalG emptyDecEnv genv (d1 :: ds')]
      have hbase : collapseEnv benv extra = extendDecEnv genv benv := by
        simp [extra, collapseEnv, extendDecEnv_empty_right]
      cases err with
      | «raise» v =>
          rcases h with ⟨dev', dcs', hrtc, hstep⟩
          obtain ⟨n, hn⟩ :=
            (holDeclStepRelnEqStepNCml benv _ _).mp hrtc
          rcases stepNCml_suffix_projection benv extra n st (.decl d) []
              (st', dev', dcs') hn with
            ⟨cB, hproj, hsuf⟩ |
              ⟨m, st1, env1, hmle, hprojM, _hactM, hrem⟩
          · have hstep' : smallDeclStep benv (st', dev', cB ++ extra) =
                .draise v := by
              rw [← hsuf]
              exact hstep
            by_cases hnb : cB = [] ∧ ∃ e, dev' = .env e
            · rcases hnb with ⟨rfl, ⟨e, rfl⟩⟩
              simp [smallDeclStep, smallDeclContinue, extra] at hstep'
            · have hw := smallDeclStep_ctxtWeaken benv extra st' dev' cB hnb
              rw [hstep'] at hw
              have hbaseStep : smallDeclStep (collapseEnv benv extra)
                  (st', dev', cB) = .draise v :=
                (appendCtxtResult_eq_draise_iff extra _ v).mp hw.symm
              rw [hbase] at hbaseStep
              rw [hbase] at hproj
              have hbaseRtc : Relation.ReflTransGen
                  (smallDeclStepReln (extendDecEnv genv benv))
                  (st, .decl d, []) (st', dev', cB) :=
                (holDeclStepRelnEqStepNCml _ _ _).mpr ⟨n, hproj⟩
              exact SmallEvalDecs.consErr ⟨dev', cB, hbaseRtc, hbaseStep⟩
          · rw [hbase] at hprojM
            have hd : smallEvalDec (extendDecEnv genv benv)
                (st, .decl d, []) (st1, .val env1) :=
              (holDeclStepRelnEqStepNCml _ _ _).mpr ⟨m, hprojM⟩
            have hkpos : 1 ≤ n - m := by omega
            cases hk : n - m with
            | zero => omega
            | succ k' =>
                have hrem' : stepNCml benv (k' + 1)
                    (.dstep (st1, .env env1, extra)) =
                    .dstep (st', dev', dcs') := by
                  simpa [hk] using hrem
                rw [show stepNCml benv (k' + 1)
                      (.dstep (st1, .env env1, extra)) =
                    stepNCml benv k'
                      (smallDeclStep benv (st1, .env env1, extra))
                    from rfl] at hrem'
                let genv' : SemEnv Value := extendDecEnv env1 genv
                have hs : smallDeclStep benv
                    (st1, .env env1,
                      [.cdlocalG emptyDecEnv genv (d1 :: ds')]) =
                    .dstep (st1, .decl d1,
                      [.cdlocalG emptyDecEnv genv' ds']) := by
                  simp [smallDeclStep, smallDeclContinue, genv']
                rw [hs] at hrem'
                have htailRtc : Relation.ReflTransGen
                    (smallDeclStepReln benv)
                    (st1, .decl d1, [.cdlocalG emptyDecEnv genv' ds'])
                    (st', dev', dcs') :=
                  (holDeclStepRelnEqStepNCml _ _ _).mpr ⟨k', hrem'⟩
                have htailEval : smallEvalDec benv
                    (st1, .decl d1, [.cdlocalG emptyDecEnv genv' ds'])
                    (st', .err (.raise v)) :=
                  ⟨dev', dcs', htailRtc, hstep⟩
                have htail := ih benv genv' st1 st' d1 (.raise v) htailEval
                have htail' : SmallEvalDecs
                    (extendDecEnv env1 (extendDecEnv genv benv))
                    st1 (d1 :: ds') (st', .err (.raise v)) := by
                  have h2 := htail
                  dsimp only [genv'] at h2
                  rw [← extendDecEnv_assoc_private env1 genv benv] at h2
                  exact h2
                exact SmallEvalDecs.consVal hd htail'
      | abort a =>
          rcases h with ⟨dev', dcs', hrtc, hstep⟩
          obtain ⟨n, hn⟩ :=
            (holDeclStepRelnEqStepNCml benv _ _).mp hrtc
          rcases stepNCml_suffix_projection benv extra n st (.decl d) []
              (st', dev', dcs') hn with
            ⟨cB, hproj, hsuf⟩ |
              ⟨m, st1, env1, hmle, hprojM, _hactM, hrem⟩
          · have hstep' : smallDeclStep benv (st', dev', cB ++ extra) =
                .dabort a := by
              rw [← hsuf]
              exact hstep
            by_cases hnb : cB = [] ∧ ∃ e, dev' = .env e
            · rcases hnb with ⟨rfl, ⟨e, rfl⟩⟩
              simp [smallDeclStep, smallDeclContinue, extra] at hstep'
            · have hw := smallDeclStep_ctxtWeaken benv extra st' dev' cB hnb
              rw [hstep'] at hw
              have hbaseStep : smallDeclStep (collapseEnv benv extra)
                  (st', dev', cB) = .dabort a :=
                (appendCtxtResult_eq_dabort_iff extra _ a).mp hw.symm
              rw [hbase] at hbaseStep
              rw [hbase] at hproj
              have hbaseRtc : Relation.ReflTransGen
                  (smallDeclStepReln (extendDecEnv genv benv))
                  (st, .decl d, []) (st', dev', cB) :=
                (holDeclStepRelnEqStepNCml _ _ _).mpr ⟨n, hproj⟩
              exact SmallEvalDecs.consErr ⟨dev', cB, hbaseRtc, hbaseStep⟩
          · rw [hbase] at hprojM
            have hd : smallEvalDec (extendDecEnv genv benv)
                (st, .decl d, []) (st1, .val env1) :=
              (holDeclStepRelnEqStepNCml _ _ _).mpr ⟨m, hprojM⟩
            have hkpos : 1 ≤ n - m := by omega
            cases hk : n - m with
            | zero => omega
            | succ k' =>
                have hrem' : stepNCml benv (k' + 1)
                    (.dstep (st1, .env env1, extra)) =
                    .dstep (st', dev', dcs') := by
                  simpa [hk] using hrem
                rw [show stepNCml benv (k' + 1)
                      (.dstep (st1, .env env1, extra)) =
                    stepNCml benv k'
                      (smallDeclStep benv (st1, .env env1, extra))
                    from rfl] at hrem'
                let genv' : SemEnv Value := extendDecEnv env1 genv
                have hs : smallDeclStep benv
                    (st1, .env env1,
                      [.cdlocalG emptyDecEnv genv (d1 :: ds')]) =
                    .dstep (st1, .decl d1,
                      [.cdlocalG emptyDecEnv genv' ds']) := by
                  simp [smallDeclStep, smallDeclContinue, genv']
                rw [hs] at hrem'
                have htailRtc : Relation.ReflTransGen
                    (smallDeclStepReln benv)
                    (st1, .decl d1, [.cdlocalG emptyDecEnv genv' ds'])
                    (st', dev', dcs') :=
                  (holDeclStepRelnEqStepNCml _ _ _).mpr ⟨k', hrem'⟩
                have htailEval : smallEvalDec benv
                    (st1, .decl d1, [.cdlocalG emptyDecEnv genv' ds'])
                    (st', .err (.abort a)) :=
                  ⟨dev', dcs', htailRtc, hstep⟩
                have htail := ih benv genv' st1 st' d1 (.abort a) htailEval
                have htail' : SmallEvalDecs
                    (extendDecEnv env1 (extendDecEnv genv benv))
                    st1 (d1 :: ds') (st', .err (.abort a)) := by
                  have h2 := htail
                  dsimp only [genv'] at h2
                  rw [← extendDecEnv_assoc_private env1 genv benv] at h2
                  exact h2
                exact SmallEvalDecs.consVal hd htail'

private theorem smallEvalDec_cdlocalG_to_smallEvalDecs {α : Type} :
    ∀ (ds : List Dec) (benv genv : SemEnv Value)
      (st : State α) (d : Dec)
      (res : State α × Result (SemEnv Value) Value),
      smallEvalDec benv (st, .decl d, [.cdlocalG emptyDecEnv genv ds]) res →
      ∃ resBase : Result (SemEnv Value) Value,
        SmallEvalDecs (extendDecEnv genv benv) st (d :: ds) (res.1, resBase) ∧
        mapEnvResult genv resBase = res.2 := by
  intro ds benv genv st d res h
  rcases res with ⟨stR, resR⟩
  cases resR with
  | val e =>
      obtain ⟨resBase, hse, hmap⟩ :=
        smallEvalDec_cdlocalG_val_to_smallEvalDecs ds benv genv st stR d e h
      exact ⟨resBase, hse, hmap⟩
  | err err =>
      cases err with
      | «raise» v =>
          exact ⟨.err (.raise v),
            smallEvalDec_cdlocalG_err_to_smallEvalDecs ds benv genv st stR d
              (.raise v) h,
            rfl⟩
      | abort a =>
          exact ⟨.err (.abort a),
            smallEvalDec_cdlocalG_err_to_smallEvalDecs ds benv genv st stR d
              (.abort a) h,
            rfl⟩

private theorem reflTransGen_tail_of_deterministic_step {α : Type}
    {R : α → α → Prop} (a a1 : α)
    (hdet : ∀ c, R a c → c = a1)
    {b : α} (h : Relation.ReflTransGen R a b) :
    b = a ∨ Relation.ReflTransGen R a1 b := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail middle last hsteps hstep ih =>
      rcases ih with hm | hm
      · subst middle
        have hlast : last = a1 := hdet last hstep
        subst last
        exact Or.inr Relation.ReflTransGen.refl
      · exact Or.inr (Relation.ReflTransGen.tail hm hstep)

private theorem smallDeclStepReln_dlocal_nil_cases {α : Type}
    (env : SemEnv Value) (st : State α) (B : SmallDeclState α)
    (h : Relation.ReflTransGen (smallDeclStepReln env)
        (st, .decl (.dlocal [] []), []) B) :
    B = (st, .decl (.dlocal [] []), []) ∨
    B = (st, .env emptyDecEnv, [.cdlocalL emptyDecEnv [] []]) ∨
    B = (st, .env emptyDecEnv, [.cdlocalG emptyDecEnv emptyDecEnv []]) ∨
    B = (st, .env emptyDecEnv, []) := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail middle last _ hstep ih =>
      rcases ih with h0 | h1 | h2 | h3
      · rw [h0] at hstep
        unfold smallDeclStepReln at hstep
        have hs : smallDeclStep env (st, .decl (.dlocal [] []), []) =
            .dstep (st, .env emptyDecEnv, [.cdlocalL emptyDecEnv [] []]) := by
          simp [smallDeclStep]
        rw [hs] at hstep
        injection hstep with hlast
        rw [← hlast]
        exact Or.inr (Or.inl rfl)
      · rw [h1] at hstep
        unfold smallDeclStepReln at hstep
        have hs : smallDeclStep env
            (st, .env emptyDecEnv, [.cdlocalL emptyDecEnv [] []]) =
            .dstep (st, .env emptyDecEnv,
              [.cdlocalG emptyDecEnv emptyDecEnv []]) := by
          simp [smallDeclStep, smallDeclContinue, extendDecEnv_empty_left]
        rw [hs] at hstep
        injection hstep with hlast
        rw [← hlast]
        exact Or.inr (Or.inr (Or.inl rfl))
      · rw [h2] at hstep
        unfold smallDeclStepReln at hstep
        have hs : smallDeclStep env
            (st, .env emptyDecEnv,
              [.cdlocalG emptyDecEnv emptyDecEnv []]) =
            .dstep (st, .env emptyDecEnv, []) := by
          simp [smallDeclStep, smallDeclContinue, extendDecEnv_empty_left]
        rw [hs] at hstep
        injection hstep with hlast
        rw [← hlast]
        exact Or.inr (Or.inr (Or.inr rfl))
      · rw [h3] at hstep
        unfold smallDeclStepReln at hstep
        have hs : smallDeclStep env (st, .env emptyDecEnv, []) = .ddone := by
          simp [smallDeclStep, smallDeclContinue]
        rw [hs] at hstep
        cases hstep

private theorem smallEvalDec_Dlocal_to_smallEvalDecs {α : Type}
    (env : SemEnv Value) (st : State α) (ds : List Dec)
    (res : State α × Result (SemEnv Value) Value)
    (h : smallEvalDec env (st, .decl (.dlocal [] ds), []) res) :
    SmallEvalDecs env st ds res := by
  rcases res with ⟨st', res'⟩
  cases ds with
  | nil =>
      cases res' with
      | val e =>
          have hrtc : Relation.ReflTransGen (smallDeclStepReln env)
              (st, .decl (.dlocal [] []), []) (st', .env e, []) := h
          rcases smallDeclStepReln_dlocal_nil_cases env st
              (st', .env e, []) hrtc with h0 | h1 | h2 | h3
          · simp at h0
          · simp at h1
          · simp at h2
          · have hval : ((st', Result.val e) :
                State α × Result (SemEnv Value) Value) =
                (st, Result.val emptyDecEnv) := by
              injection h3 with hst htail
              injection htail with he hctx
              injection he with he'
              rw [hst, he']
            rw [hval]
            exact SmallEvalDecs.nil env st
      | err err =>
          cases err with
          | «raise» v =>
              rcases h with ⟨dev', dcs', hrtc, hstep⟩
              rcases smallDeclStepReln_dlocal_nil_cases env st
                  (st', dev', dcs') hrtc with h0 | h1 | h2 | h3
              · rw [h0] at hstep
                simp [smallDeclStep] at hstep
              · rw [h1] at hstep
                simp [smallDeclStep, smallDeclContinue] at hstep
              · rw [h2] at hstep
                simp [smallDeclStep, smallDeclContinue] at hstep
              · rw [h3] at hstep
                simp [smallDeclStep, smallDeclContinue] at hstep
          | abort a =>
              rcases h with ⟨dev', dcs', hrtc, hstep⟩
              rcases smallDeclStepReln_dlocal_nil_cases env st
                  (st', dev', dcs') hrtc with h0 | h1 | h2 | h3
              · rw [h0] at hstep
                simp [smallDeclStep] at hstep
              · rw [h1] at hstep
                simp [smallDeclStep, smallDeclContinue] at hstep
              · rw [h2] at hstep
                simp [smallDeclStep, smallDeclContinue] at hstep
              · rw [h3] at hstep
                simp [smallDeclStep, smallDeclContinue] at hstep
  | cons d1 ds' =>
      let S0 : SmallDeclState α :=
        (st, .decl (.dlocal [] (d1 :: ds')), [])
      let S1 : SmallDeclState α :=
        (st, .env emptyDecEnv, [.cdlocalL emptyDecEnv [] (d1 :: ds')])
      let S2 : SmallDeclState α :=
        (st, .env emptyDecEnv,
          [.cdlocalG emptyDecEnv emptyDecEnv (d1 :: ds')])
      let S3 : SmallDeclState α :=
        (st, .decl d1, [.cdlocalG emptyDecEnv emptyDecEnv ds'])
      have h1 : smallDeclStep env S0 = .dstep S1 := by
        simp [S0, S1, smallDeclStep]
      have h2 : smallDeclStep env S1 = .dstep S2 := by
        simp [S1, S2, smallDeclStep, smallDeclContinue, extendDecEnv_empty_left]
      have h3 : smallDeclStep env S2 = .dstep S3 := by
        simp [S2, S3, smallDeclStep, smallDeclContinue, extendDecEnv_empty_left]
      have hstrip : ∀ (X : SmallDeclState α),
          Relation.ReflTransGen (smallDeclStepReln env) S0 X →
          X = S0 ∨ X = S1 ∨ X = S2 ∨
            Relation.ReflTransGen (smallDeclStepReln env) S3 X := by
        intro X hX
        have hdet0 : ∀ Y, smallDeclStepReln env S0 Y → Y = S1 := by
          intro Y hY
          unfold smallDeclStepReln at hY
          rw [h1] at hY
          injection hY with hEq
          exact hEq.symm
        have hdet1 : ∀ Y, smallDeclStepReln env S1 Y → Y = S2 := by
          intro Y hY
          unfold smallDeclStepReln at hY
          rw [h2] at hY
          injection hY with hEq
          exact hEq.symm
        have hdet2 : ∀ Y, smallDeclStepReln env S2 Y → Y = S3 := by
          intro Y hY
          unfold smallDeclStepReln at hY
          rw [h3] at hY
          injection hY with hEq
          exact hEq.symm
        rcases reflTransGen_tail_of_deterministic_step S0 S1 hdet0 hX with
          hX0 | hX1
        · exact Or.inl hX0
        · rcases reflTransGen_tail_of_deterministic_step S1 S2 hdet1
              hX1 with hX1' | hX2
          · exact Or.inr (Or.inl hX1')
          · rcases reflTransGen_tail_of_deterministic_step S2 S3 hdet2
                hX2 with hX2' | hX3
            · exact Or.inr (Or.inr (Or.inl hX2'))
            · exact Or.inr (Or.inr (Or.inr hX3))
      cases res' with
      | val e =>
          have hrtc : Relation.ReflTransGen (smallDeclStepReln env)
              S0 (st', .env e, []) := h
          rcases hstrip (st', .env e, []) hrtc with h0 | h1 | h2 | h3rtc
          · simp [S0] at h0
          · simp [S1] at h1
          · simp [S2] at h2
          · have hsmall : smallEvalDec env S3 (st', .val e) := h3rtc
            obtain ⟨resBase, hse, hmap⟩ :=
              smallEvalDec_cdlocalG_to_smallEvalDecs ds' env emptyDecEnv
                st d1 (st', .val e) hsmall
            rw [extendDecEnv_empty_left] at hse
            rw [mapEnvResult_empty] at hmap
            rw [hmap] at hse
            exact hse
      | err err =>
          cases err with
          | «raise» v =>
              rcases h with ⟨dev', dcs', hrtc, hstep⟩
              rcases hstrip (st', dev', dcs') hrtc with h0 | h1 | h2 | h3rtc
              · rw [h0] at hstep
                rw [h1] at hstep
                cases hstep
              · rw [h1] at hstep
                rw [h2] at hstep
                cases hstep
              · rw [h2] at hstep
                rw [h3] at hstep
                cases hstep
              · have hsmall : smallEvalDec env S3 (st', .err (.raise v)) :=
                  ⟨dev', dcs', h3rtc, hstep⟩
                obtain ⟨resBase, hse, hmap⟩ :=
                  smallEvalDec_cdlocalG_to_smallEvalDecs ds' env emptyDecEnv
                    st d1 (st', .err (.raise v)) hsmall
                rw [extendDecEnv_empty_left] at hse
                rw [mapEnvResult_empty] at hmap
                rw [hmap] at hse
                exact hse
          | abort a =>
              rcases h with ⟨dev', dcs', hrtc, hstep⟩
              rcases hstrip (st', dev', dcs') hrtc with h0 | h1 | h2 | h3rtc
              · rw [h0] at hstep
                rw [h1] at hstep
                cases hstep
              · rw [h1] at hstep
                rw [h2] at hstep
                cases hstep
              · rw [h2] at hstep
                rw [h3] at hstep
                cases hstep
              · have hsmall : smallEvalDec env S3 (st', .err (.abort a)) :=
                  ⟨dev', dcs', h3rtc, hstep⟩
                obtain ⟨resBase, hse, hmap⟩ :=
                  smallEvalDec_cdlocalG_to_smallEvalDecs ds' env emptyDecEnv
                    st d1 (st', .err (.abort a)) hsmall
                rw [extendDecEnv_empty_left] at hse
                rw [mapEnvResult_empty] at hmap
                rw [hmap] at hse
                exact hse

private theorem smallEvalDec_dlocal_eq_smallEvalDecs {α : Type}
    (env : SemEnv Value) (st : State α) (prog : List Dec)
    (res : State α × Result (SemEnv Value) Value) :
    smallEvalDec env (st, .decl (.dlocal [] prog), []) res ↔
      SmallEvalDecs env st prog res := by
  constructor
  · intro h
    exact smallEvalDec_Dlocal_to_smallEvalDecs env st prog res h
  · intro h
    rcases res with ⟨st', res⟩
    exact smallEvalDecs_to_smallEvalDec_Dlocal env st st' prog res h

/-- HOL `evaluate_decs_NIL`
    (`itree_semanticsEquivScript.sml:1660-1664`, `[local, simp]`): empty
    declaration-list evaluation is exactly the unchanged state and the empty
    declaration environment. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "evaluate_decs_NIL" 1660]
theorem evaluateDecsNil {α : Type} (ck : Bool) (env : SemEnv Value)
    (st : State α) (res : State α × Result (SemEnv Value) Value) :
    BigStepEvaluateDecs ck env st [] res ↔ res = (st, .val emptyDecEnv) := by
  have hcases := (bigStepEvaluateDec_cases (σ := α)).2 ck env st [] res
  rw [hcases]
  simp [emptyDecEnv]

/-- HOL `small_eval_decs_eq_Dlocal`
    (`itree_semanticsEquivScript.sml:1666-1674`).
    Longer than 2x HOL's 8-line proof because the unported bigSmallEquiv
    route is replaced by the private forward and reverse small-step Dlocal
    simulations. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "small_eval_decs_eq_Dlocal" 1666]
theorem holSmallEvalDecsEqDlocal {α : Type} (env : SemEnv Value)
    (st : State α) (prog : List Dec) :
    smallEvalDec env (st, .decl (.dlocal [] prog), []) =
      SmallEvalDecs env st prog := by
  funext res
  exact propext (smallEvalDec_dlocal_eq_smallEvalDecs env st prog res)

/-- HOL `trace_prefix_small_eval_decs_termination`
    (`itree_semanticsEquivScript.sml:1701-1727`).
    Longer than 2x HOL's 25-line proof because the Dlocal conversion and
    reverse small-step decomposition helpers are explicit. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "trace_prefix_small_eval_decs_termination" 1701]
theorem holTracePrefixSmallEvalDecsTermination {α : Type}
    (n : Nat) (st : State α) (env : SemEnv Value) (ds : List Dec)
    (io : List HolIoEvent)
    (h : tracePrefix n (itreeFfi st) (holItreeOf st env ds) =
      (io, some ItreeResult.termination)) :
    ∃ (st' : State α) (e : SemEnv Value) (v : Value),
      (SmallEvalDecs env st ds (st', .val e) ∨
        SmallEvalDecs env st ds (st', .err (.raise v))) ∧
      st'.ffi.ioEvents = st.ffi.ioEvents ++ io := by
  have hdrel : dstateRel (holDstateOf st) st :=
    (holDstateRelDstateOf (holDstateOf st) st).mpr rfl
  have hdevrel : DevalRel (.decl (.dlocal [] ds)) (.decl (.dlocal [] ds)) :=
    DevalRel.decl _
  have htrace : ∃ k, tracePrefix k (st.ffi.oracle, st.ffi.ffiState)
      (holInterp env (.dstep (holDstateOf st)
        (.decl (.dlocal [] ds)) [])) =
        (io, some ItreeResult.termination) :=
    ⟨n, by simpa [holItreeOf, itreeFfi] using h⟩
  obtain ⟨dst, ffi', hrtc, hget, hio, hstep⟩ :=
    (holTracePrefixDecTermination (holDstateOf st) st
      (.decl (.dlocal [] ds)) (.decl (.dlocal [] ds)) st.ffi.oracle
      st.ffi.ffiState env [] io ⟨hdrel, hdevrel⟩).mp htrace
  rcases dst with ⟨st', dev', dcs'⟩
  have hffiEq : st'.ffi = ffi' := by
    simpa [dgetFfi] using hget
  have hio' : st'.ffi.ioEvents = st.ffi.ioEvents ++ io := by
    rw [hffiEq]
    exact hio
  have hrtc' : Relation.ReflTransGen (smallDeclStepReln env)
      (st, .decl (.dlocal [] ds), []) (st', dev', dcs') := by
    simpa [state_ffi_mk_self] using hrtc
  rcases hstep with hdone | ⟨v, hv⟩
  · have hdev : ∃ e, dev' = .env e ∧ dcs' = [] :=
      (holDeclStepToDdone env st' dev' dcs').mp hdone
    rcases hdev with ⟨e, rfl, rfl⟩
    have hsmall : smallEvalDec env
        (st, .decl (.dlocal [] ds), []) (st', .val e) := hrtc'
    have hse := smallEvalDec_Dlocal_to_smallEvalDecs env st ds
      (st', .val e) hsmall
    exact ⟨st', e, Value.conv none [], Or.inl hse, hio'⟩
  · have hsmall : smallEvalDec env
        (st, .decl (.dlocal [] ds), []) (st', .err (.raise v)) :=
      ⟨dev', dcs', hrtc', hv⟩
    have hse := smallEvalDec_Dlocal_to_smallEvalDecs env st ds
      (st', .err (.raise v)) hsmall
    exact ⟨st', emptyDecEnv, v, Or.inr hse, hio'⟩

/-- HOL `trace_prefix_small_eval_decs_type_error`
    (`itree_semanticsEquivScript.sml:1753-1771`).
    Longer than 2x HOL's 18-line proof because the Dlocal conversion and
    reverse small-step decomposition helpers are explicit. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "trace_prefix_small_eval_decs_type_error" 1753]
theorem holTracePrefixSmallEvalDecsTypeError {α : Type}
    (n : Nat) (st : State α) (env : SemEnv Value) (ds : List Dec)
    (io : List HolIoEvent)
    (h : tracePrefix n (itreeFfi st) (holItreeOf st env ds) =
      (io, some ItreeResult.error)) :
    ∃ st' : State α,
      SmallEvalDecs env st ds (st', .err (.abort .typeError)) := by
  have hdrel : dstateRel (holDstateOf st) st :=
    (holDstateRelDstateOf (holDstateOf st) st).mpr rfl
  have hdevrel : DevalRel (.decl (.dlocal [] ds)) (.decl (.dlocal [] ds)) :=
    DevalRel.decl _
  have htrace : ∃ k, tracePrefix k (st.ffi.oracle, st.ffi.ffiState)
      (holInterp env (.dstep (holDstateOf st)
        (.decl (.dlocal [] ds)) [])) =
        (io, some ItreeResult.error) :=
    ⟨n, by simpa [holItreeOf, itreeFfi] using h⟩
  obtain ⟨dst, ffi', hrtc, hget, hio, hstep⟩ :=
    (holTracePrefixDecError (holDstateOf st) st
      (.decl (.dlocal [] ds)) (.decl (.dlocal [] ds)) st.ffi.oracle
      st.ffi.ffiState env [] io ⟨hdrel, hdevrel⟩).mp htrace
  rcases dst with ⟨st', dev', dcs'⟩
  have hrtc' : Relation.ReflTransGen (smallDeclStepReln env)
      (st, .decl (.dlocal [] ds), []) (st', dev', dcs') := by
    simpa [state_ffi_mk_self] using hrtc
  have hsmall : smallEvalDec env
      (st, .decl (.dlocal [] ds), []) (st', .err (.abort .typeError)) :=
    ⟨dev', dcs', hrtc', hstep⟩
  exact ⟨st', smallEvalDec_Dlocal_to_smallEvalDecs env st ds
    (st', .err (.abort .typeError)) hsmall⟩

/-- HOL `trace_prefix_small_eval_decs_ffi_error`
    (`itree_semanticsEquivScript.sml:1799-1818`).
    Longer than 2x HOL's 20-line proof because the Dlocal conversion and
    reverse small-step decomposition helpers are explicit. -/
@[hol "cakeml/semantics/alt_semantics/proofs/itree_semanticsEquivScript.sml"
  "trace_prefix_small_eval_decs_ffi_error" 1799]
theorem holTracePrefixSmallEvalDecsFfiError {α : Type}
    (n : Nat) (st : State α) (env : SemEnv Value) (ds : List Dec)
    (io : List HolIoEvent) (s : HolFfiName) (conf ws : List (BitVec 8))
    (outcome : HolFfiOutcome)
    (h : tracePrefix n (itreeFfi st) (holItreeOf st env ds) =
      (io, some (ItreeResult.finalFFI (s, conf, ws) outcome))) :
    ∃ st' : State α,
      SmallEvalDecs env st ds
        (st', .err (.abort (.ffiError (HolFinalEvent.mk s conf ws outcome)))) ∧
      st'.ffi.ioEvents = st.ffi.ioEvents ++ io := by
  have hdrel : dstateRel (holDstateOf st) st :=
    (holDstateRelDstateOf (holDstateOf st) st).mpr rfl
  have hdevrel : DevalRel (.decl (.dlocal [] ds)) (.decl (.dlocal [] ds)) :=
    DevalRel.decl _
  have htrace : ∃ k, tracePrefix k (st.ffi.oracle, st.ffi.ffiState)
      (holInterp env (.dstep (holDstateOf st)
        (.decl (.dlocal [] ds)) [])) =
        (io, some (ItreeResult.finalFFI (s, conf, ws) outcome)) :=
    ⟨n, by simpa [holItreeOf, itreeFfi] using h⟩
  obtain ⟨dst, ffi', hrtc, hget, hio, hstep⟩ :=
    (holTracePrefixDecFinalFFI (holDstateOf st) st
      (.decl (.dlocal [] ds)) (.decl (.dlocal [] ds)) st.ffi.oracle
      st.ffi.ffiState env [] io s conf ws outcome
      ⟨hdrel, hdevrel⟩).mp htrace
  rcases dst with ⟨st', dev', dcs'⟩
  have hffiEq : st'.ffi = ffi' := by
    simpa [dgetFfi] using hget
  have hio' : st'.ffi.ioEvents = st.ffi.ioEvents ++ io := by
    rw [hffiEq]
    exact hio
  have hrtc' : Relation.ReflTransGen (smallDeclStepReln env)
      (st, .decl (.dlocal [] ds), []) (st', dev', dcs') := by
    simpa [state_ffi_mk_self] using hrtc
  have hsmall : smallEvalDec env (st, .decl (.dlocal [] ds), [])
      (st', .err (.abort (.ffiError (HolFinalEvent.mk s conf ws outcome)))) :=
    ⟨dev', dcs', hrtc', hstep⟩
  exact ⟨st', smallEvalDec_Dlocal_to_smallEvalDecs env st ds
    (st', .err (.abort (.ffiError (HolFinalEvent.mk s conf ws outcome))))
    hsmall, hio'⟩

end Flapjack.AltSemantics
