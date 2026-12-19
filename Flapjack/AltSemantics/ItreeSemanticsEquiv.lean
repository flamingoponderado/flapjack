module

public import Flapjack.AltSemantics.ItreeSemanticsProps
public import Flapjack.AltSemantics.SmallStepProps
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
      · simp only [hc, if_true] at h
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
                    rw [if_neg hnotfun, if_pos hyes] at h
                    simp only at h
                    cases hlook : storeLookup lnum st with
                    | none => simp [hlook] at h
                    | some sv =>
                        cases sv with
                        | w8array ws' =>
                            simp only [hlook] at h
                            by_cases hne : s = MlString.implode []
                            · rw [if_pos hne] at h
                              cases h
                            · rw [if_neg hne] at h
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
                · rw [if_pos hc] at h
                  cases h
                · rw [if_neg hc] at h
                  cases h
            | cmat pes errV =>
                cases pes with
                | nil =>
                    simp [holEstep, holContinue] at h
                | cons p pes =>
                    rcases p with ⟨pat, e⟩
                    simp only [holEstep, holContinue] at h
                    by_cases hc : (patBindings pat).Nodup
                    · rw [if_pos hc] at h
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
                    · rw [if_neg hc] at h
                      cases h
            | clet n e =>
                simp [holEstep, holContinue] at h
            | ccon n vs es =>
                cases es with
                | nil =>
                    simp only [holEstep, holContinue] at h
                    by_cases hc : doConCheck envf.c n (vs.length + 1) = true
                    · rw [if_pos hc] at h
                      cases hb : buildConv envf.c n (v :: vs) with
                      | none =>
                          simp only [hb] at h
                          cases h
                      | some _ =>
                          simp [hb, holReturn] at h
                    · rw [if_neg hc] at h
                      cases h
                | cons e es' =>
                    simp only [holEstep, holContinue] at h
                    by_cases hc : doConCheck envf.c n
                        (vs.length + 1 + 1 + es'.length) = true
                    · rw [if_pos hc] at h
                      simp [holPush] at h
                    · rw [if_neg hc] at h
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
    rw [if_neg hnotfun, if_pos hyes]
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
      all_goals simp [holDreturn] at h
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
          rw [if_neg hnotfun, if_pos hyes]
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
  · rw [if_pos hempty] at h
    cases h
  · rw [if_neg hempty] at h
    cases hor : state.oracle name state.ffiState conf bytes with
    | final outcome =>
        simp only [hor] at h
        cases h
        rfl
    | ret next retBytes =>
        simp only [hor] at h
        by_cases hlen : retBytes.length = bytes.length
        · rw [if_pos hlen] at h
          cases h
        · rw [if_neg hlen] at h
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
    | simp only [Option.some.injEq] at h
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
  rw [if_neg hnotfun, if_pos hyes]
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
                                          rw [if_neg hnameNe] at hcall
                                          cases hor : ffi.oracle (.extCall s)
                                              ffi.ffiState conf.explode ws with
                                          | final outcome =>
                                              simp [hor] at hcall
                                          | ret ffiSt ws' =>
                                              simp only [hor] at hcall
                                              by_cases hlen :
                                                  ws'.length = ws.length
                                              · rw [if_pos hlen] at hcall
                                                injection hcall with hstate _
                                                have hio := congrArg
                                                  HolFfiState.ioEvents
                                                  (hstate.trans heqffi)
                                                dsimp only at hio
                                                have hlenio := congrArg List.length hio
                                                simp only [List.length_append,
                                                  List.length_singleton] at hlenio
                                                omega
                                              · rw [if_neg hlen] at hcall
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
    rename_i state0 store0 ffi0 op0 name0 values0 configuration0 b0
      address0 opt0 items0 hlook0 result0 event0 hcall0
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
              · simp only [hb, if_true] at h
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
              · simp only [if_pos hc] at h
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
      · simp only [if_pos hc] at h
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
  · rw [if_pos hempty] at h
    cases h
  · rw [if_neg hempty] at h
    cases hor : state.oracle name state.ffiState conf bytes with
    | final outcome =>
        simp only [hor] at h
        cases h
        exact ⟨rfl, rfl⟩
    | ret next retBytes =>
        simp only [hor] at h
        by_cases hlen : retBytes.length = bytes.length
        · rw [if_pos hlen] at h
          cases h
        · rw [if_neg hlen] at h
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
      all_goals simp at h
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
  · rw [if_pos hb] at h
    cases hp : pmatch (collapseEnv benv dcs).c st.refs pat v [] with
    | typeError => simp [hp] at h
    | noMatch => simp [hp] at h
    | «match» newVals => simp [hp] at h
  · rw [if_neg hb] at h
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

end Flapjack.AltSemantics
