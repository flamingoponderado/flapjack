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

end Flapjack.AltSemantics
