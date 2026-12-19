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

end Flapjack.AltSemantics
