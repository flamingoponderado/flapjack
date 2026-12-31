module

public import Flapjack.Compiler.Inference.InferProps
public import Flapjack.Compiler.Inference.EnvRel.Relation
public import Flapjack.Compiler.Inference.Infer.Program
public import Flapjack.Compiler.Inference.InferSound.Declaration
public import Flapjack.Compiler.Inference.InferComplete.Declaration
public import Flapjack.Compiler.Inference.TypeDCanon
public import Flapjack.SemanticsHOL.Typed
public import Flapjack.Compiler.Repl.ReplTypes
public import Flapjack.Compiler.Compiler
public import Flapjack.Compiler.Backend.BackendProof.ReadLimits
public import Flapjack.Compiler.Backend.BackendProof.ConfigOk
public import Flapjack.Compiler.Backend.BackendProof.MachineInit
public import Flapjack.Compiler.Backend.LabToTarget.InitializationContracts
public import Flapjack.TypeSoundInvariants.ValueTyping
public import Flapjack.FiniteMap.ComposeExact
public import Flapjack.FiniteMap.RangeExact
public import Flapjack.FiniteMap.EmptyExact
public import Flapjack.Misc.SetCoe
public import Flapjack.CakeParser.ParserProof

@[expose] public section

/-! Prerequisites for CakeML's top-level compiler correctness theorem. -/
namespace Flapjack.Compiler.Proofs.CompilerProof
open Flapjack.NamespaceHOL Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.Infer Flapjack.PrimTypesHOL Flapjack.TypeSystemHOL
  Flapjack.SemanticsHOL Flapjack.Compiler.Inference.Infer.Program
  Flapjack.Compiler.Inference.Infer.Declaration
  Flapjack.Compiler.Inference.InferSound Flapjack.Compiler.Inference.InferComplete
  Flapjack.Compiler.Inference.TypeDCanon Flapjack.Compiler.Inference.EnvRel
  Flapjack.Misc.Location Flapjack.Basis.Pure.MlString
  Flapjack.Translator.Monadic.MonadBase Flapjack.TypeSoundInvariants
  Flapjack.CakeParser Flapjack.SemanticPrimitivesHOL

/-- The top-level compiler configuration requirements, including the initial
inference environment and target machine contracts. The environment relation
is the source-shaped model at its fixed empty substitution. Dependencies inherit
the real-number model assumption recorded in SOUNDNESS item 8. -/
@[hol "cakeml/compiler/proofs/compilerProofScript.sml" "config_ok_def"
  (words_as_type_indexed_bitvec)]
noncomputable def configOk {width : Nat} [NeZero width] {state projection : Type}
    (cc : Flapjack.Compiler.CompilerConfig width)
    (mc : Flapjack.MachineConfig width state projection) : Prop :=
  Flapjack.Compiler.Inference.EnvRel.envRelModel primTenv cc.inferencerConfig ∧
  infSetTidsIenv primTypeIds cc.inferencerConfig ∧
  cc.inputIsSexp = false ∧
  cc.excludePrelude = false ∧
  cc.skipTypeInference = false ∧
  cc.onlyPrintTypes = false ∧
  cc.onlyPrintSexp = false ∧
  Flapjack.Compiler.Backend.BackendProof.backendConfigOk cc.asmConfig cc.backendConfig ∧
  Flapjack.Compiler.Backend.LabToTarget.mcConfOk mc ∧
  Flapjack.Compiler.Backend.BackendProof.mcInitOk cc.asmConfig cc.backendConfig mc

/-- Read the stack and heap bounds using the assembler and backend settings
    carried by the source compiler configuration. -/
@[hol "cakeml/compiler/proofs/compilerProofScript.sml" "read_limits_def"
  (words_as_type_indexed_bitvec)]
def readLimits {width : Nat} [NeZero width] {state projection : Type}
    (cc : Flapjack.Compiler.CompilerConfig width)
    (mc : Flapjack.MachineConfig width state projection) (ms : state) : Nat × Nat :=
  Flapjack.Compiler.Backend.BackendProof.readLimits cc.asmConfig cc.backendConfig mc ms

/-- HOL `initial_condition_def` (`compilerProofScript.sml:28-46`): the initial
source state is the primitive environment at its FFI state, admits a finite
constructor map and empty store typing satisfying the type-soundness invariant,
is related to the inference environment, starts with the primitive type ids,
and carries the configuration and machine contracts. HOL's existential `ctMap`
is a `HolFiniteMapExact`, `FEMPTY` is `HolFiniteMapExact.empty`, and
`FRANGE (SND ∘ SND o_f ctMap)` is the canonical `range` of `composeFun`.
`envRelModel` is the source relation at its fixed empty substitution. Dependencies
inherit the real-number model assumption recorded in SOUNDNESS item 8. Length
note: HOL is 19 lines (28-46), the Lean definition is 25 lines plus the 8-line
canonical witness (about 1.7x). -/
@[hol "cakeml/compiler/proofs/compilerProofScript.sml" "initial_condition_def"
  (fmap_as_finite_support_existentials := [ctMap])
  (words_as_type_indexed_bitvec)]
noncomputable def initialCondition {width : Nat} [NeZero width] {σ : Type}
    {state projection : Type}
    (st : SourceState σ) (cc : Flapjack.Compiler.CompilerConfig width)
    (mc : Flapjack.MachineConfig width state projection) : Prop :=
  (st.semSt, st.semEnv) = Flapjack.PrimSemEnv.primSemEnvThe st.semSt.ffi ∧
  (∃ (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)),
    typeSoundInvariant st.semSt st.semEnv ctMap HolFiniteMapExact.empty
        (∅ : Set Nat) st.tenv ∧
      (HolFiniteMapExact.range (HolFiniteMapExact.composeFun
          (fun entry : List MlString × List SemanticT × TypeIdent => entry.2.2)
          ctMap) : Set Nat) ⊆ (st.typeIds : Set Nat)) ∧
  envRelModel st.tenv cc.inferencerConfig ∧
  st.typeIds = (fun id => id < startTypeId) ∧
  setTidsTenv (fun id => id < startTypeId) st.tenv ∧
  infSetTidsIenv (fun id => id < startTypeId) cc.inferencerConfig ∧
  cc.inputIsSexp = false ∧
  cc.excludePrelude = false ∧
  cc.skipTypeInference = false ∧
  cc.onlyPrintTypes = false ∧
  cc.onlyPrintSexp = false ∧
  Flapjack.Compiler.Backend.BackendProof.backendConfigOk cc.asmConfig cc.backendConfig ∧
  Flapjack.Compiler.Backend.LabToTarget.mcConfOk mc ∧
  Flapjack.Compiler.Backend.BackendProof.mcInitOk cc.asmConfig cc.backendConfig mc

/-- Canonical-map witness for the `initial_condition_def` constructor-map
    existential. -/
theorem holFmapAsFiniteSupportExistentialWitness_initialCondition_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad ctMap)).lookup = ctMap.lookup ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad ctMap)).finiteSupport =
      ctMap.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad ctMap) = ctMap := by
  cases ctMap
  exact ⟨rfl, rfl, rfl⟩

/-- Original `parse_prog_correct` (`compilerProofScript.sml:49-54`): a failing
     `parse_prog` means the source parser returns `none`, and a successful
     `parse_prog` returns the same declarations. This is the compilerProof
     variant of the parser corollary, and follows directly from
     `parse_prog_correct0`. Length note: HOL is 6 lines (49-54), Lean is 10
     lines (about 1.7x). -/
@[hol "cakeml/compiler/proofs/compilerProofScript.sml" "parse_prog_correct"]
theorem parseProgCorrect (s : List (Token × Locs)) (y1 : Locs)
    (y2 : List HolChar) (x1 : List (Token × Locs)) (a : List AstHOL.Dec)
    (x2 : Option (Locs × List HolChar)) :
    (parseProg s = .failure y1 y2 → parse s = none) ∧
    (parseProg s = .success x1 a x2 → parse s = some a) := by
  constructor
  · intro h
    exact (Flapjack.CakeParser.parse_prog_correct0 s y1 y2 x1 a x2).1 h
  · intro h
    exact ((Flapjack.CakeParser.parse_prog_correct0 s y1 y2 x1 a x2).2 h).1

/-- The identifier-set conjunct needed for `type_config_ok`. This is a
supporting fact, not a separate HOL theorem or the complete conjunction. -/
private theorem primitiveInferenceIds : infSetTidsIenv primTypeIds initConfig := by
  unfold infSetTidsIenv initConfig
  simp only [nsAll, primTenv, alistToNs, nsEmpty]
  constructor
  · intro id v h
    cases id with
    | long m id => simp [nsLookup] at h
    | short name =>
      simp only [nsLookup, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at h
      simp only [List.lookup] at h
      repeat' (split at h <;> simp_all)
      all_goals subst v
      all_goals simp_all [infSetTidsSubset, unconvertT, unconvertTList, infSetTids,
        infSetTidsList, primTypeIds, primTypeNums, TarrayNum, TcharNum, TexnNum,
        TfnNum, TintNum, TrefNum, TstringNum, TtupNum, TvectorNum, Tword64Num,
        Tword8Num, Tword8arrayNum, TdoubleNum]
  · constructor
    · intro id v h
      cases id with
      | long m id => simp [nsLookup] at h
      | short name =>
        simp only [nsLookup, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at h
        simp only [List.lookup] at h
        repeat' (split at h <;> simp_all)
        all_goals subst v
        all_goals simp_all [infSetTidsSubset, unconvertT, unconvertTList, infSetTids,
          infSetTidsList, primTypeIds, primTypeNums, TarrayNum, TcharNum, TexnNum,
          TfnNum, TintNum, TrefNum, TstringNum, TtupNum, TvectorNum, Tword64Num,
          Tword8Num, Tword8arrayNum, TdoubleNum]
    · intro id v h
      cases id <;> simp [nsLookup] at h

/-- The initial configuration satisfies the environment relation, expanded
    one level to expose its fixed empty substitutions, and the type-id bound. -/
@[hol "cakeml/compiler/proofs/compilerProofScript.sml" "type_config_ok"
  (fmap_as_finite_support_result_observations := [Flapjack.HolFiniteMapExact.holEmpty])]
theorem typeConfigOk :
    (ienvOk (fun _ => False) initConfig ∧ Flapjack.TypeSoundInvariants.tenvOk primTenv ∧
      (∀ path, nsLookupMod initConfig.infV path = none ↔ nsLookupMod primTenv.v path = none) ∧
      Flapjack.Compiler.Inference.EnvRel.envRelSoundModel HolFiniteMapExact.holEmpty initConfig primTenv .empty ∧
      Flapjack.Compiler.Inference.EnvRel.envRelCompleteModel HolFiniteMapExact.holEmpty initConfig primTenv .empty) ∧
      infSetTidsIenv primTypeIds initConfig := by
  exact ⟨Flapjack.Compiler.Repl.ReplTypes.envRelInitConfig, primitiveInferenceIds⟩

open Classical in
/-- Original `infertype_prog_correct`: declaration-list inference succeeds
exactly when the source state type-checks the program. No finite-map carrier
appears in the statement. `envRelModel` is the source environment relation at
its fixed empty substitution. Length note: HOL is 32 lines from the Theorem
line through QED (56-87). Lean is 59 lines (about 1.8x). -/
@[hol "cakeml/compiler/proofs/compilerProofScript.sml" "infertype_prog_correct"]
theorem infertypeProgCorrect {σ : Type} (st : SourceState σ)
    (ienv : Env) (p : List AstHOL.Dec)
    (h : envRelModel st.tenv ienv ∧
      st.typeIds = (fun id => id < startTypeId) ∧
      infSetTidsIenv (fun id => id < startTypeId) ienv ∧
      setTidsTenv (fun id => id < startTypeId) st.tenv) :
    ∃ (c' : Env) (x : Option Locs × MlString),
      infertypeProg ienv p =
        (if canTypeProg st p then
          (Exc.success c' : Exc Env (Option Locs × MlString))
        else (Exc.failure x : Exc Env (Option Locs × MlString))) := by
  rcases h with ⟨hrel, hids, htids, hset⟩
  by_cases hcan : canTypeProg st p
  · have hcanTrue : canTypeProg st p := hcan
    rcases hcan with ⟨newIds, newEnv, hdisj, htyped⟩
    let idsSet : Set Nat := { id | newIds id }
    have hdisjNew : Disjoint idsSet { id | id < startTypeId } := by
      rw [Set.disjoint_left]
      intro a ha hb
      exact hdisj a (by
        rw [hids]
        exact hb) (by simpa [idsSet] using ha)
    have htids' : infSetTidsIenv
        (fun id => id < (initialInferState startTypeId).nextId) ienv := by
      simpa [initialInferState] using htids
    have hset' : setTidsTenv
        (fun id => id < (initialInferState startTypeId).nextId) st.tenv := by
      simpa [initialInferState] using hset
    have hstart : startTypeId ≤
        (initialInferState startTypeId).nextId := by
      simp [initialInferState]
    obtain ⟨_, _, ienv', st2, hrun, _, _, _⟩ :=
      inferDsComplete st.tenv p idsSet newEnv ienv (initialInferState startTypeId)
        ⟨by simpa [idsSet] using htyped, hrel, htids', hset', hdisjNew, hstart⟩
    refine ⟨extendDecIenv ienv' ienv, (none, default), ?_⟩
    rw [ite_eq_left hcanTrue]
    unfold infertypeProg
    rw [hrun]
  · cases hres : inferDeclsModel ienv p (initialInferState startTypeId) with
    | mk res st2 =>
      cases res with
      | success ienv' =>
        have htyped := inferDSound.2 p st.tenv ienv (initialInferState startTypeId)
          st2 ienv' ⟨hres, hrel, by simp [initialInferState]⟩
        have htyped' : TypeDs true st.tenv p (setIds startTypeId st2.nextId)
            (ienvToTenv ienv') := by
          simpa [initialInferState] using htyped
        have hcan' : canTypeProg st p := by
          refine ⟨setIds startTypeId st2.nextId, ienvToTenv ienv', ?_, htyped'⟩
          intro id hid hsetId
          rw [hids] at hid
          have hge : startTypeId ≤ id := hsetId.1
          omega
        exact absurd hcan' hcan
      | failure err =>
        refine ⟨ienv, err, ?_⟩
        rw [ite_eq_right hcan]
        unfold infertypeProg
        rw [hres]

end Flapjack.Compiler.Proofs.CompilerProof
