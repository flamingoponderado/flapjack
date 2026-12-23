module

public import Flapjack.Compiler.Backend.SourceToFlat.Proofs.IndexInvariant
public import Flapjack.Misc.Sptree.Subspt
public import Flapjack.Misc.ListEl

@[expose] public section

/-! Source-oracle configuration and index-range conditions. -/
namespace Flapjack.Compiler.Backend.SourceToFlat
open Flapjack.AstHOL Flapjack.SemanticPrimitivesHOL
namespace OracleInvariant

/-- Decode the source compiler configuration in one oracle entry. -/
@[hol "cakeml/compiler/backend/proofs/source_to_flatProofScript.sml" "src_orac_next_cfg_inner_def"]
def srcOracNextCfgInner {A S D R C : Type} (interp : Option (S → Option (R × C)))
    (entry : A × S × D) : Option R :=
  match interp with
  | none => none
  | some decode => (decode entry.2.1).map Prod.fst

/-- Read the next configuration from the source evaluation oracle. -/
@[hol "cakeml/compiler/backend/proofs/source_to_flatProofScript.sml" "src_orac_next_cfg_def"]
def srcOracNextCfg {R C : Type} (interp : Option (Value → Option (R × C)))
    (evalState : Option EvalState) : Option R :=
  match evalState with
  | some (.evalOracle state) => srcOracNextCfgInner interp (state.oracle 0)
  | _ => none

/-- The reserved global points to the first flat reference cell. -/
@[hol "cakeml/compiler/backend/proofs/source_to_flatProofScript.sml" "eval_ref_inv_def"]
def evalRefInv {α : Type} (firstGlobal : List (Option FlatSem.Value)) (firstRef : List (StoreValue α)) : Prop :=
  firstGlobal = [some (.loc true 0)] ∧ ∃ v, firstRef = [.refv v]

/-- Extending the global list does not change the reserved first reference. -/
theorem evalRefInv_append {α : Type} (globals : List (Option FlatSem.Value))
    (refs : List (StoreValue α)) (extra : List (Option FlatSem.Value))
    (valid : evalRefInv (globals.take 1) (refs.take 1)) :
    evalRefInv ((globals ++ extra).take 1) (refs.take 1) := by
  cases globals with
  | nil => simp [evalRefInv] at valid
  | cons first rest => simpa using valid

/-- Future source-oracle configurations retain the preceding environment
generation store. Missing configurations correspond only to missing ones. -/
@[hol "cakeml/compiler/backend/proofs/source_to_flatProofScript.sml" "orac_config_envs_subspt_def"]
def oracConfigEnvsSubspt {C : Type} (interp : Option (Value → Option (Config × C)))
    (before after : Option EvalState) : Prop :=
  match srcOracNextCfg interp before, srcOracNextCfg interp after with
  | none, none => True
  | some a, some b => Flapjack.sptSubspt a.envs.envGens b.envs.envGens
  | _, _ => False

@[hol "cakeml/compiler/backend/proofs/source_to_flatProofScript.sml" "orac_config_envs_subspt_refl"]
theorem oracConfigEnvsSubspt_refl {C : Type} (interp : Option (Value → Option (Config × C)))
    (state : Option EvalState) : oracConfigEnvsSubspt interp state state := by
  unfold oracConfigEnvsSubspt
  cases srcOracNextCfg interp state with
  | none => trivial
  | some config => intro key member; exact ⟨member, rfl⟩

@[hol "cakeml/compiler/backend/proofs/source_to_flatProofScript.sml" "orac_config_envs_subspt_trans"]
theorem oracConfigEnvsSubspt_trans {C : Type} (interp : Option (Value → Option (Config × C)))
    (first middle last : Option EvalState)
    (relations : oracConfigEnvsSubspt interp first middle ∧ oracConfigEnvsSubspt interp middle last) :
    oracConfigEnvsSubspt interp first last := by
  unfold oracConfigEnvsSubspt at *
  cases h1 : srcOracNextCfg interp first <;> cases h2 : srcOracNextCfg interp middle <;>
    cases h3 : srcOracNextCfg interp last <;> simp [h1, h2, h3] at relations ⊢
  exact Flapjack.sptSubsptTrans _ _ _ ⟨relations.1, relations.2⟩

/-- Calls return to the same source environment generation, preserving the
earlier generations while allowing the environment store to grow. -/
@[hol "cakeml/compiler/backend/proofs/source_to_flatProofScript.sml" "eval_state_call_rel_def"]
def evalStateCallRel (before after : Option EvalState) : Prop :=
  match before with
  | some (.evalOracle first) => ∃ last, after = some (.evalOracle last) ∧
      last.generation = first.generation ∧ first.envs.length ≤ last.envs.length ∧
      ∀ i, i < first.generation → Flapjack.holEl i last.envs = Flapjack.holEl i first.envs
  | _ => True

@[hol "cakeml/compiler/backend/proofs/source_to_flatProofScript.sml" "eval_state_call_rel_refl"]
theorem evalStateCallRel_refl (state : Option EvalState) : evalStateCallRel state state := by
  cases state with
  | none => trivial
  | some state =>
    cases state with
    | evalDecs state => trivial
    | evalOracle state => exact ⟨state, rfl, rfl, Nat.le_refl _, fun _ _ => rfl⟩

@[hol "cakeml/compiler/backend/proofs/source_to_flatProofScript.sml" "eval_state_call_rel_trans"]
theorem evalStateCallRel_trans (first middle last : Option EvalState)
    (relations : evalStateCallRel first middle ∧ evalStateCallRel middle last) :
    evalStateCallRel first last := by
  cases first with
  | none => trivial
  | some first =>
    cases first with
    | evalDecs state => trivial
    | evalOracle first =>
      obtain ⟨middleState, rfl, generation, length, earlier⟩ := relations.1
      obtain ⟨lastState, lastEq, generation', length', earlier'⟩ := relations.2
      refine ⟨lastState, lastEq, generation'.trans generation, Nat.le_trans length length', ?_⟩
      intro i bound
      exact (earlier' i (by simpa [generation] using bound)).trans (earlier i bound)

/-- Successful calls preserve both oracle configuration stores and source
environment generations. -/
@[hol "cakeml/compiler/backend/proofs/source_to_flatProofScript.sml" "orac_forward_rel_def"]
def oracForwardRel {C : Type} (interp : Option (Value → Option (Config × C)))
    (before after : Option EvalState) : Prop :=
  oracConfigEnvsSubspt interp before after ∧ evalStateCallRel before after

@[hol "cakeml/compiler/backend/proofs/source_to_flatProofScript.sml" "orac_forward_rel_refl"]
theorem oracForwardRel_refl {C : Type} (interp : Option (Value → Option (Config × C)))
    (state : Option EvalState) : oracForwardRel interp state state :=
  ⟨oracConfigEnvsSubspt_refl interp state, evalStateCallRel_refl state⟩

@[hol "cakeml/compiler/backend/proofs/source_to_flatProofScript.sml" "orac_forward_rel_trans"]
theorem oracForwardRel_trans {C : Type} (interp : Option (Value → Option (Config × C)))
    (first middle last : Option EvalState)
    (relations : oracForwardRel interp first middle ∧ oracForwardRel interp middle last) :
    oracForwardRel interp first last :=
  ⟨oracConfigEnvsSubspt_trans interp first middle last ⟨relations.1.1, relations.2.1⟩,
    evalStateCallRel_trans first middle last ⟨relations.1.2, relations.2.2⟩⟩

/-- Canonical roundtrip for the imported global environment's finite maps. -/
theorem holFmapAsFiniteSupportWitness (env : GlobalEnv) :
    GlobalEnv.ofBroad (GlobalEnv.toBroad env) = env := GlobalEnv.holFmapAsFiniteSupportWitness env

/-- Source index ranges, including oracle configuration and stamp freshness. -/
@[hol "cakeml/compiler/backend/proofs/source_to_flatProofScript.sml" "idx_range_rel_def"
  (fmap_as_finite_support := [c, tys])]
def idxRangeRel {C : Type} (interp : Option (Value → Option (Config × C))) (genv : GlobalEnv)
    (nextType nextExn : Nat) (evalState : Option EvalState)
    (idxs : NextIndices × NextIndices × Set (Nat × IndexKind)) : Prop :=
  ∃ start finish final other,
    idxs = (start, finish, other) ∧
    (match srcOracNextCfg interp evalState with | none => True | some config => final = config.next) ∧
    idxPrev finish final ∧
    allDisjoint [idxBlock start finish, idxFinalBlock final, other, genvAllocatedIndices genv] ∧
    (∀ cn t, nextType ≤ t → ¬ ∃ key, genv.c.lookup key = some (.typeStamp cn t)) ∧
    (∀ cn, nextExn ≤ cn → ¬ ∃ key, genv.c.lookup key = some (.exnStamp cn))

/-- Advancing the beginning of a reserved block preserves its disjointness
from the future and allocated indices. -/
@[hol "cakeml/compiler/backend/proofs/source_to_flatProofScript.sml" "idx_range_shrink"
  (fmap_as_finite_support := [c, tys])]
theorem idxRangeRel_shrink {C : Type}
    (interp : Option (Value → Option (Config × C))) (genv : GlobalEnv)
    (nextType nextExn : Nat) (evalState : Option EvalState)
    (start next finish : NextIndices) (other : Set (Nat × IndexKind))
    (premises : idxRangeRel interp genv nextType nextExn evalState (start, finish, other) ∧
      idxPrev start next ∧ idxPrev next finish) :
    idxRangeRel interp genv nextType nextExn evalState (next, finish, other) := by
  obtain ⟨range, previous, _⟩ := premises
  obtain ⟨_, _, final, _, tuple, nextMatch, finalPrev, disjoint, types, exceptions⟩ := range
  cases tuple
  refine ⟨next, finish, final, other, rfl, nextMatch, finalPrev, ?_, types, exceptions⟩
  apply allDisjoint_subsets _ _ ⟨disjoint, .cons ?_ (.cons (fun _ h => h)
    (.cons (fun _ h => h) (.cons (fun _ h => h) .nil)))⟩
  intro ⟨i, kind⟩ member
  change (i, kind) ∈ idxBlock next finish at member
  change (i, kind) ∈ idxBlock start finish
  cases kind <;> simp only [idxBlock] at member ⊢
  · exact ⟨Nat.le_trans previous.1 member.1, member.2⟩
  · exact ⟨Nat.le_trans previous.2.1 member.1, member.2⟩
  · exact ⟨Nat.le_trans previous.2.2 member.1, member.2⟩

/-- Filling the next reserved variable slot advances the start of the
current block while preserving the source index-range invariant. -/
theorem idxRangeRel_fillSlot {C : Type}
    (interp : Option (Value → Option (Config × C))) (genv : GlobalEnv)
    (nextType nextExn : Nat) (evalState : Option EvalState)
    (start finish : NextIndices) (other : Set (Nat × IndexKind)) (value : FlatSem.Value)
    (range : idxRangeRel interp genv nextType nextExn evalState (start, finish, other))
    (empty : genv.v[start.vidx]? = some none) (fits : start.vidx + 1 ≤ finish.vidx) :
    idxRangeRel interp { genv with v := genv.v.set start.vidx (some value) }
      nextType nextExn evalState ({ start with vidx := start.vidx + 1 }, finish, other) := by
  obtain ⟨_, _, final, _, tuple, nextMatch, previous, disjoint, types, exceptions⟩ := range
  cases tuple
  refine ⟨_, _, final, other, rfl, nextMatch, previous, ?_, types, exceptions⟩
  rw [genvAllocatedIndices_fillSlot genv start.vidx value empty]
  apply allDisjoint_consume (idxBlock start finish)
    (idxBlock { start with vidx := start.vidx + 1 } finish) (idxFinalBlock final)
    other (genvAllocatedIndices genv) (start.vidx, .variable) disjoint
  · intro ⟨i, kind⟩ member
    change (i, kind) ∈ idxBlock { start with vidx := start.vidx + 1 } finish at member
    change (i, kind) ∈ idxBlock start finish
    cases kind <;> simp only [idxBlock, Set.mem_ofPred_eq] at member ⊢ <;> omega
  · change (start.vidx, .variable) ∈ idxBlock start finish
    simp only [idxBlock, Set.mem_ofPred_eq]
    omega
  · change ¬ (start.vidx, .variable) ∈ idxBlock { start with vidx := start.vidx + 1 } finish
    simp only [idxBlock, Set.mem_ofPred_eq]
    omega

/-- Restore the caller's reserved index block after an incremental Eval
step, retaining the current global allocation and final oracle configuration. -/
theorem idxRangeRel_restore {C : Type}
    (interp : Option (Value → Option (Config × C))) (oldGenv newGenv : GlobalEnv)
    (oldType oldExn nextType nextExn : Nat) (oldState newState : Option EvalState)
    (start finish innerStart innerFinish : NextIndices) (other : Set (Nat × IndexKind))
    (oldRange : idxRangeRel interp oldGenv oldType oldExn oldState (start, finish, other))
    (currentRange : idxRangeRel interp newGenv nextType nextExn newState
      (innerStart, innerFinish, idxBlock start finish ∪ other))
    (previous : idxPrev finish innerFinish) :
    idxRangeRel interp newGenv nextType nextExn newState (start, finish, other) := by
  obtain ⟨_, _, oldFinal, _, oldTuple, _, _, oldDisjoint, _, _⟩ := oldRange
  cases oldTuple
  obtain ⟨_, _, final, _, currentTuple, nextMatch, finalPrev, disjoint, types, exceptions⟩ := currentRange
  cases currentTuple
  have oldSeparate : ∀ key, key ∈ idxBlock start finish → key ∈ other → False := by
    intro key inBlock inOther
    have h := (allDisjoint_iff_bounded _).mp oldDisjoint 0 2 (by simp) (by simp) (by decide)
    have member : key ∈ idxBlock start finish ∩ other := ⟨inBlock, inOther⟩
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h
    rw [h] at member
    exact member
  refine ⟨start, finish, final, other, rfl, nextMatch, idxPrev_trans _ _ _ ⟨previous, finalPrev⟩,
    allDisjoint_restore _ _ _ _ _ disjoint oldSeparate, types, exceptions⟩

/-- Advancing the compiler's next configuration moves the old current block
into the reserved set and splits the old future range at the new counters.
Appending blank globals leaves allocated indices and stamp maps unchanged. -/
theorem idxRangeRel_advance {C : Type}
    (interp : Option (Value → Option (Config × C))) (genv : GlobalEnv)
    (nextType nextExn : Nat) (oldState newState : Option EvalState)
    (start finish : NextIndices) (other : Set (Nat × IndexKind))
    (config next : Config) (count : Nat)
    (range : idxRangeRel interp genv nextType nextExn oldState (start, finish, other))
    (currentCfg : srcOracNextCfg interp oldState = some config)
    (nextCfg : srcOracNextCfg interp newState = some next)
    (prev : idxPrev config.next next.next) :
    idxRangeRel interp { genv with v := genv.v ++ List.replicate count none } nextType nextExn newState
      (config.next, next.next, idxBlock start finish ∪ other) := by
  obtain ⟨_, _, final, _, tuple, finalCfg, _, disjoint, types, exceptions⟩ := range
  cases tuple
  simp [currentCfg] at finalCfg
  subst final
  refine ⟨config.next, next.next, next.next, idxBlock start finish ∪ other,
    rfl, ?_, idxPrev_refl _, ?_, types, exceptions⟩
  · simp [nextCfg]
  · rw [genvAllocatedIndices_append_none]
    apply allDisjoint_four_advance (idxBlock start finish) (idxFinalBlock config.next)
      other (genvAllocatedIndices genv) (idxBlock config.next next.next) (idxFinalBlock next.next)
      disjoint
    · intro ⟨i, kind⟩ member
      cases kind <;> exact member.1
    · intro ⟨i, kind⟩ member
      cases kind with
      | «variable» => exact Nat.le_trans prev.1 member
      | «type» => exact Nat.le_trans prev.2.1 member
      | «exception» => exact Nat.le_trans prev.2.2 member
    · intro ⟨i, kind⟩ block future
      cases kind <;> exact (Nat.not_le_of_gt block.2) future

/-- The original index-range invariant reserves the block of blank globals
needed for the next declaration. -/
@[hol "cakeml/compiler/backend/proofs/source_to_flatProofScript.sml" "idx_range_rel_v_REPLICATE_NONE"
  (fmap_as_finite_support := [c, tys])]
theorem idxRangeRel_blank {C : Type} (interp : Option (Value → Option (Config × C))) (genv : GlobalEnv)
    (nextType nextExn : Nat) (evalState : Option EvalState) (start finish : NextIndices)
    (other : Set (Nat × IndexKind)) (count : Nat)
    (premises : idxRangeRel interp genv nextType nextExn evalState (start, finish, other) ∧
      finIdxMatch genv.v.length finish (srcOracNextCfg interp evalState) ∧
      count + start.vidx ≤ finish.vidx) :
    ∃ pre post, genv.v = pre ++ (List.replicate count none ++ post) ∧ pre.length = start.vidx := by
  obtain ⟨range, lengthMatch, fits⟩ := premises
  obtain ⟨i, e, final, rest, tuple, nextMatch, previous, disjoint, _, _⟩ := range
  cases tuple
  have finishBound : finish.vidx ≤ genv.v.length := by
    cases cfg : srcOracNextCfg interp evalState with
    | none => simpa [cfg, finIdxMatch] using lengthMatch
    | some config =>
      have finalEq : final = config.next := by simpa [cfg] using nextMatch
      have finalLength : config.next.vidx = genv.v.length := by
        simpa [cfg, finIdxMatch] using lengthMatch
      simpa [finalEq, finalLength] using previous.1
  have rangeBound : start.vidx + count ≤ genv.v.length := by omega
  have separate := (allDisjoint_iff_bounded _).mp disjoint 0 3 (by simp) (by simp) (by decide)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at separate
  apply split_blank_slots genv.v start.vidx count rangeBound
  intro i low high
  cases slot : genv.v[i]?.getD none with
  | none => rfl
  | some value =>
    have reserved : (i, IndexKind.variable) ∈ idxBlock start finish := ⟨low, by omega⟩
    have allocated : (i, IndexKind.variable) ∈ genvAllocatedIndices genv := ⟨by omega, by simp [slot]⟩
    have impossible : (i, IndexKind.variable) ∈ (∅ : Set (Nat × IndexKind)) := by
      rw [← separate]
      exact ⟨reserved, allocated⟩
    exact impossible.elim

end OracleInvariant
end Flapjack.Compiler.Backend.SourceToFlat
