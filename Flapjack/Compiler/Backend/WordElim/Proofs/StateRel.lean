module

public import Flapjack.Compiler.Backend.WordElim.Proofs.Definitions
public import Flapjack.Compiler.Backend.WordElim.Proofs.StoreMemory
public import Flapjack.Compiler.Backend.WordElim.Proofs.Stacks
public import Flapjack.Compiler.Backend.Semantics.WordSem.Accessors
public import Flapjack.Compiler.Backend.Semantics.WordSem.Env
public import Flapjack.Compiler.Backend.Semantics.WordSem.Inst

@[expose] public section

/-!
# Field-projection lemmas of HOL `word_elimProof`'s `word_state_rel`

Counterpart of `cakeml/compiler/backend/proofs/word_elimProofScript.sml:534-568`
and `:618-634`: the accessor lemmas that read a field of the removed state `s`
through the relation and get the same value as from the original state `t`.
HOL's `wordSem$get_store`/`get_var`/`get_vars`/`get_fp_var`/`mem_load`/
`mem_load_32` are the tagged `WordSemStateFiniteExact` accessors; the relation is
the tagged `wordStateRel`, whose carrier is `WordSemStateFiniteExact` with the
canonical `HolFiniteMapExact` `fpRegs`/`store` fields.
-/

namespace Flapjack.Compiler.Backend.WordElim

namespace WordElimStateRelSupport

/-- Same-module canonical finite-support witness for the `fpRegs`/`store`
    fields named by the tagged accessor lemmas of this module. -/
theorem holFmapAsFiniteSupportWitness {width : Nat} [NeZero width] {C : Type} {F : Type} :
    (∀ (state : WordSemStateBroad width C F) (h : state.FiniteSupport),
        (WordSemStateBroad.ofBroad state h).toBroad = state) ∧
    (∀ state : WordSemStateFiniteExact width C F,
        WordSemStateBroad.ofBroad state.toBroad state.toBroad_finiteSupport = state) :=
  WordSemStateExact.holFmapAsFiniteSupportWitness

end WordElimStateRelSupport

/-- Exact HOL `word_state_rel_get_var` (`word_elimProofScript.sml:534-538`): the
    relation fixes the locals, so both states look up the same variable.  HOL's
    free variables are `reachable`, `s`, `t` and `v` in that order. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "word_state_rel_get_var"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem wordStateRel_getVar {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F) (v : Nat) :
    wordStateRel reachable s t →
      WordSemStateFiniteExact.getVar v t = WordSemStateFiniteExact.getVar v s := by
  intro h
  rw [wordStateRel] at h
  rcases h with ⟨hlocals, _, _, _⟩
  simp only [WordSemStateFiniteExact.getVar, hlocals]

/-- Exact HOL `word_state_rel_get_store` (`word_elimProofScript.sml:540-544`):
    the relation fixes the store, so both states read the same store entry. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "word_state_rel_get_store"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem wordStateRel_getStore {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F) (v : WordStoreHOL) :
    wordStateRel reachable s t →
      WordSemStateFiniteExact.getStore v t = WordSemStateFiniteExact.getStore v s := by
  intro h
  rw [wordStateRel] at h
  rcases h with ⟨_, _, hstore, _⟩
  simp only [WordSemStateFiniteExact.getStore, hstore]

/-- Exact HOL `word_state_rel_get_vars` (`word_elimProofScript.sml:546-551`): the
    relation fixes the locals, so both states look up every variable of a list
    the same way.  HOL's free variables are `reachable`, `s`, `t` and `vs`. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "word_state_rel_get_vars"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem wordStateRel_getVars {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F) (vs : List Nat) :
    wordStateRel reachable s t →
      WordSemStateFiniteExact.getVars vs t = WordSemStateFiniteExact.getVars vs s := by
  intro h
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      conv_lhs => rw [WordSemStateFiniteExact.getVars]
      conv_rhs => rw [WordSemStateFiniteExact.getVars]
      rw [wordStateRel_getVar reachable s t v h]
      rw [ih]

/-- Exact HOL `word_state_rel_get_fp_var` (`word_elimProofScript.sml:618-622`):
    the relation fixes the floating-point registers. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "word_state_rel_get_fp_var"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem wordStateRel_getFpVar {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F) (v : Nat) :
    wordStateRel reachable s t →
      WordSemStateFiniteExact.getFpVar v s = WordSemStateFiniteExact.getFpVar v t := by
  intro h
  rw [wordStateRel] at h
  rcases h with ⟨_, hfpRegs, _, _⟩
  simp only [WordSemStateFiniteExact.getFpVar, hfpRegs]

/-- Exact HOL `word_state_rel_mem_load` (`word_elimProofScript.sml:624-628`): the
    relation fixes the memory and its domain, so both states load the same
    value. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "word_state_rel_mem_load"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem wordStateRel_memLoad {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (addr : BitVec width) :
    wordStateRel reachable s t →
      WordSemStateFiniteExact.memLoad addr t = WordSemStateFiniteExact.memLoad addr s := by
  intro h
  rw [wordStateRel] at h
  rcases h with ⟨_, _, _, _, hmemory, hmdomain, _⟩
  simp only [WordSemStateFiniteExact.memLoad, hmemory, hmdomain]

/-- Exact HOL `word_state_rel_mem_load_32` (`word_elimProofScript.sml:630-634`):
    the relation fixes the memory, its domain and the endianness flag, so the
    32-bit load is the same.  HOL names the states `s` then `t`. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "word_state_rel_mem_load_32"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem wordStateRel_memLoad_32 {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (c : BitVec width) :
    wordStateRel reachable s t →
      memLoad32Exact s.memory s.mdomain s.be c = memLoad32Exact t.memory t.mdomain t.be c := by
  intro h
  rw [wordStateRel] at h
  rcases h with ⟨_, _, _, _, hmemory, hmdomain, _, _, _, _, _, _, _, _, _, _, hbe, _⟩
  simp only [hmemory, hmdomain, hbe]

/-- Exact HOL `word_state_rel_set_var` (`word_elimProofScript.sml:553-566`):
    updating one local in both states keeps the relation, provided the new
    value's location is already reachable.  HOL's conjunction premise is one
    hypothesis here. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "word_state_rel_set_var"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem wordStateRel_setVar {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (v : WordLocW width) (n : Nat) :
    (wordStateRel reachable s t ∧
      (match destWordLoc v with
        | none => (∅ : Set Nat)
        | some location => {location}) ⊆ sptDomainSet reachable) →
      wordStateRel reachable (WordSemStateFiniteExact.setVar n v s)
        (WordSemStateFiniteExact.setVar n v t) := by
  intro h
  rcases h with ⟨hrel, hsubset⟩
  rw [wordStateRel] at hrel ⊢
  rcases hrel with ⟨hlocals, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain,
    hpermute, hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler,
    hclock, htermdep, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize,
    hcodeRel, hdomain⟩
  have hlocals' : (WordSemStateFiniteExact.setVar n v t).locals =
      (WordSemStateFiniteExact.setVar n v s).locals := by
    simp [WordSemStateFiniteExact.setVar, hlocals]
  refine ⟨hlocals', hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain, hpermute,
    hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler, hclock,
    htermdep, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize, hcodeRel, ?_⟩
  intro x hx
  have hx' : x ∈ sptDomainSet (findLocState (WordSemStateFiniteExact.setVar n v s)) := hx
  have hunion := domain_findLocState (WordSemStateFiniteExact.setVar n v s)
  rw [hunion] at hx'
  have hinsert := getLocals_insert n v s.locals
  rcases hx' with ((hgl | hgs) | hgk) | hgm
  · rcases hinsert hgl with hgl | hgl
    · exact hdomain x (by
        show x ∈ sptDomainSet (findLocState s)
        rw [domain_findLocState s]
        exact Or.inl (Or.inl (Or.inl hgl)))
    · exact hsubset hgl
  · exact hdomain x (by
      show x ∈ sptDomainSet (findLocState s)
      rw [domain_findLocState s]
      exact Or.inl (Or.inl (Or.inr hgs)))
  · exact hdomain x (by
      show x ∈ sptDomainSet (findLocState s)
      rw [domain_findLocState s]
      exact Or.inl (Or.inr hgk))
  · exact hdomain x (by
      show x ∈ sptDomainSet (findLocState s)
      rw [domain_findLocState s]
      exact Or.inr hgm)

/-- Exact HOL `word_state_rel_set_var_word` (`word_elimProofScript.sml:569-574`):
    setting a word-valued local needs no reachability premise, because
    `dest_word_loc (Word w) = NONE`. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "word_state_rel_set_var_word"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem wordStateRel_setVar_word {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (n : Nat) (w : BitVec width) :
    wordStateRel reachable s t →
      wordStateRel reachable (WordSemStateFiniteExact.setVar n (.word w) s)
        (WordSemStateFiniteExact.setVar n (.word w) t) := by
  intro h
  refine wordStateRel_setVar reachable s t (.word w) n ⟨h, ?_⟩
  intro x hx
  simp at hx

/-- Exact HOL `word_state_rel_set_fp_var` (`word_elimProofScript.sml:600-606`):
    updating one floating-point register in both states keeps the relation.
    The state's domain does not change, so the reachability conjunct follows
    from the premise. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "word_state_rel_set_fp_var"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem wordStateRel_setFpVar {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (n : Nat) (v : BitVec 64) :
    wordStateRel reachable s t →
      wordStateRel reachable (WordSemStateFiniteExact.setFpVar n v s)
        (WordSemStateFiniteExact.setFpVar n v t) := by
  intro h
  rw [wordStateRel] at h ⊢
  rcases h with ⟨hlocals, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain,
    hpermute, hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler,
    hclock, htermdep, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize,
    hcodeRel, hdomain⟩
  have hfpRegs' : (WordSemStateFiniteExact.setFpVar n v t).fpRegs =
      (WordSemStateFiniteExact.setFpVar n v s).fpRegs := by
    simp [WordSemStateFiniteExact.setFpVar, hfpRegs]
  refine ⟨hlocals, hfpRegs', hstore, hstack, hmemory, hmdomain, hshMdomain, hpermute,
    hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler, hclock,
    htermdep, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize, hcodeRel, ?_⟩
  intro x hx
  have hx' : x ∈ sptDomainSet (findLocState (WordSemStateFiniteExact.setFpVar n v s)) := hx
  have hunion := domain_findLocState (WordSemStateFiniteExact.setFpVar n v s)
  rw [hunion] at hx'
  rcases hx' with ((hgl | hgs) | hgk) | hgm
  · exact hdomain x (by
      show x ∈ sptDomainSet (findLocState s)
      rw [domain_findLocState s]
      exact Or.inl (Or.inl (Or.inl hgl)))
  · exact hdomain x (by
      show x ∈ sptDomainSet (findLocState s)
      rw [domain_findLocState s]
      exact Or.inl (Or.inl (Or.inr hgs)))
  · exact hdomain x (by
      show x ∈ sptDomainSet (findLocState s)
      rw [domain_findLocState s]
      exact Or.inl (Or.inr hgk))
  · exact hdomain x (by
      show x ∈ sptDomainSet (findLocState s)
      rw [domain_findLocState s]
      exact Or.inr hgm)

/-- Exact HOL `word_state_rel_set_vars` (`word_elimProofScript.sml:577-598`):
    assigning a whole list of locals keeps the relation, provided every new
    value's location is reachable and the two lists have the same length.
    HOL's three conjuncts are ONE hypothesis; HOL's `BIGUNION (set (MAP ...))`
    is the pointwise existential over `values`. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "word_state_rel_set_vars"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem wordStateRel_setVars {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (values : List (WordLocW width)) (names : List Nat) :
    (wordStateRel reachable s t ∧
      {location | ∃ value ∈ values,
        location ∈ (match destWordLoc value with
          | none => (∅ : Set Nat)
          | some n => ({n} : Set Nat))} ⊆ sptDomainSet reachable ∧
      names.length = values.length) →
      wordStateRel reachable (WordSemStateFiniteExact.setVars names values s)
        (WordSemStateFiniteExact.setVars names values t) := by
  intro h
  rcases h with ⟨hrel, hsubset, hlen⟩
  revert values hsubset hlen
  induction names with
  | nil =>
      intro values hsubset hlen
      have hvalues : values = [] := List.eq_nil_of_length_eq_zero hlen.symm
      subst hvalues
      have hstate : ∀ state : WordSemStateFiniteExact width C F,
          WordSemStateFiniteExact.setVars [] [] state = state := by
        intro state
        cases state
        rfl
      rw [hstate, hstate]
      exact hrel
  | cons name names ih =>
      intro values hsubset hlen
      cases values with
      | nil => simp at hlen
      | cons value values =>
          have hhead : (match destWordLoc value with
              | none => (∅ : Set Nat)
              | some location => ({location} : Set Nat)) ⊆ sptDomainSet reachable := by
            intro location hlocation
            exact hsubset ⟨value, List.mem_cons_self, hlocation⟩
          have htail : {location | ∃ other ∈ values,
              location ∈ (match destWordLoc other with
                | none => (∅ : Set Nat)
                | some n => ({n} : Set Nat))} ⊆ sptDomainSet reachable := by
            rintro location ⟨other, hother, hlocation⟩
            exact hsubset ⟨other, List.mem_cons_of_mem value hother, hlocation⟩
          have hlen' : names.length = values.length := by
            simpa using hlen
          have htailrel := ih values htail hlen'
          have hrel' := wordStateRel_setVar reachable
            (WordSemStateFiniteExact.setVars names values s)
            (WordSemStateFiniteExact.setVars names values t) value name ⟨htailrel, hhead⟩
          have hstep : ∀ state : WordSemStateFiniteExact width C F,
              WordSemStateFiniteExact.setVars (name :: names) (value :: values) state =
                WordSemStateFiniteExact.setVar name value
                  (WordSemStateFiniteExact.setVars names values state) := by
            intro state
            cases state
            rfl
          rw [hstep s, hstep t]
          exact hrel'

/-- Exact HOL `word_state_rel_pop_env_NONE` (`word_elimProofScript.sml:801-806`):
    `pop_env` only inspects the stack, which the relation fixes. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "word_state_rel_pop_env_NONE"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem wordStateRel_popEnv_NONE {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F) :
    wordStateRel reachable s t →
      (WordSemStateFiniteExact.popEnv s = none ↔
        WordSemStateFiniteExact.popEnv t = none) := by
  intro h
  rw [wordStateRel] at h
  rcases h with ⟨_, _, _, hstack, _⟩
  simp only [WordSemStateFiniteExact.popEnv]
  rw [hstack]
  repeat' split
  all_goals simp

/-- Flapjack-only helper: after popping a frame, the collected location set of
    the popped state stays inside `reachable`, because the frame's two cut sets
    and the tail are all part of the original stack's location set. -/
theorem findLocState_popEnv_subset {width : Nat} [NeZero width] {C : Type} {F : Type}
    (state : WordSemStateFiniteExact width C F) (reachable : NumSet)
    (hdomain : ∀ x, sptMem x (findLocState state) → sptMem x reachable)
    (lsz : Option Nat) (e0 e : List (Nat × WordLocW width))
    (handler : Option (Nat × Nat × Nat)) (rest : List (WordSemStackFrame width))
    (shape : state.stack = .stackFrame lsz e0 e handler :: rest) (x : Nat)
    (hmem : sptMem x (findLocState { state with
      locals := sptUnion (sptFromAList e) (sptFromAList e0), stack := rest,
      localsSize := lsz })) :
    sptMem x reachable := by
  have hstackdom : sptDomainSet (getStack state.stack) ⊆ sptDomainSet reachable := by
    intro y hy
    exact hdomain y (by
      show y ∈ sptDomainSet (findLocState state)
      rw [domain_findLocState state]
      exact Or.inl (Or.inr hy))
  have hframe := getStack_hd_thm state.stack (sptDomainSet reachable) e e0 handler rest lsz
    ⟨hstackdom, shape⟩
  have hx : x ∈ sptDomainSet (findLocState { state with
      locals := sptUnion (sptFromAList e) (sptFromAList e0), stack := rest,
      localsSize := lsz }) := hmem
  rw [domain_findLocState] at hx
  rcases hx with ((hl | hst) | hk) | hm
  · exact hframe.1 hl
  · have hst' : x ∈ sptDomainSet (getStore state.store) := hst
    exact hdomain x (by
      show x ∈ sptDomainSet (findLocState state)
      rw [domain_findLocState state]
      exact Or.inl (Or.inl (Or.inr hst')))
  · exact hframe.2 hk
  · have hm' : x ∈ sptDomainSet (getMemory state.memory state.mdomain) := hm
    exact hdomain x (by
      show x ∈ sptDomainSet (findLocState state)
      rw [domain_findLocState state]
      exact Or.inr hm')

/-- Flapjack-only helper: the state `popEnv` returns when popping the head
    frame of a stack whose handler is empty. -/
def popEnvState {width : Nat} [NeZero width] {C : Type} {F : Type}
    (state : WordSemStateFiniteExact width C F) (lsz : Option Nat)
    (e0 e : List (Nat × WordLocW width)) (rest : List (WordSemStackFrame width)) :
    WordSemStateFiniteExact width C F :=
  { state with
    locals := sptUnion (sptFromAList e) (sptFromAList e0),
    stack := rest,
    localsSize := lsz }

/-- Flapjack-only helper: the state `popEnv` returns when the popped frame
    installs a handler. -/
def popEnvStateHandler {width : Nat} [NeZero width] {C : Type} {F : Type}
    (state : WordSemStateFiniteExact width C F) (lsz : Option Nat)
    (e0 e : List (Nat × WordLocW width)) (rest : List (WordSemStackFrame width))
    (n : Nat) : WordSemStateFiniteExact width C F :=
  { state with
    locals := sptUnion (sptFromAList e) (sptFromAList e0),
    stack := rest,
    localsSize := lsz,
    handler := n }

/-- Exact HOL `word_state_rel_pop_env` (`word_elimProofScript.sml:808-817`):
    when `pop_env` succeeds on the first state it succeeds on the second with
    the same returned fields, and the relation carries over.  HOL binds
    `reachable s t s1 l1 l2`; `l1`/`l2` are unused vacuous HOL variables of
    independent types, so they are omitted here (documented in the reviewer
    note). -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "word_state_rel_pop_env"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem wordStateRel_popEnv {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (s1 : WordSemStateFiniteExact width C F) :
    wordStateRel reachable s t →
      WordSemStateFiniteExact.popEnv s = some s1 →
        ∃ t1, WordSemStateFiniteExact.popEnv t = some t1 ∧
          wordStateRel reachable s1 t1 := by
  intro hrel hpop
  rw [wordStateRel] at hrel
  rcases hrel with ⟨_, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain,
    hpermute, hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler,
    hclock, htermdep, hbe, hffi, _, hstackMax, hstackLimit, hstackSize,
    hcodeRel, hdomain⟩
  unfold WordSemStateFiniteExact.popEnv at hpop ⊢
  rw [hstack]
  cases hs : s.stack with
  | nil =>
      rw [hs] at hpop
      simp at hpop
  | cons frame rest =>
      rw [hs] at hpop
      cases hf : frame with
      | stackFrame lsz e0 e handler =>
          rw [hf] at hpop
          cases hh : handler with
          | none =>
              rw [hh] at hpop
              simp only [Option.some.injEq] at hpop
              subst hpop
              let t1 : WordSemStateFiniteExact width C F := popEnvState t lsz e0 e rest
              refine ⟨t1, ?_, ?_⟩
              · rfl
              · change wordStateRel reachable (popEnvState s lsz e0 e rest) t1
                rw [wordStateRel]
                refine ⟨rfl, hfpRegs, hstore, rfl, hmemory, hmdomain, hshMdomain,
                  hpermute, hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun,
                  hhandler, hclock, htermdep, hbe, hffi, rfl, hstackMax, hstackLimit,
                  hstackSize, hcodeRel, ?_⟩
                intro x hx
                exact findLocState_popEnv_subset s reachable hdomain lsz e0 e handler rest
                  (by rw [hs, hf]) x hx
          | some triple =>
              obtain ⟨n, l1, l2⟩ := triple
              rw [hh] at hpop
              simp only [Option.some.injEq] at hpop
              subst hpop
              let t1 : WordSemStateFiniteExact width C F :=
                popEnvStateHandler t lsz e0 e rest n
              refine ⟨t1, ?_, ?_⟩
              · rfl
              · change wordStateRel reachable (popEnvStateHandler s lsz e0 e rest n) t1
                rw [wordStateRel]
                refine ⟨rfl, hfpRegs, hstore, rfl, hmemory, hmdomain, hshMdomain,
                  hpermute, hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun,
                  rfl, hclock, htermdep, hbe, hffi, rfl, hstackMax, hstackLimit,
                  hstackSize, hcodeRel, ?_⟩
                intro x hx
                exact findLocState_popEnv_subset s reachable hdomain lsz e0 e handler rest
                  (by rw [hs, hf]) x hx

/-- Flapjack-only helper: the state `jumpExc` returns for a frame with a
    handler. -/
def jumpExcState {width : Nat} [NeZero width] {C : Type} {F : Type}
    (state : WordSemStateFiniteExact width C F) (handler : Nat) (lsz : Option Nat)
    (e0 e : List (Nat × WordLocW width)) (rest : List (WordSemStackFrame width)) :
    WordSemStateFiniteExact width C F :=
  { state with
    handler := handler,
    locals := sptUnion (sptFromAList e) (sptFromAList e0),
    stack := rest,
    localsSize := lsz }

/-- Flapjack-only helper: after `jumpExc`, the collected location set stays
    inside `reachable`, because the frame comes from the last `count` frames of
    the stack and its two cut sets plus the tail are part of that stack. -/
theorem findLocState_jumpExc_subset {width : Nat} [NeZero width] {C : Type} {F : Type}
    (state : WordSemStateFiniteExact width C F) (reachable : NumSet)
    (hdomain : ∀ x, sptMem x (findLocState state) → sptMem x reachable)
    (count handler : Nat) (lsz : Option Nat) (e0 e : List (Nat × WordLocW width))
    (n l1 l2 : Nat) (rest : List (WordSemStackFrame width))
    (shape : wordSemLastN count state.stack =
      .stackFrame lsz e0 e (some (n, l1, l2)) :: rest) (x : Nat)
    (hmem : sptMem x (findLocState (jumpExcState state handler lsz e0 e rest))) :
    sptMem x reachable := by
  have hstackdom : sptDomainSet (getStack state.stack) ⊆ sptDomainSet reachable := by
    intro y hy
    exact hdomain y (by
      show y ∈ sptDomainSet (findLocState state)
      rw [domain_findLocState state]
      exact Or.inl (Or.inr hy))
  have hlastn : sptDomainSet (getStack (wordSemLastN count state.stack)) ⊆
      sptDomainSet reachable := by
    intro y hy
    exact hstackdom (getStack_LASTN state.stack count hy)
  have hframe := getStack_hd_thm (wordSemLastN count state.stack) (sptDomainSet reachable)
    e e0 (some (n, l1, l2)) rest lsz ⟨hlastn, shape⟩
  have hx : x ∈ sptDomainSet (findLocState (jumpExcState state handler lsz e0 e rest)) := hmem
  rw [domain_findLocState] at hx
  rcases hx with ((hl | hst) | hk) | hm
  · exact hframe.1 hl
  · have hst' : x ∈ sptDomainSet (getStore state.store) := hst
    exact hdomain x (by
      show x ∈ sptDomainSet (findLocState state)
      rw [domain_findLocState state]
      exact Or.inl (Or.inl (Or.inr hst')))
  · exact hframe.2 hk
  · have hm' : x ∈ sptDomainSet (getMemory state.memory state.mdomain) := hm
    exact hdomain x (by
      show x ∈ sptDomainSet (findLocState state)
      rw [domain_findLocState state]
      exact Or.inr hm')

/-- Exact HOL `word_state_rel_jump_exc` (`word_elimProofScript.sml:819-834`):
    when `jump_exc` succeeds on the first state it succeeds on the second with
    the same two returned numbers, and the relation carries over. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "word_state_rel_jump_exc"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem wordStateRel_jumpExc {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (s1 : WordSemStateFiniteExact width C F) (l1 l2 : Nat) :
    wordStateRel reachable s t →
      WordSemStateFiniteExact.jumpExc s = some (s1, l1, l2) →
        ∃ t1, WordSemStateFiniteExact.jumpExc t = some (t1, l1, l2) ∧
          wordStateRel reachable s1 t1 := by
  intro hrel hjump
  rw [wordStateRel] at hrel
  rcases hrel with ⟨_, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain,
    hpermute, hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler,
    hclock, htermdep, hbe, hffi, _, hstackMax, hstackLimit, hstackSize,
    hcodeRel, hdomain⟩
  unfold WordSemStateFiniteExact.jumpExc at hjump ⊢
  rw [hhandler, hstack]
  by_cases hcond : s.handler < s.stack.length
  · rw [ite_eq_left hcond] at hjump ⊢
    cases hlastn : wordSemLastN (s.handler + 1) s.stack with
    | nil =>
        rw [hlastn] at hjump
        simp at hjump
    | cons frame rest =>
        rw [hlastn] at hjump
        cases hf : frame with
        | stackFrame lsz e0 e handler =>
            rw [hf] at hjump
            cases hh : handler with
            | none =>
                rw [hh] at hjump
                simp at hjump
            | some triple =>
                obtain ⟨n, m1, m2⟩ := triple
                rw [hh] at hjump
                simp only [Option.some.injEq, Prod.mk.injEq] at hjump
                obtain ⟨hs1, hl1, hl2⟩ := hjump
                subst hs1 hl1 hl2
                refine ⟨jumpExcState t n lsz e0 e rest, rfl, ?_⟩
                change wordStateRel reachable (jumpExcState s n lsz e0 e rest)
                  (jumpExcState t n lsz e0 e rest)
                rw [wordStateRel]
                refine ⟨rfl, hfpRegs, hstore, rfl, hmemory, hmdomain, hshMdomain,
                  hpermute, hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun,
                  rfl, hclock, htermdep, hbe, hffi, rfl, hstackMax, hstackLimit,
                  hstackSize, hcodeRel, ?_⟩
                intro x hx
                exact findLocState_jumpExc_subset s reachable hdomain
                  (s.handler + 1) n lsz e0 e n m1 m2 rest (by rw [hlastn, hf, hh]) x hx
  · rw [ite_eq_right hcond] at hjump
    simp at hjump

/-- Flapjack-only helper: the state `gc` returns. -/
def gcState {width : Nat} [NeZero width] {C : Type} {F : Type}
    (state : WordSemStateFiniteExact width C F) (stack : List (WordSemStackFrame width))
    (memory : BitVec width → WordLocW width)
    (store : HolFiniteMapExact WordStoreHOL (WordLocW width)) :
    WordSemStateFiniteExact width C F :=
  { state with
    stack := stack,
    store := store,
    memory := memory }

/-- Flapjack-only helper: after `gc`, the collected location set stays inside
    `reachable`, using `gc_no_new_locs`'s three inclusions. -/
theorem findLocState_gc_subset {width : Nat} [NeZero width] {C : Type} {F : Type}
    (state : WordSemStateFiniteExact width C F) (reachable : NumSet)
    (hdomain : ∀ x, sptMem x (findLocState state) → sptMem x reachable)
    (stack : List (WordSemStackFrame width)) (memory : BitVec width → WordLocW width)
    (store : HolFiniteMapExact WordStoreHOL (WordLocW width))
    (hstack : sptDomainSet (getStack stack) ⊆ sptDomainSet (getStack state.stack))
    (hmemory : sptDomainSet (getMemory memory state.mdomain) ⊆
      sptDomainSet (getMemory state.memory state.mdomain))
    (hstore : sptDomainSet (getStore store) ⊆ sptDomainSet (getStore state.store))
    (x : Nat) (hmem : sptMem x (findLocState (gcState state stack memory store))) :
    sptMem x reachable := by
  have hx : x ∈ sptDomainSet (findLocState (gcState state stack memory store)) := hmem
  rw [domain_findLocState] at hx
  rcases hx with ((hl | hst) | hk) | hm
  · exact hdomain x (by
      show x ∈ sptDomainSet (findLocState state)
      rw [domain_findLocState state]
      exact Or.inl (Or.inl (Or.inl hl)))
  · exact hdomain x (by
      show x ∈ sptDomainSet (findLocState state)
      rw [domain_findLocState state]
      exact Or.inl (Or.inl (Or.inr (hstore hst))))
  · exact hdomain x (by
      show x ∈ sptDomainSet (findLocState state)
      rw [domain_findLocState state]
      exact Or.inl (Or.inr (hstack hk)))
  · exact hdomain x (by
      show x ∈ sptDomainSet (findLocState state)
      rw [domain_findLocState state]
      exact Or.inr (hmemory hm))

/-- Exact HOL `word_state_rel_gc` (`word_elimProofScript.sml:836-850`): when the
    collector succeeds on the first state and never adds locations, it succeeds
    on the second with the relation carried over.  HOL's conjunction premise is
    one hypothesis here. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "word_state_rel_gc"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem wordStateRel_gc {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (s1 : WordSemStateFiniteExact width C F) :
    (wordStateRel reachable s t ∧ gcNoNewLocs s.gcFun) →
      WordSemStateFiniteExact.gc s = some s1 →
        ∃ t1, WordSemStateFiniteExact.gc t = some t1 ∧
          wordStateRel reachable s1 t1 := by
  intro h hgc
  rcases h with ⟨hrel, hnonew⟩
  rw [wordStateRel] at hrel
  rcases hrel with ⟨hlocals, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain,
    hpermute, hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler,
    hclock, htermdep, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize,
    hcodeRel, hdomain⟩
  unfold WordSemStateFiniteExact.gc at hgc
  dsimp only at hgc
  cases hfun : s.gcFun (wordSemEncStack s.stack, s.memory, s.mdomain, s.store) with
  | none =>
      rw [hfun] at hgc
      dsimp only at hgc
      simp at hgc
  | some result =>
      obtain ⟨wl, m, st⟩ := result
      rw [hfun] at hgc
      dsimp only at hgc
      cases hdec : wordSemDecStack wl s.stack with
      | none =>
          rw [hdec] at hgc
          dsimp only at hgc
          simp at hgc
      | some stack =>
          rw [hdec] at hgc
          dsimp only at hgc
          simp only [Option.some.injEq] at hgc
          subst hgc
          have hfunT : t.gcFun (wordSemEncStack t.stack, t.memory, t.mdomain, t.store) =
              some (wl, m, st) := by
            have hcopy := hfun
            rw [← hstack, ← hmemory, ← hmdomain, ← hstore, ← hgcFun] at hcopy
            exact hcopy
          have hdecT : wordSemDecStack wl t.stack = some stack := by
            have hcopy := hdec
            rw [← hstack] at hcopy
            exact hcopy
          have hgcT : WordSemStateFiniteExact.gc t = some (gcState t stack m st) := by
            unfold WordSemStateFiniteExact.gc
            dsimp only
            rw [hfunT]
            dsimp only
            rw [hdecT]
            rfl
          refine ⟨gcState t stack m st, hgcT, ?_⟩
          change wordStateRel reachable (gcState s stack m st) (gcState t stack m st)
          rw [wordStateRel]
          refine ⟨hlocals, hfpRegs, rfl, rfl, rfl, hmdomain, hshMdomain, hpermute,
            hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler,
            hclock, htermdep, hbe, hffi, hlocalsSize, hstackMax, hstackLimit,
            hstackSize, hcodeRel, ?_⟩
          obtain ⟨h1, h2, h3⟩ :=
            hnonew s.stack s.memory s.mdomain s.store wl m st stack ⟨hfun, hdec⟩
          intro x hx
          exact findLocState_gc_subset s reachable hdomain stack m st
            (by
              intro y hy
              exact h1 y hy)
            (by
              intro y hy
              exact h2 y hy)
            (by
              intro y hy
              exact h3 y hy) x hx

/-- Flapjack-only helper: `the_words` over a mapped list depends only on the
    pointwise values. -/
theorem theWords_map_congr {width : Nat} [NeZero width] {C : Type} {F : Type}
    (s1 s2 : WordSemStateFiniteExact width C F) :
    ∀ (exps : List (WordLangExpHOL (BitVec width))),
      (∀ e ∈ exps, WordSemStateFiniteExact.wordExp s2 e =
        WordSemStateFiniteExact.wordExp s1 e) →
      theWords (exps.map fun e => WordSemStateFiniteExact.wordExp s2 e) =
        theWords (exps.map fun e => WordSemStateFiniteExact.wordExp s1 e) := by
  intro exps
  induction exps with
  | nil =>
      intro _
      rfl
  | cons head tail ih =>
      intro hpoint
      simp only [List.map_cons, theWords]
      rw [hpoint head List.mem_cons_self]
      rw [ih (by
        intro e he
        exact hpoint e (List.mem_cons_of_mem head he))]

/-- Exact HOL `word_state_rel_word_exp` (`word_elimProofScript.sml:608-616`):
    the relation fixes every field `word_exp` reads, so both states evaluate an
    expression identically.  HOL's `recInduct word_exp_ind` is the
    `WordLangExpHOL.rec` recursor here, with the nested-list motive for `op`'s
    argument list. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "word_state_rel_word_exp"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem wordStateRel_wordExp {width : Nat} [NeZero width] {C : Type} {F : Type}
    (s1 : WordSemStateFiniteExact width C F) (exp : WordLangExpHOL (BitVec width))
    (s2 : WordSemStateFiniteExact width C F) (reachable : NumSet) :
    wordStateRel reachable s1 s2 →
      WordSemStateFiniteExact.wordExp s2 exp = WordSemStateFiniteExact.wordExp s1 exp :=
  WordLangExpHOL.rec
    (motive_1 := fun e => wordStateRel reachable s1 s2 →
      WordSemStateFiniteExact.wordExp s2 e = WordSemStateFiniteExact.wordExp s1 e)
    (motive_2 := fun es => ∀ e ∈ es, wordStateRel reachable s1 s2 →
      WordSemStateFiniteExact.wordExp s2 e = WordSemStateFiniteExact.wordExp s1 e)
    (fun _ _ => by
      simp only [WordSemStateFiniteExact.wordExp])
    (fun name hrel => by
      simp only [WordSemStateFiniteExact.wordExp]
      exact wordStateRel_getVar reachable s1 s2 name hrel)
    (fun store hrel => by
      simp only [WordSemStateFiniteExact.wordExp]
      exact wordStateRel_getStore reachable s1 s2 store hrel)
    (fun address ih hrel => by
      simp only [WordSemStateFiniteExact.wordExp]
      rw [ih hrel]
      cases hvalue : WordSemStateFiniteExact.wordExp s1 address with
      | none => rfl
      | some value =>
          cases value with
          | word w =>
              simp only [wordStateRel_memLoad reachable s1 s2 w hrel]
          | loc block offset => rfl)
    (fun operator args ih hrel => by
      have hmap := theWords_map_congr s1 s2 args (fun e he => ih e he hrel)
      simp only [WordSemStateFiniteExact.wordExp]
      rw [List.attach_map_val, List.attach_map_val]
      rw [hmap])
    (fun operator left right ihl ihr hrel => by
      simp only [WordSemStateFiniteExact.wordExp]
      rw [ihl hrel, ihr hrel])
    (fun e he => by
      simp at he)
    (fun head tail ihHead ihTail e he => by
      rcases List.mem_cons.mp he with rfl | hmem
      · exact ihHead
      · exact ihTail e hmem)
    exp

/-- Exact HOL `word_state_rel_assign_NONE` (`word_elimProofScript.sml:649-656`):
    `assign` fails exactly when `word_exp` does, and the relation fixes `word_exp`,
    so both states fail together.  HOL's free variables are `reg`, `exp`, `s`,
    `reachable` and `t` in that order. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "word_state_rel_assign_NONE"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem wordStateRel_assign_NONE {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reg : Nat) (exp : WordLangExpHOL (BitVec width))
    (s : WordSemStateFiniteExact width C F) (reachable : NumSet)
    (t : WordSemStateFiniteExact width C F) :
    wordStateRel reachable s t →
      (WordSemStateFiniteExact.assign reg exp s = none ↔
        WordSemStateFiniteExact.assign reg exp t = none) := by
  intro hrel
  have hword : WordSemStateFiniteExact.wordExp t exp =
      WordSemStateFiniteExact.wordExp s exp :=
    wordStateRel_wordExp s exp t reachable hrel
  simp only [WordSemStateFiniteExact.assign]
  rw [hword]
  cases hw : WordSemStateFiniteExact.wordExp s exp with
  | none => simp
  | some w => simp

/-- Exact HOL `word_state_rel_inst_NONE` (`word_elimProofScript.sml:658-681`):
    `inst` fails exactly when one of its operand reads fails, and the relation
    fixes every read it performs, so both states fail together.  HOL's free
    variables are `reachable`, `s`, `t` and `i` in that order.  HOL's
    `Cases_on i >> fs[] >> every_case_tac` case split over the five instruction
    forms and their operand reads is the explicit `repeat' split` here. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "word_state_rel_inst_NONE"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem wordStateRel_inst_NONE {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (i : WordLangInst (BitVec width)) :
    wordStateRel reachable s t →
      (WordSemStateFiniteExact.inst i s = none ↔
        WordSemStateFiniteExact.inst i t = none) := by
  intro hrel
  have hassign : ∀ reg exp,
      WordSemStateFiniteExact.assign reg exp s = none ↔
        WordSemStateFiniteExact.assign reg exp t = none :=
    fun reg exp => wordStateRel_assign_NONE reg exp s reachable t hrel
  have hword : ∀ exp,
      WordSemStateFiniteExact.wordExp t exp = WordSemStateFiniteExact.wordExp s exp :=
    fun exp => wordStateRel_wordExp s exp t reachable hrel
  have hvar : ∀ v, WordSemStateFiniteExact.getVar v t = WordSemStateFiniteExact.getVar v s :=
    fun v => wordStateRel_getVar reachable s t v hrel
  have hvars : ∀ vs,
      WordSemStateFiniteExact.getVars vs t = WordSemStateFiniteExact.getVars vs s :=
    fun vs => wordStateRel_getVars reachable s t vs hrel
  have hload : ∀ a,
      WordSemStateFiniteExact.memLoad a t = WordSemStateFiniteExact.memLoad a s :=
    fun a => wordStateRel_memLoad reachable s t a hrel
  have hfp : ∀ v,
      WordSemStateFiniteExact.getFpVar v t = WordSemStateFiniteExact.getFpVar v s :=
    fun v => (wordStateRel_getFpVar reachable s t v hrel).symm
  rw [wordStateRel] at hrel
  obtain ⟨_, _, _, _, hmemory, hmdomain, _, _, _, _, _, _, _, _, _, _, hbe, _, _, _, _,
    _, _, _⟩ := hrel
  unfold WordSemStateFiniteExact.inst WordSemStateFiniteExact.memStore
  simp only [hword, hvar, hvars, hload, hfp, hmemory, hmdomain, hbe]
  repeat' split
  all_goals
    first
    | exact hassign _ _
    | exact iff_of_false (Option.some_ne_none _) (Option.some_ne_none _)
    | exact Iff.rfl
    | simp_all

/-- Flapjack-only helper for `wordStateRel_inst_SOME`: a variable read that
    yields a location gives a location already in `reachable`, from the
    relation's domain conjunct and `domain_get_locals_lookup`. -/
private theorem destWordLoc_getVar_subset_reachable {width : Nat} [NeZero width]
    {C : Type} {F : Type} (reachable : NumSet)
    (s t : WordSemStateFiniteExact width C F) {v : Nat} {x : WordLocW width}
    (hrel : wordStateRel reachable s t)
    (h : WordSemStateFiniteExact.getVar v s = some x) :
    (match destWordLoc x with
      | none => (∅ : Set Nat)
      | some location => ({location} : Set Nat)) ⊆ sptDomainSet reachable := by
  rw [wordStateRel] at hrel
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdomain⟩ := hrel
  cases x with
  | word w => simp
  | loc block offset =>
      intro location hmember
      simp only [destWordLoc_loc, Set.mem_singleton_iff] at hmember
      subst location
      have hlook : sptLookup v s.locals = some (.loc block offset) := by
        simpa only [WordSemStateFiniteExact.getVar] using h
      have hmem : sptMem block (getLocals s.locals) :=
        (domainGetLocalsLookup block s.locals).mpr ⟨v, offset, hlook⟩
      exact hdomain block (by
        show block ∈ sptDomainSet (findLocState s)
        rw [domain_findLocState s]
        exact Or.inl (Or.inl (Or.inl hmem)))

/-- Flapjack-only helper for `wordStateRel_inst_SOME`: a memory load that
    yields a location gives a location already in `reachable`, from the
    relation's domain conjunct and `domain_get_memory`. -/
private theorem destWordLoc_memLoad_subset_reachable {width : Nat} [NeZero width]
    {C : Type} {F : Type} (reachable : NumSet)
    (s t : WordSemStateFiniteExact width C F) {a : BitVec width} {x : WordLocW width}
    (hrel : wordStateRel reachable s t)
    (h : WordSemStateFiniteExact.memLoad a s = some x) :
    (match destWordLoc x with
      | none => (∅ : Set Nat)
      | some location => ({location} : Set Nat)) ⊆ sptDomainSet reachable := by
  rw [wordStateRel] at hrel
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdomain⟩ := hrel
  cases x with
  | word w => simp
  | loc block offset =>
      intro location hmember
      simp only [destWordLoc_loc, Set.mem_singleton_iff] at hmember
      subst location
      simp only [WordSemStateFiniteExact.memLoad] at h
      split at h
      · rename_i hmdom
        simp only [Option.some.injEq] at h
        have hmem : sptMem block (getMemory s.memory s.mdomain) :=
          (domain_getMemory s.memory s.mdomain block).mpr
            ⟨a, offset, hmdom, h⟩
        exact hdomain block (by
          show block ∈ sptDomainSet (findLocState s)
          rw [domain_findLocState s]
          exact Or.inr hmem)
      · simp at h

/-- Flapjack-only helper for `wordStateRel_inst_SOME`: replacing a memory cell
    by a value whose locations are already reachable keeps the relation.  The
    memory location set only shrinks when the new value is a `Word`, so
    `get_memory_update` bounds the new domain by the old one plus the new
    value's block. -/
theorem wordStateRel_memUpdate {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (k : BitVec width) (v : WordLocW width)
    (hrel : wordStateRel reachable s t)
    (hsub : (match destWordLoc v with
      | none => (∅ : Set Nat)
      | some location => ({location} : Set Nat)) ⊆ sptDomainSet reachable) :
    wordStateRel reachable
      { s with memory := fun a => if a = k then v else s.memory a }
      { t with memory := fun a => if a = k then v else t.memory a } := by
  rw [wordStateRel] at hrel ⊢
  rcases hrel with ⟨hlocals, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain,
    hpermute, hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler,
    hclock, htermdep, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize,
    hcodeRel, hdomain⟩
  refine ⟨hlocals, hfpRegs, hstore, hstack, ?_, hmdomain, hshMdomain, hpermute,
    hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler, hclock,
    htermdep, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize, hcodeRel, ?_⟩
  · simp only [hmemory]
  · intro n hn
    have hn' : n ∈ sptDomainSet (findLocState
        { s with memory := fun a => if a = k then v else s.memory a }) := hn
    rw [domain_findLocState] at hn'
    rcases hn' with ((hgl | hgs) | hgk) | hgm
    · exact hdomain n (by
        show n ∈ sptDomainSet (findLocState s)
        rw [domain_findLocState s]
        exact Or.inl (Or.inl (Or.inl hgl)))
    · exact hdomain n (by
        show n ∈ sptDomainSet (findLocState s)
        rw [domain_findLocState s]
        exact Or.inl (Or.inl (Or.inr hgs)))
    · exact hdomain n (by
        show n ∈ sptDomainSet (findLocState s)
        rw [domain_findLocState s]
        exact Or.inl (Or.inr hgk))
    · have hupd := (getMemory_update k v s.memory s.mdomain) hgm
      rcases hupd with hold | hnew
      · exact hdomain n (by
          show n ∈ sptDomainSet (findLocState s)
          rw [domain_findLocState s]
          exact Or.inr hold)
      · exact hsub hnew

/-- Flapjack-only helper for the byte and 32-bit stores: replacing a memory
    cell by a `Word` in both states, with the same function in both, keeps the
    relation; the right memory is expressed through `s.memory` because the
    byte-store helpers rewrite equal memories first. -/
private theorem wordStateRel_memWordUpdateSame {width : Nat} [NeZero width]
    {C : Type} {F : Type} (reachable : NumSet)
    (s t : WordSemStateFiniteExact width C F)
    (k : BitVec width) (w : BitVec width)
    (hrel : wordStateRel reachable s t) :
    wordStateRel reachable
      { s with memory := fun a => if a = k then .word w else s.memory a }
      { t with memory := fun a => if a = k then .word w else s.memory a } := by
  have hfields := hrel
  rw [wordStateRel] at hfields
  obtain ⟨_, _, _, _, hmemory, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    hfields
  simpa only [hmemory] using
    wordStateRel_memUpdate reachable s t k (.word w) hrel (by simp)

/-- Flapjack-only helper for `wordStateRel_inst_SOME`'s byte store: a
    successful `mem_store_byte_aux` on both states writes the same `Word` at
    the aligned address, so the relation is preserved. -/
private theorem wordStateRel_memStoreByteAux {width : Nat} [NeZero width]
    {C : Type} {F : Type} (reachable : NumSet)
    (s t : WordSemStateFiniteExact width C F)
    (address : BitVec width) (byte : BitVec 8)
    {m1 m2 : BitVec width → WordLocW width}
    (hrel : wordStateRel reachable s t)
    (hs : memStoreByteAuxExact s.memory s.mdomain s.be address byte = some m1)
    (ht : memStoreByteAuxExact t.memory t.mdomain t.be address byte = some m2) :
    wordStateRel reachable { s with memory := m1 } { t with memory := m2 } := by
  have hfields := hrel
  rw [wordStateRel] at hfields
  obtain ⟨_, _, _, _, hmemory, hmdomain, _, _, _, _, _, _, _, _, _, _, hbe, _, _, _, _,
    _, _, _⟩ := hfields
  rw [hmemory, hmdomain, hbe] at ht
  unfold memStoreByteAuxExact at hs ht
  rw [hs] at ht
  simp only [Option.some.injEq] at ht
  subst m2
  cases hlook : s.memory (riscvByteAlignHOL address) with
  | loc block offset =>
      simp only [hlook] at hs
      simp at hs
  | word v =>
      by_cases hdom : s.mdomain (riscvByteAlignHOL address) = true
      · simp [hlook, hdom] at hs
        subst m1
        exact wordStateRel_memWordUpdateSame reachable s t _ _ hrel
      · simp only [hlook, hdom] at hs
        simp at hs

/-- Flapjack-only helper for `wordStateRel_inst_SOME`'s 32-bit store: a
    successful `mem_store_32` on both states writes the same `Word` at the
    aligned address, so the relation is preserved. -/
private theorem wordStateRel_memStore32 {width : Nat} [NeZero width]
    {C : Type} {F : Type} (reachable : NumSet)
    (s t : WordSemStateFiniteExact width C F)
    (address : BitVec width) (hw : BitVec 32)
    {m1 m2 : BitVec width → WordLocW width}
    (hrel : wordStateRel reachable s t)
    (hs : memStore32Exact s.memory s.mdomain s.be address hw = some m1)
    (ht : memStore32Exact t.memory t.mdomain t.be address hw = some m2) :
    wordStateRel reachable { s with memory := m1 } { t with memory := m2 } := by
  have hfields := hrel
  rw [wordStateRel] at hfields
  obtain ⟨_, _, _, _, hmemory, hmdomain, _, _, _, _, _, _, _, _, _, _, hbe, _, _, _, _,
    _, _, _⟩ := hfields
  rw [hmemory, hmdomain, hbe] at ht
  unfold memStore32Exact at hs ht
  rw [hs] at ht
  simp only [Option.some.injEq] at ht
  subst m2
  by_cases halign : riscvAlignedHOL 2 address
  · cases hlook : s.memory (riscvByteAlignHOL address) with
    | loc block offset =>
        simp only [halign, hlook] at hs
        simp at hs
    | word v =>
        by_cases hdom : s.mdomain (riscvByteAlignHOL address) = true
        · simp [halign, hlook, hdom] at hs
          subst m1
          exact wordStateRel_memWordUpdateSame reachable s t _ _ hrel
        · simp only [halign, hlook, hdom] at hs
          simp at hs
  · simp only [halign] at hs
    simp at hs

/-- Flapjack-only helper for `wordStateRel_inst_SOME`: a successful `mem_store`
    on both states, with the same value whose locations are reachable, keeps
    the relation. -/
private theorem wordStateRel_memStore {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (address : BitVec width) (value : WordLocW width)
    {s1 t1 : WordSemStateFiniteExact width C F}
    (hrel : wordStateRel reachable s t)
    (hsub : (match destWordLoc value with
      | none => (∅ : Set Nat)
      | some location => ({location} : Set Nat)) ⊆ sptDomainSet reachable)
    (hs : WordSemStateFiniteExact.memStore address value s = some s1)
    (ht : WordSemStateFiniteExact.memStore address value t = some t1) :
    wordStateRel reachable s1 t1 := by
  have hfields := hrel
  rw [wordStateRel] at hfields
  obtain ⟨_, _, _, _, hmemory, hmdomain, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _⟩ := hfields
  unfold WordSemStateFiniteExact.memStore at hs ht
  split at hs
  · rename_i hsdom
    split at ht
    · rename_i htdom
      simp only [Option.some.injEq] at hs ht
      subst s1
      subst t1
      exact wordStateRel_memUpdate reachable s t address value hrel hsub
    · rename_i htdom
      rw [hmdomain] at htdom
      exact absurd hsdom htdom
  · simp at hs

local macro "instClose" hs:ident ht:ident hrel:ident : tactic =>
    `(tactic| (
  repeat' split at $hs:ident
  all_goals simp_all
  all_goals
    repeat' (first
      | rcases $ht:ident with ⟨_, $ht:ident⟩)
  all_goals
    subst_vars
    repeat' (first
      | apply wordStateRel_setVar_word
      | apply wordStateRel_setFpVar)
    exact $hrel))

local macro "instUnfold" hs:ident ht:ident
    lemmas:Lean.Parser.Tactic.simpLemma,* : tactic =>
    `(tactic| (
  simp only [WordSemStateFiniteExact.inst] at $hs:ident
  simp only [WordSemStateFiniteExact.inst] at $ht:ident
  try simp only [$lemmas,*] at $ht:ident))

/-- `Option.map WordLocW.word` never yields a `Loc`, which is how `word_exp`
    rules out a location result for `Op` and `Shift`.  Untagged helper for
    `wordStateRel_wordExp_loc_reachable`. -/
theorem mapWordLocWord_ne_loc {width : Nat} [NeZero width]
    (o : Option (BitVec width)) (block offset : Nat) :
    Option.map WordLocW.word o ≠ some (.loc block offset) := by
  cases o with
  | none => simp
  | some w => simp

/-- Auxiliary for `wordStateRel_assign_SOME`: every location that `word_exp`
    can return is already in `reachable`.  HOL proves this inline from
    `domain_get_locals_lookup`, `domain_get_store` and `domain_get_memory`
    after `Cases_on exp`; the case split is explicit here. -/
theorem wordStateRel_wordExp_loc_reachable {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (exp : WordLangExpHOL (BitVec width)) (block offset : Nat) :
    wordStateRel reachable s t →
      WordSemStateFiniteExact.wordExp s exp = some (.loc block offset) →
        sptMem block reachable := by
  intro hrel hloc
  rw [wordStateRel] at hrel
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdomain⟩ := hrel
  have hfind : sptMem block (findLocState s) := by
    cases exp with
    | const w => simp [WordSemStateFiniteExact.wordExp] at hloc
    | var v =>
        simp only [WordSemStateFiniteExact.wordExp] at hloc
        simp only [WordSemStateFiniteExact.getVar] at hloc
        have hmem : sptMem block (getLocals s.locals) :=
          (domainGetLocalsLookup block s.locals).mpr ⟨v, offset, hloc⟩
        simp [findLocState, sptMem_sptUnion, hmem]
    | lookup name =>
        simp only [WordSemStateFiniteExact.wordExp] at hloc
        simp only [WordSemStateFiniteExact.getStore] at hloc
        have hmem : sptMem block (getStore s.store) :=
          (domain_getStore block s.store).mpr ⟨name, offset, hloc⟩
        simp [findLocState, sptMem_sptUnion, hmem]
    | load address =>
        simp only [WordSemStateFiniteExact.wordExp] at hloc
        cases hw : WordSemStateFiniteExact.wordExp s address with
        | none => simp [hw] at hloc
        | some v =>
            cases v with
            | loc b o => simp [hw] at hloc
            | word w =>
                simp only [hw, WordSemStateFiniteExact.memLoad] at hloc
                by_cases hmd : s.mdomain w = true
                · simp [hmd] at hloc
                  have hmem : sptMem block (getMemory s.memory s.mdomain) :=
                    (domain_getMemory s.memory s.mdomain block).mpr ⟨w, offset, hmd, hloc⟩
                  simp [findLocState, sptMem_sptUnion, hmem]
                · simp [hmd] at hloc
    | op operator args =>
        simp only [WordSemStateFiniteExact.wordExp] at hloc
        cases hws : theWords
            (args.attach.map fun ⟨e, _⟩ => WordSemStateFiniteExact.wordExp s e) with
        | none =>
            simp only [hws] at hloc
            simp at hloc
        | some ws =>
            simp only [hws] at hloc
            exact absurd hloc (mapWordLocWord_ne_loc (wordOpHOL operator ws) block offset)
    | shift sh e1 e2 =>
        simp only [WordSemStateFiniteExact.wordExp] at hloc
        split at hloc
        · rename_i w w1 h1 h2
          exact absurd hloc (mapWordLocWord_ne_loc (wordShiftHOL sh w w1.toNat) block offset)
        · simp at hloc
  exact hdomain block hfind

/-- Exact HOL `word_state_rel_assign_SOME` (`word_elimProofScript.sml:685-733`):
    a successful `assign` in both states keeps the relation.  HOL's free
    variables are `reachable`, `s`, `t`, `reg`, `exp`, `s1` and `t1` in that
    order.  The two states evaluate `exp` identically, so both write the same
    value; a `Word` value leaves the domain alone, and a `Loc` value is
    reachable because `word_exp` only returns locations already in `reachable`. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "word_state_rel_assign_SOME"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem wordStateRel_assign_SOME {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (reg : Nat) (exp : WordLangExpHOL (BitVec width))
    (s1 t1 : WordSemStateFiniteExact width C F) :
    wordStateRel reachable s t →
      (hassign : WordSemStateFiniteExact.assign reg exp s = some s1 ∧
        WordSemStateFiniteExact.assign reg exp t = some t1) →
          wordStateRel reachable s1 t1 := by
  intro hrel hassign
  obtain ⟨hs, ht⟩ := hassign
  have hword := wordStateRel_wordExp s exp t reachable hrel
  simp only [WordSemStateFiniteExact.assign] at hs ht
  rw [hword] at ht
  cases hw : WordSemStateFiniteExact.wordExp s exp with
  | none =>
      simp only [hw] at hs
      simp at hs
  | some v =>
      simp only [hw] at hs ht
      cases v with
      | word w =>
          obtain rfl := Option.some.inj hs
          obtain rfl := Option.some.inj ht
          exact wordStateRel_setVar_word reachable s t reg w hrel
      | loc block offset =>
          obtain rfl := Option.some.inj hs
          obtain rfl := Option.some.inj ht
          have hmem : sptMem block reachable :=
            wordStateRel_wordExp_loc_reachable reachable s t exp block offset hrel hw
          refine wordStateRel_setVar reachable s t (.loc block offset) reg ⟨hrel, ?_⟩
          intro x hx
          simp only [destWordLoc, Set.mem_singleton_iff] at hx
          subst x
          exact hmem

/-- Exact HOL `word_state_rel_inst_SOME` (`word_elimProofScript.sml:737-800`):
    a successful instruction on both states keeps the relation.  The proof is
    HOL's `Cases_on i` over the instruction forms: assignments use
    `word_state_rel_assign_SOME`, word and floating-point writes use
    `word_state_rel_set_var_word`/`word_state_rel_set_fp_var`, loads use
    `word_state_rel_set_var` with the loaded location's reachability, and
    memory writes use `wordStateRel_memUpdate`.  Length: the theorem is 322
    lines including this docstring against HOL's 64 lines (5.0x); the
    untagged helpers and local macros used here add 246 lines (568 total,
    8.9x). -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "word_state_rel_inst_SOME"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem wordStateRel_inst_SOME {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (i : WordLangInst (BitVec width))
    (s1 t1 : WordSemStateFiniteExact width C F) :
    wordStateRel reachable s t →
      (WordSemStateFiniteExact.inst i s = some s1 ∧
        WordSemStateFiniteExact.inst i t = some t1) →
          wordStateRel reachable s1 t1 := by
  intro hrel hinst
  obtain ⟨hs, ht⟩ := hinst
  have hword : ∀ exp, WordSemStateFiniteExact.wordExp t exp =
      WordSemStateFiniteExact.wordExp s exp :=
    fun exp => wordStateRel_wordExp s exp t reachable hrel
  have hvar : ∀ v, WordSemStateFiniteExact.getVar v t =
      WordSemStateFiniteExact.getVar v s :=
    fun v => wordStateRel_getVar reachable s t v hrel
  have hvars : ∀ vs, WordSemStateFiniteExact.getVars vs t =
      WordSemStateFiniteExact.getVars vs s :=
    fun vs => wordStateRel_getVars reachable s t vs hrel
  have hload : ∀ a, WordSemStateFiniteExact.memLoad a t =
      WordSemStateFiniteExact.memLoad a s :=
    fun a => wordStateRel_memLoad reachable s t a hrel
  have hfp : ∀ v, WordSemStateFiniteExact.getFpVar v t =
      WordSemStateFiniteExact.getFpVar v s :=
    fun v => (wordStateRel_getFpVar reachable s t v hrel).symm
  have hfields := hrel
  rw [wordStateRel] at hfields
  rcases hfields with ⟨_, _, _, _, hmemory, hmdomain, _, _, _, _, _, _, _, _, _, _, hbe,
    _, _, _, _, _, _, _⟩
  cases i with
  | skip =>
      instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
            hbe
      simp only [Option.some.injEq] at hs ht
      subst s1
      subst t1
      exact hrel
  | const r w =>
      instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
            hbe
      exact wordStateRel_assign_SOME reachable s t r (.const w) s1 t1 hrel ⟨hs, ht⟩
  | arith a =>
      cases a with
      | binop bop r1 r2 ri =>
          instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
            hbe
          exact wordStateRel_assign_SOME reachable s t r1 _ s1 t1 hrel ⟨hs, ht⟩
      | shift sh r1 r2 ri =>
          instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
            hbe
          exact wordStateRel_assign_SOME reachable s t r1 _ s1 t1 hrel ⟨hs, ht⟩
      | div r1 r2 r3 =>
          instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
            hbe
          instClose hs ht hrel
      | addCarry r1 r2 r3 r4 =>
          instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
            hbe
          instClose hs ht hrel
      | addOverflow r1 r2 r3 r4 =>
          instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
            hbe
          instClose hs ht hrel
      | subOverflow r1 r2 r3 r4 =>
          instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
            hbe
          instClose hs ht hrel
      | longMul r1 r2 r3 r4 =>
          instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
            hbe
          instClose hs ht hrel
      | longDiv r1 r2 r3 r4 r5 =>
          instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
            hbe
          instClose hs ht hrel
  | mem op r addr =>
      cases addr with
      | addr a offset =>
        cases op with
        | load =>
            instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
              hbe
            cases hw : WordSemStateFiniteExact.wordExp s
                (.op .add [.var a, .const offset]) with
            | none =>
                simp only [hw] at hs
                simp at hs
            | some v =>
                cases v with
                | loc block off =>
                    simp only [hw] at hs
                    simp at hs
                | word w =>
                    cases hm : WordSemStateFiniteExact.memLoad w s with
                    | none =>
                        simp only [hw, hm] at hs
                        simp at hs
                    | some x =>
                        have hsub :=
                          destWordLoc_memLoad_subset_reachable reachable s t hrel hm
                        simp only [hw, hm] at hs ht
                        simp only [Option.some.injEq] at hs ht
                        subst s1
                        subst t1
                        exact wordStateRel_setVar reachable s t x r ⟨hrel, hsub⟩
        | load8 =>
            instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
              hbe
            instClose hs ht hrel
        | load16 =>
            simp only [WordSemStateFiniteExact.inst] at hs
            simp at hs
        | load32 =>
            instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
              hbe
            instClose hs ht hrel
        | store =>
            instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
              hbe
            cases hw : WordSemStateFiniteExact.wordExp s
                (.op .add [.var a, .const offset]) with
            | none =>
                simp only [hw] at hs
                simp at hs
            | some v =>
                cases v with
                | loc block off =>
                    simp only [hw] at hs
                    simp at hs
                | word w =>
                    cases hv : WordSemStateFiniteExact.getVar r s with
                    | none =>
                        simp only [hw, hv] at hs
                        simp at hs
                    | some value =>
                        have hsub := destWordLoc_getVar_subset_reachable
                          reachable s t hrel hv
                        cases hm : WordSemStateFiniteExact.memStore w value s with
                        | none =>
                            simp only [hw, hv, hm] at hs
                            simp at hs
                        | some s' =>
                            cases hmt : WordSemStateFiniteExact.memStore w value t with
                            | none =>
                                simp only [hw, hv, hmt] at ht
                                simp at ht
                            | some t' =>
                                have hrel' := wordStateRel_memStore reachable s t w
                                  value hrel hsub hm hmt
                                simp only [hw, hv, hm, hmt] at hs ht
                                simp only [Option.some.injEq] at hs ht
                                subst s1
                                subst t1
                                exact hrel'
        | store8 =>
            simp only [WordSemStateFiniteExact.inst] at hs ht
            simp only [hword, hvar] at ht
            cases hw : WordSemStateFiniteExact.wordExp s
                (.op .add [.var a, .const offset]) with
            | none =>
                simp only [hw] at hs
                simp at hs
            | some v =>
                cases v with
                | loc block off =>
                    simp only [hw] at hs
                    simp at hs
                | word w =>
                    cases hv : WordSemStateFiniteExact.getVar r s with
                    | none =>
                        simp only [hw, hv] at hs
                        simp at hs
                    | some value =>
                        cases value with
                        | word wv =>
                            cases hm : memStoreByteAuxExact s.memory s.mdomain s.be
                                w (wv.setWidth 8) with
                            | none =>
                                simp only [hw, hv, hm] at hs
                                simp at hs
                            | some m1 =>
                                cases hmt : memStoreByteAuxExact t.memory t.mdomain
                                    t.be w (wv.setWidth 8) with
                                | none =>
                                    simp only [hw, hv, hmt] at ht
                                    simp at ht
                                | some m2 =>
                                    have hrel' := wordStateRel_memStoreByteAux
                                      reachable s t w (wv.setWidth 8) hrel hm hmt
                                    simp only [hw, hv, hm, hmt] at hs ht
                                    simp only [Option.some.injEq] at hs ht
                                    subst s1
                                    subst t1
                                    exact hrel'
                        | loc block off =>
                            simp only [hw, hv] at hs
                            simp at hs
        | store16 =>
            simp only [WordSemStateFiniteExact.inst] at hs
            simp at hs
        | store32 =>
            simp only [WordSemStateFiniteExact.inst] at hs ht
            simp only [hword, hvar] at ht
            cases hw : WordSemStateFiniteExact.wordExp s
                (.op .add [.var a, .const offset]) with
            | none =>
                simp only [hw] at hs
                simp at hs
            | some v =>
                cases v with
                | loc block off =>
                    simp only [hw] at hs
                    simp at hs
                | word w =>
                    cases hv : WordSemStateFiniteExact.getVar r s with
                    | none =>
                        simp only [hw, hv] at hs
                        simp at hs
                    | some value =>
                        cases value with
                        | word wv =>
                            cases hm : memStore32Exact s.memory s.mdomain s.be
                                w (wv.setWidth 32) with
                            | none =>
                                simp only [hw, hv, hm] at hs
                                simp at hs
                            | some m1 =>
                                cases hmt : memStore32Exact t.memory t.mdomain
                                    t.be w (wv.setWidth 32) with
                                | none =>
                                    simp only [hw, hv, hmt] at ht
                                    simp at ht
                                | some m2 =>
                                    have hrel' := wordStateRel_memStore32
                                      reachable s t w (wv.setWidth 32) hrel hm hmt
                                    simp only [hw, hv, hm, hmt] at hs ht
                                    simp only [Option.some.injEq] at hs ht
                                    subst s1
                                    subst t1
                                    exact hrel'
                        | loc block off =>
                            simp only [hw, hv] at hs
                            simp at hs
  | fp f =>
      cases f with
      | fpLess r d1 d2 =>
          instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
            hbe
          instClose hs ht hrel
      | fpLessEqual r d1 d2 =>
          instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
            hbe
          instClose hs ht hrel
      | fpEqual r d1 d2 =>
          instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
            hbe
          instClose hs ht hrel
      | fpAbs d1 d2 =>
          instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
            hbe
          instClose hs ht hrel
      | fpNeg d1 d2 =>
          instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
            hbe
          instClose hs ht hrel
      | fpSqrt d1 d2 =>
          instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
            hbe
          instClose hs ht hrel
      | fpAdd d1 d2 d3 =>
          instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
            hbe
          instClose hs ht hrel
      | fpSub d1 d2 d3 =>
          instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
            hbe
          instClose hs ht hrel
      | fpMul d1 d2 d3 =>
          instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
            hbe
          instClose hs ht hrel
      | fpDiv d1 d2 d3 =>
          instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
            hbe
          instClose hs ht hrel
      | fpFma d1 d2 d3 =>
          instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
            hbe
          instClose hs ht hrel
      | fpMov d1 d2 =>
          instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
            hbe
          instClose hs ht hrel
      | fpMovToReg r1 r2 d =>
          instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
            hbe
          instClose hs ht hrel
      | fpMovFromReg d r1 r2 =>
          instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
            hbe
          instClose hs ht hrel
      | fpToInt d1 d2 =>
          instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
            hbe
          instClose hs ht hrel
      | fpFromInt d1 d2 =>
          instUnfold hs ht hword, hvar, hvars, hload, hfp, hmemory, hmdomain,
            hbe
          instClose hs ht hrel

/-- Flapjack-only helper for `word_state_rel_alloc`: flushing both states to
    the empty stack, locals and store keeps the relation. -/
private theorem wordStateRel_flushState_true {width : Nat} [NeZero width]
    {C : Type} {F : Type} (reachable : NumSet)
    (s t : WordSemStateFiniteExact width C F)
    (hrel : wordStateRel reachable s t) :
    wordStateRel reachable (WordSemStateFiniteExact.flushState true s)
      (WordSemStateFiniteExact.flushState true t) := by
  have hfields := hrel
  rw [wordStateRel] at hfields ⊢
  rcases hfields with ⟨hlocals, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain,
    hpermute, hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler,
    hclock, htermdep, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize,
    hcodeRel, hdomain⟩
  refine ⟨rfl, hfpRegs, rfl, rfl, hmemory, hmdomain, hshMdomain, hpermute, hcompile,
    hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler, hclock, htermdep, hbe,
    hffi, rfl, hstackMax, hstackLimit, hstackSize, hcodeRel, ?_⟩
  intro n hn
  have hn' : n ∈ sptDomainSet
      (findLocState (WordSemStateFiniteExact.flushState true s)) := hn
  rw [domain_findLocState] at hn'
  dsimp only [WordSemStateFiniteExact.flushState] at hn'
  rcases hn' with ((hgl | hgs) | hgk) | hgm
  · have hmem : sptMem n (Spt.ln : NumSet) :=
      (sptDomainSet_mem (Spt.ln : NumSet) n).mp hgl
    simp at hmem
  · exfalso
    obtain ⟨k, n1, hk⟩ :=
      (domain_getStore n
        (HolFiniteMapExact.empty : HolFiniteMapExact WordStoreHOL (WordLocW width))).mp hgs
    simp [HolFiniteMapExact.empty] at hk
  · have hmem : sptMem n (Spt.ln : NumSet) :=
      (sptDomainSet_mem (Spt.ln : NumSet) n).mp hgk
    simp at hmem
  · exact hdomain n (by
      show n ∈ sptDomainSet (findLocState s)
      rw [domain_findLocState s]
      exact Or.inr hgm)

/-- Flapjack-only helper for `word_state_rel_alloc`: the `alloc` state built by
    `set_store AllocSize` and `push_env` keeps the relation, using
    `get_store_update` and `stack_list_rearrange_lemma` for the location set. -/
private theorem wordStateRel_allocPushState {width : Nat} [NeZero width]
    {C : Type} {F : Type} (reachable : NumSet)
    (s t : WordSemStateFiniteExact width C F)
    (c : BitVec width) (names : WordLangCutsetsHOL)
    (e1 e2 : Spt (WordLocW width))
    (hrel : wordStateRel reachable s t)
    (he1 : e1 = sptInter s.locals names.1)
    (he2 : e2 = sptInter s.locals names.2) :
    wordStateRel reachable
      (WordSemStateFiniteExact.pushEnv (e1, e2) none
        (WordSemStateFiniteExact.setStore .allocSize (.word c) s))
      (WordSemStateFiniteExact.pushEnv (e1, e2) none
        (WordSemStateFiniteExact.setStore .allocSize (.word c) t)) := by
  have hfields := hrel
  rw [wordStateRel] at hfields
  rcases hfields with ⟨hlocals, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain,
    hpermute, hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler,
    hclock, htermdep, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize,
    hcodeRel, hdomain⟩
  have hlocalsDom : ∀ x, sptMem x (getLocals s.locals) → sptMem x reachable := by
    intro x hx
    exact hdomain x (by
      show x ∈ sptDomainSet (findLocState s)
      rw [domain_findLocState s]
      exact Or.inl (Or.inl (Or.inl hx)))
  have hstackDom : ∀ x, sptMem x (getStack s.stack) → sptMem x reachable := by
    intro x hx
    exact hdomain x (by
      show x ∈ sptDomainSet (findLocState s)
      rw [domain_findLocState s]
      exact Or.inl (Or.inr hx))
  have hnewStackSub := stackListRearrangeLemma s (fun x => sptMem x reachable)
    names.2 none s.localsSize names.1 ⟨hlocalsDom, hstackDom⟩
  rw [wordStateRel]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | assumption
    | (simp only [WordSemStateFiniteExact.pushEnv, WordSemStateFiniteExact.setStore,
        hlocals, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain, hpermute,
        hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler, hclock,
        htermdep, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize]
       done)
    | (simpa only [WordSemStateFiniteExact.pushEnv,
        WordSemStateFiniteExact.setStore] using hcodeRel)
    | (intro n hn
       have hn' : n ∈ sptDomainSet (findLocState
           (WordSemStateFiniteExact.pushEnv (e1, e2) none
             (WordSemStateFiniteExact.setStore .allocSize (.word c) s))) := hn
       rw [domain_findLocState] at hn'
       dsimp only [WordSemStateFiniteExact.pushEnv,
         WordSemStateFiniteExact.setStore] at hn'
       rcases hn' with ((hgl | hgs) | hgk) | hgm
       · exact hlocalsDom n ((sptDomainSet_mem (getLocals s.locals) n).mp hgl)
       · have hsupd := (getStore_update s.store .allocSize (.word c)) hgs
         rcases hsupd with hold | hnew
         · exact hdomain n (by
             show n ∈ sptDomainSet (findLocState s)
             rw [domain_findLocState s]
             exact Or.inl (Or.inl (Or.inr hold)))
         · simp [destWordLoc] at hnew
       · have hgk' : n ∈ sptDomainSet (getStack (WordSemStackFrame.stackFrame
             s.localsSize (sptToAList (sptInter s.locals names.1))
             (wordSemEnvToList (sptInter s.locals names.2) s.permute).1 none
             :: s.stack)) := by
           simpa only [he1, he2] using hgk
         exact hnewStackSub hgk'
       · exact hdomain n (by
           show n ∈ sptDomainSet (findLocState s)
           rw [domain_findLocState s]
           exact Or.inr hgm))

/-- Exact HOL `word_state_rel_alloc` (`word_elimProofScript.sml:853-929`):
    when `alloc` succeeds with a non-error result on the first related state, it
    returns the same result on the second with a related state, and the result's
    locations are reachable.  HOL's explicit quantifiers are `reachable s t res
    c n s1`; the relation, non-error and `gc_no_new_locs` premises are one
    conjunction hypothesis.  Length: the theorem is 142 lines including
    docstring against HOL's 77 lines (853-929, 1.8x); its two untagged helpers
    add 115 lines (257 total, 3.3x). -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "word_state_rel_alloc"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem wordStateRel_alloc {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (res : Option (WordSemResult width)) (c : BitVec width)
    (n : WordLangCutsetsHOL) (s1 : WordSemStateFiniteExact width C F) :
    (wordStateRel reachable s t ∧ res ≠ some .error ∧ gcNoNewLocs s.gcFun) →
      WordSemStateFiniteExact.alloc c n s = (res, s1) →
        ∃ t1, WordSemStateFiniteExact.alloc c n t = (res, t1) ∧
          wordStateRel reachable s1 t1 ∧
          (destResultLoc res : Set Nat) ⊆ sptDomainSet reachable := by
  intro hprem halloc
  rcases hprem with ⟨hrel, hresErr, hgcNoNew⟩
  have hfields := hrel
  rw [wordStateRel] at hfields
  rcases hfields with ⟨hlocals, _⟩
  cases hc1 : wordSemCutNames n.1 s.locals with
  | none =>
      have hcutS : wordSemCutEnvs n s.locals = none := by
        simp only [wordSemCutEnvs, hc1]
      simp only [WordSemStateFiniteExact.alloc, hcutS, Prod.mk.injEq] at halloc
      exfalso
      exact hresErr halloc.1.symm
  | some e1 =>
      cases hc2 : wordSemCutNames n.2 s.locals with
      | none =>
          have hcutS : wordSemCutEnvs n s.locals = none := by
            simp only [wordSemCutEnvs, hc1, hc2]
          simp only [WordSemStateFiniteExact.alloc, hcutS, Prod.mk.injEq] at halloc
          exfalso
          exact hresErr halloc.1.symm
      | some e2 =>
          have hcutS : wordSemCutEnvs n s.locals = some (e1, e2) := by
            simp only [wordSemCutEnvs, hc1, hc2]
          have he1 : e1 = sptInter s.locals n.1 := by
            unfold wordSemCutNames at hc1
            split at hc1
            · simp only [Option.some.injEq] at hc1
              exact hc1.symm
            · simp at hc1
          have he2 : e2 = sptInter s.locals n.2 := by
            unfold wordSemCutNames at hc2
            split at hc2
            · simp only [Option.some.injEq] at hc2
              exact hc2.symm
            · simp at hc2
          have hcutT : wordSemCutEnvs n t.locals = some (e1, e2) := by
            rw [hlocals]
            exact hcutS
          let sState := WordSemStateFiniteExact.pushEnv (e1, e2) none
            (WordSemStateFiniteExact.setStore .allocSize (.word c) s)
          let tState := WordSemStateFiniteExact.pushEnv (e1, e2) none
            (WordSemStateFiniteExact.setStore .allocSize (.word c) t)
          have hpushRel : wordStateRel reachable sState tState :=
            wordStateRel_allocPushState reachable s t c n e1 e2 hrel he1 he2
          have hgcNoNewState : gcNoNewLocs sState.gcFun := by
            simpa only [sState, WordSemStateFiniteExact.pushEnv,
              WordSemStateFiniteExact.setStore] using hgcNoNew
          have hsalloc : WordSemStateFiniteExact.alloc c n s = (res, s1) := halloc
          simp only [WordSemStateFiniteExact.alloc, hcutS] at hsalloc
          cases hgcS : WordSemStateFiniteExact.gc sState with
          | none =>
              simp only [sState] at hgcS
              simp only [hgcS] at hsalloc
              simp only [Prod.mk.injEq] at hsalloc
              exfalso
              exact hresErr hsalloc.1.symm
          | some x =>
              simp only [sState] at hgcS
              have hgcPair := wordStateRel_gc reachable sState tState x
                ⟨hpushRel, hgcNoNewState⟩ hgcS
              rcases hgcPair with ⟨y, hgcT, hrelXY⟩
              simp only [tState] at hgcT
              simp only [hgcS] at hsalloc
              cases hpopX : WordSemStateFiniteExact.popEnv x with
              | none =>
                  simp only [hpopX, Prod.mk.injEq] at hsalloc
                  exfalso
                  exact hresErr hsalloc.1.symm
              | some sx =>
                  have hpopPair := wordStateRel_popEnv reachable x y sx hrelXY hpopX
                  rcases hpopPair with ⟨ty, hpopY, hrelPop⟩
                  simp only [hpopX] at hsalloc
                  cases hgetX : WordSemStateFiniteExact.getStore .allocSize sx with
                  | none =>
                      simp only [hgetX, Prod.mk.injEq] at hsalloc
                      exfalso
                      exact hresErr hsalloc.1.symm
                  | some w =>
                      have hgetY : WordSemStateFiniteExact.getStore .allocSize ty =
                          some w := by
                        rw [wordStateRel_getStore reachable sx ty .allocSize hrelPop]
                        exact hgetX
                      have hhas : WordSemStateFiniteExact.hasSpace w sx =
                          WordSemStateFiniteExact.hasSpace w ty := by
                        simp only [WordSemStateFiniteExact.hasSpace,
                          wordStateRel_getStore reachable sx ty .nextFree hrelPop,
                          wordStateRel_getStore reachable sx ty .triggerGC hrelPop]
                      simp only [hgetX] at hsalloc
                      cases hhasS : WordSemStateFiniteExact.hasSpace w sx with
                      | none =>
                          simp only [hhasS, Prod.mk.injEq] at hsalloc
                          exfalso
                          exact hresErr hsalloc.1.symm
                      | some b =>
                          cases b with
                          | true =>
                              simp only [hhasS, Prod.mk.injEq] at hsalloc
                              rcases hsalloc with ⟨hresEq, hs1Eq⟩
                              have htalloc : WordSemStateFiniteExact.alloc c n t =
                                  (none, ty) := by
                                simp only [WordSemStateFiniteExact.alloc, hcutT, hgcT,
                                  hpopY, hgetY, hhas.symm, hhasS]
                              obtain rfl : res = none := hresEq.symm
                              obtain rfl : s1 = sx := hs1Eq.symm
                              refine ⟨ty, htalloc, hrelPop, ?_⟩
                              simp [destResultLoc]
                          | false =>
                              simp only [hhasS, Prod.mk.injEq] at hsalloc
                              rcases hsalloc with ⟨hresEq, hs1Eq⟩
                              have htalloc : WordSemStateFiniteExact.alloc c n t =
                                  (some .notEnoughSpace,
                                    WordSemStateFiniteExact.flushState true ty) := by
                                simp only [WordSemStateFiniteExact.alloc, hcutT, hgcT,
                                  hpopY, hgetY, hhas.symm, hhasS]
                              obtain rfl : res = some .notEnoughSpace := hresEq.symm
                              obtain rfl : s1 =
                                  WordSemStateFiniteExact.flushState true sx := hs1Eq.symm
                              have hrelFlush := wordStateRel_flushState_true reachable
                                sx ty hrelPop
                              refine ⟨WordSemStateFiniteExact.flushState true ty,
                                htalloc, hrelFlush, ?_⟩
                              simp [destResultLoc]

end Flapjack.Compiler.Backend.WordElim
