module

public import Flapjack.Compiler.Backend.WordElim.Proofs.Definitions
public import Flapjack.Compiler.Backend.WordElim.Proofs.StoreMemory
public import Flapjack.Compiler.Backend.Semantics.WordSem.Accessors
public import Flapjack.Compiler.Backend.Semantics.WordSem.Env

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

end Flapjack.Compiler.Backend.WordElim
