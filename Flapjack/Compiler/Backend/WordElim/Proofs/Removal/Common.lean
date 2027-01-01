module

public import Flapjack.Compiler.Backend.WordElim.Proofs.StateRel
public import Flapjack.Misc.Sptree.DeleteLaws
public import Flapjack.Compiler.Backend.WordElim.Proofs.Vars
public import Flapjack.Compiler.Backend.WordElim.Proofs.ConstWrites
public import Flapjack.Compiler.Backend.WordElim.Proofs.Analysis
public import Flapjack.Compiler.Backend.Semantics.WordSem.EvaluateInd
public import Flapjack.Compiler.Backend.Semantics.WordSem.Props.EvaluateConsts
public import Flapjack.Compiler.Backend.Semantics.WordSem.Props.NoInstallEvaluate
public import Flapjack.Compiler.Backend.Semantics.WordSem.Props.StateLaws

@[expose] public section

/-!
# Shared state-relation helpers for `word_elimProof`'s `word_removal_lemma`

The statement and case-by-case proof obligation of HOL
`word_removal_lemma` (`word_elimProofScript.sml:931-1601`), together with the
untagged relation-preservation helpers shared by its cases.  `removalPost` is
the induction motive body; the case files prove one lemma per HOL `Resume`
case and the assembly applies the tagged `evaluate_ind`.
-/

namespace Flapjack.Compiler.Backend.WordElim

/-- The result of `word_removal_lemma` as a predicate on a program and state:
    for every result, new state, reachable set and removed state satisfying the
    HOL premise conjunction, the removed state evaluates to the same result and
    a related state, and the result's locations are reachable. -/
def removalPost {width : Nat} [NeZero width] {C : Type} {F : Type}
    (program : WordLangProgHOL (BitVec width))
    (state : WordSemStateFiniteExact width C F) : Prop :=
  ∀ (result : Option (WordSemResult width))
    (newState : WordSemStateFiniteExact width C F)
    (reachable : NumSet) (removedState : WordSemStateFiniteExact width C F),
    (WordSemStateFiniteExact.evaluate program state = (result, newState) ∧
      result ≠ some .error ∧ wordStateRel reachable state removedState ∧
      gcNoNewLocs state.gcFun ∧ noInstallSubprogsHOL program = true ∧
      WordProps.noInstallCode state.code ∧
      WordProps.noInstallCode removedState.code ∧
      sptDomainSet (findWordRef program) ⊆ sptDomainSet reachable ∧
      codeClosed reachable state.code) →
    ∃ s, WordSemStateFiniteExact.evaluate program removedState = (result, s) ∧
      wordStateRel reachable newState s ∧
      (destResultLoc result : Set Nat) ⊆ sptDomainSet reachable

/-- Bundle of the read and field equalities that a `wordStateRel` gives in the
    direction `removedState` to `state`.  The common evaluation step rewrites
    the removed state's reads to the first state's with these fields. -/
structure StateRelReads {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F) : Prop where
  wordExp : ∀ e, WordSemStateFiniteExact.wordExp t e =
    WordSemStateFiniteExact.wordExp s e
  getVar : ∀ v, WordSemStateFiniteExact.getVar v t =
    WordSemStateFiniteExact.getVar v s
  getVars : ∀ vs, WordSemStateFiniteExact.getVars vs t =
    WordSemStateFiniteExact.getVars vs s
  getStore : ∀ v, WordSemStateFiniteExact.getStore v t =
    WordSemStateFiniteExact.getStore v s
  memLoad : ∀ a, WordSemStateFiniteExact.memLoad a t =
    WordSemStateFiniteExact.memLoad a s
  getFpVar : ∀ v, WordSemStateFiniteExact.getFpVar v t =
    WordSemStateFiniteExact.getFpVar v s
  locals : t.locals = s.locals
  fpRegs : t.fpRegs = s.fpRegs
  store : t.store = s.store
  stack : t.stack = s.stack
  memory : t.memory = s.memory
  mdomain : t.mdomain = s.mdomain
  shMdomain : t.shMdomain = s.shMdomain
  permute : t.permute = s.permute
  compile : t.compile = s.compile
  compileOracle : t.compileOracle = s.compileOracle
  codeBuffer : t.codeBuffer = s.codeBuffer
  dataBuffer : t.dataBuffer = s.dataBuffer
  gcFun : t.gcFun = s.gcFun
  handler : t.handler = s.handler
  clock : t.clock = s.clock
  termdep : t.termdep = s.termdep
  be : t.be = s.be
  ffi : t.ffi = s.ffi
  localsSize : t.localsSize = s.localsSize
  stackMax : t.stackMax = s.stackMax
  stackLimit : t.stackLimit = s.stackLimit
  stackSize : t.stackSize = s.stackSize

theorem stateRelReads {width : Nat} [NeZero width] {C : Type} {F : Type}
    {reachable : NumSet} {s t : WordSemStateFiniteExact width C F}
    (hrel : wordStateRel reachable s t) : StateRelReads reachable s t := by
  have hf := hrel
  rw [wordStateRel] at hf
  rcases hf with ⟨hlocals, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain,
    hpermute, hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler,
    hclock, htermdep, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize,
    _, _⟩
  refine {
    wordExp := fun e => wordStateRel_wordExp s e t reachable hrel
    getVar := fun v => wordStateRel_getVar reachable s t v hrel
    getVars := fun vs => wordStateRel_getVars reachable s t vs hrel
    getStore := fun v => wordStateRel_getStore reachable s t v hrel
    memLoad := fun a => wordStateRel_memLoad reachable s t a hrel
    getFpVar := fun v => (wordStateRel_getFpVar reachable s t v hrel).symm
    locals := hlocals
    fpRegs := hfpRegs
    store := hstore
    stack := hstack
    memory := hmemory
    mdomain := hmdomain
    shMdomain := hshMdomain
    permute := hpermute
    compile := hcompile
    compileOracle := hcompileOracle
    codeBuffer := hcodeBuffer
    dataBuffer := hdataBuffer
    gcFun := hgcFun
    handler := hhandler
    clock := hclock
    termdep := htermdep
    be := hbe
    ffi := hffi
    localsSize := hlocalsSize
    stackMax := hstackMax
    stackLimit := hstackLimit
    stackSize := hstackSize }

/-- Common evaluation step for `word_removal_lemma` cases: unfold `evaluate`
    at the first run and in the goal, then rewrite every read of the removed
    state to the first state's read by `wordStateRel`. -/
macro "removalStep" hEval:ident hrel:ident : tactic =>
  `(tactic| (
    rw [WordSemStateFiniteExact.evaluate] at $hEval:ident
    rw [WordSemStateFiniteExact.evaluate]
    have reads := stateRelReads $hrel:ident
    try simp only [reads.wordExp, reads.getVar, reads.getVars, reads.getStore,
      reads.memLoad, reads.getFpVar, reads.locals, reads.fpRegs, reads.store,
      reads.stack, reads.memory, reads.mdomain, reads.shMdomain, reads.permute,
      reads.compile, reads.compileOracle, reads.codeBuffer, reads.dataBuffer,
      reads.gcFun, reads.handler, reads.clock, reads.termdep, reads.be, reads.ffi,
      reads.localsSize, reads.stackMax, reads.stackLimit, reads.stackSize]))

theorem wordStateRel_codeRel {width : Nat} [NeZero width] {C : Type} {F : Type}
    {reachable : NumSet} {s t : WordSemStateFiniteExact width C F}
    (h : wordStateRel reachable s t) :
    codeRel reachable t.code s.code := by
  rw [wordStateRel] at h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hcodeRel, _⟩
  exact hcodeRel

theorem wordStateRel_domain {width : Nat} [NeZero width] {C : Type} {F : Type}
    {reachable : NumSet} {s t : WordSemStateFiniteExact width C F}
    (h : wordStateRel reachable s t) :
    ∀ n, sptMem n (findLocState s) → sptMem n reachable := by
  rw [wordStateRel] at h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hdomain⟩
  exact hdomain

theorem wordStateRel_locals_eq {width : Nat} [NeZero width] {C : Type} {F : Type}
    {reachable : NumSet} {s t : WordSemStateFiniteExact width C F}
    (h : wordStateRel reachable s t) : t.locals = s.locals := by
  rw [wordStateRel] at h
  exact h.1

theorem wordStateRel_memory_eq {width : Nat} [NeZero width] {C : Type} {F : Type}
    {reachable : NumSet} {s t : WordSemStateFiniteExact width C F}
    (h : wordStateRel reachable s t) : t.memory = s.memory := by
  rw [wordStateRel] at h
  rcases h with ⟨_, _, _, _, hmemory, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  exact hmemory

theorem wordStateRel_mdomain_eq {width : Nat} [NeZero width] {C : Type} {F : Type}
    {reachable : NumSet} {s t : WordSemStateFiniteExact width C F}
    (h : wordStateRel reachable s t) : t.mdomain = s.mdomain := by
  rw [wordStateRel] at h
  rcases h with ⟨_, _, _, _, _, hmdomain, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  exact hmdomain

theorem wordStateRel_be_eq {width : Nat} [NeZero width] {C : Type} {F : Type}
    {reachable : NumSet} {s t : WordSemStateFiniteExact width C F}
    (h : wordStateRel reachable s t) : t.be = s.be := by
  rw [wordStateRel] at h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbe, _, _, _, _, _, _, _⟩
  exact hbe

theorem wordStateRel_gcFun_eq {width : Nat} [NeZero width] {C : Type} {F : Type}
    {reachable : NumSet} {s t : WordSemStateFiniteExact width C F}
    (h : wordStateRel reachable s t) : t.gcFun = s.gcFun := by
  rw [wordStateRel] at h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hgcFun, _, _, _, _, _, _, _, _, _, _⟩
  exact hgcFun

theorem wordStateRel_clock_eq {width : Nat} [NeZero width] {C : Type} {F : Type}
    {reachable : NumSet} {s t : WordSemStateFiniteExact width C F}
    (h : wordStateRel reachable s t) : t.clock = s.clock := by
  rw [wordStateRel] at h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hclock, _, _, _, _, _, _, _, _⟩
  exact hclock

theorem wordStateRel_termdep_eq {width : Nat} [NeZero width] {C : Type} {F : Type}
    {reachable : NumSet} {s t : WordSemStateFiniteExact width C F}
    (h : wordStateRel reachable s t) : t.termdep = s.termdep := by
  rw [wordStateRel] at h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htermdep, _, _, _, _, _, _, _, _⟩
  exact htermdep

/-- Flapjack-only helper: a stored `Loc` read by `getStore` is reachable. -/
theorem destWordLoc_getStore_subset_reachable {width : Nat} [NeZero width]
    {C : Type} {F : Type} (reachable : NumSet)
    (s t : WordSemStateFiniteExact width C F) {name : WordStoreHOL}
    {x : WordLocW width}
    (hrel : wordStateRel reachable s t)
    (h : WordSemStateFiniteExact.getStore name s = some x) :
    (match destWordLoc x with
      | none => (∅ : Set Nat)
      | some location => ({location} : Set Nat)) ⊆ sptDomainSet reachable := by
  cases x with
  | word w => simp
  | loc block offset =>
      intro location hmember
      simp only [destWordLoc_loc, Set.mem_singleton_iff] at hmember
      subst location
      have hlook : s.store.lookup name = some (.loc block offset) := by
        simpa only [WordSemStateFiniteExact.getStore] using h
      have hmem : sptMem block (getStore s.store) :=
        (domain_getStore block s.store).mpr ⟨name, offset, hlook⟩
      have hdom := wordStateRel_domain hrel
      exact (sptDomainSet_mem reachable block).mp
        (hdom block (by
          show block ∈ sptDomainSet (findLocState s)
          rw [domain_findLocState s]
          exact Or.inl (Or.inl (Or.inr hmem))))

/-- Flapjack-only helper: a `Loc` returned by `wordExp` is reachable. -/
theorem destWordLoc_wordExp_subset_reachable {width : Nat} [NeZero width]
    {C : Type} {F : Type} (reachable : NumSet)
    (s t : WordSemStateFiniteExact width C F)
    (exp : WordLangExpHOL (BitVec width)) {x : WordLocW width}
    (hrel : wordStateRel reachable s t)
    (h : WordSemStateFiniteExact.wordExp s exp = some x) :
    (match destWordLoc x with
      | none => (∅ : Set Nat)
      | some location => ({location} : Set Nat)) ⊆ sptDomainSet reachable := by
  cases x with
  | word w => simp
  | loc block offset =>
      intro location hmember
      simp only [destWordLoc_loc, Set.mem_singleton_iff] at hmember
      subst location
      have hm : sptMem block reachable :=
        wordStateRel_wordExp_loc_reachable reachable s t exp block offset hrel h
      exact (sptDomainSet_mem reachable block).mpr hm

/-- Flapjack-only helper for the `Set` case: updating a store entry on both
    states with the same reachable value keeps the relation. -/
theorem wordStateRel_setStore {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (name : WordStoreHOL) (value : WordLocW width)
    (hrel : wordStateRel reachable s t)
    (hsub : (match destWordLoc value with
      | none => (∅ : Set Nat)
      | some location => ({location} : Set Nat)) ⊆ sptDomainSet reachable) :
    wordStateRel reachable
      (WordSemStateFiniteExact.setStore name value s)
      (WordSemStateFiniteExact.setStore name value t) := by
  have hfields := hrel
  rw [wordStateRel] at hfields ⊢
  rcases hfields with ⟨hlocals, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain,
    hpermute, hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler,
    hclock, htermdep, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize,
    hcodeRel, hdomain⟩
  refine ⟨hlocals, hfpRegs, ?_, hstack, hmemory, hmdomain, hshMdomain, hpermute,
    hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler, hclock,
    htermdep, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize, hcodeRel, ?_⟩
  · simp only [WordSemStateFiniteExact.setStore, hstore]
  · intro n hn
    have hn' : n ∈ sptDomainSet (findLocState
        (WordSemStateFiniteExact.setStore name value s)) := hn
    rw [domain_findLocState] at hn'
    dsimp only [WordSemStateFiniteExact.setStore] at hn'
    rcases hn' with ((hgl | hgs) | hgk) | hgm
    · exact hdomain n (by
        show n ∈ sptDomainSet (findLocState s)
        rw [domain_findLocState s]
        exact Or.inl (Or.inl (Or.inl hgl)))
    · have hupd := getStore_update s.store name value hgs
      rcases hupd with hold | hnew
      · exact hdomain n (by
          show n ∈ sptDomainSet (findLocState s)
          rw [domain_findLocState s]
          exact Or.inl (Or.inl (Or.inr hold)))
      · exact (sptDomainSet_mem reachable n).mp (hsub hnew)
    · exact hdomain n (by
        show n ∈ sptDomainSet (findLocState s)
        rw [domain_findLocState s]
        exact Or.inl (Or.inr hgk))
    · exact hdomain n (by
        show n ∈ sptDomainSet (findLocState s)
        rw [domain_findLocState s]
        exact Or.inr hgm)

/-- Flapjack-only helper: a successful `memStore` on the first state transfers
    to the second with a related result state. -/
theorem wordStateRel_memStore_SOME {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (address : BitVec width) (value : WordLocW width)
    {s1 : WordSemStateFiniteExact width C F}
    (hrel : wordStateRel reachable s t)
    (hsub : (match destWordLoc value with
      | none => (∅ : Set Nat)
      | some location => ({location} : Set Nat)) ⊆ sptDomainSet reachable)
    (hs : WordSemStateFiniteExact.memStore address value s = some s1) :
    ∃ t1, WordSemStateFiniteExact.memStore address value t = some t1 ∧
      wordStateRel reachable s1 t1 := by
  unfold WordSemStateFiniteExact.memStore at hs ⊢
  split at hs
  · rename_i hdom
    simp only [Option.some.injEq] at hs
    subst s1
    have hdomT : t.mdomain address = true := by
      rw [wordStateRel_mdomain_eq hrel]
      exact hdom
    refine ⟨{ t with memory := fun a => if a = address then value else t.memory a }, ?_, ?_⟩
    · simp only [hdomT, ite_true]
    · exact wordStateRel_memUpdate reachable s t address value hrel hsub
  · simp at hs

/-- Flapjack-only helper: updating both clocks to the same value keeps the
    relation. -/
theorem wordStateRel_setClock {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (c : Nat) (hrel : wordStateRel reachable s t) :
    wordStateRel reachable { s with clock := c } { t with clock := c } := by
  have hfields := hrel
  rw [wordStateRel] at hfields
  rcases hfields with ⟨hlocals, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain,
    hpermute, hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler,
    _, htermdep, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize,
    hcodeRel, hdomain⟩
  rw [wordStateRel]
  exact ⟨hlocals, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain, hpermute,
    hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler, rfl,
    htermdep, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize, hcodeRel,
    hdomain⟩

/-- Flapjack-only helper: updating both termination depths to the same value
    keeps the relation. -/
theorem wordStateRel_setTermdep {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (td : Nat) (hrel : wordStateRel reachable s t) :
    wordStateRel reachable { s with termdep := td } { t with termdep := td } := by
  have hfields := hrel
  rw [wordStateRel] at hfields
  rcases hfields with ⟨hlocals, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain,
    hpermute, hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler,
    hclock, _, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize,
    hcodeRel, hdomain⟩
  rw [wordStateRel]
  exact ⟨hlocals, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain, hpermute,
    hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler, hclock,
    rfl, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize, hcodeRel,
    hdomain⟩

theorem wordStateRel_getVarImm {width : Nat} [NeZero width] {C : Type} {F : Type}
    {reachable : NumSet} {s t : WordSemStateFiniteExact width C F}
    (hrel : wordStateRel reachable s t) (ri : WordRegImm (BitVec width)) :
    WordSemStateFiniteExact.getVarImm ri t =
      WordSemStateFiniteExact.getVarImm ri s := by
  cases ri with
  | reg n =>
      simp only [WordSemStateFiniteExact.getVarImm]
      exact wordStateRel_getVar reachable s t n hrel
  | imm w => rfl

theorem wordStateRel_decClock {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (hrel : wordStateRel reachable s t) :
    wordStateRel reachable (WordSemStateFiniteExact.decClock s)
      (WordSemStateFiniteExact.decClock t) := by
  have hclock := wordStateRel_clock_eq hrel
  have h := wordStateRel_setClock reachable s t (s.clock - 1) hrel
  simpa only [WordSemStateFiniteExact.decClock, hclock] using h

theorem wordStateRel_setClockTermdep {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (c td : Nat) (hrel : wordStateRel reachable s t) :
    wordStateRel reachable { s with clock := c, termdep := td }
      { t with clock := c, termdep := td } := by
  have h1 := wordStateRel_setClock reachable s t c hrel
  exact wordStateRel_setTermdep reachable { s with clock := c } { t with clock := c } td h1

/-- Flapjack-only helper: updating both FFI states to the same value keeps the
    relation. -/
theorem wordStateRel_setFfi {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (ffi : HolFfiState F) (hrel : wordStateRel reachable s t) :
    wordStateRel reachable { s with ffi := ffi } { t with ffi := ffi } := by
  have hfields := hrel
  rw [wordStateRel] at hfields
  rcases hfields with ⟨hlocals, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain,
    hpermute, hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler,
    hclock, htermdep, hbe, _, hlocalsSize, hstackMax, hstackLimit, hstackSize,
    hcodeRel, hdomain⟩
  rw [wordStateRel]
  exact ⟨hlocals, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain, hpermute,
    hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler, hclock,
    htermdep, hbe, rfl, hlocalsSize, hstackMax, hstackLimit, hstackSize, hcodeRel,
    hdomain⟩

/-- Flapjack-only helper: updating both code buffers to the same value keeps
    the relation. -/
theorem wordStateRel_setCodeBuffer {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (cb : WordSemBuffer width 8) (hrel : wordStateRel reachable s t) :
    wordStateRel reachable { s with codeBuffer := cb } { t with codeBuffer := cb } := by
  have hfields := hrel
  rw [wordStateRel] at hfields
  rcases hfields with ⟨hlocals, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain,
    hpermute, hcompile, hcompileOracle, _, hdataBuffer, hgcFun, hhandler,
    hclock, htermdep, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize,
    hcodeRel, hdomain⟩
  rw [wordStateRel]
  exact ⟨hlocals, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain, hpermute,
    hcompile, hcompileOracle, rfl, hdataBuffer, hgcFun, hhandler, hclock, htermdep,
    hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize, hcodeRel, hdomain⟩

/-- Flapjack-only helper: updating both data buffers to the same value keeps
    the relation. -/
theorem wordStateRel_setDataBuffer {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (db : WordSemBuffer width width) (hrel : wordStateRel reachable s t) :
    wordStateRel reachable { s with dataBuffer := db } { t with dataBuffer := db } := by
  have hfields := hrel
  rw [wordStateRel] at hfields
  rcases hfields with ⟨hlocals, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain,
    hpermute, hcompile, hcompileOracle, hcodeBuffer, _, hgcFun, hhandler,
    hclock, htermdep, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize,
    hcodeRel, hdomain⟩
  rw [wordStateRel]
  exact ⟨hlocals, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain, hpermute,
    hcompile, hcompileOracle, hcodeBuffer, rfl, hgcFun, hhandler, hclock, htermdep,
    hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize, hcodeRel, hdomain⟩

/-- Flapjack-only helper for the buffer-write cases: the state built from the
    first state's fields (with the removed state's code) is related to the first
    state's updated code buffer. -/
theorem wordStateRel_codeBuffer_source {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (cb : WordSemBuffer width 8) (hrel : wordStateRel reachable s t) :
    wordStateRel reachable { s with codeBuffer := cb }
      { s with codeBuffer := cb, code := t.code } := by
  have hfields := hrel
  rw [wordStateRel] at hfields
  rcases hfields with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hcodeRel, hdomain⟩
  rw [wordStateRel]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcodeRel, hdomain⟩

/-- Flapjack-only helper for the data-buffer-write cases, analogous to
    `wordStateRel_codeBuffer_source`. -/
theorem wordStateRel_dataBuffer_source {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (db : WordSemBuffer width width) (hrel : wordStateRel reachable s t) :
    wordStateRel reachable { s with dataBuffer := db }
      { s with dataBuffer := db, code := t.code } := by
  have hfields := hrel
  rw [wordStateRel] at hfields
  rcases hfields with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hcodeRel, hdomain⟩
  rw [wordStateRel]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcodeRel, hdomain⟩

/-- Flapjack-only helper: removing one local keeps the relation, since it can
    only shrink the collected location domain. -/
theorem wordStateRel_unsetVar {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (name : Nat) (hrel : wordStateRel reachable s t) :
    wordStateRel reachable (WordSemStateFiniteExact.unsetVar name s)
      (WordSemStateFiniteExact.unsetVar name t) := by
  have hfields := hrel
  rw [wordStateRel] at hfields
  rcases hfields with ⟨hlocals, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain,
    hpermute, hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler,
    hclock, htermdep, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize,
    hcodeRel, hdomain⟩
  rw [wordStateRel]
  refine ⟨?_, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain, hpermute,
    hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler, hclock,
    htermdep, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize, hcodeRel, ?_⟩
  · simp only [WordSemStateFiniteExact.unsetVar, hlocals]
  · intro n hn
    have hn' : n ∈ sptDomainSet
        (findLocState (WordSemStateFiniteExact.unsetVar name s)) := hn
    rw [domain_findLocState] at hn'
    dsimp only [WordSemStateFiniteExact.unsetVar] at hn'
    rcases hn' with ((hgl | hgs) | hgk) | hgm
    · have hget : sptMem n (getLocals (sptDelete name s.locals)) :=
        (sptDomainSet_mem (getLocals (sptDelete name s.locals)) n).mp hgl
      obtain ⟨key, offset, hkey⟩ :=
        (domainGetLocalsLookup n (sptDelete name s.locals)).mp hget
      have hkey' : sptLookup key s.locals = some (.loc n offset) := by
        rw [sptLookup_sptDelete] at hkey
        split at hkey
        · simp at hkey
        · exact hkey
      have hmem : sptMem n (getLocals s.locals) :=
        (domainGetLocalsLookup n s.locals).mpr ⟨key, offset, hkey'⟩
      exact hdomain n (by
        show n ∈ sptDomainSet (findLocState s)
        rw [domain_findLocState s]
        exact Or.inl (Or.inl (Or.inl hmem)))
    · exact hdomain n (by
        show n ∈ sptDomainSet (findLocState s)
        rw [domain_findLocState s]
        exact Or.inl (Or.inl (Or.inr hgs)))
    · exact hdomain n (by
        show n ∈ sptDomainSet (findLocState s)
        rw [domain_findLocState s]
        exact Or.inl (Or.inr hgk))
    · exact hdomain n (by
        show n ∈ sptDomainSet (findLocState s)
        rw [domain_findLocState s]
        exact Or.inr hgm)

/-- Flapjack-only helper: flushing both states without clearing the stack/store
    keeps the relation. -/
theorem wordStateRel_flushState_false {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (hrel : wordStateRel reachable s t) :
    wordStateRel reachable (WordSemStateFiniteExact.flushState false s)
      (WordSemStateFiniteExact.flushState false t) := by
  have hfields := hrel
  rw [wordStateRel] at hfields ⊢
  rcases hfields with ⟨hlocals, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain,
    hpermute, hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler,
    hclock, htermdep, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize,
    hcodeRel, hdomain⟩
  refine ⟨rfl, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain, hpermute,
    hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler, hclock,
    htermdep, hbe, hffi, rfl, hstackMax, hstackLimit, hstackSize, hcodeRel, ?_⟩
  intro n hn
  have hn' : n ∈ sptDomainSet
      (findLocState (WordSemStateFiniteExact.flushState false s)) := hn
  rw [domain_findLocState] at hn'
  dsimp only [WordSemStateFiniteExact.flushState] at hn'
  rcases hn' with ((hgl | hgs) | hgk) | hgm
  · have hmem : sptMem n (Spt.ln : NumSet) :=
      (sptDomainSet_mem (Spt.ln : NumSet) n).mp hgl
    simp at hmem
  · exact hdomain n (by
      show n ∈ sptDomainSet (findLocState s)
      rw [domain_findLocState s]
      exact Or.inl (Or.inl (Or.inr hgs)))
  · exact hdomain n (by
      show n ∈ sptDomainSet (findLocState s)
      rw [domain_findLocState s]
      exact Or.inl (Or.inr hgk))
  · exact hdomain n (by
      show n ∈ sptDomainSet (findLocState s)
      rw [domain_findLocState s]
      exact Or.inr hgm)

/-- Flapjack-only helper: rewriting memory by `wordSemConstWrites` on both
    related states preserves the relation; every surviving `Loc` was already in
    the old memory by `const_writes_eq_Loc`. -/
theorem wordStateRel_constWrites {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (s t : WordSemStateFiniteExact width C F)
    (a c : BitVec width) (words : List (Bool × BitVec width))
    (hrel : wordStateRel reachable s t) :
    wordStateRel reachable
      { s with memory := wordSemConstWrites a c words s.memory }
      { t with memory := wordSemConstWrites a c words t.memory } := by
  have hfields := hrel
  rw [wordStateRel] at hfields
  rcases hfields with ⟨hlocals, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain,
    hpermute, hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler,
    hclock, htermdep, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize,
    hcodeRel, hdomain⟩
  rw [wordStateRel]
  refine ⟨hlocals, hfpRegs, hstore, hstack, ?_, hmdomain, hshMdomain, hpermute,
    hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler, hclock,
    htermdep, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize, hcodeRel, ?_⟩
  · simp only [hmemory]
  · intro n hn
    have hn' : n ∈ sptDomainSet (findLocState
        { s with memory := wordSemConstWrites a c words s.memory }) := hn
    rw [domain_findLocState] at hn'
    dsimp only at hn'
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
    · have hget : sptMem n
          (getMemory (wordSemConstWrites a c words s.memory) s.mdomain) :=
        (sptDomainSet_mem
          (getMemory (wordSemConstWrites a c words s.memory) s.mdomain) n).mp hgm
      obtain ⟨k, offset, hdom, hlook⟩ :=
        (domain_getMemory (wordSemConstWrites a c words s.memory) s.mdomain n).mp hget
      have hold : s.memory k = .loc n offset :=
        wordSemConstWrites_eq_Loc words a c s.memory k n offset hlook
      have hmemOld : sptMem n (getMemory s.memory s.mdomain) :=
        (domain_getMemory s.memory s.mdomain n).mpr ⟨k, offset, hdom, hold⟩
      exact hdomain n (by
        show n ∈ sptDomainSet (findLocState s)
        rw [domain_findLocState s]
        exact Or.inr ((sptDomainSet_mem (getMemory s.memory s.mdomain) n).mpr hmemOld))

/-- Flapjack-only helper: if an exception result is accepted by
    `destResultLoc`, its location is reachable. -/
theorem destResultLoc_exception_loc_reachable {width : Nat} [NeZero width]
    {reachable : NumSet} {w : WordLocW width} {block offset : Nat}
    (hsub : (destResultLoc (some (.exception w (.loc block offset))) : Set Nat) ⊆
      sptDomainSet reachable) :
    sptMem block reachable := by
  have hmem : block ∈ (destResultLoc (some (.exception w (.loc block offset))) : Set Nat) := by
    simp [destResultLoc]
  exact (sptDomainSet_mem reachable block).mp (hsub hmem)

/-- Flapjack-only helper: a location occurring in a `result` value is reachable
    whenever `destResultLoc` is contained in the reachable domain. -/
theorem destResultLoc_result_value_reachable {width : Nat} [NeZero width]
    {reachable : NumSet} {v : WordLocW width} {values : List (WordLocW width)}
    {value : WordLocW width} {location : Nat}
    (hsub : (destResultLoc (some (.result v values)) : Set Nat) ⊆ sptDomainSet reachable)
    (hvalue : value ∈ values) (hloc : destWordLoc value = some location) :
    sptMem location reachable := by
  have hmem : location ∈ (destResultLoc (some (.result v values)) : Set Nat) := by
    simp only [destResultLoc]
    exact ⟨value, hvalue, hloc⟩
  exact (sptDomainSet_mem reachable location).mp (hsub hmem)

end Flapjack.Compiler.Backend.WordElim
