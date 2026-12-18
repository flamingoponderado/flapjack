module

public import Flapjack.Compiler.Backend.WordElim.Definitions
public import Flapjack.Compiler.Backend.FlatElim.Proofs.Reachability
public import Flapjack.Compiler.Backend.Semantics.WordSem.Alloc
public import Flapjack.Compiler.Backend.Semantics.WordSem.Accessors
public import Flapjack.Misc.FiniteMapRange
public import Flapjack.Misc.SetToList

@[expose] public section

/-!
# Definitions of HOL `word_elimProof`

Counterpart of the `DEFINITIONS` section of
`cakeml/compiler/backend/proofs/word_elimProofScript.sml:43-405`: the
location-collecting helpers `dest_word_loc`, `get_locals`, `get_store`,
`get_num_wordloc_alist`, `get_stack`, `get_memory`, `find_loc_state`, and the
relations `code_rel`, `code_closed`, `gc_no_new_locs`, `word_state_rel`.

The state is the tagged `WordSemStateFiniteExact`, so every word_loc map is a
`Spt (WordLocW width)` and every memory is `BitVec width → WordLocW width`.

**`SET_TO_LIST` rendering.** HOL's `get_store` enumerates `SET_TO_LIST (FRANGE
st)` and `get_memory` enumerates `SET_TO_LIST (IMAGE mem mdom)`.  HOL's
`SET_TO_LIST` is choice-based and its order is unspecified; the reviewed
`setToList` (`Flapjack/Misc/SetToList.lean`) enumerates a finite set in the
canonical `Finset.toList` order.  The two definitions therefore follow HOL's
clauses literally with `(set_as_list_canonical)`, which records that
order-independence is claimed only up to the observed domain: every theorem of
this script consumes the enumeration through sparse-tree insertion and observes
only the resulting domain.  `get_store` also takes its `|->` store through the
canonical `HolFiniteMapExact` carrier, recorded by
`(fmap_as_finite_support_parameters := [store])`.
-/

namespace Flapjack.Compiler.Backend.WordElim

open WordSemAllocSupport WordSemStateFiniteExact
open Flapjack.Compiler.Backend.FlatElim

namespace WordElimDefinitionsSupport

/-- Same-module canonical finite-support witness for the `fpRegs`/`store`
    fields named by the tagged `find_loc_state_def` of this module. -/
theorem holFmapAsFiniteSupportWitness {width : Nat} [NeZero width] {C : Type} {F : Type} :
    (∀ (state : WordSemStateBroad width C F) (h : state.FiniteSupport),
        (WordSemStateBroad.ofBroad state h).toBroad = state) ∧
    (∀ state : WordSemStateFiniteExact width C F,
        WordSemStateBroad.ofBroad state.toBroad state.toBroad_finiteSupport = state) :=
  WordSemStateExact.holFmapAsFiniteSupportWitness

end WordElimDefinitionsSupport

/-- HOL types are inhabited, so `WordLocW width` has a value for the total
    `FAPPLY` that the reviewed `holFrange` rendering of `FRANGE` applies. -/
instance wordElimWordLocWNonempty {width : Nat} [NeZero width] : Nonempty (WordLocW width) :=
  ⟨.word 0⟩

/-! ## Locations in the state -/

/-- Exact HOL `dest_word_loc_def` (`word_elimProofScript.sml:43-47`):
    `dest_word_loc (Loc n _) = SOME n` and `dest_word_loc _ = NONE`. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "dest_word_loc_def"
  (words_as_type_indexed_bitvec)]
def destWordLoc {width : Nat} [NeZero width] : WordLocW width → Option Nat
  | .loc block _ => some block
  | .word _ => none

/-- Exact HOL `dest_result_loc_def` (`word_elimProofScript.sml:49-55`): the
    locations of the returned values, the exception location, and the empty set
    otherwise.  HOL's `num -> bool` sets are predicates here, so `BIGUNION
    (set (MAP ...))` is the pointwise existential. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "dest_result_loc_def"
  (words_as_type_indexed_bitvec)]
def destResultLoc {width : Nat} [NeZero width] :
    Option (WordSemResult width) → Nat → Prop
  | some (.result _ values) =>
      fun location => ∃ value ∈ values, destWordLoc value = some location
  | some (.exception _ (.loc block _)) => fun location => location = block
  | _ => fun _ => False

/-- Exact HOL `get_locals_def` (`word_elimProofScript.sml:58-69`): collect the
    `Loc` blocks stored in a `locals` tree. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "get_locals_def"
  (words_as_type_indexed_bitvec)]
def getLocals {width : Nat} [NeZero width] : Spt (WordLocW width) → NumSet
  | .ln => .ln
  | .ls value =>
      match destWordLoc value with
      | some location => sptInsert location () .ln
      | none => .ln
  | .bn left right => sptUnion (getLocals left) (getLocals right)
  | .bs left value right =>
      let both := sptUnion (getLocals left) (getLocals right)
      match destWordLoc value with
      | some location => sptInsert location () both
      | none => both

/-- Exact HOL `get_store_def` (`word_elimProofScript.sml:130-135`): collect the
    `Loc` blocks in the store range.  HOL's `SET_TO_LIST (FRANGE st)` is the
    reviewed canonical `setToList` enumeration, recorded by
    `(set_as_list_canonical)`; `FRANGE` is the reviewed `holFrange`, and
    `MAP THE (FILTER IS_SOME (MAP dest_word_loc l))` is `filterMap`.
    `FOLDL insert LN` is the left fold below. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "get_store_def"
  (set_as_list_canonical) (fmap_as_finite_support_parameters := [store])
  (words_as_type_indexed_bitvec)]
noncomputable def getStore {width : Nat} [NeZero width]
    (store : HolFiniteMapExact WordStoreHOL (WordLocW width)) : NumSet :=
  let locSet := setToList (holFrange store)
  let locList := locSet.filterMap destWordLoc
  locList.foldl (fun accumulator location => sptInsert location () accumulator) .ln

/-- Canonical map codec roundtrip for `get_store_def`'s store parameter. -/
theorem holFmapAsFiniteSupportParamWitness_getStore_store {width : Nat} [NeZero width]
    (store : HolFiniteMapExact WordStoreHOL (WordLocW width)) (key : WordStoreHOL) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad store)).lookup key = store.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad store)).finiteSupport =
      store.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad store) = store := by
  cases store
  exact ⟨rfl, rfl, rfl⟩

/-- Exact HOL `get_num_wordloc_alist_def` (`word_elimProofScript.sml:160-164`):
    collect the `Loc` blocks in an association list's values.  HOL's `MAP THE
    (FILTER IS_SOME (MAP (dest_word_loc o SND) l))` is `filterMap`. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml"
  "get_num_wordloc_alist_def" (words_as_type_indexed_bitvec)]
def getNumWordlocAlist {width : Nat} [NeZero width] :
    List (Nat × WordLocW width) → NumSet
  | entries =>
      (entries.filterMap (fun entry => destWordLoc entry.2)).foldl
        (fun accumulator location => sptInsert location () accumulator) .ln

/-- Exact HOL `get_stack_def` (`word_elimProofScript.sml:203-208`): collect the
    `Loc` blocks in both cut sets of every stack frame. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "get_stack_def"
  (words_as_type_indexed_bitvec)]
def getStack {width : Nat} [NeZero width] :
    List (WordSemStackFrame width) → NumSet
  | [] => .ln
  | .stackFrame _ nonGcCutset gcCutset _ :: rest =>
      sptUnion
        (sptUnion (getNumWordlocAlist nonGcCutset) (getNumWordlocAlist gcCutset))
        (getStack rest)

/-- Exact HOL `get_memory_def` (`word_elimProofScript.sml:289-295`): collect
    the `Loc` blocks of the memory image of `mdomain`.  HOL's set comprehension
    `IMAGE mem mdom` is `Set.image`, `SET_TO_LIST` is the reviewed canonical
    `setToList`, and the `MAP THE (FILTER IS_SOME ...)` chain is `filterMap`.
    `(set_as_list_canonical)` records the canonical enumeration order. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "get_memory_def"
  (set_as_list_canonical) (words_as_type_indexed_bitvec)]
noncomputable def getMemory {width : Nat} [NeZero width]
    (memory : BitVec width → WordLocW width) (mdomain : BitVec width → Bool) : NumSet :=
  let locSet := setToList (Set.image memory {address | mdomain address = true})
  let locList := locSet.filterMap destWordLoc
  locList.foldl (fun accumulator location => sptInsert location () accumulator) .ln

/-- Exact HOL `find_loc_state_def` (`word_elimProofScript.sml:335-342`): the
    union of the four location sets.  The body calls the two tagged
    enumerations, so it inherits their canonical-order rendering
    (`set_as_list_canonical`); the state carrier is the tagged
    `WordSemStateFiniteExact` whose `fpRegs`/`store` fields are the canonical
    finite maps (`fmap_as_finite_support`). -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "find_loc_state_def"
  (set_as_list_canonical) (fmap_as_finite_support := [fpRegs, store])
  (words_as_type_indexed_bitvec)]
noncomputable def findLocState {width : Nat} [NeZero width] {C : Type} {F : Type}
    (state : WordSemStateFiniteExact width C F) : NumSet :=
  let locals := getLocals state.locals
  let store := getStore state.store
  let stack := getStack state.stack
  let memory := getMemory state.memory state.mdomain
  sptUnion (sptUnion locals store) (sptUnion stack memory)

/-! ## The relations -/

/-- Exact HOL `code_rel_def` (`word_elimProofScript.sml:352-357`): inside the
    reachable set the two code maps agree. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "code_rel_def"
  (words_as_type_indexed_bitvec)]
def codeRel {width : Nat} [NeZero width] (reachable : NumSet)
    (source target : Spt (Nat × WordLangProgHOL (BitVec width))) : Prop :=
  ∀ n, sptMem n reachable → sptLookup n source = sptLookup n target

/-- Exact HOL `code_closed_def` (`word_elimProofScript.sml:359-364`): the code
    is an association list whose dependency closure stays inside `reachable`.
    HOL's `reachable` payload type is free (only its domain is used), so the
    Lean parameter keeps an independent type variable. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "code_closed_def"]
def codeClosed {α β γ : Type} (reachable : Spt γ)
    (code : Spt (α × WordLangProgHOL β)) : Prop :=
  ∃ code1 : List (Nat × α × WordLangProgHOL β),
    code = sptFromAList code1 ∧
      ∀ n m, sptMem n reachable ∧ isReachable (analyseWordCode code1) n m →
        sptMem m reachable

/-- Exact HOL `gc_no_new_locs_def` (`word_elimProofScript.sml:366-373`): the
    garbage collector never adds locations.  The `gc` argument is the reviewed
    `WordSemGcFun` alias, whose `argument_4`/`result_3` slots are the canonical
    `HolFiniteMapExact` store (`fmap_as_finite_support_function`); the body
    calls the two tagged `SET_TO_LIST` users, so it inherits their canonical
    enumeration order (`set_as_list_canonical`).  HOL's premise is one
    conjunction and the conclusion three conjuncts, both kept in HOL's order. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "gc_no_new_locs_def"
  (fmap_as_finite_support_function := [argument_4, result_3])
  (set_as_list_canonical) (words_as_type_indexed_bitvec)]
def gcNoNewLocs {width : Nat} [NeZero width] (gc : WordSemGcFun width) : Prop :=
  ∀ (stack : List (WordSemStackFrame width))
    (memory : BitVec width → WordLocW width) (mdomain : BitVec width → Bool)
    (store : HolFiniteMapExact WordStoreHOL (WordLocW width))
    (roots : List (WordLocW width)) (memory1 : BitVec width → WordLocW width)
    (store1 : HolFiniteMapExact WordStoreHOL (WordLocW width))
    (stack1 : List (WordSemStackFrame width)),
    gc (wordSemEncStack stack, memory, mdomain, store) = some (roots, memory1, store1) ∧
      wordSemDecStack roots stack = some stack1 →
        (∀ n, sptMem n (getStack stack1) → sptMem n (getStack stack)) ∧
          (∀ n, sptMem n (getMemory memory1 mdomain) → sptMem n (getMemory memory mdomain)) ∧
            ∀ n, sptMem n (getStore store1) → sptMem n (getStore store)

namespace WordElimDefinitionsRelationSupport

/-- Canonical `WordSemStateFiniteExact` roundtrip, re-exported for the
    `fmap_as_finite_support_relation` qualifier on `wordStateRel`. -/
theorem holFmapAsFiniteSupportRelationWitness_WordSemStateFiniteExact
    {width : Nat} [NeZero width] {C : Type} {F : Type} :
    (∀ (state : WordSemStateBroad width C F) (h : state.FiniteSupport),
        (WordSemStateBroad.ofBroad state h).toBroad = state) ∧
    (∀ state : WordSemStateFiniteExact width C F,
        WordSemStateBroad.ofBroad state.toBroad state.toBroad_finiteSupport = state) :=
  WordSemStateExact.holFmapAsFiniteSupportWitness

end WordElimDefinitionsRelationSupport

/-- Exact HOL `word_state_rel_def` (`word_elimProofScript.sml:375-403`): the
    original state `t` and the removed state `s` agree on every field, agree on
    the reachable code, and every location of `t` is reachable.  HOL names its
    two state parameters `t` and `s` in that order, which this definition keeps.
    The relation traverses the `fpRegs`/`store` fields of the tagged
    `WordSemStateFiniteExact` carrier (`fmap_as_finite_support_relation`) and
    observes `find_loc_state` only through domain membership, so the canonical
    enumeration order is recorded by `set_as_list_canonical`. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "word_state_rel_def"
  (fmap_as_finite_support_relation := [WordSemStateFiniteExact.fpRegs,
    WordSemStateFiniteExact.store])
  (set_as_list_canonical) (words_as_type_indexed_bitvec)]
def wordStateRel {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet)
    (t s : WordSemStateFiniteExact width C F) : Prop :=
  s.locals = t.locals ∧
    s.fpRegs = t.fpRegs ∧
    s.store = t.store ∧
    s.stack = t.stack ∧
    s.memory = t.memory ∧
    s.mdomain = t.mdomain ∧
    s.shMdomain = t.shMdomain ∧
    s.permute = t.permute ∧
    s.compile = t.compile ∧
    s.compileOracle = t.compileOracle ∧
    s.codeBuffer = t.codeBuffer ∧
    s.dataBuffer = t.dataBuffer ∧
    s.gcFun = t.gcFun ∧
    s.handler = t.handler ∧
    s.clock = t.clock ∧
    s.termdep = t.termdep ∧
    s.be = t.be ∧
    s.ffi = t.ffi ∧
    s.localsSize = t.localsSize ∧
    s.stackMax = t.stackMax ∧
    s.stackLimit = t.stackLimit ∧
    s.stackSize = t.stackSize ∧
    codeRel reachable s.code t.code ∧
    ∀ n, sptMem n (findLocState t) → sptMem n reachable

end Flapjack.Compiler.Backend.WordElim
