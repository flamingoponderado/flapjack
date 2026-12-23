module

public import Flapjack.Compiler.Backend.WordElim.Proofs.Definitions
public import Flapjack.Compiler.Backend.WordElim.Proofs.Locations
public import Flapjack.Compiler.Backend.WordElim.Proofs.Memory
public import Flapjack.Compiler.Backend.Semantics.WordSem
public import Flapjack.Misc.FiniteMapRange
public import Flapjack.Misc.SetToList
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Image

@[expose] public section

/-!
# Store and memory location lemmas of HOL `word_elimProof`

Counterpart of `cakeml/compiler/backend/proofs/word_elimProofScript.sml:130-158`
and `:307-334`: the `domain_get_store`, `get_store_update`,
`domain_get_memory` and `get_memory_update` lemmas over the tagged
`getStore`/`getMemory` of `WordElim.Proofs.Definitions`.  HOL's
`SET_TO_LIST` enumeration order is unspecified, so these statements observe
only the resulting *domain*, which is order-insensitive; the definitions carry
`(set_as_list_canonical)` for that rendering.

HOL's `n ∈ domain t` is `sptMem n t`; `store |+ (k,v)` is
`store.updateEq (k,v)`; `m⦇k ↦ v⦈` is the pointwise `if` update, as in the
`fun2set_update_eq` precedent.  The untagged helpers `holFrange_finite`,
`mem_foldl_sptInsert_ln` and `sptDomainSet_mem` are Flapjack infrastructure
with no separate HOL original.
-/

namespace Flapjack.Compiler.Backend.WordElim

open Flapjack.Compiler.Backend.FlatElim

/-- Flapjack-only helper: the range of a finite map is finite. -/
theorem holFrange_finite {α β : Type} [Nonempty β] (f : HolFiniteMapExact α β) :
    (holFrange f).Finite := by
  obtain ⟨keys, hkeys⟩ := f.finiteSupport
  have hdomain : f.domain.Finite := (List.finite_toSet keys).subset (by
    intro key hkey
    exact hkeys key hkey)
  have himage : holFrange f = holFapply f '' f.domain := by
    ext value
    simp [holFrange, Set.mem_image]
  rw [himage]
  exact hdomain.image (holFapply f)

/-- Flapjack-only helper: the memory image of a finite domain is finite, at the
    `getMemory` enumeration shape.  `BitVec width` is finite, so the domain set
    is a subset of the `2 ^ width` enumerated addresses. -/
theorem getMemory_image_finite {width : Nat} [NeZero width]
    (memory : BitVec width → WordLocW width) (mdomain : BitVec width → Bool) :
    (Set.image memory {address | mdomain address = true}).Finite := by
  have hdomain : ({address | mdomain address = true} : Set (BitVec width)).Finite := by
    refine (List.finite_toSet ((List.range (2 ^ width)).map (BitVec.ofNat width))).subset ?_
    intro address _
    simp only [Set.mem_ofPred_eq]
    rw [List.mem_map]
    exact ⟨address.toNat, List.mem_range.mpr address.isLt, by simp⟩
  exact finiteMdomMem {address | mdomain address = true} memory hdomain

/-- Flapjack-only helper: membership in the left fold that `getStore` and
    `getMemory` use, started from the empty tree. -/
theorem mem_foldl_sptInsert_ln (locations : List Nat) (key : Nat) :
    sptMem key (locations.foldl (fun accumulator location =>
      sptInsert location () accumulator) .ln) ↔ key ∈ locations := by
  rw [sptMem_foldl_sptInsert]
  simp

/-- Flapjack-only helper: membership in the `Set`-carrier bridge is domain
    membership. -/
theorem sptDomainSet_mem {α : Type} (tree : Spt α) (key : Nat) :
    key ∈ sptDomainSet tree ↔ sptMem key tree := Iff.rfl

/-- Exact HOL `domain_get_store` (`word_elimProofScript.sml:138-147`): the
    domain of `get_store` is exactly the set of `Loc` blocks in the store's
    range.  HOL's `FLOOKUP store k = SOME (Loc n n1)` is the canonical
    `HolFiniteMapExact.lookup`. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "domain_get_store"
  (fmap_as_finite_support_parameters := [store]) (words_as_type_indexed_bitvec)]
theorem domain_getStore {width : Nat} [NeZero width] (n : Nat)
    (store : HolFiniteMapExact WordStoreHOL (WordLocW width)) :
    sptMem n (getStore store) ↔ ∃ k n1, store.lookup k = some (.loc n n1) := by
  classical
  rw [getStore, mem_foldl_sptInsert_ln, List.mem_filterMap]
  constructor
  · rintro ⟨value, hvalue, hdest⟩
    rw [mem_setToList _ (holFrange_finite store), inFrangeFlookup] at hvalue
    obtain ⟨key, hkey⟩ := hvalue
    obtain ⟨offset, hloc⟩ := (destWordLoc_eq_some_iff value n).mp hdest
    exact ⟨key, offset, by rw [hkey, hloc]⟩
  · rintro ⟨key, offset, hkey⟩
    exact ⟨.loc n offset, by
      rw [mem_setToList _ (holFrange_finite store), inFrangeFlookup]
      exact ⟨key, hkey⟩, by simp⟩

/-- Canonical map codec roundtrip for `domain_get_store`'s store parameter. -/
theorem holFmapAsFiniteSupportParamWitness_domain_getStore_store {width : Nat} [NeZero width]
    (store : HolFiniteMapExact WordStoreHOL (WordLocW width)) (key : WordStoreHOL) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad store)).lookup key = store.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad store)).finiteSupport =
      store.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad store) = store := by
  cases store
  exact ⟨rfl, rfl, rfl⟩

/-- Exact HOL `get_store_update` (`word_elimProofScript.sml:149-158`): updating
    one store entry adds at most the location of the new value to the
    collected domain. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "get_store_update"
  (fmap_as_finite_support_parameters := [store]) (words_as_type_indexed_bitvec)]
theorem getStore_update {width : Nat} [NeZero width]
    (store : HolFiniteMapExact WordStoreHOL (WordLocW width))
    (k : WordStoreHOL) (v : WordLocW width) :
    sptDomainSet (getStore (store.updateEq (k, v))) ⊆
      sptDomainSet (getStore store) ∪
        (match destWordLoc v with
          | none => (∅ : Set Nat)
          | some location => {location}) := by
  intro n hn
  have hmem : sptMem n (getStore (store.updateEq (k, v))) := hn
  rw [domain_getStore] at hmem
  obtain ⟨key, offset, hlookup⟩ := hmem
  by_cases hkey : key = k
  · subst hkey
    rw [lookup_updateEq, ite_eq_left rfl] at hlookup
    injection hlookup with hvalue
    subst hvalue
    simp
  · rw [lookup_updateEq, ite_eq_right hkey] at hlookup
    exact Or.inl (by
      show sptMem n (getStore store)
      exact (domain_getStore n store).mpr ⟨key, offset, hlookup⟩)

/-- Canonical map codec roundtrip for `getStore_update`'s store parameter. -/
theorem holFmapAsFiniteSupportParamWitness_getStore_update_store {width : Nat} [NeZero width]
    (store : HolFiniteMapExact WordStoreHOL (WordLocW width)) (key : WordStoreHOL) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad store)).lookup key = store.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad store)).finiteSupport =
      store.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad store) = store := by
  cases store
  exact ⟨rfl, rfl, rfl⟩

/-- Exact HOL `domain_get_memory` (`word_elimProofScript.sml:307-320`): the
    domain of `get_memory` is exactly the set of `Loc` blocks in the memory
    image of the domain.  HOL's `k ∈ mdom` is `mdomain k = true`. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "domain_get_memory"
  (words_as_type_indexed_bitvec)]
theorem domain_getMemory {width : Nat} [NeZero width]
    (memory : BitVec width → WordLocW width) (mdomain : BitVec width → Bool)
    (n : Nat) :
    sptMem n (getMemory memory mdomain) ↔
      ∃ k n1, mdomain k = true ∧ memory k = .loc n n1 := by
  classical
  rw [getMemory, mem_foldl_sptInsert_ln, List.mem_filterMap]
  constructor
  · rintro ⟨value, hvalue, hdest⟩
    rw [mem_setToList _ (getMemory_image_finite memory mdomain), Set.mem_image] at hvalue
    obtain ⟨address, haddress, hmem⟩ := hvalue
    obtain ⟨offset, hloc⟩ := (destWordLoc_eq_some_iff value n).mp hdest
    exact ⟨address, offset, haddress, by rw [hmem, hloc]⟩
  · rintro ⟨address, offset, haddress, hmem⟩
    refine ⟨.loc n offset, ?_, by simp⟩
    rw [mem_setToList _ (getMemory_image_finite memory mdomain), Set.mem_image]
    exact ⟨address, haddress, hmem⟩

/-- Exact HOL `get_memory_update` (`word_elimProofScript.sml:322-334`):
    updating one memory cell adds at most the location of the new value to the
    collected domain.  HOL's `memory⦇k ↦ v⦈` is the pointwise `if` update. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "get_memory_update"
  (words_as_type_indexed_bitvec)]
theorem getMemory_update {width : Nat} [NeZero width] (k : BitVec width)
    (v : WordLocW width) (memory : BitVec width → WordLocW width)
    (mdomain : BitVec width → Bool) :
    sptDomainSet (getMemory (fun address => if address = k then v else memory address)
        mdomain) ⊆
      sptDomainSet (getMemory memory mdomain) ∪
        (match destWordLoc v with
          | none => (∅ : Set Nat)
          | some location => {location}) := by
  intro n hn
  have hmem : sptMem n (getMemory (fun address => if address = k then v else memory address)
      mdomain) := hn
  rw [domain_getMemory] at hmem
  obtain ⟨address, offset, haddress, hlookup⟩ := hmem
  by_cases hsame : address = k
  · subst hsame
    rw [ite_eq_left rfl] at hlookup
    subst hlookup
    simp
  · rw [ite_eq_right hsame] at hlookup
    exact Or.inl (by
      show sptMem n (getMemory memory mdomain)
      exact (domain_getMemory memory mdomain n).mpr ⟨address, offset, haddress, hlookup⟩)

namespace WordElimStoreMemorySupport

/-- Same-module canonical finite-support witness for the `fpRegs`/`store`
    fields named by the tagged `domain_find_loc_state` of this module. -/
theorem holFmapAsFiniteSupportWitness {width : Nat} [NeZero width] {C : Type} {F : Type} :
    (∀ (state : WordSemStateBroad width C F) (h : state.FiniteSupport),
        (WordSemStateBroad.ofBroad state h).toBroad = state) ∧
    (∀ state : WordSemStateFiniteExact width C F,
        WordSemStateBroad.ofBroad state.toBroad state.toBroad_finiteSupport = state) :=
  WordSemStateExact.holFmapAsFiniteSupportWitness

end WordElimStoreMemorySupport

/-- Exact HOL `domain_find_loc_state` (`word_elimProofScript.sml:344-350`): the
    collected domain is the union of the four component domains.  HOL's `∪`
    chains left-associatively, while `find_loc_state` unions the components in
    two pairs; the statement keeps HOL's order and the proof reassociates. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "domain_find_loc_state"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem domain_findLocState {width : Nat} [NeZero width] {C : Type} {F : Type}
    (s : WordSemStateFiniteExact width C F) :
    sptDomainSet (findLocState s) =
      sptDomainSet (getLocals s.locals) ∪ sptDomainSet (getStore s.store) ∪
        sptDomainSet (getStack s.stack) ∪
          sptDomainSet (getMemory s.memory s.mdomain) := by
  rw [findLocState]
  funext n
  apply propext
  change n ∈ sptDomainSet (sptUnion (sptUnion (getLocals s.locals) (getStore s.store))
      (sptUnion (getStack s.stack) (getMemory s.memory s.mdomain))) ↔
    n ∈ (sptDomainSet (getLocals s.locals) ∪ sptDomainSet (getStore s.store) ∪
      sptDomainSet (getStack s.stack) ∪ sptDomainSet (getMemory s.memory s.mdomain))
  simp only [sptDomainSet_mem, sptMem_sptUnion, Set.mem_union]
  tauto

/-- Exact HOL `get_memory_write_bytearray_lemma`
    (`word_elimProofScript.sml:477-492`): writing a byte array into memory adds
    no location that was not already reachable.  HOL's free variables are `mem`,
    `mdom`, `reachable`, `c`, `r` and `be` in that order; `reachable` is an
    arbitrary `num_map`, so the Lean statement keeps the same polymorphism over
    its value type.  HOL's `Induct_on r` becomes the list induction here, and
    each step is the tagged `mem_store_byte_aux_def` rendering followed by the
    tagged `get_memory_update` subset, exactly as in the HOL proof. -/
@[hol "cakeml/compiler/backend/proofs/word_elimProofScript.sml" "get_memory_write_bytearray_lemma"
  (words_as_type_indexed_bitvec)]
theorem getMemory_writeBytearrayExact_subset {width : Nat} [NeZero width] {β : Type}
    (memory : BitVec width → WordLocW width) (mdomain : BitVec width → Bool)
    (reachable : Spt β) (address : BitVec width) (bytes : List (BitVec 8))
    (bigEndian : Bool) :
    sptDomainSet (getMemory memory mdomain) ⊆ sptDomainSet reachable →
      sptDomainSet
        (getMemory (writeBytearrayExact address bytes memory mdomain bigEndian) mdomain) ⊆
        sptDomainSet reachable := by
  intro hsub
  induction bytes generalizing address with
  | nil => simpa [writeBytearrayExact] using hsub
  | cons byte bytes ih =>
      simp only [writeBytearrayExact]
      cases hstore : memStoreByteAuxExact
          (writeBytearrayExact (address + 1) bytes memory mdomain bigEndian)
          mdomain bigEndian address byte with
      | none => simpa [hstore] using hsub
      | some newMemory =>
          have ih' : sptDomainSet (getMemory
              (writeBytearrayExact (address + 1) bytes memory mdomain bigEndian) mdomain) ⊆
              sptDomainSet reachable := ih (address + 1)
          simp only [memStoreByteAuxExact] at hstore
          split at hstore
          · rename_i value hvalue
            split at hstore
            · rename_i hdom
              obtain rfl := Option.some.inj hstore
              refine Set.Subset.trans ?_ ih'
              refine Set.Subset.trans (getMemory_update (riscvByteAlignHOL address) (.word _)
                (writeBytearrayExact (address + 1) bytes memory mdomain bigEndian) mdomain) ?_
              simp [destWordLoc]
            · simp at hstore
          · simp at hstore

end Flapjack.Compiler.Backend.WordElim
