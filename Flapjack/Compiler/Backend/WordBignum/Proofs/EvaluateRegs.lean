module

public import Flapjack.Compiler.Backend.WordBignum.Proofs.HeapLemmas
public import Mathlib.Data.List.Forall2

@[expose] public section

/-! Register save/load evaluation lemmas of
`cakeml/compiler/backend/proofs/word_bignumProofScript.sml`. -/
namespace Flapjack.Compiler.Backend.WordBignum

open Flapjack

namespace EvaluateRegsSupport

theorem holFmapAsFiniteSupportWitness {width : Nat} [NeZero width] {C : Type} {F : Type} :
    (∀ (state : WordSemStateBroad width C F) (h : state.FiniteSupport),
        (WordSemStateBroad.ofBroad state h).toBroad = state) ∧
      (∀ state : WordSemStateFiniteExact width C F,
        WordSemStateBroad.ofBroad state.toBroad state.toBroad_finiteSupport = state) :=
  WordSemStateExact.holFmapAsFiniteSupportWitness

theorem holFmapAsFiniteSupportRelationWitness_MiniState {width : Nat} [NeZero width] :
    (∀ s : MiniStateBroad width, (MiniState.ofBroad s).toBroad = s) ∧
      (∀ s : MiniState width, MiniState.ofBroad s.toBroad = s) :=
  Flapjack.Compiler.Backend.WordBignum.holFmapAsFiniteSupportWitness

theorem holFmapAsFiniteSupportRelationWitness_WordSemStateFiniteExact
    {width : Nat} [NeZero width] {C : Type} {F : Type} :
    (∀ (state : WordSemStateBroad width C F) (h : state.FiniteSupport),
        (WordSemStateBroad.ofBroad state h).toBroad = state) ∧
      (∀ state : WordSemStateFiniteExact width C F,
        WordSemStateBroad.ofBroad state.toBroad state.toBroad_finiteSupport = state) :=
  WordSemStateExact.holFmapAsFiniteSupportWitness

end EvaluateRegsSupport

private theorem stateRel_setVar {width : Nat} [NeZero width] {β C F : Type}
    (s1 : MiniState width) (t1 : WordSemStateFiniteExact width C F)
    (cs2 : β × List (Mini (BitVec width) × Nat × WordLangProgHOL (BitVec width)))
    (t0 : WordSemStateFiniteExact width C F)
    (frame : ((BitVec width × WordLocW width) → Prop) → Prop)
    (key : Nat) (value : WordLocW width)
    (hrel : stateRel s1 t1 cs2 t0 frame) :
    stateRel s1 (WordSemStateFiniteExact.setVar key value t1) cs2 t0 frame := by
  obtain ⟨hc, ha, hr, hcode, hdiv, htd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14⟩ := hrel
  refine ⟨?_, ?_, ?_, hcode, hdiv, htd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14⟩
  · simpa [WordSemStateFiniteExact.setVar] using hc
  · simpa [WordSemStateFiniteExact.setVar] using ha
  · simpa [WordSemStateFiniteExact.setVar] using hr

private theorem listUpdateSpt_insert_head {α : Type} [Nonempty α]
    (xs : List Nat) (ys : List α) (t : Spt α) (key : Nat) (value : α)
    (hnotmem : key ∉ xs) (hlen : xs.length = ys.length) :
    listUpdateSpt xs ys (sptInsert key value t) =
      sptInsert key value (listUpdateSpt xs ys t) := by
  induction xs generalizing ys t with
  | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons head tail ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          have hne : head ≠ key := by
            intro heq
            exact hnotmem (by
              rw [← heq]
              exact List.mem_cons_self)
          have hnotmemTail : key ∉ tail := by
            intro hmem
            exact hnotmem (List.mem_cons_of_mem head hmem)
          have hlenTail : tail.length = ys.length := by
            simp only [List.length_cons] at hlen
            omega
          simp only [listUpdateSpt]
          rw [ih ys t hnotmemTail hlenTail]
          exact sptInsert_swap head key y value _ hne

/-- HOL `evaluate_SaveRegs` (`word_bignumProofScript.sml:597`): saving the
register list stores its word payloads in the matching temporaries. The
`LIST_REL` premise is `List.Forall₂`, `ALL_DISTINCT` is `Nodup`, and
`EVERY` over the bound 25 is a membership universal.
Length note: HOL is 20 lines (597-616). Lean is 63 lines (about 3.2x,
disclosed over 2x). -/
@[hol "cakeml/compiler/backend/proofs/word_bignumProofScript.sml" "evaluate_SaveRegs"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem evaluate_saveRegs {width : Nat} [NeZero width] {C F : Type}
    (save_regs : List Nat) (t7 : WordSemStateFiniteExact width C F)
    (vals : List (BitVec width)) :
    (List.Forall₂ (fun n v => sptLookup (n + 2) t7.locals = some (.word v))
        save_regs vals ∧
      save_regs.Nodup ∧ ∀ n ∈ save_regs, n < 25) →
      WordSemStateFiniteExact.evaluate (WordBignum.saveRegs save_regs) t7 =
        (none, { t7 with store := listStore save_regs (vals.map .word) t7.store }) := by
  have hseq := (WordSemStateFiniteExact.evaluate_def_rebound (width := width)
    (C := C) (F := F)).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hset := (WordSemStateFiniteExact.evaluate_def_rebound (width := width)
    (C := C) (F := F)).2.2.2.2.2.2.2.1
  induction save_regs generalizing t7 vals with
  | nil =>
      intro h
      rcases h with ⟨hrel, _, _⟩
      cases vals with
      | nil =>
          have hskip := (WordSemStateFiniteExact.evaluate_def_rebound (width := width)
            (C := C) (F := F)).1
          simp [saveRegs, listStore, hskip]
      | cons value values => cases hrel
  | cons n ns ih =>
      intro h
      rcases h with ⟨hrel, hnodup, hbound⟩
      cases vals with
      | nil => cases hrel
      | cons v vs =>
          cases hrel with
          | cons hlook hrelTail =>
            have hnodup' := List.nodup_cons.mp hnodup
            have hnotmem : n ∉ ns := hnodup'.1
            have hnodupTail : ns.Nodup := hnodup'.2
            have hnlt : n < 25 := hbound n List.mem_cons_self
            have hboundTail : ∀ x ∈ ns, x < 25 :=
              fun x hx => hbound x (List.mem_cons_of_mem n hx)
            have hsetRun : WordSemStateFiniteExact.evaluate
                (.set (.temp (BitVec.ofNat 5 n)) (.var (n + 2))) t7 =
                (none, WordSemStateFiniteExact.setStore
                  (.temp (BitVec.ofNat 5 n)) (.word v) t7) := by
              rw [hset]
              simp [WordSemStateFiniteExact.wordExp, WordSemStateFiniteExact.getVar, hlook,
                WordSemStateFiniteExact.setStore]
            have hstep : WordSemStateFiniteExact.evaluate
                (WordBignum.saveRegs (n :: ns)) t7 =
                WordSemStateFiniteExact.evaluate (WordBignum.saveRegs ns)
                  (WordSemStateFiniteExact.setStore
                    (.temp (BitVec.ofNat 5 n)) (.word v) t7) := by
              simp only [saveRegs]
              rw [hseq, hsetRun]
            rw [hstep]
            let s99 := WordSemStateFiniteExact.setStore
              (.temp (BitVec.ofNat 5 n)) (.word v) t7
            have hrelTail' : List.Forall₂
                (fun k w => sptLookup (k + 2) s99.locals = some (.word w)) ns vs := by
              simpa [s99, WordSemStateFiniteExact.setStore] using hrelTail
            rw [ih s99 vs ⟨hrelTail', hnodupTail, hboundTail⟩]
            congr 1
            simp only [s99, WordSemStateFiniteExact.setStore, listStore, holHd]
            have hcomm := listStore_FUPDATE ns (t7.store) (vs.map .word) n v
              ⟨hnotmem, hnlt, hboundTail⟩
            rw [hcomm]
            simp

/-- HOL `evaluate_LoadRegs` (`word_bignumProofScript.sml:542`): loading the
saved registers reads each value from the matching temporary in the store and
writes it into the local variable `n + 2`, so evaluation of the program under
`LoadRegs` equals evaluation under the updated locals. The premise keeps HOL's
state relation, the bound 25, distinctness and the register-value `LIST_REL`.
Length note: HOL is 32 lines (542-573). Lean is 119 lines including the two
private helpers (about 3.7x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/proofs/word_bignumProofScript.sml" "evaluate_LoadRegs"
  (fmap_as_finite_support_relation :=
    [MiniState.regs, WordSemStateFiniteExact.store])
  (words_as_type_indexed_bitvec)]
theorem evaluate_loadRegs {width : Nat} [NeZero width] {β C F : Type}
    (saveRegs : List Nat) (vals : List (BitVec width))
    (t1 : WordSemStateFiniteExact width C F)
    (s1 : MiniState width)
    (cs2 : β × List (Mini (BitVec width) × Nat × WordLangProgHOL (BitVec width)))
    (t0 : WordSemStateFiniteExact width C F)
    (frame : ((BitVec width × WordLocW width) → Prop) → Prop)
    (p : WordLangProgHOL (BitVec width)) :
    (stateRel s1 t1 cs2 t0 frame ∧
      (∀ n ∈ saveRegs, n < 25) ∧ saveRegs.Nodup ∧
      List.Forall₂ (fun n v => s1.regs.lookup n = some v) saveRegs vals) →
      WordSemStateFiniteExact.evaluate (loadRegs saveRegs p) t1 =
        WordSemStateFiniteExact.evaluate p
          { t1 with locals :=
              listUpdateSpt (saveRegs.map (· + 2)) (vals.map .word) t1.locals } := by
  induction saveRegs generalizing t1 vals with
  | nil =>
      intro hprem
      rcases hprem with ⟨_, _, _, hrel2⟩
      cases vals with
      | nil => simp [loadRegs, listUpdateSpt]
      | cons _ _ => cases hrel2
  | cons head rest ih =>
      intro hprem
      rcases hprem with ⟨hrel, hbound, hnodup, hrel2⟩
      cases vals with
      | nil => cases hrel2
      | cons v vs =>
          cases hrel2 with
          | cons hlook hrelTail =>
              have hnodupPair := List.nodup_cons.mp hnodup
              have hnotmem : head ∉ rest := hnodupPair.1
              have hnodupRest : rest.Nodup := hnodupPair.2
              have hboundTail : ∀ n ∈ rest, n < 25 :=
                fun n hn => hbound n (List.mem_cons_of_mem head hn)
              have hrelSet : stateRel s1
                  (WordSemStateFiniteExact.setVar (head + 2) (.word v) t1)
                  cs2 t0 frame :=
                stateRel_setVar s1 t1 cs2 t0 frame (head + 2) (.word v) hrel
              have hstore : t1.store.lookup (.temp (BitVec.ofNat 5 head)) =
                  some (.word v) := by
                obtain ⟨_, _, hr, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                  _⟩ := hrel
                exact (hr head v hlook).2
              have hseq := (WordSemStateFiniteExact.evaluate_def_rebound
                (width := width) (C := C) (F := F)).2.2.2.2.2.2.2.2.2.2.2.2.1
              have hget := (WordSemStateFiniteExact.evaluate_def_rebound
                (width := width) (C := C) (F := F)).2.2.2.2.2.2.1
              have hstep : WordSemStateFiniteExact.evaluate
                  (loadRegs (head :: rest) p) t1 =
                  WordSemStateFiniteExact.evaluate (loadRegs rest p)
                    (WordSemStateFiniteExact.setVar (head + 2) (.word v) t1) := by
                simp only [loadRegs]
                rw [hseq]
                have hgetRun : WordSemStateFiniteExact.evaluate
                    (.get (head + 2) (.temp (BitVec.ofNat 5 head))) t1 =
                    (none, WordSemStateFiniteExact.setVar (head + 2) (.word v) t1) := by
                  rw [hget]
                  simp [WordSemStateFiniteExact.getStore, hstore]
                rw [hgetRun]
              have hlen : (rest.map (· + 2)).length =
                  (vs.map (fun w : BitVec width => WordLocW.word w)).length := by
                have hlenRel : rest.length = vs.length :=
                  List.Forall₂.length_eq hrelTail
                simp [hlenRel]
              have hnotmemShifted : (head + 2) ∉ rest.map (· + 2) := by
                intro hmem
                rcases List.mem_map.mp hmem with ⟨n, hn, heq⟩
                have hnEq : n = head := by omega
                exact hnotmem (hnEq ▸ hn)
              have hswap := listUpdateSpt_insert_head (rest.map (· + 2))
                (vs.map .word) t1.locals (head + 2) (.word v) hnotmemShifted hlen
              rw [hstep]
              rw [ih vs (WordSemStateFiniteExact.setVar (head + 2) (.word v) t1)
                ⟨hrelSet, hboundTail, hnodupRest, hrelTail⟩]
              simp [List.map_cons, listUpdateSpt, WordSemStateFiniteExact.setVar, hswap]

end Flapjack.Compiler.Backend.WordBignum
