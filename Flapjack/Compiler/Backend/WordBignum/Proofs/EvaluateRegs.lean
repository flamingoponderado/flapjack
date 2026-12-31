module

public import Flapjack.Compiler.Backend.WordBignum.Proofs.HeapLemmas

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

end EvaluateRegsSupport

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

end Flapjack.Compiler.Backend.WordBignum
