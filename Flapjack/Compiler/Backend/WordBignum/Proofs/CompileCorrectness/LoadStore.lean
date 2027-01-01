module

public import Flapjack.Compiler.Backend.WordBignum.Proofs.CompileCorrectness

@[expose] public section

/-! Load and Store cases of the `compile_thm` proof
(`word_bignumProofScript.sml`), split out of `CompileCorrectness.lean`. -/

namespace Flapjack.Compiler.Backend.WordBignum

open Flapjack
open Flapjack.Misc
open Flapjack.SetSep
open Flapjack.Compiler.Encoders.Asm
open Flapjack.Compiler.Backend.StackRemove

private def seqBase (a : Address) : WordStoreHOL :=
  match a with
  | .out => tempOut
  | .in2 => tempIn2
  | .in1 => tempIn1

private theorem seqIndex_eq_seqBase {width : Nat} [NeZero width]
    (i r : Nat) (a : Address) (p : WordLangProgHOL (BitVec width)) :
    seqIndex i r a p = .seq (.assign i (.op .add
      [.lookup (seqBase a),
       .shift .lsl (.lookup (.temp (BitVec.ofNat 5 r)))
         (.const (BitVec.ofNat width (wordShiftAmount width)))])) p := by
  cases a
  all_goals rfl

private theorem wordShiftHOL_lsl_shift {width : Nat} [NeZero width]
    (w : BitVec width) (hgood : goodDimindex width) :
    wordShiftHOL .lsl w (BitVec.ofNat width (wordShiftAmount width)).toNat =
      some (w * bytesInWord width) := by
  rcases hgood with rfl | rfl
  · have hw : wordShiftAmount 32 = 2 := by simp [wordShiftAmount]
    have hcond : ¬ (wordShiftAmount 32 % 2 ^ 32 ≠ 0 ∧
        32 ≤ wordShiftAmount 32 % 2 ^ 32) := by
      rw [hw]
      decide
    have hto : (BitVec.ofNat 32 (wordShiftAmount 32)).toNat =
        wordShiftAmount 32 % 2 ^ 32 := by
      simp [BitVec.toNat_ofNat]
    have hshift := shiftEqBytesInWord (width := 32) w (Or.inl rfl)
    unfold wordShiftHOL
    rw [hto]
    simp only [hcond, ite_false]
    rw [hshift]
  · have hw : wordShiftAmount 64 = 3 := by simp [wordShiftAmount]
    have hcond : ¬ (wordShiftAmount 64 % 2 ^ 64 ≠ 0 ∧
        64 ≤ wordShiftAmount 64 % 2 ^ 64) := by
      rw [hw]
      decide
    have hto : (BitVec.ofNat 64 (wordShiftAmount 64)).toNat =
        wordShiftAmount 64 % 2 ^ 64 := by
      simp [BitVec.toNat_ofNat]
    have hshift := shiftEqBytesInWord (width := 64) w (Or.inr rfl)
    unfold wordShiftHOL
    rw [hto]
    simp only [hcond, ite_false]
    rw [hshift]

private theorem wordExp_add_lookup_shift {width : Nat} [NeZero width] {C F : Type}
    (t : WordSemStateFiniteExact width C F) (a : Address) (r : Nat)
    (b w : BitVec width) (hgood : goodDimindex width)
    (hbase : t.store.lookup (seqBase a) = some (.word b))
    (hreg : t.store.lookup (.temp (BitVec.ofNat 5 r)) = some (.word w)) :
    WordSemStateFiniteExact.wordExp t
      (.op .add [.lookup (seqBase a),
        .shift .lsl (.lookup (.temp (BitVec.ofNat 5 r)))
          (.const (BitVec.ofNat width (wordShiftAmount width)))]) =
      some (.word (b + w * bytesInWord width)) := by
  have hshift := wordShiftHOL_lsl_shift w hgood
  simp only [WordSemStateFiniteExact.wordExp, WordSemStateFiniteExact.getStore,
    List.attach_cons, List.attach_nil, List.map_cons, List.map_nil,
    hbase, hreg, hshift, Option.map_some, theWords, wordOpHOL, wordOp,
    List.foldr_cons, List.foldr_nil]
  simp

private theorem evaluate_seqIndex {width : Nat} [NeZero width] {C F : Type}
    (i r : Nat) (a : Address) (p : WordLangProgHOL (BitVec width))
    (t : WordSemStateFiniteExact width C F) (b w : BitVec width)
    (hgood : goodDimindex width)
    (hbase : t.store.lookup (seqBase a) = some (.word b))
    (hreg : t.store.lookup (.temp (BitVec.ofNat 5 r)) = some (.word w)) :
    WordSemStateFiniteExact.evaluate (seqIndex i r a p) t =
      WordSemStateFiniteExact.evaluate p
        (WordSemStateFiniteExact.setVar i (.word (b + w * bytesInWord width)) t) := by
  rw [seqIndex_eq_seqBase]
  have hword := wordExp_add_lookup_shift t a r b w hgood hbase hreg
  have hevalassign : WordSemStateFiniteExact.evaluate
      (.assign i (.op .add [.lookup (seqBase a),
        .shift .lsl (.lookup (.temp (BitVec.ofNat 5 r)))
          (.const (BitVec.ofNat width (wordShiftAmount width)))])) t =
      (none, WordSemStateFiniteExact.setVar i (.word (b + w * bytesInWord width)) t) := by
    rw [evaluate_assign_rebound, hword]
  rw [evaluate_seq_rebound, hevalassign]

private theorem starWordList_mem {width : Nat} [NeZero width] {β : Type}
    (base : BitVec width) (xs : List β) (index : Nat) (hb : index < xs.length)
    {rest : ((BitVec width × β) → Prop) → Prop}
    {m : BitVec width → β} {dm : BitVec width → Prop}
    (hstar : SetSep.star (Misc.wordList base xs) rest (SetSep.fun2Set (m, dm))) :
    m (base + bytesInWord width * BitVec.ofNat width index) = xs[index] ∧
      dm (base + bytesInWord width * BitVec.ofNat width index) := by
  rcases hstar with ⟨first, second, partition, hlist, hrest⟩
  have hmem := StackHeap.wordListNth base xs first index hb hlist
  have hin : SetSep.fun2Set (m, dm)
      (base + bytesInWord width * BitVec.ofNat width index, xs[index]) := by
    rw [← partition.1]
    exact Or.inl hmem
  exact (SetSep.fun2SetThm m dm _ _).mp hin

private theorem bitVec_ofNat_toNat {width : Nat} [NeZero width] (w : BitVec width) :
    BitVec.ofNat width w.toNat = w := by
  apply BitVec.eq_of_toNat_eq
  simp

private theorem arrayRel_read_word {width : Nat} [NeZero width]
    (arr : Address → List (BitVec width))
    (v1 v2 v3 : Option (WordLocW width))
    (m : BitVec width → WordLocW width) (dm : BitVec width → Bool)
    (frame : ((BitVec width × WordLocW width) → Prop) → Prop)
    (ha : arrayRel arr v1 v2 v3 m dm frame)
    (a : Address) (w : BitVec width)
    (hbound : w.toNat < (arr a).length) :
    ∃ (base : BitVec width),
      (match a with | .in1 => v1 | .in2 => v2 | .out => v3) = some (.word base) ∧
      m (base + w * bytesInWord width) = .word (holEl w.toNat (arr a)) ∧
      dm (base + w * bytesInWord width) = true := by
  rcases ha with ⟨a1, a2, a3, rest1, rest2, hv1, hv2, hv3, hs1, hs2, hs3⟩
  let heapSet : (BitVec width × WordLocW width → Prop) :=
    SetSep.fun2Set (m, fun x => dm x = true)
  let mapWord : List (BitVec width) → List (WordLocW width) :=
    fun xs => xs.map (fun x => WordLocW.word x)
  have haw : ∀ (base : BitVec width) (xs : List (BitVec width))
      (rest : ((BitVec width × WordLocW width) → Prop) → Prop)
      (hindex : w.toNat < xs.length)
      (hstar : SetSep.star (Misc.wordList base (mapWord xs)) rest heapSet),
      m (base + w * bytesInWord width) = .word (holEl w.toNat xs) ∧
        dm (base + w * bytesInWord width) = true := by
    intro base xs rest hindex hstar
    have hboundMap : w.toNat < (mapWord xs).length := by simpa [mapWord] using hindex
    have hmem := starWordList_mem base (mapWord xs) w.toNat hboundMap hstar
    have hof := bitVec_ofNat_toNat w
    have hmul : bytesInWord width * BitVec.ofNat width w.toNat = w * bytesInWord width := by
      rw [hof, BitVec.mul_comm]
    rw [hmul] at hmem
    have hval : (mapWord xs)[w.toNat]'hboundMap = .word (holEl w.toNat xs) := by
      simp only [mapWord, List.getElem_map]
      rw [← holEl_eq_getElem w.toNat xs hindex]
    refine ⟨?_, ?_⟩
    · rw [hmem.1, hval]
    · rw [hmem.2]
  cases a with
  | in1 =>
    have hs1' : SetSep.star (Misc.wordList a1 (mapWord (arr .in1)))
        (SetSep.star (Misc.wordList a3 (mapWord (arr .out))) rest1) heapSet := by
      rw [← SetSep.starAssoc] at hs1
      simpa [mapWord, heapSet] using hs1
    have hlen : w.toNat < (arr .in1).length := by simpa using hbound
    obtain ⟨hmem, hdom⟩ := haw a1 (arr .in1) _ hlen hs1'
    exact ⟨a1, hv1, hmem, hdom⟩
  | in2 =>
    have hs2' : SetSep.star (Misc.wordList a2 (mapWord (arr .in2)))
        (SetSep.star (Misc.wordList a3 (mapWord (arr .out))) rest2) heapSet := by
      rw [← SetSep.starAssoc] at hs2
      simpa [mapWord, heapSet] using hs2
    have hlen : w.toNat < (arr .in2).length := by simpa using hbound
    obtain ⟨hmem, hdom⟩ := haw a2 (arr .in2) _ hlen hs2'
    exact ⟨a2, hv2, hmem, hdom⟩
  | out =>
    have hlen : w.toNat < (arr .out).length := by simpa using hbound
    have hs3' : SetSep.star (Misc.wordList a3 (mapWord (arr .out))) frame heapSet := by
      simpa [mapWord, heapSet] using hs3
    obtain ⟨hmem, hdom⟩ := haw a3 (arr .out) _ hlen hs3'
    exact ⟨a3, hv3, hmem, hdom⟩

private theorem stateRel_read_word {width : Nat} [NeZero width] {β C F : Type}
    (s : MiniState width) (t : WordSemStateFiniteExact width C F)
    (cs : β × List (CodeEntry width))
    (t0 : WordSemStateFiniteExact width C F)
    (frame : ((BitVec width × WordLocW width) → Prop) → Prop)
    (hrel : stateRel s t cs t0 frame) (a : Address) (w : BitVec width)
    (hbound : w.toNat < (s.arrays a).length) :
    ∃ (base : BitVec width),
      t.store.lookup (seqBase a) = some (.word base) ∧
      t.memory (base + w * bytesInWord width) = .word (holEl w.toNat (s.arrays a)) ∧
      t.mdomain (base + w * bytesInWord width) = true := by
  obtain ⟨_, ha, _⟩ := hrel
  obtain ⟨base, hlook, hmem, hdom⟩ := arrayRel_read_word s.arrays
    (t.store.lookup tempIn1) (t.store.lookup tempIn2) (t.store.lookup tempOut)
    t.memory t.mdomain frame ha a w hbound
  refine ⟨base, ?_, hmem, hdom⟩
  cases a
  all_goals simpa [seqBase] using hlook

private theorem starMiddle {α : Type} (p q r : (α → Prop) → Prop) :
    SetSep.star p (SetSep.star q r) = SetSep.star (SetSep.star q p) r := by
  rw [SetSep.starAssoc, SetSep.starComm p q]

private theorem stateRel_store_exists {width : Nat} [NeZero width] {β C F : Type}
    (s : MiniState width) (t : WordSemStateFiniteExact width C F)
    (cs : β × List (CodeEntry width))
    (t0 : WordSemStateFiniteExact width C F)
    (frame : ((BitVec width × WordLocW width) → Prop) → Prop)
    (w wr : BitVec width) (base : BitVec width)
    (hbound : w.toNat < (s.arrays .out).length)
    (hbase : t.store.lookup tempOut = some (.word base))
    (hrel : stateRel s t cs t0 frame) :
    stateRel (arrayWrite .out ((s.arrays .out).set w.toNat wr) s)
      { t with memory := fun key =>
          if key = base + w * bytesInWord width then .word wr else t.memory key }
      cs t0 frame := by
  obtain ⟨hc, ha, hr, hcode, hdiv, htd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14⟩ := hrel
  rcases ha with ⟨a1, a2, a3, rest1, rest2, hv1, hv2, hv3, hs1, hs2, hs3⟩
  have hbase3 : a3 = base := by
    apply WordLocW.word.inj
    exact Option.some.inj (hv3.symm.trans hbase)
  subst a3
  let outWords : List (WordLocW width) :=
    (s.arrays .out).map (fun x => WordLocW.word x)
  let in1Words : List (WordLocW width) :=
    (s.arrays .in1).map (fun x => WordLocW.word x)
  let in2Words : List (WordLocW width) :=
    (s.arrays .in2).map (fun x => WordLocW.word x)
  let heapSet : (BitVec width × WordLocW width → Prop) :=
    SetSep.fun2Set (t.memory, fun x => t.mdomain x = true)
  have hboundWords : w.toNat < outWords.length := by simpa [outWords] using hbound
  have hof := bitVec_ofNat_toNat w
  have hmuladdr : base + bytesInWord width * BitVec.ofNat width w.toNat =
      base + w * bytesInWord width := by
    rw [hof, BitVec.mul_comm]
  have hwordSet : outWords.set w.toNat (.word wr) =
      ((s.arrays .out).set w.toNat wr).map (fun x => WordLocW.word x) := by
    simp [outWords]
  let dom : BitVec width → Prop := fun x => t.mdomain x = true
  have hs1' : SetSep.star (Misc.wordList base outWords)
      (SetSep.star (Misc.wordList a1 in1Words) rest1) heapSet := by
    have h := hs1
    rw [SetSep.starComm (Misc.wordList a1 in1Words) (Misc.wordList base outWords)] at h
    rw [← SetSep.starAssoc] at h
    simpa [heapSet, in1Words, outWords] using h
  have hs2' : SetSep.star (Misc.wordList base outWords)
      (SetSep.star (Misc.wordList a2 in2Words) rest2) heapSet := by
    have h := hs2
    rw [SetSep.starComm (Misc.wordList a2 in2Words) (Misc.wordList base outWords)] at h
    rw [← SetSep.starAssoc] at h
    simpa [heapSet, in2Words, outWords] using h
  have hs3' : SetSep.star (Misc.wordList base outWords) frame heapSet := by
    simpa [heapSet, outWords] using hs3
  have hwrite1 := StackHeapWrites.stackWrite (width := width)
    (values := outWords) (base := base)
    (frame := SetSep.star (Misc.wordList a1 in1Words) rest1)
    (memory := t.memory) (domain := dom) w.toNat (.word wr) ⟨hs1', hboundWords⟩
  have hwrite2 := StackHeapWrites.stackWrite (width := width)
    (values := outWords) (base := base)
    (frame := SetSep.star (Misc.wordList a2 in2Words) rest2)
    (memory := t.memory) (domain := dom) w.toNat (.word wr) ⟨hs2', hboundWords⟩
  have hwrite3 := StackHeapWrites.stackWrite (width := width)
    (values := outWords) (base := base) (frame := frame)
    (memory := t.memory) (domain := dom) w.toNat (.word wr) ⟨hs3', hboundWords⟩
  simp only [hmuladdr, hwordSet] at hwrite1 hwrite2 hwrite3
  let newOut : List (WordLocW width) :=
    ((s.arrays .out).set w.toNat wr).map (fun x => WordLocW.word x)
  have hw1 : SetSep.star (SetSep.star (Misc.wordList a1 in1Words)
      (Misc.wordList base newOut)) rest1
      (SetSep.fun2Set ((fun key => if key = base + w * bytesInWord width
          then .word wr else t.memory key), dom)) := by
    rw [starMiddle] at hwrite1
    simpa [newOut, dom, heapSet] using hwrite1
  have hw2 : SetSep.star (SetSep.star (Misc.wordList a2 in2Words)
      (Misc.wordList base newOut)) rest2
      (SetSep.fun2Set ((fun key => if key = base + w * bytesInWord width
          then .word wr else t.memory key), dom)) := by
    rw [starMiddle] at hwrite2
    simpa [newOut, dom, heapSet] using hwrite2
  have hw3 : SetSep.star (Misc.wordList base newOut) frame
      (SetSep.fun2Set ((fun key => if key = base + w * bytesInWord width
          then .word wr else t.memory key), dom)) := by
    simpa [newOut, dom, heapSet] using hwrite3
  refine ⟨?_, ?_, ?_, hcode, hdiv, htd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · simpa [arrayWrite] using hc
  · refine ⟨a1, a2, base, rest1, rest2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hv1
    · simpa using hv2
    · simpa using hv3
    · simpa [arrayWrite, in1Words, newOut, heapSet] using hw1
    · simpa [arrayWrite, in2Words, newOut, heapSet] using hw2
    · simpa [arrayWrite, newOut, heapSet] using hw3
  · intro a v hv
    have hv' : s.regs.lookup a = some v := by simpa [arrayWrite] using hv
    have hoda := hr a v hv'
    refine ⟨hoda.1, ?_⟩
    simpa [WordSemStateFiniteExact.setStore] using hoda.2
  · simpa using h1
  · simpa using h2
  · simpa using h3
  · simpa using h4
  · simpa using h5
  · simpa using h6
  · simpa using h7
  · simpa using h8
  · simpa using h9
  · simpa using h10
  · simpa using h11
  · simpa using h12
  · simpa using h13
  · intro name hname
    simpa using h14 name hname

private theorem storeLookupTempWord {width : Nat} [NeZero width] {β C F : Type}
    (s : MiniState width) (t : WordSemStateFiniteExact width C F)
    (cs : β × List (CodeEntry width))
    (t0 : WordSemStateFiniteExact width C F)
    (frame : ((BitVec width × WordLocW width) → Prop) → Prop)
    (r : Nat) (w : BitVec width)
    (hrel : stateRel s t cs t0 frame) (hlook : s.regs.lookup r = some w) :
    t.store.lookup (.temp (BitVec.ofNat 5 r)) = some (.word w) := by
  have hdom : r ∈ s.regs.dom := by
    simp [HolFiniteMapExact.dom, hlook]
  have hfd := stateRel_IN_FDOM s t cs t0 frame r ⟨hrel, hdom⟩
  have hne : t.store.lookup (.temp (BitVec.ofNat 5 r)) ≠ none := by
    simpa [HolFiniteMapExact.dom] using hfd.1
  cases hl : t.store.lookup (.temp (BitVec.ofNat 5 r)) with
  | none => exact absurd hl hne
  | some v =>
    have hv : v = .word w := by
      rw [← holFapply_of_lookup hl, hfd.2, holFapply_of_lookup hlook]
    rw [hv]

theorem compilePost_store {width : Nat} [NeZero width] {β C F : Type}
    (rec : Option (Mini (BitVec width))) (s : MiniState width)
    (r1 r2 : Nat) (w wr : BitVec width)
    (hpreE : s.regs.lookup r2 = some w ∧ s.regs.lookup r1 = some wr ∧
      w.toNat < (s.arrays .out).length) :
    CompilePost (width := width) (β := β) (C := C) (F := F) rec s
      (.store r1 r2) (.inr (arrayWrite .out ((s.arrays .out).set w.toNat wr) s)) := by
  intro n l i cs p1c l1 i1 cs1 cs2 t1 retVal p9 t0 frame hpre
  rcases hpre with ⟨hcomp, hrel, hpos, hsyn, hsub, hrec, hloop, hget, hgood⟩
  have hsyn' := hsyn
  simp only [syntaxOk, syntaxOkAux] at hsyn'
  obtain ⟨hr1lt, hr2lt⟩ := hsyn'
  rw [compile_store] at hcomp
  simp only [Prod.mk.injEq] at hcomp
  rcases hcomp with ⟨hp1, hl1, hi1, hcs1⟩
  subst p1c
  subst l1
  subst i1
  subst cs1
  obtain ⟨base, hbaseLook, _, hdom⟩ :=
    stateRel_read_word s t1 cs2 t0 frame hrel .out w hpreE.2.2
  have htemp1 := storeLookupTempWord s t1 cs2 t0 frame r1 wr hrel hpreE.2.1
  have htemp2 := storeLookupTempWord s t1 cs2 t0 frame r2 w hrel hpreE.1
  have hfd1 := stateRel_IN_FDOM s t1 cs2 t0 frame r1
    ⟨hrel, by simp [HolFiniteMapExact.dom, hpreE.2.1]⟩
  have hfw1 : holFapply t1.store (.temp (BitVec.ofNat 5 r1)) = .word wr := by
    rw [hfd1.2, holFapply_of_lookup hpreE.2.1]
  let addr := base + w * bytesInWord width
  let tA := WordSemStateFiniteExact.setVar i (.word wr) t1
  let tB := WordSemStateFiniteExact.setVar (i + 1) (.word addr) tA
  let t_store : WordSemStateFiniteExact width C F :=
    { tB with memory := fun key =>
        if key = base + w * bytesInWord width then .word wr else tB.memory key }
  let body : WordLangProgHOL (BitVec width) := .store (.var (i + 1)) i
  have htemp1dom : (.temp (BitVec.ofNat 5 r1)) ∈ t1.store.dom := hfd1.1
  have hbaseA : tA.store.lookup (seqBase .out) = some (.word base) := by
    simpa [tA, WordSemStateFiniteExact.setVar] using hbaseLook
  have hreg2A : tA.store.lookup (.temp (BitVec.ofNat 5 r2)) = some (.word w) := by
    simpa [tA, WordSemStateFiniteExact.setVar] using htemp2
  have hevalTemp : WordSemStateFiniteExact.evaluate
      (seqTemp i r1 (seqIndex (i + 1) r2 .out body)) t1 =
      WordSemStateFiniteExact.evaluate (seqIndex (i + 1) r2 .out body) tA := by
    rw [evaluate_seqTemp, ite_eq_left htemp1dom]
    simp only [hfw1, tA]
  have hevalSeqIndex : WordSemStateFiniteExact.evaluate
      (seqIndex (i + 1) r2 .out body) tA =
      WordSemStateFiniteExact.evaluate body tB :=
    evaluate_seqIndex (i + 1) r2 .out body tA base w hgood hbaseA hreg2A
  have hgetAddrB : WordSemStateFiniteExact.getVar (i + 1) tB = some (.word addr) := by
    simp [tB, WordSemStateFiniteExact.getVarSetVar]
  have hgetValB : WordSemStateFiniteExact.getVar i tB = some (.word wr) := by
    simp [tB, tA, WordSemStateFiniteExact.getVarSetVar]
  have hwordAddrB : WordSemStateFiniteExact.wordExp tB (.var (i + 1)) =
      some (.word addr) := by
    simp only [WordSemStateFiniteExact.wordExp, hgetAddrB]
  have hdomB : tB.mdomain addr = true := by
    simpa [tB, tA, WordSemStateFiniteExact.setVar] using hdom
  have hmemStore : WordSemStateFiniteExact.memStore addr (.word wr) tB =
      some t_store := by
    unfold WordSemStateFiniteExact.memStore
    rw [show tB.mdomain addr = true from hdomB]
    simp only [ite_true]
    rfl
  have hevalStore : WordSemStateFiniteExact.evaluate body tB = (none, t_store) := by
    rw [show body = .store (.var (i + 1)) i from rfl, evaluate_store_rebound]
    simp only [hwordAddrB, hgetValB, hmemStore]
  have hEvalTempFinal : WordSemStateFiniteExact.evaluate
      (seqTemp i r1 (seqIndex (i + 1) r2 .out body)) t1 = (none, t_store) := by
    rw [hevalTemp, hevalSeqIndex, hevalStore]
  have hEvalFinal : WordSemStateFiniteExact.evaluate
      (.seq (seqTemp i r1 (seqIndex (i + 1) r2 .out body)) p9) t1 =
      WordSemStateFiniteExact.evaluate p9 t_store := by
    rw [evaluate_seq_rebound, hEvalTempFinal]
  have hrelA : stateRel s tA cs2 t0 frame :=
    stateRel_setVar s t1 cs2 t0 frame i (.word wr) hrel
  have hrelB : stateRel s tB cs2 t0 frame :=
    stateRel_setVar s tA cs2 t0 frame (i + 1) (.word addr) hrelA
  have hbaseB : tB.store.lookup tempOut = some (.word base) := by
    simpa [tB, tA, WordSemStateFiniteExact.setVar, seqBase] using hbaseLook
  have hrelStore : stateRel (arrayWrite .out ((s.arrays .out).set w.toNat wr) s)
      t_store cs2 t0 frame := by
    have h := stateRel_store_exists s tB cs2 t0 frame w wr base hpreE.2.2
      hbaseB hrelB
    simpa [t_store] using h
  refine ⟨t_store, WordSemStateFiniteExact.evaluate p9 t_store, hEvalFinal, ?_⟩
  dsimp only
  refine ⟨rfl, by omega, ?_, ?_, ?_, ?_⟩
  · simp [t_store, tB, tA, WordSemStateFiniteExact.setVar]
  · have hlocals : t_store.locals =
        sptInsert (i + 1) (.word addr) (sptInsert i (.word wr) t1.locals) := by
      simp [t_store, tB, tA, WordSemStateFiniteExact.setVar]
    have h0i : (0 : Nat) ≠ i := by omega
    have h0i1 : (0 : Nat) ≠ i + 1 := by omega
    simp only [WordSemStateFiniteExact.getVar, hlocals]
    rw [sptLookup_sptInsert_ne (i + 1) 0 (.word addr)
      (sptInsert i (.word wr) t1.locals) h0i1]
    rw [sptLookup_sptInsert_ne i 0 (.word wr) t1.locals h0i]
    simpa [WordSemStateFiniteExact.getVar] using hget
  · simpa [t_store] using hrelStore
  · simp [t_store, tB, tA, WordSemStateFiniteExact.setVar]

theorem compilePost_load {width : Nat} [NeZero width] {β C F : Type}
    (rec : Option (Mini (BitVec width))) (s : MiniState width)
    (r1 r2 : Nat) (a : Address) (w : BitVec width)
    (hpreE : s.regs.lookup r2 = some w ∧ w.toNat < (s.arrays a).length) :
    CompilePost (width := width) (β := β) (C := C) (F := F) rec s
      (.load r1 r2 a) (.inr (regWrite r1 (some (holEl w.toNat (s.arrays a))) s)) := by
  intro n l i cs p1c l1 i1 cs1 cs2 t1 retVal p9 t0 frame hpre
  rcases hpre with ⟨hcomp, hrel, hpos, hsyn, hsub, hrec, hloop, hget, hgood⟩
  have hsyn' := hsyn
  simp only [syntaxOk, syntaxOkAux] at hsyn'
  obtain ⟨hr1lt, hr2lt⟩ := hsyn'
  rw [compile_load] at hcomp
  simp only [Prod.mk.injEq] at hcomp
  rcases hcomp with ⟨hp1, hl1, hi1, hcs1⟩
  subst p1c
  subst l1
  subst i1
  subst cs1
  let val := holEl w.toNat (s.arrays a)
  obtain ⟨base, hbaseLook, hmem, hdom⟩ :=
    stateRel_read_word s t1 cs2 t0 frame hrel a w hpreE.2
  have hr2dom : r2 ∈ s.regs.dom := by
    simp [HolFiniteMapExact.dom, hpreE.1]
  have hfd2 := stateRel_IN_FDOM s t1 cs2 t0 frame r2 ⟨hrel, hr2dom⟩
  have hreg : t1.store.lookup (.temp (BitVec.ofNat 5 r2)) = some (.word w) := by
    have hne : t1.store.lookup (.temp (BitVec.ofNat 5 r2)) ≠ none := by
      simpa [HolFiniteMapExact.dom] using hfd2.1
    cases hl : t1.store.lookup (.temp (BitVec.ofNat 5 r2)) with
    | none => exact absurd hl hne
    | some v =>
      have hv : v = .word w := by
        rw [← holFapply_of_lookup hl, hfd2.2, holFapply_of_lookup hpreE.1]
      rw [hv]
  let addr := base + w * bytesInWord width
  let t_addr := WordSemStateFiniteExact.setVar i (.word addr) t1
  let t_load := WordSemStateFiniteExact.setVar (i + 1) (.word val) t_addr
  let t2 := WordSemStateFiniteExact.setStore
    (.temp (BitVec.ofNat 5 r1)) (.word val) t_load
  have hgeti : WordSemStateFiniteExact.getVar i t_addr = some (.word addr) := by
    simp [t_addr, WordSemStateFiniteExact.getVarSetVar]
  have hmemLoad : WordSemStateFiniteExact.memLoad addr t_addr = some (.word val) := by
    unfold WordSemStateFiniteExact.memLoad
    simp only [t_addr, WordSemStateFiniteExact.setVar]
    rw [hdom]
    simp only [ite_true]
    simpa [addr, val] using congrArg some hmem
  have hwordLoad : WordSemStateFiniteExact.wordExp t_addr (.load (.var i)) =
      some (.word val) := by
    simp only [WordSemStateFiniteExact.wordExp, hgeti, hmemLoad]
  have hevalAssignLoad : WordSemStateFiniteExact.evaluate
      (.assign (i + 1) (.load (.var i))) t_addr = (none, t_load) := by
    rw [evaluate_assign_rebound, hwordLoad]
  have hgetLoad : WordSemStateFiniteExact.getVar (i + 1) t_load = some (.word val) := by
    simp [t_load, WordSemStateFiniteExact.getVarSetVar]
  have hwordSet : WordSemStateFiniteExact.wordExp t_load (.var (i + 1)) =
      some (.word val) := by
    simp only [WordSemStateFiniteExact.wordExp, hgetLoad]
  have hguard : ¬ ((.temp (BitVec.ofNat 5 r1) : WordStoreHOL) = .handler ∨
      (.temp (BitVec.ofNat 5 r1) : WordStoreHOL) = .bitmapBase) := by
    simp
  have hevalSet : WordSemStateFiniteExact.evaluate
      (.set (.temp (BitVec.ofNat 5 r1)) (.var (i + 1))) t_load = (none, t2) := by
    rw [evaluate_set_rebound, ite_eq_right hguard, hwordSet]
  let body : WordLangProgHOL (BitVec width) :=
    .seq (.assign (i + 1) (.load (.var i)))
      (.set (.temp (BitVec.ofNat 5 r1)) (.var (i + 1)))
  have hEvalSeqIndex : WordSemStateFiniteExact.evaluate (seqIndex i r2 a body) t1 =
      WordSemStateFiniteExact.evaluate body t_addr :=
    evaluate_seqIndex i r2 a body t1 base w hgood hbaseLook hreg
  have hEvalBody : WordSemStateFiniteExact.evaluate body t_addr = (none, t2) := by
    simp only [body, evaluate_seq_rebound, hevalAssignLoad, hevalSet]
  have hEvalFinal : WordSemStateFiniteExact.evaluate (.seq (seqIndex i r2 a body) p9) t1 =
      WordSemStateFiniteExact.evaluate p9 t2 := by
    rw [evaluate_seq_rebound, hEvalSeqIndex, hEvalBody]
  have hrel1 : stateRel s t_addr cs2 t0 frame :=
    stateRel_setVar s t1 cs2 t0 frame i (.word addr) hrel
  have hrel2 : stateRel s t_load cs2 t0 frame :=
    stateRel_setVar s t_addr cs2 t0 frame (i + 1) (.word val) hrel1
  have hrelFinal : stateRel (regWrite r1 (some val) s) t2 cs2 t0 frame :=
    stateRel_regWrite_setStore s t_load cs2 t0 frame r1 val hr1lt hrel2
  refine ⟨t2, WordSemStateFiniteExact.evaluate p9 t2, hEvalFinal, ?_⟩
  dsimp only
  refine ⟨rfl, by omega, ?_, ?_, ?_, ?_⟩
  · simp [t2, t_load, t_addr, WordSemStateFiniteExact.setStore,
      WordSemStateFiniteExact.setVar]
  · have hlocals : t2.locals =
        sptInsert (i + 1) (.word val) (sptInsert i (.word addr) t1.locals) := by
      simp [t2, t_load, t_addr, WordSemStateFiniteExact.setStore,
        WordSemStateFiniteExact.setVar]
    have h0i : (0 : Nat) ≠ i := by omega
    have h0i1 : (0 : Nat) ≠ i + 1 := by omega
    simp only [WordSemStateFiniteExact.getVar, hlocals]
    rw [sptLookup_sptInsert_ne (i + 1) 0 (.word val)
      (sptInsert i (.word addr) t1.locals) h0i1]
    rw [sptLookup_sptInsert_ne i 0 (.word addr) t1.locals h0i]
    simpa [WordSemStateFiniteExact.getVar] using hget
  · simpa [val] using hrelFinal
  · simp [t2, t_load, t_addr, WordSemStateFiniteExact.setStore,
      WordSemStateFiniteExact.setVar]

end Flapjack.Compiler.Backend.WordBignum
