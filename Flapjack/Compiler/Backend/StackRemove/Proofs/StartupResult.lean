module

public import Flapjack.Compiler.Backend.StackRemove.Proofs.InitAny
public import Flapjack.Compiler.Backend.StackRemove.Proofs.InitSemantics

@[expose] public section

/-!
# The result of the startup code

Flapjack development with no HOL original, so nothing here carries an `@[hol]` tag.

The startup code `init_code` of `stack_remove` reads five words at the start of the heap and
puts them in the store slots for the bitmaps and the code and data buffers. HOL's
`make_init_semantics` assumes that these words are the right addresses. `makeInitResultWords`
has no assumption about them: the program must not use the bitmaps and the buffers instead
(`StackProps.noBitmapsCode`).

`InitResult` states what the later proofs need about the startup code. `makeInitResult` (the
case of HOL's theorem) and `makeInitResultWords` both give it, so those proofs are shared.
-/

namespace Flapjack.Compiler.Backend.StackRemove.Proofs.StartupResult
open Flapjack Flapjack.Compiler.Backend.StackLang Flapjack.Compiler.Backend.StackRemove
open Flapjack.Compiler.Backend.StackProps InitCodeCorrect

/-- What the startup code does to the registers and the memory when it runs from `s` to `t`;
the program then starts from `x`. The first component is that of HOL's `init_code_thm`. -/
structure InitRunFacts {width : Nat} [NeZero width] {C F : Type} (maxHeap pointer : Nat)
    (s t x : StackSemStateFiniteExact width C F) : Prop where
  regs : ∃ w2 w3 w4 : BitVec width,
    s.regs.lookup 2 = some (.word w2) ∧ holByteAligned w2 = true ∧
    t.regs.lookup (pointer + 2) = some (.word w2) ∧
    s.regs.lookup 4 = some (.word w4) ∧ holByteAligned w4 = true ∧ w2 < w4 ∧
    t.regs.lookup pointer = some (.word (w4 - bytesInWord width)) ∧
    (w2 + BitVec.ofNat width maxStackAlloc * bytesInWord width ≤ w3 ∧
      w3 ≤ w4 - BitVec.ofNat width maxStackAlloc * bytesInWord width ∧
      (-1 * w2 + w3).toNat ≤ maxHeap * (bytesInWord width).toNat ∧
      (bytesInWord width).toNat * maxHeap < 2 ^ width →
      t.regs.lookup (pointer + 1) =
        some (.word ((((w3 + -1 * w2) >>> (wordShiftAmount width + 1)) <<<
          (wordShiftAmount width + 1)) + w2 +
          bytesInWord width * BitVec.ofNat width storeList.length))) ∧
    s.regs.lookup 3 = some (.word w3)
  size : ∀ w2 w4 : BitVec width, s.regs.lookup 2 = some (.word w2) →
    s.regs.lookup 4 = some (.word w4) →
    w2.toNat ≤ w4.toNat ∧ (1024 * bytesInWord width).toNat ≤ (w4 - w2).toNat
  ffi : t.ffi = s.ffi
  mdomain : s.mdomain = t.mdomain
  shMdomain : s.shMdomain = t.shMdomain
  memory : SetSep.fun2Set (s.memory, fun a => x.mdomain a = true) =
    SetSep.fun2Set (t.memory, fun a => x.mdomain a = true)

/-- What is known after the startup code: `x` is the state from which the StackLang program
runs. -/
structure InitResult {width : Nat} [NeZero width] {C F : Type} (generateGc : Bool)
    (maxHeap : Nat) (bitmaps : List (BitVec width)) (dataSpace : Nat)
    (oracle : Nat → C × List (Nat × HolProg width) × List (BitVec width)) (jump : Bool)
    (bounds : BitVec width × BitVec width) (pointer start : Nat) (code : Spt (HolProg width))
    (s x : StackSemStateFiniteExact width C F) : Prop where
  run : ∃ t, StackSemEvaluate.evaluate (initCode generateGc maxHeap pointer, s) = (none, t) ∧
    x = setSlots (InitReduce.initReduce generateGc jump bounds pointer code bitmaps dataSpace
      oracle t) ∧ InitRunFacts maxHeap pointer s t x
  prop : InitProp.initProp generateGc maxHeap dataSpace
    (InitLimits.getStackHeapLimit maxHeap (InitLimits.readPointers s)) x
  semantics : StackSemEvaluate.semantics start x ≠ .fail →
    StackSemEvaluate.semantics 0 s = StackSemEvaluate.semantics start x

section
variable {width : Nat} [NeZero width] {C F : Type} {generateGc : Bool} {maxHeap : Nat}
  {bitmaps : List (BitVec width)} {dataSpace : Nat}
  {oracle : Nat → C × List (Nat × HolProg width) × List (BitVec width)} {jump : Bool}
  {bounds : BitVec width × BitVec width} {pointer start stub : Nat}
  {s t x : StackSemStateFiniteExact width C F}

/-- The case of HOL's theorem: the heap starts with the right addresses. -/
theorem makeInitResult {code : List (Nat × HolProg width)}
    (hd : InitMake.dischargeThese jump bounds generateGc maxHeap pointer start oracle code s)
    (hp : InitMake.propagateThese s bitmaps dataSpace) :
    ∃ x, InitMake.makeInitOpt generateGc maxHeap bitmaps dataSpace oracle jump bounds pointer
        (sptFromAList code) s = some x ∧
      InitResult generateGc maxHeap bitmaps dataSpace oracle jump bounds pointer start
        (sptFromAList code) s x := by
  obtain ⟨x, hopt, hsem⟩ := InitSemantics.makeInitSemantics jump bounds generateGc maxHeap
    pointer start oracle code s bitmaps dataSpace ⟨hd, hp⟩
  refine ⟨x, hopt, ?_⟩
  obtain ⟨every, oracleBound, oracleEq, codeEq, k8, entry1, save, noStack, noStore, noAlloc,
    maxOk⟩ := hd
  obtain ⟨good, ptr2, ptr3, ptr4, bp, r2, r3, r4, m0, m1, m2, m3, m4, cbEmpty, le, al2, al4,
    albp, big, heap⟩ := hp
  have size : ∀ w2 w4 : BitVec width, s.regs.lookup 2 = some (.word w2) →
      s.regs.lookup 4 = some (.word w4) →
      w2.toNat ≤ w4.toNat ∧ (1024 * bytesInWord width).toNat ≤ (w4 - w2).toNat := by
    intro w2 w4 h2 h4
    rw [r2] at h2; rw [r4] at h4
    cases h2; cases h4
    exact ⟨le, big⟩
  have sub : -1 * ptr2 + ptr4 = ptr4 - ptr2 := by
    rw [BitVec.neg_mul]; simp [BitVec.sub_eq_add_neg, BitVec.add_comm]
  rw [sub] at heap
  have main := initCodeThm generateGc maxHeap pointer bitmaps dataSpace s jump bounds
    (sptFromAList code) oracle
    ⟨⟨ptr2, ptr3, ptr4, bp, good, k8, entry1, save, noStack, noStore, noAlloc, r2, r3, r4,
      m0, m1, m2, m3, m4, le, big, al2, al4, albp, cbEmpty, heap⟩,
     InitCodeRelation.impCodeRel jump bounds generateGc maxHeap pointer start code _
       ⟨every, codeEq⟩, oracleEq, oracleBound,
     by rw [codeEq, sptLookup_sptFromAList]
        simp [compileHOL, initStubs, sptAListLookup, stackErrLab], maxOk⟩
  unfold InitMake.makeInitOpt at hopt
  revert hopt main
  rcases hev : StackSemEvaluate.evaluate (initCode generateGc maxHeap pointer, s) with
    ⟨_ | _, t⟩
  · rintro hopt ⟨regs, -, ffi, prop, mdom, shm, mem⟩
    dsimp only at hopt
    rw [ite_eq_left prop] at hopt
    obtain rfl := Option.some.inj hopt
    refine ⟨⟨t, hev, (setSlots_eq_self ?_ ?_ ?_ ?_).symm, regs, size, ffi, mdom, shm, mem⟩, prop,
      hsem⟩
    all_goals
      obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, h2, h3, h4, -⟩ := prop
      assumption
  · simp

theorem setSlots_lookup (name : WordStoreHOL) (h : isBitmapSlot name = false) :
    (setSlots s).store.lookup name = s.store.lookup name := by
  have : name ≠ .codeBuffer ∧ name ≠ .codeBufferEnd ∧ name ≠ .bitmapBuffer ∧
      name ≠ .bitmapBufferEnd := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> cases h
  simp [setSlots, HolFiniteMapExact.lookup_updateListEq, FUPDATE_LIST_HOL, FUPDATE_HOL, this]

theorem setSlots_lookup_bitmapBase :
    (setSlots s).store.lookup .bitmapBase = s.store.lookup .bitmapBase := by
  simp [setSlots, HolFiniteMapExact.lookup_updateListEq, FUPDATE_LIST_HOL, FUPDATE_HOL]

/-- The bitmaps given to `init_reduce` are only recorded in the bitmaps and the data buffer. -/
theorem setSlots_initReduce (code : Spt (HolProg width)) :
    let x := setSlots (InitReduce.initReduce generateGc jump bounds pointer code bitmaps
      dataSpace oracle t)
    x = replaceBitmaps bitmaps x.codeBuffer x.dataBuffer x.store
      (InitReduce.initReduce generateGc jump bounds pointer code [] 0 oracle t) := by
  intro x
  have hs : x.store = replaceSlots x.store (InitReduce.initReduce generateGc jump bounds pointer
      code [] 0 oracle t).store := by
    apply HolFiniteMapExact.ext_lookup
    intro name
    change _ = if isBitmapSlot name then _ else _
    split
    · rfl
    · rename_i h
      exact setSlots_lookup name (by simpa using h)
  change x = { x with store := replaceSlots x.store _ }
  rw [← hs]

/-- A lookup in an updated finite map is one of the updates or a lookup in the old map. -/
theorem foldUpdate_lookup {α β : Type} [DecidableEq α] {key : α} {value : β} :
    ∀ (entries : List (α × β)) (f : α → Option β),
      FUPDATE_LIST_HOL f entries key = some value → (key, value) ∈ entries ∨ f key = some value
  | [], f, h => Or.inr h
  | e :: es, f, h => by
    rcases foldUpdate_lookup es _ h with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · simp only [FUPDATE_HOL] at h
      split at h
      · rename_i hk
        simp only [Option.some.injEq] at h
        exact Or.inl (by rw [hk, ← h]; exact List.mem_cons_self)
      · exact Or.inr h

theorem mem_readMem {β : Type} {memory : BitVec width → β} {v : β} :
    ∀ {n : Nat} {address : BitVec width}, v ∈ readMem address memory n → ∃ a, v = memory a
  | 0, _, h => by simp [readMem] at h
  | n + 1, address, h => by
    simp only [readMem, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨_, h⟩
    · exact mem_readMem h

/-- The initial state of a program has no code address in its memory, and so none in its
stack, and the startup code fills the store with words. -/
theorem noLoc_initReduce {code : Spt (HolProg width)} {limits : Nat × Nat}
    (ht : noLocMem stub t)
    (hp : InitProp.initProp generateGc maxHeap 0 limits
      (setSlots (InitReduce.initReduce generateGc jump bounds pointer code [] 0 oracle t)))
    (hs : ∀ name ∈ ([.bitmapBuffer, .bitmapBufferEnd, .codeBuffer, .codeBufferEnd] :
        List WordStoreHOL),
      ∃ w, (InitReduce.initReduce generateGc jump bounds pointer code [] 0 oracle
        t).store.lookup name = some (.word w)) :
    noLoc stub (InitReduce.initReduce generateGc jump bounds pointer code [] 0 oracle t) := by
  refine ⟨⟨ht.regs, ht.memory⟩, ?_, ?_⟩
  · obtain ⟨_, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -⟩ := hp
    rw [setSlots_lookup _ rfl] at h1 h2 h3 h4 h5 h7 h8 h9 h10 h11 h12 h13
    rw [setSlots_lookup_bitmapBase] at h6
    obtain ⟨_, h14⟩ := hs .bitmapBuffer (by simp)
    obtain ⟨_, h15⟩ := hs .bitmapBufferEnd (by simp)
    obtain ⟨_, h16⟩ := hs .codeBuffer (by simp)
    obtain ⟨_, h17⟩ := hs .codeBufferEnd (by simp)
    intro name
    cases name
    case temp n =>
      intro h
      simp only [InitReduce.initReduce, HolFiniteMapExact.lookup_updateListEq] at h
      rcases foldUpdate_lookup _ _ h with h | h
      · obtain ⟨name, -, h⟩ := List.mem_map.mp h
        cases name <;>
          simp [storeInit, StackSemRegisterTransfers.storeOfSyntax] at h
      · simp [HolFiniteMapExact.empty] at h
    all_goals simp [*]
  · intro v hv
    simp only [InitReduce.initReduce] at hv
    obtain ⟨a, rfl⟩ := mem_readMem hv
    exact ht.memory a

theorem noBitmaps_listSeq :
    ∀ (ps : List (HolProg width)), (∀ p ∈ ps, noBitmaps stub p) → noBitmaps stub (listSeqHOL ps)
  | [], _ => trivial
  | [p], h => h p (by simp)
  | p :: q :: ps, h => ⟨h p (by simp), noBitmaps_listSeq (q :: ps) fun r hr => h r (by simp [hr])⟩

/-- The startup code does not use the bitmaps and the buffers. -/
theorem noBitmaps_initCode (hstub : stub ≠ 1) :
    noBitmaps stub (initCode (width := width) generateGc maxHeap pointer) := by
  have hstore : ∀ (values : List (Sum (BitVec width) Nat)) (address temporary : Nat),
      noBitmaps stub (storeListCode address temporary values) := by
    intro values
    induction values with
    | nil => intros; simp [storeListCode, noBitmaps]
    | cons value rest ih =>
      intros
      cases value <;> simp [storeListCode, listSeqHOL, addBytesInWordInst, noBitmaps, ih]
  simp [initCode, initMemory, listSeqHOL, noBitmaps, moveHOL,
    subInst, addInst, rightShiftInst, leftShiftInst, constInst, loadInst,
    storeInst, addBytesInWordInst, hstore, hstub.symm]

/-- `propagate_these` of HOL without the assumptions about the first five heap words and about
the bitmaps. All of the memory has to hold plain words instead, no code addresses. -/
def propagateWords (s : StackSemStateFiniteExact width C F) : Prop :=
  goodDimindex width ∧
  (∀ r v, s.regs.lookup r = some v → ∃ w, v = .word w) ∧
  (∀ a, ∃ w, s.memory a = .word w) ∧
  ∃ ptr2 ptr3 ptr4 : BitVec width,
    s.regs.lookup 2 = some (.word ptr2) ∧
    s.regs.lookup 3 = some (.word ptr3) ∧
    s.regs.lookup 4 = some (.word ptr4) ∧
    s.codeBuffer.buffer = [] ∧
    ptr2.toNat ≤ ptr4.toNat ∧
    holByteAligned ptr2 = true ∧ holByteAligned ptr4 = true ∧
    (1024 * bytesInWord width).toNat ≤ (ptr4 - ptr2).toNat ∧
    Misc.wordListExists ptr2 ((-1 * ptr2 + ptr4).toNat / (bytesInWord width).toNat)
      (SetSep.fun2Set (s.memory, fun address => s.mdomain address = true))

/-- Every word agrees above the byte offset with an aligned word. -/
theorem exists_aligned_shift (good : goodDimindex width) (w : BitVec width) :
    ∃ b : BitVec width, holByteAligned b = true ∧
      w >>> wordShiftAmount width = b >>> wordShiftAmount width := by
  refine ⟨(w >>> wordShiftAmount width) <<< wordShiftAmount width, ?_, ?_⟩
  · rw [InitCodeThm.byteAligned_iff good]
    rcases good with h | h <;> subst h <;>
      simp [wordShiftAmount, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
        Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  · rcases good with h | h <;> subst h <;> apply BitVec.eq_of_toNat_eq <;>
      simp only [wordShiftAmount, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
        Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq] <;> norm_num <;> omega

/-- The startup code for a heap that starts with arbitrary words. The program must not use the
bitmaps and the buffers, except in the code named `stub`, which is never called. -/
theorem makeInitResultWords {code : List (Nat × HolProg width)}
    (hd : InitMake.dischargeThese jump bounds generateGc maxHeap pointer start oracle code s)
    (hp : propagateWords s) (hlen : bitmaps.length + dataSpace + 1 < 2 ^ width)
    (hcode : noBitmapsCode stub (sptFromAList code)) (hstart : start ≠ stub)
    (hstub : stub ≠ 1) :
    ∃ x, InitResult generateGc maxHeap bitmaps dataSpace oracle jump bounds pointer start
      (sptFromAList code) s x := by
  obtain ⟨every, oracleBound, oracleEq, codeEq, k8, entry1, save, noStack, noStore, noAlloc,
    maxOk⟩ := hd
  obtain ⟨good, hregs, hmem, ptr2, ptr3, ptr4, r2, r3, r4, cbEmpty, le, al2, al4, big,
    heap⟩ := hp
  have size : ∀ w2 w4 : BitVec width, s.regs.lookup 2 = some (.word w2) →
      s.regs.lookup 4 = some (.word w4) →
      w2.toNat ≤ w4.toNat ∧ (1024 * bytesInWord width).toNat ≤ (w4 - w2).toNat := by
    intro w2 w4 h2 h4
    rw [r2] at h2; rw [r4] at h4
    cases h2; cases h4
    exact ⟨le, big⟩
  have sub : -1 * ptr2 + ptr4 = ptr4 - ptr2 := by
    rw [BitVec.neg_mul]; simp [BitVec.sub_eq_add_neg, BitVec.add_comm]
  rw [sub] at heap
  obtain ⟨w0, m0⟩ := hmem ptr2
  obtain ⟨bp, albp, base0⟩ := exists_aligned_shift good w0
  have heap' : SetSep.star
      (SetSep.star (Misc.wordList bp (([] : List (BitVec width)).map WordLocW.word))
        (Misc.wordListExists (bp + bytesInWord width *
          BitVec.ofNat width ([] : List (BitVec width)).length) 0))
      (Misc.wordListExists ptr2 ((ptr4 - ptr2).toNat / (bytesInWord width).toNat))
      (SetSep.fun2Set (s.memory, fun address => s.mdomain address = true)) := by
    rw [(WordListExists.wordListExistsThm _ 0).1, List.map_nil, Misc.wordList,
      StackHeap.starEmptyLeft, StackHeap.starEmptyLeft]
    exact heap
  have main := initCodeWordsThm generateGc maxHeap pointer [] 0 s jump bounds
    (sptFromAList code) oracle good k8 entry1 save noStack noStore noAlloc r2 r3 r4 m0 base0
    le big al2 al4 albp cbEmpty heap'
    (InitCodeRelation.impCodeRel jump bounds generateGc maxHeap pointer start code _
      ⟨every, codeEq⟩) oracleEq oracleBound
    (by rw [codeEq, sptLookup_sptFromAList]
        simp [compileHOL, initStubs, sptAListLookup, stackErrLab]) maxOk
  revert main
  rcases hev : StackSemEvaluate.evaluate (initCode generateGc maxHeap pointer, s) with
    ⟨_ | _, t⟩
  swap
  · exact fun h => h.elim
  rintro ⟨regs, rel, ffi, prop, mdom, shm, mem, -, -, s1, s2, s3, s4⟩
  have hregs' : ∀ v, s.regs.lookup v ≠ some (.loc stub 0) := by
    intro v h
    obtain ⟨w, h⟩ := hregs _ _ h
    cases h
  have hmem' : ∀ a, s.memory a ≠ .loc stub 0 := by
    intro a h
    obtain ⟨w, hw⟩ := hmem a
    rw [hw] at h
    cases h
  have hnoloc : noLocMem stub t := by
    have := noLocMem_of_clockNeutral (stub := stub) _ s
      (InitClock.initCodeClockNeutral generateGc maxHeap pointer) (noBitmaps_initCode hstub)
      ⟨hregs', hmem'⟩
    rwa [hev] at this
  refine ⟨_, ⟨t, hev, rfl, regs, size, ffi, mdom, shm, mem⟩, ?_, ?_⟩
  · rcases prop with ⟨_, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -, -, -,
      -, h18, h19, h20, h21, h22, h23, h24, h25⟩
    rw [setSlots_lookup _ rfl] at h1 h2 h3 h4 h5 h7 h8 h9 h10 h11 h12 h13
    rw [setSlots_lookup_bitmapBase] at h6
    have slot : ∀ {name v}, isBitmapSlot name = false →
        (InitReduce.initReduce generateGc jump bounds pointer (sptFromAList code) [] 0 oracle
          t).store.lookup name = some v →
        (setSlots (InitReduce.initReduce generateGc jump bounds pointer (sptFromAList code)
          bitmaps dataSpace oracle t)).store.lookup name = some v :=
      fun h hv => (setSlots_lookup _ h).trans hv
    refine ⟨_, _, _, _, slot rfl h1, slot rfl h2, slot rfl h3, slot rfl h4, slot rfl h5,
      setSlots_lookup_bitmapBase.trans h6, slot rfl h7, slot rfl h8, slot rfl h9, slot rfl h10,
      slot rfl h11, slot rfl h12, slot rfl h13, ?_, ?_, ?_, ?_, ?_, h19, rfl, h21, h22, h23,
      hlen, h25⟩
    iterate 4
      simp [setSlots, HolFiniteMapExact.lookup_updateListEq, FUPDATE_LIST_HOL, FUPDATE_HOL]
    exact ⟨slot rfl ((setSlots_lookup _ rfl).symm.trans h18.1), h18.2⟩
  · intro hfail
    have hx := setSlots_initReduce (generateGc := generateGc) (jump := jump) (bounds := bounds)
      (pointer := pointer) (bitmaps := bitmaps) (dataSpace := dataSpace) (oracle := oracle)
      (t := t) (sptFromAList code)
    dsimp only at hx
    have hsem := hx ▸ semantics_replaceBitmaps bitmaps _ _ _ (start := start)
      (s := InitReduce.initReduce generateGc jump bounds pointer (sptFromAList code) [] 0
        oracle t) hcode (noLoc_initReduce hnoloc prop (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          rw [s1, s2, s3, s4]
          simp only [Option.some.injEq]
          exact ⟨hmem _, hmem _, hmem _, hmem _⟩)) hstart
    rw [hsem] at hfail ⊢
    rw [InitSemantics.initRunSemantics (start := start) ?_ hev ffi]
    · exact CompileSemantics.compileSemantics jump bounds pointer start _ t ⟨rel, hfail⟩
    · rw [codeEq, sptLookup_sptFromAList]
      simp [compileHOL, initStubs, sptAListLookup]

end

end Flapjack.Compiler.Backend.StackRemove.Proofs.StartupResult
