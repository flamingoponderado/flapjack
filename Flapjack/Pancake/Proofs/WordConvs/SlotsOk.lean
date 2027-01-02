module

public import Flapjack.Pancake.Proofs.WordConvs.NotCreatedTail
public import Flapjack.Compiler.Backend.WordToWord.Proofs.Syntactic
public import Flapjack.Compiler.Backend.StackProps.NoBitmaps
public import Flapjack.Misc.PermPartition

@[expose] public section

/-!
# WordLang programs that do not use the bitmaps and the buffers

Flapjack-only: CakeML has no such predicate. `slotsOk` says that a WordLang program uses
neither the store slots of the bitmaps and of the code and data buffers (`isBitmapSlot`) nor
`StoreConsts`, `CodeBufferWrite` and `DataBufferWrite`. The passes of `word_to_word` keep it
(`compile_slotsOk`). It complements `not_created_subprogs`, which covers the other
instructions; the proofs follow those of `not_created_subprogs` in `wordConvsProof`. It is used
for `panToTargetCompileSemanticsWords`.
-/

namespace Flapjack.WordConvs

open Flapjack Flapjack.Compiler.Backend Flapjack.Compiler.Backend.WordSimp Flapjack.Compiler.Backend.WordInst
open Flapjack.Compiler.Backend.StackProps (isBitmapSlot)
open Flapjack.Compiler.Encoders.Asm

/-- The expression does not read a bitmap or buffer slot. -/
def expSlotsOk {width : Nat} : WordLangExpHOL (BitVec width) → Bool
  | .lookup name => !isBitmapSlot name
  | .load e => expSlotsOk e
  | .op _ es => es.attach.all fun ⟨e, _⟩ => expSlotsOk e
  | .shift _ e1 e2 => expSlotsOk e1 && expSlotsOk e2
  | _ => true

/-- The program does not use the bitmaps, the buffers and their store slots. -/
def slotsOk {width : Nat} : WordLangProgHOL (BitVec width) → Bool
  | .mustTerminate body => slotsOk body
  | .seq first second => slotsOk first && slotsOk second
  | .loop _ body _ => slotsOk body
  | .ite _ _ _ first second => slotsOk first && slotsOk second
  | .call returns _ _ handler =>
      (match returns with
        | none => true
        | some (_, _, body, _, _) => slotsOk body) &&
        (match handler with
          | none => true
          | some (_, body, _, _) => slotsOk body)
  | .get _ name => !isBitmapSlot name
  | .set name e => !isBitmapSlot name && expSlotsOk e
  | .assign _ e => expSlotsOk e
  | .store e _ => expSlotsOk e
  | .shareInst _ _ e => expSlotsOk e
  | .storeConsts _ _ _ _ _ | .dataBufferWrite _ _ | .codeBufferWrite _ _ => false
  | _ => true

/-- The nodes inspected by `not_created_subprogs` are neither `Alloc` nor `Install`, and do not
mention the code address `stub`. -/
def noStubTest {width : Nat} (stub : Nat) : WordLangProgHOL (BitVec width) → Bool
  | .alloc _ _ | .install _ _ _ _ _ => false
  | .call _ dest _ _ => dest != some stub
  | .locValue _ label => label != stub
  | _ => true

variable {width : Nat}

theorem expSlotsOk_op (op : BinOp) (es : List (WordLangExpHOL (BitVec width))) :
    expSlotsOk (.op op es) = es.all expSlotsOk := by
  rw [expSlotsOk]; simp [List.all_subtype]

theorem expSlotsOk_op_iff (op : BinOp) (es : List (WordLangExpHOL (BitVec width))) :
    expSlotsOk (.op op es) = true ↔ ∀ e ∈ es, expSlotsOk e = true := by
  rw [expSlotsOk_op, List.all_eq_true]

variable [NeZero width]

/-! ### `word_simp` -/

theorem slotsOk_smartSeq (p1 p2 : WordLangProgHOL (BitVec width)) :
    slotsOk (WordSimp.smartSeqHOL p1 p2) = (slotsOk p1 && slotsOk p2) := by
  cases p1 <;> simp [WordSimp.smartSeqHOL, slotsOk]

theorem slotsOk_seqAssoc :
    ∀ p1 p2 : WordLangProgHOL (BitVec width),
      slotsOk (WordSimp.seqAssoc p1 p2) = (slotsOk p1 && slotsOk p2)
  | p1, .skip => by simp [WordSimp.seqAssoc, slotsOk]
  | p1, .seq q1 q2 => by
      rw [WordSimp.seqAssoc, slotsOk_seqAssoc _ q2, slotsOk_seqAssoc p1 q1]
      simp only [slotsOk, Bool.and_assoc]
  | p1, .ite v n r q1 q2 => by
      rw [WordSimp.seqAssoc, slotsOk_smartSeq]
      simp only [slotsOk, slotsOk_seqAssoc .skip q1, slotsOk_seqAssoc .skip q2, Bool.true_and]
  | p1, .mustTerminate q => by
      rw [WordSimp.seqAssoc, slotsOk_smartSeq]
      simp only [slotsOk, slotsOk_seqAssoc .skip q, Bool.true_and]
  | p1, .call none dest args none => by
      rw [WordSimp.seqAssoc, slotsOk_smartSeq]
  | p1, .call (some (x1, x2, q1, x3, x4)) dest args none => by
      rw [WordSimp.seqAssoc, slotsOk_smartSeq]
      simp only [slotsOk, slotsOk_seqAssoc .skip q1, Bool.true_and]
  | p1, .call none dest args (some (y1, q2, y2, y3)) => by
      rw [WordSimp.seqAssoc, slotsOk_smartSeq]
      simp only [slotsOk, slotsOk_seqAssoc .skip q2, Bool.true_and]
  | p1, .call (some (x1, x2, q1, x3, x4)) dest args (some (y1, q2, y2, y3)) => by
      rw [WordSimp.seqAssoc, slotsOk_smartSeq]
      simp only [slotsOk, slotsOk_seqAssoc .skip q1, slotsOk_seqAssoc .skip q2, Bool.true_and]
  | p1, .loop names body exitNames => by
      rw [WordSimp.seqAssoc, slotsOk_smartSeq]
      simp only [slotsOk, slotsOk_seqAssoc .skip body, Bool.true_and]
  | p1, .move _ _ | p1, .inst _ | p1, .assign _ _ | p1, .get _ _ | p1, .set _ _
  | p1, .store _ _ | p1, .alloc _ _ | p1, .storeConsts _ _ _ _ _ | p1, .raise _
  | p1, .return _ _ | p1, .break _ | p1, .continue _ | p1, .tick | p1, .opCurrHeap _ _ _
  | p1, .locValue _ _ | p1, .install _ _ _ _ _ | p1, .codeBufferWrite _ _
  | p1, .dataBufferWrite _ _ | p1, .ffi _ _ _ _ _ _ | p1, .shareInst _ _ _ =>
      slotsOk_smartSeq p1 _

theorem slotsOk_dropConsts (cs : Spt (BitVec width)) : ∀ ls : List Nat,
    slotsOk (dropConsts cs ls) = true
  | [] => by simp [dropConsts, slotsOk]
  | n :: ns => by
      simp only [dropConsts]
      split
      · exact slotsOk_dropConsts cs ns
      · rw [slotsOk_smartSeq, slotsOk_dropConsts cs ns]; simp [slotsOk, expSlotsOk]

theorem slotsOk_smartSeq_dropConsts (cs : Spt (BitVec width)) (ls : List Nat)
    (p : WordLangProgHOL (BitVec width)) :
    slotsOk (WordSimp.smartSeqHOL (dropConsts cs ls) p) = slotsOk p := by
  rw [slotsOk_smartSeq, slotsOk_dropConsts, Bool.true_and]

theorem expSlotsOk_constFpExp (cs : Spt (BitVec width)) :
    ∀ e : WordLangExpHOL (BitVec width), expSlotsOk e = true →
      expSlotsOk (constFpExp e cs) = true
  | .const _, _ => by rw [constFpExp] <;> simp [expSlotsOk]
  | .lookup _, h => by rw [constFpExp] <;> first | exact h | simp
  | .load _, h => by rw [constFpExp] <;> first | exact h | simp
  | .var v, _ => by rw [constFpExp]; split <;> simp [expSlotsOk]
  | .op op es, h => by
      rw [expSlotsOk_op_iff] at h
      rw [constFpExp]
      dsimp only
      split
      · split
        · simp [expSlotsOk]
        · rw [expSlotsOk_op_iff]
          intro e he
          obtain ⟨w, -, rfl⟩ := List.mem_map.mp he
          simp [expSlotsOk]
      · rw [expSlotsOk_op_iff]
        intro e he
        obtain ⟨⟨x, hx⟩, -, rfl⟩ := List.mem_map.mp he
        exact expSlotsOk_constFpExp cs x (h x hx)
  | .shift sh e1 e2, h => by
      simp only [expSlotsOk, Bool.and_eq_true] at h
      have h1 := expSlotsOk_constFpExp cs e1 h.1
      have h2 := expSlotsOk_constFpExp cs e2 h.2
      rw [constFpExp]
      dsimp only
      split
      · split <;> simp [expSlotsOk]
      · simp only [expSlotsOk, h1, h2, Bool.and_self]

theorem slotsOk_constFpLoop (p : WordLangProgHOL (BitVec width)) (cs : Spt (BitVec width))
    (h : slotsOk p = true) : slotsOk (constFpLoop p cs).1 = true := by
  revert h
  fun_induction constFpLoop p cs <;> intro h <;>
    simp_all +zetaDelta [slotsOk, slotsOk_smartSeq_dropConsts, expSlotsOk_constFpExp, expSlotsOk]

theorem slotsOk_constFp (p : WordLangProgHOL (BitVec width)) (h : slotsOk p = true) :
    slotsOk (constFp p) = true :=
  slotsOk_constFpLoop p .ln h

theorem slotsOk_hoist2 (p3 : WordLangProgHOL (BitVec width)) :
    ∀ (N : Nat) (p1 interm dummy p2 : WordLangProgHOL (BitVec width)),
      tryIfHoist2 N p1 interm dummy p2 = some p3 → slotsOk p1 = true →
      slotsOk interm = true → slotsOk p2 = true → slotsOk p3 = true := by
  intro N p1 interm dummy p2
  fun_induction tryIfHoist2 N p1 interm dummy p2 <;> intro he h1 hi h2
  all_goals try (simp at he; done)
  case case4 =>
    obtain rfl := Option.some.inj he
    apply slotsOk_constFp
    simp only [slotsOk, Bool.and_eq_true] at h1 ⊢
    exact ⟨⟨⟨h1.1, hi⟩, h2⟩, ⟨h1.2, hi⟩, h2⟩
  case case7 =>
    obtain rfl := Option.some.inj he
    rename_i n interm dummy p2 p3' p4 cmp lhs rhs br1 br2 hd res1 hr1 res2 hr2
    rw [destIf_some hd] at h1
    simp only [slotsOk, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, slotsOk_constFp _ ?_⟩
    simp only [slotsOk, Bool.and_eq_true]
    exact ⟨⟨⟨h1.2.1, hi⟩, h2⟩, ⟨h1.2.2, hi⟩, h2⟩
  case case8 =>
    rename_i ih
    simp only [slotsOk, Bool.and_eq_true] at h1
    exact ih he h1.1 (by simp only [slotsOk, Bool.and_eq_true]; exact ⟨h1.2, hi⟩) h2

theorem slotsOk_simpDuplicateIf (p : WordLangProgHOL (BitVec width)) :
    slotsOk p = true → slotsOk (simpDuplicateIf p) = true := by
  fun_induction simpDuplicateIf p <;> intro h
  case case2 ret dest args handler ih2 ih1 =>
    rcases ret with _ | ⟨x1, x2, q1, x3, x4⟩ <;> rcases handler with _ | ⟨y1, q2, y2, y3⟩ <;>
      simp_all [slotsOk]
  case case4 p1 p2 _ ih2 ih1 =>
    simp only [slotsOk, Bool.and_eq_true] at h ⊢
    exact ⟨ih2 h.1, ih1 h.2⟩
  case case5 p1 p2 p3 hh ih2 ih1 =>
    simp only [slotsOk, Bool.and_eq_true] at h
    rw [slotsOk_seqAssoc, Bool.and_eq_true]
    refine ⟨rfl, ?_⟩
    simp only [tryIfHoist1] at hh
    split at hh
    · simp at hh
    · exact slotsOk_hoist2 p3 _ _ _ _ _ hh (ih2 h.1) rfl (ih1 h.2)
  case case7 => exact h
  all_goals simp_all [slotsOk]

theorem slotsOk_pushOutIfAux (p : WordLangProgHOL (BitVec width)) :
    slotsOk (pushOutIfAux p).1 = slotsOk p := by
  fun_induction pushOutIfAux p <;> simp_all [slotsOk, Bool.and_comm]

theorem slotsOk_compileExp (p : WordLangProgHOL (BitVec width)) (h : slotsOk p = true) :
    slotsOk (WordSimp.compileExp p) = true := by
  refine (slotsOk_pushOutIfAux _).trans ?_
  apply slotsOk_simpDuplicateIf
  apply slotsOk_constFp
  rw [slotsOk_seqAssoc, h]
  rfl

/-! ### `word_inst` -/

theorem expSlotsOk_opConsts (op : BinOp) :
    expSlotsOk (opConsts op : WordLangExpHOL (BitVec width)) = true := by
  cases op <;> simp [opConsts, expSlotsOk]

theorem expSlotsOk_pullOps (op : BinOp) :
    ∀ xs acc : List (WordLangExpHOL (BitVec width)), (∀ e ∈ xs, expSlotsOk e = true) →
      (∀ e ∈ acc, expSlotsOk e = true) → ∀ e ∈ pullOps op xs acc, expSlotsOk e = true
  | [], acc, _, ha => by simpa only [pullOps] using ha
  | x :: xs, acc, hx, ha => by
      have hhead := hx x List.mem_cons_self
      have htail : ∀ e ∈ xs, expSlotsOk e = true := fun e he => hx e (List.mem_cons_of_mem _ he)
      have hcons : ∀ e ∈ x :: acc, expSlotsOk e = true := by
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact hhead
        · exact ha e he
      unfold pullOps
      split
      · split
        · refine expSlotsOk_pullOps op xs _ htail fun e he => ?_
          rcases List.mem_append.mp he with he | he
          · exact (expSlotsOk_op_iff _ _).mp hhead e he
          · exact ha e he
        · exact expSlotsOk_pullOps op xs _ htail hcons
      · exact expSlotsOk_pullOps op xs _ htail hcons

theorem expSlotsOk_convertSub (xs : List (WordLangExpHOL (BitVec width)))
    (h : ∀ e ∈ xs, expSlotsOk e = true) : expSlotsOk (convertSub xs) = true := by
  unfold convertSub
  split
  · simp [expSlotsOk]
  · rw [expSlotsOk_op]
    simp only [List.all_cons, List.all_nil, expSlotsOk, h _ List.mem_cons_self, Bool.and_self]
  · rw [expSlotsOk_op_iff]; exact h

theorem expSlotsOk_reduceConst (op : BinOp) (w : BitVec width)
    (rest : List (WordLangExpHOL (BitVec width))) (h : ∀ e ∈ rest, expSlotsOk e = true) :
    expSlotsOk (reduceConst op w rest) = true := by
  have hcons : expSlotsOk (.op op (.const w :: rest)) = true := by
    rw [expSlotsOk_op, List.all_cons, List.all_eq_true.mpr h]; simp [expSlotsOk]
  unfold reduceConst
  split
  · split
    · split
      · simp [expSlotsOk]
      · exact h _ List.mem_cons_self
      · rw [expSlotsOk_op_iff]; exact h
    · split
      · simp [expSlotsOk]
      · exact hcons
  · exact hcons

theorem expSlotsOk_optimizeConsts (op : BinOp) (ls : List (WordLangExpHOL (BitVec width)))
    (h : ∀ e ∈ ls, expSlotsOk e = true) : expSlotsOk (optimizeConsts op ls) = true := by
  have hsnd : ∀ e ∈ (holPartition (fun e => isConst e) ls).2, expSlotsOk e = true := fun e he =>
    h e (((holPerm_iff _ _).mp (permPartitionMisc _ ls _ _ rfl)).mem_iff.mpr
      (List.mem_append_right _ he))
  unfold optimizeConsts
  rcases hp : holPartition (fun e => isConst e) ls with ⟨l1, l2⟩
  rw [hp] at hsnd
  dsimp only
  split
  · rw [expSlotsOk_op_iff]; exact hsnd
  · exact expSlotsOk_reduceConst _ _ _ hsnd

theorem expSlotsOk_pullExp (e : WordLangExpHOL (BitVec width)) :
    expSlotsOk e = true → expSlotsOk (pullExp e) = true := by
  fun_induction pullExp e <;> intro h
  case case1 ls newLs ih =>
    rw [expSlotsOk_op_iff] at h
    refine expSlotsOk_convertSub _ fun e he => ?_
    obtain ⟨⟨x, hx⟩, -, rfl⟩ := List.mem_map.mp he
    exact ih x hx (h x hx)
  case case2 => exact expSlotsOk_opConsts _
  case case3 ih =>
    rw [expSlotsOk_op_iff] at h
    exact ih (h _ List.mem_cons_self)
  case case4 ih =>
    rw [expSlotsOk_op_iff] at h
    refine expSlotsOk_optimizeConsts _ _ (expSlotsOk_pullOps _ _ _ (fun e he => ?_) (by simp))
    obtain ⟨⟨x, hx⟩, -, rfl⟩ := List.mem_map.mp he
    exact ih x hx (h x hx)
  all_goals simp_all [expSlotsOk]

theorem expSlotsOk_flattenExp (e : WordLangExpHOL (BitVec width)) :
    expSlotsOk e = true → expSlotsOk (flattenExp e) = true := by
  fun_induction flattenExp e <;> intro h
  case case1 exps ih =>
    rw [expSlotsOk_op_iff] at h ⊢
    intro e he
    obtain ⟨⟨x, hx⟩, -, rfl⟩ := List.mem_map.mp he
    exact ih x hx (h x hx)
  case case2 => exact expSlotsOk_opConsts _
  all_goals simp_all [expSlotsOk, expSlotsOk_op]

theorem slotsOk_instSelectExp (c : AsmConfigExact width) (tar temp : Nat)
    (exp : WordLangExpHOL (BitVec width)) :
    expSlotsOk exp = true → slotsOk (instSelectExp c tar temp exp) = true := by
  induction exp using (measure (fun e : WordLangExpHOL (BitVec width) => sizeOf e)).wf.induction
      generalizing tar temp with
  | h exp ih =>
    intro h
    have ih' : ∀ (e : WordLangExpHOL (BitVec width)) (t1 t2 : Nat), sizeOf e < sizeOf exp →
        expSlotsOk e = true → slotsOk (instSelectExp c t1 t2 e) = true :=
      fun e t1 t2 hs he => ih e hs t1 t2 he
    clear ih
    fun_cases instSelectExp c tar temp exp
    all_goals
      try simp only [expSlotsOk, expSlotsOk_op, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true] at h
    all_goals simp +zetaDelta only [slotsOk, Bool.and_true, Bool.and_eq_true]
    all_goals
      repeat' first
        | exact h
        | (refine ih' _ _ _ (by simp; try omega) ?_)
        | (simp_all [expSlotsOk, expSlotsOk_op]; done)
        | constructor

theorem slotsOk_instSelect (c : AsmConfigExact width) (n : Nat)
    (prog : WordLangProgHOL (BitVec width)) :
    slotsOk prog = true → slotsOk (instSelect c n prog) = true := by
  have hsel : ∀ (e : WordLangExpHOL (BitVec width)) (t1 t2 : Nat), expSlotsOk e = true →
      slotsOk (instSelectExp c t1 t2 (flattenExp (pullExp e))) = true := fun e t1 t2 h =>
    slotsOk_instSelectExp c t1 t2 _ (expSlotsOk_flattenExp _ (expSlotsOk_pullExp _ h))
  have hadd : ∀ (e e' : WordLangExpHOL (BitVec width)) (w : BitVec width) (t1 t2 : Nat),
      flattenExp (pullExp e) = .op .add [e', .const w] → expSlotsOk e = true →
      slotsOk (instSelectExp c t1 t2 e') = true := fun e e' w t1 t2 he h => by
    have hf := expSlotsOk_flattenExp _ (expSlotsOk_pullExp _ h)
    rw [he, expSlotsOk_op_iff] at hf
    exact slotsOk_instSelectExp c t1 t2 _ (hf _ List.mem_cons_self)
  induction prog using
      (measure (fun p : WordLangProgHOL (BitVec width) => sizeOf p)).wf.induction with
  | h prog ih =>
    intro hp
    have ih' : ∀ p : WordLangProgHOL (BitVec width), sizeOf p < sizeOf prog →
        slotsOk p = true → slotsOk (instSelect c n p) = true := fun p hs => ih p hs
    clear ih
    fun_cases instSelect c n prog
    all_goals try simp only [slotsOk, Bool.and_eq_true] at hp
    all_goals
      try simp +zetaDelta only [slotsOk, expSlotsOk, expSlotsOk_op, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true]
    all_goals
      repeat' first
        | exact hp
        | exact hp.1
        | exact hp.2
        | exact hsel _ _ _ hp
        | exact hsel _ _ _ hp.2
        | exact hadd _ _ _ _ _ ‹_› hp
        | (refine ih' _ (by simp; try omega) ?_)
        | constructor
    case case12 ret dest args handler _ _ =>
      rcases ret with _ | ⟨x1, x2, q1, x3, x4⟩ <;> rcases handler with _ | ⟨y1, q2, y2, y3⟩ <;>
        simp only [slotsOk, Bool.and_eq_true, Bool.and_true] at hp ⊢
      · exact ih' _ (by simp; omega) hp
      · exact ih' _ (by simp; omega) hp
      · exact ⟨ih' _ (by simp; omega) hp.1, ih' _ (by simp; omega) hp.2⟩

/-! ### `word_alloc` -/

theorem expSlotsOk_ssaCcTransExp (f : Spt Nat) :
    ∀ e : WordLangExpHOL (BitVec width), expSlotsOk e = true →
      expSlotsOk (WordAlloc.ssaCcTransExp f e) = true
  | .const _, h | .lookup _, h => by rw [WordAlloc.ssaCcTransExp] <;> first | exact h | simp
  | .var _, _ => by rw [WordAlloc.ssaCcTransExp]; simp [expSlotsOk]
  | .load e, h => by
      rw [expSlotsOk] at h
      rw [WordAlloc.ssaCcTransExp, expSlotsOk]
      exact expSlotsOk_ssaCcTransExp f e h
  | .op op es, h => by
      rw [expSlotsOk_op_iff] at h
      rw [WordAlloc.ssaCcTransExp, expSlotsOk_op_iff]
      intro e he
      obtain ⟨⟨x, hx⟩, -, rfl⟩ := List.mem_map.mp he
      exact expSlotsOk_ssaCcTransExp f x (h x hx)
  | .shift sh e1 e2, h => by
      simp only [expSlotsOk, Bool.and_eq_true] at h
      rw [WordAlloc.ssaCcTransExp]
      simp only [expSlotsOk, Bool.and_eq_true]
      exact ⟨expSlotsOk_ssaCcTransExp f e1 h.1, expSlotsOk_ssaCcTransExp f e2 h.2⟩

theorem expSlotsOk_applyColourExp (f : Nat → Nat) :
    ∀ e : WordLangExpHOL (BitVec width),
      expSlotsOk (WordAlloc.applyColourExp f e) = expSlotsOk e
  | .const _ | .lookup _ | .var _ => by
      simp [WordAlloc.applyColourExp, WordAlloc.applyColourExpCore, expSlotsOk]
  | .load e => by
      have h := expSlotsOk_applyColourExp f e
      simpa only [WordAlloc.applyColourExp, WordAlloc.applyColourExpCore, expSlotsOk] using h
  | .op op es => by
      simp only [WordAlloc.applyColourExp, WordAlloc.applyColourExpCore]
      rw [Bool.eq_iff_iff, expSlotsOk_op_iff, expSlotsOk_op_iff]
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact forall₂_congr fun x _ => by
        rw [← expSlotsOk_applyColourExp f x, WordAlloc.applyColourExp]
  | .shift sh e1 e2 => by
      have h1 := expSlotsOk_applyColourExp f e1
      have h2 := expSlotsOk_applyColourExp f e2
      simp only [WordAlloc.applyColourExp] at h1 h2
      simp only [WordAlloc.applyColourExp, WordAlloc.applyColourExpCore, expSlotsOk, h1, h2]

section SSA

open Flapjack.Compiler.Backend.WordAlloc Flapjack.WordAlloc

theorem slotsOk_ssaCcTransInst (i : WordLangInst (BitVec width)) (ssa : Spt Nat) (na : Nat) :
    slotsOk (ssaCcTransInst i ssa na).1 = true := by
  fun_cases ssaCcTransInst i ssa na <;> simp [slotsOk]

theorem slotsOk_fakeMoves (prio : Option (Unit ⊕ Unit))
    (ls : List Nat) (nL nR : Spt Nat) (n : Nat) (prog1 prog2 : WordLangProgHOL (BitVec width)) (n' : Nat)
    (ssa ssa' : Spt Nat) (h : fakeMoves prio ls nL nR n = (prog1, prog2, n', ssa, ssa')) :
    slotsOk prog1 = true ∧ slotsOk prog2 = true := by
  have all : ∀ (ls : List Nat) (l r : Spt Nat) (na : Nat),
      let (a, b, _, _, _) := fakeMoves (width := width) prio ls l r na
      slotsOk a = true ∧ slotsOk b = true := by
    intro ls
    induction ls with
    | nil => intro l r na; simp [fakeMoves, slotsOk]
    | cons x xs ih =>
        intro l r na
        generalize he : fakeMoves (width := width) prio xs l r na = result
        rcases result with ⟨a, b, count, treeL, treeR⟩
        have previous := ih l r na
        rw [he] at previous
        simp only [fakeMoves, he]
        cases hl : sptLookup x treeL <;> cases hr : sptLookup x treeR <;>
          simp_all [slotsOk, fakeMove]
  have result := all ls nL nR n
  rw [h] at result
  exact result

theorem slotsOk_fakeSeq :
    ∀ ls : List Nat, slotsOk
      ((ls.map (fakeMove : Nat → WordLangProgHOL (BitVec width))).foldr .seq .skip) = true := by
  intro ls
  induction ls with
  | nil => simp [slotsOk]
  | cons name names ih => simpa [slotsOk, fakeMove] using ih

theorem slotsOk_loopSetup
    (names exitNames : Spt Unit) (ssa : Spt Nat) (na : Nat)
    (setupProg : WordLangProgHOL (BitVec width)) (ssaRefreshed : Spt Nat) (naRefreshed : Nat)
    (setup : loopSetup names exitNames ssa na = (setupProg, ssaRefreshed, naRefreshed)) :
    slotsOk setupProg = true := by
  unfold loopSetup at setup
  generalize hr : listNextVarRename
    (((sptToAList (sptUnion names exitNames)).map Prod.fst).filter
      fun v => (sptLookup v ssa).isNone) ssa na = renamed at setup
  rcases renamed with ⟨fresh, extended, next⟩
  generalize hm : listNextVarRenameMove (width := width) extended next
    (((sptToAList (sptUnion names exitNames)).map Prod.fst).filter
      fun v => (sptLookup v ssa).isSome) = moved at setup
  rcases moved with ⟨moves, refreshed, nextOut⟩
  simp only [hr, hm] at setup
  have fake := slotsOk_fakeSeq (width := width) fresh
  have moveConvention : slotsOk moves = true := by
    unfold listNextVarRenameMove at hm
    have projected := congrArg Prod.fst hm
    simp only at projected
    rw [← projected]
    simp [slotsOk]
  have output := congrArg Prod.fst setup
  simp only at output
  rw [← output]
  simp only [slotsOk, fake, moveConvention, Bool.and_self]

private theorem slotsOk_fix
    (prio : Option (Unit ⊕ Unit)) (l r : Spt Nat) (next : Nat) :
    let out := fixInconsistencies (width := width) prio l r next
    slotsOk out.1 = true ∧ slotsOk out.2.1 = true := by
  unfold fixInconsistencies
  generalize hm : mergeMoves ((sptToAList (sptUnion l r)).map Prod.fst) l r next = merged
  rcases merged with ⟨lmov, rmov, count, left, right⟩
  generalize hf : fakeMoves (width := width) prio ((sptToAList (sptUnion l r)).map Prod.fst)
    left right count = result
  rcases result with ⟨a, b, final, leftOut, rightOut⟩
  have facts := slotsOk_fakeMoves prio _ left right count a b final leftOut rightOut hf
  simpa [hm, hf, slotsOk] using facts

private theorem slotsOk_reconcile {β : Type}
    (current target : Spt Nat) (names : Spt β) :
    slotsOk (ssaReconcile current target names : WordLangProgHOL (BitVec width)) = true := by
  unfold ssaReconcile
  dsimp only
  split <;> simp [slotsOk]

private def SsaKeeps
    (prog : WordLangProgHOL (BitVec width)) : Prop :=
  ∀ ssa next tables, slotsOk prog = true →
    slotsOk (ssaCcTrans prog ssa next tables).1 = true

theorem slotsOk_ssaCcTrans_fst :
    ∀ (prog : WordLangProgHOL (BitVec width)) (ssa : Spt Nat) (n : Nat)
      (lt : List (Spt Nat × Spt Unit × Spt Unit)),
      slotsOk prog = true → slotsOk (ssaCcTrans prog ssa n lt).1 = true := by
  intro p
  apply WordLangProgHOL.rec
    (motive_1 := SsaKeeps)
    (motive_2 := fun ret => match ret with | none => True | some r => SsaKeeps r.2.2.1)
    (motive_3 := fun exc => match exc with | none => True | some r => SsaKeeps r.2.1)
    (motive_4 := fun r => SsaKeeps r.2.2.1)
    (motive_5 := fun r => SsaKeeps r.2.1)
    (motive_6 := fun r => SsaKeeps r.2.1)
    (motive_7 := fun r => SsaKeeps r.1) (t := p)
  all_goals dsimp only [SsaKeeps]
  all_goals intros
  all_goals try simp_all [ssaCcTrans, slotsOk, nextVarRename, listNextVarRenameMove,
    expSlotsOk_ssaCcTransExp]
  case inst =>
    rename_i instruction ssa next tables
    exact slotsOk_ssaCcTransInst instruction ssa next
  case ite =>
    exact slotsOk_fix _ _ _ _
  case loop =>
    rename_i names body exits ssa next tables bodyIH hb
    refine ⟨slotsOk_loopSetup names exits ssa next _ _ _ rfl, ?_⟩
    split
    · exact bodyIH _ _ _
    · simp only [slotsOk, Bool.and_eq_true]
      exact ⟨bodyIH _ _ _, slotsOk_reconcile _ _ _⟩
  case «break» | «continue» =>
    split
    · rfl
    · dsimp only
      split
      · rfl
      · simp only [slotsOk, Bool.and_true]
        exact slotsOk_reconcile _ _ _
  case shareInst =>
    split <;> simp_all [slotsOk, expSlotsOk_ssaCcTransExp]
  case call =>
    rename_i returns target arguments handler retIH excIH ssa next tables hc
    cases returns with
    | none =>
      cases handler with
      | none => simp_all [ssaCcTrans, slotsOk]
      | some exc =>
        rcases exc with ⟨excName, excBody, e1, e2⟩
        simp_all [ssaCcTrans, slotsOk]
    | some ret =>
      rcases ret with ⟨retNames, cutsets, retBody, l1, l2⟩
      cases handler with
      | none =>
        simp_all [ssaCcTrans, slotsOk, listNextVarRenameMove]
      | some exc =>
        rcases exc with ⟨excName, excBody, e1, e2⟩
        simp_all [ssaCcTrans, slotsOk, listNextVarRenameMove, nextVarRename,
          (slotsOk_fix _ _ _ _).1, (slotsOk_fix _ _ _ _).2]

theorem slotsOk_fullSsaCcTrans (n : Nat) (prog : WordLangProgHOL (BitVec width))
    (hp : slotsOk prog = true) : slotsOk (fullSsaCcTrans n prog) = true := by
  rcases hs : setupSSA (outputWidth := width) n (limitVar prog) prog with ⟨move, ssa, next⟩
  have hm : slotsOk move = true := by
    unfold setupSSA at hs
    rcases hr : listNextVarRename (evenList n) .ln (limitVar prog) with ⟨names, tree, counter⟩
    dsimp only at hs
    rw [hr] at hs
    cases hs
    simp [slotsOk]
  have hb := slotsOk_ssaCcTrans_fst prog ssa next [] hp
  rcases he : ssaCcTrans prog ssa next [] with ⟨body, finalMap, finalNext⟩
  rw [he] at hb
  simp only [fullSsaCcTrans, hs, he, slotsOk, hm, hb, Bool.and_self]

end SSA
section Colour

open Flapjack.Compiler.Backend.WordAlloc Flapjack.WordAlloc

theorem slotsOk_applyColour_eq (f : Nat → Nat) :
    ∀ prog : WordLangProgHOL (BitVec width),
      slotsOk (applyColour f prog) = slotsOk prog
  | .seq a b => by
      simp [applyColour, slotsOk, slotsOk_applyColour_eq f a,
        slotsOk_applyColour_eq f b]
  | .ite _ _ _ a b => by
      simp [applyColour, slotsOk, slotsOk_applyColour_eq f a,
        slotsOk_applyColour_eq f b]
  | .mustTerminate a => by
      simp [applyColour, slotsOk, slotsOk_applyColour_eq f a]
  | .loop _ a _ => by
      simp [applyColour, slotsOk, slotsOk_applyColour_eq f a]
  | .call none _ _ none => by simp [applyColour, slotsOk]
  | .call none _ _ (some (_, p, _, _)) => by
      simp [applyColour, slotsOk, slotsOk_applyColour_eq f p]
  | .call (some (_, _, r, _, _)) _ _ none => by
      simp [applyColour, slotsOk, slotsOk_applyColour_eq f r]
  | .call (some (_, _, r, _, _)) _ _ (some (_, p, _, _)) => by
      simp [applyColour, slotsOk, slotsOk_applyColour_eq f r,
        slotsOk_applyColour_eq f p]
  | .skip | .move _ _ | .inst _ | .assign _ _ | .get _ _ | .set _ _ | .store _ _
  | .alloc _ _ | .storeConsts _ _ _ _ _ | .raise _ | .return _ _ | .break _ | .continue _
  | .tick | .opCurrHeap _ _ _ | .locValue _ _ | .install _ _ _ _ _ | .codeBufferWrite _ _
  | .dataBufferWrite _ _ | .ffi _ _ _ _ _ _ | .shareInst _ _ _ => by
      simp [applyColour, slotsOk, expSlotsOk_applyColourExp]

theorem slotsOk_wordAlloc (fc : Nat) (c : AsmConfigExact width) (alg k : Nat)
    (prog : WordLangProgHOL (BitVec width)) (col : Option (Spt Nat)) (h : slotsOk prog = true) :
    slotsOk (wordAlloc fc c alg k prog col) = true := by
  rcases wordAlloc_cases fc c alg k prog col with he | ⟨f, he⟩
  · rw [he]; exact h
  · rw [he, slotsOk_applyColour_eq]; exact h

end Colour

/-! ### The other passes -/

theorem slotsOk_removeDead :
    ∀ (prog : WordLangProgHOL (BitVec width)) (q : _root_.Flapjack.NumSet) (r : List WordStoreHOL)
      (lt : List (_root_.Flapjack.NumSet × _root_.Flapjack.NumSet)),
      slotsOk prog = true →
      slotsOk (WordAlloc.removeDead prog q r lt).1 = true := by
  intro prog q r lt
  refine removeDead_induct (fun p p' => slotsOk p = true →
    slotsOk p' = true) (fun _ h => h) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ prog q r lt
  · intro p _ _; simp [slotsOk]
  · intro _ _ _ _; simp [slotsOk]
  · intro s1 s2 s1' s2' ih1 ih2 h
    simp only [slotsOk, Bool.and_eq_true] at h
    have h1 := ih1 h.1; have h2 := ih2 h.2
    unfold rdSeq; split <;> simp_all [slotsOk]
  · intro b b' ih h
    simp only [slotsOk] at h ⊢
    exact ih h
  · intro cmp r ri e2 e3 e2' e3' ih2 ih3 h
    simp only [slotsOk, Bool.and_eq_true] at h
    have h2 := ih2 h.1; have h3 := ih3 h.2
    unfold rdIte; split <;> simp_all [slotsOk]
  · intro n b e b' ih h
    simp only [slotsOk] at h ⊢
    exact ih h
  · intro v cut ret l1 l2 dest args ret' ih h
    simp only [slotsOk, Bool.and_eq_true] at h ⊢
    exact ⟨ih h.1, h.2⟩
  · intro v cut ret l1 l2 dest args hn hp a b ret' hp' ihr ihp h
    simp only [slotsOk, Bool.and_eq_true] at h ⊢
    exact ⟨ihr h.1, ihp h.2⟩

omit [NeZero width] in
theorem slotsOk_cseOut
    {p q : WordLangProgHOL (BitVec width)} (h : WordCse.CseOut p q)
    (hp : slotsOk p = true) : slotsOk q = true := by
  induction h with
  | refl => exact hp
  | move => simp [slotsOk]
  | seq _ _ _ _ _ _ iha ihb =>
    simp only [slotsOk, Bool.and_eq_true] at hp ⊢; exact ⟨iha hp.1, ihb hp.2⟩
  | ite _ _ _ _ _ _ _ _ _ iha ihb =>
    simp only [slotsOk, Bool.and_eq_true] at hp ⊢; exact ⟨iha hp.1, ihb hp.2⟩
  | mustTerminate _ _ _ ih =>
    simp only [slotsOk] at hp ⊢; exact ih hp
  | loop _ _ _ _ _ ih => simp only [slotsOk] at hp ⊢; exact ih hp

theorem slotsOk_copyOut
    {I : WordCopy.CopyState → Prop} {p q : WordLangProgHOL (BitVec width)} (h : CopyOut I p q)
    (hp : slotsOk p = true) : slotsOk q = true := by
  induction h with
  | refl => exact hp
  | inst i cs =>
    rcases copyPropInst_shape i cs with h | ⟨j, h⟩ <;> rw [h] <;> simp [slotsOk]
  | set => simpa [slotsOk, expSlotsOk] using hp
  | codeBufferWrite | dataBufferWrite => simp [slotsOk] at hp
  | shareInst _ _ exp cs =>
    simp only [slotsOk] at hp ⊢
    unfold WordCopy.copyPropShare
    split
    · simp [expSlotsOk]
    · simp [expSlotsOk, expSlotsOk_op]
    · exact hp
  | seq _ _ _ _ _ _ iha ihb =>
    simp only [slotsOk, Bool.and_eq_true] at hp ⊢; exact ⟨iha hp.1, ihb hp.2⟩
  | ite _ _ _ _ _ _ _ _ _ _ _ iha ihb =>
    simp only [slotsOk, Bool.and_eq_true] at hp ⊢; exact ⟨iha hp.1, ihb hp.2⟩
  | mustTerminate _ _ _ ih =>
    simp only [slotsOk] at hp ⊢; exact ih hp
  | loop _ _ _ _ _ ih => simp only [slotsOk] at hp ⊢; exact ih hp
  | _ => simp [slotsOk]

theorem slotsOk_threeToTwoRegProg (b : Bool) :
    ∀ prog : WordLangProgHOL (BitVec width), slotsOk prog = true →
      slotsOk (threeToTwoRegProg b prog) = true := by
  intro program source
  cases b <;> simp [threeToTwoRegProg, source]
  induction program using
      (measure (fun p : WordLangProgHOL (BitVec width) => sizeOf p)).wf.induction with
  | h program ih =>
    fun_cases threeToTwoReg program <;> simp_all +zetaDelta [slotsOk]
    all_goals
      repeat' first
        | (apply ih
           change sizeOf _ < sizeOf _
           simp_wf
           try omega)
        | assumption
        | simp_all +zetaDelta [slotsOk]
        | split
        | constructor

private theorem slotsOk_ofDestSeqMove
    (program : WordLangProgHOL (BitVec width)) (priority : Nat)
    (moves : List (Nat × Nat)) (rest : WordLangProgHOL (BitVec width))
    (descriptor : WordUnreach.destSeqMove program = some (priority, moves, rest))
    (source : slotsOk program = true) :
    slotsOk rest = true := by
  cases program <;> simp_all [WordUnreach.destSeqMove, slotsOk]
  case move =>
    rw [← descriptor.2.2]
    simp [slotsOk]
  case seq first second =>
    cases first <;> simp_all [slotsOk]

theorem slotsOk_simpSeq
    (ps qs : WordLangProgHOL (BitVec width))
    (h : slotsOk ps = true ∧ slotsOk qs = true) :
    slotsOk (WordUnreach.simpSeq ps qs) = true := by
  obtain ⟨firstValid, secondValid⟩ := h
  fun_cases WordUnreach.simpSeq ps qs <;> simp_all +zetaDelta [slotsOk]
  apply slotsOk_ofDestSeqMove qs <;> assumption

theorem slotsOk_seqAssocRight
    (ps qs : WordLangProgHOL (BitVec width))
    (h : slotsOk ps = true ∧ slotsOk qs = true) :
    slotsOk (WordUnreach.seqAssocRight ps qs) = true := by
  obtain ⟨firstValid, secondValid⟩ := h
  induction ps using
      (measure (fun p : WordLangProgHOL (BitVec width) => sizeOf p)).wf.induction
      generalizing qs with
  | h first ih =>
    fun_cases WordUnreach.seqAssocRight first qs <;> try simp_all +zetaDelta only [slotsOk]
    all_goals
      repeat' first
        | (apply slotsOk_simpSeq; constructor)
        | (apply ih
           change sizeOf _ < sizeOf _
           simp_wf
           try omega)
        | assumption
        | simp_all +zetaDelta only [slotsOk, Bool.and_eq_true]
        | split
        | constructor

theorem slotsOk_removeUnreach
    (prog : WordLangProgHOL (BitVec width)) :
    slotsOk prog = true → slotsOk (WordUnreach.removeUnreach prog) = true :=
  fun h => slotsOk_seqAssocRight prog .skip ⟨h, by simp [slotsOk]⟩


/-! ### `word_to_word` -/

open WordToWord in
/-- `compile_single` keeps `slotsOk`. -/
theorem slotsOk_compileSingle (twoRegArith : Bool) (regCount alg : Nat) (c : AsmConfigExact width)
    (progOpt : (Nat × Nat × WordLangProgHOL (BitVec width)) × Option (Spt Nat))
    (h : slotsOk progOpt.1.2.2 = true) :
    slotsOk (compileSingle twoRegArith regCount alg c progOpt).2.2 = true := by
  rcases progOpt with ⟨⟨n, ar, prog⟩, col⟩
  apply slotsOk_wordAlloc
  apply slotsOk_removeDead
  apply slotsOk_removeUnreach
  apply slotsOk_threeToTwoRegProg
  apply slotsOk_copyOut (copyProp_out _)
  apply slotsOk_cseOut (wordCommonSubexpElim_out _)
  apply slotsOk_removeDead
  apply slotsOk_fullSsaCcTrans
  apply slotsOk_instSelect
  exact slotsOk_compileExp prog h

theorem slotsOk_removeMustTerminate (p : WordLangProgHOL (BitVec width)) :
    slotsOk p = true → slotsOk (WordRemove.removeMustTerminate p) = true := by
  refine removeMustTerminate_induct (fun p p' => slotsOk p = true → slotsOk p' = true)
    (fun _ h => h) ?_ ?_ ?_ ?_ ?_ ?_ ?_ p
  all_goals intros
  all_goals simp_all [slotsOk]

open WordToWord in
/-- `word_to_word$compile` keeps `slotsOk` and `not_created_subprogs` of all programs. -/
theorem compile_slotsOk (P : WordLangProgHOL (BitVec width) → Bool) (wconf : WordToWord.Config)
    (aconf : AsmConfigExact width) (progs0 : List (Nat × Nat × WordLangProgHOL (BitVec width)))
    (col : List (Option (Spt Nat))) (progs : List (Nat × Nat × WordLangProgHOL (BitVec width)))
    (hcomp : compile wconf aconf progs0 = (col, progs))
    (h : ∀ x ∈ progs0, slotsOk x.2.2 = true ∧ notCreatedSubprogsHOL P x.2.2 = true) :
    ∀ x ∈ progs, slotsOk x.2.2 = true ∧ notCreatedSubprogsHOL P x.2.2 = true := by
  simp only [compile, Prod.mk.injEq] at hcomp
  obtain ⟨-, rfl⟩ := hcomp
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have hy := h y.1 (List.of_mem_zip hy).1
  rw [fullCompileSingle_eq]
  exact ⟨slotsOk_removeMustTerminate _ (slotsOk_compileSingle _ _ _ _ _ hy.1),
    notCreated_removeMustTerminate _ _ (compile_single_not_created_subprogs _ _ _ _ _ _ hy.2)⟩

end Flapjack.WordConvs
