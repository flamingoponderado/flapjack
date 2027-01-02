module

public import Flapjack.Compiler.Backend.Semantics.StackSem.Semantics
public import Flapjack.Compiler.Backend.StackProps.EvaluateConsts
public import Flapjack.FiniteMap.MapKeys

@[expose] public section

/-!
# StackLang code that uses neither the bitmaps nor the code and data buffers

Flapjack-only; no HOL original, hence no `@[hol]` tags.  HOL's `pan_installed` requires the
first five heap words to hold the addresses of the bitmaps and of the two buffers, because
the startup code loads them into the store slots `BitmapBase`, `BitmapBuffer`,
`BitmapBufferEnd`, `CodeBuffer` and `CodeBufferEnd`.  Code that satisfies `noBitmaps` never
reads those slots, the bitmaps or the buffers, so its behaviour does not depend on them
(`semantics_replaceBitmaps`).  This is the StackLang part of the compiler correctness
theorem for arbitrary initial heap words, `panToTargetCompileSemanticsWords`.

`stub` is the label of code that does read the bitmaps, namely the `StoreConsts` stub that
`word_to_stack` always emits.  The predicate also excludes every way to reach it, and the
invariant `noLoc` states that its code address is nowhere in the state.
-/

namespace Flapjack.Compiler.Backend.StackProps

open Flapjack.Compiler.Backend.StackLang Flapjack.Compiler.Encoders.Asm
open Flapjack.StackSemStateOps Flapjack.StackSemControl Flapjack.StackSemMeasure
open Flapjack.StackSemEvaluate Flapjack.StackSemRegisterTransfers

/-- The store slots that hold the addresses of the bitmaps and of the two buffers. -/
def isBitmapSlot : WordStoreHOL → Bool
  | .bitmapBase | .bitmapBuffer | .bitmapBufferEnd | .codeBuffer | .codeBufferEnd => true
  | _ => false

/-- No use of the bitmaps, the buffers and their store slots, and no reference to the code
address of `stub`. -/
def noBitmaps {width : Nat} [NeZero width] (stub : Nat) : HolProg width → Prop
  | .get _ name => isBitmapSlot (storeOfSyntax name) = false
  | .set name _ => isBitmapSlot (storeOfSyntax name) = false
  | .alloc _ | .storeConsts _ _ _ | .install _ _ _ _ _ | .codeBufferWrite _ _
  | .dataBufferWrite _ _ | .bitmapLoad _ _ => False
  | .seq first second => noBitmaps stub first ∧ noBitmaps stub second
  | .ite _ _ _ first second => noBitmaps stub first ∧ noBitmaps stub second
  | .loop body => noBitmaps stub body
  | .call ret dest handler =>
      dest ≠ .inl stub ∧
      (match ret with
        | some (body, _, _, l2) => noBitmaps stub body ∧ l2 ≠ 0
        | none => True) ∧
      (match handler with
        | some (body, _, _) => noBitmaps stub body
        | none => True)
  | .jumpLower _ _ dest => dest ≠ stub
  | .rawCall dest => dest ≠ stub
  | .locValue _ l1 l2 => ¬ (l1 = stub ∧ l2 = 0)
  | _ => True

theorem noBitmaps_call {width : Nat} [NeZero width] {stub : Nat}
    {ret : Option (HolProg width × Nat × Nat × Nat)} {dest : Sum Nat Nat}
    {handler : Option (HolProg width × Nat × Nat)} :
    noBitmaps stub (.call ret dest handler) ↔
      dest ≠ .inl stub ∧ (∀ r, ret = some r → noBitmaps stub r.1 ∧ r.2.2.2 ≠ 0) ∧
        ∀ h, handler = some h → noBitmaps stub h.1 := by
  rcases ret with _ | ⟨_, _, _, _⟩ <;> rcases handler with _ | ⟨_, _, _⟩ <;>
    simp [noBitmaps]

/-- Every entry of the code table, except the stub itself, satisfies `noBitmaps`. -/
def noBitmapsCode {width : Nat} [NeZero width] (stub : Nat) (code : Spt (HolProg width)) :
    Prop :=
  ∀ name program, sptLookup name code = some program → name ≠ stub → noBitmaps stub program

/-- The store `values` on the five bitmap and buffer slots, and `store` elsewhere. -/
def replaceSlots {β : Type} (values store : HolFiniteMapExact WordStoreHOL β) :
    HolFiniteMapExact WordStoreHOL β where
  lookup name := if isBitmapSlot name then values.lookup name else store.lookup name
  finiteSupport := by
    obtain ⟨keys1, h1⟩ := values.finiteSupport
    obtain ⟨keys2, h2⟩ := store.finiteSupport
    refine ⟨keys1 ++ keys2, fun key h => List.mem_append.mpr ?_⟩
    split at h
    · exact Or.inl (h1 key h)
    · exact Or.inr (h2 key h)

theorem replaceSlots_updateEq {β : Type} (values store : HolFiniteMapExact WordStoreHOL β)
    (name : WordStoreHOL) (x : β) (h : isBitmapSlot name = false) :
    (replaceSlots values store).updateEq (name, x) =
      replaceSlots values (store.updateEq (name, x)) := by
  apply HolFiniteMapExact.ext_lookup
  intro key
  change (if key = name then some x else if isBitmapSlot key then _ else _) =
    if isBitmapSlot key then _ else if key = name then some x else _
  by_cases hk : key = name
  · subst hk; simp [h]
  · simp [hk]

section Replace

variable {width : Nat} [NeZero width] {C F : Type}
variable (bitmaps : List (BitVec width)) (codeBuffer : WordSemBuffer width 8)
  (dataBuffer : WordSemBuffer width width)
  (values : HolFiniteMapExact WordStoreHOL (WordLocW width))

/-- Replace the bitmaps, the two buffers and their five store slots. -/
def replaceBitmaps (s : StackSemStateFiniteExact width C F) :
    StackSemStateFiniteExact width C F :=
  { s with
    bitmaps := bitmaps
    codeBuffer := codeBuffer
    dataBuffer := dataBuffer
    store := replaceSlots values s.store }

@[inherit_doc] local notation "rb" => replaceBitmaps bitmaps codeBuffer dataBuffer values

open StackSemInst StackSemIntegerInstructions StackSemFpInstructions
  StackSemFpRegisterInstructions StackSemExpressions StackSemShMem

theorem getVar_rb (v : Nat) (s : StackSemStateFiniteExact width C F) :
    getVar v (rb s) = getVar v s := rfl

theorem rb_memory (s : StackSemStateFiniteExact width C F) : (rb s).memory = s.memory := rfl
theorem rb_mdomain (s : StackSemStateFiniteExact width C F) : (rb s).mdomain = s.mdomain := rfl
theorem rb_be (s : StackSemStateFiniteExact width C F) : (rb s).be = s.be := rfl
theorem rb_ffi (s : StackSemStateFiniteExact width C F) : (rb s).ffi = s.ffi := rfl
theorem rb_code (s : StackSemStateFiniteExact width C F) : (rb s).code = s.code := rfl
theorem rb_regs (s : StackSemStateFiniteExact width C F) : (rb s).regs = s.regs := rfl
theorem rb_clock (s : StackSemStateFiniteExact width C F) : (rb s).clock = s.clock := rfl
theorem rb_stack (s : StackSemStateFiniteExact width C F) : (rb s).stack = s.stack := rfl
theorem rb_stackSpace (s : StackSemStateFiniteExact width C F) :
    (rb s).stackSpace = s.stackSpace := rfl
theorem rb_useStack (s : StackSemStateFiniteExact width C F) : (rb s).useStack = s.useStack := rfl
theorem rb_useStore (s : StackSemStateFiniteExact width C F) : (rb s).useStore = s.useStore := rfl

theorem wordExp_rb_const (s : StackSemStateFiniteExact width C F) (w : BitVec width) :
    wordExp (rb s) (.const w) = wordExp s (.const w) := by simp [wordExp]

theorem wordExp_rb_op (s : StackSemStateFiniteExact width C F) (op : BinOp) (v r : Nat) :
    wordExp (rb s) (.op op [.var v, .var r]) = wordExp s (.op op [.var v, .var r]) := by
  simp [wordExp, replaceBitmaps]

theorem wordExp_rb_opConst (s : StackSemStateFiniteExact width C F) (op : BinOp) (v : Nat)
    (w : BitVec width) :
    wordExp (rb s) (.op op [.var v, .const w]) = wordExp s (.op op [.var v, .const w]) := by
  simp [wordExp, replaceBitmaps]

theorem wordExp_rb_shift (s : StackSemStateFiniteExact width C F) (sh : Shift) (v r : Nat) :
    wordExp (rb s) (.shift sh (.var v) (.var r)) = wordExp s (.shift sh (.var v) (.var r)) := by
  simp [wordExp, replaceBitmaps]

theorem wordExp_rb_shiftConst (s : StackSemStateFiniteExact width C F) (sh : Shift) (v : Nat)
    (w : BitVec width) :
    wordExp (rb s) (.shift sh (.var v) (.const w)) = wordExp s (.shift sh (.var v) (.const w)) := by
  simp [wordExp, replaceBitmaps]

theorem wordExp_rb_currHeap (s : StackSemStateFiniteExact width C F) (op : BinOp) (v : Nat) :
    wordExp (rb s) (.op op [.var v, .lookup .currHeap]) =
      wordExp s (.op op [.var v, .lookup .currHeap]) := by
  simp [wordExp, replaceBitmaps, replaceSlots, isBitmapSlot]

theorem instHOL_rb (i : HolInst width) (s : StackSemStateFiniteExact width C F) :
    instHOL i (rb s) = (instHOL i s).map rb := by
  rcases i with _ | ⟨r, w⟩ | a | ⟨op, r, a⟩ | f
  on_goal 3 => rcases a with ⟨op, d, r, ri | ri⟩ | ⟨sh, d, r, ri | ri⟩ | _ | _ | _ | _ | _ | _
  all_goals simp only [instHOL, instFp, instInteger, instFpRegister,
    instFpSqrt, instFpToInt, instFpFromInt, Option.join_some, assign,
    wordExp_rb_const, wordExp_rb_op, wordExp_rb_opConst, wordExp_rb_shift,
    wordExp_rb_shiftConst, getVar, StackSemStateOps.getVars, getFpVar, memLoad, memStore,
    setVar, setFpVar]
  all_goals simp only [replaceBitmaps]
  all_goals repeat' (split <;> try simp_all)
  all_goals first
    | rfl
    | (rename_i h1 h2; rw [← h1, ← h2.2]; rfl)

theorem shMemOp_rb (op : HolMemop) (r : Nat) (a : BitVec width)
    (s : StackSemStateFiniteExact width C F) :
    shMemOp op r a (rb s) = ((shMemOp op r a s).1, rb (shMemOp op r a s).2) := by
  cases op <;> simp only [shMemOp, shMemLoad, shMemStore, shMemLoadByte, shMemStoreByte,
    shMemLoad16, shMemStore16, shMemLoad32, shMemStore32, getVar, replaceBitmaps]
  all_goals repeat' (split <;> simp_all)

end Replace

/-- The code address of `stub` is in no register and no memory word. -/
structure noLocMem {width : Nat} [NeZero width] {C F : Type} (stub : Nat)
    (s : StackSemStateFiniteExact width C F) : Prop where
  regs : ∀ v, s.regs.lookup v ≠ some (.loc stub 0)
  memory : ∀ address, s.memory address ≠ .loc stub 0

/-- The code address of `stub` is in no register, memory word, store slot or stack slot. -/
structure noLoc {width : Nat} [NeZero width] {C F : Type} (stub : Nat)
    (s : StackSemStateFiniteExact width C F) : Prop extends noLocMem stub s where
  store : ∀ v, s.store.lookup v ≠ some (.loc stub 0)
  stack : ∀ w ∈ s.stack, w ≠ .loc stub 0

/-- Instructions change neither the store nor the stack. -/
theorem instHOL_store_stack {width : Nat} [NeZero width] {C F : Type} {i : HolInst width}
    {s t : StackSemStateFiniteExact width C F} (h : StackSemInst.instHOL i s = some t) :
    t.store = s.store ∧ t.stack = s.stack := by
  cases i <;> simp only [StackSemInst.instHOL, StackSemFpInstructions.instFp,
    StackSemIntegerInstructions.instInteger, StackSemFpRegisterInstructions.instFpRegister,
    StackSemFpRegisterInstructions.instFpSqrt, StackSemFpRegisterInstructions.instFpToInt,
    StackSemFpRegisterInstructions.instFpFromInt, Option.join_some] at h
  all_goals repeat' split at h
  all_goals try simp only [StackSemExpressions.assign] at h
  all_goals repeat' split at h
  all_goals try contradiction
  all_goals try simp only [Option.some.injEq] at h
  all_goals cases h
  all_goals try exact ⟨rfl, rfl⟩
  have hmem := ‹memStore _ _ s = some t›
  unfold memStore at hmem
  split at hmem
  all_goals cases hmem
  exact ⟨rfl, rfl⟩

namespace noLocMem

open StackSemInst StackSemIntegerInstructions StackSemFpInstructions
  StackSemFpRegisterInstructions StackSemExpressions StackSemShMem

variable {width : Nat} [NeZero width] {C F : Type} {stub : Nat}
  {s : StackSemStateFiniteExact width C F}

theorem setVar (h : noLocMem stub s) (v : Nat) {x : WordLocW width} (hx : x ≠ .loc stub 0) :
    noLocMem stub (setVar v x s) := by
  refine ⟨fun w => ?_, h.memory⟩
  simp only [StackSemStateOps.setVar, HolFiniteMapExact.updateEq, FUPDATE_HOL]
  split
  · simpa using hx
  · exact h.regs w

theorem ne_of_getVar (h : noLocMem stub s) {v : Nat} {x : WordLocW width}
    (hx : getVar v s = some x) : x ≠ .loc stub 0 := by
  rintro rfl; exact h.regs v hx

theorem memStoreByte {m m' : BitVec width → WordLocW width} {dm : BitVec width → Bool}
    {be : Bool} {a : BitVec width} {b : BitVec 8} (h : ∀ x, m x ≠ .loc stub 0)
    (hm : memStoreByteAuxExact m dm be a b = some m') : ∀ x, m' x ≠ .loc stub 0 := by
  simp only [memStoreByteAuxExact] at hm
  split at hm <;> try contradiction
  split at hm <;> try contradiction
  cases hm
  intro x; dsimp only; split
  · simp
  · exact h x

theorem memStore32 {m m' : BitVec width → WordLocW width} {dm : BitVec width → Bool}
    {be : Bool} {a : BitVec width} {b : BitVec 32} (h : ∀ x, m x ≠ .loc stub 0)
    (hm : memStore32Exact m dm be a b = some m') : ∀ x, m' x ≠ .loc stub 0 := by
  simp only [memStore32Exact] at hm
  split at hm <;> try contradiction
  split at hm <;> try contradiction
  split at hm <;> try contradiction
  cases hm
  intro x; dsimp only; split
  · simp
  · exact h x

theorem writeBytearray {m : BitVec width → WordLocW width} {dm : BitVec width → Bool}
    {be : Bool} (h : ∀ x, m x ≠ .loc stub 0) :
    ∀ (bs : List (BitVec 8)) (a : BitVec width) x,
      writeBytearrayExact a bs m dm be x ≠ .loc stub 0
  | [], _ => h
  | b :: bs, a => by
      intro x
      simp only [writeBytearrayExact]
      cases hm : memStoreByteAuxExact (writeBytearrayExact (a + 1) bs m dm be) dm be a b with
      | some m' => exact memStoreByte (writeBytearray h bs (a + 1)) hm x
      | none => exact h x

theorem memLoad (h : noLocMem stub s) {a : BitVec width} {x : WordLocW width}
    (hx : memLoad a s = some x) : x ≠ .loc stub 0 := by
  simp only [StackSemStateOps.memLoad] at hx
  split at hx <;> try contradiction
  cases hx; exact h.memory a

theorem memStore (h : noLocMem stub s) {a : BitVec width} {x : WordLocW width}
    {t : StackSemStateFiniteExact width C F} (hx : x ≠ .loc stub 0)
    (ht : memStore a x s = some t) : noLocMem stub t := by
  simp only [StackSemStateOps.memStore] at ht
  split at ht <;> try contradiction
  cases ht
  refine ⟨h.regs, fun b => ?_⟩
  dsimp only; split
  · exact hx
  · exact h.memory b

theorem instHOL (h : noLocMem stub s) {i : HolInst width} {t : StackSemStateFiniteExact width C F}
    (hi : instHOL i s = some t) : noLocMem stub t := by
  cases i <;> simp only [StackSemInst.instHOL, instFp, instInteger, instFpRegister,
    instFpSqrt, instFpToInt, instFpFromInt, Option.join_some] at hi
  all_goals repeat' split at hi
  all_goals try simp only [assign] at hi
  all_goals repeat' split at hi
  all_goals try contradiction
  all_goals try simp only [Option.some.injEq] at hi
  all_goals cases hi
  all_goals first
    | exact h
    | (refine h.setVar _ ?_; simp; done)
    | (refine (h.setVar _ ?_).setVar _ ?_ <;> simp)
    | (refine h.setVar _ ?_; exact h.ne_of_getVar ‹_›)
    | (refine h.setVar _ ?_; exact h.memLoad ‹_›)
    | (refine h.memStore ?_ ‹_›; exact h.ne_of_getVar ‹_›)
    | exact ⟨h.regs, h.memory⟩
    | exact ⟨h.regs, memStoreByte h.memory (by assumption)⟩
    | exact ⟨h.regs, memStore32 h.memory (by assumption)⟩

end noLocMem

namespace noLoc

open StackSemInst StackSemIntegerInstructions StackSemFpInstructions
  StackSemFpRegisterInstructions StackSemExpressions StackSemShMem

variable {width : Nat} [NeZero width] {C F : Type} {stub : Nat}
  {s : StackSemStateFiniteExact width C F}

theorem emptyEnv (h : noLoc stub s) : noLoc stub (emptyEnv s) :=
  ⟨⟨by intro v; simp [StackSemStateOps.emptyEnv, HolFiniteMapExact.empty], h.memory⟩, h.store,
    by simp [StackSemStateOps.emptyEnv]⟩

theorem withClock (h : noLoc stub s) (k : Nat) :
    noLoc stub ({ s with clock := k } : StackSemStateFiniteExact width C F) :=
  ⟨⟨h.regs, h.memory⟩, h.store, h.stack⟩

theorem setVar (h : noLoc stub s) (v : Nat) {x : WordLocW width} (hx : x ≠ .loc stub 0) :
    noLoc stub (setVar v x s) :=
  ⟨h.tonoLocMem.setVar v hx, h.store, h.stack⟩

theorem setStore (h : noLoc stub s) (v : WordStoreHOL) {x : WordLocW width}
    (hx : x ≠ .loc stub 0) : noLoc stub (setStore v x s) := by
  refine ⟨⟨h.regs, h.memory⟩, fun w => ?_, h.stack⟩
  simp only [StackSemStateOps.setStore, HolFiniteMapExact.updateEq, FUPDATE_HOL]
  split
  · simpa using hx
  · exact h.store w

theorem ne_of_getVar (h : noLoc stub s) {v : Nat} {x : WordLocW width}
    (hx : getVar v s = some x) : x ≠ .loc stub 0 := h.tonoLocMem.ne_of_getVar hx

theorem instHOL (h : noLoc stub s) {i : HolInst width} {t : StackSemStateFiniteExact width C F}
    (hi : instHOL i s = some t) : noLoc stub t := by
  obtain ⟨h1, h2⟩ := instHOL_store_stack hi
  exact ⟨h.tonoLocMem.instHOL hi, by rw [h1]; exact h.store, by rw [h2]; exact h.stack⟩

theorem shMemOp (h : noLoc stub s) (op : HolMemop) (r : Nat) (a : BitVec width) :
    noLoc stub (shMemOp op r a s).2 := by
  cases op <;> simp only [StackSemShMem.shMemOp, shMemLoad, shMemStore, shMemLoadByte,
    shMemStoreByte, shMemLoad16, shMemStore16, shMemLoad32, shMemStore32]
  all_goals repeat' split
  all_goals first
    | exact h
    | exact ⟨⟨h.regs, h.memory⟩, h.store, h.stack⟩
    | exact ⟨⟨(h.setVar r (by simp)).regs, h.memory⟩, h.store, h.stack⟩

end noLoc

section Evaluate

variable {width : Nat} [NeZero width] {C F : Type}
variable (bitmaps : List (BitVec width)) (codeBuffer : WordSemBuffer width 8)
  (dataBuffer : WordSemBuffer width width)
  (values : HolFiniteMapExact WordStoreHOL (WordLocW width))

@[inherit_doc] local notation "rb" => replaceBitmaps bitmaps codeBuffer dataBuffer values

theorem noBitmaps_of_findCode {stub : Nat} {κ : Type} {dest : Sum Nat κ}
    {regs : HolFiniteMapExact κ (WordLocW width)} {code : Spt (HolProg width)}
    {program : HolProg width} (h : findCode dest regs code = some program)
    (hcode : noBitmapsCode stub code) (hdest : dest ≠ .inl stub)
    (hregs : ∀ v, regs.lookup v ≠ some (.loc stub 0)) : noBitmaps stub program := by
  cases dest with
  | inl label => exact hcode _ _ h (by rintro rfl; exact hdest rfl)
  | inr reg =>
    simp only [findCode] at h
    split at h
    · rename_i label hl
      exact hcode _ _ h (by rintro rfl; exact hregs _ hl)
    · contradiction

/-- What `evaluate` does to a program without bitmaps: it does not put the address of `stub`
in the state, keeps the code, and does not see the replaced parts of the state. -/
structure SwapOk (stub : Nat) (s : StackSemStateFiniteExact width C F)
    (run runSwapped : Option (StackSemResult width) × StackSemStateFiniteExact width C F) :
    Prop where
  noLoc : noLoc stub run.2
  code : run.2.code = s.code
  swapped : runSwapped = (run.1, rb run.2)

/-- Split the run from `s`, and follow the same branch in the run from `rb s`. -/
local macro "split_both" : tactic =>
  `(tactic| split <;> first
    | (rename_i hu; erw [ite_eq_left hu])
    | (rename_i hu; erw [ite_eq_right hu])
    | (rename_i hu; erw [dite_eq_left hu])
    | (rename_i hu; erw [dite_eq_right hu])
    | skip)

theorem evaluate_rb (stub : Nat) :
    ∀ (m : Nat × Nat) (p : HolProg width) (s : StackSemStateFiniteExact width C F),
      stackSemMeasure p s = m → noBitmaps stub p → noBitmapsCode stub s.code → noLoc stub s →
      SwapOk bitmaps codeBuffer dataBuffer values stub s (evaluate (p, s)) (evaluate (p, rb s)) := by
  intro m
  induction m using EvaluateAddClock.lexNat_wf.induction with
  | _ m ih =>
  intro p s hm hp hc hn
  subst hm
  have same : ∀ r : Option (StackSemResult width),
      SwapOk bitmaps codeBuffer dataBuffer values stub s (r, s) (r, rb s) :=
    fun r => ⟨hn, rfl, rfl⟩
  have empty : ∀ r : Option (StackSemResult width),
      SwapOk bitmaps codeBuffer dataBuffer values stub s (r, emptyEnv s) (r, emptyEnv (rb s)) :=
    fun r => ⟨hn.emptyEnv, rfl, rfl⟩
  have var : ∀ v x, x ≠ .loc stub 0 →
      SwapOk bitmaps codeBuffer dataBuffer values stub s
        ((none : Option (StackSemResult width)), setVar v x s) (none, setVar v x (rb s)) :=
    fun v x hx => ⟨hn.setVar v hx, rfl, rfl⟩
  have callee : ∀ (t : StackSemStateFiniteExact width C F)
      (run runSwapped : Option (StackSemResult width) × StackSemStateFiniteExact width C F),
      t.code = s.code → SwapOk bitmaps codeBuffer dataBuffer values stub t run runSwapped →
      SwapOk bitmaps codeBuffer dataBuffer values stub s
        (match run with
          | (res, s') => if badFunReturn res then (some .error, s') else (res, s'))
        (match runSwapped with
          | (res, s') => if badFunReturn res then (some .error, s') else (res, s')) := by
    rintro t ⟨r, u⟩ _ ht ⟨h1, h2, rfl⟩
    dsimp only at h1 h2 ⊢
    split <;> exact ⟨h1, h2.trans ht, rfl⟩
  cases p
  case skip => simp only [evaluate_skip]; exact same _
  case halt v =>
    simp only [evaluate_halt, getVar_rb]
    split_both
    · exact empty _
    · exact same _
  case ret v =>
    simp only [evaluate_ret, getVar_rb]
    split <;> exact same _
  case raise v =>
    simp only [evaluate_raise, getVar_rb]
    split <;> exact same _
  case «break» v => simp only [evaluate_break]; exact same _
  case «continue» v => simp only [evaluate_continue]; exact same _
  case alloc => exact hp.elim
  case storeConsts => exact hp.elim
  case install => exact hp.elim
  case codeBufferWrite => exact hp.elim
  case dataBufferWrite => exact hp.elim
  case bitmapLoad => exact hp.elim
  case get v n =>
    have hl : (rb s).store.lookup (storeOfSyntax n) = s.store.lookup (storeOfSyntax n) := by
      simp only [noBitmaps] at hp
      simp [replaceBitmaps, replaceSlots, hp]
    simp only [evaluate_get, hl, rb_useStore]
    split_both
    · exact same _
    · split_both
      · rename_i x hx
        exact var _ _ (by rintro rfl; exact hn.store _ hx)
      · exact same _
  case set n v =>
    simp only [noBitmaps] at hp
    simp only [evaluate_set, getVar_rb, rb_useStore]
    by_cases hu : s.useStore = true
    · simp only [hu, not_true_eq_false, ite_false]
      split_both
      · rename_i x hx
        refine ⟨hn.setStore _ (hn.ne_of_getVar hx), rfl, ?_⟩
        simp only [setStore, replaceBitmaps, replaceSlots_updateEq _ _ _ _ hp]
      · exact same _
    · simp only [hu]
      exact same _
  case opCurrHeap b d src =>
    simp only [evaluate_opCurrHeap, wordExp_rb_currHeap, rb_useStore]
    split_both
    · exact same _
    · split_both
      · exact var _ _ (by simp)
      · exact same _
  case tick =>
    simp only [evaluate_tick, rb_clock]
    split_both
    · exact empty _
    · exact ⟨⟨⟨hn.regs, hn.memory⟩, hn.store, hn.stack⟩, rfl, rfl⟩
  case inst i =>
    simp only [evaluate_inst, instHOL_rb]
    cases hi : StackSemInst.instHOL i s with
    | none => exact same _
    | some t =>
      obtain ⟨-, -, -, -, -, hcode, -⟩ := StackPropsInstructionConstants.instConst i s t hi
      exact ⟨hn.instHOL hi, hcode, rfl⟩
  case shMemOp op r addr =>
    cases addr with
    | addr a w =>
    simp only [evaluate_shMemOp, wordExp_rb_opConst, rb_clock]
    split_both
    · rename_i a' _
      split_both
      · exact empty _
      · have hd : noLoc stub (decClock s) := ⟨⟨hn.regs, hn.memory⟩, hn.store, hn.stack⟩
        refine ⟨hd.shMemOp op r a', ?_, shMemOp_rb bitmaps codeBuffer dataBuffer values op r a'
          (decClock s)⟩
        cases op <;> simp only [StackSemShMem.shMemOp, StackSemShMem.shMemLoad,
          StackSemShMem.shMemStore, StackSemShMem.shMemLoadByte, StackSemShMem.shMemStoreByte,
          StackSemShMem.shMemLoad16, StackSemShMem.shMemStore16, StackSemShMem.shMemLoad32,
          StackSemShMem.shMemStore32]
        all_goals repeat' split
        all_goals rfl
    · exact same _
  case ffi n a b c d e =>
    simp only [evaluate_ffi, getVar_rb, rb_memory, rb_mdomain, rb_be, rb_ffi]
    split_both
    · split_both
      · split_both
        · exact same _
        · refine ⟨⟨⟨fun v => ?_, noLocMem.writeBytearray hn.memory _ _⟩, hn.store, hn.stack⟩,
            rfl, rfl⟩
          simp only [restrictIn_lookup]
          split_both
          · exact hn.regs v
          · simp
      · exact same _
    · exact same _
  case locValue r l1 l2 =>
    simp only [evaluate_locValue, rb_code]
    split_both
    · exact var r (.loc l1 l2) (by simpa only [noBitmaps, ne_eq, WordLocW.loc.injEq] using hp)
    · exact same _
  case stackAlloc n =>
    simp only [evaluate_stackAlloc, rb_useStack, rb_stack, rb_stackSpace]
    split_both
    · exact same _
    · split_both
      · exact empty _
      · exact ⟨⟨⟨hn.regs, hn.memory⟩, hn.store, hn.stack⟩, rfl, rfl⟩
  case stackFree n =>
    simp only [evaluate_stackFree, rb_useStack, rb_stack, rb_stackSpace]
    split_both
    · exact same _
    · split_both
      · exact empty _
      · exact ⟨⟨⟨hn.regs, hn.memory⟩, hn.store, hn.stack⟩, rfl, rfl⟩
  case stackGetSize r =>
    simp only [evaluate_stackGetSize, rb_useStack, rb_stackSpace]
    split_both
    · exact same _
    · exact var _ _ (by simp)
  case stackSetSize r =>
    simp only [evaluate_stackSetSize, getVar_rb, rb_useStack, rb_stack]
    split_both
    · exact same _
    · split_both
      · rename_i w _
        split_both
        · exact empty _
        · have := hn.setVar r (x := .word (w <<< wordShiftAmount width)) (by simp)
          exact ⟨⟨⟨this.regs, this.memory⟩, this.store, this.stack⟩, rfl, rfl⟩
      · exact same _
  case stackLoad r n =>
    simp only [evaluate_stackLoad, rb_useStack, rb_stack, rb_stackSpace]
    split_both
    · exact same _
    · split_both
      · exact var _ _ (hn.stack _ (List.getElem_mem _))
      · exact empty _
  case stackLoadAny r rn =>
    simp only [evaluate_stackLoadAny, getVar_rb, rb_useStack, rb_stack, rb_stackSpace]
    split_both
    · exact same _
    · split_both
      · rename_i w _
        split_both
        · exact var _ _ (hn.stack _ (List.getElem_mem _))
        · exact empty _
      · exact empty _
  case stackStore r n =>
    simp only [evaluate_stackStore, getVar_rb, rb_useStack, rb_stack, rb_stackSpace]
    split_both
    · exact same _
    · split_both
      · exact empty _
      · split_both
        · exact empty _
        · rename_i x hx
          refine ⟨⟨⟨hn.regs, hn.memory⟩, hn.store, fun w hw => ?_⟩, rfl, rfl⟩
          rcases List.mem_or_eq_of_mem_set hw with hw | rfl
          · exact hn.stack w hw
          · exact hn.ne_of_getVar hx
  case stackStoreAny r rn =>
    simp only [evaluate_stackStoreAny, getVar_rb, rb_useStack, rb_stack, rb_stackSpace]
    split_both
    · exact same _
    · split_both
      · rename_i x w hx _
        split_both
        · refine ⟨⟨⟨hn.regs, hn.memory⟩, hn.store, fun w hw => ?_⟩, rfl, rfl⟩
          rcases List.mem_or_eq_of_mem_set hw with hw | rfl
          · exact hn.stack w hw
          · exact hn.ne_of_getVar hx
        · exact empty _
      · exact empty _
  case seq c1 c2 =>
    have h1 := ih _ (seq_first_measure_lt c1 c2 s) c1 s rfl hp.1 hc hn
    have hlt := seq_second_measure_lt c1 c2 s (evaluate (c1, s))
    simp only [evaluate_seq]
    obtain ⟨hl, hco, hsw⟩ := h1
    rw [hsw]
    generalize evaluate (c1, s) = run at hl hco hlt ⊢
    obtain ⟨r1, t1⟩ := run
    cases r1 with
    | some x => exact ⟨hl.withClock _, hco, rfl⟩
    | none =>
      have hco' : t1.code = s.code := hco
      have h2 := ih _ hlt c2 _ rfl hp.2 (by rw [← hco'] at hc; exact hc) (hl.withClock _)
      exact ⟨h2.noLoc, h2.code.trans hco, h2.swapped⟩
  case ite cmp r1 ri c1 c2 =>
    have hi : StackSemStateOps.getVarImm (HolRegImm.toWordRegImm ri) (rb s) =
        StackSemStateOps.getVarImm (HolRegImm.toWordRegImm ri) s := by cases ri <;> rfl
    simp only [evaluate_ite, getVar_rb, hi]
    split_both
    · split_both
      · exact ih _ (if_first_measure_lt cmp r1 ri c1 c2 s) c1 s rfl hp.1 hc hn
      · exact ih _ (if_second_measure_lt cmp r1 ri c1 c2 s) c2 s rfl hp.2 hc hn
      · exact same _
    · exact same _
  case loop c1 =>
    have h1 := ih _ (loop_body_measure_lt c1 s) c1 s rfl hp hc hn
    have hlt := loop_reentry_measure_lt c1 s (evaluate (c1, s))
    obtain ⟨hl, hco, hsw⟩ := h1
    rw [evaluate_loop, evaluate_loop, hsw]
    generalize evaluate (c1, s) = run at hl hco hlt ⊢
    obtain ⟨r1, t1⟩ := run
    have hco' : t1.code = s.code := hco
    simp only [fixClock, rb_clock] at hlt ⊢
    by_cases hr : contLoop r1 = true
    · simp only [hr, ite_true]
      by_cases h0 : min s.clock t1.clock = 0
      · simp only [h0, ite_true]
        exact ⟨(hl.withClock _).emptyEnv, hco, rfl⟩
      · simp only [h0, ite_false]
        have h2 := ih _ (hlt h0) (.loop c1) _ rfl hp (by rw [← hco'] at hc; exact hc)
          (hl.withClock _)
        exact ⟨h2.noLoc, h2.code.trans hco, h2.swapped⟩
    · simp only [hr]
      exact ⟨hl.withClock _, hco, rfl⟩
  case jumpLower r1 r2 dest =>
    simp only [evaluate_jumpLower, getVar_rb, rb_regs, rb_code, rb_clock]
    split_both
    · split_both
      · split_both
        · exact same _
        · rename_i prog hf
          split_both
          · exact empty _
          · rename_i h0
            have h1 := ih _ (callee_measure_lt prog _ s h0) prog (decClock s) rfl
              (noBitmaps_of_findCode hf hc (by simpa [noBitmaps] using hp) hn.regs) hc
              (hn.withClock _)
            exact callee (decClock s) _ _ rfl h1
      · exact same _
    · exact same _
  case rawCall dest =>
    simp only [evaluate_rawCall, rb_code, rb_clock]
    split_both
    · exact same _
    · rename_i prog hf
      split_both
      · rename_i first body hd
        split_both
        · exact empty _
        · rename_i h0
          have hb : noBitmaps stub body := by
            have := hc _ _ hf hp
            cases prog <;> simp only [destSeq, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hd
            exact hd.2 ▸ this.2
          exact callee (decClock s) _ _ rfl (ih _ (callee_measure_lt body _ s h0) body (decClock s) rfl hb hc
            (hn.withClock _))
      · exact same _
  case call ret dest handler =>
    obtain ⟨hd, hret, hhandler⟩ := noBitmaps_call.mp hp
    rcases ret with _ | ⟨retH, link, l1, l2⟩
    · simp only [evaluate_call, rb_regs, rb_code, rb_clock]
      split_both
      · exact same _
      · rename_i prog hf
        split_both
        · exact same _
        · split_both
          · exact empty _
          · rename_i h0
            have h1 := ih _ (callee_measure_lt prog _ s h0) prog (decClock s) rfl
              (noBitmaps_of_findCode hf hc hd hn.regs) hc (hn.withClock _)
            have h2 : SwapOk bitmaps codeBuffer dataBuffer values stub (decClock s)
                (fixClock (decClock s) (evaluate (prog, decClock s)))
                (fixClock (decClock (rb s)) (evaluate (prog, rb (decClock s)))) := by
              rw [h1.swapped]; exact ⟨h1.noLoc.withClock _, h1.code, rfl⟩
            exact callee (decClock s) _ _ rfl h2
    · simp only [evaluate_call, rb_regs, rb_code, rb_clock]
      split_both
      · exact same _
      · rename_i prog hf
        split_both
        · exact empty _
        · rename_i h0
          have hlink : (.loc l1 l2 : WordLocW width) ≠ .loc stub 0 := by
            simp only [ne_eq, WordLocW.loc.injEq, not_and]; intro _; exact (hret _ rfl).2
          have hs := hn.setVar link hlink
          have h1 := ih _ (lexNat_decClock (setVar link (.loc l1 l2) s) _ _ h0) prog
            (decClock (setVar link (.loc l1 l2) s)) rfl
            (noBitmaps_of_findCode hf hc hd (fun v => by
              simp only [HolFiniteMapExact.eraseEq, FDOMSUB_HOL]
              split_both
              · simp
              · exact hn.regs v)) hc (hs.withClock _)
          have hlt := fun cont => call_continuation_measure_lt cont
            (.call (some (retH, link, l1, l2)) dest handler) s link l1 l2
            (evaluate (prog, decClock (setVar link (.loc l1 l2) s))) h0
          obtain ⟨hl, hco, hsw⟩ := h1
          erw [hsw]
          generalize evaluate (prog, decClock (setVar link (.loc l1 l2) s)) = run
            at hl hco hlt ⊢
          obtain ⟨r1, t1⟩ := run
          have hcode : t1.code = s.code := hco
          have hc1 : noBitmapsCode stub t1.code := by rw [hcode]; exact hc
          have hnt := hl.withClock (min (decClock (setVar link (.loc l1 l2) s)).clock t1.clock)
          have done : ∀ r : Option (StackSemResult width), SwapOk bitmaps codeBuffer dataBuffer
              values stub s
              (r, { t1 with
                clock := min (decClock (setVar link (.loc l1 l2) s)).clock t1.clock })
              (r, rb { t1 with
                clock := min (decClock (setVar link (.loc l1 l2) s)).clock t1.clock }) :=
            fun r => ⟨hnt, hcode, rfl⟩
          rcases r1 with _ | ⟨x⟩ | ⟨x⟩ | _ | _ | _ | _ | _ | _
          all_goals try exact done _
          · by_cases hx : x = .loc l1 l2
            · have h2 := ih _ (hlt retH) retH _ rfl (hret _ rfl).1 hc1 hnt
              simp only [fixClock, hx, ne_eq, not_true_eq_false, ite_false]
              exact ⟨h2.noLoc, h2.code.trans hcode, h2.swapped⟩
            · simp only [fixClock, hx, ne_eq, not_false_eq_true, ite_true]
              exact done _
          · rcases handler with _ | ⟨hbody, hl1, hl2⟩
            · exact done _
            · by_cases hx : x = .loc hl1 hl2
              · have h2 := ih _ (hlt hbody) hbody _ rfl (hhandler _ rfl) hc1 hnt
                simp only [fixClock, hx, ne_eq, not_true_eq_false, ite_false]
                exact ⟨h2.noLoc, h2.code.trans hcode, h2.swapped⟩
              · simp only [fixClock, hx, ne_eq, not_false_eq_true, ite_true]
                exact done _

/-- The behaviour does not depend on the bitmaps, the buffers and their store slots. -/
theorem semantics_replaceBitmaps {stub start : Nat} {s : StackSemStateFiniteExact width C F}
    (hcode : noBitmapsCode stub s.code) (hloc : noLoc stub s) (hstart : start ≠ stub) :
    semantics start (rb s) = semantics start s :=
  semantics_congr start s (rb s) rb (fun _ => rfl) fun k =>
    (evaluate_rb bitmaps codeBuffer dataBuffer values stub _ _ { s with clock := k } rfl
      (noBitmaps_call.mpr (by simpa using hstart)) hcode (hloc.withClock k)).swapped

end Evaluate

/-- Clock-neutral code without bitmaps, such as the startup code, does not put the address of
`stub` in the registers and the memory, whatever the code table contains. -/
theorem noLocMem_of_clockNeutral {width : Nat} [NeZero width] {C F : Type} {stub : Nat} :
    ∀ (p : HolProg width) (s : StackSemStateFiniteExact width C F),
      clockNeutralHOL p → noBitmaps stub p → noLocMem stub s →
      noLocMem stub (evaluate (p, s)).2
  | .seq c1 c2, s, hc, hp, hn => by
    have h1 := noLocMem_of_clockNeutral c1 s hc.1 hp.1 hn
    rw [evaluate_seq]
    generalize evaluate (c1, s) = run at h1 ⊢
    obtain ⟨_ | r, t⟩ := run
    · exact noLocMem_of_clockNeutral c2 _ hc.2 hp.2 ⟨h1.regs, h1.memory⟩
    · exact ⟨h1.regs, h1.memory⟩
  | .ite cmp r ri c1 c2, s, hc, hp, hn => by
    rw [evaluate_ite]
    split
    · split
      · exact noLocMem_of_clockNeutral c1 s hc.1 hp.1 hn
      · exact noLocMem_of_clockNeutral c2 s hc.2 hp.2 hn
      · exact hn
    · exact hn
  | .skip, s, _, _, hn => by rw [evaluate_skip]; exact hn
  | .halt v, s, _, _, hn => by
    rw [evaluate_halt]; split
    · exact ⟨by intro v; simp [emptyEnv, HolFiniteMapExact.empty], hn.memory⟩
    · exact hn
  | .inst i, s, _, _, hn => by
    rw [evaluate_inst]; split
    · exact hn.instHOL (by assumption)
    · exact hn
  | .locValue r l1 l2, s, _, hp, hn => by
    rw [evaluate_locValue]; split
    · exact hn.setVar r (by simpa only [noBitmaps, ne_eq, WordLocW.loc.injEq] using hp)
    · exact hn

end Flapjack.Compiler.Backend.StackProps
