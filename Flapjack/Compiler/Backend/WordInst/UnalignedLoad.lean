module

public import Flapjack.HolRef
public import Flapjack.Pancake.WordLang
public import Flapjack.Compiler.Encoders.Asm

@[expose] public section

/-!
# The eight bytes at any address, written with two aligned loads

Pancake has no load from an address that is not aligned. A program can read the eight
bytes at `q` from the two aligned words that hold them:

`(ld64 (q & -8) >>> ((q & 7) << 3)) | ((ld64 ((q & -8) + 8) << 1) << (63 ^ ((q & 7) << 3)))`

`unalignedLoad?` recognises this expression in the form `flattenExp (pullExp _)` gives it, and
`instSelectExp` makes one `loadU` of it on little-endian x86-64, where a plain `mov`
reads any address. Both aligned words stay a condition: the source expression has a
value only if both are in the domain. Flapjack extension, no HOL counterpart.
-/

namespace Flapjack.Compiler.Backend.WordInst

open Flapjack Flapjack.Compiler.Encoders.Asm

mutual
/-- Equality test of two expressions; store names never compare equal. -/
def expBeq {width : Nat} : WordLangExpHOL (BitVec width) → WordLangExpHOL (BitVec width) → Bool
  | .const a, .const b => decide (a = b)
  | .var a, .var b => decide (a = b)
  | .load a, .load b => expBeq a b
  | .op o l, .op p m => decide (o = p) && expsBeq l m
  | .shift s a b, .shift t c d => decide (s = t) && expBeq a c && expBeq b d
  | _, _ => false
/-- `expBeq` on lists. -/
def expsBeq {width : Nat} :
    List (WordLangExpHOL (BitVec width)) → List (WordLangExpHOL (BitVec width)) → Bool
  | [], [] => true
  | a :: l, b :: m => expBeq a b && expsBeq l m
  | _, _ => false
end

mutual
theorem eq_of_expBeq {width : Nat} : ∀ (a b : WordLangExpHOL (BitVec width)),
    expBeq a b = true → a = b
  | .const a, e, h => by cases e <;> simp_all [expBeq]
  | .var a, e, h => by cases e <;> simp_all [expBeq]
  | .lookup a, e, h => by cases e <;> simp_all [expBeq]
  | .load a, e, h => by
      cases e <;> simp only [expBeq, Bool.false_eq_true] at h
      rw [eq_of_expBeq a _ h]
  | .op o l, e, h => by
      cases e <;> simp only [expBeq, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [h.1, eq_of_expsBeq l _ h.2]
  | .shift s a b, e, h => by
      cases e <;> simp only [expBeq, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [h.1.1, eq_of_expBeq a _ h.1.2, eq_of_expBeq b _ h.2]
theorem eq_of_expsBeq {width : Nat} : ∀ (l m : List (WordLangExpHOL (BitVec width))),
    expsBeq l m = true → l = m
  | [], m, h => by cases m <;> simp_all [expsBeq]
  | a :: l, m, h => by
      cases m <;> simp only [expsBeq, Bool.false_eq_true, Bool.and_eq_true] at h
      rw [eq_of_expBeq a _ h.1, eq_of_expsBeq l _ h.2]
end

/-- The part from the word that holds the byte at `q`. -/
def unalignedLow {width : Nat} (q : WordLangExpHOL (BitVec width)) :
    WordLangExpHOL (BitVec width) :=
  .shift .lsr (.load (.op .and [q, .const (-8)]))
    (.shift .lsl (.op .and [q, .const 7]) (.const 3))

/-- The part from the word after it; nothing if `q` is aligned. -/
def unalignedHigh {width : Nat} (q : WordLangExpHOL (BitVec width)) :
    WordLangExpHOL (BitVec width) :=
  .shift .lsl (.shift .lsl (.load (.op .add [.op .and [q, .const (-8)], .const 8])) (.const 1))
    (.op .xor [.shift .lsl (.op .and [q, .const 7]) (.const 3), .const 63])

/-- `some (e, w)` if `op [e1, e2]` is the two-word form of the eight bytes at `e + w` and the
target has an instruction for it. -/
def unalignedLoad? {width : Nat} [NeZero width] (c : AsmConfigExact width) (op : BinOp)
    (e1 e2 : WordLangExpHOL (BitVec width)) :
    Option (WordLangExpHOL (BitVec width) × BitVec width) :=
  match e2 with
  | .shift .lsr (.load (.op .and [q, _])) _ =>
      if c.isa = .x86_64 ∧ c.bigEndian = false ∧ width = 64 ∧ op = .or ∧
          expBeq e1 (unalignedHigh q) = true ∧ expBeq e2 (unalignedLow q) = true then
        match q with
        | .op .add [e, .const w] =>
            if asmAddrOffsetOkExact c w = true then some (e, w) else some (q, 0)
        | _ => some (q, 0)
      else none
  | _ => none

/-- What a recognised expression is. -/
theorem unalignedLoad?_spec {width : Nat} [NeZero width] {c : AsmConfigExact width} {op : BinOp}
    {e1 e2 q : WordLangExpHOL (BitVec width)} {w : BitVec width}
    (h : unalignedLoad? c op e1 e2 = some (q, w)) :
    c.isa = .x86_64 ∧ c.bigEndian = false ∧ width = 64 ∧ op = .or ∧
      ∃ q0, e1 = unalignedHigh q0 ∧ e2 = unalignedLow q0 ∧
        ((q0 = .op .add [q, .const w] ∧ asmAddrOffsetOkExact c w = true) ∨ (q0 = q ∧ w = 0)) := by
  unfold unalignedLoad? at h
  split at h
  · rename_i q0 _ _
    split at h
    · rename_i hc
      refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, q0, eq_of_expBeq _ _ hc.2.2.2.2.1,
        eq_of_expBeq _ _ hc.2.2.2.2.2, ?_⟩
      split at h
      · split at h
        · rename_i hw
          cases h
          exact .inl ⟨rfl, hw⟩
        · cases h; exact .inr ⟨rfl, rfl⟩
      · cases h; exact .inr ⟨rfl, rfl⟩
    · cases h
  · cases h

/-- For the recursion of `instSelectExp`. -/
theorem unalignedLoad?_sizeOf {width : Nat} [NeZero width] {c : AsmConfigExact width} {op : BinOp}
    {e1 e2 q : WordLangExpHOL (BitVec width)} {w : BitVec width}
    (h : unalignedLoad? c op e1 e2 = some (q, w)) :
    sizeOf q < sizeOf (WordLangExpHOL.op op [e1, e2]) := by
  obtain ⟨-, -, -, -, q0, -, rfl, hq⟩ := unalignedLoad?_spec h
  have : sizeOf q ≤ sizeOf q0 := by
    rcases hq with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · simp; omega
    · exact Nat.le_refl _
  simp [unalignedLow]; omega

/-- A constant operand is never the low part. -/
@[simp] theorem unalignedLoad?_const {width : Nat} [NeZero width] (c : AsmConfigExact width)
    (op : BinOp) (e1 : WordLangExpHOL (BitVec width)) (w : BitVec width) :
    unalignedLoad? c op e1 (.const w) = none := rfl

/-- The selected instruction is valid, if the offset zero is. -/
theorem unalignedLoad?_ok {width : Nat} [NeZero width] {c : AsmConfigExact width} {op : BinOp}
    {e1 e2 q : WordLangExpHOL (BitVec width)} {w : BitVec width}
    (h : unalignedLoad? c op e1 e2 = some (q, w)) (h0 : asmAddrOffsetOkExact c 0 = true) :
    c.isa = .x86_64 ∧ c.bigEndian = false ∧ asmAddrOffsetOkExact c w = true := by
  obtain ⟨h1, h2, -, -, q0, -, -, hq⟩ := unalignedLoad?_spec h
  refine ⟨h1, h2, ?_⟩
  rcases hq with ⟨-, hw⟩ | ⟨-, rfl⟩
  · exact hw
  · exact h0

end Flapjack.Compiler.Backend.WordInst
