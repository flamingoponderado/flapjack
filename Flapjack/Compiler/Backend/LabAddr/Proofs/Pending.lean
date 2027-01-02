module

public import Flapjack.Compiler.Backend.LabAddr.Proofs.Expr
public import Flapjack.Compiler.Backend.LabAddr.Proofs.Places

@[expose] public section

/-!
# What the two codes have in their registers

`Agree pending dead old new`: the registers are the same except for those that are postponed or
dead, and a postponed one has in the old code what its expression gives in the new one.
-/

namespace Flapjack.Compiler.Backend.LabAddr

open Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Backend.LabSem
open Flapjack.Compiler.Backend.LabFuse
open Flapjack.Compiler.Encoders.Asm Flapjack

variable {width : Nat} [NeZero width] {C F : Type}

structure Agree (pending : Pending width) (dead : Dead) (old new : Nat → WordLocW width) : Prop where
  same : ∀ x, dead.getLsbD x = false → (∀ expr, (x, expr) ∉ pending) → old x = new x
  value : ∀ x expr, (x, expr) ∈ pending → expr.value new = some (old x)
  /-- the registers that `Pending.mask` can have -/
  small : ∀ x expr, (x, expr) ∈ pending → x < 16

variable {pending rest : Pending width} {dead : Dead} {old new : Nat → WordLocW width}

theorem Agree.sameBut (h : Agree [] dead old new) : SameBut dead old new :=
  fun x hx => h.same x hx (by simp)

theorem _root_.Flapjack.Compiler.Backend.LabFuse.SameBut.agree (h : SameBut dead old new) :
    Agree [] dead old new := ⟨fun x hx _ => h x hx, by simp, by simp⟩

theorem mask_mem {x : Nat} (h : pending.mask.getLsbD x = true) : ∃ expr, (x, expr) ∈ pending := by
  induction pending with
  | nil => simp [Pending.mask] at h
  | cons entry pending ih =>
    simp only [Pending.mask, List.foldr_cons, Dead.write, BitVec.getLsbD_or, Bool.or_eq_true,
      BitVec.getLsbD_twoPow, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨-, rfl⟩
    · obtain ⟨expr, h⟩ := ih h
      exact ⟨expr, .tail _ h⟩
    · exact ⟨entry.2, .head _⟩

theorem mem_mask {x : Nat} {expr : Expr width} (h : (x, expr) ∈ pending) (hx : x < 16) :
    pending.mask.getLsbD x = true := by
  induction pending with
  | nil => simp at h
  | cons entry pending ih =>
    simp only [Pending.mask, List.foldr_cons, Dead.write, BitVec.getLsbD_or, Bool.or_eq_true,
      BitVec.getLsbD_twoPow, Bool.and_eq_true, decide_eq_true_eq]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inr ⟨hx, rfl⟩
    · exact .inl (ih h)

theorem operand_value (h : Agree pending dead old new) {x : Nat} {expr : Expr width}
    (ho : pending.operand dead x = some expr) : expr.value new = some (old x) := by
  unfold Pending.operand at ho
  split at ho
  · rename_i e he
    obtain rfl := Option.some.inj ho
    refine h.value x e ?_
    clear h
    induction pending with
    | nil => simp at he
    | cons entry pending ih =>
      rcases entry with ⟨y, e'⟩
      rw [List.lookup_cons] at he
      split at he
      · rename_i hxy
        obtain rfl := Option.some.inj he
        rw [beq_iff_eq.mp hxy]
        exact .head _
      · exact .tail _ (ih he)
  · rename_i he
    split at ho
    · simp at ho
    · rename_i hd
      obtain rfl := Option.some.inj ho
      refine congrArg some (h.same x (by simpa using hd) fun e hmem => ?_).symm
      have := List.lookup_eq_none_iff.mp he (x, e) hmem
      simp at this

theorem advance_mem {written : List Nat} (h : pending.advance written dead = some rest) :
    (∀ x expr, (x, expr) ∈ rest → (x, expr) ∈ pending ∧ x ∉ written ∧
      ∀ register ∈ written, expr.uses register = false) ∧
    ∀ x expr, (x, expr) ∈ pending → x ∉ written → dead.getLsbD x = false → (x, expr) ∈ rest := by
  unfold Pending.advance at h
  simp only at h
  split at h
  · rename_i hall
    obtain rfl := Option.some.inj h
    rw [List.all_eq_true] at hall
    refine ⟨fun x expr hmem => ?_, fun x expr hmem hx hd => ?_⟩
    · have h1 := List.mem_filter.mp hmem
      have h2 := List.all_eq_true.mp (hall _ hmem)
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at h1 h2
      exact ⟨h1.1, h1.2.1, h2⟩
    · exact List.mem_filter.mpr ⟨hmem, by simp [hx, hd]⟩
  · simp at h

/-- Both codes write the same to the registers `written`. Before, `dead0` is dead, which is dead
afterwards too or written. -/
theorem Agree.advance {written : List Nat} {dead0 : Dead} {old' new' : Nat → WordLocW width}
    (h : Agree pending dead0 old new) (ha : pending.advance written dead = some rest)
    (hdead : ∀ x, dead0.getLsbD x = true → dead.getLsbD x = true ∨ x ∈ written)
    (hw : ∀ x ∈ written, old' x = new' x) (ho : ∀ x ∉ written, old' x = old x)
    (hn : ∀ x ∉ written, new' x = new x) : Agree rest dead old' new' := by
  obtain ⟨h1, h2⟩ := advance_mem ha
  refine ⟨?_, ?_, fun x expr hmem => h.small x expr (h1 x expr hmem).1⟩
  · intro x hx hmem
    by_cases hxw : x ∈ written
    · exact hw x hxw
    · rw [ho x hxw, hn x hxw]
      refine h.same x ?_ fun expr he => hmem expr (h2 x expr he hxw hx)
      cases hd : dead0.getLsbD x with
      | false => rfl
      | true =>
        rcases hdead x hd with hd | hd
        · rw [hx] at hd; exact absurd hd (by simp)
        · exact absurd hd hxw
  · intro x expr hmem
    obtain ⟨g1, g2, g3⟩ := h1 x expr hmem
    rw [ho x g2, ← h.value x expr g1]
    refine Expr.value_congr fun register hu => hn register fun hr => ?_
    rw [g3 register hr] at hu
    exact absurd hu (by simp)

/-- The old code writes `value` to `register`, and the new code does not. -/
theorem Agree.postpone {register : Nat} {expr : Expr width} {value : WordLocW width} {dead0 : Dead}
    (h : Agree pending dead0 old new) (hr : register < 16)
    (hdead : ∀ x, dead0.getLsbD x = true → dead.getLsbD x = true ∨ x ∈ [register])
    (hv : expr.value new = some value) :
    Agree (if dead.getLsbD register then
        pending.filter fun entry => entry.1 != register && !dead.getLsbD entry.1
      else (register, expr) ::
        pending.filter fun entry => entry.1 != register && !dead.getLsbD entry.1)
      dead (fun x => if x = register then value else old x) new := by
  have keep : ∀ x e, (x, e) ∈ (pending.filter fun entry =>
      entry.1 != register && !dead.getLsbD entry.1) ↔
        (x, e) ∈ pending ∧ x ≠ register ∧ dead.getLsbD x = false := by
    intro x e; simp [List.mem_filter]
  generalize (pending.filter fun entry => entry.1 != register && !dead.getLsbD entry.1) = kept at keep ⊢
  have same : ∀ x, x ≠ register → dead.getLsbD x = false → (∀ e, (x, e) ∉ kept) → old x = new x := by
    intro x hne hx hmem
    refine h.same x ?_ fun e he => hmem e ((keep x e).mpr ⟨he, hne, hx⟩)
    cases hd : dead0.getLsbD x with
    | false => rfl
    | true =>
      rcases hdead x hd with hd | hd
      · rw [hx] at hd; exact absurd hd (by simp)
      · exact absurd (List.mem_singleton.mp hd) hne
  have value : ∀ x e, (x, e) ∈ kept →
      e.value new = some (if x = register then value else old x) := by
    intro x e hmem
    obtain ⟨g1, g2, -⟩ := (keep x e).mp hmem
    rw [ite_eq_right g2]
    exact h.value x e g1
  have small : ∀ x e, (x, e) ∈ kept → x < 16 := fun x e hmem => h.small x e ((keep x e).mp hmem).1
  split
  · rename_i hd
    refine ⟨fun x hx hmem => ?_, value, small⟩
    have hne : x ≠ register := fun he => by rw [he, hd] at hx; exact absurd hx (by simp)
    simp only [hne, ↓reduceIte]
    exact same x hne hx hmem
  · refine ⟨fun x hx hmem => ?_, fun x e hmem => ?_, fun x e hmem => ?_⟩
    · have hne : x ≠ register := fun he => hmem expr (he ▸ .head _)
      simp only [hne, ↓reduceIte]
      exact same x hne hx fun e he => hmem e (.tail _ he)
    · rcases List.mem_cons.mp hmem with he | hmem
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        simpa using hv
      · exact value x e hmem
    · rcases List.mem_cons.mp hmem with he | hmem
      · rw [(Prod.mk.inj he).1]; exact hr
      · exact small x e hmem

theorem exprOf_writes {operand : Nat → Option (Expr width)} {instruction : HolInst width}
    {register : Nat} {expr : Expr width} (h : exprOf operand instruction = some (register, expr))
    (bytes : List (BitVec 8)) (len : Nat) :
    lineWrites (.asm (.asmi (.inst instruction)) bytes len) = some [register] := by
  unfold exprOf at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
       obtain ⟨_, _, rfl, _⟩ := h
       rfl)

/-- What is dead before an instruction is dead after it or written by it. -/
theorem instDead_sub {instruction : HolInst width} {bytes : List (BitVec 8)} {len : Nat}
    {written : List Nat} (hw : lineWrites (.asm (.asmi (.inst instruction)) bytes len) = some written)
    {x : Nat} (h : (instDead instruction dead).getLsbD x = true) :
    dead.getLsbD x = true ∨ x ∈ written := by
  have readOperand : ∀ {d : Dead} {operand : HolRegImm width},
      (d.readOperand operand).getLsbD x = true → d.getLsbD x = true := by
    intro d operand h
    cases operand with
    | reg => simp only [Dead.readOperand, Dead.read, BitVec.getLsbD_and, Bool.and_eq_true] at h; exact h.1
    | imm => exact h
  have read : ∀ {d : Dead} {register : Nat}, (d.read register).getLsbD x = true →
      d.getLsbD x = true := by
    intro d register h
    simp only [Dead.read, BitVec.getLsbD_and, Bool.and_eq_true] at h; exact h.1
  have write : ∀ {d : Dead} {register : Nat}, (d.write register).getLsbD x = true →
      d.getLsbD x = true ∨ x = register := by
    intro d register h
    simp only [Dead.write, BitVec.getLsbD_or, BitVec.getLsbD_twoPow, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.imp id fun h => h.2.symm
  cases instruction with
  | skip => exact .inl h
  | const register => obtain rfl := Option.some.inj hw; simpa using write h
  | fp => simp [lineWrites] at hw
  | arith operation =>
    cases operation with
    | binop => obtain rfl := Option.some.inj hw; simpa using write (read (readOperand h))
    | shift => obtain rfl := Option.some.inj hw; simpa using write (read (readOperand h))
    | longMul =>
      obtain rfl := Option.some.inj hw
      rcases write (read (read h)) with h | rfl
      · rcases write h with h | rfl
        · exact .inl h
        · simp
      · simp
    | _ => simp [lineWrites] at hw
  | mem operator register address =>
    rcases address with ⟨base, offset⟩
    obtain rfl := Option.some.inj hw
    cases hl : asmIsLoad operator with
    | true =>
      simp only [instDead, hl, ↓reduceIte] at h
      simpa using write (read h)
    | false =>
      simp only [instDead, hl, Bool.false_eq_true, ↓reduceIte] at h
      exact .inl (read (read h))

/-- An instruction changes only the registers of `lineWrites`. -/
theorem asmInst_writes {instruction : HolInst width} {bytes : List (BitVec 8)} {len : Nat}
    {written : List Nat} (hw : lineWrites (.asm (.asmi (.inst instruction)) bytes len) = some written)
    (s : LabSem.State width C F) {x : Nat} (hx : x ∉ written) :
    (asmInst instruction s).regs x = s.regs x := by
  cases instruction with
  | skip => rfl
  | fp => simp [lineWrites] at hw
  | const register =>
    obtain rfl := Option.some.inj hw
    have hx : x ≠ register := by simpa using hx
    simp [asmInst, updReg, hx]
  | arith operation =>
    cases operation with
    | binop | shift =>
      obtain rfl := Option.some.inj hw
      rename_i register _ _
      have hx : x ≠ register := by simpa using hx
      simp only [asmInst, arithUpd]
      repeat' first
        | rfl
        | (simp [binopUpd, updReg, assertState, hx]; done)
        | split
    | longMul r1 r2 r3 r4 =>
      obtain rfl := Option.some.inj hw
      have hx : x ≠ r1 ∧ x ≠ r2 := by simpa using hx
      simp only [asmInst, arithUpd]
      repeat' first
        | rfl
        | (simp [updReg, assertState, hx.1, hx.2]; done)
        | split
    | _ => simp [lineWrites] at hw
  | mem operator register address =>
    obtain rfl := Option.some.inj hw
    cases operator with
    | load | load8 | load32 | loadU | load16 =>
      have hx : x ≠ register := by simpa [asmIsLoad] using hx
      simp only [asmInst, memOp, memLoad, memLoadByte, memLoad32, memLoadU]
      repeat' first
        | rfl
        | (simp [updReg, assertState, hx]; done)
        | split
    | store | store8 | store32 | store16 =>
      simp only [asmInst, memOp, memStore, memStoreByte, memStore32]
      repeat' first
        | rfl
        | split

end Flapjack.Compiler.Backend.LabAddr
