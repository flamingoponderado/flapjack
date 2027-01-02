module

public import Flapjack.Compiler.Backend.LabAddr.Proofs.Pending
public import Flapjack.Compiler.Backend.LabFuse.Proofs.Step

@[expose] public section

/-!
# The code after the pass does what the code did

`fold_simulation`: the old code fails, or both have the same result and the same FFI state. The old
code can fail where the new one goes on: an address that is computed from a code label and is
not used.
-/

namespace Flapjack.Compiler.Backend.LabAddr

open Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Backend.LabSem
open Flapjack.Compiler.Backend.LabFuse Flapjack.Compiler.Backend.LabProps
open Flapjack.Compiler.Encoders.Asm Flapjack.Basis.Pure.MlString Flapjack

variable {width : Nat} [NeZero width] {C F : Type}

/-- The first run fails, or both have the same outcome. -/
def FailsOr (old new : MachineResult × HolFfiState F) : Prop := old.1 = .error ∨ old = new

theorem FailsOr.refl (a : MachineResult × HolFfiState F) : FailsOr a a := .inr rfl

/-- A line that stays: what its instruction needs, and what holds after it. -/
theorem stays {claims : Claims} {pending rest : Pending width} {line : CodeLine width} {dead : Dead}
    {old new : Nat → WordLocW width} (h : Agree pending (lineDead claims line dead) old new)
    (hk : (pending = [] ∧ rest = []) ∨ keepLine claims pending line dead = some rest) :
    SameBut (lineDead claims line (dead ||| rest.mask)) old new ∧
      ∀ old' new', (∀ written, lineWrites line = some written →
          ∀ x ∉ written, old' x = old x ∧ new' x = new x) →
        SameBut (dead ||| rest.mask) old' new' → Agree rest dead old' new' := by
  rcases hk with ⟨rfl, rfl⟩ | hk
  · have h0 : dead ||| Pending.mask ([] : Pending width) = dead := by simp [Pending.mask]
    rw [h0]
    exact ⟨h.sameBut, fun _ _ _ hs => hs.agree⟩
  · simp only [keepLine, Option.bind_eq_bind, Option.bind_eq_some_iff] at hk
    obtain ⟨written, hw, rest', ha, hk⟩ := hk
    split at hk
    · rename_i hmask
      obtain rfl := Option.some.inj hk
      obtain ⟨h1, h2⟩ := advance_mem ha
      refine ⟨fun x hx => ?_, fun old' new' hsame hs => ?_⟩
      · have hbit : x < 16 → pending.mask.getLsbD x = false ∧
            (lineDead claims line dead).getLsbD x = false := by
          intro hlt
          have hbit := congrArg (BitVec.getLsbD · x) hmask
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hx, Bool.not_false,
            Bool.and_true, hlt, decide_true] at hbit
          exact Bool.or_eq_false_iff.mp (hbit.trans (by simp))
        refine h.same x ?_ fun expr hmem => ?_
        · by_cases hlt : x < 16
          · exact (hbit hlt).2
          · exact BitVec.getLsbD_of_ge _ _ (by omega)
        · have hlt := h.small x expr hmem
          rw [mem_mask hmem hlt] at hbit
          exact absurd (hbit hlt).1 (by simp)
      · refine ⟨fun x hx hmem => hs x ?_, fun x expr hmem => ?_, fun x expr hmem =>
          h.small x expr (h1 x expr hmem).1⟩
        · cases hm : rest'.mask.getLsbD x with
          | false => simp [hx, hm]
          | true =>
            obtain ⟨expr, he⟩ := mask_mem hm
            exact absurd he (hmem expr)
        · obtain ⟨g1, g2, g3⟩ := h1 x expr hmem
          rw [(hsame written hw x g2).1, ← h.value x expr g1]
          refine Expr.value_congr fun register hu => (hsame written hw register fun hr => ?_).2
          rw [g3 register hr] at hu
          exact absurd hu (by simp)
    · simp at hk

theorem mem_address {operator : HolMemop} {register : Nat} {address : HolAddr width}
    {s : LabSem.State width C F} (hf : (asmInst (.mem operator register address) s).failed = false) :
    ∃ word, addrValue address s = some word := by
  cases h : addrValue address s with
  | some word => exact ⟨word, rfl⟩
  | none =>
    cases operator <;>
      simp [asmInst, memOp, memLoad, memLoadByte, memLoad32, memLoadU, memStore, memStoreByte,
        memStore32, h, assertState] at hf

theorem fold_simulation {config : AsmConfigExact width} {claims : Claims}
    {code code' : LabProgHOL width} (hno : noInstall code) (hto : CodeTo config claims code code')
    (hfound : ∀ a b, Found config claims code code' a b) (hmade : LabelsMade claims.Covers code)
    (compile : C → LabProgHOL width → Option (List (BitVec 8) × C))
    (oracle : Nat → C × LabProgHOL width) (n : Nat) :
    ∀ (t : LabSem.State width C F) (new : Nat → WordLocW width) (pending : Pending width) (dead : Dead),
      t.clock = n → t.code = code → Known claims t → At config claims code code' t.pc pending dead →
      Agree pending dead t.regs new →
      ∃ extra, FailsOr (outcome (evaluate { t with clock := t.clock + extra }))
        (outcome (evaluate (other code' compile oracle t.clock (withRegs new t)))) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro t new pending dead hn hcode hknown hat hagree
  subst hn
  by_cases hclock : t.clock = 0
  · refine ⟨0, .inr ?_⟩
    have h1 := evaluate_clock_zero { t with clock := t.clock + 0 } hclock
    have h2 := evaluate_clock_zero (other code' compile oracle t.clock (withRegs new t)) hclock
    rw [h1, h2]
    rfl
  have hloc : ∀ a b, locToPc a b code' = locToPc a b t.code := fun a b => by
    rw [hcode]; exact (hfound a b).1
  have hpos : ∀ extra, { t with clock := t.clock + extra }.clock ≠ 0 :=
    fun extra => by simp only [ne_eq]; omega
  -- one step of both
  have next : ∀ (t' : LabSem.State width C F) (new' : Nat → WordLocW width) (rest : Pending width)
      (dead' : Dead), Follows t t' →
      At config claims code code' t'.pc rest dead' → Agree rest dead' t'.regs new' →
      ∃ extra, FailsOr (outcome (evaluate { t' with clock := t.clock + extra - 1 }))
        (outcome (evaluate (other code' compile oracle (t.clock - 1) (withRegs new' t')))) := by
    intro t' new' rest dead' hstep hp ha
    have hk := hstep.clock
    obtain ⟨extra, h⟩ := ih (t.clock - 1) (by omega) t' new' rest dead' hk (hstep.code.trans hcode)
      (hknown.follows (hcode ▸ hmade) hstep) hp ha
    refine ⟨extra, ?_⟩
    have hk' : t.clock + extra - 1 = t'.clock + extra := by omega
    rw [hk', ← hk]
    exact h
  have hview := hat.view (Same := fun pending dead => Agree pending dead t.regs new) hagree
    fun h0 dead' => h0.sameBut.eq ▸ (SameBut.refl _ _).agree
  rcases hview with ⟨h1, h2⟩ | ⟨postpone, line, line', pending, rest, dead, hl, h1, h2, hstep, ha, hp1⟩
  · -- no instruction
    rw [← hcode] at h1
    exact ⟨0, .inl (by rw [evaluate_none { t with clock := t.clock + 0 } (hpos 0) h1]; rfl)⟩
  rw [← hcode] at h1
  have hcases := stepLine_cases hstep
  -- an instruction without a jump in both
  have straight : ∀ {f g : LabSem.State width C F → LabSem.State width C F}, Straight f line →
      Straight g line' →
      ((f t).failed = false → Follows t { f t with pc := t.pc + 1, clock := t.clock - 1 }) →
      ((f t).failed = false → ∃ new', g (withRegs new t) = withRegs new' (f t) ∧
        Agree rest dead (f t).regs new') →
      ∃ extra, FailsOr (outcome (evaluate { t with clock := t.clock + extra }))
        (outcome (evaluate (other code' compile oracle t.clock (withRegs new t)))) := by
    intro f g hf hg hfollows hres
    refine hf.step hg t new code' compile oracle hclock h1 h2 (fun _ => .inl rfl) fun hf0 => ?_
    obtain ⟨new', he, ha'⟩ := hres hf0
    obtain ⟨extra, h⟩ := next { f t with pc := t.pc + 1, clock := t.clock - 1 } new' rest dead
      (hfollows hf0) hp1 ha'
    exact ⟨new', he, extra, h⟩
  have hstays : ((pending = [] ∧ rest = []) ∨ keepLine claims pending line dead = some rest) →
      line' = line → ∃ extra, FailsOr (outcome (evaluate { t with clock := t.clock + extra }))
        (outcome (evaluate (other code' compile oracle t.clock (withRegs new t)))) := by
    rintro hk rfl
    obtain ⟨hs, hafter⟩ := stays ha hk
    refine step_dead FailsOr.refl t new code' compile oracle hclock h1 h2 hl (hcode ▸ hno) hloc
      (by rw [hcode]; exact getLabAfter_to hto t.pc) hknown hs ?_ ?_
    · intro t' new' hstep hpc hw hs'
      exact next t' new' rest dead hstep (hpc ▸ hp1) (hafter _ _ hw hs')
    · intro t' new' a b hstep hpc hs'
      obtain ⟨dead', hp, hd⟩ := (hfound a b).2 t'.pc (hcode ▸ hpc)
      exact next t' new' [] dead' hstep hp (hs'.mono hd).agree
  rcases hcases with ⟨hp, hr, he⟩ | ⟨hk, he⟩ | ⟨instruction, bytes, len, rfl, hcases⟩
  · exact hstays (.inl ⟨hp, hr⟩) he
  · exact hstays (.inr hk) he
  have ho : ∀ x e, pending.operand (instDead instruction dead) x = some e →
      e.value new = some (t.regs x) := fun x e he => operand_value ha he
  rcases hcases with ⟨register, expr, hreg, rfl, he, rfl⟩ |
    ⟨operator, register, source, base, offset, expr, rfl, he, hline, hkind⟩ |
    ⟨register, expr, he, hline, hadv⟩
  · -- a computation is postponed
    refine straight (straight_inst _ _ _) (straight_inst .skip [] 0) (Follows.inst _ t _) fun hf => ?_
    obtain ⟨value, hinst, hv⟩ := exprOf_value he t ho hf
    rw [hinst]
    exact ⟨new, rfl, ha.postpone hreg (fun x hx => instDead_sub (exprOf_writes he bytes len) hx) hv⟩
  · -- a load or store with another address
    have hold := straight_inst (C := C) (F := F) (.mem operator register (.addr base offset)) bytes len
    by_cases hf : (asmInst (.mem operator register (.addr base offset)) t).failed = true
    · -- the old code fails
      refine ⟨0, .inl ?_⟩
      rw [hold.run { t with clock := t.clock + 0 } (hpos 0) h1]
      have hf' : (asmInst (.mem operator register (.addr base offset))
          { t with clock := t.clock + 0 }).failed = true := hf
      rw [hf']
      rfl
    have hf : (asmInst (.mem operator register (.addr base offset)) t).failed = false := by
      simpa using hf
    obtain ⟨word, haddr⟩ := mem_address hf
    have hbase : ∃ b, t.regs base = .word b ∧ b + offset = word := by
      simp only [addrValue] at haddr
      split at haddr
      · rename_i b hb; exact ⟨b, hb, Option.some.inj haddr⟩
      · simp at haddr
    obtain ⟨b, hb, rfl⟩ := hbase
    have hv := Address.plus_value (Expr.toAddress_value ((ho _ _ he).trans (congrArg some hb))) offset
    obtain ⟨f, hf', base', value, hrun, haddr'⟩ := memLine_runs hline (withRegs new t) hv
    refine straight hold hf' (Follows.inst _ t _) fun _ => ?_
    have hsame := mem_same (operator := operator) (register := register) (source := source) t new
      (haddr'.trans haddr.symm)
      (fun hl => by
        rcases hkind with ⟨-, h, -⟩ | ⟨h, -⟩
        · exact h
        · rw [h] at hl; exact absurd hl (by simp))
      (fun hl => by
        rcases hkind with ⟨h, -⟩ | ⟨-, -, h⟩
        · rw [h] at hl; exact absurd hl (by simp)
        · exact Option.some.inj (ho _ _ h)) hf
    rcases hsame with ⟨hl, loaded, e1, e2⟩ | ⟨hl, e1, e2⟩
    · rcases hkind with ⟨-, -, hadv⟩ | ⟨h, -⟩
      · rw [hrun, e1, e2]
        refine ⟨fun x => if x = register then loaded else new x, rfl, ?_⟩
        refine ha.advance hadv (fun x hx => instDead_sub (bytes := bytes) (len := len)
          (by simp only [lineWrites, hl, ↓reduceIte]) hx) ?_ ?_ ?_
        · intro x hx; simp [updReg, List.mem_singleton.mp hx]
        · intro x hx; simp [updReg, show x ≠ register by simpa using hx]
        · intro x hx; simp [show x ≠ register by simpa using hx]
      · rw [hl] at h; exact absurd h (by simp)
    · rcases hkind with ⟨h, -⟩ | ⟨-, hadv, -⟩
      · rw [hl] at h; exact absurd h (by simp)
      · rw [hrun, e2, e1]
        refine ⟨new, rfl, ?_⟩
        exact ha.advance hadv (fun x hx => instDead_sub (bytes := bytes) (len := len)
          (by simp only [lineWrites, hl, Bool.false_eq_true, ↓reduceIte]) hx) (by simp)
          (fun _ _ => rfl) (fun _ _ => rfl)
  · -- a computation with an expression
    by_cases hf : (asmInst instruction t).failed = true
    · refine ⟨0, .inl ?_⟩
      have hold := straight_inst (C := C) (F := F) instruction bytes len
      have hk := hold.other t.code t.compile t.compileOracle (t.clock + 0) t
      have hrun := hold.run (other t.code t.compile t.compileOracle (t.clock + 0) t) (hpos 0) h1
      rw [hk] at hrun
      have hf' : (other t.code t.compile t.compileOracle (t.clock + 0) (asmInst instruction t)).failed =
          true := hf
      rw [hf'] at hrun
      exact congrArg (fun r => (outcome r).1) hrun
    have hf : (asmInst instruction t).failed = false := by simpa using hf
    obtain ⟨value, hinst, hv⟩ := exprOf_value he t ho hf
    obtain ⟨g, hg, hrun⟩ := exprLine_runs hline (withRegs new t) hv
    refine straight (straight_inst _ _ _) hg (Follows.inst _ t _) fun _ => ?_
    rw [hrun, hinst]
    refine ⟨fun x => if x = register then value else new x, rfl, ?_⟩
    refine ha.advance hadv (fun x hx => instDead_sub (exprOf_writes he bytes len) hx) ?_ ?_ ?_
    · intro x hx; simp [updReg, List.mem_singleton.mp hx]
    · intro x hx; simp [updReg, show x ≠ register by simpa using hx]
    · intro x hx; simp [show x ≠ register by simpa using hx]

end Flapjack.Compiler.Backend.LabAddr
