module

public import Flapjack.Compiler.Backend.LabAddr.Proofs.Pending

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
theorem stays {claims : Lab → Dead} {pending rest : Pending width} {line : CodeLine width} {dead : Dead}
    {old new : Nat → WordLocW width} (h : Agree pending (lineDead claims line dead) old new)
    (hk : (pending = [] ∧ rest = []) ∨ keepLine claims pending line dead = some rest) :
    SameBut (lineDead claims line (dead ||| rest.mask)) old new ∧
      (lineWrites line = none → rest = []) ∧
      ∀ old' new', (∀ written, lineWrites line = some written →
          ∀ x ∉ written, old' x = old x ∧ new' x = new x) →
        SameBut (dead ||| rest.mask) old' new' → Agree rest dead old' new' := by
  rcases hk with ⟨rfl, rfl⟩ | hk
  · have h0 : dead ||| Pending.mask ([] : Pending width) = dead := by simp [Pending.mask]
    rw [h0]
    exact ⟨h.sameBut, fun _ => rfl, fun _ _ _ hs => hs.agree⟩
  · simp only [keepLine, Option.bind_eq_bind, Option.bind_eq_some_iff] at hk
    obtain ⟨written, hw, rest', ha, hk⟩ := hk
    split at hk
    · rename_i hmask
      obtain rfl := Option.some.inj hk
      obtain ⟨h1, h2⟩ := advance_mem ha
      refine ⟨fun x hx => ?_, fun hn => by simp [hn] at hw, fun old' new' hsame hs => ?_⟩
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

theorem fold_simulation {config : AsmConfigExact width} {claims : Lab → Dead}
    {code code' : LabProgHOL width} (hno : noInstall code) (hto : CodeTo config claims code code')
    (hfound : ∀ a b, Found config claims code code' a b)
    (compile : C → LabProgHOL width → Option (List (BitVec 8) × C))
    (oracle : Nat → C × LabProgHOL width) (n : Nat) :
    ∀ (t : LabSem.State width C F) (new : Nat → WordLocW width) (pending : Pending width) (dead : Dead),
      t.clock = n → t.code = code → At config claims code code' t.pc pending dead →
      Agree pending dead t.regs new →
      ∃ extra, FailsOr (outcome (evaluate { t with clock := t.clock + extra }))
        (outcome (evaluate (other code' compile oracle t.clock (withRegs new t)))) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro t new pending dead hn hcode hat hagree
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
      (dead' : Dead), t'.code = t.code → t'.clock = t.clock - 1 →
      At config claims code code' t'.pc rest dead' → Agree rest dead' t'.regs new' →
      ∃ extra, FailsOr (outcome (evaluate { t' with clock := t.clock + extra - 1 }))
        (outcome (evaluate (other code' compile oracle (t.clock - 1) (withRegs new' t')))) := by
    intro t' new' rest dead' hc hk hp ha
    obtain ⟨extra, h⟩ := ih (t.clock - 1) (by omega) t' new' rest dead' hk (hc.trans hcode) hp ha
    refine ⟨extra, ?_⟩
    have hk' : t.clock + extra - 1 = t'.clock + extra := by omega
    rw [hk', ← hk]
    exact h
  -- a jump, if the registers agree that are not dead at the target
  have jump : ∀ target : Lab, SameBut (claims target) t.regs new →
      ∃ extra, FailsOr (outcome (jumpTo target { t with clock := t.clock + extra }))
        (outcome (jumpTo target (other code' compile oracle t.clock (withRegs new t)))) := by
    rintro ⟨a, b⟩ hs
    have h1 : ∀ c, getPcValue (.lab a b) { t with clock := c } = locToPc a b t.code := fun _ => rfl
    have h2 : getPcValue (.lab a b) (other code' compile oracle t.clock (withRegs new t)) =
        locToPc a b t.code := hloc a b
    simp only [jumpTo, h1, h2]
    cases hpc : locToPc a b t.code with
    | none => exact ⟨0, .inl rfl⟩
    | some pc =>
      obtain ⟨dead', hp, hd⟩ := (hfound a b).2 pc (hcode ▸ hpc)
      exact next (updPc pc (decClock t)) new [] dead' rfl rfl hp (hs.mono hd).agree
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
      Straight g line' → ((f t).failed = false → ∃ new', g (withRegs new t) = withRegs new' (f t) ∧
        Agree rest dead (f t).regs new') →
      ∃ extra, FailsOr (outcome (evaluate { t with clock := t.clock + extra }))
        (outcome (evaluate (other code' compile oracle t.clock (withRegs new t)))) := by
    intro f g hf hg hres
    refine hf.step hg t new code' compile oracle hclock h1 h2 (fun _ => .inl rfl) fun hf0 => ?_
    obtain ⟨new', he, ha'⟩ := hres hf0
    obtain ⟨k1, -⟩ := hf.keeps t
    obtain ⟨extra, h⟩ := next { f t with pc := t.pc + 1, clock := t.clock - 1 } new' rest dead k1 rfl
      hp1 ha'
    exact ⟨new', he, extra, h⟩
  have hstays : ((pending = [] ∧ rest = []) ∨ keepLine claims pending line dead = some rest) →
      line' = line → ∃ extra, FailsOr (outcome (evaluate { t with clock := t.clock + extra }))
        (outcome (evaluate (other code' compile oracle t.clock (withRegs new t)))) := by
    rintro hk rfl
    obtain ⟨hs, hnone, hafter⟩ := stays ha hk
    have easy : lineDead claims line' (dead ||| rest.mask) = 0 → lineWrites line' = none →
        ∃ extra, FailsOr (outcome (evaluate { t with clock := t.clock + extra }))
          (outcome (evaluate (other code' compile oracle t.clock (withRegs new t)))) := by
      intro h0 hw
      obtain rfl := hnone hw
      have heq : t.regs = new := (h0 ▸ hs).eq
      rw [← heq]
      refine step_related FailsOr.refl t code' compile oracle hclock h1 h2
        (fun w bytes len h => hno t.pc w bytes len (by rw [← hcode, h1, h])) hloc
        (by rw [hcode]; exact getLabAfter_to hto t.pc) ?_
      intro t' hc hk' hp
      rcases hp with hp | ⟨a, b, hp⟩
      · exact next t' t'.regs [] dead hc hk' (hp ▸ hp1) (SameBut.refl _ _).agree
      · obtain ⟨dead', hp', -⟩ := (hfound a b).2 t'.pc (hcode ▸ hp)
        exact next t' t'.regs [] dead' hc hk' hp' (SameBut.refl _ _).agree
    cases line' with
    | label => simp [isLabelHOL] at hl
    | asm instruction bytes len =>
      cases instruction with
      | cbw => exact easy rfl rfl
      | shareMem => exact easy rfl rfl
      | asmi instruction =>
        cases instruction with
        | inst instruction =>
          obtain ⟨-, hres⟩ := asmInst_dead instruction (dead ||| rest.mask) t new hs
          refine straight (straight_inst _ _ _) (straight_inst _ _ _) fun hf => ?_
          obtain ⟨new', he, hs'⟩ := hres hf
          refine ⟨new', he, hafter _ _ (fun written hw x hx => ⟨asmInst_writes hw t hx, ?_⟩) hs'⟩
          have h3 := asmInst_writes hw (withRegs new t) hx
          rw [he] at h3
          exact h3
        | ext instruction =>
          cases instruction with
          | storeImm => exact easy rfl rfl
          | address operation address =>
            obtain ⟨-, hres⟩ := asmAddress_dead operation address (dead ||| rest.mask) t new hs
            refine straight (straight_ext _ _ _) (straight_ext _ _ _) fun hf => ?_
            obtain ⟨new', he, hs'⟩ := hres hf
            exact ⟨new', he, hafter _ _ (fun written hw => by simp [lineWrites] at hw) hs'⟩
        | _ => exact easy rfl rfl
    | labAsm instruction w bytes len =>
      cases instruction with
      | jump target =>
        have g1 := fun extra => evaluate_jump { t with clock := t.clock + extra } target w bytes len
          (hpos extra) h1
        have g2 := evaluate_jump (other code' compile oracle t.clock (withRegs new t))
          target w bytes len hclock h2
        rw [g2]
        simp only [g1]
        exact jump target hs
      | jumpCmp comparison register operand target =>
        have g1 := fun extra => evaluate_jumpCmp
          (other t.code t.compile t.compileOracle (t.clock + extra) t)
          comparison register operand target w bytes len (hpos extra) h1
        have g2 := evaluate_jumpCmp (other code' compile oracle t.clock (withRegs new t))
          comparison register operand target w bytes len hclock h2
        have hr : ∀ c f o k (s : LabSem.State width C F),
            regImm operand (other c f o k s) = regImm operand s := by
          intro c f o k s; cases operand <;> rfl
        obtain ⟨hs1, ho⟩ := readOperand_same t hs
        obtain ⟨hs2, hreg⟩ := hs1.read
        have hreg : (other code' compile oracle t.clock (withRegs new t)).regs register =
          t.regs register := hreg.symm
        have hreg' : ∀ extra, (other t.code t.compile t.compileOracle (t.clock + extra) t).regs register =
          t.regs register := fun _ => rfl
        rw [hr, ho, hreg] at g2
        simp only [hr, hreg'] at g1
        rw [g2]
        show ∃ extra, FailsOr
          (outcome (evaluate (other t.code t.compile t.compileOracle (t.clock + extra) t))) _
        simp only [g1]
        cases wordSemWordCmp comparison (t.regs register) (regImm operand t) with
        | none => exact ⟨0, .inl rfl⟩
        | some taken =>
          cases taken with
          | false =>
            exact next (incPc (decClock t)) new rest _ rfl rfl hp1
              (hafter _ _ (fun _ _ _ _ => ⟨rfl, rfl⟩) hs2.and_left)
          | true => exact jump target hs2.and_right
      | locValue register target =>
        rcases target with ⟨a, b⟩
        have g1 := fun extra => evaluate_locValue { t with clock := t.clock + extra }
          register a b w bytes len (hpos extra) h1
        have g2 := evaluate_locValue (other code' compile oracle t.clock (withRegs new t))
          register a b w bytes len hclock h2
        have hl : locToPc a b (other code' compile oracle t.clock (withRegs new t)).code =
          locToPc a b t.code := hloc a b
        rw [hl] at g2
        rw [g2]
        simp only [g1]
        cases locToPc a b t.code with
        | none => exact ⟨0, .inl rfl⟩
        | some =>
          refine next (incPc (decClock (updReg register (labToLoc (.lab a b)) t)))
            (fun x => if x = register then labToLoc (.lab a b) else new x) rest _ rfl rfl hp1
            (hafter _ _ (fun written hw x hx => ?_) (SameBut.write hs _))
          obtain rfl := Option.some.inj hw
          have hx : x ≠ register := by simpa using hx
          simp [incPc, decClock, updReg, hx]
      | _ => exact easy rfl rfl
  rcases hcases with ⟨hp, hr, he⟩ | ⟨hk, he⟩ | ⟨instruction, bytes, len, rfl, hcases⟩
  · exact hstays (.inl ⟨hp, hr⟩) he
  · exact hstays (.inr hk) he
  have ho : ∀ x e, pending.operand (instDead instruction dead) x = some e →
      e.value new = some (t.regs x) := fun x e he => operand_value ha he
  rcases hcases with ⟨register, expr, hreg, rfl, he, rfl⟩ |
    ⟨operator, register, source, base, offset, expr, rfl, he, hline, hkind⟩ |
    ⟨register, expr, he, hline, hadv⟩
  · -- a computation is postponed
    refine straight (straight_inst _ _ _) (straight_inst .skip [] 0) fun hf => ?_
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
    refine straight hold hf' fun _ => ?_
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
    refine straight (straight_inst _ _ _) hg fun _ => ?_
    rw [hrun, hinst]
    refine ⟨fun x => if x = register then value else new x, rfl, ?_⟩
    refine ha.advance hadv (fun x hx => instDead_sub (exprOf_writes he bytes len) hx) ?_ ?_ ?_
    · intro x hx; simp [updReg, List.mem_singleton.mp hx]
    · intro x hx; simp [updReg, show x ≠ register by simpa using hx]
    · intro x hx; simp [show x ≠ register by simpa using hx]

end Flapjack.Compiler.Backend.LabAddr
