module

public import Flapjack.Compiler.Backend.LabFuse.Proofs.Places
public import Flapjack.Compiler.Backend.LabFuse.Proofs.Straight

@[expose] public section

/-!
# One step of the same line, when dead registers differ

`step_dead`: if the registers agree except for those that are dead before the line, they agree after
it except for those that are dead there. `Known` is what this needs of the state: each code address
in it is one for which `claims.named` holds, and the FFI registers are not in `claims.foreign`.
-/

namespace Flapjack.Compiler.Backend.LabFuse

open Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Backend.LabSem
open Flapjack.Compiler.Backend.LabProps
open Flapjack.Compiler.Encoders.Asm Flapjack.Basis.Pure.MlString Flapjack

variable {width : Nat} [NeZero width] {C F : Type}

/-- None of the registers that an FFI call reads is in the set. -/
def NotRead (foreign : Dead) (s : LabSem.State width C F) : Prop :=
  ∀ r ∈ [s.ptrReg, s.lenReg, s.ptr2Reg, s.len2Reg, s.linkReg], foreign.getLsbD r = false

structure Known (claims : Claims) (s : LabSem.State width C F) : Prop where
  labels : LabelsIn claims.Covers s
  foreign : NotRead claims.foreign s

theorem NotRead.follows {foreign : Dead} {s s' : LabSem.State width C F} (h : NotRead foreign s)
    (hn : SameNames s s') : NotRead foreign s' := by
  unfold NotRead
  rw [hn.ptr, hn.len, hn.ptr2, hn.len2, hn.link]
  exact h

theorem Known.follows {claims : Claims} {s s' : LabSem.State width C F} (h : Known claims s)
    (hmade : LabelsMade claims.Covers s.code) (hs : Follows s s') : Known claims s' :=
  ⟨hs.labels _ hmade h.labels, h.foreign.follows hs.names⟩

theorem step_dead {R : MachineResult × HolFfiState F → MachineResult × HolFfiState F → Prop}
    (hR : ∀ a, R a a) {claims : Claims} (t : LabSem.State width C F) (new : Nat → WordLocW width)
    (code' : LabProgHOL width) (compile : C → LabProgHOL width → Option (List (BitVec 8) × C))
    (oracle : Nat → C × LabProgHOL width) (hclock : t.clock ≠ 0) {line : CodeLine width}
    (h1 : asmFetchAux t.pc t.code = some line) (h2 : asmFetchAux t.pc code' = some line)
    (hl : isLabelHOL line = false) (hno : noInstall t.code)
    (hloc : ∀ a b, locToPc a b code' = locToPc a b t.code)
    (hret : getLabAfter (resultWidth := width) t.pc code' = getLabAfter t.pc t.code)
    (hknown : Known claims t) {dead : Dead} (hs : SameBut (lineDead claims line dead) t.regs new)
    (after : ∀ (t' : LabSem.State width C F) (new' : Nat → WordLocW width), Follows t t' →
      t'.pc = t.pc + 1 → (∀ written, lineWrites line = some written →
        ∀ x ∉ written, t'.regs x = t.regs x ∧ new' x = new x) → SameBut dead t'.regs new' →
      ∃ extra, R (outcome (evaluate { t' with clock := t.clock + extra - 1 }))
        (outcome (evaluate (other code' compile oracle (t.clock - 1) (withRegs new' t')))))
    (jump : ∀ (t' : LabSem.State width C F) (new' : Nat → WordLocW width) (a b : Nat),
      Follows t t' → locToPc a b t.code = some t'.pc →
      SameBut (claims (.lab a b)) t'.regs new' →
      ∃ extra, R (outcome (evaluate { t' with clock := t.clock + extra - 1 }))
        (outcome (evaluate (other code' compile oracle (t.clock - 1) (withRegs new' t'))))) :
    ∃ extra, R (outcome (evaluate { t with clock := t.clock + extra }))
      (outcome (evaluate (other code' compile oracle t.clock (withRegs new t)))) := by
  have hpos : ∀ extra, { t with clock := t.clock + extra }.clock ≠ 0 :=
    fun extra => by simp only [ne_eq]; omega
  have same : ∀ {pc}, Follows t (updPc pc (decClock t)) :=
    .same rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
  have hinc : Follows t (incPc (decClock t)) := .same rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
  -- a line before which every register is read
  have easy : lineDead claims line dead = 0 → lineWrites line = none →
      ∃ extra, R (outcome (evaluate { t with clock := t.clock + extra }))
        (outcome (evaluate (other code' compile oracle t.clock (withRegs new t)))) := fun h0 hw => by
    have heq : t.regs = new := (h0 ▸ hs).eq
    rw [← heq]
    refine step_related hR t code' compile oracle hclock h1 h2
      (fun w bytes len h => hno t.pc w bytes len (by rw [h1, h])) hloc hret ?_
    intro t' hstep hp
    rcases hp with hp | ⟨a, b, hp⟩
    · exact after t' t'.regs hstep hp (fun _ h => by simp [hw] at h) (SameBut.refl _ _)
    · exact jump t' t'.regs a b hstep hp (SameBut.refl _ _)
  -- a jump to a label
  have jumpLab : ∀ target : Lab, SameBut (claims target) t.regs new →
      ∃ extra, R (outcome (jumpTo target { t with clock := t.clock + extra }))
        (outcome (jumpTo target (other code' compile oracle t.clock (withRegs new t)))) := by
    rintro ⟨a, b⟩ hs
    have g1 : ∀ c, getPcValue (.lab a b) { t with clock := c } = locToPc a b t.code := fun _ => rfl
    have g2 : getPcValue (.lab a b) (other code' compile oracle t.clock (withRegs new t)) =
        locToPc a b t.code := hloc a b
    simp only [jumpTo, g1, g2]
    cases hpc : locToPc a b t.code with
    | none => exact ⟨0, hR _⟩
    | some pc => exact jump (updPc pc (decClock t)) new a b same hpc hs
  -- an instruction without a jump
  have straight : ∀ {f : LabSem.State width C F → LabSem.State width C F}, Straight f line →
      ((f t).failed = false → Follows t { f t with pc := t.pc + 1, clock := t.clock - 1 }) →
      (∀ written, lineWrites line = some written →
        ∀ s : LabSem.State width C F, ∀ x ∉ written, (f s).regs x = s.regs x) →
      (f (withRegs new t)).failed = (f t).failed → ((f t).failed = false → ∃ new',
        f (withRegs new t) = withRegs new' (f t) ∧ SameBut dead (f t).regs new') →
      ∃ extra, R (outcome (evaluate { t with clock := t.clock + extra }))
        (outcome (evaluate (other code' compile oracle t.clock (withRegs new t)))) := by
    intro f hf hfollows hwrites hfail hres
    refine hf.step (R := R) hf t new code' compile oracle hclock h1 h2 (fun hf1 => ?_) (fun hf0 => ?_)
    · have g := hf.run (other code' compile oracle t.clock (withRegs new t)) hclock h2
      rw [hf.other] at g
      have hf2 : (other code' compile oracle t.clock (f (withRegs new t))).failed = true :=
        hfail.trans hf1
      rw [g, hf2]
      exact hR _
    · obtain ⟨new', he, hs'⟩ := hres hf0
      obtain ⟨extra, h⟩ := after { f t with pc := t.pc + 1, clock := t.clock - 1 } new' (hfollows hf0)
        rfl (fun written hw x hx => ⟨hwrites written hw t x hx, by
          have h3 := hwrites written hw (withRegs new t) x hx
          rw [he] at h3
          exact h3⟩) hs'
      exact ⟨new', he, extra, h⟩
  cases line with
  | label => simp [isLabelHOL] at hl
  | asm instruction bytes len =>
    cases instruction with
    | cbw => exact easy rfl rfl
    | shareMem => exact easy rfl rfl
    | asmi instruction =>
      cases instruction with
      | inst instruction =>
        obtain ⟨hfail, hres⟩ := asmInst_dead instruction dead t new hs
        exact straight (straight_inst instruction bytes len) (Follows.inst instruction t _)
          (fun written hw s x hx => asmInst_writes hw s hx) hfail hres
      | ext instruction =>
        cases instruction with
        | storeImm => exact easy rfl rfl
        | address operation address =>
          obtain ⟨hfail, hres⟩ := asmAddress_dead operation address dead t new hs
          exact straight (straight_ext _ bytes len) (Follows.ext _ t _)
            (fun written hw => by simp [lineWrites] at hw) hfail hres
      | jumpReg register =>
        obtain ⟨hs, hreg⟩ := SameBut.read hs
        have g1 := fun extra => evaluate_jumpReg { t with clock := t.clock + extra } register bytes len
          (hpos extra) h1
        have g2 := evaluate_jumpReg (other code' compile oracle t.clock (withRegs new t)) register
          bytes len hclock h2
        have hreg : (other code' compile oracle t.clock (withRegs new t)).regs register =
          t.regs register := hreg.symm
        rw [hreg] at g2
        rw [g2]
        simp only [g1]
        cases hv : t.regs register with
        | word => exact ⟨0, hR _⟩
        | loc a b => exact jumpLab (.lab a b) (hs.mono (hknown.labels.regs register a b hv))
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
      exact jumpLab target hs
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
      show ∃ extra, R (outcome (evaluate (other t.code t.compile t.compileOracle (t.clock + extra) t))) _
      simp only [g1]
      cases wordSemWordCmp comparison (t.regs register) (regImm operand t) with
      | none => exact ⟨0, hR _⟩
      | some taken =>
        cases taken with
        | false =>
          exact after (incPc (decClock t)) new hinc rfl (fun _ _ _ _ => ⟨rfl, rfl⟩) hs2.and_left
        | true => exact jumpLab target hs2.and_right
    | locValue register target =>
      rcases target with ⟨a, b⟩
      have g1 := fun extra => evaluate_locValue { t with clock := t.clock + extra }
        register a b w bytes len (hpos extra) h1
      have g2 := evaluate_locValue (other code' compile oracle t.clock (withRegs new t))
        register a b w bytes len hclock h2
      have hloc' : locToPc a b (other code' compile oracle t.clock (withRegs new t)).code =
        locToPc a b t.code := hloc a b
      rw [hloc'] at g2
      rw [g2]
      simp only [g1]
      cases locToPc a b t.code with
      | none => exact ⟨0, hR _⟩
      | some =>
        refine after (incPc (decClock (updReg register (labToLoc (.lab a b)) t)))
          (fun x => if x = register then labToLoc (.lab a b) else new x) (.locValue h1) rfl
          (fun written hw x hx => ?_) (SameBut.write hs _)
        obtain rfl := Option.some.inj hw
        have hx : x ≠ register := by simpa using hx
        simp [incPc, decClock, updReg, hx]
    | halt =>
      have hptr : (other code' compile oracle t.clock (withRegs new t)).regs t.ptrReg =
          t.regs t.ptrReg := (hs _ (hknown.foreign _ (by simp))).symm
      have g1 := evaluate_halt { t with clock := t.clock + 0 } w bytes len (hpos 0) h1
      have g2 := evaluate_halt (other code' compile oracle t.clock (withRegs new t)) w bytes len
        hclock h2
      refine ⟨0, ?_⟩
      rw [g1, g2]
      have hptr' : (other code' compile oracle t.clock (withRegs new t)).regs
          (other code' compile oracle t.clock (withRegs new t)).ptrReg = t.regs t.ptrReg := hptr
      rw [hptr']
      cases t.regs t.ptrReg with
      | loc => exact hR _
      | word value => dsimp only; split <;> exact hR _
    | callFFI function =>
      have hread : ∀ r ∈ [t.ptrReg, t.lenReg, t.ptr2Reg, t.len2Reg, t.linkReg], new r = t.regs r :=
        fun r hr => (SameBut.and_right hs r (hknown.foreign r hr)).symm
      have hs := SameBut.and_left hs
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hread
      obtain ⟨e1, e2, e3, e4, e5⟩ := hread
      conv => enter [1, extra, 2]; rw [evaluate]
      conv => enter [1, extra, 1]; rw [evaluate]
      simp only [asmFetch, other, withRegs, Nat.add_eq_zero_iff, hclock, h1, h2, false_and, ↓reduceIte,
        hloc, e1, e2, e3, e4, e5]
      cases t.regs t.lenReg with
      | loc => exact ⟨0, hR _⟩
      | word length =>
      cases t.regs t.ptrReg with
      | loc => exact ⟨0, hR _⟩
      | word start =>
      cases t.regs t.len2Reg with
      | loc => exact ⟨0, hR _⟩
      | word length2 =>
      cases t.regs t.ptr2Reg with
      | loc => exact ⟨0, hR _⟩
      | word start2 =>
      cases hlink : t.regs t.linkReg with
      | word => exact ⟨0, hR _⟩
      | loc a b =>
      simp only
      cases readBytearrayWordHOL start length.toNat
          (memLoadByteAuxExact t.memory t.memDomain t.be) with
      | none => exact ⟨0, hR _⟩
      | some configuration =>
      cases readBytearrayWordHOL start2 length2.toNat
          (memLoadByteAuxExact t.memory t.memDomain t.be) with
      | none => exact ⟨0, hR _⟩
      | some bytes =>
      cases hpc : locToPc a b t.code with
      | none => exact ⟨0, hR _⟩
      | some pc =>
      simp only
      cases callFFIHOL t.ffi (.extCall function) configuration bytes with
      | final => exact ⟨0, hR _⟩
      | ret ffi returned =>
        refine jump { t with
          memory := writeBytearrayExact start2 returned t.memory t.memDomain t.be
          ffi := ffi
          ioRegs := holShiftSeq 1 t.ioRegs
          ioFpRegs := holShiftSeq 1 t.ioFpRegs
          regs := fun r => getRegValue (t.ioRegs 0 (.extCall function) r)
            (t.regs r) WordLocW.word
          fpRegs := fun r => t.ioFpRegs 0 r
          pc := pc
          clock := t.clock - 1 }
          (fun r => getRegValue (t.ioRegs 0 (.extCall function) r) (new r) WordLocW.word)
          a b (.ffi _ _ _ _ _ _ _ _ _) hpc fun x hx => ?_
        have hx' := hs.mono (hknown.labels.regs _ a b hlink) x hx
        simp only [hx']
    | _ => exact easy rfl rfl

end Flapjack.Compiler.Backend.LabFuse
