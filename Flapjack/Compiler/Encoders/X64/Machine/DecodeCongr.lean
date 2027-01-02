module

public import Flapjack.Compiler.Encoders.X64.Machine.DecodeReads

@[expose] public section

namespace Flapjack.Compiler.Encoders.X64

set_option maxHeartbeats 4000000

theorem parseRM_len_pos (r : Nat → BitVec 8) (off : Nat) (rexB : Bool) (p : ParsedRM)
    (h : parseRM r off rexB = some p) : 1 ≤ p.len := by
  unfold parseRM at h
  dsimp only at h
  split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;> simp

theorem binopReg_len (opcode off : Nat) (r : Nat → BitVec 8) (hi : Nat) (rexW rexB : Bool)
    (i : X64Insn) (len : Nat) (hd : binopReg opcode off r hi rexW rexB = some (i, len)) :
    off + 1 ≤ len := by
  unfold binopReg at hd
  dsimp only at hd
  split at hd
  · rename_i p hp
    have hp1 := parseRM_len_pos r off rexB p hp
    split at hd
    · obtain ⟨-, hl⟩ := hd
      omega
    · simp at hd
  · simp at hd

theorem movImm_len (low : Nat) (r : Nat → BitVec 8) (rexB rexW : Bool)
    (i : X64Insn) (len : Nat) (hd : movImm low r rexB rexW = some (i, len)) :
    1 < len := by
  unfold movImm at hd
  dsimp only at hd
  split at hd <;> (simp at hd) <;> omega

theorem binopReg_congr_upto (opcode off : Nat) (r r' : Nat → BitVec 8) (hi : Nat)
    (rexW rexB : Bool) (i : X64Insn) (len : Nat)
    (hd : binopReg opcode off r hi rexW rexB = some (i, len))
    (h : ∀ j, j < len → r j = r' j) :
    binopReg opcode off r' hi rexW rexB = some (i, len) := by
  unfold binopReg at hd
  dsimp only at hd
  cases hp : parseRM r off rexB with
  | none => simp [hp] at hd
  | some p =>
    have hp1 := parseRM_len_pos r off rexB p hp
    rw [hp] at hd
    dsimp only at hd
    by_cases hmod : p.modBits = 3
    · rw [ite_eq_left hmod] at hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨hi', hlen⟩ := hd
      have hlen' : len = off + p.len := hlen.symm
      have hpm : parseRM r' off rexB = some p :=
        parseRM_congr_upto r r' off rexB p hp (fun j hj => h j (by omega))
      unfold binopReg
      dsimp only
      rw [hpm]
      try simp only []
      rw [ite_eq_left hmod]
      rw [← hi', hlen']
    · rw [ite_eq_right hmod] at hd
      simp at hd

/-- `decodeRex` reads only the bytes below the length it reports. -/
theorem decodeRex_congr_upto (r r' : Nat → BitVec 8) (rexW rexR rexB : Bool)
    (i : X64Insn) (len : Nat)
    (hd : decodeRex r rexW rexR rexB = some (i, len))
    (h : ∀ j, j < len → r j = r' j) :
    decodeRex r' rexW rexR rexB = some (i, len) := by
  unfold decodeRex at hd
  dsimp only at hd
  unfold decodeRex
  dsimp only
  split at hd
  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen6 : len = 6 := hlen.symm
    have h1 : r 1 = r' 1 := h 1 (by omega)
    have himm : imm32 r 2 = imm32 r' 2 := imm32_congr r r' 2 (fun j hj => h j (by omega))
    rw [show (r' 1).toNat = 0x05 from by rw [← h1]; exact hb]
    try simp only []
    rw [← himm, ← hi, hlen]

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen6 : len = 6 := hlen.symm
    have h1 : r 1 = r' 1 := h 1 (by omega)
    have himm : imm32 r 2 = imm32 r' 2 := imm32_congr r r' 2 (fun j hj => h j (by omega))
    rw [show (r' 1).toNat = 0x0D from by rw [← h1]; exact hb]
    try simp only []
    rw [← himm, ← hi, hlen]

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen6 : len = 6 := hlen.symm
    have h1 : r 1 = r' 1 := h 1 (by omega)
    have himm : imm32 r 2 = imm32 r' 2 := imm32_congr r r' 2 (fun j hj => h j (by omega))
    rw [show (r' 1).toNat = 0x15 from by rw [← h1]; exact hb]
    try simp only []
    rw [← himm, ← hi, hlen]

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen6 : len = 6 := hlen.symm
    have h1 : r 1 = r' 1 := h 1 (by omega)
    have himm : imm32 r 2 = imm32 r' 2 := imm32_congr r r' 2 (fun j hj => h j (by omega))
    rw [show (r' 1).toNat = 0x1D from by rw [← h1]; exact hb]
    try simp only []
    rw [← himm, ← hi, hlen]

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen6 : len = 6 := hlen.symm
    have h1 : r 1 = r' 1 := h 1 (by omega)
    have himm : imm32 r 2 = imm32 r' 2 := imm32_congr r r' 2 (fun j hj => h j (by omega))
    rw [show (r' 1).toNat = 0x25 from by rw [← h1]; exact hb]
    try simp only []
    rw [← himm, ← hi, hlen]

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen6 : len = 6 := hlen.symm
    have h1 : r 1 = r' 1 := h 1 (by omega)
    have himm : imm32 r 2 = imm32 r' 2 := imm32_congr r r' 2 (fun j hj => h j (by omega))
    rw [show (r' 1).toNat = 0x2D from by rw [← h1]; exact hb]
    try simp only []
    rw [← himm, ← hi, hlen]

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen6 : len = 6 := hlen.symm
    have h1 : r 1 = r' 1 := h 1 (by omega)
    have himm : imm32 r 2 = imm32 r' 2 := imm32_congr r r' 2 (fun j hj => h j (by omega))
    rw [show (r' 1).toNat = 0x35 from by rw [← h1]; exact hb]
    try simp only []
    rw [← himm, ← hi, hlen]

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen6 : len = 6 := hlen.symm
    have h1 : r 1 = r' 1 := h 1 (by omega)
    have himm : imm32 r 2 = imm32 r' 2 := imm32_congr r r' 2 (fun j hj => h j (by omega))
    rw [show (r' 1).toNat = 0x3D from by rw [← h1]; exact hb]
    try simp only []
    rw [← himm, ← hi, hlen]

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen6 : len = 6 := hlen.symm
    have h1 : r 1 = r' 1 := h 1 (by omega)
    have himm : imm32 r 2 = imm32 r' 2 := imm32_congr r r' 2 (fun j hj => h j (by omega))
    rw [show (r' 1).toNat = 0xA9 from by rw [← h1]; exact hb]
    try simp only []
    rw [← himm, ← hi, hlen]

  · rename_i hb
    cases hp : parseRM r 2 rexB with
    | none => simp [hp] at hd
    | some p =>
      have hp1 := parseRM_len_pos r 2 rexB p hp
      rw [hp] at hd
      dsimp only at hd
      by_cases hmod : p.modBits = 3
      · rw [ite_eq_left hmod] at hd
        simp only [Option.some.injEq, Prod.mk.injEq] at hd
        obtain ⟨hi, hlen⟩ := hd
        have hlen' : len = 2 + p.len := hlen.symm
        have h1 : r 1 = r' 1 := h 1 (by omega)
        have hpm : parseRM r' 2 rexB = some p :=
          parseRM_congr_upto r r' 2 rexB p hp (fun j hj => h j (by omega))
        rw [show (r' 1).toNat = 0x88 from by rw [← h1]; exact hb]
        try simp only []
        rw [hpm]
        try simp only []
        rw [ite_eq_left hmod]
        rw [← hi, hlen']
      · rw [ite_eq_right hmod] at hd
        cases hb2 : baseOfRM p.rm with
        | none => simp [hb2] at hd
        | some bd =>
          obtain ⟨base, disp⟩ := bd
          simp only [hb2, Option.some.injEq, Prod.mk.injEq] at hd
          obtain ⟨hi, hlen⟩ := hd
          have hlen' : len = 2 + p.len := hlen.symm
          have h1 : r 1 = r' 1 := h 1 (by omega)
          have hpm : parseRM r' 2 rexB = some p :=
            parseRM_congr_upto r r' 2 rexB p hp (fun j hj => h j (by omega))
          rw [show (r' 1).toNat = 0x88 from by rw [← h1]; exact hb]
          try simp only []
          rw [hpm]
          try simp only []
          rw [ite_eq_right hmod]
          rw [hb2]
          rw [← hi, hlen']

  · rename_i hb
    cases hp : parseRM r 2 rexB with
    | none => simp [hp] at hd
    | some p =>
      have hp1 := parseRM_len_pos r 2 rexB p hp
      rw [hp] at hd
      dsimp only at hd
      by_cases hmod : p.modBits = 3
      · rw [ite_eq_left hmod] at hd
        simp only [Option.some.injEq, Prod.mk.injEq] at hd
        obtain ⟨hi, hlen⟩ := hd
        have hlen' : len = 2 + p.len := hlen.symm
        have h1 : r 1 = r' 1 := h 1 (by omega)
        have hpm : parseRM r' 2 rexB = some p :=
          parseRM_congr_upto r r' 2 rexB p hp (fun j hj => h j (by omega))
        rw [show (r' 1).toNat = 0x89 from by rw [← h1]; exact hb]
        try simp only []
        rw [hpm]
        try simp only []
        rw [ite_eq_left hmod]
        rw [← hi, hlen']
      · rw [ite_eq_right hmod] at hd
        cases hb2 : baseOfRM p.rm with
        | none => simp [hb2] at hd
        | some bd =>
          obtain ⟨base, disp⟩ := bd
          simp only [hb2, Option.some.injEq, Prod.mk.injEq] at hd
          obtain ⟨hi, hlen⟩ := hd
          have hlen' : len = 2 + p.len := hlen.symm
          have h1 : r 1 = r' 1 := h 1 (by omega)
          have hpm : parseRM r' 2 rexB = some p :=
            parseRM_congr_upto r r' 2 rexB p hp (fun j hj => h j (by omega))
          rw [show (r' 1).toNat = 0x89 from by rw [← h1]; exact hb]
          try simp only []
          rw [hpm]
          try simp only []
          rw [ite_eq_right hmod]
          rw [hb2]
          rw [← hi, hlen']

  · rename_i hb
    cases hp : parseRM r 2 rexB with
    | none => simp [hp] at hd
    | some p =>
      have hp1 := parseRM_len_pos r 2 rexB p hp
      rw [hp] at hd
      dsimp only at hd
      by_cases hmod : p.modBits = 3
      · rw [ite_eq_left hmod] at hd
        simp at hd
      · rw [ite_eq_right hmod] at hd
        cases hb2 : baseOfRM p.rm with
        | none => simp [hb2] at hd
        | some bd =>
          obtain ⟨base, disp⟩ := bd
          simp only [hb2, Option.some.injEq, Prod.mk.injEq] at hd
          obtain ⟨hi, hlen⟩ := hd
          have hlen' : len = 2 + p.len := hlen.symm
          have h1 : r 1 = r' 1 := h 1 (by omega)
          have hpm : parseRM r' 2 rexB = some p :=
            parseRM_congr_upto r r' 2 rexB p hp (fun j hj => h j (by omega))
          rw [show (r' 1).toNat = 0x8B from by rw [← h1]; exact hb]
          try simp only []
          rw [hpm]
          try simp only []
          rw [ite_eq_right hmod]
          rw [hb2]
          rw [← hi, hlen']

  · rename_i hb
    have hl := binopReg_len 0x01 2 r (if rexR then 8 else 0) rexW rexB i len hd
    have h1 : r 1 = r' 1 := h 1 (by omega)
    have hreg := binopReg_congr_upto 0x01 2 r r' (if rexR then 8 else 0) rexW rexB i len hd h
    rw [show (r' 1).toNat = 0x01 from by rw [← h1]; exact hb]
    try simp only []
    exact hreg

  · rename_i hb
    have hl := binopReg_len 0x09 2 r (if rexR then 8 else 0) rexW rexB i len hd
    have h1 : r 1 = r' 1 := h 1 (by omega)
    have hreg := binopReg_congr_upto 0x09 2 r r' (if rexR then 8 else 0) rexW rexB i len hd h
    rw [show (r' 1).toNat = 0x09 from by rw [← h1]; exact hb]
    try simp only []
    exact hreg

  · rename_i hb
    have hl := binopReg_len 0x11 2 r (if rexR then 8 else 0) rexW rexB i len hd
    have h1 : r 1 = r' 1 := h 1 (by omega)
    have hreg := binopReg_congr_upto 0x11 2 r r' (if rexR then 8 else 0) rexW rexB i len hd h
    rw [show (r' 1).toNat = 0x11 from by rw [← h1]; exact hb]
    try simp only []
    exact hreg

  · rename_i hb
    have hl := binopReg_len 0x19 2 r (if rexR then 8 else 0) rexW rexB i len hd
    have h1 : r 1 = r' 1 := h 1 (by omega)
    have hreg := binopReg_congr_upto 0x19 2 r r' (if rexR then 8 else 0) rexW rexB i len hd h
    rw [show (r' 1).toNat = 0x19 from by rw [← h1]; exact hb]
    try simp only []
    exact hreg

  · rename_i hb
    have hl := binopReg_len 0x21 2 r (if rexR then 8 else 0) rexW rexB i len hd
    have h1 : r 1 = r' 1 := h 1 (by omega)
    have hreg := binopReg_congr_upto 0x21 2 r r' (if rexR then 8 else 0) rexW rexB i len hd h
    rw [show (r' 1).toNat = 0x21 from by rw [← h1]; exact hb]
    try simp only []
    exact hreg

  · rename_i hb
    have hl := binopReg_len 0x29 2 r (if rexR then 8 else 0) rexW rexB i len hd
    have h1 : r 1 = r' 1 := h 1 (by omega)
    have hreg := binopReg_congr_upto 0x29 2 r r' (if rexR then 8 else 0) rexW rexB i len hd h
    rw [show (r' 1).toNat = 0x29 from by rw [← h1]; exact hb]
    try simp only []
    exact hreg

  · rename_i hb
    have hl := binopReg_len 0x31 2 r (if rexR then 8 else 0) rexW rexB i len hd
    have h1 : r 1 = r' 1 := h 1 (by omega)
    have hreg := binopReg_congr_upto 0x31 2 r r' (if rexR then 8 else 0) rexW rexB i len hd h
    rw [show (r' 1).toNat = 0x31 from by rw [← h1]; exact hb]
    try simp only []
    exact hreg

  · rename_i hb
    have hl := binopReg_len 0x39 2 r (if rexR then 8 else 0) rexW rexB i len hd
    have h1 : r 1 = r' 1 := h 1 (by omega)
    have hreg := binopReg_congr_upto 0x39 2 r r' (if rexR then 8 else 0) rexW rexB i len hd h
    rw [show (r' 1).toNat = 0x39 from by rw [← h1]; exact hb]
    try simp only []
    exact hreg

  · rename_i hb
    have hl := binopReg_len 0x85 2 r (if rexR then 8 else 0) rexW rexB i len hd
    have h1 : r 1 = r' 1 := h 1 (by omega)
    have hreg := binopReg_congr_upto 0x85 2 r r' (if rexR then 8 else 0) rexW rexB i len hd h
    rw [show (r' 1).toNat = 0x85 from by rw [← h1]; exact hb]
    try simp only []
    exact hreg

  · rename_i hb
    cases hp : parseRM r 2 rexB with
    | none => simp [hp] at hd
    | some p =>
      have hp1 := parseRM_len_pos r 2 rexB p hp
      rw [hp] at hd
      dsimp only at hd
      cases he : binopOfExt p.regBits with
      | none => simp [he] at hd
      | some bop =>
        rw [he] at hd
        dsimp only at hd
        by_cases hmod : p.modBits = 3
        · rw [ite_eq_left hmod] at hd
          simp only [Option.some.injEq, Prod.mk.injEq] at hd
          obtain ⟨hi, hlen⟩ := hd
          have hlen' : len = 3 + p.len := hlen.symm
          have h1 : r 1 = r' 1 := h 1 (by omega)
          have hpm : parseRM r' 2 rexB = some p :=
            parseRM_congr_upto r r' 2 rexB p hp (fun j hj => h j (by omega))
          have himm : imm8 r (2 + p.len) = imm8 r' (2 + p.len) :=
            imm8_congr r r' (2 + p.len) (fun j hj => h j (by omega))
          rw [show (r' 1).toNat = 0x83 from by rw [← h1]; exact hb]
          try simp only []
          rw [hpm]
          try simp only []
          rw [he]
          try simp only []
          rw [ite_eq_left hmod]
          rw [← himm, ← hi, hlen']
        · rw [ite_eq_right hmod] at hd
          simp at hd

  · rename_i hb
    cases hp : parseRM r 2 rexB with
    | none => simp [hp] at hd
    | some p =>
      have hp1 := parseRM_len_pos r 2 rexB p hp
      rw [hp] at hd
      dsimp only at hd
      cases he : binopOfExt p.regBits with
      | none => simp [he] at hd
      | some bop =>
        rw [he] at hd
        dsimp only at hd
        by_cases hmod : p.modBits = 3
        · rw [ite_eq_left hmod] at hd
          simp only [Option.some.injEq, Prod.mk.injEq] at hd
          obtain ⟨hi, hlen⟩ := hd
          have hlen' : len = 6 + p.len := hlen.symm
          have h1 : r 1 = r' 1 := h 1 (by omega)
          have hpm : parseRM r' 2 rexB = some p :=
            parseRM_congr_upto r r' 2 rexB p hp (fun j hj => h j (by omega))
          have himm : imm32 r (2 + p.len) = imm32 r' (2 + p.len) :=
            imm32_congr r r' (2 + p.len) (fun j hj => h j (by omega))
          rw [show (r' 1).toNat = 0x81 from by rw [← h1]; exact hb]
          try simp only []
          rw [hpm]
          try simp only []
          rw [he]
          try simp only []
          rw [ite_eq_left hmod]
          rw [← himm, ← hi, hlen']
        · rw [ite_eq_right hmod] at hd
          simp at hd

  · rename_i hb
    cases hp : parseRM r 2 rexB with
    | none => simp [hp] at hd
    | some p =>
      have hp1 := parseRM_len_pos r 2 rexB p hp
      rw [hp] at hd
      dsimp only at hd
      cases he : shiftOfExt p.regBits with
      | none => simp [he] at hd
      | some sh =>
        rw [he] at hd
        dsimp only at hd
        by_cases hmod : p.modBits = 3
        · rw [ite_eq_left hmod] at hd
          simp only [Option.some.injEq, Prod.mk.injEq] at hd
          obtain ⟨hi, hlen⟩ := hd
          have hlen' : len = 3 + p.len := hlen.symm
          have h1 : r 1 = r' 1 := h 1 (by omega)
          have hpm : parseRM r' 2 rexB = some p :=
            parseRM_congr_upto r r' 2 rexB p hp (fun j hj => h j (by omega))
          have himm : imm8 r (2 + p.len) = imm8 r' (2 + p.len) :=
            imm8_congr r r' (2 + p.len) (fun j hj => h j (by omega))
          rw [show (r' 1).toNat = 0xC1 from by rw [← h1]; exact hb]
          try simp only []
          rw [hpm]
          try simp only []
          rw [he]
          try simp only []
          rw [ite_eq_left hmod]
          rw [← himm, ← hi, hlen']
        · rw [ite_eq_right hmod] at hd
          simp at hd

  · rename_i hb
    cases hp : parseRM r 2 rexB with
    | none => simp [hp] at hd
    | some p =>
      have hp1 := parseRM_len_pos r 2 rexB p hp
      rw [hp] at hd
      dsimp only at hd
      cases he : shiftOfExt p.regBits with
      | none => simp [he] at hd
      | some sh =>
        rw [he] at hd
        dsimp only at hd
        by_cases hmod : p.modBits = 3
        · rw [ite_eq_left hmod] at hd
          simp only [Option.some.injEq, Prod.mk.injEq] at hd
          obtain ⟨hi, hlen⟩ := hd
          have hlen' : len = 2 + p.len := hlen.symm
          have h1 : r 1 = r' 1 := h 1 (by omega)
          have hpm : parseRM r' 2 rexB = some p :=
            parseRM_congr_upto r r' 2 rexB p hp (fun j hj => h j (by omega))
          rw [show (r' 1).toNat = 0xD1 from by rw [← h1]; exact hb]
          try simp only []
          rw [hpm]
          try simp only []
          rw [he]
          try simp only []
          rw [ite_eq_left hmod]
          rw [← hi, hlen']
        · rw [ite_eq_right hmod] at hd
          simp at hd

  · rename_i hb
    cases hp : parseRM r 2 rexB with
    | none => simp [hp] at hd
    | some p =>
      have hp1 := parseRM_len_pos r 2 rexB p hp
      rw [hp] at hd
      dsimp only at hd
      cases he : shiftOfExt p.regBits with
      | none => simp [he] at hd
      | some sh =>
        rw [he] at hd
        dsimp only at hd
        by_cases hmod : p.modBits = 3
        · rw [ite_eq_left hmod] at hd
          simp only [Option.some.injEq, Prod.mk.injEq] at hd
          obtain ⟨hi, hlen⟩ := hd
          have hlen' : len = 2 + p.len := hlen.symm
          have h1 : r 1 = r' 1 := h 1 (by omega)
          have hpm : parseRM r' 2 rexB = some p :=
            parseRM_congr_upto r r' 2 rexB p hp (fun j hj => h j (by omega))
          rw [show (r' 1).toNat = 0xD3 from by rw [← h1]; exact hb]
          try simp only []
          rw [hpm]
          try simp only []
          rw [he]
          try simp only []
          rw [ite_eq_left hmod]
          rw [← hi, hlen']
        · rw [ite_eq_right hmod] at hd
          simp at hd

  · rename_i hb
    cases hp : parseRM r 2 rexB with
    | none => simp [hp] at hd
    | some p =>
      have hp1 := parseRM_len_pos r 2 rexB p hp
      rw [hp] at hd
      dsimp only at hd
      by_cases hmod : p.modBits = 3
      · rw [ite_eq_left hmod] at hd
        try dsimp only at hd
        by_cases hr : p.regBits = 0
        · rw [ite_eq_left hr] at hd
          simp only [Option.some.injEq, Prod.mk.injEq] at hd
          obtain ⟨hi, hlen⟩ := hd
          have hlen' : len = 6 + p.len := hlen.symm
          have h1 : r 1 = r' 1 := h 1 (by omega)
          have himm : imm32 r (2 + p.len) = imm32 r' (2 + p.len) :=
            imm32_congr r r' (2 + p.len) (fun j hj => h j (by omega))
          have hpm : parseRM r' 2 rexB = some p :=
            parseRM_congr_upto r r' 2 rexB p hp (fun j hj => h j (by omega))
          rw [show (r' 1).toNat = 0xF7 from by rw [← h1]; exact hb]
          try simp only []
          rw [hpm]
          try simp only []
          rw [ite_eq_left hmod]
          rw [ite_eq_left hr]
          rw [← himm, ← hi, hlen']
        · rw [ite_eq_right hr] at hd
          try dsimp only at hd
          cases hg : group3OfExt p.regBits p.rm.regOf with
          | none => simp [hg] at hd
          | some insn =>
            rw [hg] at hd
            simp only [Option.some.injEq, Prod.mk.injEq] at hd
            obtain ⟨hi, hlen⟩ := hd
            have hlen' : len = 2 + p.len := hlen.symm
            have h1 : r 1 = r' 1 := h 1 (by omega)
            have hpm : parseRM r' 2 rexB = some p :=
              parseRM_congr_upto r r' 2 rexB p hp (fun j hj => h j (by omega))
            rw [show (r' 1).toNat = 0xF7 from by rw [← h1]; exact hb]
            try simp only []
            rw [hpm]
            try simp only []
            rw [ite_eq_left hmod]
            rw [ite_eq_right hr]
            rw [hg]
            rw [← hi, hlen']
      · rw [ite_eq_right hmod] at hd
        simp at hd

  · rename_i hb
    cases hp : parseRM r 2 rexB with
    | none => simp [hp] at hd
    | some p =>
      have hp1 := parseRM_len_pos r 2 rexB p hp
      rw [hp] at hd
      dsimp only at hd
      by_cases hmod : p.modBits = 3
      · rw [ite_eq_left hmod] at hd
        try dsimp only at hd
        cases hg : group5OfExt p.regBits p.rm.regOf with
        | none => simp [hg] at hd
        | some insn =>
          rw [hg] at hd
          simp only [Option.some.injEq, Prod.mk.injEq] at hd
          obtain ⟨hi, hlen⟩ := hd
          have hlen' : len = 2 + p.len := hlen.symm
          have h1 : r 1 = r' 1 := h 1 (by omega)
          have hpm : parseRM r' 2 rexB = some p :=
            parseRM_congr_upto r r' 2 rexB p hp (fun j hj => h j (by omega))
          rw [show (r' 1).toNat = 0xFF from by rw [← h1]; exact hb]
          try simp only []
          rw [hpm]
          try simp only []
          rw [ite_eq_left hmod]
          rw [hg]
          try simp only []
          rw [← hi, hlen']
      · rw [ite_eq_right hmod] at hd
        simp at hd

  · rename_i hb
    cases hp : parseRM r 2 rexB with
    | none => simp [hp] at hd
    | some p =>
      have hp1 := parseRM_len_pos r 2 rexB p hp
      rw [hp] at hd
      dsimp only at hd
      cases hrm : p.rm with
      | zm idx base disp =>
        cases idx with
        | none =>
          cases base with
          | noBase =>
            simp only [hrm] at hd
            simp at hd
          | ripBase =>
            simp only [hrm, Option.some.injEq, Prod.mk.injEq] at hd
            obtain ⟨hi, hlen⟩ := hd
            have hlen' : len = 2 + p.len := hlen.symm
            have h1 : r 1 = r' 1 := h 1 (by omega)
            have hpm : parseRM r' 2 rexB = some p :=
              parseRM_congr_upto r r' 2 rexB p hp (fun j hj => h j (by omega))
            rw [show (r' 1).toNat = 0x8D from by rw [← h1]; exact hb]
            try simp only []
            rw [hpm]
            try simp only []
            rw [hrm]
            rw [← hi, hlen']
          | regBase base =>
            simp only [hrm] at hd
            simp at hd
        | some idx' =>
          simp only [hrm] at hd
          simp at hd
      | zr reg =>
        simp only [hrm] at hd
        simp at hd

  · rename_i hb
    have hl := movImm_len 0 r rexB rexW i len hd
    have h1 : r 1 = r' 1 := h 1 (by omega)
    unfold movImm
    dsimp only
    rw [show (r' 1).toNat = 0xb8 from by rw [← h1]; exact hb]
    try simp only []
    by_cases hw : rexW
    · unfold movImm at hd
      dsimp only at hd
      rw [ite_eq_left hw] at hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨hi, hlen⟩ := hd
      have hl64 : le64 r 2 = le64 r' 2 := le64_congr r r' 2 (fun j hj => h j (by omega))
      rw [ite_eq_left hw]
      rw [← hl64, ← hi, hlen]
    · unfold movImm at hd
      dsimp only at hd
      rw [ite_eq_right hw] at hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨hi, hlen⟩ := hd
      have hi32 : imm32 r 2 = imm32 r' 2 := imm32_congr r r' 2 (fun j hj => h j (by omega))
      rw [ite_eq_right hw]
      rw [← hi32, ← hi, hlen]

  · rename_i hb
    have hl := movImm_len 1 r rexB rexW i len hd
    have h1 : r 1 = r' 1 := h 1 (by omega)
    unfold movImm
    dsimp only
    rw [show (r' 1).toNat = 0xb9 from by rw [← h1]; exact hb]
    try simp only []
    by_cases hw : rexW
    · unfold movImm at hd
      dsimp only at hd
      rw [ite_eq_left hw] at hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨hi, hlen⟩ := hd
      have hl64 : le64 r 2 = le64 r' 2 := le64_congr r r' 2 (fun j hj => h j (by omega))
      rw [ite_eq_left hw]
      rw [← hl64, ← hi, hlen]
    · unfold movImm at hd
      dsimp only at hd
      rw [ite_eq_right hw] at hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨hi, hlen⟩ := hd
      have hi32 : imm32 r 2 = imm32 r' 2 := imm32_congr r r' 2 (fun j hj => h j (by omega))
      rw [ite_eq_right hw]
      rw [← hi32, ← hi, hlen]

  · rename_i hb
    have hl := movImm_len 2 r rexB rexW i len hd
    have h1 : r 1 = r' 1 := h 1 (by omega)
    unfold movImm
    dsimp only
    rw [show (r' 1).toNat = 0xba from by rw [← h1]; exact hb]
    try simp only []
    by_cases hw : rexW
    · unfold movImm at hd
      dsimp only at hd
      rw [ite_eq_left hw] at hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨hi, hlen⟩ := hd
      have hl64 : le64 r 2 = le64 r' 2 := le64_congr r r' 2 (fun j hj => h j (by omega))
      rw [ite_eq_left hw]
      rw [← hl64, ← hi, hlen]
    · unfold movImm at hd
      dsimp only at hd
      rw [ite_eq_right hw] at hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨hi, hlen⟩ := hd
      have hi32 : imm32 r 2 = imm32 r' 2 := imm32_congr r r' 2 (fun j hj => h j (by omega))
      rw [ite_eq_right hw]
      rw [← hi32, ← hi, hlen]

  · rename_i hb
    have hl := movImm_len 3 r rexB rexW i len hd
    have h1 : r 1 = r' 1 := h 1 (by omega)
    unfold movImm
    dsimp only
    rw [show (r' 1).toNat = 0xbb from by rw [← h1]; exact hb]
    try simp only []
    by_cases hw : rexW
    · unfold movImm at hd
      dsimp only at hd
      rw [ite_eq_left hw] at hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨hi, hlen⟩ := hd
      have hl64 : le64 r 2 = le64 r' 2 := le64_congr r r' 2 (fun j hj => h j (by omega))
      rw [ite_eq_left hw]
      rw [← hl64, ← hi, hlen]
    · unfold movImm at hd
      dsimp only at hd
      rw [ite_eq_right hw] at hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨hi, hlen⟩ := hd
      have hi32 : imm32 r 2 = imm32 r' 2 := imm32_congr r r' 2 (fun j hj => h j (by omega))
      rw [ite_eq_right hw]
      rw [← hi32, ← hi, hlen]

  · rename_i hb
    have hl := movImm_len 4 r rexB rexW i len hd
    have h1 : r 1 = r' 1 := h 1 (by omega)
    unfold movImm
    dsimp only
    rw [show (r' 1).toNat = 0xbc from by rw [← h1]; exact hb]
    try simp only []
    by_cases hw : rexW
    · unfold movImm at hd
      dsimp only at hd
      rw [ite_eq_left hw] at hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨hi, hlen⟩ := hd
      have hl64 : le64 r 2 = le64 r' 2 := le64_congr r r' 2 (fun j hj => h j (by omega))
      rw [ite_eq_left hw]
      rw [← hl64, ← hi, hlen]
    · unfold movImm at hd
      dsimp only at hd
      rw [ite_eq_right hw] at hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨hi, hlen⟩ := hd
      have hi32 : imm32 r 2 = imm32 r' 2 := imm32_congr r r' 2 (fun j hj => h j (by omega))
      rw [ite_eq_right hw]
      rw [← hi32, ← hi, hlen]

  · rename_i hb
    have hl := movImm_len 5 r rexB rexW i len hd
    have h1 : r 1 = r' 1 := h 1 (by omega)
    unfold movImm
    dsimp only
    rw [show (r' 1).toNat = 0xbd from by rw [← h1]; exact hb]
    try simp only []
    by_cases hw : rexW
    · unfold movImm at hd
      dsimp only at hd
      rw [ite_eq_left hw] at hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨hi, hlen⟩ := hd
      have hl64 : le64 r 2 = le64 r' 2 := le64_congr r r' 2 (fun j hj => h j (by omega))
      rw [ite_eq_left hw]
      rw [← hl64, ← hi, hlen]
    · unfold movImm at hd
      dsimp only at hd
      rw [ite_eq_right hw] at hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨hi, hlen⟩ := hd
      have hi32 : imm32 r 2 = imm32 r' 2 := imm32_congr r r' 2 (fun j hj => h j (by omega))
      rw [ite_eq_right hw]
      rw [← hi32, ← hi, hlen]

  · rename_i hb
    have hl := movImm_len 6 r rexB rexW i len hd
    have h1 : r 1 = r' 1 := h 1 (by omega)
    unfold movImm
    dsimp only
    rw [show (r' 1).toNat = 0xbe from by rw [← h1]; exact hb]
    try simp only []
    by_cases hw : rexW
    · unfold movImm at hd
      dsimp only at hd
      rw [ite_eq_left hw] at hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨hi, hlen⟩ := hd
      have hl64 : le64 r 2 = le64 r' 2 := le64_congr r r' 2 (fun j hj => h j (by omega))
      rw [ite_eq_left hw]
      rw [← hl64, ← hi, hlen]
    · unfold movImm at hd
      dsimp only at hd
      rw [ite_eq_right hw] at hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨hi, hlen⟩ := hd
      have hi32 : imm32 r 2 = imm32 r' 2 := imm32_congr r r' 2 (fun j hj => h j (by omega))
      rw [ite_eq_right hw]
      rw [← hi32, ← hi, hlen]

  · rename_i hb
    have hl := movImm_len 7 r rexB rexW i len hd
    have h1 : r 1 = r' 1 := h 1 (by omega)
    unfold movImm
    dsimp only
    rw [show (r' 1).toNat = 0xbf from by rw [← h1]; exact hb]
    try simp only []
    by_cases hw : rexW
    · unfold movImm at hd
      dsimp only at hd
      rw [ite_eq_left hw] at hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨hi, hlen⟩ := hd
      have hl64 : le64 r 2 = le64 r' 2 := le64_congr r r' 2 (fun j hj => h j (by omega))
      rw [ite_eq_left hw]
      rw [← hl64, ← hi, hlen]
    · unfold movImm at hd
      dsimp only at hd
      rw [ite_eq_right hw] at hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨hi, hlen⟩ := hd
      have hi32 : imm32 r 2 = imm32 r' 2 := imm32_congr r r' 2 (fun j hj => h j (by omega))
      rw [ite_eq_right hw]
      rw [← hi32, ← hi, hlen]
  · rename_i hb
    try dsimp only at hd
    split at hd
    · rename_i hA
      split at hd
      · rename_i hC
        simp only [Option.some.injEq, Prod.mk.injEq] at hd
        obtain ⟨hi, hlen⟩ := hd
        have hlen7 : len = 7 := hlen.symm
        have h1 : r 1 = r' 1 := h 1 (by omega)
        have h2 : r 2 = r' 2 := h 2 (by omega)
        have himm : imm32 r 3 = imm32 r' 3 := imm32_congr r r' 3 (fun j hj => h j (by omega))
        rw [show (r' 1).toNat = 0x0F from by rw [← h1]; exact hb]
        try simp only []
        rw [show (r' 2).toNat = (r 2).toNat from by rw [← h2]]
        rw [ite_eq_left hA]
        rw [hC]
        try simp only []
        rw [← himm, ← hi, hlen]
      · simp at hd
    · rename_i hA
      split at hd
      · rename_i hB
        cases hp : parseRM r 3 rexB with
        | none => simp [hp] at hd
        | some p =>
          have hp1 := parseRM_len_pos r 3 rexB p hp
          rw [hp] at hd
          try dsimp only at hd
          split at hd
          · rename_i hC
            split at hd
            · rename_i hmod
              simp only [Option.some.injEq, Prod.mk.injEq] at hd
              obtain ⟨hi, hlen⟩ := hd
              have hlen' : len = 3 + p.len := hlen.symm
              have h1 : r 1 = r' 1 := h 1 (by omega)
              have h2 : r 2 = r' 2 := h 2 (by omega)
              have hpm : parseRM r' 3 rexB = some p :=
                parseRM_congr_upto r r' 3 rexB p hp (fun j hj => h j (by omega))
              rw [show (r' 1).toNat = 0x0F from by rw [← h1]; exact hb]
              try simp only []
              rw [show (r' 2).toNat = (r 2).toNat from by rw [← h2]]
              rw [ite_eq_right hA]
              rw [ite_eq_left hB]
              try simp only []
              rw [hpm]
              try simp only []
              rw [hC]
              try simp only []
              rw [ite_eq_left hmod]
              rw [← hi, hlen']
            · simp at hd
          · simp at hd
      · rename_i hB
        split at hd
        · rename_i hC
          cases hp : parseRM r 3 rexB with
          | none => simp [hp] at hd
          | some p =>
            have hp1 := parseRM_len_pos r 3 rexB p hp
            rw [hp] at hd
            try dsimp only at hd
            cases hb2 : baseOfRM p.rm with
            | none => simp [hb2] at hd
            | some bd =>
              obtain ⟨base, disp⟩ := bd
              simp only [hb2, Option.some.injEq, Prod.mk.injEq] at hd
              obtain ⟨hi, hlen⟩ := hd
              have hlen' : len = 3 + p.len := hlen.symm
              have h1 : r 1 = r' 1 := h 1 (by omega)
              have h2 : r 2 = r' 2 := h 2 (by omega)
              have hpm : parseRM r' 3 rexB = some p :=
                parseRM_congr_upto r r' 3 rexB p hp (fun j hj => h j (by omega))
              rw [show (r' 1).toNat = 0x0F from by rw [← h1]; exact hb]
              try simp only []
              rw [show (r' 2).toNat = (r 2).toNat from by rw [← h2]]
              rw [ite_eq_right hA]
              rw [ite_eq_right hB]
              rw [ite_eq_left hC]
              rw [hpm]
              try simp only []
              rw [hb2]
              rw [← hi, hlen']
        · rename_i hC
          split at hd
          · rename_i hD
            cases hp : parseRM r 3 rexB with
            | none => simp [hp] at hd
            | some p =>
              have hp1 := parseRM_len_pos r 3 rexB p hp
              rw [hp] at hd
              try dsimp only at hd
              cases hb2 : baseOfRM p.rm with
              | none => simp [hb2] at hd
              | some bd =>
                obtain ⟨base, disp⟩ := bd
                simp only [hb2, Option.some.injEq, Prod.mk.injEq] at hd
                obtain ⟨hi, hlen⟩ := hd
                have hlen' : len = 3 + p.len := hlen.symm
                have h1 : r 1 = r' 1 := h 1 (by omega)
                have h2 : r 2 = r' 2 := h 2 (by omega)
                have hpm : parseRM r' 3 rexB = some p :=
                  parseRM_congr_upto r r' 3 rexB p hp (fun j hj => h j (by omega))
                rw [show (r' 1).toNat = 0x0F from by rw [← h1]; exact hb]
                try simp only []
                rw [show (r' 2).toNat = (r 2).toNat from by rw [← h2]]
                rw [ite_eq_right hA]
                rw [ite_eq_right hB]
                rw [ite_eq_right hC]
                rw [ite_eq_left hD]
                rw [hpm]
                try simp only []
                rw [hb2]
                rw [← hi, hlen']
          · simp at hd

  · simp at hd



/-- `decodeRex` consumes at least one byte. -/
theorem decodeRex_len_ge1 (r : Nat → BitVec 8) (rexW rexR rexB : Bool)
    (i : X64Insn) (len : Nat)
    (hd : decodeRex r rexW rexR rexB = some (i, len)) : 1 ≤ len := by
  unfold decodeRex at hd
  dsimp only at hd
  repeat' split at hd
  all_goals (try obtain ⟨-, hl⟩ := hd)
  all_goals (try (have hl2 := binopReg_len _ 2 _ _ _ _ _ _ hd; omega))
  all_goals (try (have hl3 := movImm_len _ _ _ _ _ _ hd; omega))
  all_goals omega

/-- `decodeSSE` consumes at least three bytes. -/
theorem decodeSSE_len_ge3 (r : Nat → BitVec 8) (off mandatory : Nat)
    (hasRex rexW rexR rexB : Bool) (i : X64Insn) (len : Nat)
    (hd : decodeSSE r off mandatory hasRex rexW rexR rexB = some (i, len)) : 3 ≤ len := by
  unfold decodeSSE at hd
  dsimp only at hd
  repeat' split at hd
  all_goals (try obtain ⟨-, hl⟩ := hd)
  all_goals omega

/-- `decodeNoRex` reads only the bytes below the length it reports. -/
theorem decodeNoRex_congr_upto (r r' : Nat → BitVec 8) (i : X64Insn) (len : Nat)
    (hd : decodeNoRex r = some (i, len))
    (h : ∀ j, j < len → r j = r' j) :
    decodeNoRex r' = some (i, len) := by
  unfold decodeNoRex at hd
  dsimp only at hd
  unfold decodeNoRex
  dsimp only
  split at hd
  · rename_i hb
    cases hp : parseRM r 1 false with
    | none => simp [hp] at hd
    | some p =>
      have hp1 := parseRM_len_pos r 1 false p hp
      rw [hp] at hd
      dsimp only at hd
      by_cases hmod : p.modBits = 3
      · rw [ite_eq_left hmod] at hd
        simp only [Option.some.injEq, Prod.mk.injEq] at hd
        obtain ⟨hi, hlen⟩ := hd
        have hlen' : len = 1 + p.len := hlen.symm
        have h1 : r 0 = r' 0 := h 0 (by omega)
        have hpm : parseRM r' 1 false = some p :=
          parseRM_congr_upto r r' 1 false p hp (fun j hj => h j (by omega))
        rw [show (r' 0).toNat = 0x88 from by rw [← h1]; exact hb]
        try simp only []
        rw [hpm]
        try simp only []
        rw [ite_eq_left hmod]
        rw [← hi, hlen']
      · rw [ite_eq_right hmod] at hd
        cases hb2 : baseOfRM p.rm with
        | none => simp [hb2] at hd
        | some bd =>
          obtain ⟨base, disp⟩ := bd
          simp only [hb2, Option.some.injEq, Prod.mk.injEq] at hd
          obtain ⟨hi, hlen⟩ := hd
          have hlen' : len = 1 + p.len := hlen.symm
          have h1 : r 0 = r' 0 := h 0 (by omega)
          have hpm : parseRM r' 1 false = some p :=
            parseRM_congr_upto r r' 1 false p hp (fun j hj => h j (by omega))
          rw [show (r' 0).toNat = 0x88 from by rw [← h1]; exact hb]
          try simp only []
          rw [hpm]
          try simp only []
          rw [ite_eq_right hmod]
          rw [hb2]
          rw [← hi, hlen']

  · rename_i hb
    cases hp : parseRM r 1 false with
    | none => simp [hp] at hd
    | some p =>
      have hp1 := parseRM_len_pos r 1 false p hp
      rw [hp] at hd
      dsimp only at hd
      by_cases hmod : p.modBits = 3
      · rw [ite_eq_left hmod] at hd
        simp only [Option.some.injEq, Prod.mk.injEq] at hd
        obtain ⟨hi, hlen⟩ := hd
        have hlen' : len = 1 + p.len := hlen.symm
        have h1 : r 0 = r' 0 := h 0 (by omega)
        have hpm : parseRM r' 1 false = some p :=
          parseRM_congr_upto r r' 1 false p hp (fun j hj => h j (by omega))
        rw [show (r' 0).toNat = 0x89 from by rw [← h1]; exact hb]
        try simp only []
        rw [hpm]
        try simp only []
        rw [ite_eq_left hmod]
        rw [← hi, hlen']
      · rw [ite_eq_right hmod] at hd
        cases hb2 : baseOfRM p.rm with
        | none => simp [hb2] at hd
        | some bd =>
          obtain ⟨base, disp⟩ := bd
          simp only [hb2, Option.some.injEq, Prod.mk.injEq] at hd
          obtain ⟨hi, hlen⟩ := hd
          have hlen' : len = 1 + p.len := hlen.symm
          have h1 : r 0 = r' 0 := h 0 (by omega)
          have hpm : parseRM r' 1 false = some p :=
            parseRM_congr_upto r r' 1 false p hp (fun j hj => h j (by omega))
          rw [show (r' 0).toNat = 0x89 from by rw [← h1]; exact hb]
          try simp only []
          rw [hpm]
          try simp only []
          rw [ite_eq_right hmod]
          rw [hb2]
          rw [← hi, hlen']

  · rename_i hb
    cases hp : parseRM r 1 false with
    | none => simp [hp] at hd
    | some p =>
      have hp1 := parseRM_len_pos r 1 false p hp
      rw [hp] at hd
      dsimp only at hd
      by_cases hmod : p.modBits = 3
      · rw [ite_eq_left hmod] at hd
        simp at hd
      · rw [ite_eq_right hmod] at hd
        cases hb2 : baseOfRM p.rm with
        | none => simp [hb2] at hd
        | some bd =>
          obtain ⟨base, disp⟩ := bd
          simp only [hb2, Option.some.injEq, Prod.mk.injEq] at hd
          obtain ⟨hi, hlen⟩ := hd
          have hlen' : len = 1 + p.len := hlen.symm
          have h1 : r 0 = r' 0 := h 0 (by omega)
          have hpm : parseRM r' 1 false = some p :=
            parseRM_congr_upto r r' 1 false p hp (fun j hj => h j (by omega))
          rw [show (r' 0).toNat = 0x8B from by rw [← h1]; exact hb]
          try simp only []
          rw [hpm]
          try simp only []
          rw [ite_eq_right hmod]
          rw [hb2]
          rw [← hi, hlen']

  · rename_i hb
    have hl := binopReg_len 0x01 1 r 0 false false i len hd
    have h1 : r 0 = r' 0 := h 0 (by omega)
    have hreg := binopReg_congr_upto 0x01 1 r r' 0 false false i len hd h
    rw [show (r' 0).toNat = 0x01 from by rw [← h1]; exact hb]
    try simp only []
    exact hreg

  · rename_i hb
    have hl := binopReg_len 0x09 1 r 0 false false i len hd
    have h1 : r 0 = r' 0 := h 0 (by omega)
    have hreg := binopReg_congr_upto 0x09 1 r r' 0 false false i len hd h
    rw [show (r' 0).toNat = 0x09 from by rw [← h1]; exact hb]
    try simp only []
    exact hreg

  · rename_i hb
    have hl := binopReg_len 0x11 1 r 0 false false i len hd
    have h1 : r 0 = r' 0 := h 0 (by omega)
    have hreg := binopReg_congr_upto 0x11 1 r r' 0 false false i len hd h
    rw [show (r' 0).toNat = 0x11 from by rw [← h1]; exact hb]
    try simp only []
    exact hreg

  · rename_i hb
    have hl := binopReg_len 0x19 1 r 0 false false i len hd
    have h1 : r 0 = r' 0 := h 0 (by omega)
    have hreg := binopReg_congr_upto 0x19 1 r r' 0 false false i len hd h
    rw [show (r' 0).toNat = 0x19 from by rw [← h1]; exact hb]
    try simp only []
    exact hreg

  · rename_i hb
    have hl := binopReg_len 0x21 1 r 0 false false i len hd
    have h1 : r 0 = r' 0 := h 0 (by omega)
    have hreg := binopReg_congr_upto 0x21 1 r r' 0 false false i len hd h
    rw [show (r' 0).toNat = 0x21 from by rw [← h1]; exact hb]
    try simp only []
    exact hreg

  · rename_i hb
    have hl := binopReg_len 0x29 1 r 0 false false i len hd
    have h1 : r 0 = r' 0 := h 0 (by omega)
    have hreg := binopReg_congr_upto 0x29 1 r r' 0 false false i len hd h
    rw [show (r' 0).toNat = 0x29 from by rw [← h1]; exact hb]
    try simp only []
    exact hreg

  · rename_i hb
    have hl := binopReg_len 0x31 1 r 0 false false i len hd
    have h1 : r 0 = r' 0 := h 0 (by omega)
    have hreg := binopReg_congr_upto 0x31 1 r r' 0 false false i len hd h
    rw [show (r' 0).toNat = 0x31 from by rw [← h1]; exact hb]
    try simp only []
    exact hreg

  · rename_i hb
    have hl := binopReg_len 0x39 1 r 0 false false i len hd
    have h1 : r 0 = r' 0 := h 0 (by omega)
    have hreg := binopReg_congr_upto 0x39 1 r r' 0 false false i len hd h
    rw [show (r' 0).toNat = 0x39 from by rw [← h1]; exact hb]
    try simp only []
    exact hreg

  · rename_i hb
    have hl := binopReg_len 0x85 1 r 0 false false i len hd
    have h1 : r 0 = r' 0 := h 0 (by omega)
    have hreg := binopReg_congr_upto 0x85 1 r r' 0 false false i len hd h
    rw [show (r' 0).toNat = 0x85 from by rw [← h1]; exact hb]
    try simp only []
    exact hreg

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen' : len = 1 := hlen.symm
    have h1 : r 0 = r' 0 := h 0 (by omega)
    rw [show (r' 0).toNat = 0x90 from by rw [← h1]; exact hb]
    try simp only []
    rw [← hi, hlen]

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen' : len = 1 := hlen.symm
    have h1 : r 0 = r' 0 := h 0 (by omega)
    rw [show (r' 0).toNat = 0xF5 from by rw [← h1]; exact hb]
    try simp only []
    rw [← hi, hlen]

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen' : len = 5 := hlen.symm
    have h1 : r 0 = r' 0 := h 0 (by omega)
    have himm : imm32 r 1 = imm32 r' 1 :=
      imm32_congr r r' 1 (fun j hj => h j (by omega))
    rw [show (r' 0).toNat = 0xE9 from by rw [← h1]; exact hb]
    try simp only []
    rw [← himm, ← hi, hlen]

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen' : len = 2 := hlen.symm
    have h1 : r 0 = r' 0 := h 0 (by omega)
    have himm : imm8 r 1 = imm8 r' 1 :=
      imm8_congr r r' 1 (fun j hj => h j (by omega))
    rw [show (r' 0).toNat = 0x7A from by rw [← h1]; exact hb]
    try simp only []
    rw [← himm, ← hi, hlen]

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen' : len = 5 := hlen.symm
    have h1 : r 0 = r' 0 := h 0 (by omega)
    have himm : imm32 r 1 = imm32 r' 1 :=
      imm32_congr r r' 1 (fun j hj => h j (by omega))
    rw [show (r' 0).toNat = 0x05 from by rw [← h1]; exact hb]
    try simp only []
    rw [← himm, ← hi, hlen]

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen' : len = 5 := hlen.symm
    have h1 : r 0 = r' 0 := h 0 (by omega)
    have himm : imm32 r 1 = imm32 r' 1 :=
      imm32_congr r r' 1 (fun j hj => h j (by omega))
    rw [show (r' 0).toNat = 0x0D from by rw [← h1]; exact hb]
    try simp only []
    rw [← himm, ← hi, hlen]

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen' : len = 5 := hlen.symm
    have h1 : r 0 = r' 0 := h 0 (by omega)
    have himm : imm32 r 1 = imm32 r' 1 :=
      imm32_congr r r' 1 (fun j hj => h j (by omega))
    rw [show (r' 0).toNat = 0x15 from by rw [← h1]; exact hb]
    try simp only []
    rw [← himm, ← hi, hlen]

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen' : len = 5 := hlen.symm
    have h1 : r 0 = r' 0 := h 0 (by omega)
    have himm : imm32 r 1 = imm32 r' 1 :=
      imm32_congr r r' 1 (fun j hj => h j (by omega))
    rw [show (r' 0).toNat = 0x1D from by rw [← h1]; exact hb]
    try simp only []
    rw [← himm, ← hi, hlen]

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen' : len = 5 := hlen.symm
    have h1 : r 0 = r' 0 := h 0 (by omega)
    have himm : imm32 r 1 = imm32 r' 1 :=
      imm32_congr r r' 1 (fun j hj => h j (by omega))
    rw [show (r' 0).toNat = 0x25 from by rw [← h1]; exact hb]
    try simp only []
    rw [← himm, ← hi, hlen]

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen' : len = 5 := hlen.symm
    have h1 : r 0 = r' 0 := h 0 (by omega)
    have himm : imm32 r 1 = imm32 r' 1 :=
      imm32_congr r r' 1 (fun j hj => h j (by omega))
    rw [show (r' 0).toNat = 0x2D from by rw [← h1]; exact hb]
    try simp only []
    rw [← himm, ← hi, hlen]

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen' : len = 5 := hlen.symm
    have h1 : r 0 = r' 0 := h 0 (by omega)
    have himm : imm32 r 1 = imm32 r' 1 :=
      imm32_congr r r' 1 (fun j hj => h j (by omega))
    rw [show (r' 0).toNat = 0x35 from by rw [← h1]; exact hb]
    try simp only []
    rw [← himm, ← hi, hlen]

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen' : len = 5 := hlen.symm
    have h1 : r 0 = r' 0 := h 0 (by omega)
    have himm : imm32 r 1 = imm32 r' 1 :=
      imm32_congr r r' 1 (fun j hj => h j (by omega))
    rw [show (r' 0).toNat = 0x3D from by rw [← h1]; exact hb]
    try simp only []
    rw [← himm, ← hi, hlen]

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen' : len = 5 := hlen.symm
    have h1 : r 0 = r' 0 := h 0 (by omega)
    have himm : imm32 r 1 = imm32 r' 1 :=
      imm32_congr r r' 1 (fun j hj => h j (by omega))
    rw [show (r' 0).toNat = 0xA9 from by rw [← h1]; exact hb]
    try simp only []
    rw [← himm, ← hi, hlen]

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen' : len = 5 := hlen.symm
    have h1 : r 0 = r' 0 := h 0 (by omega)
    have himm : imm32 r 1 = imm32 r' 1 :=
      imm32_congr r r' 1 (fun j hj => h j (by omega))
    rw [show (r' 0).toNat = 0xb8 from by rw [← h1]; exact hb]
    try simp only []
    rw [← himm, ← hi, hlen]

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen' : len = 5 := hlen.symm
    have h1 : r 0 = r' 0 := h 0 (by omega)
    have himm : imm32 r 1 = imm32 r' 1 :=
      imm32_congr r r' 1 (fun j hj => h j (by omega))
    rw [show (r' 0).toNat = 0xb9 from by rw [← h1]; exact hb]
    try simp only []
    rw [← himm, ← hi, hlen]

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen' : len = 5 := hlen.symm
    have h1 : r 0 = r' 0 := h 0 (by omega)
    have himm : imm32 r 1 = imm32 r' 1 :=
      imm32_congr r r' 1 (fun j hj => h j (by omega))
    rw [show (r' 0).toNat = 0xba from by rw [← h1]; exact hb]
    try simp only []
    rw [← himm, ← hi, hlen]

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen' : len = 5 := hlen.symm
    have h1 : r 0 = r' 0 := h 0 (by omega)
    have himm : imm32 r 1 = imm32 r' 1 :=
      imm32_congr r r' 1 (fun j hj => h j (by omega))
    rw [show (r' 0).toNat = 0xbb from by rw [← h1]; exact hb]
    try simp only []
    rw [← himm, ← hi, hlen]

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen' : len = 5 := hlen.symm
    have h1 : r 0 = r' 0 := h 0 (by omega)
    have himm : imm32 r 1 = imm32 r' 1 :=
      imm32_congr r r' 1 (fun j hj => h j (by omega))
    rw [show (r' 0).toNat = 0xbc from by rw [← h1]; exact hb]
    try simp only []
    rw [← himm, ← hi, hlen]

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen' : len = 5 := hlen.symm
    have h1 : r 0 = r' 0 := h 0 (by omega)
    have himm : imm32 r 1 = imm32 r' 1 :=
      imm32_congr r r' 1 (fun j hj => h j (by omega))
    rw [show (r' 0).toNat = 0xbd from by rw [← h1]; exact hb]
    try simp only []
    rw [← himm, ← hi, hlen]

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen' : len = 5 := hlen.symm
    have h1 : r 0 = r' 0 := h 0 (by omega)
    have himm : imm32 r 1 = imm32 r' 1 :=
      imm32_congr r r' 1 (fun j hj => h j (by omega))
    rw [show (r' 0).toNat = 0xbe from by rw [← h1]; exact hb]
    try simp only []
    rw [← himm, ← hi, hlen]

  · rename_i hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨hi, hlen⟩ := hd
    have hlen' : len = 5 := hlen.symm
    have h1 : r 0 = r' 0 := h 0 (by omega)
    have himm : imm32 r 1 = imm32 r' 1 :=
      imm32_congr r r' 1 (fun j hj => h j (by omega))
    rw [show (r' 0).toNat = 0xbf from by rw [← h1]; exact hb]
    try simp only []
    rw [← himm, ← hi, hlen]

  · rename_i hb
    cases hp : parseRM r 1 false with
    | none => simp [hp] at hd
    | some p =>
      have hp1 := parseRM_len_pos r 1 false p hp
      rw [hp] at hd
      dsimp only at hd
      by_cases hmod : p.modBits = 3
      · rw [ite_eq_left hmod] at hd
        try simp only [] at hd
        cases hg : group5OfExt p.regBits p.rm.regOf with
        | none => simp [hg] at hd
        | some insn =>
          rw [hg] at hd
          simp only [Option.some.injEq, Prod.mk.injEq] at hd
          obtain ⟨hi, hlen⟩ := hd
          have hlen' : len = 1 + p.len := hlen.symm
          have h1 : r 0 = r' 0 := h 0 (by omega)
          have hpm : parseRM r' 1 false = some p :=
            parseRM_congr_upto r r' 1 false p hp (fun j hj => h j (by omega))
          rw [show (r' 0).toNat = 0xFF from by rw [← h1]; exact hb]
          try simp only []
          rw [hpm]
          try simp only []
          rw [ite_eq_left hmod]
          rw [hg]
          rw [← hi, hlen']
      · rw [ite_eq_right hmod] at hd
        simp at hd

  · rename_i hb
    try dsimp only at hd
    split at hd
    · rename_i hA
      split at hd
      · rename_i hC
        simp only [Option.some.injEq, Prod.mk.injEq] at hd
        obtain ⟨hi, hlen⟩ := hd
        have hlen6 : len = 6 := hlen.symm
        have h0 : r 0 = r' 0 := h 0 (by omega)
        have h1 : r 1 = r' 1 := h 1 (by omega)
        have himm : imm32 r 2 = imm32 r' 2 :=
          imm32_congr r r' 2 (fun j hj => h j (by omega))
        rw [show (r' 0).toNat = 0x0F from by rw [← h0]; exact hb]
        try simp only []
        rw [show (r' 1).toNat = (r 1).toNat from by rw [← h1]]
        try simp only []
        rw [ite_eq_left hA]
        rw [hC]
        rw [← himm, ← hi, hlen]
      · simp at hd
    · rename_i hA
      split at hd
      · rename_i hB
        cases hp : parseRM r 2 false with
        | none => simp [hp] at hd
        | some p =>
          have hp1 := parseRM_len_pos r 2 false p hp
          rw [hp] at hd
          try simp only [] at hd
          split at hd
          · rename_i hC
            split at hd
            · rename_i hmod
              simp only [Option.some.injEq, Prod.mk.injEq] at hd
              obtain ⟨hi, hlen⟩ := hd
              have hlen' : len = 2 + p.len := hlen.symm
              have h0 : r 0 = r' 0 := h 0 (by omega)
              have h1 : r 1 = r' 1 := h 1 (by omega)
              have hpm : parseRM r' 2 false = some p :=
                parseRM_congr_upto r r' 2 false p hp (fun j hj => h j (by omega))
              rw [show (r' 0).toNat = 0x0F from by rw [← h0]; exact hb]
              try simp only []
              rw [show (r' 1).toNat = (r 1).toNat from by rw [← h1]]
              try simp only []
              rw [ite_eq_right hA]
              rw [ite_eq_left hB]
              rw [hpm]
              try simp only []
              rw [hC]
              try simp only []
              rw [ite_eq_left hmod]
              rw [← hi, hlen']
            · simp at hd
          · simp at hd
      · rename_i hB
        split at hd
        · rename_i hC
          cases hp : parseRM r 2 false with
          | none => simp [hp] at hd
          | some p =>
            have hp1 := parseRM_len_pos r 2 false p hp
            rw [hp] at hd
            try simp only [] at hd
            cases hb2 : baseOfRM p.rm with
            | none => simp [hb2] at hd
            | some bd =>
              obtain ⟨base, disp⟩ := bd
              simp only [hb2, Option.some.injEq, Prod.mk.injEq] at hd
              obtain ⟨hi, hlen⟩ := hd
              have hlen' : len = 2 + p.len := hlen.symm
              have h0 : r 0 = r' 0 := h 0 (by omega)
              have h1 : r 1 = r' 1 := h 1 (by omega)
              have hpm : parseRM r' 2 false = some p :=
                parseRM_congr_upto r r' 2 false p hp (fun j hj => h j (by omega))
              rw [show (r' 0).toNat = 0x0F from by rw [← h0]; exact hb]
              try simp only []
              rw [show (r' 1).toNat = (r 1).toNat from by rw [← h1]]
              try simp only []
              rw [ite_eq_right hA]
              rw [ite_eq_right hB]
              rw [ite_eq_left hC]
              rw [hpm]
              try simp only []
              rw [hb2]
              rw [← hi, hlen']
        · rename_i hC
          split at hd
          · rename_i hD
            cases hp : parseRM r 2 false with
            | none => simp [hp] at hd
            | some p =>
              have hp1 := parseRM_len_pos r 2 false p hp
              rw [hp] at hd
              try simp only [] at hd
              cases hb2 : baseOfRM p.rm with
              | none => simp [hb2] at hd
              | some bd =>
                obtain ⟨base, disp⟩ := bd
                simp only [hb2, Option.some.injEq, Prod.mk.injEq] at hd
                obtain ⟨hi, hlen⟩ := hd
                have hlen' : len = 2 + p.len := hlen.symm
                have h0 : r 0 = r' 0 := h 0 (by omega)
                have h1 : r 1 = r' 1 := h 1 (by omega)
                have hpm : parseRM r' 2 false = some p :=
                  parseRM_congr_upto r r' 2 false p hp (fun j hj => h j (by omega))
                rw [show (r' 0).toNat = 0x0F from by rw [← h0]; exact hb]
                try simp only []
                rw [show (r' 1).toNat = (r 1).toNat from by rw [← h1]]
                try simp only []
                rw [ite_eq_right hA]
                rw [ite_eq_right hB]
                rw [ite_eq_right hC]
                rw [ite_eq_left hD]
                rw [hpm]
                try simp only []
                rw [hb2]
                rw [← hi, hlen']
          · simp at hd

  · rename_i hb
    try dsimp only at hd
    split at hd
    · rename_i hrex
      split at hd
      · rename_i hop
        have hlen3 : 3 ≤ len := decodeSSE_len_ge3 r 3 0x66 true _ _ _ i len hd
        have h0 : r 0 = r' 0 := h 0 (by omega)
        have h1 : r 1 = r' 1 := h 1 (by omega)
        have h2 : r 2 = r' 2 := h 2 (by omega)
        rw [show (r' 0).toNat = 0x66 from by rw [← h0]; exact hb]
        try simp only []
        rw [show (r' 1).toNat = (r 1).toNat from by rw [← h1]]
        try simp only []
        rw [ite_eq_left hrex]
        rw [show (r' 2).toNat = (r 2).toNat from by rw [← h2]]
        rw [ite_eq_left hop]
        exact decodeSSE_congr_upto r r' 3 0x66 true _ _ _ i len (Or.inr ⟨rfl, rfl⟩) hd h
      · rename_i hop
        split at hd
        · rename_i hop89
          cases hp : parseRM r 3 (decide ((r 1).toNat % 2 = 1)) with
          | none => simp [hp] at hd
          | some p =>
            have hp1 := parseRM_len_pos r 3 (decide ((r 1).toNat % 2 = 1)) p hp
            rw [hp] at hd
            try simp only [] at hd
            by_cases hmod : p.modBits = 3
            · rw [ite_eq_left hmod] at hd
              simp only [Option.some.injEq, Prod.mk.injEq] at hd
              obtain ⟨hi, hlen⟩ := hd
              have hlen' : len = 3 + p.len := hlen.symm
              have h0 : r 0 = r' 0 := h 0 (by omega)
              have h1 : r 1 = r' 1 := h 1 (by omega)
              have h2 : r 2 = r' 2 := h 2 (by omega)
              have hpm : parseRM r' 3 (decide ((r 1).toNat % 2 = 1)) = some p :=
                parseRM_congr_upto r r' 3 (decide ((r 1).toNat % 2 = 1)) p hp (fun j hj => h j (by omega))
              rw [show (r' 0).toNat = 0x66 from by rw [← h0]; exact hb]
              try simp only []
              rw [show (r' 1).toNat = (r 1).toNat from by rw [← h1]]
              try simp only []
              rw [ite_eq_left hrex]
              rw [show (r' 2).toNat = (r 2).toNat from by rw [← h2]]
              rw [ite_eq_right hop]
              rw [ite_eq_left hop89]
              rw [hpm]
              try simp only []
              rw [ite_eq_left hmod]
              rw [← hi, hlen']
            · rw [ite_eq_right hmod] at hd
              cases hb2 : baseOfRM p.rm with
              | none => simp [hb2] at hd
              | some bd =>
                obtain ⟨base, disp⟩ := bd
                simp only [hb2, Option.some.injEq, Prod.mk.injEq] at hd
                obtain ⟨hi, hlen⟩ := hd
                have hlen' : len = 3 + p.len := hlen.symm
                have h0 : r 0 = r' 0 := h 0 (by omega)
                have h1 : r 1 = r' 1 := h 1 (by omega)
                have h2 : r 2 = r' 2 := h 2 (by omega)
                have hpm : parseRM r' 3 (decide ((r 1).toNat % 2 = 1)) = some p :=
                  parseRM_congr_upto r r' 3 (decide ((r 1).toNat % 2 = 1)) p hp (fun j hj => h j (by omega))
                rw [show (r' 0).toNat = 0x66 from by rw [← h0]; exact hb]
                try simp only []
                rw [show (r' 1).toNat = (r 1).toNat from by rw [← h1]]
                try simp only []
                rw [ite_eq_left hrex]
                rw [show (r' 2).toNat = (r 2).toNat from by rw [← h2]]
                rw [ite_eq_right hop]
                rw [ite_eq_left hop89]
                rw [hpm]
                try simp only []
                rw [ite_eq_right hmod]
                rw [hb2]
                rw [← hi, hlen']
        · rename_i hop89
          split at hd
          · rename_i hop8b
            cases hp : parseRM r 3 (decide ((r 1).toNat % 2 = 1)) with
            | none => simp [hp] at hd
            | some p =>
              have hp1 := parseRM_len_pos r 3 (decide ((r 1).toNat % 2 = 1)) p hp
              rw [hp] at hd
              try simp only [] at hd
              by_cases hmod : p.modBits = 3
              · rw [ite_eq_left hmod] at hd
                simp at hd
              · rw [ite_eq_right hmod] at hd
                cases hb2 : baseOfRM p.rm with
                | none => simp [hb2] at hd
                | some bd =>
                  obtain ⟨base, disp⟩ := bd
                  simp only [hb2, Option.some.injEq, Prod.mk.injEq] at hd
                  obtain ⟨hi, hlen⟩ := hd
                  have hlen' : len = 3 + p.len := hlen.symm
                  have h0 : r 0 = r' 0 := h 0 (by omega)
                  have h1 : r 1 = r' 1 := h 1 (by omega)
                  have h2 : r 2 = r' 2 := h 2 (by omega)
                  have hpm : parseRM r' 3 (decide ((r 1).toNat % 2 = 1)) = some p :=
                    parseRM_congr_upto r r' 3 (decide ((r 1).toNat % 2 = 1)) p hp (fun j hj => h j (by omega))
                  rw [show (r' 0).toNat = 0x66 from by rw [← h0]; exact hb]
                  try simp only []
                  rw [show (r' 1).toNat = (r 1).toNat from by rw [← h1]]
                  try simp only []
                  rw [ite_eq_left hrex]
                  rw [show (r' 2).toNat = (r 2).toNat from by rw [← h2]]
                  rw [ite_eq_right hop]
                  rw [ite_eq_right hop89]
                  rw [ite_eq_left hop8b]
                  rw [hpm]
                  try simp only []
                  rw [ite_eq_right hmod]
                  rw [hb2]
                  rw [← hi, hlen']
          · simp at hd
    · rename_i hrex
      split at hd
      · rename_i hb1
        have hlen3 : 3 ≤ len := decodeSSE_len_ge3 r 2 0x66 false false false false i len hd
        have h0 : r 0 = r' 0 := h 0 (by omega)
        have h1 : r 1 = r' 1 := h 1 (by omega)
        rw [show (r' 0).toNat = 0x66 from by rw [← h0]; exact hb]
        try simp only []
        rw [show (r' 1).toNat = (r 1).toNat from by rw [← h1]]
        try simp only []
        rw [ite_eq_right hrex]
        rw [ite_eq_left hb1]
        exact decodeSSE_congr_upto r r' 2 0x66 false false false false i len (Or.inl ⟨rfl, rfl⟩) hd h
      · rename_i hb1
        split at hd
        · rename_i hb89
          cases hp : parseRM r 2 false with
          | none => simp [hp] at hd
          | some p =>
            have hp1 := parseRM_len_pos r 2 false p hp
            rw [hp] at hd
            try simp only [] at hd
            by_cases hmod : p.modBits = 3
            · rw [ite_eq_left hmod] at hd
              simp only [Option.some.injEq, Prod.mk.injEq] at hd
              obtain ⟨hi, hlen⟩ := hd
              have hlen' : len = 2 + p.len := hlen.symm
              have h0 : r 0 = r' 0 := h 0 (by omega)
              have h1 : r 1 = r' 1 := h 1 (by omega)
              have hpm : parseRM r' 2 false = some p :=
                parseRM_congr_upto r r' 2 false p hp (fun j hj => h j (by omega))
              rw [show (r' 0).toNat = 0x66 from by rw [← h0]; exact hb]
              try simp only []
              rw [show (r' 1).toNat = (r 1).toNat from by rw [← h1]]
              try simp only []
              rw [ite_eq_right hrex]
              rw [ite_eq_right hb1]
              rw [ite_eq_left hb89]
              rw [hpm]
              try simp only []
              rw [ite_eq_left hmod]
              rw [← hi, hlen']
            · rw [ite_eq_right hmod] at hd
              cases hb2 : baseOfRM p.rm with
              | none => simp [hb2] at hd
              | some bd =>
                obtain ⟨base, disp⟩ := bd
                simp only [hb2, Option.some.injEq, Prod.mk.injEq] at hd
                obtain ⟨hi, hlen⟩ := hd
                have hlen' : len = 2 + p.len := hlen.symm
                have h0 : r 0 = r' 0 := h 0 (by omega)
                have h1 : r 1 = r' 1 := h 1 (by omega)
                have hpm : parseRM r' 2 false = some p :=
                  parseRM_congr_upto r r' 2 false p hp (fun j hj => h j (by omega))
                rw [show (r' 0).toNat = 0x66 from by rw [← h0]; exact hb]
                try simp only []
                rw [show (r' 1).toNat = (r 1).toNat from by rw [← h1]]
                try simp only []
                rw [ite_eq_right hrex]
                rw [ite_eq_right hb1]
                rw [ite_eq_left hb89]
                rw [hpm]
                try simp only []
                rw [ite_eq_right hmod]
                rw [hb2]
                rw [← hi, hlen']
        · rename_i hb89
          split at hd
          · rename_i hb8b
            cases hp : parseRM r 2 false with
            | none => simp [hp] at hd
            | some p =>
              have hp1 := parseRM_len_pos r 2 false p hp
              rw [hp] at hd
              try simp only [] at hd
              by_cases hmod : p.modBits = 3
              · rw [ite_eq_left hmod] at hd
                simp at hd
              · rw [ite_eq_right hmod] at hd
                cases hb2 : baseOfRM p.rm with
                | none => simp [hb2] at hd
                | some bd =>
                  obtain ⟨base, disp⟩ := bd
                  simp only [hb2, Option.some.injEq, Prod.mk.injEq] at hd
                  obtain ⟨hi, hlen⟩ := hd
                  have hlen' : len = 2 + p.len := hlen.symm
                  have h0 : r 0 = r' 0 := h 0 (by omega)
                  have h1 : r 1 = r' 1 := h 1 (by omega)
                  have hpm : parseRM r' 2 false = some p :=
                    parseRM_congr_upto r r' 2 false p hp (fun j hj => h j (by omega))
                  rw [show (r' 0).toNat = 0x66 from by rw [← h0]; exact hb]
                  try simp only []
                  rw [show (r' 1).toNat = (r 1).toNat from by rw [← h1]]
                  try simp only []
                  rw [ite_eq_right hrex]
                  rw [ite_eq_right hb1]
                  rw [ite_eq_right hb89]
                  rw [ite_eq_left hb8b]
                  rw [hpm]
                  try simp only []
                  rw [ite_eq_right hmod]
                  rw [hb2]
                  rw [← hi, hlen']
          · simp at hd

  · rename_i hb
    try dsimp only at hd
    split at hd
    · rename_i hrex
      split at hd
      · rename_i hop
        have hlen3 : 3 ≤ len := decodeSSE_len_ge3 r 3 0xF2 true _ _ _ i len hd
        have h0 : r 0 = r' 0 := h 0 (by omega)
        have h1 : r 1 = r' 1 := h 1 (by omega)
        have h2 : r 2 = r' 2 := h 2 (by omega)
        rw [show (r' 0).toNat = 0xF2 from by rw [← h0]; exact hb]
        try simp only []
        rw [show (r' 1).toNat = (r 1).toNat from by rw [← h1]]
        try simp only []
        rw [ite_eq_left hrex]
        rw [show (r' 2).toNat = (r 2).toNat from by rw [← h2]]
        rw [ite_eq_left hop]
        exact decodeSSE_congr_upto r r' 3 0xF2 true _ _ _ i len (Or.inr ⟨rfl, rfl⟩) hd h
      · simp at hd
    · rename_i hrex
      split at hd
      · rename_i hb1
        have hlen3 : 3 ≤ len := decodeSSE_len_ge3 r 2 0xF2 false false false false i len hd
        have h0 : r 0 = r' 0 := h 0 (by omega)
        have h1 : r 1 = r' 1 := h 1 (by omega)
        rw [show (r' 0).toNat = 0xF2 from by rw [← h0]; exact hb]
        try simp only []
        rw [show (r' 1).toNat = (r 1).toNat from by rw [← h1]]
        try simp only []
        rw [ite_eq_right hrex]
        rw [ite_eq_left hb1]
        exact decodeSSE_congr_upto r r' 2 0xF2 false false false false i len (Or.inl ⟨rfl, rfl⟩) hd h
      · simp at hd

  · rename_i hb
    try dsimp only at hd
    split at hd
    · rename_i hrex
      split at hd
      · rename_i hop
        have hlen3 : 3 ≤ len := decodeSSE_len_ge3 r 3 0xF3 true _ _ _ i len hd
        have h0 : r 0 = r' 0 := h 0 (by omega)
        have h1 : r 1 = r' 1 := h 1 (by omega)
        have h2 : r 2 = r' 2 := h 2 (by omega)
        rw [show (r' 0).toNat = 0xF3 from by rw [← h0]; exact hb]
        try simp only []
        rw [show (r' 1).toNat = (r 1).toNat from by rw [← h1]]
        try simp only []
        rw [ite_eq_left hrex]
        rw [show (r' 2).toNat = (r 2).toNat from by rw [← h2]]
        rw [ite_eq_left hop]
        exact decodeSSE_congr_upto r r' 3 0xF3 true _ _ _ i len (Or.inr ⟨rfl, rfl⟩) hd h
      · simp at hd
    · rename_i hrex
      split at hd
      · rename_i hb1
        have hlen3 : 3 ≤ len := decodeSSE_len_ge3 r 2 0xF3 false false false false i len hd
        have h0 : r 0 = r' 0 := h 0 (by omega)
        have h1 : r 1 = r' 1 := h 1 (by omega)
        rw [show (r' 0).toNat = 0xF3 from by rw [← h0]; exact hb]
        try simp only []
        rw [show (r' 1).toNat = (r 1).toNat from by rw [← h1]]
        try simp only []
        rw [ite_eq_right hrex]
        rw [ite_eq_left hb1]
        exact decodeSSE_congr_upto r r' 2 0xF3 false false false false i len (Or.inl ⟨rfl, rfl⟩) hd h
      · simp at hd

  · rename_i hb
    try dsimp only at hd
    split at hd
    · rename_i hrex
      have hl := decodeRex_len_ge1 r _ _ _ i len hd
      have h1 : r 0 = r' 0 := h 0 (by omega)
      rw [show (r' 0).toNat = (r 0).toNat from by rw [← h1]]
      try simp only []
      rw [ite_eq_left hrex]
      exact decodeRex_congr_upto r r' _ _ _ i len hd h
    · simp at hd

/-- `rexBits` reads only the first byte. -/
theorem rexBits_congr (r r' : Nat → BitVec 8) (h : r 0 = r' 0) : rexBits r = rexBits r' := by
  unfold rexBits; rw [h]

/-- The opcode is the first byte or the second. -/
theorem rexBits_off_le (r : Nat → BitVec 8) : (rexBits r).1 ≤ 1 := by
  unfold rexBits; dsimp only; split <;> simp

/-- The reported length covers the operand, and only bytes below it are read. -/
theorem memFormOfOpcode_congr_upto (r r' : Nat → BitVec 8) (opcode : Nat) (rexW : Bool)
    (ext reg base : Nat) (disp : BitVec 64) (next : Nat) (i : X64Insn) (len : Nat)
    (hd : memFormOfOpcode r opcode rexW ext reg base disp next = some (i, len)) :
    next ≤ len ∧ ((∀ j, j < len → r j = r' j) →
      memFormOfOpcode r' opcode rexW ext reg base disp next = some (i, len)) := by
  unfold memFormOfOpcode at hd ⊢
  split at hd
  · simp_all
  · simp_all
  · split at hd
    · rename_i hext
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      refine ⟨by omega, fun h => ?_⟩
      rw [imm8_congr r' r next (fun j hj => (h j (by omega)).symm)]
      simp [hext, hd]
    · simp at hd
  · split at hd
    · rename_i hW
      split at hd
      · rename_i hext
        simp only [Option.some.injEq, Prod.mk.injEq] at hd
        refine ⟨by omega, fun h => ?_⟩
        rw [imm32_congr r' r next (fun j hj => (h j (by omega)).symm)]
        simp [hW, hext, hd]
      · simp at hd
    · simp at hd
  · simp at hd

/-- The opcodes of `memFormOfOpcode`; all but `80` need REX.W. -/
theorem memFormOfOpcode_opcode (r : Nat → BitVec 8) (opcode : Nat) (rexW : Bool)
    (ext reg base : Nat) (disp : BitVec 64) (next : Nat) (x : X64Insn × Nat)
    (hd : memFormOfOpcode r opcode rexW ext reg base disp next = some x) :
    opcode = 0x80 ∨ rexW = true ∧ (opcode = 0x3B ∨ opcode = 0x39 ∨ opcode = 0xC7) := by
  unfold memFormOfOpcode at hd
  split at hd <;> simp_all

/-- `decodeMemForm` reads only the bytes below the length it reports. -/
theorem decodeMemForm_congr_upto (r r' : Nat → BitVec 8) (i : X64Insn) (len : Nat)
    (hd : decodeMemForm r = some (i, len))
    (h : ∀ j, j < len → r j = r' j) :
    decodeMemForm r' = some (i, len) := by
  unfold decodeMemForm at hd
  have hoff := rexBits_off_le r
  obtain ⟨⟨off, rexW, rexR, rexX, rexB⟩, hrex⟩ : ∃ x, rexBits r = x := ⟨_, rfl⟩
  rw [hrex] at hd hoff
  dsimp only at hd hoff
  split at hd
  · simp at hd
  · rename_i hX
    cases hp : parseRM r (off + 1) rexB with
    | none => simp [hp] at hd
    | some p =>
      cases hb : baseOfRM p.rm with
      | none => simp [hp, hb] at hd
      | some bd =>
        obtain ⟨base, disp⟩ := bd
        simp only [hp, hb] at hd
        split at hd
        · simp at hd
        rename_i hbase
        obtain ⟨hlen, hc⟩ := memFormOfOpcode_congr_upto r r' _ _ _ _ _ _ _ i len hd
        have hrex' : rexBits r' = (off, rexW, rexR, rexX, rexB) := by
          rw [← hrex]; exact (rexBits_congr r r' (h 0 (by omega))).symm
        have hp' : parseRM r' (off + 1) rexB = some p :=
          parseRM_congr_upto r r' (off + 1) rexB p hp (fun j hj => h j (by omega))
        have hop : r' off = r off := (h off (by omega)).symm
        unfold decodeMemForm
        rw [hrex']
        dsimp only
        rw [ite_eq_right hX]
        simp only [hp', hb, hop]
        rw [ite_eq_right hbase]
        exact hc h

/-- An operand with a base register is not of the register form. -/
theorem parseRM_base_modBits (r : Nat → BitVec 8) (off : Nat) (rexB : Bool) (p : ParsedRM)
    (base : Nat) (disp : BitVec 64) (hp : parseRM r off rexB = some p)
    (hb : baseOfRM p.rm = some (base, disp)) : p.modBits ≠ 3 := by
  intro h3
  unfold parseRM at hp
  dsimp only at hp
  split at hp
  · simp only [Option.some.injEq] at hp
    subst hp
    simp [baseOfRM] at hb
  · rename_i hne
    repeat' split at hp
    all_goals first
      | (simp only [Option.some.injEq] at hp; subst hp; exact hne h3)
      | simp at hp

/-- `decodeRex` rejects the opcodes of `decodeMemForm` with an operand in memory. -/
theorem decodeRex_memForm (r : Nat → BitVec 8) (rexW rexR rexB : Bool) (p : ParsedRM)
    (base : Nat) (disp : BitVec 64) (hp : parseRM r 2 rexB = some p)
    (hb : baseOfRM p.rm = some (base, disp))
    (hop : (r 1).toNat = 0x80 ∨ (r 1).toNat = 0x3B ∨ (r 1).toNat = 0x39 ∨ (r 1).toNat = 0xC7) :
    decodeRex r rexW rexR rexB = none := by
  have h3 := parseRM_base_modBits r 2 rexB p base disp hp hb
  rcases hop with h | h | h | h <;> simp only [decodeRex, h]
  simp only [binopReg, hp]
  simp [h3]

/-- The forms that `decodeMemForm` accepts are rejected by `decodeNoRex`, so the
decoder gives no old encoding a new meaning. -/
theorem decodeNoRex_of_decodeMemForm (r : Nat → BitVec 8) (x : X64Insn × Nat)
    (hd : decodeMemForm r = some x) : decodeNoRex r = none := by
  unfold decodeMemForm rexBits at hd
  by_cases hR : 0x40 ≤ (r 0).toNat ∧ (r 0).toNat ≤ 0x4F
  · have hR' : (decide (0x40 ≤ (r 0).toNat) && decide ((r 0).toNat ≤ 0x4F)) = true := by
      simp [hR]
    simp only [hR', ite_true] at hd
    split at hd
    · simp at hd
    · split at hd
      · rename_i p hp
        split at hd
        · rename_i base disp hb
          split at hd
          · simp at hd
          have hop := memFormOfOpcode_opcode _ _ _ _ _ _ _ _ _ hd
          have hop' : (r 1).toNat = 0x80 ∨ (r 1).toNat = 0x3B ∨ (r 1).toNat = 0x39 ∨
              (r 1).toNat = 0xC7 := by tauto
          obtain ⟨b, hb0⟩ : ∃ b, (r 0).toNat = b := ⟨_, rfl⟩
          rw [hb0] at hR hp
          obtain ⟨h1, h2⟩ := hR
          interval_cases b <;> simp only [decodeNoRex, hb0] <;>
            exact decodeRex_memForm r _ _ _ p base disp hp hb hop'
        · simp at hd
      · simp at hd
  · have hR' : (decide (0x40 ≤ (r 0).toNat) && decide ((r 0).toNat ≤ 0x4F)) = false := by
      simpa using hR
    simp only [hR', Bool.false_eq_true, ite_false] at hd
    split at hd
    · split at hd
      · split at hd
        · simp at hd
        have hop := memFormOfOpcode_opcode _ _ _ _ _ _ _ _ _ hd
        have h : (r 0).toNat = 0x80 := by simpa using hop
        simp only [decodeNoRex, h]
        rfl
      · simp at hd
    · simp at hd

/-! ## The moves and `lea` with an index register -/

/-- The reported length covers the indexed operand, and only bytes below it are read. -/
theorem parseIndexed_congr_upto (r r' : Nat → BitVec 8) (off : Nat) (rexX rexB : Bool)
    (index : Nat × Nat) (base : Nat) (disp : BitVec 64) (len : Nat)
    (hd : parseIndexed r off rexX rexB = some (index, base, disp, len)) :
    2 ≤ len ∧ ((∀ j, j < off + len → r j = r' j) →
      parseIndexed r' off rexX rexB = some (index, base, disp, len)) := by
  have hlen : 2 ≤ len := by
    unfold parseIndexed at hd
    dsimp only at hd
    split_ifs at hd <;> simp only [Option.some.injEq, Prod.mk.injEq] at hd <;> omega
  refine ⟨hlen, fun h => ?_⟩
  have h0 := h off (by omega)
  have h1 := h (off + 1) (by omega)
  unfold parseIndexed at hd ⊢
  dsimp only at hd ⊢
  rw [← h0, ← h1]
  by_cases c1 : (r off).toNat % 8 ≠ 4 ∨ (r (off + 1)).toNat / 8 % 8 = 4
  · rw [ite_eq_left c1] at hd
    simp at hd
  rw [ite_eq_right c1] at hd ⊢
  by_cases c2 : (r off).toNat / 64 = 0
  · rw [ite_eq_left c2] at hd ⊢
    exact hd
  rw [ite_eq_right c2] at hd ⊢
  by_cases c3 : (r off).toNat / 64 = 1
  · rw [ite_eq_left c3] at hd ⊢
    have hl : len = 3 := by
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      omega
    rw [imm8_congr r' r (off + 2) (fun j hj => (h j (by omega)).symm)]
    exact hd
  rw [ite_eq_right c3] at hd ⊢
  by_cases c4 : (r off).toNat / 64 = 2
  · rw [ite_eq_left c4] at hd ⊢
    have hl : len = 6 := by
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      omega
    rw [imm32_congr r' r (off + 2) (fun j hj => (h j (by omega)).symm)]
    exact hd
  · rw [ite_eq_right c4] at hd
    simp at hd

/-- `parseRM` rejects an operand with an index register. -/
theorem parseRM_of_parseIndexed (r : Nat → BitVec 8) (off : Nat) (rexX rexB rexB' : Bool)
    (x : (Nat × Nat) × Nat × BitVec 64 × Nat) (hd : parseIndexed r off rexX rexB = some x) :
    parseRM r off rexB' = none := by
  unfold parseIndexed at hd
  dsimp only at hd
  have hm : (r off).toNat < 256 := (r off).isLt
  by_cases h4 : (r off).toNat % 8 ≠ 4 ∨ (r (off + 1)).toNat / 8 % 8 = 4
  · simp [h4] at hd
  · rw [ite_eq_right h4] at hd
    have h3 : (r off).toNat / 64 ≠ 3 := by
      intro h3
      simp [h3] at hd
    have ha : (r off).toNat % 8 = 4 := by omega
    have hb : (r (off + 1)).toNat / 8 % 8 ≠ 4 := by omega
    unfold parseRM
    dsimp only
    rw [ite_eq_right h3, ite_eq_left ha, ite_eq_left hb]

/-- What `decodeAddrForm` accepts: an opcode of `addrOpOfOpcode`, and an operand with an index
register, or an operand of `lea` with a base register. -/
theorem decodeAddrForm_eq_some (r : Nat → BitVec 8) (x : X64Insn × Nat)
    (hd : decodeAddrForm r = some x) :
    ∃ off rexW rexR rexX rexB op, rexBits r = (off, rexW, rexR, rexX, rexB) ∧
      addrOpOfOpcode (r off).toNat rexW
        ((if rexR then 8 else 0) + (r (off + 1)).toNat / 8 % 8) = some op ∧
      ((∃ index base disp len, parseIndexed r (off + 1) rexX rexB = some (index, base, disp, len) ∧
          x = (.addr op (some index) base disp, off + 1 + len)) ∨
       (∃ dst p base disp, op = .lea dst ∧ parseIndexed r (off + 1) rexX rexB = none ∧
          parseRM r (off + 1) rexB = some p ∧ baseOfRM p.rm = some (base, disp) ∧
          rexX = false ∧ x = (.addr (.lea dst) none base disp, off + 1 + p.len))) := by
  unfold decodeAddrForm at hd
  obtain ⟨⟨off, rexW, rexR, rexX, rexB⟩, hrex⟩ : ∃ x, rexBits r = x := ⟨_, rfl⟩
  rw [hrex] at hd
  dsimp only at hd
  cases hop : addrOpOfOpcode (r off).toNat rexW
      ((if rexR then 8 else 0) + (r (off + 1)).toNat / 8 % 8) with
  | none => simp [hop] at hd
  | some op =>
    refine ⟨off, rexW, rexR, rexX, rexB, op, hrex, hop, ?_⟩
    rw [hop] at hd
    dsimp only at hd
    cases hi : parseIndexed r (off + 1) rexX rexB with
    | some y =>
      obtain ⟨index, base, disp, len⟩ := y
      rw [hi] at hd
      exact Or.inl ⟨index, base, disp, len, rfl, (Option.some.inj hd).symm⟩
    | none =>
      rw [hi] at hd
      dsimp only at hd
      cases op with
      | lea dst =>
        cases hp : parseRM r (off + 1) rexB with
        | none => simp [hp] at hd
        | some p =>
          cases hb : baseOfRM p.rm with
          | none => simp [hp, hb] at hd
          | some bd =>
            obtain ⟨base, disp⟩ := bd
            simp only [hp, hb] at hd
            cases rexX with
            | true => simp at hd
            | false => exact Or.inr ⟨dst, p, base, disp, rfl, rfl, rfl, hb, rfl, by simpa using hd.symm⟩
      | _ => simp at hd

/-- `decodeAddrForm` reads only the bytes below the length it reports. -/
theorem decodeAddrForm_congr_upto (r r' : Nat → BitVec 8) (i : X64Insn) (len : Nat)
    (hd : decodeAddrForm r = some (i, len)) (h : ∀ j, j < len → r j = r' j) :
    decodeAddrForm r' = some (i, len) := by
  obtain ⟨off, rexW, rexR, rexX, rexB, op, hrex, hop, hx⟩ := decodeAddrForm_eq_some r _ hd
  rcases hx with ⟨index, base, disp, n, hi, hx⟩ | ⟨dst, p, base, disp, hl, hi, hp, hb, hX, hx⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
    obtain ⟨hn, hc⟩ := parseIndexed_congr_upto r r' (off + 1) rexX rexB index base disp n hi
    have hrex' := (rexBits_congr r r' (h 0 (by omega))).symm.trans hrex
    unfold decodeAddrForm
    rw [hrex']
    dsimp only
    rw [← h off (by omega), ← h (off + 1) (by omega), hop]
    dsimp only
    rw [hc h]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
    subst hl hX
    have hp1 := parseRM_len_pos r (off + 1) rexB p hp
    have hrex' := (rexBits_congr r r' (h 0 (by omega))).symm.trans hrex
    have hp' : parseRM r' (off + 1) rexB = some p :=
      parseRM_congr_upto r r' (off + 1) rexB p hp (fun j hj => h j (by omega))
    have hi' : parseIndexed r' (off + 1) false rexB = none := by
      cases hq : parseIndexed r' (off + 1) false rexB with
      | none => rfl
      | some y =>
        rw [parseRM_of_parseIndexed r' (off + 1) false rexB rexB y hq] at hp'
        simp at hp'
    unfold decodeAddrForm
    rw [hrex']
    dsimp only
    rw [← h off (by omega), ← h (off + 1) (by omega), hop]
    simp only [hi', hp', hb, Bool.false_eq_true, ite_false]

/-- The opcodes of `addrOpOfOpcode`; `lea` needs REX.W. -/
theorem addrOpOfOpcode_opcode (opcode : Nat) (rexW : Bool) (reg : Nat) (op : X64AddrOp)
    (hd : addrOpOfOpcode opcode rexW reg = some op) :
    opcode = 0x8B ∨ opcode = 0x89 ∨ opcode = 0x8D ∧ rexW = true := by
  unfold addrOpOfOpcode at hd
  split at hd <;> simp_all

/-- `lea` has the opcode `8D`. -/
theorem addrOpOfOpcode_lea (opcode : Nat) (rexW : Bool) (reg dst : Nat)
    (hd : addrOpOfOpcode opcode rexW reg = some (.lea dst)) : opcode = 0x8D := by
  unfold addrOpOfOpcode at hd
  split at hd
  · split at hd <;> simp at hd
  · split at hd <;> simp at hd
  · rfl
  · simp at hd

/-- The forms that `decodeAddrForm` accepts are rejected by `decodeNoRex`. -/
theorem decodeNoRex_of_decodeAddrForm (r : Nat → BitVec 8) (x : X64Insn × Nat)
    (hd : decodeAddrForm r = some x) : decodeNoRex r = none := by
  obtain ⟨off, rexW, rexR, rexX, rexB, op, hrex, hop, hx⟩ := decodeAddrForm_eq_some r _ hd
  have hopc := addrOpOfOpcode_opcode _ _ _ _ hop
  by_cases hR : 0x40 ≤ (r 0).toNat ∧ (r 0).toNat ≤ 0x4F
  · have hR' : (decide (0x40 ≤ (r 0).toNat) && decide ((r 0).toNat ≤ 0x4F)) = true := by
      simp [hR]
    have hoff : off = 1 := by
      unfold rexBits at hrex
      simp only [hR', ite_true, Prod.mk.injEq] at hrex
      exact hrex.1.symm
    subst hoff
    -- what `decodeRex` does with these opcodes
    have key : ∀ W R, decodeRex r W R rexB = none := by
      intro W R
      rcases hx with ⟨index, base, disp, n, hi, -⟩ | ⟨dst, p, base, disp, hl, -, hp, hb, -, -⟩
      · have hp := parseRM_of_parseIndexed r 2 rexX rexB rexB _ hi
        rcases hopc with h | h | h <;> simp [decodeRex, h, hp]
      · subst hl
        have h := addrOpOfOpcode_lea _ _ _ _ hop
        have hp' : parseRM r 2 rexB = some p := hp
        have hnr : ∀ d, p.rm ≠ .zm none .ripBase d := by
          intro d he
          simp [he, baseOfRM] at hb
        simp only [decodeRex, h, hp']
    have hB : rexB = decide ((r 0).toNat % 2 = 1) := by
      unfold rexBits at hrex
      simp only [hR', ite_true, Prod.mk.injEq] at hrex
      exact hrex.2.2.2.2.symm
    rw [hB] at key
    obtain ⟨b, hb0⟩ : ∃ b, (r 0).toNat = b := ⟨_, rfl⟩
    rw [hb0] at hR key
    obtain ⟨h1, h2⟩ := hR
    interval_cases b <;> simp only [decodeNoRex, hb0] <;> exact key _ _
  · have hR' : (decide (0x40 ≤ (r 0).toNat) && decide ((r 0).toNat ≤ 0x4F)) = false := by
      simpa using hR
    have hr : (0, false, false, false, false) = (off, rexW, rexR, rexX, rexB) := by
      rw [← hrex]
      unfold rexBits
      simp only [hR', Bool.false_eq_true, ite_false]
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hr
    rcases hx with ⟨index, base, disp, n, hi, -⟩ | ⟨dst, p, base, disp, hl, -⟩
    · have hp : parseRM r 1 false = none := parseRM_of_parseIndexed r 1 false false false _ hi
      rcases hopc with h | h | h
      · simp [decodeNoRex, h, hp]
      · simp [decodeNoRex, h, hp]
      · simp at h
    · subst hl
      have h := addrOpOfOpcode_lea _ _ _ _ hop
      rw [h] at hop
      simp [addrOpOfOpcode] at hop

/-- The forms that `decodeAddrForm` accepts are rejected by `decodeMemForm`. -/
theorem decodeMemForm_of_decodeAddrForm (r : Nat → BitVec 8) (x : X64Insn × Nat)
    (hd : decodeAddrForm r = some x) : decodeMemForm r = none := by
  obtain ⟨off, rexW, rexR, rexX, rexB, op, hrex, hop, hx⟩ := decodeAddrForm_eq_some r _ hd
  unfold decodeMemForm
  rw [hrex]
  dsimp only
  split
  · rfl
  rcases hx with ⟨index, base, disp, n, hi, -⟩ | ⟨dst, p, base, disp, hl, -, hp, hb, -, -⟩
  · rw [parseRM_of_parseIndexed r (off + 1) rexX rexB rexB _ hi]
  · subst hl
    have h := addrOpOfOpcode_lea _ _ _ _ hop
    simp only [hp, hb, h, memFormOfOpcode, ite_self]

/-- Two readers agreeing on the bytes a decoded instruction consumes decode
the same instruction. -/
theorem decodeForm_congr_upto (r r' : Nat → BitVec 8) (i : X64Insn) (len : Nat)
    (hd : decodeForm r = some (i, len))
    (h : ∀ j, j < len → r j = r' j) :
    decodeForm r' = some (i, len) := by
  unfold decodeForm at hd ⊢
  cases hn : decodeNoRex r with
  | some result =>
    rw [hn] at hd
    have hres : result = (i, len) := Option.some.inj hd
    subst hres
    rw [decodeNoRex_congr_upto r r' i len hn h]
  | none =>
    rw [hn] at hd
    dsimp only at hd ⊢
    cases hn2 : decodeMemForm r with
    | some result =>
      rw [hn2] at hd
      have hres : result = (i, len) := Option.some.inj hd
      subst hres
      have hm := decodeMemForm_congr_upto r r' i len hn2 h
      rw [decodeNoRex_of_decodeMemForm r' _ hm, hm]
    | none =>
      rw [hn2] at hd
      have hm := decodeAddrForm_congr_upto r r' i len hd h
      rw [decodeNoRex_of_decodeAddrForm r' _ hm, decodeMemForm_of_decodeAddrForm r' _ hm]
      exact hm

/-- Two readers agreeing on the bytes a decoded instruction consumes decode
the same instruction. -/
theorem decode_congr_upto (r r' : Nat → BitVec 8) (i : X64Insn) (len : Nat)
    (hd : decode r = some (i, len))
    (h : ∀ j, j < len → r j = r' j) :
    decode r' = some (i, len) := by
  rw [decode_eq_some] at hd ⊢
  refine ⟨decodeForm_congr_upto r r' i len hd.1 h, hd.2.1, hd.2.2.trans ?_⟩
  exact List.map_congr_left fun j hj => h j (List.mem_range.mp hj)

end Flapjack.Compiler.Encoders.X64
