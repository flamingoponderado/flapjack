module

public import Flapjack.Compiler.Backend.LabAddr
public import Flapjack.Compiler.Backend.LabFuse.Proofs.Places

@[expose] public section

/-!
# The code after the pass, line by line, and the positions in it

`CodeTo` says how the new code comes from the old one: each line has one line in the new code.
At a position `At` says what both have from there on, what is postponed there and which registers are
dead.
-/

namespace Flapjack.Compiler.Backend.LabAddr

open Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Backend.LabSem
open Flapjack.Compiler.Backend.LabFuse
open Flapjack.Compiler.Encoders.Asm Flapjack

variable {width : Nat} [NeZero width]

/-! ## The relation -/

/-- The new lines, with `pending` postponed before the first of them. -/
inductive LinesTo (config : AsmConfigExact width) (claims : Claims) :
    Pending width → List (CodeLine width) → List (CodeLine width) → Prop
  | nil : LinesTo config claims [] [] []
  | step {postpone : Bool} {pending rest : Pending width} {line line' : CodeLine width}
      {lines lines' : List (CodeLine width)} :
      stepLine config claims postpone pending line (linesDead claims lines) = some (line', rest) →
      LinesTo config claims rest lines lines' →
      LinesTo config claims pending (line :: lines) (line' :: lines')

inductive CodeTo (config : AsmConfigExact width) (claims : Claims) :
    LabProgHOL width → LabProgHOL width → Prop
  | nil : CodeTo config claims [] []
  | cons (k : Nat) {lines lines' : List (CodeLine width)} {rest rest' : LabProgHOL width} :
      LinesTo config claims [] lines lines' → CodeTo config claims rest rest' →
      CodeTo config claims (⟨k, lines⟩ :: rest) (⟨k, lines'⟩ :: rest')

variable {config : AsmConfigExact width} {claims : Claims}

theorem LinesTo.refl (lines : List (CodeLine width)) : LinesTo config claims [] lines lines := by
  induction lines with
  | nil => exact .nil
  | cons line lines ih => exact .step (postpone := false) rfl ih

theorem annotate_cons (line : CodeLine width) (lines : List (CodeLine width)) :
    annotate claims (line :: lines) = (line, linesDead claims lines) :: annotate claims lines := by
  have h : ∀ lines : List (CodeLine width),
      (lines.foldr (fun line (acc : List (CodeLine width × Dead) × Dead) =>
        ((line, acc.2) :: acc.1, lineDead claims line acc.2)) ([], 0)).2 = linesDead claims lines := by
    intro lines
    induction lines with
    | nil => rfl
    | cons line lines ih => exact congrArg (lineDead claims line) ih
  simp only [annotate, List.foldr_cons, h]

theorem applyLines_to {pending : Pending width} {choices : List Bool} {lines new : List (CodeLine width)}
    (h : applyLines config claims pending choices (annotate claims lines) = some new) :
    LinesTo config claims pending lines new := by
  induction lines generalizing pending choices new with
  | nil =>
    simp only [annotate, List.foldr_nil, applyLines] at h
    split at h
    · rename_i hp
      obtain rfl := List.isEmpty_iff.mp hp
      obtain rfl := Option.some.inj h
      exact .nil
    · simp at h
  | cons line lines ih =>
    rw [annotate_cons, applyLines] at h
    split at h
    · simp at h
    · rename_i line' rest hs
      obtain ⟨new', h1, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .step hs (ih h1)

theorem addrLines_to (lines : List (CodeLine width)) :
    LinesTo config claims [] lines (addrLines config claims lines) := by
  simp only [addrLines]
  cases h : applyLines config claims [] (decideLines config claims (annotate claims lines) [])
      (annotate claims lines) with
  | none => exact .refl lines
  | some new => exact applyLines_to h

/-- What `stepLine` can do with a line: nothing is postponed and it stays, or it stays although
something is postponed, or it is an instruction that becomes another one. -/
theorem stepLine_cases {postpone : Bool} {pending rest : Pending width} {line line' : CodeLine width}
    {dead : Dead} (h : stepLine config claims postpone pending line dead = some (line', rest)) :
    (pending = [] ∧ rest = [] ∧ line' = line) ∨
    (keepLine claims pending line dead = some rest ∧ line' = line) ∨
    ∃ instruction bytes len, line = .asm (.asmi (.inst instruction)) bytes len ∧
      ((∃ register expr, register < 16 ∧ line' = skipLine ∧
          exprOf (pending.operand (lineDead claims line dead)) instruction = some (register, expr) ∧
          rest = if dead.getLsbD register then
              pending.filter fun entry => entry.1 != register && !dead.getLsbD entry.1
            else (register, expr) ::
              pending.filter fun entry => entry.1 != register && !dead.getLsbD entry.1) ∨
        (∃ operator register source base offset expr, instruction = .mem operator register (.addr base offset) ∧
          pending.operand (lineDead claims line dead) base = some expr ∧
          memLine config operator source (expr.toAddress.plus offset) bytes len = some line' ∧
          ((asmIsLoad operator = true ∧ source = register ∧ pending.advance [register] dead = some rest) ∨
            (asmIsLoad operator = false ∧ pending.advance [] dead = some rest ∧
              pending.operand (lineDead claims line dead) register = some (.copy source)))) ∨
        (∃ register expr,
          exprOf (pending.operand (lineDead claims line dead)) instruction = some (register, expr) ∧
          exprLine config register expr bytes len = some line' ∧
          pending.advance [register] dead = some rest)) := by
  unfold stepLine at h
  split at h
  · rename_i hp
    simp only [Bool.and_eq_true, List.isEmpty_iff, Option.some.injEq, Prod.mk.injEq] at hp h
    exact .inl ⟨hp.1, h.2.symm, h.1.symm⟩
  simp only at h
  split at h
  · split at h
    · rename_i instruction bytes len
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨register, expr⟩, he, h⟩ := h
      simp only at h
      split at h
      · rename_i hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact .inr (.inr ⟨instruction, bytes, len, rfl, .inl ⟨register, expr, hr, h.1.symm, he, h.2.symm⟩⟩)
      · simp at h
    · simp at h
  · split at h
    · rename_i hk
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inr (.inl ⟨hk, rfl⟩)
    · split at h
      · rename_i operator register base offset bytes len _
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨expr, he, h⟩ := h
        refine .inr (.inr ⟨_, bytes, len, rfl, .inr (.inl ?_)⟩)
        split at h
        · rename_i hl
          simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨line1, h1, rest1, h2, rfl, rfl⟩ := h
          exact ⟨operator, register, register, base, offset, expr, rfl, he, h1, .inl ⟨hl, rfl, h2⟩⟩
        · rename_i hl
          split at h
          · rename_i source hsource
            simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨line1, h1, rest1, h2, rfl, rfl⟩ := h
            exact ⟨operator, register, source, base, offset, expr, rfl, he, h1,
              .inr ⟨by simpa using hl, h2, hsource⟩⟩
          · simp at h
      · rename_i instruction bytes len _ _
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨⟨register, expr⟩, he, line1, h1, rest1, h2, rfl, rfl⟩ := h
        exact .inr (.inr ⟨instruction, bytes, len, rfl, .inr (.inr ⟨register, expr, he, h1, h2⟩)⟩)
      · simp at h

/-- The lines that a load, a store or a computation can become. -/
theorem memLine_line {operator : HolMemop} {register : Nat} {address : Address width}
    {bytes : List (BitVec 8)} {len : Nat} {line : CodeLine width}
    (h : memLine config operator register address bytes len = some line) :
    ∃ instruction, line = .asm (.asmi instruction) bytes len ∧ asmOkExact instruction config = true := by
  unfold memLine at h
  split at h
  · split at h
    · rename_i hok; exact ⟨_, (Option.some.inj h).symm, hok⟩
    · simp at h
  · split at h
    · simp only at h
      split at h
      · rename_i hok; exact ⟨_, (Option.some.inj h).symm, hok⟩
      · simp at h
    · simp at h
  · simp at h

theorem exprLine_line {register : Nat} {expr : Expr width} {bytes : List (BitVec 8)} {len : Nat}
    {line : CodeLine width} (h : exprLine config register expr bytes len = some line) :
    ∃ instruction, line = .asm (.asmi instruction) bytes len ∧ asmOkExact instruction config = true := by
  unfold exprLine at h
  split at h
  · simp only at h
    split at h
    · rename_i hok; exact ⟨_, (Option.some.inj h).symm, hok⟩
    · simp at h
  · simp only at h
    split at h
    · rename_i hok; exact ⟨_, (Option.some.inj h).symm, hok⟩
    · simp at h
  · simp at h

/-- A line stays, or an instruction becomes one that `config` accepts. -/
theorem stepLine_line {postpone : Bool} {pending rest : Pending width} {line line' : CodeLine width}
    {dead : Dead} (h : stepLine config claims postpone pending line dead = some (line', rest)) :
    line' = line ∨ (∃ instruction bytes len, line = .asm (.asmi (.inst instruction)) bytes len) ∧
      ∃ instruction bytes len, line' = .asm (.asmi instruction) bytes len ∧
        asmOkExact instruction config = true := by
  rcases stepLine_cases h with ⟨-, -, rfl⟩ | ⟨-, rfl⟩ | ⟨i, bytes, len, rfl, h⟩
  · exact .inl rfl
  · exact .inl rfl
  · refine .inr ⟨⟨i, bytes, len, rfl⟩, ?_⟩
    rcases h with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩
    · exact ⟨_, _, _, rfl, rfl⟩
    · obtain ⟨instruction, rfl, hok⟩ := memLine_line h
      exact ⟨_, _, _, rfl, hok⟩
    · obtain ⟨instruction, rfl, hok⟩ := exprLine_line h
      exact ⟨_, _, _, rfl, hok⟩

theorem stepLine_label {postpone : Bool} {pending rest : Pending width} {line line' : CodeLine width}
    {dead : Dead} (hl : isLabelHOL line = true)
    (h : stepLine config claims postpone pending line dead = some (line', rest)) :
    pending = [] ∧ rest = [] ∧ line' = line := by
  rcases stepLine_cases h with h | ⟨h, -⟩ | ⟨_, _, _, rfl, _⟩
  · exact h
  · cases line with
    | label => simp [keepLine, lineWrites] at h
    | _ => simp [isLabelHOL] at hl
  · simp [isLabelHOL] at hl

theorem stepLine_noLabel {postpone : Bool} {pending rest : Pending width} {line line' : CodeLine width}
    {dead : Dead} (hl : isLabelHOL line = false)
    (h : stepLine config claims postpone pending line dead = some (line', rest)) :
    isLabelHOL line' = false := by
  rcases stepLine_line h with rfl | ⟨_, _, _, _, rfl, _⟩
  · exact hl
  · rfl

/-! ## Positions -/

/-- What both codes have from the position on. -/
def At (config : AsmConfigExact width) (claims : Claims) (code code' : LabProgHOL width)
    (pc : Nat) (pending : Pending width) (dead : Dead) : Prop :=
  ∃ k lines lines' rest rest', dead = linesDead claims lines ∧
    LinesTo config claims pending lines lines' ∧ CodeTo config claims rest rest' ∧
    (∀ n, asmFetchAux (pc + n) code = asmFetchAux n (⟨k, lines⟩ :: rest)) ∧
    (∀ n, asmFetchAux (pc + n) code' = asmFetchAux n (⟨k, lines'⟩ :: rest'))

variable {code code' : LabProgHOL width}

theorem at_start (h : CodeTo config claims code code') : ∃ dead, At config claims code code' 0 [] dead := by
  cases h with
  | nil =>
    refine ⟨_, 0, [], [], [], [], rfl, .nil, .nil, fun n => ?_, fun n => ?_⟩ <;>
      rw [fetch_nil, Nat.zero_add]
  | @cons k lines lines' rest rest' hlines hrest =>
    exact ⟨_, k, lines, lines', rest, rest', rfl, hlines, hrest,
      fun n => by rw [Nat.zero_add], fun n => by rw [Nat.zero_add]⟩

/-- What is at a position: nothing, or a line and what it became. `Same` says that two values agree
except for registers that are postponed or dead. -/
inductive View (config : AsmConfigExact width) (claims : Claims) (code code' : LabProgHOL width)
    (pc : Nat) (Same : Pending width → Dead → Prop) : Prop
  | nothing : asmFetchAux pc code = none → asmFetchAux pc code' = none →
      View config claims code code' pc Same
  | line (postpone : Bool) (line line' : CodeLine width) (pending rest : Pending width) (dead : Dead) :
      isLabelHOL line = false →
      asmFetchAux pc code = some line → asmFetchAux pc code' = some line' →
      stepLine config claims postpone pending line dead = some (line', rest) →
      Same pending (lineDead claims line dead) → At config claims code code' (pc + 1) rest dead →
      View config claims code code' pc Same

private theorem view_lines {Same : Pending width → Dead → Prop} {pc k : Nat}
    {rest rest' : LabProgHOL width} {pending : Pending width} {lines lines' : List (CodeLine width)}
    (hrest : CodeTo config claims rest rest') (hlines : LinesTo config claims pending lines lines')
    (last : (∀ n, asmFetchAux (pc + n) code = asmFetchAux n rest) →
      (∀ n, asmFetchAux (pc + n) code' = asmFetchAux n rest') → Same [] 0 →
      View config claims code code' pc Same)
    (hold : ∀ n, asmFetchAux (pc + n) code = asmFetchAux n (⟨k, lines⟩ :: rest))
    (hnew : ∀ n, asmFetchAux (pc + n) code' = asmFetchAux n (⟨k, lines'⟩ :: rest'))
    (hs : Same pending (linesDead claims lines)) : View config claims code code' pc Same := by
  induction hlines with
  | nil =>
    simp only [fetch_nil] at hold hnew
    exact last hold hnew hs
  | @step postpone pending pending' line line' lines lines' hstep hlines ih =>
    cases hl : isLabelHOL line with
    | true =>
      obtain ⟨rfl, rfl, rfl⟩ := stepLine_label hl hstep
      simp only [fetch_label hl] at hold hnew
      refine ih hold hnew ?_
      cases line' with
      | label => exact hs
      | _ => simp [isLabelHOL] at hl
    | false =>
      have hl' := stepLine_noLabel hl hstep
      refine .line postpone line line' pending pending' _ hl (by simpa [fetch_zero hl] using hold 0)
        (by simpa [fetch_zero hl'] using hnew 0) hstep hs
        ⟨k, lines, lines', rest, rest', rfl, hlines, hrest, fun n => ?_, fun n => ?_⟩
      · have := hold (n + 1)
        rw [fetch_succ hl] at this
        rw [← this]; congr 1; omega
      · have := hnew (n + 1)
        rw [fetch_succ hl'] at this
        rw [← this]; congr 1; omega

theorem At.view {Same : Pending width → Dead → Prop} {pc : Nat} {pending : Pending width} {dead : Dead}
    (h : At config claims code code' pc pending dead) (hs : Same pending dead)
    (h0 : Same [] 0 → ∀ dead, Same [] dead) : View config claims code code' pc Same := by
  obtain ⟨k, lines, lines', rest, rest', rfl, hlines, hrest, hold, hnew⟩ := h
  refine view_lines hrest hlines ?_ hold hnew hs
  clear hs hold hnew hlines lines lines' k pending
  induction hrest with
  | nil =>
    intro hold hnew _
    have h1 := hold 0
    have h2 := hnew 0
    rw [asmFetchAux, Nat.add_zero] at h1 h2
    exact .nothing h1 h2
  | @cons k lines lines' rest rest' hlines hrest ih =>
    intro hold hnew hs
    exact view_lines hrest hlines ih hold hnew (h0 hs _)

/-! ## Labels -/

theorem At.label {line : CodeLine width} {lines lines' : List (CodeLine width)}
    {rest rest' : LabProgHOL width} {pc k : Nat} {pending : Pending width} {dead : Dead}
    (hl : isLabelHOL line = true)
    (h : At config claims (⟨k, lines⟩ :: rest) (⟨k, lines'⟩ :: rest') pc pending dead) :
    At config claims (⟨k, line :: lines⟩ :: rest) (⟨k, line :: lines'⟩ :: rest') pc pending dead := by
  obtain ⟨k2, l, l', r, r', hd, h1, h2, h3, h4⟩ := h
  exact ⟨k2, l, l', r, r', hd, h1, h2, fun n => by rw [fetch_label hl, h3],
    fun n => by rw [fetch_label hl, h4]⟩

theorem At.succ {line line' : CodeLine width} {lines lines' : List (CodeLine width)}
    {rest rest' : LabProgHOL width} {pc k : Nat} {pending : Pending width} {dead : Dead}
    (hl : isLabelHOL line = false) (hl' : isLabelHOL line' = false)
    (h : At config claims (⟨k, lines⟩ :: rest) (⟨k, lines'⟩ :: rest') pc pending dead) :
    At config claims (⟨k, line :: lines⟩ :: rest) (⟨k, line' :: lines'⟩ :: rest') (pc + 1) pending
      dead := by
  obtain ⟨k2, l, l', r, r', hd, h1, h2, h3, h4⟩ := h
  refine ⟨k2, l, l', r, r', hd, h1, h2, fun n => ?_, fun n => ?_⟩
  · rw [show pc + 1 + n = pc + n + 1 by omega, fetch_succ hl, h3]
  · rw [show pc + 1 + n = pc + n + 1 by omega, fetch_succ hl', h4]

/-- At a label nothing is postponed, and the dead registers contain the claim for it. -/
def Found (config : AsmConfigExact width) (claims : Claims) (code code' : LabProgHOL width)
    (a b : Nat) : Prop :=
  locToPc a b code' = locToPc a b code ∧ ∀ pc, locToPc a b code = some pc →
    ∃ dead, At config claims code code' pc [] dead ∧
      ∀ x, (claims (.lab a b)).getLsbD x = true → dead.getLsbD x = true

theorem found (h : CodeTo config claims code code')
    (hc : ∀ sec ∈ code, CheckedSection claims sec) (a b : Nat) : Found config claims code code' a b := by
  induction h with
  | nil => exact ⟨rfl, fun pc h => by simp [locToPc] at h⟩
  | @cons k lines lines' rest rest' hlines hrest ih =>
    replace ih := ih fun sec hsec => hc sec (.tail _ hsec)
    have hsection : CheckedSection claims ⟨k, lines⟩ := hc _ (.head _)
    replace hc : Checked claims lines := hsection.2
    have here : ∀ {lines lines'}, LinesTo config claims [] lines lines' →
        At config claims (⟨k, lines⟩ :: rest) (⟨k, lines'⟩ :: rest') 0 [] (linesDead claims lines) :=
      fun hlines => ⟨k, _, _, _, _, rfl, hlines, hrest, fun n => by rw [Nat.zero_add],
        fun n => by rw [Nat.zero_add]⟩
    by_cases hk : k = a ∧ b = 0
    · refine ⟨by rw [locToPc_start hk, locToPc_start hk], fun pc hpc => ?_⟩
      rw [locToPc_start hk] at hpc
      obtain rfl := Option.some.inj hpc
      refine ⟨_, here hlines, fun x hx => hsection.1 x ?_⟩
      rw [hk.1]
      rw [hk.2] at hx
      exact hx
    clear hsection
    clear here
    generalize ([] : Pending width) = pending at hlines
    induction hlines with
    | nil =>
      have h1 : ∀ rest, locToPc (width := width) a b (⟨k, []⟩ :: rest) = locToPc a b rest := by
        intro rest; rw [locToPc, ite_eq_right hk]
      refine ⟨by rw [h1, h1, ih.1], fun pc hpc => ?_⟩
      rw [h1] at hpc
      obtain ⟨dead, ⟨k2, l, l', r, r', hd, g1, g2, g3, g4⟩, hx⟩ := ih.2 pc hpc
      exact ⟨dead, ⟨k2, l, l', r, r', hd, g1, g2, fun n => by rw [fetch_nil, g3],
        fun n => by rw [fetch_nil, g4]⟩, hx⟩
    | @step postpone pending pending' line line' lines lines' hstep hlines ihl =>
      replace ihl := ihl hc.tail
      cases hl : isLabelHOL line with
      | false =>
        have hl' := stepLine_noLabel hl hstep
        refine ⟨by rw [locToPc_noLabel hl _ _ _ hk, locToPc_noLabel hl' _ _ _ hk, ihl.1],
          fun pc hpc => ?_⟩
        rw [locToPc_noLabel hl _ _ _ hk] at hpc
        obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hpc
        obtain ⟨dead, hat, hx⟩ := ihl.2 q hq
        exact ⟨dead, hat.succ hl hl', hx⟩
      | true =>
        obtain ⟨rfl, rfl, rfl⟩ := stepLine_label hl hstep
        cases line' with
        | asm => simp [isLabelHOL] at hl
        | labAsm => simp [isLabelHOL] at hl
        | label s l len =>
          by_cases hm : ((s == a && l == b) && b != 0) = true
          · have h1 : ∀ lines rest, locToPc (width := width) a b (⟨k, .label s l len :: lines⟩ :: rest) =
                some 0 := by
              intro lines rest; rw [locToPc, ite_eq_right hk]; simp only [hm, ↓reduceIte]
            refine ⟨by rw [h1, h1], fun pc hpc => ?_⟩
            rw [h1] at hpc
            obtain rfl := Option.some.inj hpc
            simp only [Bool.and_eq_true, beq_iff_eq] at hm
            obtain ⟨⟨rfl, rfl⟩, -⟩ := hm
            exact ⟨_, ⟨k, _, _, _, _, rfl, .step hstep hlines, hrest,
              fun n => by rw [Nat.zero_add], fun n => by rw [Nat.zero_add]⟩, hc.1⟩
          · have h1 : ∀ lines rest, locToPc (width := width) a b (⟨k, .label s l len :: lines⟩ :: rest) =
                locToPc a b (⟨k, lines⟩ :: rest) := by
              intro lines rest
              rw [locToPc, ite_eq_right hk]
              simp only [hm, Bool.false_eq_true, ↓reduceIte, isLabelHOL]
            refine ⟨by rw [h1, h1, ihl.1], fun pc hpc => ?_⟩
            rw [h1] at hpc
            obtain ⟨dead, hat, hx⟩ := ihl.2 pc hpc
            exact ⟨dead, hat.label rfl, hx⟩

theorem nextLabel_lines {resultWidth : Nat} [NeZero resultWidth] {k : Nat} {pending : Pending width}
    {lines lines' : List (CodeLine width)} {rest rest' : LabProgHOL width}
    (hlines : LinesTo config claims pending lines lines')
    (hrest : nextLabel (resultWidth := resultWidth) rest' = nextLabel rest) :
    nextLabel (resultWidth := resultWidth) (⟨k, lines'⟩ :: rest') = nextLabel (⟨k, lines⟩ :: rest) := by
  induction hlines with
  | nil => rw [nextLabel, hrest]; conv => rhs; rw [nextLabel]
  | @step postpone pending pending' line line' lines lines' hstep hlines ihl =>
    cases hl : isLabelHOL line with
    | true =>
      obtain ⟨-, -, rfl⟩ := stepLine_label hl hstep
      cases line' with
      | label => rw [nextLabel]; conv => rhs; rw [nextLabel]
      | _ => simp [isLabelHOL] at hl
    | false => rw [nextLabel_noLabel hl, nextLabel_noLabel (stepLine_noLabel hl hstep), ihl]

theorem nextLabel_to {resultWidth : Nat} [NeZero resultWidth] (h : CodeTo config claims code code') :
    nextLabel (resultWidth := resultWidth) code' = nextLabel code := by
  induction h with
  | nil => rfl
  | cons k hlines _ ih => exact nextLabel_lines hlines ih

theorem getLabAfter_to {resultWidth : Nat} [NeZero resultWidth] (h : CodeTo config claims code code')
    (pc : Nat) : getLabAfter (resultWidth := resultWidth) pc code' = getLabAfter pc code := by
  induction h generalizing pc with
  | nil => rfl
  | @cons k lines lines' rest rest' hlines hrest ih =>
    generalize ([] : Pending width) = pending at hlines
    induction hlines generalizing pc with
    | nil => rw [getLabAfter, ih]; conv => rhs; rw [getLabAfter]
    | @step postpone pending pending' line line' lines lines' hstep hlines ihl =>
      cases hl : isLabelHOL line with
      | true =>
        obtain ⟨-, -, rfl⟩ := stepLine_label hl hstep
        rw [getLabAfter, ite_eq_left hl, ihl]; conv => rhs; rw [getLabAfter, ite_eq_left hl]
      | false =>
        rw [getLabAfter_noLabel hl, getLabAfter_noLabel (stepLine_noLabel hl hstep), ihl,
          nextLabel_lines hlines (nextLabel_to hrest)]

end Flapjack.Compiler.Backend.LabAddr
