module

public import Flapjack.Compiler.Backend.LabFuse.Proofs.Registers
public import Flapjack.Compiler.Backend.LabProps.CodeAddresses
public import Flapjack.Compiler.Backend.LabThread.Proofs.Semantics
public import Flapjack.Compiler.Backend.LabSem.Navigation

@[expose] public section

/-!
# The code after the pass, line by line, and the positions in it

`FusedCode` says how the new code comes from the old one. Every position that is not in the middle of
a replaced pair has a `Place`: what the old and the new code have from there on, and which registers
are dead there.
-/

namespace Flapjack.Compiler.Backend.LabFuse

open Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Backend.LabSem
open Flapjack.Compiler.Backend.LabProps
open Flapjack.Compiler.Encoders.Asm Flapjack

variable {width : Nat} [NeZero width]

/-! ## The relation -/

inductive FusedLines (config : AsmConfigExact width) (claims : Claims) :
    List (CodeLine width) → List (CodeLine width) → Prop
  | nil : FusedLines config claims [] []
  | same (line : CodeLine width) {lines lines' : List (CodeLine width)} :
      FusedLines config claims lines lines' → FusedLines config claims (line :: lines) (line :: lines')
  | pair {first second new : CodeLine width} {lines lines' : List (CodeLine width)} :
      fusePair config claims first second (linesDead claims lines) = some new →
      FusedLines config claims lines lines' →
      FusedLines config claims (first :: second :: lines) (new :: skipLine :: lines')

inductive FusedCode (config : AsmConfigExact width) (claims : Claims) :
    LabProgHOL width → LabProgHOL width → Prop
  | nil : FusedCode config claims [] []
  | cons (k : Nat) {lines lines' : List (CodeLine width)} {rest rest' : LabProgHOL width} :
      FusedLines config claims lines lines' → FusedCode config claims rest rest' →
      FusedCode config claims (⟨k, lines⟩ :: rest) (⟨k, lines'⟩ :: rest')

/-- The possible replacements. -/
theorem fusePair_cases {config : AsmConfigExact width} {claims : Claims}
    {first second new : CodeLine width} {dead : Dead}
    (h : fusePair config claims first second dead = some new) :
    (∃ operator loaded base offset bytes1 len1 comparison register operand target w bytes len
        comparison' operands,
      first = .asm (.asmi (.inst (.mem operator loaded (.addr base offset)))) bytes1 len1 ∧
      second = .labAsm (.jumpCmp comparison register operand target) w bytes len ∧
      new = .labAsm (.jumpCmpMem comparison' operands target) w bytes len ∧
      memOperands operator loaded base offset comparison register operand =
        some (comparison', operands) ∧
      (dead &&& claims target).getLsbD loaded = true ∧ config.isa = .x86_64 ∧
      asmMemCompareOk comparison' operands config = true) ∨
    (∃ loaded value bytes1 len1 base offset bytes len,
      first = .asm (.asmi (.inst (.const loaded value))) bytes1 len1 ∧
      second = .asm (.asmi (.inst (.mem .store loaded (.addr base offset)))) bytes len ∧
      new = .asm (.asmi (.ext (.storeImm base offset.toInt value.toInt))) bytes len ∧
      base ≠ loaded ∧ dead.getLsbD loaded = true ∧
      asmExtOk (.storeImm base offset.toInt value.toInt) config = true) := by
  unfold fusePair at h
  split at h
  · left
    split at h
    · rename_i hm
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, (Option.some.inj h).symm, hm,
          hc.1.1, hc.1.2, hc.2⟩
      · simp at h
    · simp at h
  · right
    split at h
    · rename_i hc
      obtain ⟨rfl, h1, h2, h3⟩ := hc
      exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, (Option.some.inj h).symm, h1, h2, h3⟩
    · simp at h
  · simp at h

theorem fusePair_noLabel {config : AsmConfigExact width} {claims : Claims}
    {first second new : CodeLine width} {dead : Dead}
    (h : fusePair config claims first second dead = some new) :
    isLabelHOL first = false ∧ isLabelHOL second = false ∧ isLabelHOL new = false := by
  rcases fusePair_cases h with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, _⟩ |
    ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, _⟩ <;> exact ⟨rfl, rfl, rfl⟩

/-- A new instruction is not the second one of a pair. -/
theorem fusePair_new {config : AsmConfigExact width} {claims : Claims}
    {first second new : CodeLine width} {dead : Dead}
    (h : fusePair config claims first second dead = some new) (line : CodeLine width) (dead' : Dead) :
    fusePair config claims line new dead' = none := by
  rcases fusePair_cases h with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, rfl, _⟩ <;> unfold fusePair <;> split <;> simp_all

theorem fuseLines_fused (config : AsmConfigExact width) (claims : Claims)
    (lines : List (CodeLine width)) : FusedLines config claims lines (fuseLines config claims lines) := by
  have h : FusedLines config claims lines
        (lines.foldr (fuseStep config claims) ⟨[], 0, 0⟩).lines ∧
      (lines.foldr (fuseStep config claims) ⟨[], 0, 0⟩).dead = linesDead claims lines ∧
      (lines.foldr (fuseStep config claims) ⟨[], 0, 0⟩).deadAfter = linesDead claims lines.tail := by
    induction lines with
    | nil => exact ⟨.nil, rfl, rfl⟩
    | cons line lines ih =>
      simp only [List.foldr_cons]
      generalize lines.foldr (fuseStep config claims) ⟨[], 0, 0⟩ = acc at ih ⊢
      rcases acc with ⟨new, dead, deadAfter⟩
      obtain ⟨h1, h2, h3⟩ := ih
      simp only at h1 h2 h3
      subst h2 h3
      unfold fuseStep
      cases h1 with
      | nil => exact ⟨.same _ .nil, rfl, rfl⟩
      | @same second rest rest' h1 =>
        simp only
        split
        · rename_i hp
          exact ⟨.pair hp h1, rfl, rfl⟩
        · exact ⟨.same _ (.same _ h1), rfl, rfl⟩
      | @pair first second new rest rest' hp h1 =>
        simp only [fusePair_new hp]
        exact ⟨.same _ (.pair hp h1), rfl, rfl⟩
  exact h.1

/-! ## The claims -/

/-- The claims for the labels in these lines hold, if the claims for the targets do. -/
def Checked (claims : Claims) : List (CodeLine width) → Prop
  | [] => True
  | .label s l _ :: lines =>
      (∀ x, (claims (.lab s l)).getLsbD x = true → (linesDead claims lines).getLsbD x = true) ∧
        Checked claims lines
  | _ :: lines => Checked claims lines

theorem Checked.tail {claims : Claims} {line : CodeLine width} {lines : List (CodeLine width)}
    (h : Checked claims (line :: lines)) : Checked claims lines := by
  cases line with
  | label => exact h.2
  | _ => exact h

/-- The claims for the labels and for the start of a section hold, if the claims for the targets do. -/
def CheckedSection (claims : Claims) (sec : Section (CodeLine width)) : Prop :=
  (∀ x, (claims (.lab sec.sectionId 0)).getLsbD x = true →
    (linesDead claims sec.lines).getLsbD x = true) ∧ Checked claims sec.lines

theorem and_not_zero {d1 d2 : Dead} (h : (d1 &&& ~~~d2 == 0) = true) (x : Nat)
    (hx : d1.getLsbD x = true) : d2.getLsbD x = true := by
  have hz := congrArg (BitVec.getLsbD · x) (beq_iff_eq.mp h)
  simp only [BitVec.getLsbD_and, hx, Bool.true_and, BitVec.getLsbD_not] at hz
  have hlt : x < 16 := BitVec.lt_of_getLsbD hx
  simpa [hlt] using hz

theorem checkSection_checked {claims : Claims} {sec : Section (CodeLine width)}
    (h : checkSection claims sec = true) : CheckedSection claims sec := by
  have main : ∀ lines : List (CodeLine width), ∀ acc, acc = lines.foldr
      (fun line (acc : Bool × Dead) =>
        match line with
        | .label s l _ => (acc.1 && claims (.lab s l) &&& ~~~acc.2 == 0, acc.2)
        | line => (acc.1, lineDead claims line acc.2)) (true, 0) →
      acc.2 = linesDead claims lines ∧ (acc.1 = true → Checked claims lines) := by
    intro lines
    induction lines with
    | nil => rintro _ rfl; exact ⟨rfl, fun _ => trivial⟩
    | cons line lines ih =>
      rintro _ rfl
      obtain ⟨h1, h2⟩ := ih _ rfl
      simp only [List.foldr_cons]
      cases line with
      | label s l len =>
        refine ⟨h1, fun h => ?_⟩
        rw [Bool.and_eq_true] at h
        refine ⟨fun x hx => ?_, h2 h.1⟩
        rw [← h1]
        exact and_not_zero h.2 x hx
      | asm => exact ⟨congrArg (lineDead claims _) h1, h2⟩
      | labAsm => exact ⟨congrArg (lineDead claims _) h1, h2⟩
  obtain ⟨h1, h2⟩ := main sec.lines _ rfl
  unfold checkSection at h
  rw [Bool.and_eq_true] at h
  exact ⟨fun x hx => by rw [← h1]; exact and_not_zero h.2 x hx, h2 h.1⟩

/-- The claim for the code addresses holds at this label. -/
def Claims.Covers (claims : Claims) (a b : Nat) : Prop :=
  ∀ x, claims.named.getLsbD x = true → (claims (.lab a b)).getLsbD x = true

theorem checkClaims_checked {claims : Claims} {code : LabProgHOL width}
    (h : checkClaims claims code = true) :
    (∀ sec ∈ code, CheckedSection claims sec) ∧ LabelsMade claims.Covers code := by
  have h := List.all_eq_true.mp h
  simp only [Bool.and_eq_true] at h
  refine ⟨fun sec hsec => checkSection_checked (h sec hsec).1, fun pc w bytes len => ?_⟩
  have named : ∀ line, asmFetchAux pc code = some line → namedLine claims line = true := by
    intro line hat
    obtain ⟨sec, hsec, hline⟩ := ((LabThread.fetch_iff code line).mp ⟨pc, hat⟩).2
    exact List.all_eq_true.mp (h sec hsec).2 line hline
  refine ⟨fun register a b hat x hx => and_not_zero (named _ hat) x hx, fun target hat a b x hx => ?_⟩
  have h0 : claims.named = 0 := beq_iff_eq.mp (named _ hat)
  rw [h0] at hx
  simp at hx

/-! ## Positions -/

theorem fetch_nil (n k : Nat) (rest : LabProgHOL width) :
    asmFetchAux n (⟨k, []⟩ :: rest) = asmFetchAux n rest := by rw [asmFetchAux]

theorem fetch_label {line : CodeLine width} (h : isLabelHOL line = true) (n k : Nat)
    (lines : List (CodeLine width)) (rest : LabProgHOL width) :
    asmFetchAux n (⟨k, line :: lines⟩ :: rest) = asmFetchAux n (⟨k, lines⟩ :: rest) := by
  rw [asmFetchAux, ite_eq_left h]

theorem fetch_zero {line : CodeLine width} (h : isLabelHOL line = false) (k : Nat)
    (lines : List (CodeLine width)) (rest : LabProgHOL width) :
    asmFetchAux 0 (⟨k, line :: lines⟩ :: rest) = some line := by
  rw [asmFetchAux, ite_eq_right (by simp [h]), ite_eq_left rfl]

theorem fetch_succ {line : CodeLine width} (h : isLabelHOL line = false) (n k : Nat)
    (lines : List (CodeLine width)) (rest : LabProgHOL width) :
    asmFetchAux (n + 1) (⟨k, line :: lines⟩ :: rest) = asmFetchAux n (⟨k, lines⟩ :: rest) := by
  rw [asmFetchAux, ite_eq_right (by simp [h]), ite_eq_right (by omega)]
  rfl

/-- What both codes have from a position on. -/
structure Place (config : AsmConfigExact width) (claims : Claims) (code code' : LabProgHOL width)
    (pc k : Nat) (lines lines' : List (CodeLine width)) (rest rest' : LabProgHOL width) : Prop where
  ofLines : FusedLines config claims lines lines'
  ofRest : FusedCode config claims rest rest'
  old : ∀ n, asmFetchAux (pc + n) code = asmFetchAux n (⟨k, lines⟩ :: rest)
  new : ∀ n, asmFetchAux (pc + n) code' = asmFetchAux n (⟨k, lines'⟩ :: rest')

/-- A position that is not in the middle of a replaced pair, with the dead registers there. -/
def At (config : AsmConfigExact width) (claims : Claims) (code code' : LabProgHOL width)
    (pc : Nat) (dead : Dead) : Prop :=
  ∃ k lines lines' rest rest', dead = linesDead claims lines ∧
    Place config claims code code' pc k lines lines' rest rest'

variable {config : AsmConfigExact width} {claims : Claims} {code code' : LabProgHOL width}

theorem Place.next {pc k : Nat} {line line' : CodeLine width} {lines lines' : List (CodeLine width)}
    {rest rest' : LabProgHOL width}
    (hl : isLabelHOL line = false) (hl' : isLabelHOL line' = false)
    (hlines : FusedLines config claims lines lines') (hrest : FusedCode config claims rest rest')
    (h : ∀ n, asmFetchAux (pc + n) code = asmFetchAux n (⟨k, line :: lines⟩ :: rest))
    (h' : ∀ n, asmFetchAux (pc + n) code' = asmFetchAux n (⟨k, line' :: lines'⟩ :: rest')) :
    Place config claims code code' (pc + 1) k lines lines' rest rest' where
  ofLines := hlines
  ofRest := hrest
  old := fun n => by
    have := h (n + 1)
    rw [fetch_succ hl] at this
    rw [← this]; congr 1; omega
  new := fun n => by
    have := h' (n + 1)
    rw [fetch_succ hl'] at this
    rw [← this]; congr 1; omega

theorem at_start (h : FusedCode config claims code code') : ∃ dead, At config claims code code' 0 dead := by
  cases h with
  | nil =>
    refine ⟨_, 0, [], [], [], [], rfl, .nil, .nil, fun n => ?_, fun n => ?_⟩ <;>
      rw [fetch_nil, Nat.zero_add]
  | @cons k lines lines' rest rest' hlines hrest =>
    exact ⟨_, k, lines, lines', rest, rest', rfl, hlines, hrest,
      fun n => by rw [Nat.zero_add], fun n => by rw [Nat.zero_add]⟩

/-- What is at a position: nothing, the same line in both, or a replaced pair. `Same` says that two
values agree except for dead registers. -/
inductive View (config : AsmConfigExact width) (claims : Claims) (code code' : LabProgHOL width)
    (pc : Nat) (Same : Dead → Prop) : Prop
  | nothing : asmFetchAux pc code = none → asmFetchAux pc code' = none →
      View config claims code code' pc Same
  | line (line : CodeLine width) (lines : List (CodeLine width)) : isLabelHOL line = false →
      asmFetchAux pc code = some line → asmFetchAux pc code' = some line →
      Same (lineDead claims line (linesDead claims lines)) →
      At config claims code code' (pc + 1) (linesDead claims lines) →
      View config claims code code' pc Same
  | pair (first second new : CodeLine width) (lines : List (CodeLine width)) :
      fusePair config claims first second (linesDead claims lines) = some new →
      asmFetchAux pc code = some first → asmFetchAux (pc + 1) code = some second →
      asmFetchAux pc code' = some new → asmFetchAux (pc + 1) code' = some skipLine →
      Same (lineDead claims first (lineDead claims second (linesDead claims lines))) →
      At config claims code code' (pc + 1 + 1) (linesDead claims lines) →
      View config claims code code' pc Same

private theorem view_lines {Same : Dead → Prop} {pc k : Nat} {rest rest' : LabProgHOL width}
    {lines lines' : List (CodeLine width)}
    (hrest : FusedCode config claims rest rest') (hlines : FusedLines config claims lines lines')
    (last : (∀ n, asmFetchAux (pc + n) code = asmFetchAux n rest) →
      (∀ n, asmFetchAux (pc + n) code' = asmFetchAux n rest') → Same 0 →
      View config claims code code' pc Same)
    (hold : ∀ n, asmFetchAux (pc + n) code = asmFetchAux n (⟨k, lines⟩ :: rest))
    (hnew : ∀ n, asmFetchAux (pc + n) code' = asmFetchAux n (⟨k, lines'⟩ :: rest'))
    (hs : Same (linesDead claims lines)) : View config claims code code' pc Same := by
  induction hlines with
  | nil =>
    simp only [fetch_nil] at hold hnew
    exact last hold hnew hs
  | @same line lines lines' hlines ih =>
    cases hl : isLabelHOL line with
    | true =>
      simp only [fetch_label hl] at hold hnew
      refine ih hold hnew ?_
      cases line with
      | label => exact hs
      | _ => simp [isLabelHOL] at hl
    | false =>
      exact .line line lines hl (by simpa [fetch_zero hl] using hold 0)
        (by simpa [fetch_zero hl] using hnew 0) hs
        ⟨k, _, _, _, _, rfl, Place.next hl hl hlines hrest hold hnew⟩
  | @pair first second new lines lines' hp hlines _ =>
    obtain ⟨h1, h2, h3⟩ := fusePair_noLabel hp
    have hskip : isLabelHOL (skipLine (width := width)) = false := rfl
    have hn := hnew 1
    have ho := hold 1
    rw [fetch_succ h3, fetch_zero hskip] at hn
    rw [fetch_succ h1, fetch_zero h2] at ho
    refine .pair first second new lines hp (by simpa [fetch_zero h1] using hold 0) ho
      (by simpa [fetch_zero h3] using hnew 0) hn hs ⟨k, lines, lines', rest, rest', rfl, ?_⟩
    refine Place.next h2 hskip hlines hrest (fun n => ?_) (fun n => ?_)
    · have := hold (n + 1)
      rw [fetch_succ h1] at this
      rw [← this]; congr 1; omega
    · have := hnew (n + 1)
      rw [fetch_succ h3] at this
      rw [← this]; congr 1; omega

theorem At.view {Same : Dead → Prop} {pc : Nat} {dead : Dead}
    (h : At config claims code code' pc dead) (hs : Same dead) (h0 : Same 0 → ∀ dead, Same dead) :
    View config claims code code' pc Same := by
  obtain ⟨k, lines, lines', rest, rest', rfl, hlines, hrest, hold, hnew⟩ := h
  refine view_lines hrest hlines ?_ hold hnew hs
  clear hs hold hnew hlines lines lines' k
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
    {rest rest' : LabProgHOL width} {pc k : Nat} {dead : Dead} (hl : isLabelHOL line = true)
    (h : At config claims (⟨k, lines⟩ :: rest) (⟨k, lines'⟩ :: rest') pc dead) :
    At config claims (⟨k, line :: lines⟩ :: rest) (⟨k, line :: lines'⟩ :: rest') pc dead := by
  obtain ⟨k2, l, l', r, r', hd, h1, h2, h3, h4⟩ := h
  exact ⟨k2, l, l', r, r', hd, h1, h2, fun n => by rw [fetch_label hl, h3],
    fun n => by rw [fetch_label hl, h4]⟩

theorem At.succ {line line' : CodeLine width} {lines lines' : List (CodeLine width)}
    {rest rest' : LabProgHOL width} {pc k : Nat} {dead : Dead}
    (hl : isLabelHOL line = false) (hl' : isLabelHOL line' = false)
    (h : At config claims (⟨k, lines⟩ :: rest) (⟨k, lines'⟩ :: rest') pc dead) :
    At config claims (⟨k, line :: lines⟩ :: rest) (⟨k, line' :: lines'⟩ :: rest') (pc + 1) dead := by
  obtain ⟨k2, l, l', r, r', hd, h1, h2, h3, h4⟩ := h
  refine ⟨k2, l, l', r, r', hd, h1, h2, fun n => ?_, fun n => ?_⟩
  · rw [show pc + 1 + n = pc + n + 1 by omega, fetch_succ hl, h3]
  · rw [show pc + 1 + n = pc + n + 1 by omega, fetch_succ hl', h4]

theorem locToPc_noLabel {line : CodeLine width} (hl : isLabelHOL line = false) (a b k : Nat)
    (hk : ¬(k = a ∧ b = 0)) (lines : List (CodeLine width)) (rest : LabProgHOL width) :
    locToPc a b (⟨k, line :: lines⟩ :: rest) = (locToPc a b (⟨k, lines⟩ :: rest)).map (· + 1) := by
  cases line with
  | label => simp [isLabelHOL] at hl
  | asm => rw [locToPc, ite_eq_right hk] <;> simp [isLabelHOL]
  | labAsm => rw [locToPc, ite_eq_right hk] <;> simp [isLabelHOL]

theorem locToPc_start {a b k : Nat} (hk : k = a ∧ b = 0) (lines : List (CodeLine width))
    (rest : LabProgHOL width) : locToPc a b (⟨k, lines⟩ :: rest) = some 0 := by
  cases lines with
  | nil => rw [locToPc, ite_eq_left hk]
  | cons line lines => cases line <;> rw [locToPc, ite_eq_left hk] <;> simp

/-- The dead registers at the position of a label contain the claim for it. -/
def Found (config : AsmConfigExact width) (claims : Claims) (code code' : LabProgHOL width)
    (a b : Nat) : Prop :=
  locToPc a b code' = locToPc a b code ∧ ∀ pc, locToPc a b code = some pc →
    ∃ dead, At config claims code code' pc dead ∧
      ∀ x, (claims (.lab a b)).getLsbD x = true → dead.getLsbD x = true

theorem found (h : FusedCode config claims code code')
    (hc : ∀ sec ∈ code, CheckedSection claims sec) (a b : Nat) : Found config claims code code' a b := by
  induction h with
  | nil => exact ⟨rfl, fun pc h => by simp [locToPc] at h⟩
  | @cons k lines lines' rest rest' hlines hrest ih =>
    replace ih := ih fun sec hsec => hc sec (.tail _ hsec)
    have hsection : CheckedSection claims ⟨k, lines⟩ := hc _ (.head _)
    replace hc : Checked claims lines := hsection.2
    have here : ∀ {lines lines'}, FusedLines config claims lines lines' →
        At config claims (⟨k, lines⟩ :: rest) (⟨k, lines'⟩ :: rest') 0 (linesDead claims lines) :=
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
    induction hlines with
    | nil =>
      have h1 : ∀ rest, locToPc (width := width) a b (⟨k, []⟩ :: rest) = locToPc a b rest := by
        intro rest; rw [locToPc, ite_eq_right hk]
      refine ⟨by rw [h1, h1, ih.1], fun pc hpc => ?_⟩
      rw [h1] at hpc
      obtain ⟨dead, ⟨k2, l, l', r, r', hd, g1, g2, g3, g4⟩, hx⟩ := ih.2 pc hpc
      exact ⟨dead, ⟨k2, l, l', r, r', hd, g1, g2, fun n => by rw [fetch_nil, g3],
        fun n => by rw [fetch_nil, g4]⟩, hx⟩
    | @same line lines lines' hlines ihl =>
      replace ihl := ihl hc.tail
      cases hl : isLabelHOL line with
      | false =>
        refine ⟨by rw [locToPc_noLabel hl _ _ _ hk, locToPc_noLabel hl _ _ _ hk, ihl.1],
          fun pc hpc => ?_⟩
        rw [locToPc_noLabel hl _ _ _ hk] at hpc
        obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hpc
        obtain ⟨dead, hat, hx⟩ := ihl.2 q hq
        exact ⟨dead, hat.succ hl hl, hx⟩
      | true =>
        cases line with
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
            exact ⟨_, here (.same _ hlines), hc.1⟩
          · have h1 : ∀ lines rest, locToPc (width := width) a b (⟨k, .label s l len :: lines⟩ :: rest) =
                locToPc a b (⟨k, lines⟩ :: rest) := by
              intro lines rest
              rw [locToPc, ite_eq_right hk]
              simp only [hm, Bool.false_eq_true, ↓reduceIte, isLabelHOL]
            refine ⟨by rw [h1, h1, ihl.1], fun pc hpc => ?_⟩
            rw [h1] at hpc
            obtain ⟨dead, hat, hx⟩ := ihl.2 pc hpc
            exact ⟨dead, hat.label rfl, hx⟩
    | @pair first second new lines lines' hp hlines ihl =>
      replace ihl := ihl hc.tail.tail
      obtain ⟨h1, h2, h3⟩ := fusePair_noLabel hp
      have h4 : isLabelHOL (skipLine (width := width)) = false := rfl
      refine ⟨by rw [locToPc_noLabel h1 _ _ _ hk, locToPc_noLabel h2 _ _ _ hk,
        locToPc_noLabel h3 _ _ _ hk, locToPc_noLabel h4 _ _ _ hk, ihl.1], fun pc hpc => ?_⟩
      rw [locToPc_noLabel h1 _ _ _ hk, locToPc_noLabel h2 _ _ _ hk] at hpc
      obtain ⟨q1, hq1, rfl⟩ := Option.map_eq_some_iff.mp hpc
      obtain ⟨q2, hq2, rfl⟩ := Option.map_eq_some_iff.mp hq1
      obtain ⟨dead, hat, hx⟩ := ihl.2 q2 hq2
      exact ⟨dead, (hat.succ h2 h4).succ h1 h3, hx⟩

theorem nextLabel_noLabel {resultWidth : Nat} [NeZero resultWidth] {line : CodeLine width}
    (hl : isLabelHOL line = false) (k : Nat) (lines : List (CodeLine width))
    (rest : LabProgHOL width) :
    nextLabel (resultWidth := resultWidth) (⟨k, line :: lines⟩ :: rest) =
      nextLabel (⟨k, lines⟩ :: rest) := by
  cases line with
  | label => simp [isLabelHOL] at hl
  | asm => rw [nextLabel]; simp
  | labAsm => rw [nextLabel]; simp

theorem nextLabel_fused {resultWidth : Nat} [NeZero resultWidth]
    (h : FusedCode config claims code code') :
    nextLabel (resultWidth := resultWidth) code' = nextLabel code := by
  induction h with
  | nil => rfl
  | @cons k lines lines' rest rest' hlines hrest ih =>
    induction hlines with
    | nil => rw [nextLabel, ih]; conv => rhs; rw [nextLabel]
    | @same line lines lines' hlines ihl =>
      cases line with
      | label => rw [nextLabel]; conv => rhs; rw [nextLabel]
      | _ => rw [nextLabel_noLabel rfl, nextLabel_noLabel rfl, ihl]
    | @pair first second new lines lines' hp hlines ihl =>
      obtain ⟨h1, h2, h3⟩ := fusePair_noLabel hp
      rw [nextLabel_noLabel h1, nextLabel_noLabel h2, nextLabel_noLabel h3,
        nextLabel_noLabel rfl, ihl]

theorem getLabAfter_noLabel {resultWidth : Nat} [NeZero resultWidth] {line : CodeLine width}
    (hl : isLabelHOL line = false) (pc k : Nat) (lines : List (CodeLine width))
    (rest : LabProgHOL width) :
    getLabAfter (resultWidth := resultWidth) pc (⟨k, line :: lines⟩ :: rest) =
      if pc = 0 then nextLabel (⟨k, lines⟩ :: rest)
      else getLabAfter (pc - 1) (⟨k, lines⟩ :: rest) := by
  rw [getLabAfter, ite_eq_right (by simp [hl])]

theorem getLabAfter_fused {resultWidth : Nat} [NeZero resultWidth]
    (h : FusedCode config claims code code') (pc : Nat) :
    getLabAfter (resultWidth := resultWidth) pc code' = getLabAfter pc code := by
  induction h generalizing pc with
  | nil => rfl
  | @cons k lines lines' rest rest' hlines hrest ih =>
    induction hlines generalizing pc with
    | nil => rw [getLabAfter, ih]; conv => rhs; rw [getLabAfter]
    | @same line lines lines' hlines ihl =>
      cases hl : isLabelHOL line with
      | true => rw [getLabAfter, ite_eq_left hl, ihl]; conv => rhs; rw [getLabAfter, ite_eq_left hl]
      | false =>
        rw [getLabAfter_noLabel hl, getLabAfter_noLabel hl, ihl, nextLabel_fused (.cons k hlines hrest)]
    | @pair first second new lines lines' hp hlines ihl =>
      obtain ⟨h1, h2, h3⟩ := fusePair_noLabel hp
      have h4 : isLabelHOL (skipLine (width := width)) = false := rfl
      rw [getLabAfter_noLabel h1, getLabAfter_noLabel h2, getLabAfter_noLabel h3,
        getLabAfter_noLabel h4, nextLabel_noLabel h2, nextLabel_noLabel h4, ihl,
        nextLabel_fused (.cons k hlines hrest)]

end Flapjack.Compiler.Backend.LabFuse
