module

public import Flapjack.Compiler.Backend.LabToTarget.OffsetInvariant
public import Flapjack.Compiler.Backend.LabToTarget.LabelRuns
public import Flapjack.Compiler.Backend.LabToTarget.AddNopProps
public import Flapjack.Compiler.Backend.LabToTarget.ZeroPreservation

@[expose] public section
namespace Flapjack.Compiler.Backend.LabToTarget
open Flapjack Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Backend.LabSem
open Flapjack.Compiler.Encoders.Asm Flapjack.Basis.Pure.MlString

/-- Flapjack constructor proof infrastructure for HOL's nonlabel-accumulator
subcase: changing its final forward annotation preserves all earlier offsets.
There is no separately named HOL declaration for this local calculation. -/
private theorem reverseAddNop_invariants {width : Nat} [NeZero width]
    (nop : List (BitVec 8)) (aux : List (LabLineHOL width))
    (labs : Spt (Spt Nat)) (ffis : List HolFfiName) (pos : Nat)
    (hn : match (generalizing := false) aux with | [] => False | x :: _ => isLabelHOL x ≠ true)
    (ho : linesOffsetOk labs ffis pos aux.reverse) :
    linesOffsetOk labs ffis pos (addNop nop aux).reverse := by
  cases aux with
  | nil => exact False.elim hn
  | cons x xs =>
    cases x with
    | label k1 k2 len => simp [isLabelHOL] at hn
    | asm a bs len =>
      simpa [addNop,List.reverse_cons,linesOffsetOk_append,linesOffsetOk,lineOffsetOk] using ho
    | labAsm a w bs len =>
      simpa [addNop,List.reverse_cons,linesOffsetOk_append,linesOffsetOk,lineOffsetOk] using ho

/-- Flapjack proof infrastructure: a run of labels of length 0 does not start with a label of
length 1. -/
private theorem prefixZero_notLeadingOne {width : Nat} [NeZero width]
    (lines : List (LabLineHOL width)) (hp : labelPrefixZero lines) :
    ¬(match (generalizing := false) lines with | .label _ _ len :: _ => len = 1 | _ => False) := by
  cases lines with
  | nil => simp
  | cons x xs =>
    cases x with
    | label k1 k2 len =>
      have hlen : len = 0 := ((labelPrefixZero_cons_iff _ _).1 hp rfl).1
      simp [hlen]
    | asm a bs len => simp
    | labAsm a w bs len => simp

/-- HOL `lines_offset_ok_pad_section` with guards on runs of labels in place of those on
positions. Both guarded NULL/HD expressions are represented by constructor cases, with no
empty-head value or total HD. -/
theorem linesOffsetOk_padSection {width : Nat} [NeZero width]
    (nop : List (BitVec 8))
    (lines aux : List (Line (AsmOrCbw (HolAsm width) HolMemop (HolAddr width))
      (AsmWithLab HolCmp (HolRegImm width) MlString) (BitVec width)))
    (labs : Spt (Spt Nat)) (ffis : List HolFfiName) (pos : Nat) :
    labelRunsOk lines ∧ (∀ l ∈ lines,labelOne l) ∧
    ((match (generalizing := false) lines with | .label _ _ len :: _ => len = 1 | _ => False) →
      (match (generalizing := false) aux with | [] => False | x :: _ => isLabelHOL x ≠ true)) ∧
    linesOffsetOk labs ffis pos (aux.reverse++lines) →
      linesOffsetOk labs ffis pos (padSection nop lines aux) := by
  induction lines generalizing aux pos with
  | nil =>
    rintro ⟨_,_,_,ho⟩
    simpa [padSection] using ho
  | cons line tail ih =>
    rintro ⟨⟨hrun,hruns⟩,hone,hhead,ho⟩
    have hones : ∀ l ∈ tail,labelOne l := fun l hm => hone l (by simp [hm])
    have hoaux := (linesOffsetOk_append labs ffis pos aux.reverse (line::tail)).1 ho
    have holines : linesOffsetOk labs ffis (pos+(aux.map lineLen).sum) (line::tail) := by
      simpa [List.map_reverse,List.sum_reverse] using hoaux.2
    cases line with
    | asm a bs len =>
      simp only [padSection]
      apply ih
      refine ⟨hruns,hones,by simp [isLabelHOL],?_⟩
      simpa [List.reverse_cons,List.append_assoc,linesOffsetOk_append,linesOffsetOk,lineOffsetOk,
        lineLen,List.map_reverse,List.sum_reverse,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ho
    | labAsm a w bs len =>
      simp only [padSection]
      apply ih
      refine ⟨hruns,hones,by simp [isLabelHOL],?_⟩
      simpa [List.reverse_cons,List.append_assoc,linesOffsetOk_append,linesOffsetOk,lineOffsetOk,
        lineLen,List.map_reverse,List.sum_reverse,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ho
    | label k1 k2 len =>
      have hnext := prefixZero_notLeadingOne tail (hrun rfl)
      by_cases hz : len = 0
      · subst len
        simp only [padSection]
        apply ih
        refine ⟨hruns,hones,fun h => False.elim (hnext h),?_⟩
        simpa [List.reverse_cons,List.append_assoc,linesOffsetOk_append,linesOffsetOk,lineOffsetOk,
          lineLen,List.map_reverse,List.sum_reverse] using ho
      · have hlen : len = 1 := by
          have hle : len ≤ 1 := hone (.label k1 k2 len) (by simp)
          omega
        have hn : match (generalizing := false) aux with | [] => False | x :: _ => isLabelHOL x ≠ true := hhead hlen
        have hnall : ¬(∀ l ∈ aux,isLabelHOL l = true) := by
          cases aux with
          | nil => exact False.elim hn
          | cons x xs => exact fun h => hn (h x (by simp))
        have hs := lineLen_addNop_nonlabel nop aux hnall
        have had := reverseAddNop_invariants nop aux labs ffis pos hn hoaux.1
        simp only [padSection,ite_eq_right hz]
        apply ih
        refine ⟨hruns,hones,fun h => False.elim (hnext h),?_⟩
        simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
        apply (linesOffsetOk_append labs ffis pos (addNop nop aux).reverse (.label k1 k2 0 :: tail)).2
        refine ⟨had,?_⟩
        simpa [linesOffsetOk,lineOffsetOk,lineLen,List.map_reverse,List.sum_reverse,hs,hlen,Nat.add_assoc] using holines
end Flapjack.Compiler.Backend.LabToTarget
