module

public import Flapjack.Compiler.Backend.StackToLab.Native
public import Flapjack.Compiler.Backend.LabProps.Native
public import Flapjack.Compiler.Backend.StackProps.ProgramValidity

@[expose] public section
namespace Flapjack.Compiler.Backend.StackToLab.Proofs
open Flapjack Flapjack.Compiler.Backend.StackToLab
open Flapjack.Compiler.Backend.StackLang Flapjack.Compiler.Backend.StackProps
open Flapjack.Compiler.Backend.LabSem Flapjack.Compiler.Backend.LabProps
open Flapjack.Compiler.Encoders.Asm

variable {hint : Nat → Nat} {lay : Nat → Nat → Nat}
/-!
Recursive structural constructor pieces of the local `flatten_line_ok_pre` in
`stack_to_labProofScript.sml:3629-3661`. Each case keeps zero-offset validity,
source assembly validity, the actual flatten tuple equation and the full EVERY
conclusion. The additional premises are the whole quantified original-statement
structural motive for the actual subprograms. They are stronger than the
particular recursive-call hypotheses produced by HOL flatten_ind; these pieces
do not claim literal HOL induction-rule arguments. The complete theorem in
Full.lean discharges these motives internally and has no public IH. Counters and continuation
stacks are threaded exactly as in the original definition. If covers all six
branches; returned Call covers both target forms and both handler alternatives.
The original line precheck accepts LabAsm lines without extra jump conditions.
Full.lean assembles the complete flatten and compile_all statements; its
coordinator acceptance is tracked separately. Full compiler correctness and
the executed production replacement remain open work.
-/
/-- Flapjack-specific simplifier extraction of the first conjunct of the
already tagged misc append_thm; no separate HOL declaration is asserted. -/
private theorem appendList_eq {α : Type} (left right : AppList α) :
    appListAppend (.append left right) = appListAppend left ++ appListAppend right :=
  (appListAppend_thm left right []).1

/-- Recursive constructor piece under whole-statement structural motives for its subprograms; not a literal flatten_ind case. -/
@[hol "cakeml/compiler/backend/proofs/stack_to_labProofScript.sml" "flatten_line_ok_pre"
  (words_as_type_indexed_bitvec)]
theorem flattenLineOkPreSeq {width : Nat} [NeZero width]
    (tail : Bool) (first second : HolProg width) (sectionId next : Nat)
    (conts breaks : List Nat) (lines : AppList (LabLineHOL width))
    (done : Bool) (nextAfter : Nat) (cold : AppList (LabLineHOL width)) (config : AsmConfigExact width)
    (zero : asmByteOffsetOkExact config 0 = true)
    (valid : stackAsmOkExact config (.seq first second))
    (result : flattenHOL hint tail (.seq first second) sectionId next conts breaks =
      (lines, done, nextAfter, cold))
    (ihFirst : ∀ (t : Bool) (n m : Nat) (cs bs : List Nat)
      (ls : AppList (LabLineHOL width)) (a : Bool) (b : Nat) (c : AppList (LabLineHOL width)),
      asmByteOffsetOkExact config 0 = true → stackAsmOkExact config first →
      flattenHOL hint t first n m cs bs = (ls,a,b,c) →
      ∀ line ∈ appListAppend ls ++ appListAppend c, lineOkPreHOL config line)
    (ihSecond : ∀ (t : Bool) (n m : Nat) (cs bs : List Nat)
      (ls : AppList (LabLineHOL width)) (a : Bool) (b : Nat) (c : AppList (LabLineHOL width)),
      asmByteOffsetOkExact config 0 = true → stackAsmOkExact config second →
      flattenHOL hint t second n m cs bs = (ls,a,b,c) →
      ∀ line ∈ appListAppend ls ++ appListAppend c, lineOkPreHOL config line)
    : ∀ line ∈ appListAppend lines ++ appListAppend cold, lineOkPreHOL config line := by
  rcases firstResult : flattenHOL hint false first sectionId next conts breaks with ⟨xs, nr1, nx1, cx⟩
  rcases secondResult : flattenHOL hint false second sectionId nx1 conts breaks with
    ⟨ys, nr2, nx2, cy⟩
  have hx := ihFirst false sectionId next conts breaks xs nr1 nx1 cx zero valid.1 firstResult
  have hy := ihSecond false sectionId nx1 conts breaks ys nr2 nx2 cy zero valid.2 secondResult
  simp only [flattenHOL, firstResult, secondResult] at result
  cases tail
  all_goals
    simp only [Bool.false_eq_true, ite_false, ite_true] at result
    simp only [Prod.mk.injEq] at result
    rcases result with ⟨hLines, _, _, hCold⟩
    subst lines cold
    try simp only [appendList_eq]
    simp only [appListAppend, appendAux, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false]
    simp only [appListAppend, List.mem_append] at hx hy
    grind only [lineOkPreHOL]
/-- Recursive constructor piece under whole-statement structural motives for its subprograms; not a literal flatten_ind case. -/
@[hol "cakeml/compiler/backend/proofs/stack_to_labProofScript.sml" "flatten_line_ok_pre"
  (words_as_type_indexed_bitvec)]
theorem flattenLineOkPreLoop {width : Nat} [NeZero width]
    (tail : Bool) (body : HolProg width) (sectionId next : Nat)
    (conts breaks : List Nat) (lines : AppList (LabLineHOL width))
    (done : Bool) (nextAfter : Nat) (cold : AppList (LabLineHOL width)) (config : AsmConfigExact width)
    (zero : asmByteOffsetOkExact config 0 = true)
    (valid : stackAsmOkExact config (.loop body))
    (result : flattenHOL hint tail (.loop body) sectionId next conts breaks =
      (lines, done, nextAfter, cold))
    (ihBody : ∀ (t : Bool) (n m : Nat) (cs bs : List Nat)
      (ls : AppList (LabLineHOL width)) (a : Bool) (b : Nat) (c : AppList (LabLineHOL width)),
      asmByteOffsetOkExact config 0 = true → stackAsmOkExact config body →
      flattenHOL hint t body n m cs bs = (ls,a,b,c) →
      ∀ line ∈ appListAppend ls ++ appListAppend c, lineOkPreHOL config line) :
    ∀ line ∈ appListAppend lines ++ appListAppend cold, lineOkPreHOL config line := by
  rcases bodyResult : flattenHOL hint false body sectionId (next + 2)
      (next :: conts) ((next + 1) :: breaks) with ⟨xs, nr, after, cx⟩
  have hx := ihBody false sectionId (next + 2) (next :: conts)
    ((next + 1) :: breaks) xs nr after cx zero valid bodyResult
  simp only [flattenHOL, bodyResult] at result
  simp only [Prod.mk.injEq] at result
  rcases result with ⟨hLines, _, _, hCold⟩
  subst lines cold
  simp only [appendList_eq]
  simp only [appListAppend, appendAux, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false]
  simp only [appListAppend, List.mem_append] at hx
  grind only [lineOkPreHOL]

/-- Recursive constructor piece under whole-statement structural motives for its subprograms; not a literal flatten_ind case. -/
@[hol "cakeml/compiler/backend/proofs/stack_to_labProofScript.sml" "flatten_line_ok_pre"
  (words_as_type_indexed_bitvec)]
theorem flattenLineOkPreIf {width : Nat} [NeZero width]
    (tail : Bool) (condition : HolCmp) (register : Nat) (right : HolRegImm width)
    (first second : HolProg width) (sectionId next : Nat)
    (conts breaks : List Nat) (lines : AppList (LabLineHOL width))
    (done : Bool) (nextAfter : Nat) (cold : AppList (LabLineHOL width)) (config : AsmConfigExact width)
    (zero : asmByteOffsetOkExact config 0 = true)
    (valid : stackAsmOkExact config (.ite condition register right first second))
    (result : flattenHOL hint tail (.ite condition register right first second)
      sectionId next conts breaks = (lines, done, nextAfter, cold))
    (ihFirst : ∀ (t : Bool) (n m : Nat) (cs bs : List Nat)
      (ls : AppList (LabLineHOL width)) (a : Bool) (b : Nat) (c : AppList (LabLineHOL width)),
      asmByteOffsetOkExact config 0 = true → stackAsmOkExact config first →
      flattenHOL hint t first n m cs bs = (ls,a,b,c) →
      ∀ line ∈ appListAppend ls ++ appListAppend c, lineOkPreHOL config line)
    (ihSecond : ∀ (t : Bool) (n m : Nat) (cs bs : List Nat)
      (ls : AppList (LabLineHOL width)) (a : Bool) (b : Nat) (c : AppList (LabLineHOL width)),
      asmByteOffsetOkExact config 0 = true → stackAsmOkExact config second →
      flattenHOL hint t second n m cs bs = (ls,a,b,c) →
      ∀ line ∈ appListAppend ls ++ appListAppend c, lineOkPreHOL config line)
    : ∀ line ∈ appListAppend lines ++ appListAppend cold, lineOkPreHOL config line := by
  rcases firstResult : flattenHOL hint false first sectionId next conts breaks with ⟨xs, nr1, nx1, cx⟩
  rcases secondResult : flattenHOL hint false second sectionId nx1 conts breaks with
    ⟨ys, nr2, nx2, cy⟩
  have hx := ihFirst false sectionId next conts breaks xs nr1 nx1 cx zero valid.1 firstResult
  have hy := ihSecond false sectionId nx1 conts breaks ys nr2 nx2 cy zero valid.2 secondResult
  simp only [flattenHOL, firstResult, secondResult] at result
  repeat' split at result
  all_goals
    simp only [Prod.mk.injEq] at result
    rcases result with ⟨hLines, _, _, hCold⟩
    subst lines cold
    try simp only [appendList_eq]
    simp only [appListAppend, appendAux, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false]
    simp only [appListAppend, List.mem_append] at hx hy
    grind only [lineOkPreHOL]

/-- Recursive constructor piece under whole-statement structural motives for its subprograms; not a literal flatten_ind case. -/
@[hol "cakeml/compiler/backend/proofs/stack_to_labProofScript.sml" "flatten_line_ok_pre"
  (words_as_type_indexed_bitvec)]
theorem flattenLineOkPreReturnedCallNone {width : Nat} [NeZero width]
    (tail : Bool) (body : HolProg width) (link returnSection returnLabel : Nat)
    (target : Sum Nat Nat) (sectionId next : Nat) (conts breaks : List Nat)
    (lines : AppList (LabLineHOL width)) (done : Bool) (nextAfter : Nat) (cold : AppList (LabLineHOL width))
    (config : AsmConfigExact width) (zero : asmByteOffsetOkExact config 0 = true)
    (valid : stackAsmOkExact config
      (.call (some (body,link,returnSection,returnLabel)) target none))
    (result : flattenHOL hint tail
      (.call (some (body,link,returnSection,returnLabel)) target none)
      sectionId next conts breaks = (lines, done, nextAfter, cold))
    (ihBody : ∀ (t : Bool) (n m : Nat) (cs bs : List Nat)
      (ls : AppList (LabLineHOL width)) (a : Bool) (b : Nat) (c : AppList (LabLineHOL width)),
      asmByteOffsetOkExact config 0 = true → stackAsmOkExact config body →
      flattenHOL hint t body n m cs bs = (ls,a,b,c) →
      ∀ line ∈ appListAppend ls ++ appListAppend c, lineOkPreHOL config line) :
    ∀ line ∈ appListAppend lines ++ appListAppend cold, lineOkPreHOL config line := by
  have hJump : lineOkPreHOL config (compileJumpHOL target) := by
    cases target with
    | inl destination => trivial
    | inr register =>
      simpa [compileJumpHOL, lineOkPreHOL, LabToTarget.cbwToAsmHOL,
        asmOkExact, asmRegOkExact] using valid.1
  rcases bodyResult : flattenHOL hint false body sectionId next conts breaks with
    ⟨xs, nr, after, cx⟩
  have hx := ihBody false sectionId next conts breaks xs nr after cx zero valid.2.1 bodyResult
  simp only [flattenHOL, bodyResult] at result
  simp only [Prod.mk.injEq] at result
  rcases result with ⟨hLines, _, _, hCold⟩
  subst lines cold
  simp only [appendList_eq]
  simp only [appListAppend, appendAux, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false]
  simp only [appListAppend, List.mem_append] at hx
  grind only [lineOkPreHOL]

/-- Recursive constructor piece under whole-statement structural motives for its subprograms; not a literal flatten_ind case. -/
@[hol "cakeml/compiler/backend/proofs/stack_to_labProofScript.sml" "flatten_line_ok_pre"
  (words_as_type_indexed_bitvec)]
theorem flattenLineOkPreReturnedCallSome {width : Nat} [NeZero width]
    (tail : Bool) (body : HolProg width) (link returnSection returnLabel : Nat)
    (target : Sum Nat Nat) (handlerBody : HolProg width)
    (handlerSection handlerLabel : Nat) (sectionId next : Nat) (conts breaks : List Nat)
    (lines : AppList (LabLineHOL width)) (done : Bool) (nextAfter : Nat) (cold : AppList (LabLineHOL width))
    (config : AsmConfigExact width) (zero : asmByteOffsetOkExact config 0 = true)
    (valid : stackAsmOkExact config
      (.call (some (body,link,returnSection,returnLabel)) target (some (handlerBody,handlerSection,handlerLabel))))
    (result : flattenHOL hint tail
      (.call (some (body,link,returnSection,returnLabel)) target (some (handlerBody,handlerSection,handlerLabel)))
      sectionId next conts breaks = (lines, done, nextAfter, cold))
    (ihBody : ∀ (t : Bool) (n m : Nat) (cs bs : List Nat)
      (ls : AppList (LabLineHOL width)) (a : Bool) (b : Nat) (c : AppList (LabLineHOL width)),
      asmByteOffsetOkExact config 0 = true → stackAsmOkExact config body →
      flattenHOL hint t body n m cs bs = (ls,a,b,c) →
      ∀ line ∈ appListAppend ls ++ appListAppend c, lineOkPreHOL config line)
    (ihHandler : ∀ (t : Bool) (n m : Nat) (cs bs : List Nat)
      (ls : AppList (LabLineHOL width)) (a : Bool) (b : Nat) (c : AppList (LabLineHOL width)),
      asmByteOffsetOkExact config 0 = true → stackAsmOkExact config handlerBody →
      flattenHOL hint t handlerBody n m cs bs = (ls,a,b,c) →
      ∀ line ∈ appListAppend ls ++ appListAppend c, lineOkPreHOL config line) :
    ∀ line ∈ appListAppend lines ++ appListAppend cold, lineOkPreHOL config line := by
  have hJump : lineOkPreHOL config (compileJumpHOL target) := by
    cases target with
    | inl destination => trivial
    | inr register =>
      simpa [compileJumpHOL, lineOkPreHOL, LabToTarget.cbwToAsmHOL,
        asmOkExact, asmRegOkExact] using valid.1
  rcases bodyResult : flattenHOL hint false body sectionId next conts breaks with
    ⟨xs, nr1, nx1, cx⟩
  rcases handlerResult : flattenHOL hint false handlerBody sectionId nx1 conts breaks with
    ⟨ys, nr2, nx2, cy⟩
  have hx := ihBody false sectionId next conts breaks xs nr1 nx1 cx zero valid.2.1 bodyResult
  have hy := ihHandler false sectionId nx1 conts breaks ys nr2 nx2 cy zero valid.2.2 handlerResult
  simp only [flattenHOL, bodyResult, handlerResult] at result
  simp only [Prod.mk.injEq] at result
  rcases result with ⟨hLines, _, _, hCold⟩
  subst lines cold
  simp only [appendList_eq]
  simp only [appListAppend, appendAux, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false]
  simp only [appListAppend, List.mem_append] at hx hy
  grind only [lineOkPreHOL]

end Flapjack.Compiler.Backend.StackToLab.Proofs
