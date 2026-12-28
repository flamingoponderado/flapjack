module

public import Flapjack.Compiler.Backend.StackToLab.Proofs.FlattenCorrect.Leaves
public import Flapjack.Compiler.Backend.Semantics.StackSem.EvaluateClock
public import Flapjack.Compiler.Backend.Semantics.StackSem.Measure.CallSites

@[expose] public section

/-! `flatten_correct` control-flow cases `Seq`, `If` and `Loop`
(`stack_to_labProofScript.sml:1321-1460`, `1531-1840`). -/

namespace Flapjack.Compiler.Backend.StackToLab.Proofs.FlattenCorrect
open Flapjack Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Backend.LabSem
open Flapjack.Compiler.Encoders.Asm Flapjack.Compiler.Backend.StackLang
open Flapjack.Compiler.Backend.StackToLab.Proofs.CodeInstalled
open Flapjack.Compiler.Backend.StackToLab.Proofs.StateRel
open Flapjack.Compiler.Backend.StackToLab.Proofs.FlattenHelpers

variable {hint : Nat → Nat} {lay : Nat → Nat → Nat}

section
variable {width : Nat} [NeZero width] {C F : Type}

/-- The conclusion for a result does not depend on the program, tail flag
or next label. -/
theorem flattenConclSome {hint' : Nat → Nat} {p p' : HolProg width} {t t' : Bool} {x : StackSemResult width}
    {s2 : StackSemStateFiniteExact width C F} {n l l' : Nat} {cs bs : List Nat}
    {t1 : Flapjack.Compiler.Backend.LabSem.State width C F}
    (h : FlattenConcl lay hint p t (some x) s2 n l cs bs t1) : FlattenConcl lay hint' p' t' (some x) s2 n l' cs bs t1 := by
  obtain ⟨ck, t2, h⟩ := h
  refine ⟨ck, t2, ?_⟩
  revert h
  cases haltView (some x) with
  | some res => exact id
  | none =>
    simp only [Option.map_some]
    cases resultView x n cs bs <;> exact id

/-- Composition of a LabSem prefix run reaching `t2` with the conclusion of a
following sub-program started in `t2`. -/
theorem flattenConclCompose {hint' : Nat → Nat} {p p' : HolProg width} {t t' : Bool}
    {r : Option (StackSemResult width)} {s2 : StackSemStateFiniteExact width C F}
    {n l l' : Nat} {cs bs : List Nat} {ck : Nat}
    {t1 t2 : Flapjack.Compiler.Backend.LabSem.State width C F}
    (run : ∀ ck1, evaluate { t1 with clock := t1.clock + ck + ck1 } =
      evaluate { t2 with clock := t2.clock + ck1 })
    (e1 : t2.lenReg = t1.lenReg) (e2 : t2.ptrReg = t1.ptrReg) (e3 : t2.len2Reg = t1.len2Reg)
    (e4 : t2.ptr2Reg = t1.ptr2Reg) (e5 : t2.linkReg = t1.linkReg) (pre : t1.code <+: t2.code)
    (hlen : t1.pc + ((appListAppend (flattenHOL hint t p n l cs bs).1).filter
        (fun x => !isLabelHOL x)).length =
      t2.pc + ((appListAppend (flattenHOL hint' t' p' n l' cs bs).1).filter
        (fun x => !isLabelHOL x)).length)
    (h : FlattenConcl lay hint' p' t' r s2 n l' cs bs t2) : FlattenConcl lay hint p t r s2 n l cs bs t1 := by
  obtain ⟨ck', t3, h⟩ := h
  refine ⟨ck + ck', t3, ?_⟩
  revert h
  cases haltView r with
  | some res =>
    rintro ⟨ev, ffi⟩
    refine ⟨?_, ffi⟩
    rw [← Nat.add_assoc, run ck', ev]
  | none =>
    rintro ⟨run2, f1, f2, f3, f4, f5, pre2, rest⟩
    refine ⟨fun ck1 => ?_, by rw [f1, e1], by rw [f2, e2], by rw [f3, e3], by rw [f4, e4],
      by rw [f5, e5], pre.trans pre2, ?_⟩
    · rw [show t1.clock + (ck + ck') + ck1 = t1.clock + ck + (ck' + ck1) by omega, run,
        ← run2 ck1, Nat.add_assoc]
    · revert rest
      cases r.map (fun w => resultView w n cs bs) with
      | none => rintro ⟨hpc, rel⟩; exact ⟨by omega, rel⟩
      | some v => cases v <;> exact id

theorem measureLtOfClockLe {p' p : HolProg width} {s' s : StackSemStateFiniteExact width C F}
    (hc : s'.clock ≤ s.clock) (hs : sizeOf p' < sizeOf p) : MeasureLt p' s' p s := by
  rcases Nat.lt_or_eq_of_le hc with h | h
  · exact .inl h
  · exact .inr ⟨h, hs⟩

/-- Unpacked no-result conclusion of a sub-program. -/
theorem flattenConclNone {p : HolProg width} {t : Bool} {s2 : StackSemStateFiniteExact width C F}
    {n l : Nat} {cs bs : List Nat} {t1 : Flapjack.Compiler.Backend.LabSem.State width C F}
    (h : FlattenConcl lay hint p t none s2 n l cs bs t1) :
    ∃ (ck : Nat) (t2 : Flapjack.Compiler.Backend.LabSem.State width C F),
      (∀ ck1, evaluate { t1 with clock := t1.clock + ck + ck1 } =
        evaluate { t2 with clock := t2.clock + ck1 }) ∧
      t2.lenReg = t1.lenReg ∧ t2.ptrReg = t1.ptrReg ∧ t2.len2Reg = t1.len2Reg ∧
      t2.ptr2Reg = t1.ptr2Reg ∧ t2.linkReg = t1.linkReg ∧ t1.code <+: t2.code ∧
      t2.pc = t1.pc + ((appListAppend (flattenHOL hint t p n l cs bs).1).filter
        (fun x => !isLabelHOL x)).length ∧ stateRel lay s2 t2 := h

/-- Hypotheses of a sub-program run from an intermediate target state. -/
theorem flattenHypsMid {p : HolProg width} {s : StackSemStateFiniteExact width C F} {t : Bool}
    {r : Option (StackSemResult width)} {s2 : StackSemStateFiniteExact width C F}
    {n l : Nat} {cs bs : List Nat} {t1 t2 : Flapjack.Compiler.Backend.LabSem.State width C F}
    (ev : StackSemEvaluate.evaluate (p, s) = (r, s2)) (nerr : r ≠ some .error)
    (rel : stateRel lay s t2)
    (ca : StackProps.callArgs p t1.ptrReg t1.lenReg t1.ptr2Reg t1.len2Reg t1.linkReg)
    (e1 : t2.lenReg = t1.lenReg) (e2 : t2.ptrReg = t1.ptrReg) (e3 : t2.len2Reg = t1.len2Reg)
    (e4 : t2.ptr2Reg = t1.ptr2Reg) (e5 : t2.linkReg = t1.linkReg) (pre : t1.code <+: t2.code)
    (inst : codeInstalled t2.pc (appListAppend (flattenHOL hint t p n l cs bs).1) t1.code)
    (cold : coldInstalled (flattenHOL hint t p n l cs bs).2.2.2 t1.code)
    (labs : ∀ k ∈ cs ++ bs ++ [0], (locToPc n k t1.code).isSome) :
    FlattenHyps lay hint p s t r s2 n l cs bs t2 := by
  refine ⟨ev, nerr, rel, by rw [e1, e2, e3, e4, e5]; exact ca,
    codeInstalledIsPrefix _ _ _ _ ⟨inst, pre⟩, coldInstalledPrefix cold pre,
    fun k hk => isSomeLocToPcPrefix ⟨labs k hk, pre⟩⟩

/-- `Seq` case. -/
theorem flattenCorrectSeq (s1 : StackSemStateFiniteExact width C F) (c1 c2 : HolProg width)
    (ih : FlattenIH lay (.seq c1 c2) s1) : FlattenProp lay (.seq c1 c2) s1 := by
  rintro hint t r s2 n l cs bs t1 ⟨ev, nerr, rel, ca, inst, cold, labs⟩
  rw [StackSemEvaluate.evaluate_seq, StackSemEvaluateClock.fixClockEvaluate] at ev
  simp only [StackProps.callArgs] at ca
  rcases h1 : flattenHOL hint false c1 n l cs bs with ⟨xs, nr1, l1, cx⟩
  rcases h2 : flattenHOL hint false c2 n l1 cs bs with ⟨ys, nr2, l2, cy⟩
  have hflat : appListAppend (flattenHOL hint t (.seq c1 c2) n l cs bs).1 =
      appListAppend xs ++ ((if t then [.label n 1 0] else []) ++ appListAppend ys) := by
    rw [flattenHOL]
    cases t <;> simp [h1, h2, appListAppendAppend, appListAppendList]
  have hcold : (flattenHOL hint t (.seq c1 c2) n l cs bs).2.2.2 = .append cx cy := by
    rw [flattenHOL]; simp [h1, h2]
  rw [hcold] at cold
  obtain ⟨coldX, coldY⟩ := coldInstalledAppend cold
  rw [hflat] at inst
  obtain ⟨instXs, instRest⟩ := codeInstalledAppendImp _ _ _ _ inst
  have instYs : codeInstalled (t1.pc + ((appListAppend xs).filter
      (fun x => !isLabelHOL x)).length) (appListAppend ys) t1.code := by
    cases t
    · simpa using instRest
    · simp only [ite_true, List.singleton_append, codeInstalled_cons, isLabelHOL] at instRest
      exact instRest.2
  have lenFlat : ((appListAppend (flattenHOL hint t (.seq c1 c2) n l cs bs).1).filter
      (fun x => !isLabelHOL x)).length =
      ((appListAppend xs).filter (fun x => !isLabelHOL x)).length +
        ((appListAppend ys).filter (fun x => !isLabelHOL x)).length := by
    rw [hflat]; cases t <;> simp [List.filter_append, isLabelHOL]
  rcases e1 : StackSemEvaluate.evaluate (c1, s1) with ⟨r1, s1'⟩
  rw [e1] at ev
  have lt1 : MeasureLt c1 s1 (.seq c1 c2) s1 :=
    .inr ⟨rfl, StackSemMeasure.seq_first_size_lt c1 c2⟩
  cases r1 with
  | some x =>
    simp only [Prod.mk.injEq] at ev
    obtain ⟨rfl, rfl⟩ := ev
    have := ih c1 s1 lt1 hint false (some x) s1' n l cs bs t1
      ⟨e1, nerr, rel, ca.1, by rw [h1]; exact instXs, by rw [h1]; exact coldX, labs⟩
    exact flattenConclSome this
  | none =>
    simp only at ev
    have c1h := ih c1 s1 lt1 hint false none s1' n l cs bs t1
      ⟨e1, by simp, rel, ca.1, by rw [h1]; exact instXs, by rw [h1]; exact coldX, labs⟩
    obtain ⟨ck, t2, run, f1, f2, f3, f4, f5, pre, hpc, rel2⟩ := flattenConclNone c1h
    rw [h1] at hpc
    have lt2 : MeasureLt c2 s1' (.seq c1 c2) s1 :=
      measureLtOfClockLe (StackSemEvaluateClock.evaluateClock _ _ _ _ e1)
        (StackSemMeasure.seq_second_size_lt c1 c2)
    have c2h := ih c2 s1' lt2 hint false r s2 n l1 cs bs t2
      (flattenHypsMid ev nerr rel2 ca.2 f1 f2 f3 f4 f5 pre
        (by rw [h2, hpc]; exact instYs) (by rw [h2]; exact coldY) labs)
    refine flattenConclCompose run f1 f2 f3 f4 f5 pre ?_ c2h
    simp only [lenFlat, hpc, h2]
    omega

end

end Flapjack.Compiler.Backend.StackToLab.Proofs.FlattenCorrect
