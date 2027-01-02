module

public import Flapjack.Compiler.Backend.LabFilter.Proofs.FilterCorrect
public import Flapjack.Compiler.Backend.LabProps.SemanticsOfClock

@[expose] public section

namespace Flapjack.Compiler.Backend.LabFilter.Proofs
open Flapjack Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Encoders.Asm
open Flapjack.Compiler.Backend.LabSem Flapjack.Compiler.Backend.LabFilter
open Flapjack.Compiler.Backend.LabProps

/-- Flapjack infrastructure applying the full simulation at an arbitrary clock;
no separate HOL declaration names this projection. -/
private theorem simulateAtClock {width : Nat} [NeZero width] {C F : Type}
    (s t : Flapjack.Compiler.Backend.LabSem.State width C F) (hr : stateRel s t) (clock : Nat) :
    ∃ extra, (evaluate {t with clock := clock + extra}).1 = (evaluate {s with clock := clock}).1 ∧
      (evaluate {t with clock := clock + extra}).2.ffi = (evaluate {s with clock := clock}).2.ffi := by
  have hrc : stateRel {s with clock := clock} {t with clock := clock} := by
    rcases hr with ⟨⟨compile, hs, hcomp⟩, hf⟩
    subst s
    exact ⟨⟨compile, rfl, hcomp⟩, hf⟩
  obtain ⟨extra, next, he, hf⟩ := filterCorrect {s with clock := clock} {t with clock := clock}
    (evaluate {s with clock := clock}).1 (evaluate {s with clock := clock}).2
    ⟨rfl, hrc, hrc.2⟩
  refine ⟨extra, ?_, ?_⟩
  · simpa only [Prod.fst] using congrArg Prod.fst he
  · simpa only [he] using hf.symm

/-- Full original local semantics lift, including fail, optional terminating
choice and the complete divergence trace LUB. All observation and cofinality
facts are derived from full evaluator simulation and native clock laws
(`LabProps.semantics_eq_of_clock`). -/
@[hol "cakeml/compiler/backend/proofs/lab_filterProofScript.sml" "state_rel_IMP_sem_EQ_sem"
  (words_as_type_indexed_bitvec)]
theorem stateRelImpSemEqSem {width : Nat} [NeZero width] {C : Type} {F : Type}
    (s t : Flapjack.Compiler.Backend.LabSem.State width C F) :
    stateRel s t → semantics s = semantics t := by
  exact fun hr => semantics_eq_of_clock s t (simulateAtClock s t hr)

/-- Full original zero-PC filter theorem. Both source nonfailed conjuncts are
retained, together with the existential compiler/oracle record transformation. -/
@[hol "cakeml/compiler/backend/proofs/lab_filterProofScript.sml" "filter_skip_semantics"
  (words_as_type_indexed_bitvec)]
theorem filterSkipSemantics {width : Nat} [NeZero width] {C : Type} {F : Type}
    (s t : Flapjack.Compiler.Backend.LabSem.State width C F) :
    t.pc = 0 ∧ t.failed = false ∧
      (∃ sourceCompile,
        s = {t with
          code := filterSkip t.code
          compileOracle := fun n => ((t.compileOracle n).1, filterSkip (t.compileOracle n).2)
          compile := sourceCompile} ∧
        t.compile = fun configuration program => sourceCompile configuration (filterSkip program)) ∧
      t.failed = false → semantics s = semantics t := by
  rintro ⟨hpc, hfailed, ⟨sourceCompile, hs, hcompile⟩, _⟩
  apply stateRelImpSemEqSem
  refine ⟨⟨sourceCompile, ?_, hcompile⟩, hfailed⟩
  have hadj : adjustPc t.pc t.code = t.pc := by rw [hpc, adjustPc.eq_def]; simp
  simpa only [hadj] using hs

end Flapjack.Compiler.Backend.LabFilter.Proofs
