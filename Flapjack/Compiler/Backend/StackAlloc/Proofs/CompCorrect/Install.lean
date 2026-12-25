module

public import Flapjack.Compiler.Backend.StackAlloc.Proofs.CompCorrect.Leaves
public import Flapjack.Misc.Sptree.Wf
import Flapjack.Misc.ProofTactics.Cases

@[expose] public section

/-!
# `stack_allocProof` `comp_correct`: `Install`

The `Install` case of `comp_correct` (`stack_allocProofScript.sml:5297-5894`).
The target's compiler oracle is the source's mapped through `prog_comp`, its
compiler is `compile_rest`, and the source premise
`s.compile = (λc. compile_rest c o MAP prog_comp)` makes both compile the same
code. As in HOL (`spt_eq_thm`, `lookup_union`, `lookup_fromAList`,
`ALOOKUP_APPEND`, `ALOOKUP_MAP_2`, `ALOOKUP_toAList`), the installed compiled code
is the compiled union of the old code and the installed functions.
-/

namespace Flapjack.Compiler.Backend.StackAlloc.CompCorrect

open Flapjack Flapjack.StackSemStateOps Flapjack.Compiler.Backend.StackLang
open Flapjack.StackSemEvaluate Flapjack.Compiler.Backend.StackProps
open Flapjack.Compiler.Backend.DataToWord Flapjack.Compiler.Backend.WordGcFunctions
open ProgCompSupport

variable {width : Nat} [NeZero width] {C F : Type}
variable (anything : WordSemGcFun width) (cr : CompileFn width C)

/-- Lookup in the compiled code: the GC stub, or the compiled function. -/
theorem sptLookup_compile (c : DataToWord.Config) (xs : List (Nat × HolProg width)) (k : Nat) :
    sptLookup k (sptFromAList (compile c xs)) =
      if k = gcStubLocation then some (.seq (wordGcCode c) (.ret 0))
      else (sptAListLookup k xs).map (fun p => (comp k (nextLabHOL p 2) p).1) := by
  rw [sptLookup_sptFromAList, compile, stubs]
  by_cases hk : k = gcStubLocation
  · simp [sptAListLookup, hk]
  · simp [sptAListLookup, hk, sptAListLookup_map_progComp]

/-- The compiled code of an installed union (HOL's `spt_eq_thm` step). -/
theorem compiled_union (c : DataToWord.Config) (code : Spt (HolProg width))
    (progs : List (Nat × HolProg width)) :
    sptUnion (sptFromAList (compile c (sptToAList code))) (sptFromAList (progs.map progComp)) =
      sptFromAList (compile c (sptToAList (sptUnion code (sptFromAList progs)))) := by
  refine (sptEqThm _ _ ⟨sptWfUnion _ _ ⟨sptWfFromAList _, sptWfFromAList _⟩,
    sptWfFromAList _⟩).mpr fun k => ?_
  rw [sptLookup_sptUnion, sptLookup_compile, sptLookup_compile, sptAListLookup_sptToAList,
    sptAListLookup_sptToAList, sptLookup_sptUnion, sptLookup_sptFromAList,
    sptAListLookup_map_progComp, sptLookup_sptFromAList]
  by_cases hk : k = gcStubLocation
  · simp [hk]
  · simp only [hk, ite_false]
    cases sptLookup k code <;> rfl

theorem goal_install (s : StackSemStateFiniteExact width C F) (ptr len dptr dlen ret : Nat) :
    Goal anything cr (.install ptr len dptr dlen ret : HolProg width) s := by
  intro r t m n c regs h hr _ hpre
  rw [evaluate_install] at h
  simp only [hpre.useStack, ite_true] at h
  case_eqs at h
  have h1 := ‹getVar ptr s = some (.word _)›
  have h2 := ‹getVar len s = some (.word _)›
  have h3 := ‹getVar dptr s = some (.word _)›
  have h4 := ‹getVar dlen s = some (.word _)›
  have hcode := ‹wordSemBufferFlush s.codeBuffer _ _ = some _›
  have hdb := ‹wordSemBufferFlush s.dataBuffer _ _ = some _›
  have hprogs := ‹(s.compileOracle 0).2.1 = _ :: _›
  have hcomp := ‹s.compile _ _ = some _›
  have hcond := ‹_ ∧ _ = (s.compileOracle 0).2.2 ∧ _›
  show ∃ ck regs1, evaluate (.install ptr len dptr dlen ret, Tgt anything cr c s ck regs) = _ ∧ _
  rw [hpre.compile] at hcomp
  change cr (s.compileOracle 0).1 ((s.compileOracle 0).2.1.map progComp) = _ at hcomp
  refine ⟨0, (restrictIn regs s.ffiSaveRegs).updateEq (ptr, .loc _ 0), ?_,
    submap_fupdate_both (restrictIn_submap _ hpre.regs), ?_, fun _ => hpre.stack⟩
  · rw [tgt_zero, evaluate_install, getVar_res anything cr c s regs hpre.regs h1,
      getVar_res anything cr c s regs hpre.regs h2, getVar_res anything cr c s regs hpre.regs h3,
      getVar_res anything cr c s regs hpre.regs h4]
    have hoc : (oracleMap ∘ s.compileOracle) 0 =
        ((s.compileOracle 0).1, (s.compileOracle 0).2.1.map progComp,
          (s.compileOracle 0).2.2) := rfl
    have hu := compiled_union c s.code (s.compileOracle 0).2.1
    dsimp only
    rw [hoc]
    dsimp only
    rw [hcode, ite_eq_left rfl, hdb]
    rw [hprogs] at hcomp hu ⊢
    simp only [List.map_cons, progComp] at hcomp hu ⊢
    rw [hcomp]
    dsimp only
    rw [ite_eq_left ⟨hcond.1, hcond.2.1, hcond.2.2⟩]
    simp only [Prod.mk.injEq, true_and, StackSemStateFiniteExact.mk.injEq]
    exact ⟨funext fun _ => rfl, hu, trivial⟩
  · have hb := hpre.buf
    simp only [wordSemBufferFlush] at hdb
    split at hdb
    · simp only [Option.some.injEq, Prod.mk.injEq] at hdb
      obtain ⟨rfl, rfl⟩ := hdb
      rw [← hcond.2.1]
      unfold BufBound at hb ⊢
      simp only [List.length_append, List.length_nil]
      omega
    · simp at hdb

end Flapjack.Compiler.Backend.StackAlloc.CompCorrect
