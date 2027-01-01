module

public import Flapjack.Compiler.Backend.Semantics.ClosSem.EvaluateOracleAdvance
public import Flapjack.Misc.Disjoint
public import Mathlib.Data.Set.Basic

@[expose] public section

/-! Oracle shift and installed-code invariants for closure evaluation. -/
namespace Flapjack.Compiler.Backend.ClosProps
open Flapjack ClosSem Flapjack.SemanticPrimitivesHOL

namespace EvaluateCodePort
/-- The closure state uses the canonical finite-map representation. -/
theorem holFmapAsFiniteSupportWitness {C F : Type} :
    (∀ state : StateBroad C F, (State.ofBroad state).toBroad = state) ∧
      (∀ state : State C F, State.ofBroad state.toBroad = state) :=
  ClosSem.holFmapAsFiniteSupportWitness
end EvaluateCodePort

private theorem oracleCodeEntries_eq_flatten {C : Type} (oracle : CompileOracle C) (n : Nat) :
    oracleCodeEntries oracle n =
      List.flatten (List.map (fun entry => entry.2.2) (Flapjack.genlist oracle n)) := by
  unfold oracleCodeEntries
  induction Flapjack.genlist oracle n with
  | nil => rfl
  | cons entry rest ih =>
    simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, ih]

/-- Original `evaluate_code`: evaluation advances the oracle by a finite shift
and installs exactly the oracle's auxiliary code entries.
Length note: HOL is 12 lines (825-836); Lean is 38 lines (theorem and proof
with the shared witness and flatten helper), about 3.2x. The oracle-code
induction is in ClosSem/EvaluateOracleAdvance.lean (865 lines; HOL proves it
in evaluate_code_lemma). -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "evaluate_code"
  (fmap_as_finite_support := [refs, code])]
theorem evaluate_code {C F : Type} (xs : List ClosLang.Exp) (env : List ClosSem.Value)
    (s : State C F) (res : Result (List ClosSem.Value) ClosSem.Value) (s1 : State C F)
    (h : evaluate xs env s = (res, s1)) :
    ∃ n : Nat,
      s1.compileOracle = Flapjack.holShiftSeq n s.compileOracle ∧
      let ls : List (Nat × Nat × ClosLang.Exp) :=
        List.flatten (List.map (fun entry => entry.2.2) (Flapjack.genlist s.compileOracle n))
      s1.code = s.code.updateListEq ls ∧
      (ls.map Prod.fst).Nodup ∧
      holDisjoint s.code.dom { key | key ∈ ls.map Prod.fst } := by
  obtain ⟨n, hor, hcode, hnodup, hdisj⟩ := evaluate_trace_advance.1 xs env s s1 res h
  rw [oracleCodeEntries_eq_flatten] at hcode hnodup hdisj
  refine ⟨n, hor, ?_⟩
  dsimp only
  refine ⟨hcode, hnodup, ?_⟩
  rw [holDisjoint, Set.eq_empty_iff_forall_notMem]
  intro key hkey
  rw [Set.mem_inter_iff] at hkey
  exact hkey.1 (hdisj key hkey.2)

/-- Original `evaluate_app_code`: closure application advances the oracle by a
finite shift and installs exactly the oracle's auxiliary code entries.
Length note: HOL is 12 lines (838-849); Lean is 40 lines (theorem and proof
with the shared witness and flatten helper), about 3.3x. The oracle-code
induction is in ClosSem/EvaluateOracleAdvance.lean (865 lines; HOL proves it
in evaluate_code_lemma). -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "evaluate_app_code"
  (fmap_as_finite_support := [refs, code])]
theorem evaluate_app_code {C F : Type} (lopt : Option Nat) (f : ClosSem.Value)
    (args : List ClosSem.Value) (s : State C F)
    (res : Result (List ClosSem.Value) ClosSem.Value) (s1 : State C F)
    (h : evaluateApp lopt f args s = (res, s1)) :
    ∃ n : Nat,
      s1.compileOracle = Flapjack.holShiftSeq n s.compileOracle ∧
      let ls : List (Nat × Nat × ClosLang.Exp) :=
        List.flatten (List.map (fun entry => entry.2.2) (Flapjack.genlist s.compileOracle n))
      s1.code = s.code.updateListEq ls ∧
      (ls.map Prod.fst).Nodup ∧
      holDisjoint s.code.dom { key | key ∈ ls.map Prod.fst } := by
  obtain ⟨n, hor, hcode, hnodup, hdisj⟩ :=
    evaluate_trace_advance.2 (s.clock + 1) lopt f args s s1 res (Nat.lt_succ_self s.clock) h
  rw [oracleCodeEntries_eq_flatten] at hcode hnodup hdisj
  refine ⟨n, hor, ?_⟩
  dsimp only
  refine ⟨hcode, hnodup, ?_⟩
  rw [holDisjoint, Set.eq_empty_iff_forall_notMem]
  intro key hkey
  rw [Set.mem_inter_iff] at hkey
  exact hkey.1 (hdisj key hkey.2)

end Flapjack.Compiler.Backend.ClosProps
