module

public import Flapjack.Compiler.Inference.InferEComplete
public import Flapjack.Compiler.Inference.Infer.Completion
public import Flapjack.Compiler.Inference.InferProps.Constraints
public import Flapjack.Compiler.Inference.Unify.CompatComplete
public import Flapjack.FiniteMap.Exact.Submap

@[expose] public section

/-! Pure-constraint lemmas at the start of `infer_eCompleteScript.sml`. -/
namespace Flapjack.Compiler.Inference.InferEComplete
open Flapjack Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.InferProps.Constraints
  Flapjack.Compiler.Inference.Unify

private theorem finiteMapWitness (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

private theorem finiteMapWitnessAll (s : HolFiniteMapExact Nat InferT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup = s.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

private theorem holFmapAsFiniteSupportParamWitness_pureAddConstraintsSuccess_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

private theorem holFmapAsFiniteSupportParamWitness_pureAddConstraintsSuccess_s0
    (s0 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).lookup key = s0.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).finiteSupport =
        s0.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0) = s0 :=
  finiteMapWitness s0 key

/-- Original `pure_add_constraints_success`: a successful completion from a
well-formed substitution extends it, enlarges its defined domain, is compatible
with it, and stays well formed.  The constraint-completion relation uses
`tUnifyModel` and `tWalkstar`, equal to HOL's definitions for well-formed
substitutions only.  Outside t_wfs HOL leaves t_unify/t_walkstar unspecified
and Lean makes a choice.  The source binder `s'` is named `s0` in Lean.
Length note: HOL is 17 lines from the Theorem line through QED (12-28); Lean
is 23 lines (about 1.4x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "pure_add_constraints_success"
  (fmap_as_finite_support_parameters := [s, s0])]
theorem pureAddConstraintsSuccess (s : HolFiniteMapExact Nat InferT)
    (constraints : List (InferT × InferT)) (s0 : HolFiniteMapExact Nat InferT)
    (h : tWfs s ∧ pureAddConstraints s constraints s0) :
    s.submap s0 ∧ s.domain ⊆ s0.domain ∧ tCompat s s0 ∧ tWfs s0 := by
  induction constraints generalizing s with
  | nil =>
    rcases h with ⟨hw, hp⟩
    simp only [pureAddConstraints] at hp
    subst s0
    exact ⟨HolFiniteMapExact.submap_refl s, fun _ hk => hk,
      tCompatRefl s hw, hw⟩
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    rcases h with ⟨hw, hp⟩
    simp only [pureAddConstraints] at hp
    rcases hp with ⟨mid, huni, hrest⟩
    have hmidW : tWfs mid := tUnifyWfs s a b mid ⟨hw, huni⟩
    have hsound := tUnifyModelSound s a b mid ⟨hw, huni⟩
    have hcomp1 : tCompat s mid := submapTCompat mid s ⟨hsound.1, hsound.2.1⟩
    rcases ih mid ⟨hmidW, hrest⟩ with ⟨hsub2, hdom2, hcomp2, hw2⟩
    refine ⟨HolFiniteMapExact.submap_trans hsound.2.1 hsub2, ?_, ?_, hw2⟩
    · intro k hk
      exact hdom2 (HolFiniteMapExact.submapFdomSubset s mid hsound.2.1 hk)
    · exact tCompatTrans s mid s0 ⟨hcomp1, hcomp2⟩

private theorem holFmapAsFiniteSupportParamWitness_tCompatPureAddConstraints1_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

private theorem holFmapAsFiniteSupportParamWitness_tCompatPureAddConstraints1_sx
    (sx : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad sx)).lookup key = sx.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad sx)).finiteSupport =
        sx.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad sx) = sx :=
  finiteMapWitness sx key

private theorem holFmapAsFiniteSupportExistentialWitness_tCompatPureAddConstraints1_si
    (si : HolFiniteMapExact Nat InferT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad si)).lookup = si.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad si)).finiteSupport =
        si.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad si) = si :=
  finiteMapWitnessAll si

/-- Original `t_compat_pure_add_constraints_1`: if a constraint list is
normalized equally under a compatible solution, some completion of that list
remains compatible with the solution.  The constraint-completion relation uses
`tUnifyModel` and `tWalkstar`, equal to HOL's definitions for well-formed
substitutions only.  Outside t_wfs HOL leaves t_unify/t_walkstar unspecified
and Lean makes a choice.
Length note: HOL is 12 lines from the Theorem line through QED (31-42); Lean
is 17 lines (about 1.4x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "t_compat_pure_add_constraints_1"
  (fmap_as_finite_support_parameters := [s, sx])
  (fmap_as_finite_support_existentials := [si])]
theorem tCompatPureAddConstraints1 (ls : List (InferT × InferT))
    (s : HolFiniteMapExact Nat InferT) (sx : HolFiniteMapExact Nat InferT)
    (h : tCompat s sx ∧
      ∀ p ∈ ls, tWalkstar sx p.1 = tWalkstar sx p.2) :
    ∃ si : HolFiniteMapExact Nat InferT,
      pureAddConstraints s ls si ∧ tCompat si sx := by
  induction ls generalizing s with
  | nil =>
    exact ⟨s, by simp [pureAddConstraints], h.1⟩
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    rcases h with ⟨hc, hall⟩
    simp only [List.mem_cons, forall_eq_or_imp] at hall
    obtain ⟨mid, huni, hmidCompat⟩ :=
      tCompatUnifyModelComplete s a b sx ⟨hc, hall.1⟩
    obtain ⟨si, hrest, hsi⟩ := ih mid ⟨hmidCompat, hall.2⟩
    exact ⟨si, ⟨mid, huni, hrest⟩, hsi⟩

private theorem holFmapAsFiniteSupportParamWitness_tCompatPureAddConstraints2_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

private theorem holFmapAsFiniteSupportParamWitness_tCompatPureAddConstraints2_sx
    (sx : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad sx)).lookup key = sx.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad sx)).finiteSupport =
        sx.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad sx) = sx :=
  finiteMapWitness sx key

/-- Original `t_compat_pure_add_constraints_2`: successful completion from a
well-formed substitution makes every constraint pair normalize equally under
the result.  The constraint-completion relation uses `tUnifyModel` and
`tWalkstar`, equal to HOL's definitions for well-formed substitutions only.
Outside t_wfs HOL leaves t_unify/t_walkstar unspecified and Lean makes a
choice.  The theorem carries the tWfs s premise.
Length note: HOL is 20 lines from the Theorem line through QED (45-64); Lean
is 25 lines (about 1.3x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "t_compat_pure_add_constraints_2"
  (fmap_as_finite_support_parameters := [s, sx])]
theorem tCompatPureAddConstraints2 (ls : List (InferT × InferT))
    (s : HolFiniteMapExact Nat InferT) (sx : HolFiniteMapExact Nat InferT)
    (h : tWfs s ∧ pureAddConstraints s ls sx) :
    ∀ p ∈ ls, tWalkstar sx p.1 = tWalkstar sx p.2 := by
  induction ls generalizing s with
  | nil =>
    intro p hp
    simp at hp
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    rcases h with ⟨hw, hp⟩
    simp only [pureAddConstraints] at hp
    rcases hp with ⟨mid, huni, hrest⟩
    have hmidW : tWfs mid := tUnifyWfs s a b mid ⟨hw, huni⟩
    have hsound := tUnifyModelSound s a b mid ⟨hw, huni⟩
    have hcomp := (pureAddConstraintsSuccess mid rest sx ⟨hmidW, hrest⟩).2.2.1
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · calc
        tWalkstar sx a = tWalkstar sx (tWalkstar mid a) :=
          (hcomp.2.2 a).symm
        _ = tWalkstar sx (tWalkstar mid b) := by rw [hsound.2.2]
        _ = tWalkstar sx b := hcomp.2.2 b
    · exact ih mid ⟨hmidW, hrest⟩ q hq

private theorem holFmapAsFiniteSupportParamWitness_pureAddConstraintsFunctional_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

private theorem holFmapAsFiniteSupportParamWitness_pureAddConstraintsFunctional_s1
    (s1 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).lookup key = s1.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1)).finiteSupport =
        s1.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s1) = s1 :=
  finiteMapWitness s1 key

private theorem holFmapAsFiniteSupportParamWitness_pureAddConstraintsFunctional_s2
    (s2 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).lookup key = s2.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2)).finiteSupport =
        s2.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s2) = s2 :=
  finiteMapWitness s2 key

/-- Original `pure_add_constraints_functional`: a constraint list determines at
most one result from a well-formed substitution.  The source binders `s'` and
`s''` are named `s1` and `s2` in Lean.  The constraint-completion relation uses
`tUnifyModel` and `tWalkstar`, equal to HOL's definitions for well-formed
substitutions only.  Outside t_wfs HOL leaves t_unify/t_walkstar unspecified
and Lean makes a choice.  The theorem carries the tWfs s premise.
Length note: HOL is 15 lines from the Theorem line through QED (67-81); Lean
is 22 lines (about 1.5x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "pure_add_constraints_functional"
  (fmap_as_finite_support_parameters := [s, s1, s2])]
theorem pureAddConstraintsFunctional (constraints : List (InferT × InferT))
    (s : HolFiniteMapExact Nat InferT) (s1 : HolFiniteMapExact Nat InferT)
    (s2 : HolFiniteMapExact Nat InferT)
    (h : tWfs s ∧ pureAddConstraints s constraints s1 ∧
      pureAddConstraints s constraints s2) : s1 = s2 := by
  induction constraints generalizing s with
  | nil =>
    rcases h with ⟨_, h1, h2⟩
    simp only [pureAddConstraints] at h1 h2
    exact h1.symm.trans h2
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    rcases h with ⟨hw, h1, h2⟩
    simp only [pureAddConstraints] at h1 h2
    rcases h1 with ⟨m1, hu1, hr1⟩
    rcases h2 with ⟨m2, hu2, hr2⟩
    have hm : m1 = m2 := by
      rw [hu1] at hu2
      exact Option.some.inj hu2
    subst hm
    have hmW : tWfs m1 := tUnifyWfs s a b m1 ⟨hw, hu1⟩
    exact ih m1 ⟨hmW, hr1, hr2⟩

private theorem holFmapAsFiniteSupportParamWitness_pureAddConstraintsSwapLemma_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

private theorem holFmapAsFiniteSupportParamWitness_pureAddConstraintsSwapLemma_sx
    (sx : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad sx)).lookup key = sx.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad sx)).finiteSupport =
        sx.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad sx) = sx :=
  finiteMapWitness sx key

private theorem holFmapAsFiniteSupportExistentialWitness_pureAddConstraintsSwapLemma_si
    (si : HolFiniteMapExact Nat InferT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad si)).lookup = si.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad si)).finiteSupport =
        si.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad si) = si :=
  finiteMapWitnessAll si

/-- Original `pure_add_constraints_swap_lemma`: swapping the two concatenated
constraint lists preserves satisfiability with a compatible result.  Free
variables are bound in first-occurrence order s, a, b, sx.  The
constraint-completion relation uses `tUnifyModel` and `tWalkstar`, equal to
HOL's definitions for well-formed substitutions only.  Outside t_wfs HOL leaves
t_unify/t_walkstar unspecified and Lean makes a choice.  The theorem carries
the tWfs s premise.
Length note: HOL is 21 lines from the Theorem line through QED (84-104); Lean
is 21 lines (about 1.0x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "pure_add_constraints_swap_lemma"
  (fmap_as_finite_support_parameters := [s, sx])
  (fmap_as_finite_support_existentials := [si])]
theorem pureAddConstraintsSwapLemma (s : HolFiniteMapExact Nat InferT)
    (a : List (InferT × InferT)) (b : List (InferT × InferT))
    (sx : HolFiniteMapExact Nat InferT)
    (h : tWfs s ∧ pureAddConstraints s (a ++ b) sx) :
    ∃ si : HolFiniteMapExact Nat InferT,
      pureAddConstraints s (b ++ a) si ∧ tCompat si sx := by
  rcases h with ⟨hw, hpure⟩
  have hall : ∀ p ∈ a ++ b, tWalkstar sx p.1 = tWalkstar sx p.2 :=
    tCompatPureAddConstraints2 (a ++ b) s sx ⟨hw, hpure⟩
  have hcompat : tCompat s sx :=
    (pureAddConstraintsSuccess s (a ++ b) sx ⟨hw, hpure⟩).2.2.1
  have hallA : ∀ p ∈ a, tWalkstar sx p.1 = tWalkstar sx p.2 :=
    fun p hp => hall p (List.mem_append_left b hp)
  have hallB : ∀ p ∈ b, tWalkstar sx p.1 = tWalkstar sx p.2 :=
    fun p hp => hall p (List.mem_append_right a hp)
  obtain ⟨si, hbPure, hsiCompat⟩ :=
    tCompatPureAddConstraints1 b s sx ⟨hcompat, hallB⟩
  obtain ⟨si2, haPure, hsi2Compat⟩ :=
    tCompatPureAddConstraints1 a si sx ⟨hsiCompat, hallA⟩
  refine ⟨si2, ?_, hsi2Compat⟩
  exact (pureAddConstraintsAppend s b si2 a).2 ⟨si, hbPure, haPure⟩

private theorem holFmapAsFiniteSupportParamWitness_pureAddConstraintsSwap_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

private theorem holFmapAsFiniteSupportParamWitness_pureAddConstraintsSwap_sx
    (sx : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad sx)).lookup key = sx.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad sx)).finiteSupport =
        sx.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad sx) = sx :=
  finiteMapWitness sx key

private theorem holFmapAsFiniteSupportExistentialWitness_pureAddConstraintsSwap_si
    (si : HolFiniteMapExact Nat InferT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad si)).lookup = si.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad si)).finiteSupport =
        si.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad si) = si :=
  finiteMapWitnessAll si

/-- Original `pure_add_constraints_swap`: swapping the concatenated constraint
lists preserves satisfiability, and the swapped result and original result are
mutually compatible.  Free variables are bound in first-occurrence order s, a,
b, sx.  The constraint-completion relation uses `tUnifyModel` and `tWalkstar`,
equal to HOL's definitions for well-formed substitutions only.  Outside t_wfs
HOL leaves t_unify/t_walkstar unspecified and Lean makes a choice.  The theorem
carries the tWfs s premise.
Length note: HOL is 15 lines from the Theorem line through QED (106-120); Lean
is 14 lines (about 0.9x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "pure_add_constraints_swap" 106
  (fmap_as_finite_support_parameters := [s, sx])
  (fmap_as_finite_support_existentials := [si])]
theorem pureAddConstraintsSwap (s : HolFiniteMapExact Nat InferT)
    (a : List (InferT × InferT)) (b : List (InferT × InferT))
    (sx : HolFiniteMapExact Nat InferT)
    (h : tWfs s ∧ pureAddConstraints s (a ++ b) sx) :
    ∃ si : HolFiniteMapExact Nat InferT,
      pureAddConstraints s (b ++ a) si ∧ tCompat si sx ∧ tCompat sx si := by
  rcases h with ⟨hw, hpure⟩
  obtain ⟨si, hsi, hcompat⟩ := pureAddConstraintsSwapLemma s a b sx ⟨hw, hpure⟩
  obtain ⟨si2, hsi2, hcompat2⟩ := pureAddConstraintsSwapLemma s b a si ⟨hw, hsi⟩
  have heq : si2 = sx :=
    pureAddConstraintsFunctional (a ++ b) s si2 sx ⟨hw, hsi2, hpure⟩
  refine ⟨si, hsi, hcompat, ?_⟩
  rw [← heq]
  exact hcompat2

end Flapjack.Compiler.Inference.InferEComplete
