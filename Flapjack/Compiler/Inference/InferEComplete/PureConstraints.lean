module

public import Flapjack.Compiler.Inference.InferEComplete
public import Flapjack.Compiler.Inference.Infer.Completion
public import Flapjack.Compiler.Inference.InferProps.CheckMonotone
public import Flapjack.Compiler.Inference.InferProps.CheckVars
public import Flapjack.Compiler.Inference.InferProps.Constraints
public import Flapjack.Compiler.Inference.InferProps.DeBruijn.IncCheck
public import Flapjack.Compiler.Inference.InferProps.DeBruijn.Walkstar
public import Flapjack.Compiler.Inference.InferProps.DeBruijn.WellFounded
public import Flapjack.Compiler.Inference.Unify.CompatComplete
public import Flapjack.Compiler.Inference.Unify.Extension
public import Flapjack.Compiler.Inference.Unify.ListUnification
public import Flapjack.Compiler.Inference.Unify.Occurs.Encoding
public import Flapjack.Compiler.Inference.Unify.Substitution
public import Flapjack.Compiler.Inference.Unify.Walk
public import Flapjack.Compiler.Inference.Unify.Walk.Term
public import Flapjack.FiniteMap.CardinalityExact
public import Flapjack.FiniteMap.DomExact
public import Flapjack.FiniteMap.Exact.Submap
public import Flapjack.Misc.FiniteMapRange

@[expose] public section

/-! Pure-constraint lemmas at the start of `infer_eCompleteScript.sml`. -/
namespace Flapjack.Compiler.Inference.InferEComplete
open Flapjack Flapjack.TypeSystemHOL Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.InferProps.Constraints
  Flapjack.Compiler.Inference.EnvRel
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

private theorem holFmapAsFiniteSupportParamWitness_extendTVRWF_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

/-- Original `extend_t_vR_WF`: updating a well-founded inference substitution
at a fresh-side binding whose type has no type variables preserves
well-foundedness of the dependency relation.  Free variables are bound in
first-occurrence order lim, n, s, uvar.  Length note: HOL is 14 lines from the
Theorem line through QED (126-139). Lean is 23 lines (about 1.6x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "extend_t_vR_WF"
  (fmap_as_finite_support_parameters := [s])]
theorem extendTVRWF (lim : Nat) (n : InferT)
    (s : HolFiniteMapExact Nat InferT) (uvar : Nat)
    (h : checkT lim (fun _ => False) n ∧ WellFounded (tVR s)) :
    WellFounded (tVR (s.updateEq (uvar, n))) := by
  rcases h with ⟨hcheck, hwf⟩
  apply Subrelation.wf _ hwf
  intro y x edge
  by_cases hx : x = uvar
  · subst hx
    have hedge := (tVREqn (s.updateEq (x, n)) x y).mp edge
    have hlook : (s.updateEq (x, n)).lookup x = some n := by
      simp [HolFiniteMapExact.updateEq, FUPDATE_HOL]
    rw [hlook] at hedge
    have hedge' : tVars n y := by simpa using hedge
    have hbelow := checkTTVars lim (fun _ => False) n hcheck
    have hfalse : (fun _ : Nat => False) y :=
      hbelow (by simpa [Set.ofPred] using hedge')
    exact hfalse.elim
  · have hedge := (tVREqn (s.updateEq (uvar, n)) x y).mp edge
    have hlook : (s.updateEq (uvar, n)).lookup x = s.lookup x := by
      simp [HolFiniteMapExact.updateEq, FUPDATE_HOL, hx]
    rw [hlook] at hedge
    exact (tVREqn s x y).mpr hedge

private theorem checkTListOfForall {n : Nat} {uvars : Nat → Prop}
    {ts : List InferT} (h : ∀ t ∈ ts, checkT n uvars t) :
    checkTList n uvars ts := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [checkTList_cons]
    exact ⟨h.1, ih h.2⟩

mutual
private theorem notTOcType (t : InferT)
    (s : HolFiniteMapExact Nat InferT) (v lim : Nat)
    (hw : tWfs s) (hcheck : checkT lim (fun _ => False) t) :
    ¬ tOc s t v := by
  cases t with
  | varDb k =>
    rw [tOcEqn s hw, tWalkEqn.2.2]
    exact id
  | uvar k => simp at hcheck
  | app ts tc =>
    have hlist : checkTList lim (fun _ => False) ts :=
      (checkT_app lim tc (fun _ => False) ts).mp hcheck
    intro hoc
    rw [tOcEqn s hw, tWalkEqn.2.1] at hoc
    simp only at hoc
    rcases hoc with ⟨a, ha, hocA⟩
    exact notTOcList ts s v lim hw hlist a ha hocA
termination_by sizeOf t

private theorem notTOcList (ts : List InferT)
    (s : HolFiniteMapExact Nat InferT) (v lim : Nat)
    (hw : tWfs s) (hlist : checkTList lim (fun _ => False) ts) :
    ∀ t ∈ ts, ¬ tOc s t v := by
  cases ts with
  | nil =>
    intro t ht
    simp at ht
  | cons a rest =>
    have h' := (checkTList_cons lim (fun _ => False) a rest).mp hlist
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with hta | ht
    · subst t
      exact notTOcType a s v lim hw h'.1
    · exact notTOcList rest s v lim hw h'.2 t ht
termination_by sizeOf ts
end

private theorem holFmapAsFiniteSupportParamWitness_notTOc_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

/-- Original `not_t_oc`: a checked type with no unification variables has no
occurrence of any variable under a well-formed substitution, for both a type
and a list.  The second conjunct retains the source's unused binder `t` at an
independent type variable `α` (named `_t` in Lean).  The occurrence model is
the model equal to HOL's definition only under t_wfs.  This theorem carries
t_wfs s.  Length note: HOL is 14 lines from the Theorem line through QED
(141-154). Lean is 16 lines plus 48 lines of private helpers, 64 including
helpers (about 4.6x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml" "not_t_oc"
  (fmap_as_finite_support_parameters := [s])]
theorem notTOc {α : Type} :
    (∀ (t : InferT) (s : HolFiniteMapExact Nat InferT) (v lim : Nat),
      tWfs s ∧ checkT lim (fun _ => False) t → ¬ tOc s t v) ∧
    ∀ (ts : List InferT) (s : HolFiniteMapExact Nat InferT) (_t : α)
      (v lim : Nat),
      tWfs s ∧ (∀ t ∈ ts, checkT lim (fun _ => False) t) →
        ¬ ∃ t ∈ ts, tOc s t v := by
  constructor
  · intro t s v lim h
    exact notTOcType t s v lim h.1 h.2
  · intro ts s _t v lim h
    have hlist : checkTList lim (fun _ => False) ts :=
      checkTListOfForall h.2
    intro hex
    rcases hex with ⟨a, ha, hoc⟩
    exact notTOcList ts s v lim h.1 hlist a ha hoc

private theorem holFmapAsFiniteSupportParamWitness_fdomExtend_s
    {α : Type} (s : HolFiniteMapExact Nat α) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

/-- Original `FDOM_extend`: updating at the next fresh identifier turns a domain
exactly `count next_uvar` into `count (SUC next_uvar)`.  The source free
variables are bound in first-occurrence order s, next_uvar, n with independent
value type α.  Length note: HOL is 10 lines from the Theorem line through QED
(156-165). Lean is 8 lines (about 0.8x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "FDOM_extend"
  (fmap_as_finite_support_parameters := [s])]
theorem fdomExtend {α : Type} (s : HolFiniteMapExact Nat α)
    (nextUvar : Nat) (n : α)
    (h : s.domain = {k : Nat | k < nextUvar}) :
    (s.updateEq (nextUvar, n)).domain = {k : Nat | k < Nat.succ nextUvar} := by
  rw [HolFiniteMapExact.domain_updateEq, h]
  ext k
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
  omega

private theorem tUnifyUvarFresh (s : HolFiniteMapExact Nat InferT)
    (hw : tWfs s) (u : InferT) (lim nextUvar : Nat)
    (hcheck : checkT lim (fun _ => False) u)
    (hlook : s.lookup nextUvar = none) :
    tUnifyModel s (.uvar nextUvar) u = some (s.updateEq (nextUvar, u)) := by
  have hwalkUvar : tWalk s (.uvar nextUvar) = .uvar nextUvar := by
    rw [tWalkEqn.1, tVwalkEq s hw nextUvar, hlook]
  cases u with
  | uvar v => simp at hcheck
  | varDb n =>
    have hwalkU : tWalk s (.varDb n) = .varDb n := tWalkEqn.2.2 s n
    have hnot : ¬ tOc s (.varDb n) nextUvar :=
      (notTOc (α := Unit)).1 (.varDb n) s nextUvar lim ⟨hw, hcheck⟩
    rw [tUnifyEqn (t1 := .uvar nextUvar) (t2 := .varDb n) s hw]
    simp only [hwalkUvar, hwalkU]
    rw [tExtSCheckEqn]
    simp [hnot]
  | app ts tc =>
    have hwalkU : tWalk s (.app ts tc) = .app ts tc := tWalkEqn.2.1 s ts tc
    have hnot : ¬ tOc s (.app ts tc) nextUvar :=
      (notTOc (α := Unit)).1 (.app ts tc) s nextUvar lim ⟨hw, hcheck⟩
    rw [tUnifyEqn (t1 := .uvar nextUvar) (t2 := .app ts tc) s hw]
    simp only [hwalkUvar, hwalkU]
    rw [tExtSCheckEqn]
    simp [hnot]

private theorem holFmapAsFiniteSupportParamWitness_pureAddConstraintsExists_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

/-- Original `pure_add_constraints_exists`: from a well-formed substitution
whose domain is exactly `count next_uvar`, any list of types closed at `lim`
extends the substitution with fresh unification variables for its elements by
pure constraints.  Lean expands the source's local lets in the conclusion with
COUNT_LIST as List.range and `|++` as updateListEq.  The constraint-completion
relation uses tUnifyModel and tWalkstar, equal to HOL's definitions for
well-formed substitutions only.  Outside t_wfs HOL leaves t_unify/t_walkstar
unspecified and Lean makes a choice.  The theorem carries tWfs s.
Length note: HOL is 43 lines from the Theorem line through QED (167-209).
Lean is 59 lines plus 25 lines of a private helper, 84 including the helper
(about 2.0x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "pure_add_constraints_exists"
  (fmap_as_finite_support_parameters := [s])]
theorem pureAddConstraintsExists (s : HolFiniteMapExact Nat InferT)
    (ts : List SemanticT) (nextUvar lim : Nat)
    (h : tWfs s ∧ s.domain = {k : Nat | k < nextUvar} ∧
      ∀ t ∈ ts, checkFreevars lim [] t = true) :
    let tys := (List.range ts.length).map (fun n => nextUvar + n)
    let targs := ts.map unconvertT
    let constraints := (tys.map InferT.uvar).zip targs
    let extension := tys.zip targs
    pureAddConstraints s constraints (s.updateListEq extension) := by
  revert s nextUvar h
  induction ts with
  | nil =>
    intro s nextUvar h
    simp [pureAddConstraints, HolFiniteMapExact.updateListEq]
  | cons hd rest ih =>
    intro s nextUvar h
    rcases h with ⟨hw, hdom, hcheckAll⟩
    simp only [List.mem_cons, forall_eq_or_imp] at hcheckAll
    have hlook : s.lookup nextUvar = none := by
      cases hl : s.lookup nextUvar with
      | none => rfl
      | some t =>
        have hmem : nextUvar ∈ s.domain := by
          change s.lookup nextUvar ≠ none
          rw [hl]
          simp
        rw [hdom] at hmem
        simp only [Set.mem_ofPred_eq] at hmem
        omega
    have hcheckT : checkT lim (fun _ => False) (unconvertT hd) :=
      checkFreevarsToCheckT lim hd () hcheckAll.1
    have hunify : tUnifyModel s (.uvar nextUvar) (unconvertT hd) =
        some (s.updateEq (nextUvar, unconvertT hd)) :=
      tUnifyUvarFresh s hw (unconvertT hd) lim nextUvar hcheckT hlook
    have hw1 : tWfs (s.updateEq (nextUvar, unconvertT hd)) := by
      have hwf : WellFounded (tVR s) := (tWfsEqn s).1 hw
      have hwf1 := extendTVRWF lim (unconvertT hd) s nextUvar ⟨hcheckT, hwf⟩
      exact (tWfsEqn _).2 hwf1
    have hdom1 : (s.updateEq (nextUvar, unconvertT hd)).domain =
        {k : Nat | k < nextUvar + 1} := by
      simpa using fdomExtend s nextUvar (unconvertT hd) hdom
    have htyEq : (List.range (rest.length + 1)).map
        (fun n => nextUvar + n) =
        nextUvar :: (List.range rest.length).map
          (fun n => (nextUvar + 1) + n) := by
      rw [List.range_succ_eq_map]
      simp only [List.map_cons, Nat.add_zero, List.map_map]
      congr 1
      apply List.map_congr_left
      intro n hn
      simp only [Function.comp_apply]
      omega
    have hrec := ih (s.updateEq (nextUvar, unconvertT hd)) (nextUvar + 1)
      ⟨hw1, hdom1, hcheckAll.2⟩
    simp only [List.length_cons, List.map_cons] at hrec ⊢
    rw [htyEq]
    simp only [List.map_cons, List.zip_cons_cons, pureAddConstraints,
      updateListEq_cons]
    exact ⟨s.updateEq (nextUvar, unconvertT hd), hunify, hrec⟩

mutual
private theorem checkTWakstarBackType (t : InferT)
    (s : HolFiniteMapExact Nat InferT) (hw : tWfs s) (tvs : Nat)
    (h : checkT tvs (fun _ => False) (tWalkstar s t)) :
    checkT tvs (fun v => v ∈ s.domain) t := by
  cases t with
  | varDb k =>
    rw [(tWalkstarEqn1 s k [] 0 hw).1] at h
    simpa using h
  | uvar v =>
    by_cases hv : v ∈ s.domain
    · exact (checkT_uvar tvs v (fun k => k ∈ s.domain)).mpr hv
    · exfalso
      have hlook : s.lookup v = none := by
        cases hl : s.lookup v with
        | none => rfl
        | some x =>
          exfalso
          apply hv
          change s.lookup v ≠ none
          rw [hl]
          simp
      have hwalk : tWalkstar s (.uvar v) = .uvar v := by
        rw [walkstarEqn s hw (.uvar v), tWalkEqn.1, tVwalkEq s hw v, hlook]
      rw [hwalk] at h
      simp at h
  | app ts tc =>
    rw [(tWalkstarEqn1 s 0 ts tc hw).2] at h
    have hl := (checkT_app tvs tc (fun _ => False)
      (ts.map (tWalkstar s))).mp h
    exact (checkT_app tvs tc (fun v => v ∈ s.domain) ts).mpr
      (checkTWakstarBackList ts s hw tvs hl)
termination_by sizeOf t

private theorem checkTWakstarBackList (ts : List InferT)
    (s : HolFiniteMapExact Nat InferT) (hw : tWfs s) (tvs : Nat)
    (h : checkTList tvs (fun _ => False) (ts.map (tWalkstar s))) :
    checkTList tvs (fun v => v ∈ s.domain) ts := by
  cases ts with
  | nil => simp
  | cons t ts =>
    rw [List.map_cons, checkTList_cons] at h
    rw [checkTList_cons]
    exact ⟨checkTWakstarBackType t s hw tvs h.1,
      checkTWakstarBackList ts s hw tvs h.2⟩
termination_by sizeOf ts
end

private theorem holFmapAsFiniteSupportParamWitness_checkTTWalkstar_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

/-- Original `check_t_t_walkstar`: if the normalization of a type checks with
an empty unification-variable set, the original type checks with the domain of
the well-formed substitution.  The source's vacuous binder `uvars` is named
`_uvars` in Lean.  The walkstar model is equal to HOL's definition for
well-formed substitutions only.  Outside t_wfs HOL leaves t_walkstar
unspecified and Lean makes a choice.  This theorem carries t_wfs s.
Length note: HOL is 21 lines from the Theorem line through QED (212-232). Lean
is 7 lines plus 46 lines of private helpers, 53 including helpers (about 2.5x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "check_t_t_walkstar"
  (fmap_as_finite_support_parameters := [s])]
theorem checkTTWalkstar (s : HolFiniteMapExact Nat InferT)
    (hw : tWfs s) :
    ∀ (tvs : Nat) (_uvars : Nat → Prop) (t : InferT),
      checkT tvs (fun _ => False) (tWalkstar s t) →
        checkT tvs (fun v => v ∈ s.domain) t := by
  intro tvs _uvars t h
  exact checkTWakstarBackType t s hw tvs h

private theorem tWalkstarUvarOfLookupNone (s : HolFiniteMapExact Nat InferT)
    (hw : tWfs s) (n : Nat) (hlook : s.lookup n = none) :
    tWalkstar s (.uvar n) = .uvar n := by
  rw [walkstarEqn s hw (.uvar n), tWalkEqn.1, tVwalkEq s hw n, hlook]

mutual
private theorem tWalkstarIgnoreIncType (t : InferT)
    (s : HolFiniteMapExact Nat InferT) (tvs : Nat) (hw : tWfs s)
    (hchecked : ∀ uv, uv ∈ s.domain →
      checkT 0 (fun _ => False) (tWalkstar s (.uvar uv))) :
    tWalkstar (s.map2 (fun p => inferDeBruijnInc tvs p.2)) t =
      tWalkstar s t := by
  have hwShift : tWfs (s.map2 (fun p => inferDeBruijnInc tvs p.2)) :=
    incWfs tvs s hw
  cases t with
  | varDb k =>
    rw [(tWalkstarEqn1 _ k [] 0 hwShift).1, (tWalkstarEqn1 s k [] 0 hw).1]
  | app ts tc =>
    rw [(tWalkstarEqn1 _ 0 ts tc hwShift).2,
      (tWalkstarEqn1 s 0 ts tc hw).2]
    rw [List.map_congr_left (tWalkstarIgnoreIncList ts s tvs hw hchecked)]
  | uvar n =>
    by_cases hn : n ∈ s.domain
    · have hT := hchecked n hn
      have hinc : tWalkstar (s.map2 (fun p => inferDeBruijnInc tvs p.2)) (.uvar n) =
          inferDeBruijnInc tvs (tWalkstar s (.uvar n)) :=
        walkstarInc2 tvs s n hw
      rw [hinc]
      have htrue : checkT 0 (fun _ : Nat => True) (tWalkstar s (.uvar n)) :=
        checkTMore5.1 _ (fun _ => False) 0 hT (fun _ => True)
          (fun _ hf => hf.elim)
      exact inferDeBruijnInc_of_checkT_zero tvs (tWalkstar s (.uvar n)) htrue
    · have hlook : s.lookup n = none := by
        cases hl : s.lookup n with
        | none => rfl
        | some x =>
          exfalso
          apply hn
          change s.lookup n ≠ none
          rw [hl]
          simp
      have hlookShift : (s.map2 (fun p => inferDeBruijnInc tvs p.2)).lookup n =
          none := by
        simp [HolFiniteMapExact.lookup_map2, hlook]
      rw [tWalkstarUvarOfLookupNone _ hwShift n hlookShift,
        tWalkstarUvarOfLookupNone s hw n hlook]
termination_by sizeOf t

private theorem tWalkstarIgnoreIncList (ts : List InferT)
    (s : HolFiniteMapExact Nat InferT) (tvs : Nat) (hw : tWfs s)
    (hchecked : ∀ uv, uv ∈ s.domain →
      checkT 0 (fun _ => False) (tWalkstar s (.uvar uv))) :
    ∀ t ∈ ts, tWalkstar (s.map2 (fun p => inferDeBruijnInc tvs p.2)) t =
      tWalkstar s t := by
  cases ts with
  | nil =>
    intro t ht
    simp at ht
  | cons a rest =>
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with hta | ht
    · subst t
      exact tWalkstarIgnoreIncType a s tvs hw hchecked
    · exact tWalkstarIgnoreIncList rest s tvs hw hchecked t ht
termination_by sizeOf ts
end

private theorem holFmapAsFiniteSupportParamWitness_tWalkstarIgnoreInc_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

/-- Original `t_walkstar_ignore_inc`: if every substituted unification variable
normalizes to a closed type with no free de Bruijn variables, shifting the
substitution values by `tvs` does not change normalization.  The second
conjunct retains the source's unused binder `t` at independent type variable
`α` (named `_t` in Lean).  The walkstar model is equal to HOL's definition for
well-formed substitutions only.  Outside t_wfs HOL leaves t_walkstar
unspecified and Lean makes a choice.  This theorem carries t_wfs s.
Length note: HOL is 31 lines from the Theorem line through QED (235-265). Lean
is 16 lines plus 67 lines of private helpers, 83 including helpers (about 2.7x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "t_walkstar_ignore_inc"
  (fmap_as_finite_support_parameters := [s])]
theorem tWalkstarIgnoreInc {α : Type} (s : HolFiniteMapExact Nat InferT)
    (tvs : Nat) (hw : tWfs s) :
    (∀ (t : InferT),
      (∀ uv, uv ∈ s.domain →
        checkT 0 (fun _ => False) (tWalkstar s (.uvar uv))) →
      tWalkstar (s.map2 (fun p => inferDeBruijnInc tvs p.2)) t = tWalkstar s t) ∧
    ∀ (ts : List InferT) (_t : α),
      (∀ uv, uv ∈ s.domain →
        checkT 0 (fun _ => False) (tWalkstar s (.uvar uv))) →
      ∀ t ∈ ts, tWalkstar (s.map2 (fun p => inferDeBruijnInc tvs p.2)) t =
        tWalkstar s t := by
  constructor
  · intro t hchecked
    exact tWalkstarIgnoreIncType t s tvs hw hchecked
  · intro ts _t hchecked
    exact tWalkstarIgnoreIncList ts s tvs hw hchecked

end Flapjack.Compiler.Inference.InferEComplete
