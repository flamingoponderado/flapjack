module

public import Flapjack.Compiler.Inference.InferEComplete
public import Flapjack.Compiler.Inference.EnvRel.Relation
public import Flapjack.Compiler.Inference.EnvRel.Approx
public import Flapjack.Compiler.Inference.InferProps.CheckMonotone
public import Flapjack.Compiler.Inference.InferProps.DeBruijn.WellFounded
public import Flapjack.Compiler.Inference.InferProps.DeBruijn.Zero
public import Flapjack.Compiler.Inference.Unify.Compat
public import Flapjack.Compiler.Inference.Unify.Walk.ToVar
public import Flapjack.Compiler.Inference.Unify.Walkstar.Induction
public import Flapjack.Compiler.Inference.Unify.Walkstar.Submap
public import Flapjack.FiniteMap.DomExact
public import Flapjack.FiniteMap.UpdateListExact
public import Flapjack.Misc.Disjoint

@[expose] public section

/-! Zero-shift walker stability and weakening lemmas after
`t_walkstar_ignore_inc` in `infer_eCompleteScript.sml`. -/
namespace Flapjack.Compiler.Inference.InferEComplete
open Flapjack Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.Unify
  Flapjack.Compiler.Inference.EnvRel

private theorem lookupUpdateListEqOfNotMem {α β : Type} [DecidableEq α]
    (s : HolFiniteMapExact α β) (ls : List (α × β)) (key : α)
    (h : key ∉ ls.map Prod.fst) :
    (s.updateListEq ls).lookup key = s.lookup key := by
  induction ls generalizing s with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨k, v⟩ := entry
    rw [updateListEq_cons]
    have hk : key ≠ k := by
      intro heq
      apply h
      simp [heq]
    have hrest : key ∉ rest.map Prod.fst := by
      intro hm
      exact h (List.mem_cons_of_mem _ hm)
    rw [ih (s.updateEq (k, v)) hrest]
    simp [HolFiniteMapExact.updateEq, FUPDATE_HOL, hk]

/-- The canonical map parameter witness for `SUBMAP_FUPDATE_LIST_NON_EXIST`. -/
theorem holFmapAsFiniteSupportParamWitness_submapFupdateListNonExist_s
    {α β : Type} (s : HolFiniteMapExact α β) (key : α) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

/-- Original `SUBMAP_FUPDATE_LIST_NON_EXIST`: updating a map with key-disjoint
entries preserves the submap relation.  HOL's `set (MAP FST ls) ∩ FDOM s = {}` is
rendered as `holDisjoint` over the key-set predicate and `s.domain`, and `|++` is
`updateListEq`.  Length note: HOL is 21 lines from the Theorem line through QED
(268-288). Lean is 14 lines plus 18 lines of a private helper, 32 including the
helper (about 1.5x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "SUBMAP_FUPDATE_LIST_NON_EXIST"
  (fmap_as_finite_support_parameters := [s])]
theorem submapFupdateListNonExist {α β : Type} [DecidableEq α]
    (ls : List (α × β)) (s : HolFiniteMapExact α β)
    (h : holDisjoint {key | key ∈ ls.map Prod.fst} s.domain) :
    s.submap (s.updateListEq ls) := by
  intro key value hlook
  have hnot : key ∉ ls.map Prod.fst := by
    intro hmem
    have hdom : key ∈ s.domain := by
      change s.lookup key ≠ none
      rw [hlook]
      simp
    exact ((inDisjoint _ _).mp h) ⟨key, hmem, hdom⟩
  rw [lookupUpdateListEqOfNotMem s ls key hnot]
  exact hlook

private theorem lookupMapIncZero (s : HolFiniteMapExact Nat InferT) (v : Nat) :
    (s.map2 (fun p => inferDeBruijnInc 0 p.2)).lookup v = s.lookup v := by
  rw [HolFiniteMapExact.lookup_map2]
  cases h : s.lookup v with
  | none => rfl
  | some t =>
    simp only [Option.map_some]
    exact congrArg some (inferDeBruijnInc0 0 t)

/-- The canonical map parameter witness for `t_vwalk_o_f_id`. -/
theorem holFmapAsFiniteSupportParamWitness_tVwalkOFId_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

/-- Original `t_vwalk_o_f_id`: for a well-formed substitution, mapping its
values through the zero de Bruijn shift does not change the walked variable.
The walker model is equal to HOL's definition for well-formed substitutions
only.  Outside t_wfs HOL leaves t_vwalk unspecified and Lean makes a choice.
This theorem carries t_wfs s.  Lean renders HOL's `infer_deBruijn_inc 0 o_f s`
as `s.map2 (fun p => inferDeBruijnInc 0 p.2)`.  Length note: HOL is 15 lines from
the Theorem line through QED (290-304). Lean is 14 lines plus 8 lines of a
private helper, 22 including the helper (about 1.5x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "t_vwalk_o_f_id"
  (fmap_as_finite_support_parameters := [s])]
theorem tVwalkOFId (s : HolFiniteMapExact Nat InferT) (hw : tWfs s) :
    ∀ t : Nat, tVwalk (s.map2 (fun p => inferDeBruijnInc 0 p.2)) t = tVwalk s t := by
  have hwShift : tWfs (s.map2 (fun p => inferDeBruijnInc 0 p.2)) := incWfs 0 s hw
  refine tVwalkInd s hw
    (fun t => tVwalk (s.map2 (fun p => inferDeBruijnInc 0 p.2)) t = tVwalk s t) ?_
  intro v ih
  rw [tVwalkEq _ hwShift v, tVwalkEq s hw v, lookupMapIncZero s v]
  cases hlook : s.lookup v with
  | none => rfl
  | some value =>
    cases value with
    | uvar u => exact ih (.uvar u) u ⟨hlook, rfl⟩
    | varDb n => rfl
    | app ts tc => rfl

/-- The canonical map parameter witness for `t_walkstar_o_f_id`. -/
theorem holFmapAsFiniteSupportParamWitness_tWalkstarOFId_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

/-- Original `t_walkstar_o_f_id`: for a well-formed substitution, mapping its
values through the zero de Bruijn shift does not change normalization.  The
walkstar model is equal to HOL's definition for well-formed substitutions only.
Outside t_wfs HOL leaves t_walkstar unspecified and Lean makes a choice.  This
theorem carries t_wfs s.  Lean renders HOL's `(infer_deBruijn_inc 0) o_f s` as
`s.map2 (fun p => inferDeBruijnInc 0 p.2)`.  Length note: HOL is 18 lines from
the Theorem line through QED (306-323). Lean is 23 lines plus the shared 8-line
private helper lookupMapIncZero, 31 including helpers (about 1.7x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "t_walkstar_o_f_id"
  (fmap_as_finite_support_parameters := [s])]
theorem tWalkstarOFId (s : HolFiniteMapExact Nat InferT) (hw : tWfs s) :
    ∀ t : InferT,
      tWalkstar (s.map2 (fun p => inferDeBruijnInc 0 p.2)) t = tWalkstar s t := by
  have hwShift : tWfs (s.map2 (fun p => inferDeBruijnInc 0 p.2)) := incWfs 0 s hw
  intro t
  induction t using tWalkstarInd s hw with
  | _ t ih =>
    have hwalk : tWalk (s.map2 (fun p => inferDeBruijnInc 0 p.2)) t = tWalk s t := by
      cases t with
      | uvar v =>
        exact (tWalkEqn.1 _ v).trans ((tVwalkOFId s hw v).trans (tWalkEqn.1 s v).symm)
      | varDb n => rw [tWalkEqn.2.2, tWalkEqn.2.2]
      | app ts tc => rw [tWalkEqn.2.1, tWalkEqn.2.1]
    rw [walkstarEqn _ hwShift t, walkstarEqn s hw t, hwalk]
    cases found : tWalk s t with
    | uvar v => rfl
    | varDb n => rfl
    | app ts tc =>
      dsimp only
      congr 1
      apply List.map_congr_left
      intro a ha
      exact ih ts tc a ⟨found, ha⟩

/-- The canonical source-map parameter witness for `tscheme_approx_weakening2`. -/
theorem holFmapAsFiniteSupportParamWitness_tschemeApproxWeakening2_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

/-- The canonical target-map parameter witness for `tscheme_approx_weakening2`. -/
theorem holFmapAsFiniteSupportParamWitness_tschemeApproxWeakening2_s0
    (s0 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).lookup key = s0.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).finiteSupport =
        s0.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0) = s0 := by
  cases s0
  exact ⟨rfl, rfl, rfl⟩

/-- Original `tscheme_approx_weakening2`: compatibility and domain inclusion
preserve scheme approximation.  The source binder `s'` is named `s0` in Lean.
The approximation model's normalizer is equal to HOL's definition for well-formed
substitutions only.  Outside t_wfs HOL leaves t_walkstar unspecified and Lean
makes a choice.  The t_compat premise already includes t_wfs of both maps.
Length note: HOL is 14 lines from the Theorem line through QED (332-345). Lean
is 23 lines (about 1.6x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "tscheme_approx_weakening2"
  (fmap_as_finite_support_parameters := [s, s0])]
theorem tschemeApproxWeakening2 (tvs : Nat) (s : HolFiniteMapExact Nat InferT)
    (t1 t2 : Nat × InferT) (s0 : HolFiniteMapExact Nat InferT)
    (h : tschemeApproxModel tvs s t1 t2 ∧ tCompat s s0 ∧ s.domain ⊆ s0.domain) :
    tschemeApproxModel tvs s0 t1 t2 := by
  rcases t1 with ⟨tvs1, t⟩
  rcases t2 with ⟨tvs2, t'⟩
  rcases h with ⟨⟨subst, len, checked, equal⟩, hcompat, hdom⟩
  refine ⟨subst, len, ?_, ?_⟩
  · intro x hx
    exact checkTMore5.1 x (fun k => k ∈ s.domain) (tvs + tvs1)
      (checked x hx) (fun k => k ∈ s0.domain) (fun k hk => hdom hk)
  · intro inst hi
    have heq := equal inst hi
    calc
      tWalkstar s0 (inferDeBruijnSubst inst t)
          = tWalkstar s0 (tWalkstar s (inferDeBruijnSubst inst t)) :=
            (hcompat.2.2 _).symm
      _ = tWalkstar s0
            (tWalkstar s (inferDeBruijnSubst (subst.map (inferDeBruijnSubst inst)) t')) := by
            rw [heq]
      _ = tWalkstar s0
            (inferDeBruijnSubst (subst.map (inferDeBruijnSubst inst)) t') :=
            hcompat.2.2 _

/-- The canonical source-map parameter witness for `env_rel_complete_t_compat`. -/
theorem holFmapAsFiniteSupportParamWitness_envRelCompleteTCompat_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

/-- The canonical target-map parameter witness for `env_rel_complete_t_compat`. -/
theorem holFmapAsFiniteSupportParamWitness_envRelCompleteTCompat_s0
    (s0 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).lookup key = s0.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).finiteSupport =
        s0.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0) = s0 := by
  cases s0
  exact ⟨rfl, rfl, rfl⟩

/-- Original `env_rel_complete_t_compat`: a compatible well-formed extension
preserves the complete environment relation.  The source binder `s'` is named
`s0` in Lean.  The relation's scheme approximation is equal to HOL's definition
for well-formed substitutions only.  Outside t_wfs HOL leaves t_walkstar
unspecified and Lean makes a choice.  The premises include the source t_wfs s'
and t_compat s s'.  Length note: HOL is 14 lines from the Theorem line through
QED (347-360). Lean is 14 lines (about 1.0x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "env_rel_complete_t_compat"
  (fmap_as_finite_support_parameters := [s, s0])]
theorem envRelCompleteTCompat (s : HolFiniteMapExact Nat InferT)
    (s0 : HolFiniteMapExact Nat InferT) (ienv : Env)
    (tenv : Flapjack.TypeSystemHOL.TypeEnv)
    (tenvE : Flapjack.TypeSystemHOL.TenvValExp)
    (h : tCompat s s0 ∧ s.domain ⊆ s0.domain ∧ tWfs s0 ∧
      envRelCompleteModel s ienv tenv tenvE) :
    envRelCompleteModel s0 ienv tenv tenvE := by
  rcases h with ⟨hcompat, hdom, _hw, hrel⟩
  refine ⟨hrel.1, hrel.2.1, ?_⟩
  intro x tvs t hlook
  rcases hrel.2.2 x tvs t hlook with ⟨hclosed, tvs2, t2, hns, happrox⟩
  exact ⟨hclosed, tvs2, t2, hns,
    tschemeApproxWeakening2 (Flapjack.TypeSystemHOL.numTvs tenvE) s (tvs, unconvertT t)
      (tvs2, t2) s0 ⟨happrox, hcompat, hdom⟩⟩

/-- The canonical smaller-map parameter witness for `t_walk_submap_walkstar`. -/
theorem holFmapAsFiniteSupportParamWitness_tWalkSubmapWalkstar_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

/-- The canonical larger-map parameter witness for `t_walk_submap_walkstar`. -/
theorem holFmapAsFiniteSupportParamWitness_tWalkSubmapWalkstar_s0
    (s0 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).lookup key = s0.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).finiteSupport =
        s0.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0) = s0 := by
  cases s0
  exact ⟨rfl, rfl, rfl⟩

/-- Original `t_walk_submap_walkstar`: when a smaller well-formed substitution
is a submap of a larger well-formed one, walking a type normalized by the larger
map under the smaller map is the identity, and the same holds pointwise on a
list.  The source binder `s'` is named `s0` in Lean.  The walker and walkstar
models are equal to HOL's definitions for well-formed substitutions only.
Outside t_wfs HOL leaves t_walk/t_walkstar unspecified and Lean makes a choice.
This theorem carries t_wfs s and t_wfs s'.  Lean renders HOL's composition
`(t_walk s) o t_walkstar s'` as `fun t => tWalk s (tWalkstar s0 t)`.
Length note: HOL is 17 lines from the Theorem line through QED (368-384). Lean
is 50 lines (about 2.9x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "t_walk_submap_walkstar"
  (fmap_as_finite_support_parameters := [s, s0])]
theorem tWalkSubmapWalkstar (s : HolFiniteMapExact Nat InferT)
    (s0 : HolFiniteMapExact Nat InferT)
    (h : s.submap s0 ∧ tWfs s ∧ tWfs s0) :
    (∀ t, tWalk s (tWalkstar s0 t) = tWalkstar s0 t) ∧
      ∀ ts : List InferT, ts.map (fun t => tWalk s (tWalkstar s0 t)) =
        ts.map (tWalkstar s0) := by
  rcases h with ⟨hsub, hws, hws0⟩
  have htype : ∀ t, tWalk s (tWalkstar s0 t) = tWalkstar s0 t := by
    intro t
    cases t with
    | varDb n =>
      rw [(tWalkstarEqn1 s0 n [] 0 hws0).1, tWalkEqn.2.2]
    | app ts tc =>
      rw [(tWalkstarEqn1 s0 0 ts tc hws0).2, tWalkEqn.2.1]
    | uvar n =>
      rw [walkstarEqn s0 hws0 (.uvar n), tWalkEqn.1]
      cases hv : tVwalk s0 n with
      | varDb k =>
        dsimp only
        rw [tWalkEqn.2.2]
      | app ts tc =>
        dsimp only
        rw [tWalkEqn.2.1]
      | uvar v =>
        dsimp only
        have hnot0 : v ∉ s0.domain := tVwalkToVar s0 hws0 n v hv
        have hlook0 : s0.lookup v = none := by
          cases hl : s0.lookup v with
          | none => rfl
          | some x =>
            exfalso
            apply hnot0
            change s0.lookup v ≠ none
            rw [hl]
            simp
        have hlook : s.lookup v = none := by
          cases hl : s.lookup v with
          | none => rfl
          | some x =>
            have hsome := hsub v x hl
            rw [hlook0] at hsome
            cases hsome
        rw [tWalkEqn.1, tVwalkEq s hws v]
        simp [hlook]
  constructor
  · exact htype
  · intro ts
    apply List.map_congr_left
    intro t _
    exact htype t

end Flapjack.Compiler.Inference.InferEComplete
