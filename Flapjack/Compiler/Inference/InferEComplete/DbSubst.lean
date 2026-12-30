module

public import Flapjack.Compiler.Inference.InferEComplete
public import Flapjack.Compiler.Inference.Infer.DeBruijn
public import Flapjack.Compiler.Inference.InferProps.Keeps
public import Flapjack.Compiler.Inference.InferProps.VwalkCheck
public import Flapjack.Compiler.Inference.EnvRel
public import Flapjack.Compiler.Inference.Unify.Walkstar
public import Flapjack.Compiler.Inference.Unify.Walkstar.Submap
public import Flapjack.Compiler.Inference.Unify.Substitution.Submap
public import Flapjack.Misc.ListEl
public import Flapjack.TypeSysProps.TenvValExp
public import Flapjack.TypeSysProps.Freevars

@[expose] public section

/-! de Bruijn-substitution helpers after `infer_p_complete` in
`infer_eCompleteScript.sml`. -/
namespace Flapjack.Compiler.Inference.InferEComplete
open Flapjack Flapjack.TypeSystemHOL
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.EnvRel
  Flapjack.Compiler.Inference.Unify
  Flapjack.TypeSysProps

local instance : Nonempty InferT := ⟨.uvar 0⟩

private theorem deBruijnSubstExcessAux (n : Nat) (targs : List SemanticT) :
    (∀ t : SemanticT, checkFreevars targs.length [] t = true →
      ∀ ls : List SemanticT,
        deBruijnSubst n (targs ++ ls) t = deBruijnSubst n targs t) ∧
    (∀ ts : List SemanticT, checkFreevarsList targs.length [] ts = true →
      ∀ ls : List SemanticT,
        deBruijnSubstList n (targs ++ ls) ts = deBruijnSubstList n targs ts) := by
  refine deBruijnSubst.mutual_induct n targs
    (fun t => checkFreevars targs.length [] t = true →
      ∀ ls, deBruijnSubst n (targs ++ ls) t = deBruijnSubst n targs t)
    (fun ts => checkFreevarsList targs.length [] ts = true →
      ∀ ls, deBruijnSubstList n (targs ++ ls) ts = deBruijnSubstList n targs ts)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro tv hfree ls
    simp [deBruijnSubst]
  · intro m hcase hfree ls
    have hm : m < targs.length := by simpa [checkFreevars] using hfree
    have hcond2 : n ≤ m ∧ m < (targs ++ ls).length + n := by
      constructor
      · exact hcase.1
      · rw [List.length_append]
        omega
    simp only [deBruijnSubst]
    rw [dite_eq_left hcase, dite_eq_left hcond2]
    have hindex : m - n < targs.length := by omega
    rw [List.getElem_append_left (as := targs) (bs := ls) (i := m - n) hindex]
  · intro m hnot hpos hfree ls
    have hm : m < targs.length := by simpa [checkFreevars] using hfree
    have hcond : n ≤ m ∧ m < targs.length + n := ⟨hpos, by omega⟩
    exact (hnot hcond).elim
  · intro m hnot hneg hfree ls
    simp [deBruijnSubst, hneg]
  · intro ts id ih hfree ls
    have hlist : checkFreevarsList targs.length [] ts = true := by
      simpa [checkFreevars] using hfree
    simp only [deBruijnSubst]
    rw [ih hlist ls]
  · intro hfree ls
    simp [deBruijnSubstList]
  · intro t ts ih1 ih2 hfree ls
    simp only [checkFreevarsList, Bool.and_eq_true] at hfree
    obtain ⟨h1, h2⟩ := hfree
    simp only [deBruijnSubstList]
    rw [ih1 h1 ls, ih2 h2 ls]

/-- Original `deBrujin_subst_excess`: a closed type substituted by `targs` is
unchanged when extra trailing arguments are appended.  The HOL script spells
the name `deBrujin_subst_excess`.  Length note: HOL is 20 lines from the
Theorem line through QED (1689-1708).  Lean is 8 lines plus 44 lines of the
private mutual induction helper, 52 including helpers (about 2.6x), disclosed
over 2x. -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "deBrujin_subst_excess"]
theorem deBruijnSubstExcess (n : Nat) (targs : List SemanticT)
    (t : SemanticT) (t' : SemanticT)
    (h : checkFreevars targs.length [] t = true ∧
      deBruijnSubst n targs t = t') :
    ∀ ls : List SemanticT, deBruijnSubst n (targs ++ ls) t = t' := by
  rcases h with ⟨hfree, heq⟩
  intro ls
  exact (deBruijnSubstExcessAux n targs).1 t hfree ls |>.trans heq

/-- Original `convert_infer_deBruijn_subst`: conversion commutes with
inference-type de Bruijn substitution for checked types.  Length note: HOL is
13 lines from the Theorem line through QED (1710-1722). Lean is 6 lines
(about 0.5x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "convert_infer_deBruijn_subst"]
theorem convertInferDeBruijnSubst (subst : List InferT) (t : InferT)
    (h : checkT subst.length (fun _ => False) t) :
    convertT (inferDeBruijnSubst subst t) =
      deBruijnSubst 0 (subst.map convertT) (convertT t) := by
  exact (Flapjack.Compiler.Inference.EnvRel.deBruijnSubstConvert
    subst.length subst).1 t h |>.symm

private theorem holFmapAsFiniteSupportParamWitness_tWalkstarInferDbSubst_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

private theorem holFmapAsFiniteSupportParamWitness_tWalkstarInferDbSubst_s0
    (s0 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).lookup key = s0.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).finiteSupport =
        s0.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0) = s0 := by
  cases s0
  exact ⟨rfl, rfl, rfl⟩

/-- Original `t_walkstar_infer_db_subst`: normalization commutes with
inference-type de Bruijn substitution when the larger completed substitution
agrees on the shifted fresh variables.  HOL's `s'` is named `s0`, `SUBMAP` is
`s.submap s0`, `FDOM`/`count` are the domain/set-of-pred rendering, and
`COUNT_LIST`/`EL` are `List.range`/`holEl` under the source bound.  The
substitution and walkstar models are equal to HOL's definitions for well-formed
substitutions only.  Outside t_wfs HOL leaves t_unify/t_walkstar unspecified
and Lean makes a choice.  Length note: HOL is 31 lines from the Theorem line
through QED (1724-1754). Lean is 78 lines plus two 8-line parameter witnesses,
94 including witnesses (about 3.0x), disclosed over 2x. -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "t_walkstar_infer_db_subst"
  (fmap_as_finite_support_parameters := [s, s0])]
theorem tWalkstarInferDbSubst (s : HolFiniteMapExact Nat InferT)
    (s0 : HolFiniteMapExact Nat InferT) (uvars : Nat)
    (subst : List InferT) (tvs : Nat)
    (h : s.submap s0 ∧ tWfs s0 ∧ s.domain = {k : Nat | k < uvars} ∧
      (∀ n : Nat, n < uvars →
        checkT tvs (fun _ => False) (tWalkstar s (.uvar n))) ∧
      (∀ n : Nat, n < subst.length →
        tWalkstar s0 (.uvar (n + uvars)) = tWalkstar s (holEl n subst))) :
    (∀ t : InferT, checkT subst.length (fun k => k < uvars) t →
      tWalkstar s (inferDeBruijnSubst subst t) =
        tWalkstar s0 (inferDeBruijnSubst
          ((List.range subst.length).map (fun n => InferT.uvar (n + uvars))) t)) ∧
    (∀ ts : List InferT,
      (∀ t ∈ ts, checkT subst.length (fun k => k < uvars) t) →
      ts.map (fun a => tWalkstar s (inferDeBruijnSubst subst a)) =
      ts.map (fun a => tWalkstar s0 (inferDeBruijnSubst
        ((List.range subst.length).map (fun n => InferT.uvar (n + uvars))) a))) := by
  rcases h with ⟨hsub, hwS0, hdom, hground, hshift⟩
  let shifted : List InferT :=
    (List.range subst.length).map (fun n => InferT.uvar (n + uvars))
  have hwS : tWfs s := tWfsSubmap s s0 ⟨hwS0, hsub⟩
  have htype : ∀ t : InferT, checkT subst.length (fun k => k < uvars) t →
      tWalkstar s (inferDeBruijnSubst subst t) =
        tWalkstar s0 (inferDeBruijnSubst shifted t) := by
    intro t hck
    refine InferT.rec
      (motive_1 := fun t =>
        checkT subst.length (fun k => k < uvars) t →
          tWalkstar s (inferDeBruijnSubst subst t) =
            tWalkstar s0 (inferDeBruijnSubst shifted t))
      (motive_2 := fun ts =>
        (∀ a ∈ ts, checkT subst.length (fun k => k < uvars) a) →
          ts.map (fun a => tWalkstar s (inferDeBruijnSubst subst a)) =
          ts.map (fun a => tWalkstar s0 (inferDeBruijnSubst shifted a)))
      ?_ ?_ ?_ ?_ ?_ t hck
    · intro k hck
      have hk : k < subst.length := by simpa using hck
      have hkShift : k < shifted.length := by simp [shifted, hk]
      rw [(inferDeBruijnSubstAlt subst k [] 0).1, dite_eq_left hk]
      rw [(inferDeBruijnSubstAlt shifted k [] 0).1, dite_eq_left hkShift]
      simp only [shifted, List.getElem_map, List.getElem_range]
      rw [hshift k hk, holEl_eq_getElem k subst hk]
    · intro ts tc ih hck
      have hlist : ∀ a ∈ ts, checkT subst.length (fun k => k < uvars) a :=
        (checkTListForall subst.length (fun k => k < uvars) ts).mp
          (by simpa [checkT] using hck)
      rw [(inferDeBruijnSubstAlt subst 0 ts tc).2.1]
      rw [(tWalkstarEqn1 s 0 (ts.map (inferDeBruijnSubst subst)) tc hwS).2]
      rw [(inferDeBruijnSubstAlt shifted 0 ts tc).2.1]
      rw [(tWalkstarEqn1 s0 0 (ts.map (inferDeBruijnSubst shifted)) tc hwS0).2]
      simp only [List.map_map]
      congr 1
      simpa [Function.comp_def] using ih hlist
    · intro v hck
      have hv : v < uvars := by simpa using hck
      have hgood := hground v hv
      rw [(inferDeBruijnSubstAlt subst v [] 0).2.2]
      rw [(inferDeBruijnSubstAlt shifted v [] 0).2.2]
      rw [tWalkstarSubmap s s0 (.uvar v) ⟨hsub, hwS0⟩]
      rw [tWalkstarNoVars tvs (tWalkstar s (.uvar v)) s0 ⟨hwS0, hgood⟩]
    · intro hlist
      rfl
    · intro head tail hh ht hlist
      have h1 : checkT subst.length (fun k => k < uvars) head :=
        hlist head (by simp)
      have h2 : ∀ a ∈ tail, checkT subst.length (fun k => k < uvars) a :=
        fun a ha => hlist a (by simp [ha])
      simp only [List.map_cons]
      rw [hh h1, ht h2]
  constructor
  · exact htype
  · intro ts hlist
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.map_cons]
      rw [htype t (hlist t (by simp))]
      rw [ih (fun a ha => hlist a (by simp [ha]))]

end Flapjack.Compiler.Inference.InferEComplete
