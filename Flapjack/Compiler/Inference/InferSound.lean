module

public import Flapjack.Compiler.Inference.EnvRel.Relation
public import Flapjack.Compiler.Inference.Infer.Completion
public import Flapjack.Compiler.Inference.Infer.Generalise
public import Flapjack.Compiler.Inference.Infer.EnvironmentInvariant
public import Flapjack.Compiler.Inference.Infer.DeBruijn
public import Flapjack.Compiler.Inference.Unify.Walkstar
public import Flapjack.TypeSysProps.DbSubst
public import Mathlib.Data.Set.Image

@[expose] public section

/-! Prerequisites for the soundness of CakeML type inference. -/
namespace Flapjack.Compiler.Inference.InferSound
open Flapjack.NamespaceHOL Flapjack.TypeSystemHOL
  Flapjack.Compiler.Inference.Infer Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.Infer.Generalise
  Flapjack.Compiler.Inference.EnvRel Flapjack.Compiler.Inference.Unify
  Flapjack.Basis.Pure.MlString

/-- The half-open range of type identifiers allocated between two states. -/
@[hol "cakeml/compiler/inference/proofs/inferSoundScript.sml" "set_ids_def"]
def setIds (n1 n2 : Nat) : Set Nat := {m | n1 ≤ m ∧ m < n2}

@[hol "cakeml/compiler/inference/proofs/inferSoundScript.sml" "set_ids_eq"]
theorem setIdsEq (n1 n2 : Nat) :
    setIds n1 n2 = {m | m ∈ (List.range (n2 - n1)).map (fun x => x + n1)} := by
  apply Set.ext
  intro m
  change (n1 ≤ m ∧ m < n2) ↔ m ∈ (List.range (n2 - n1)).map (fun x => x + n1)
  simp only [List.mem_map, List.mem_range]
  constructor
  · intro h
    exact ⟨m - n1, by omega, by omega⟩
  · rintro ⟨x, hx, rfl⟩
    omega

@[hol "cakeml/compiler/inference/proofs/inferSoundScript.sml" "set_ids_same"]
theorem setIdsSame (x : Nat) : setIds x x = ∅ := by
  apply Set.ext
  intro m
  change (x ≤ m ∧ m < x) ↔ False
  constructor
  · rintro ⟨h1, h2⟩
    omega
  · intro h
    exact False.elim h

@[hol "cakeml/compiler/inference/proofs/inferSoundScript.sml" "set_ids_eq_union"]
theorem setIdsEqUnion (x y z : Nat) (h : x ≤ y ∧ y ≤ z) :
    setIds x z = setIds x y ∪ setIds y z := by
  apply Set.ext
  intro m
  change (x ≤ m ∧ m < z) ↔ ((x ≤ m ∧ m < y) ∨ (y ≤ m ∧ m < z))
  omega

@[hol "cakeml/compiler/inference/proofs/inferSoundScript.sml" "set_ids_eq_union_eq"]
theorem setIdsEqUnionEq (x y z : Nat) (s : Set Nat)
    (h : x ≤ y ∧ y ≤ z ∧ s = setIds y z) :
    setIds x z = setIds x y ∪ s := by
  rw [h.2.2]
  exact setIdsEqUnion x y z ⟨h.1, h.2.1⟩

/-- Original `DISJOINT_set_ids`: a set inside `count id` misses the identifier
    range allocated from `id`. -/
@[hol "cakeml/compiler/repl/repl_typesScript.sml" "DISJOINT_set_ids"]
theorem disjointSetIds (tids : Set Nat) (id id' : Nat) (h : tids ⊆ fun k => k < id) :
    Disjoint tids (setIds id id') := by
  rw [Set.disjoint_left]
  intro m hmem hmem'
  have hlt : m < id := h hmem
  simp only [setIds, Set.mem_ofPred_eq] at hmem'
  omega

/-- Original `set_ids_SUBSET`: the allocated range stays inside `count id'`. -/
@[hol "cakeml/compiler/repl/repl_typesScript.sml" "set_ids_SUBSET"]
theorem setIdsSubset (id id' : Nat) : setIds id id' ⊆ fun k => k < id' := by
  intro m hmem
  simp only [setIds, Set.mem_ofPred_eq] at hmem
  exact hmem.2

/-- Original `set_ids_UNION`: the range splits at any intermediate identifier. -/
@[hol "cakeml/compiler/repl/repl_typesScript.sml" "set_ids_UNION"]
theorem setIdsUnion (id id' sid : Nat) (h : id ≤ id' ∧ sid ≤ id) :
    setIds sid id' = setIds sid id ∪ setIds id id' := by
  apply Set.ext
  intro m
  change (sid ≤ m ∧ m < id') ↔ ((sid ≤ m ∧ m < id) ∨ (id ≤ m ∧ m < id'))
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hid : m < id
    · exact Or.inl ⟨h1, hid⟩
    · exact Or.inr ⟨by omega, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, by omega⟩
    · exact ⟨by omega, h2⟩

@[hol "cakeml/compiler/inference/proofs/inferSoundScript.sml" "lookup_var_empty"]
theorem lookupVarBindTvarEmpty (x : Ident MlString MlString) (tvs : Nat) (tenv : TypeEnv) :
    lookupVar x (bindTvar tvs .empty) tenv = lookupVar x .empty tenv := by
  by_cases h : tvs = 0 <;> cases x <;> simp [lookupVar, lookupVarE, bindTvar, tveLookup, h]

/-- Increasing the free-variable bound preserves the same approximation
    witness. This supports the source completeness proof. -/
private theorem approxBound (s : HolFiniteMapExact Nat InferT) (tvs n m : Nat)
    (t u : InferT) (h : tschemeApproxModel 0 s (n, t) (m, u)) :
    tschemeApproxModel tvs s (n, t) (m, u) := by
  obtain ⟨subst, len, checked, equal⟩ := h
  refine ⟨subst, len, ?_, equal⟩
  intro x hx
  have bound := checkTMore2.1 x n s.domain (by simpa using checked x hx) tvs
  simpa using bound

private theorem finiteMapWitness (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

/-- The canonical map parameter witness for `letrec_lemma2`'s first map. -/
theorem holFmapAsFiniteSupportParamWitness_letrecLemma2_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

/-- The canonical map parameter witness for `letrec_lemma2`'s second map. -/
theorem holFmapAsFiniteSupportParamWitness_letrecLemma2_s0
    (s0 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).lookup key = s0.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).finiteSupport =
        s0.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0) = s0 :=
  finiteMapWitness s0 key

/-- Original `letrec_lemma2`: if normalization under `s` determines equality of
every two types and the fresh-uvar list matches the inferred types under `s`,
then the converted letrec bindings agree under `s'` (Lean's `s0`).
The walkstar model used here is equal to HOL's definition for well-formed
substitutions only. Outside t_wfs HOL leaves t_walkstar unspecified and Lean
makes a choice. This lemma carries no t_wfs premise, as in HOL.
Length note: HOL is 21 lines from the Theorem line through QED (13-33);
Lean is 40 lines (about 1.9x). -/
@[hol "cakeml/compiler/inference/proofs/inferSoundScript.sml" "letrec_lemma2"
  (fmap_as_finite_support_parameters := [s, s0])]
theorem letrecLemma2 {α β γ : Type} (funsTs : List InferT)
    (l : List (α × β × γ)) (l' : List Nat)
    (s : HolFiniteMapExact Nat InferT) (s0 : HolFiniteMapExact Nat InferT)
    (h : (∀ t1 t2, tWalkstar s t1 = tWalkstar s t2 →
        tWalkstar s0 t1 = tWalkstar s0 t2) ∧
      funsTs.length = l.length ∧ funsTs.length = l'.length ∧
      l'.map (fun n => tWalkstar s (.uvar n)) =
        funsTs.map (fun t => tWalkstar s t)) :
    List.zipWith (fun (p : α × β × γ) (t : SemanticT) => (p.1, t)) l
        (l'.map (fun n => convertT (tWalkstar s0 (.uvar n)))) =
      List.zipWith (fun (p : α × β × γ) (t : InferT) =>
        (p.1, convertT (tWalkstar s0 t))) l funsTs := by
  revert l l' s s0
  induction funsTs with
  | nil =>
    intro l l' s s0 h
    cases l with
    | nil =>
      cases l' with
      | nil => simp
      | cons n ns => simp at h
    | cons p ps => simp at h
  | cons t0 ts0 ih =>
    intro l l' s s0 h
    cases l with
    | nil => simp at h
    | cons p rest =>
      cases l' with
      | nil => simp at h
      | cons n ns =>
        rcases h with ⟨hstar, hlen1, hlen2, hmap⟩
        simp only [List.length_cons] at hlen1 hlen2
        have hlen1' : ts0.length = rest.length := by omega
        have hlen2' : ts0.length = ns.length := by omega
        simp only [List.map_cons, List.cons.injEq] at hmap
        simp only [List.map_cons, List.zipWith_cons_cons, List.cons.injEq]
        constructor
        · rw [Prod.mk.injEq]
          exact ⟨rfl, congrArg convertT (hstar _ _ hmap.1)⟩
        · exact ih rest ns s s0 ⟨hstar, hlen1', hlen2', hmap.2⟩

/-- The canonical map parameter witness for `sub_completion_empty`'s first map. -/
theorem holFmapAsFiniteSupportParamWitness_subCompletionEmpty_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

/-- The canonical map parameter witness for `sub_completion_empty`'s second map. -/
theorem holFmapAsFiniteSupportParamWitness_subCompletionEmpty_s0
    (s0 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).lookup key = s0.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).finiteSupport =
        s0.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0) = s0 :=
  finiteMapWitness s0 key

/-- Original `sub_completion_empty`: completion of no constraints by `s0`
(from `s`) is coverage of the first `n` variables, checked normalization of
its domain, and `s = s0`.  The completion relation uses `tUnifyModel` and
`tWalkstar`, equal to HOL's definitions for well-formed substitutions only;
outside t_wfs HOL leaves t_unify/t_walkstar unspecified and Lean makes a
choice. Length note: HOL is 6 lines from the Theorem line through QED
(35-40). Lean is 23 lines (about 3.8x). -/
@[hol "cakeml/compiler/inference/proofs/inferSoundScript.sml" "sub_completion_empty"
  (fmap_as_finite_support_parameters := [s, s0])]
theorem subCompletionEmpty (m n : Nat)
    (s : HolFiniteMapExact Nat InferT) (s0 : HolFiniteMapExact Nat InferT) :
    subCompletion m n s [] s0 ↔
      {k : Nat | k < n} ⊆ s0.domain ∧
        (∀ uv, uv ∈ s0.domain →
          checkT m (fun _ => False) (tWalkstar s0 (.uvar uv))) ∧
        s = s0 := by
  unfold subCompletion pureAddConstraints HolFiniteMapExact.domain
  constructor
  · intro h
    rcases h with ⟨heq, hcov, hcheck⟩
    refine ⟨?_, ?_, heq⟩
    · intro k hk
      exact hcov k (by simpa using hk)
    · intro uv huv
      exact hcheck uv (by simpa using huv)
  · intro h
    rcases h with ⟨hsub, hcheck, rfl⟩
    refine ⟨rfl, ?_, ?_⟩
    · intro k hk
      exact hsub (by simpa using hk)
    · intro uv huv
      exact hcheck uv (by simpa using huv)

/-- The canonical map parameter witness for `generalise_none`'s result map. -/
theorem holFmapAsFiniteSupportParamWitness_generaliseNone_s0
    (s0 : HolFiniteMapExact Nat Nat) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).lookup key = s0.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).finiteSupport =
        s0.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0) = s0 := by
  cases s0
  exact ⟨rfl, rfl, rfl⟩

mutual
private theorem generaliseNoneType (t : InferT)
    (s0 : HolFiniteMapExact Nat Nat) (t' : InferT) (x : Nat → Prop)
    (hcheck : checkT 0 x t)
    (hgen : generaliseMap 0 0 HolFiniteMapExact.empty t = (0, s0, t')) :
    s0 = HolFiniteMapExact.empty ∧ checkT 0 (fun _ => False) t := by
  cases t with
  | varDb k => simp at hcheck
  | uvar n => simp [generaliseMap, HolFiniteMapExact.empty] at hgen
  | app ts tc =>
    have hcheckList : checkTList 0 x ts := by simpa [checkT] using hcheck
    rcases hlist : generaliseListMap 0 0 HolFiniteMapExact.empty ts with
      ⟨c, s1, ts1⟩
    simp only [generaliseMap, hlist] at hgen
    injection hgen with hc hrest
    injection hrest with hs _
    subst hc
    obtain ⟨hs1, hts⟩ :=
      generaliseNoneList ts s1 ts1 x hcheckList hlist
    refine ⟨?_, ?_⟩
    · rw [← hs]
      exact hs1
    · simpa [checkT] using hts
termination_by sizeOf t

private theorem generaliseNoneList (ts : List InferT)
    (s0 : HolFiniteMapExact Nat Nat) (ts' : List InferT) (x : Nat → Prop)
    (hcheck : checkTList 0 x ts)
    (hgen : generaliseListMap 0 0 HolFiniteMapExact.empty ts = (0, s0, ts')) :
    s0 = HolFiniteMapExact.empty ∧ checkTList 0 (fun _ => False) ts := by
  cases ts with
  | nil =>
    simp [generaliseListMap] at hgen
    exact ⟨hgen.1.symm, by simp⟩
  | cons t ts =>
    simp only [checkTList] at hcheck
    rcases hcheck with ⟨hcheckT, hcheckTs⟩
    rcases hmap : generaliseMap 0 0 HolFiniteMapExact.empty t with ⟨c, s1, t1⟩
    rcases hrest : generaliseListMap 0 (c + 0) s1 ts with ⟨c', s2, ts1⟩
    simp only [generaliseListMap, hmap, hrest] at hgen
    injection hgen with hsum hrestEq
    injection hrestEq with hs _
    have hc0 : c = 0 := by omega
    have hc'0 : c' = 0 := by omega
    rw [hc0] at hmap
    have hmap0 : generaliseMap 0 0 HolFiniteMapExact.empty t = (0, s1, t1) := hmap
    obtain ⟨hs1, ht⟩ := generaliseNoneType t s1 t1 x hcheckT hmap0
    rw [hc0, hc'0, hs1] at hrest
    obtain ⟨hs2, hts⟩ :=
      generaliseNoneList ts s2 ts1 x hcheckTs (by simpa using hrest)
    refine ⟨?_, ?_⟩
    · rw [← hs]
      exact hs2
    · simp [ht, hts]
termination_by sizeOf ts
end

/-- Original `generalise_none`: generalizing with minimum and next both zero
from the empty map yields the empty map whenever the result's generated-variable
count is zero, and closedness of the checked type list.  The source binder `s'`
is named `s0` in Lean to avoid a prime-suffixed witness name.
Length note: HOL is 31 lines from the Theorem line through QED (42-72);
Lean is 15 lines plus 53 lines of private helpers, 68 including helpers
(about 2.2x). -/
@[hol "cakeml/compiler/inference/proofs/inferSoundScript.sml" "generalise_none"
  (fmap_as_finite_support_parameters := [s0])]
theorem generaliseNone :
    (∀ (t : InferT) (s0 : HolFiniteMapExact Nat Nat) (t' : InferT)
      (x : Nat → Prop),
      checkT 0 x t ∧ generaliseMap 0 0 HolFiniteMapExact.empty t = (0, s0, t') →
        s0 = HolFiniteMapExact.empty ∧ checkT 0 (fun _ => False) t) ∧
    ∀ (ts : List InferT) (s0 : HolFiniteMapExact Nat Nat)
      (ts' : List InferT) (x : Nat → Prop),
      checkTList 0 x ts ∧
        generaliseListMap 0 0 HolFiniteMapExact.empty ts = (0, s0, ts') →
        s0 = HolFiniteMapExact.empty ∧ checkTList 0 (fun _ => False) ts := by
  constructor
  · intro t s0 t' x h
    exact generaliseNoneType t s0 t' x h.1 h.2
  · intro ts s0 ts' x h
    exact generaliseNoneList ts s0 ts' x h.1 h.2

private theorem checkTListForall {n : Nat} {uvars : Nat → Prop} {ts : List InferT} :
    checkTList n uvars ts ↔ ∀ t ∈ ts, checkT n uvars t := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [checkTList_cons, List.mem_cons, forall_eq_or_imp, ih]

mutual
private theorem dbSubstInferSubstSwap2Type (t : InferT)
    (s : HolFiniteMapExact Nat InferT) (tvs : Nat) (hw : tWfs s)
    (hcheck : checkT tvs (fun _ => False) t) :
    convertT (tWalkstar s
        (inferDeBruijnSubst ((List.range tvs).map InferT.uvar) t)) =
      deBruijnSubst 0
        (((List.range tvs).map InferT.uvar).map
          (fun x => convertT (tWalkstar s x))) (convertT t) := by
  cases t with
  | uvar v => simp at hcheck
  | varDb k =>
    have hk : k < tvs := by simpa using hcheck
    have hklen : k < ((List.range tvs).map InferT.uvar).length := by
      simpa using hk
    have hinfer : inferDeBruijnSubst ((List.range tvs).map InferT.uvar) (.varDb k)
        = .uvar k := by
      rw [(inferDeBruijnSubstAlt ((List.range tvs).map InferT.uvar) k [] 0).1]
      simp only [dite_eq_left hklen, List.getElem_map]
      rw [List.getElem_range (by simpa using hk)]
    rw [hinfer]
    have hcond : 0 ≤ k ∧ k < (((List.range tvs).map InferT.uvar).map
        (fun x => convertT (tWalkstar s x))).length + 0 := by
      simp only [List.length_map, List.length_range, Nat.add_zero]
      omega
    simp only [convertT, deBruijnSubst, dite_eq_left hcond, Nat.sub_zero]
    rw [List.getElem_map, List.getElem_map, List.getElem_range (by simpa using hk)]
  | app ts tc =>
    have hlist : checkTList tvs (fun _ => False) ts := by
      simpa [checkT] using hcheck
    have hforall : ∀ t ∈ ts, checkT tvs (fun _ => False) t :=
      checkTListForall.mp hlist
    have hrec := dbSubstInferSubstSwap2List ts s tvs hw hforall
    rw [(inferDeBruijnSubstAlt ((List.range tvs).map InferT.uvar) 0 ts tc).2.1]
    rw [(tWalkstarEqn1 s 0
      (ts.map (inferDeBruijnSubst ((List.range tvs).map InferT.uvar))) tc hw).2]
    rw [convertTEqn.2]
    have hdb : deBruijnSubst 0
        (((List.range tvs).map InferT.uvar).map
          (fun x => convertT (tWalkstar s x)))
        (convertT (.app ts tc)) =
        .app ((ts.map convertT).map (deBruijnSubst 0
          (((List.range tvs).map InferT.uvar).map
            (fun x => convertT (tWalkstar s x))))) tc := by
      rw [convertTEqn.2]
      simp only [deBruijnSubst, TypeSysProps.deBruijnSubstList_eq_map]
    rw [hdb]
    simp only [List.map_map, Function.comp_def] at hrec ⊢
    rw [hrec]
termination_by sizeOf t

private theorem dbSubstInferSubstSwap2List (ts : List InferT)
    (s : HolFiniteMapExact Nat InferT) (tvs : Nat) (hw : tWfs s)
    (hcheck : ∀ t ∈ ts, checkT tvs (fun _ => False) t) :
    ts.map (fun t => convertT (tWalkstar s
        (inferDeBruijnSubst ((List.range tvs).map InferT.uvar) t))) =
      ts.map (fun t => deBruijnSubst 0
        (((List.range tvs).map InferT.uvar).map
          (fun x => convertT (tWalkstar s x))) (convertT t)) := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    simp only [List.mem_cons, forall_eq_or_imp] at hcheck
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨dbSubstInferSubstSwap2Type t s tvs hw hcheck.1,
      dbSubstInferSubstSwap2List ts s tvs hw hcheck.2⟩
termination_by sizeOf ts
end

/-- The canonical map parameter witness for `db_subst_infer_subst_swap2`. -/
theorem holFmapAsFiniteSupportParamWitness_dbSubstInferSubstSwap2_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

/-- Original `db_subst_infer_subst_swap2`: normalization commutes with
substituting the fresh unification variables for the first `tvs` bound variables
and with conversion, for a checked type and for a checked list.  The source's
vacuous binders `uvar` and `n` are kept at the independent types `α`, `β` and
`γ`, `δ`, named `_uvar` and `_n` to silence unused-variable warnings.  The
walkstar model is equal to HOL's definition for well-formed substitutions only;
outside t_wfs HOL leaves t_walkstar unspecified and Lean makes a choice. The
theorem carries the t_wfs s premise.
Length note: HOL is 30 lines from the Theorem line through QED (723-752);
Lean is 22 lines plus 75 lines of private helpers, 97 including helpers
(about 3.2x). -/
@[hol "cakeml/compiler/inference/proofs/inferSoundScript.sml" "db_subst_infer_subst_swap2"
  (fmap_as_finite_support_parameters := [s])]
theorem dbSubstInferSubstSwap2 {α β γ δ : Type} :
    (∀ (t : InferT) (s : HolFiniteMapExact Nat InferT) (tvs : Nat)
      (_uvar : α) (_n : β),
      tWfs s ∧ checkT tvs (fun _ => False) t →
      convertT (tWalkstar s
          (inferDeBruijnSubst ((List.range tvs).map InferT.uvar) t)) =
        deBruijnSubst 0
          (((List.range tvs).map InferT.uvar).map
            (fun x => convertT (tWalkstar s x))) (convertT t)) ∧
    ∀ (ts : List InferT) (s : HolFiniteMapExact Nat InferT) (tvs : Nat)
      (_uvar : γ) (_n : δ),
      tWfs s ∧ (∀ t ∈ ts, checkT tvs (fun _ => False) t) →
      ts.map (fun t => convertT (tWalkstar s
          (inferDeBruijnSubst ((List.range tvs).map InferT.uvar) t))) =
        ts.map (fun t => deBruijnSubst 0
          (((List.range tvs).map InferT.uvar).map
            (fun x => convertT (tWalkstar s x))) (convertT t)) := by
  constructor
  · intro t s tvs _uvar _n h
    exact dbSubstInferSubstSwap2Type t s tvs h.1 h.2
  · intro ts s tvs _uvar _n h
    exact dbSubstInferSubstSwap2List ts s tvs h.1 h.2

@[hol "cakeml/compiler/inference/proofs/inferSoundScript.sml" "env_rel_complete_bind"
  (fmap_as_finite_support_result_observations := [Flapjack.HolFiniteMapExact.holEmpty])]
theorem envRelCompleteBind (ienv : Env) (tenv : TypeEnv) (tvs : Nat)
    (h : envRelCompleteModel HolFiniteMapExact.holEmpty ienv tenv .empty) :
    envRelCompleteModel HolFiniteMapExact.holEmpty ienv tenv (bindTvar tvs .empty) := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro id n t found
  rw [lookupVarBindTvarEmpty] at found
  obtain ⟨closed, n', t', lookup, approx⟩ := h.2.2 id n t found
  refine ⟨closed, n', t', lookup, ?_⟩
  have widened := approxBound HolFiniteMapExact.holEmpty tvs n n' (unconvertT t) t' approx
  by_cases zero : tvs = 0 <;> simpa [bindTvar, numTvs, zero] using widened

end Flapjack.Compiler.Inference.InferSound
