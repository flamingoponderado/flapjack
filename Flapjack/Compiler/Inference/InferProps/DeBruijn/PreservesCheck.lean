module

public import Flapjack.Compiler.Inference.Infer.DeBruijn
public import Flapjack.Compiler.Inference.Infer.EnvironmentInvariant

@[expose] public section

namespace Flapjack.Compiler.Inference.InferProps
open Flapjack.Compiler.Inference.Infer

mutual
/-- Structural induction helper for the original substitution check. -/
private theorem checkSubstType (s : List InferT) (n : Nat) (uvs : Nat → Prop)
    (hs : ∀ t ∈ s, checkT n uvs t) (t : InferT)
    (ht : checkT (n + s.length) uvs t) : checkT n uvs (inferDeBruijnSubst s t) := by
  cases t with
  | varDb k =>
    have hk : k < n + s.length := by simpa using ht
    by_cases h : k < s.length
    · have hm : s[k] ∈ s := List.getElem_mem h
      simpa [inferDeBruijnSubst, h] using hs s[k] hm
    · have hk' : k - s.length < n := by omega
      simpa [inferDeBruijnSubst, h] using hk'
  | uvar k => simpa [inferDeBruijnSubst] using ht
  | app ts tc =>
    have ht' := (checkT_app (n + s.length) tc uvs ts).mp ht
    have hc := checkSubstList s n uvs hs ts ht'
    simpa [inferDeBruijnSubst] using hc
termination_by sizeOf t

/-- List recursion used by the structural induction on inference types. -/
private theorem checkSubstList (s : List InferT) (n : Nat) (uvs : Nat → Prop)
    (hs : ∀ t ∈ s, checkT n uvs t) (ts : List InferT)
    (ht : checkTList (n + s.length) uvs ts) :
    checkTList n uvs (inferDeBruijnSubstList s ts) := by
  cases ts with
  | nil => simp [inferDeBruijnSubstList]
  | cons t ts =>
    have ht' := (checkTList_cons (n + s.length) uvs t ts).mp ht
    simp [inferDeBruijnSubstList, checkSubstType s n uvs hs t ht'.1,
      checkSubstList s n uvs hs ts ht'.2]
termination_by sizeOf ts
end

@[hol "cakeml/compiler/inference/inferPropsScript.sml" "check_t_infer_deBruijn_subst"]
theorem checkTInferDeBruijnSubst (subst : List InferT) (t : InferT)
    (tvs : Nat) (uvs : Nat → Prop)
    (h : checkT (tvs + subst.length) uvs t ∧ (∀ x ∈ subst, checkT tvs uvs x)) :
    checkT tvs uvs (inferDeBruijnSubst subst t) :=
  checkSubstType subst tvs uvs h.2 t h.1

mutual
/-- Structural induction helper for the original reverse substitution check. -/
private theorem uncheckSubstType (s : List InferT) (n : Nat) (uvs : Nat → Prop)
    (t : InferT) (ht : checkT n uvs (inferDeBruijnSubst s t)) :
    checkT (n + s.length) uvs t := by
  cases t with
  | varDb k =>
    by_cases hk : k < s.length
    · have hh : k < n + s.length := by omega
      simpa using hh
    · have h' : k - s.length < n := by simpa [inferDeBruijnSubst, hk] using ht
      have hh : k < n + s.length := by omega
      simpa using hh
  | uvar k => simpa [inferDeBruijnSubst] using ht
  | app ts tc =>
    have ht' : checkTList n uvs (inferDeBruijnSubstList s ts) := by
      simpa [inferDeBruijnSubst] using ht
    exact (checkT_app (n + s.length) tc uvs ts).mpr (uncheckSubstList s n uvs ts ht')
termination_by sizeOf t

/-- List recursion used by the reverse structural induction. -/
private theorem uncheckSubstList (s : List InferT) (n : Nat) (uvs : Nat → Prop)
    (ts : List InferT) (ht : checkTList n uvs (inferDeBruijnSubstList s ts)) :
    checkTList (n + s.length) uvs ts := by
  cases ts with
  | nil => simp
  | cons t ts =>
    have ht' : checkT n uvs (inferDeBruijnSubst s t) ∧
        checkTList n uvs (inferDeBruijnSubstList s ts) := by
      simpa [inferDeBruijnSubstList] using ht
    exact (checkTList_cons (n + s.length) uvs t ts).mpr
      ⟨uncheckSubstType s n uvs t ht'.1, uncheckSubstList s n uvs ts ht'.2⟩
termination_by sizeOf ts
end

@[hol "cakeml/compiler/inference/inferPropsScript.sml" "infer_deBruijn_subst_uncheck"]
theorem inferDeBruijnSubstUncheck (s : List InferT) (t : InferT)
    (maxTvs : Nat) (uvs : Nat → Prop)
    (h : checkT maxTvs uvs (inferDeBruijnSubst s t)) :
    checkT (maxTvs + s.length) uvs t :=
  uncheckSubstType s maxTvs uvs t h

/-- Every element of the offset range substitution is a fresh variable. -/
private theorem checkTRangeUvar (uvs tvs : Nat) (x : InferT)
    (hx : x ∈ (List.range tvs).map (fun n => InferT.uvar (uvs + n))) :
    checkT 0 (fun k => k < uvs + tvs) x := by
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
  rw [checkT_uvar]
  have : n < tvs := List.mem_range.mp hn
  omega

/-- Every element of the plain range substitution is a fresh variable. -/
private theorem checkTRangeUvarZero (tvs1 tvs2 : Nat) (x : InferT)
    (hx : x ∈ (List.range tvs2).map InferT.uvar) :
    checkT tvs1 (fun k => k < tvs2) x := by
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
  rw [checkT_uvar]
  exact List.mem_range.mp hn

/-- A pointwise-equivalent mapped list is checked exactly when the source is. -/
private theorem checkTListMapIff (ts : List InferT) (f : InferT → InferT)
    (n m : Nat) (uvs : Nat → Prop)
    (h : ∀ a, checkT n uvs (f a) ↔ checkT m uvs a) :
    checkTList n uvs (ts.map f) ↔ checkTList m uvs ts := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, checkTList_cons]
    exact ⟨fun hc => ⟨(h t).mp hc.1, ih.mp hc.2⟩,
      fun hc => ⟨(h t).mpr hc.1, ih.mpr hc.2⟩⟩

/-- Type case of the offset range substitution check. -/
private theorem checkTInferDbSubstType (t : InferT) (uvs tvs : Nat) :
    checkT 0 (fun k => k < uvs + tvs)
        (inferDeBruijnSubst ((List.range tvs).map (fun n => InferT.uvar (uvs + n))) t) ↔
      checkT tvs (fun k => k < uvs + tvs) t := by
  constructor
  · intro h
    have := inferDeBruijnSubstUncheck
      ((List.range tvs).map (fun n => InferT.uvar (uvs + n))) t 0
      (fun k => k < uvs + tvs) h
    simpa using this
  · intro h
    refine checkTInferDeBruijnSubst
      ((List.range tvs).map (fun n => InferT.uvar (uvs + n))) t 0
      (fun k => k < uvs + tvs) ⟨?_, checkTRangeUvar uvs tvs⟩
    simpa using h

/-- Original `check_t_infer_db_subst` (`inferPropsScript.sml:1689`): checking
    the offset range substitution is checking the source against `tvs`. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "check_t_infer_db_subst"]
theorem checkTInferDbSubst :
    (∀ (t : InferT) (uvs tvs : Nat),
      checkT 0 (fun k => k < uvs + tvs)
          (inferDeBruijnSubst ((List.range tvs).map (fun n => InferT.uvar (uvs + n))) t) ↔
        checkT tvs (fun k => k < uvs + tvs) t) ∧
    (∀ (ts : List InferT) (uvs tvs : Nat),
      checkTList 0 (fun k => k < uvs + tvs)
          (ts.map (inferDeBruijnSubst
            ((List.range tvs).map (fun n => InferT.uvar (uvs + n))))) ↔
        checkTList tvs (fun k => k < uvs + tvs) ts) := by
  constructor
  · exact checkTInferDbSubstType
  · intro ts uvs tvs
    exact checkTListMapIff ts _ 0 tvs (fun k => k < uvs + tvs)
      (fun a => checkTInferDbSubstType a uvs tvs)

/-- Type case of the plain range substitution check. -/
private theorem checkTInferDbSubst2Type (t : InferT) (tvs1 tvs2 : Nat) :
    checkT tvs1 (fun k => k < tvs2)
        (inferDeBruijnSubst ((List.range tvs2).map InferT.uvar) t) ↔
      checkT (tvs1 + tvs2) (fun k => k < tvs2) t := by
  constructor
  · intro h
    have := inferDeBruijnSubstUncheck ((List.range tvs2).map InferT.uvar) t tvs1
      (fun k => k < tvs2) h
    simpa using this
  · intro h
    refine checkTInferDeBruijnSubst ((List.range tvs2).map InferT.uvar) t tvs1
      (fun k => k < tvs2) ⟨?_, checkTRangeUvarZero tvs1 tvs2⟩
    simpa using h

/-- Original `check_t_infer_db_subst2` (`inferPropsScript.sml:1705`): checking
    the plain range substitution raises the de Bruijn bound by `tvs2`. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "check_t_infer_db_subst2"]
theorem checkTInferDbSubst2 :
    (∀ (t : InferT) (tvs1 tvs2 : Nat),
      checkT tvs1 (fun k => k < tvs2)
          (inferDeBruijnSubst ((List.range tvs2).map InferT.uvar) t) ↔
        checkT (tvs1 + tvs2) (fun k => k < tvs2) t) ∧
    (∀ (ts : List InferT) (tvs1 tvs2 : Nat),
      checkTList tvs1 (fun k => k < tvs2)
          (ts.map (inferDeBruijnSubst ((List.range tvs2).map InferT.uvar))) ↔
        checkTList (tvs1 + tvs2) (fun k => k < tvs2) ts) := by
  constructor
  · exact checkTInferDbSubst2Type
  · intro ts tvs1 tvs2
    exact checkTListMapIff ts _ tvs1 (tvs1 + tvs2) (fun k => k < tvs2)
      (fun a => checkTInferDbSubst2Type a tvs1 tvs2)

end Flapjack.Compiler.Inference.InferProps
