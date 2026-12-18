module

public import Flapjack.Compiler.Inference.Infer
public import Flapjack.Compiler.Inference.Infer.EnvironmentInvariant
public import Flapjack.Compiler.Inference.InferProps.CheckMonotone
public import Flapjack.TypeSystemHOL.Environments
public import Flapjack.Misc.RichList

@[expose] public section

/-! The source free-variable check is preserved by the type-variable
substitution that `check_infer_type_subst` builds from fresh inference
variables. -/
namespace Flapjack.Compiler.Inference.InferProps
open Flapjack.TypeSystemHOL Flapjack.Basis.Pure.MlString
  Flapjack.Compiler.Inference Flapjack.Compiler.Inference.Infer

/-- The fresh-variable association list used by `check_infer_type_subst`: each
    type variable of `tvs` is paired with the inference variable at its
    position, offset by `uvs`. -/
private def substFor (tvs : List MlString) (uvs : Nat) : List (MlString × InferT) :=
  tvs.zip ((Flapjack.countList tvs.length).map fun n => InferT.uvar (uvs + n))

/-- `check_freevars_list` as a per-element condition. -/
private theorem checkFreevarsListEvery (dbmax : Nat) (tvs : List MlString)
    (ts : List SemanticT) :
    checkFreevarsList dbmax tvs ts = true ↔
      ∀ t ∈ ts, checkFreevars dbmax tvs t = true := by
  induction ts with
  | nil => simp [checkFreevarsList]
  | cons t rest ih =>
    simp [checkFreevarsList, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]

/-- Peeling the head of the fresh-variable association list shifts the offset
    by one. -/
private theorem substFor_cons (tv : MlString) (rest : List MlString) (uvs : Nat) :
    substFor (tv :: rest) uvs = (tv, InferT.uvar uvs) :: substFor rest (uvs + 1) := by
  simp [substFor, Flapjack.countList, List.map_map, Function.comp_def,
    Nat.add_comm, Nat.add_left_comm]

/-- The `var` case: a listed type variable maps to a fresh inference variable
    whose index is inside the allowed range. -/
private theorem checkInferTypeSubstVar (m : MlString) :
    ∀ (tvs : List MlString) (uvs : Nat), m ∈ tvs →
      checkT 0 (fun v => v < tvs.length + uvs)
        (inferTypeSubst (substFor tvs uvs) (.var m)) := by
  intro tvs
  induction tvs with
  | nil =>
    intro uvs hm
    simp at hm
  | cons tv rest ih =>
    intro uvs hm
    by_cases hmt : m = tv
    · subst hmt
      rw [substFor_cons]
      simp only [inferTypeSubst, List.lookup_cons_self, Option.getD_some, checkT_uvar,
        List.length_cons]
      omega
    · have hmem : m ∈ rest := by
        rcases List.mem_cons.mp hm with h | h
        · exact absurd h hmt
        · exact h
      have hstep : inferTypeSubst ((tv, InferT.uvar uvs) :: substFor rest (uvs + 1)) (.var m) =
          inferTypeSubst (substFor rest (uvs + 1)) (.var m) := by
        simp only [inferTypeSubst, List.lookup_cons]
        have hbeq : (m == tv) = false := by
          rw [beq_eq_false_iff_ne]
          exact hmt
        simp only [hbeq]
      rw [substFor_cons, hstep]
      exact (checkTMore5.1 (inferTypeSubst (substFor rest (uvs + 1)) (.var m))
        (fun v => v < rest.length + (uvs + 1)) 0 (ih (uvs + 1) hmem))
        (fun v => v < (tv :: rest).length + uvs)
        (fun v hv => by
          simp only [List.length_cons] at hv ⊢
          omega)

mutual
/-- The type case: a source type whose free variables are all listed maps to an
    inference type checked against the first `length tvs + uvs` variables. -/
private theorem checkInferTypeSubstType (t : SemanticT) :
    ∀ (tvs : List MlString) (uvs : Nat),
      checkFreevars 0 tvs t = true →
        checkT 0 (fun v => v < tvs.length + uvs)
          (inferTypeSubst (substFor tvs uvs) t) := by
  intro tvs uvs h
  cases t with
  | var m => exact checkInferTypeSubstVar m tvs uvs (by simpa [checkFreevars] using h)
  | varDb n => simp [checkFreevars] at h
  | app ts id =>
    have hall : ∀ a ∈ ts, checkFreevars 0 tvs a = true :=
      (checkFreevarsListEvery 0 tvs ts).1 (by simpa [checkFreevars] using h)
    simp only [inferTypeSubst, checkT_app]
    exact checkInferTypeSubstList ts tvs uvs hall
termination_by sizeOf t

/-- The list case, using the type case for each element. -/
private theorem checkInferTypeSubstList (ts : List SemanticT) :
    ∀ (tvs : List MlString) (uvs : Nat),
      (∀ t ∈ ts, checkFreevars 0 tvs t = true) →
        checkTList 0 (fun v => v < tvs.length + uvs)
          (inferTypeSubstList (substFor tvs uvs) ts) := by
  intro tvs uvs h
  cases ts with
  | nil => simp [inferTypeSubstList]
  | cons t rest =>
    simp only [inferTypeSubstList, checkTList_cons]
    exact ⟨checkInferTypeSubstType t tvs uvs (h t (by simp)),
      checkInferTypeSubstList rest tvs uvs (fun x hx => h x (by simp [hx]))⟩
termination_by sizeOf ts
end

/-- Original `check_infer_type_subst` (`inferPropsScript.sml:1498`), a `[local]`
    theorem: a source type whose free variables are all listed in `tvs` maps,
    under the fresh-variable substitution, to a type whose inference variables
    are among the first `LENGTH tvs + uvs`. HOL's `count n` is the set
    `{0, …, n - 1}`, rendered as the predicate `fun v => v < n`. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "check_infer_type_subst"]
theorem checkInferTypeSubst :
    (∀ (t : SemanticT) (tvs : List MlString) (uvs : Nat),
      checkFreevars 0 tvs t = true →
        checkT 0 (fun v => v < tvs.length + uvs)
          (inferTypeSubst
            (tvs.zip ((Flapjack.countList tvs.length).map fun n => InferT.uvar (uvs + n))) t)) ∧
    (∀ (ts : List SemanticT) (tvs : List MlString) (uvs : Nat),
      (∀ t ∈ ts, checkFreevars 0 tvs t = true) →
        ∀ t ∈ ts, checkT 0 (fun v => v < tvs.length + uvs)
          (inferTypeSubst
            (tvs.zip ((Flapjack.countList tvs.length).map fun n => InferT.uvar (uvs + n))) t)) := by
  constructor
  · intro t tvs uvs h
    exact checkInferTypeSubstType t tvs uvs h
  · intro ts tvs uvs h a ha
    exact checkInferTypeSubstType a tvs uvs (h a ha)

end Flapjack.Compiler.Inference.InferProps
