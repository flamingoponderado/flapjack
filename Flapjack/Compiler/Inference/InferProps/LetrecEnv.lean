module

public import Flapjack.Compiler.Inference.Infer.EnvironmentInvariant
public import Flapjack.NamespaceProps.All

@[expose] public section

/-!
# The letrec environment check

Lean counterparts of the `inferProps` statements about the environment built
from a list of mutually recursive function definitions: each function name maps
to the de Bruijn pair `(0, uvar (n + uvs'))` for its position `n`, and the
whole namespace passes the inference-type check against the enclosing uvar
bound. HOL leaves the function, argument and expression types free, so the
Lean statements keep the same independent type variables.
-/

namespace Flapjack.Compiler.Inference.InferProps
open Flapjack.Compiler.Inference.Infer
open Flapjack.NamespaceHOL

noncomputable local instance (α : Type) : DecidableEq α := Classical.typeDecidableEq α

/-- Every entry of the zipped letrec alist carries the uvar of its position. -/
private theorem memLetrecZip {α β γ : Type} (funs : List (α × β × γ))
    (g : Nat → InferT) (entry : α × (Nat × InferT))
    (h : entry ∈ List.zipWith (fun p uvar => (p.1, (0, uvar))) funs
      ((List.range funs.length).map g)) :
    ∃ n, n < funs.length ∧ entry.2 = (0, g n) := by
  induction funs generalizing g with
  | nil =>
    simp at h
  | cons p rest ih =>
    have hlen : (p :: rest).length = rest.length + 1 := rfl
    rw [hlen, List.range_succ_eq_map] at h
    simp only [List.map_cons, List.map_map, List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | htail
    · exact ⟨0, by omega, by simp⟩
    · obtain ⟨n, hn, hval⟩ := ih (fun k => g (k + 1)) htail
      exact ⟨n + 1, by omega, hval⟩

/-- Original `check_env_letrec_lem` (`inferPropsScript.sml:1663`): the letrec
    environment's bindings all check against the enclosing uvar bound. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "check_env_letrec_lem"]
theorem checkEnvLetrecLem {α β γ δ : Type} (uvs : Nat) (funs : List (α × β × γ))
    (uvs' : Nat) :
    (funs = [] ∨ uvs' + funs.length ≤ uvs) →
      nsAll (fun (_ : Ident δ α) entry => checkT entry.1 (fun k => k < uvs) entry.2)
        (alistToNs (List.zipWith (fun p uvar => (p.1, (0, uvar))) funs
          ((List.range funs.length).map (fun n => InferT.uvar (n + uvs'))))) := by
  intro hpre
  apply nsAllAlistToNs
  intro entry hentry
  obtain ⟨n, hn, hval⟩ := memLetrecZip funs (fun n => InferT.uvar (n + uvs')) entry hentry
  rw [hval]
  simp
  rcases hpre with hnil | hle
  · rw [hnil] at hn
    simp at hn
  · omega

/-- Original `check_env_letrec_lem2` (`inferPropsScript.sml:2948`): the plain
    letrec environment passes the check against the number of functions. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "check_env_letrec_lem2"]
theorem checkEnvLetrecLem2 {α β γ δ : Type} (funs : List (α × β × γ)) :
    nsAll (fun (_ : Ident δ α) entry => checkT entry.1 (fun k => k < funs.length) entry.2)
      (alistToNs (List.zipWith (fun p uvar => (p.1, (0, uvar))) funs
        ((List.range funs.length).map InferT.uvar))) := by
  have h := checkEnvLetrecLem (δ := δ) funs.length funs 0 (Or.inr (by omega))
  simpa using h

end Flapjack.Compiler.Inference.InferProps
