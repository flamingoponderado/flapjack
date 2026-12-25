module

public import Flapjack.Misc.Sptree
public import Flapjack.Pancake.Semantics.LoopProps.UnassignedVarsExact

@[expose] public section

/-!
# sptree `delete` / `list_delete` lookup lemmas

Flapjack infrastructure (no CakeML declarations): the HOL `sptree` library facts
`lookup_delete` and the `list_delete` lookup characterisation, over the exact
`Spt` carrier.
-/

namespace Flapjack

/-- HOL `sptree$lookup_delete` (HOL/src sptree library; no CakeML tag). -/
theorem sptLookup_sptDelete {α : Type} :
    ∀ (t : Spt α) (n k : Nat), sptLookup k (sptDelete n t) = if k = n then none else sptLookup k t
  | .ln, n, k => by simp [sptDelete, sptLookup]
  | .ls v, n, k => by
      by_cases hn : n = 0 <;> by_cases hk : k = 0 <;> simp [sptDelete, sptLookup, hn, hk] <;> omega
  | .bn l r, n, k => by
      by_cases hn : n = 0
      · subst hn; by_cases hk : k = 0 <;> simp [sptDelete, sptLookup, hk]
      · simp only [sptDelete, hn, ite_false]
        by_cases he : n % 2 = 0
        · simp only [he, ite_true, sptLookup_sptMkBN]
          by_cases hk : k = 0
          · simp [sptLookup, hk] <;> omega
          · by_cases hke : k % 2 = 0
            · simp only [sptLookup, hk, hke, ite_false, ite_true, sptLookup_sptDelete l]
              by_cases h : k = n
              · subst h; simp
              · have : (k - 1) / 2 ≠ (n - 1) / 2 := by omega
                simp [h, this]
            · simp only [sptLookup, hk, hke, ite_false]
              have : k ≠ n := by omega
              simp [this]
        · simp only [he, ite_false, sptLookup_sptMkBN]
          by_cases hk : k = 0
          · simp [sptLookup, hk] <;> omega
          · by_cases hke : k % 2 = 0
            · simp only [sptLookup, hk, hke, ite_false, ite_true]
              have : k ≠ n := by omega
              simp [this]
            · simp only [sptLookup, hk, hke, ite_false, sptLookup_sptDelete r]
              by_cases h : k = n
              · subst h; simp
              · have : (k - 1) / 2 ≠ (n - 1) / 2 := by omega
                simp [h, this]
  | .bs l v r, n, k => by
      by_cases hn : n = 0
      · subst hn; by_cases hk : k = 0 <;> simp [sptDelete, sptLookup, hk]
      · simp only [sptDelete, hn, ite_false]
        by_cases he : n % 2 = 0
        · simp only [he, ite_true, sptLookup_sptMkBS]
          by_cases hk : k = 0
          · simp [sptLookup, hk] <;> omega
          · by_cases hke : k % 2 = 0
            · simp only [sptLookup, hk, hke, ite_false, ite_true, sptLookup_sptDelete l]
              by_cases h : k = n
              · subst h; simp
              · have : (k - 1) / 2 ≠ (n - 1) / 2 := by omega
                simp [h, this]
            · simp only [sptLookup, hk, hke, ite_false]
              have : k ≠ n := by omega
              simp [this]
        · simp only [he, ite_false, sptLookup_sptMkBS]
          by_cases hk : k = 0
          · simp [sptLookup, hk] <;> omega
          · by_cases hke : k % 2 = 0
            · simp only [sptLookup, hk, hke, ite_false, ite_true]
              have : k ≠ n := by omega
              simp [this]
            · simp only [sptLookup, hk, hke, ite_false, sptLookup_sptDelete r]
              by_cases h : k = n
              · subst h; simp
              · have : (k - 1) / 2 ≠ (n - 1) / 2 := by omega
                simp [h, this]

/-- Original `lookup_list_delete`: lookup after deleting a key list. -/
@[hol "cakeml/compiler/backend/backend_commonScript.sml" "lookup_list_delete"]
theorem sptLookup_sptListDelete {α : Type} :
    ∀ (ks : List Nat) (t : Spt α) (k : Nat),
      sptLookup k (sptListDelete ks t) = if k ∈ ks then none else sptLookup k t
  | [], t, k => by simp [sptListDelete]
  | x :: xs, t, k => by
      simp only [sptListDelete, sptLookup_sptListDelete xs, sptLookup_sptDelete, List.mem_cons]
      by_cases h1 : k = x <;> by_cases h2 : k ∈ xs <;> simp [h1, h2]

end Flapjack
