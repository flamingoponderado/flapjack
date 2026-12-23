module

public import Flapjack.Misc.SptreeLookup
public import Flapjack.Misc.Sptree.SizeDomain

@[expose] public section

/-!
Lookup, domain and size laws of sparse-tree deletion, from
`hol4/src/finite_maps/sptreeScript.sml`.
-/
namespace Flapjack

/-- Exact HOL `lookup_delete` (`sptreeScript.sml:717-...`): deleting a key
    leaves every other lookup unchanged and removes the deleted key, in HOL's
    explicit binder order `t, k1, k2`. The module's own untagged
    `sptLookup_sptDelete` already proves the same equation with the delete key
    bound before the lookup key, so the tagged theorem is its one-line
    restatement in HOL's order. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "lookup_delete"]
theorem sptLookupDelete {α : Type} (t : Spt α) (k1 k2 : Nat) :
    sptLookup k1 (sptDelete k2 t) = if k1 = k2 then none else sptLookup k1 t :=
  sptLookup_sptDelete t k2 k1

/-- Exact HOL `domain_delete` (`sptreeScript.sml:730-735`): deleting a key
    removes exactly that key from the domain, rendered pointwise as in the
    sibling `domain_difference` port. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "domain_delete"]
theorem sptDomain_sptDelete {α : Type} (k : Nat) (t : Spt α) :
    sptDomain (sptDelete k t) = fun x => sptDomain t x ∧ x ≠ k := by
  funext x
  by_cases same : x = k
  · subst same
    have removed : sptLookup x (sptDelete x t) = none := by
      rw [sptLookup_sptDelete t x x]
      simp
    simp [sptDomain, removed]
  · have kept : sptLookup x (sptDelete k t) = sptLookup x t := by
      rw [sptLookup_sptDelete t k x]
      simp [same]
    simp [sptDomain, kept, same]

/-- Exact HOL `size_delete` (`sptreeScript.sml:1940-1948`): deleting a key
    either keeps the size (absent key) or drops it by one (present key). HOL
    derives it from `size_domain` and `lookup_delete`; the port does the same
    through the tagged `size_domain` and `domain_delete`. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "size_delete"]
theorem sptSize_sptDelete {α : Type} (n : Nat) (t : Spt α) :
    sptSize (sptDelete n t) =
      if sptLookup n t = none then sptSize t else sptSize t - 1 := by
  rw [sptSize_domain, sptSize_domain, sptDomain_sptDelete]
  by_cases outside : sptLookup n t = none
  · have notmem : ¬ sptDomain t n := by
      simp [sptDomain, outside]
    rw [ite_eq_left outside]
    congr 1
    funext x
    apply propext
    constructor
    · intro both
      exact both.1
    · intro inside
      refine ⟨inside, ?_⟩
      intro same
      rw [same] at inside
      exact notmem inside
  · rw [ite_eq_right outside]
    have mem : sptDomain t n := by
      cases h : sptLookup n t with
      | none => exact absurd h outside
      | some v => simp [sptDomain, h]
    have rebuild : sptDomain t =
        (insert n {x | sptDomain t x ∧ x ≠ n} : Set Nat) := by
      funext x
      apply propext
      by_cases same : x = n
      · subst same
        constructor
        · intro ignored
          exact Or.inl rfl
        · intro ignored
          exact mem
      · constructor
        · intro inside
          exact Or.inr ⟨inside, same⟩
        · intro inside
          rcases inside with equal | both
          · exact absurd equal same
          · exact both.1
    conv_rhs => rw [rebuild]
    rw [Set.ncard_insert_of_notMem (s := {x | sptDomain t x ∧ x ≠ n})
      (by
        intro both
        exact both.2 rfl)
      ((sptDomain_finite t).subset (by
        intro x hx
        exact hx.1))]
    have sameSet : {x | sptDomain t x ∧ x ≠ n} =
        (fun x => sptDomain t x ∧ x ≠ n) := rfl
    rw [sameSet]
    omega

/-- Flapjack infrastructure: under well-formedness a branch node does not
    collapse, so the smart constructor rebuilds the original node. -/
private theorem mkBN_eq_bn_of_wf {α : Type} {l r : Spt α}
    (valid : sptWf (.bn l r) = true) : sptMkBN l r = .bn l r := by
  cases l
  all_goals cases r
  all_goals simp_all [sptMkBN, sptWf, sptIsEmpty]

/-- Flapjack infrastructure: under well-formedness a value-bearing branch node
    does not collapse either. -/
private theorem mkBS_eq_bs_of_wf {α : Type} {l : Spt α} {v : α} {r : Spt α}
    (valid : sptWf (.bs l v r) = true) : sptMkBS l v r = .bs l v r := by
  cases l
  all_goals cases r
  all_goals simp_all [sptMkBS, sptWf, sptIsEmpty]

end Flapjack
