import Mathlib.Tactic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

open Classical

noncomputable def holLeast (s : Set Nat) : Nat := sInf s

example (P : Nat → Prop) (n : Nat) (hn : P n) :
    holLeast {x | P x ∧ n ≤ x} = n := by
  unfold holLeast
  have hmem : n ∈ {x : Nat | P x ∧ n ≤ x} := ⟨hn, Nat.le_refl n⟩
  have hle : sInf {x : Nat | P x ∧ n ≤ x} ≤ n := Nat.sInf_le hmem
  have hge : n ≤ sInf {x : Nat | P x ∧ n ≤ x} :=
    le_csInf ⟨n, hmem⟩ (fun y hy => hy.2)
  exact Nat.le_antisymm hle hge

example (P : Nat → Prop) (n : Nat) (hn : ¬ P n) (hx : ∃ x, P x ∧ n ≤ x) :
    (fun x => P x ∧ n ≤ x) = (fun x => P x ∧ (n + 1) ≤ x) := by
  funext x
  apply propext
  constructor
  · rintro ⟨hp, hle⟩
    refine ⟨hp, ?_⟩
    rcases Nat.eq_or_lt_of_le hle with he | hlt
    · exact absurd (he ▸ hp) hn
    · omega
  · rintro ⟨hp, hle⟩
    exact ⟨hp, by omega⟩

example (P : Nat → Prop) (n : Nat) (hn : ¬ P n) (hx : ¬ ∃ x, P x ∧ n ≤ x) :
    ¬ ∃ x, P x ∧ (n + 1) ≤ x := by
  intro h
  obtain ⟨x, hp, hle⟩ := h
  exact hx ⟨x, hp, by omega⟩
