import Flapjack.Basis.Pure.MlString.Prefix

@[expose] public section

namespace Flapjack

theorem eqSome (p : Nat → Prop) (n : Nat) :
    holOLeast p = some n ↔ p n ∧ ∀ m, m < n → ¬ p m := by
  classical
  unfold holOLeast
  by_cases h : ∃ k, p k
  · rw [dif_pos h, Option.some.injEq, Nat.find_eq_iff h]
  · rw [dif_neg h]
    constructor
    · intro hx
      exact absurd hx (by simp)
    · rintro ⟨hn, _⟩
      exact absurd ⟨n, hn⟩ h

theorem eqNone (p : Nat → Prop) :
    holOLeast p = none ↔ ∀ n, ¬ p n := by
  classical
  unfold holOLeast
  by_cases h : ∃ k, p k
  · rw [dif_pos h]
    constructor
    · intro hx
      exact absurd hx (by simp)
    · intro hn
      exact absurd (Nat.find_spec h) (hn (Nat.find h))
  · rw [dif_neg h]
    constructor
    · intro _ n hp
      exact h ⟨n, hp⟩
    · intro _
      rfl

theorem congr {p q : Nat → Prop} (h : ∀ n, p n ↔ q n) :
    holOLeast p = holOLeast q := by
  classical
  unfold holOLeast
  by_cases hp : ∃ n, p n
  · have hq : ∃ n, q n := hp.imp fun n => (h n).mp
    rw [dif_pos hp, dif_pos hq, Option.some.injEq, Nat.find_congr' (hpq := fun {n} => h n)]
  · have hq : ¬ ∃ n, q n := fun hq => hp (hq.imp fun n => (h n).mpr)
    rw [dif_neg hp, dif_neg hq]

end Flapjack

namespace Flapjack.Basis.Pure.MlString

open MlString

theorem leStep (P : Nat → Bool) (i : Nat) :
    holOLeast (fun j => i ≤ j ∧ P j = true) =
      if P i then some i else holOLeast (fun j => i + 1 ≤ j ∧ P j = true) := by
  classical
  by_cases hi : P i
  · rw [if_pos hi, Flapjack.eqSome]
    exact ⟨⟨Nat.le_refl i, hi⟩, fun m hm hle => by omega⟩
  · rw [if_neg hi]
    refine Flapjack.congr fun j => ?_
    constructor
    · rintro ⟨hle, hp⟩
      have hne : j ≠ i := fun heq => hi (heq ▸ hp)
      exact ⟨by omega, hp⟩
    · rintro ⟨hle, hp⟩
      exact ⟨by omega, hp⟩

private theorem oleast_restrict (s : MlString) (P : HolChar → Bool) (i : Nat) :
    holOLeast (fun j => i ≤ j ∧ j < strlen s ∧ P (strsub s j) = true) =
      holOLeast (fun j => i ≤ j ∧ (decide (j < strlen s) && P (strsub s j)) = true) :=
  Flapjack.congr fun j => by
    rw [Bool.and_eq_true, decide_eq_true_eq]

theorem findiOleast (P : HolChar → Bool) (i : Nat) (s : MlString) :
    strFindi P i s =
      holOLeast (fun j => i ≤ j ∧ j < strlen s ∧ P (strsub s j) = true) := by
  fun_induction strFindi P i s with
  | case1 i hlt hp =>
      exact ((Flapjack.eqSome _ _).mpr
        ⟨⟨Nat.le_refl i, hlt, hp⟩, fun m hm hle => by omega⟩).symm
  | case2 i hlt hn ih =>
      have hQ : ¬ ((decide (i < strlen s) && P (strsub s i)) = true) := by
        intro h
        rw [Bool.and_eq_true] at h
        exact hn h.2
      have hstep :
          holOLeast (fun j => i ≤ j ∧ j < strlen s ∧ P (strsub s j) = true) =
            holOLeast (fun j => i + 1 ≤ j ∧ j < strlen s ∧ P (strsub s j) = true) := by
        rw [oleast_restrict s P i,
          leStep (fun j => decide (j < strlen s) && P (strsub s j)) i, if_neg hQ,
          ← oleast_restrict s P (i + 1)]
      exact ih.trans hstep.symm
  | case3 i hn =>
      exact ((Flapjack.eqNone _).mpr (by
        rintro j ⟨hle, hlt, _⟩
        omega)).symm

end Flapjack.Basis.Pure.MlString
