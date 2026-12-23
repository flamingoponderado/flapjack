module

public import Flapjack.Misc.OptionLeast
public import Mathlib.Data.Nat.Find
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Option.Basic

@[expose] public section

/-!
# HOL4 `WhileTheory`'s `OWHILE`

HOL's `OWHILE guard body s` iterates `body` from `s` while `guard` holds, and
returns `SOME` of the first state at which the guard fails, or `NONE` when the
guard never fails.  Its HOL definition (`WhileTheory.OWHILE_def`) is the
computable

  `OWHILE G f s = if ∃n. ¬G (FUNPOW f n s)
                  then SOME (FUNPOW f (LEAST n. ¬G (FUNPOW f n s)) s)
                  else NONE`

which this module ports with `holOLeast` (the reviewed `LEAST` rendering) in
place of `LEAST` and `(f^[n])` in place of `FUNPOW`.  The three theorems below
are HOL's `OWHILE_THM`, `OWHILE_EQ_NONE` and `OWHILE_IND` verbatim.
-/

namespace Flapjack

/-- HOL4 `OWHILE`: iterate `body` until the guard fails. -/
@[hol "HOL/src/num/theories/WhileScript.sml" "OWHILE_def"]
noncomputable def holOWHILE {σ : Type} (guard : σ → Bool) (body : σ → σ) (s : σ) :
    Option σ :=
  (holOLeast (fun n => guard ((body^[n]) s) = false)).map fun n => (body^[n]) s

/-- Original `OWHILE_THM`: one step of the loop. -/
@[hol "HOL/src/num/theories/WhileScript.sml" "OWHILE_THM"]
theorem holOWHILE_thm {σ : Type} (guard : σ → Bool) (body : σ → σ) (s : σ) :
    holOWHILE guard body s =
      if guard s then holOWHILE guard body (body s) else some s := by
  by_cases hg : guard s = true
  · have hp0 : ¬ (guard s = false) := by simp [hg]
    by_cases hq : ∃ k, guard ((body^[k]) (body s)) = false
    · have hqspec : guard ((body^[Nat.find hq]) (body s)) = false := Nat.find_spec hq
      have hqmin : ∀ m, m < Nat.find hq → ¬ (guard ((body^[m]) (body s)) = false) :=
        fun m hm => Nat.find_min hq hm
      have hpj : guard ((body^[Nat.find hq + 1]) s) = false := by
        rw [Function.iterate_succ_apply]
        exact hqspec
      have hpmin : ∀ m, m < Nat.find hq + 1 → ¬ (guard ((body^[m]) s) = false) := by
        intro m hm
        match m with
        | 0 => exact hp0
        | k + 1 =>
          refine fun hc => hqmin k (Nat.lt_of_succ_lt_succ hm) ?_
          rw [Function.iterate_succ_apply] at hc
          exact hc
      have hsome : holOLeast (fun n => guard ((body^[n]) s) = false) = some (Nat.find hq + 1) :=
        (holOLeast_eq_some _ _).mpr ⟨hpj, hpmin⟩
      have hlhs : holOWHILE guard body s = some ((body^[Nat.find hq + 1]) s) := by
        unfold holOWHILE
        rw [hsome]
        simp
      have hrhs : holOWHILE guard body (body s) = some ((body^[Nat.find hq]) (body s)) := by
        unfold holOWHILE
        rw [(holOLeast_eq_some _ _).mpr ⟨hqspec, hqmin⟩]
        simp
      rw [hlhs, hrhs, hg]
      simp only [ite_true]
      rw [Function.iterate_succ_apply]
    · have hpnone : ¬ ∃ n, guard ((body^[n]) s) = false := by
        rintro ⟨n, hn⟩
        match n with
        | 0 => exact hp0 hn
        | k + 1 =>
          refine hq ⟨k, ?_⟩
          rw [Function.iterate_succ_apply] at hn
          exact hn
      have hnone : holOLeast (fun n => guard ((body^[n]) s) = false) = none :=
        (holOLeast_eq_none _).mpr (fun n hn => hpnone ⟨n, hn⟩)
      have hqnone : holOLeast (fun n => guard ((body^[n]) (body s)) = false) = none :=
        (holOLeast_eq_none _).mpr (fun n hn => hq ⟨n, hn⟩)
      have hlhs : holOWHILE guard body s = none := by
        unfold holOWHILE
        rw [hnone]
        simp
      have hrhs : holOWHILE guard body (body s) = none := by
        unfold holOWHILE
        rw [hqnone]
        simp
      rw [hlhs, hrhs, hg]
      simp
  · have hf : guard s = false := by
      cases hs : guard s with
      | false => rfl
      | true => exact absurd hs hg
    have hzero : holOLeast (fun n => guard ((body^[n]) s) = false) = some 0 :=
      (holOLeast_eq_some _ _).mpr
        ⟨by simpa using hf, by
          intro m hm
          exact absurd hm (Nat.not_lt_zero m)⟩
    have hlhs : holOWHILE guard body s = some s := by
      unfold holOWHILE
      rw [hzero]
      simp
    rw [hlhs, hf]
    simp

/-- Original `OWHILE_EQ_NONE`: the loop never stops exactly when the guard
    holds at every iterate. -/
@[hol "HOL/src/num/theories/WhileScript.sml" "OWHILE_EQ_NONE"]
theorem holOWHILE_eq_none {σ : Type} (guard : σ → Bool) (body : σ → σ) (s : σ) :
    holOWHILE guard body s = none ↔ ∀ n, guard ((body^[n]) s) = true := by
  unfold holOWHILE
  rw [Option.map_eq_none_iff, holOLeast_eq_none]
  constructor
  · intro h n
    cases hg : guard ((body^[n]) s) with
    | false => exact absurd hg (h n)
    | true => rfl
  · intro h n hn
    rw [h n] at hn
    exact absurd hn (by simp)

/-- Original `OWHILE_IND`: an invariant is preserved by the whole loop. -/
@[hol "HOL/src/num/theories/WhileScript.sml" "OWHILE_IND"]
theorem holOWHILE_ind {σ : Type} (P : σ → σ → Prop) (guard : σ → Bool) (body : σ → σ)
    (prem : (∀ s, guard s = false → P s s) ∧
      (∀ s1 s2, guard s1 = true ∧ P (body s1) s2 → P s1 s2))
    (s1 s2 : σ) (h : holOWHILE guard body s1 = some s2) : P s1 s2 := by
  obtain ⟨base, step⟩ := prem
  unfold holOWHILE at h
  cases hl : holOLeast (fun n => guard ((body^[n]) s1) = false) with
  | none =>
    rw [hl] at h
    simp at h
  | some k =>
    rw [hl] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨hpk, hpmin⟩ := (holOLeast_eq_some _ _).mp hl
    have main : ∀ k, ∀ t, guard ((body^[k]) t) = false →
        (∀ m, m < k → ¬ (guard ((body^[m]) t) = false)) → P t ((body^[k]) t) := by
      intro k
      induction k with
      | zero =>
        intro t hk _
        simpa using base t hk
      | succ k ih =>
        intro t hk hmin
        have htrue : guard t = true := by
          cases hg : guard t with
          | false => exact absurd (by simpa using hg) (hmin 0 (Nat.succ_pos k))
          | true => rfl
        have hk' : guard ((body^[k]) (body t)) = false := by
          rw [Function.iterate_succ_apply] at hk
          exact hk
        have hmin' : ∀ m, m < k → ¬ (guard ((body^[m]) (body t)) = false) := by
          intro m hm hc
          refine hmin (m + 1) (Nat.succ_lt_succ hm) ?_
          rw [Function.iterate_succ_apply]
          exact hc
        exact step t _ ⟨htrue, ih (body t) hk' hmin'⟩
    exact main k s1 hpk hpmin

end Flapjack
