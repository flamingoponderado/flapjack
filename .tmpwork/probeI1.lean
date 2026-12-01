import Flapjack.Misc.FindIndex
import Flapjack.Misc.FindIndex.ShiftZero
import Flapjack.Misc.ListEl

@[expose] public section

namespace Flapjack.Misc

theorem alookupFindIndexSome {α β : Type} [DecidableEq β] [Nonempty α] [Nonempty β]
    (env : List (β × α)) (k : β) (v : α) (h : List.lookup k env = some v) :
    ∃ i, findIndex k (env.map Prod.fst) 0 = some i ∧ i < env.length ∧ v = (holEl i env).2 := by
  induction env with
  | nil => simp at h
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.lookup_cons] at h
    cases hbeq : (k == a) with
    | true =>
      have hka : k = a := by simpa [beq_iff_eq] using hbeq
      simp only [hbeq, Option.some.injEq] at h
      subst hka
      subst h
      exact ⟨0, by simp [Flapjack.Misc.findIndex.eq_def], by simp, rfl⟩
    | false =>
      simp only [hbeq] at h
      obtain ⟨i, hi, hlt, hv⟩ := ih h
      have hshift := findIndexShiftZero (List.map Prod.fst rest) k 1
      refine ⟨i + 1, ?_, ?_, ?_⟩
      · rw [List.map_cons]
        simp only [Flapjack.Misc.findIndex]
        rw [if_neg]
        · rw [hshift, hi]
          rfl
        · intro heq
          exact absurd heq.symm (by simpa [beq_iff_eq] using hbeq)
      · simp only [List.length_cons]
        omega
      · exact hv

end Flapjack.Misc
