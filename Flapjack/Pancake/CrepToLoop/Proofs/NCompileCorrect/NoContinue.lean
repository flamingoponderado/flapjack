module

public import Flapjack.Pancake.CrepToLoop.Proofs.NcompileCorrect

@[expose] public section

/-!
# A program without `continue` never ends in `Continue`

Flapjack-only (no HOL declaration). `crepNoContinue` is the guard of the rotated
`While` of `compileHOLExact`; this is its semantic content.
-/

namespace Flapjack

open Pancake.CrepToLoop.Proofs.NCompileCorrect

theorem crepShMemOp_ne_continue {width : Nat} [NeZero width] {σ : Type}
    (op : WordMemOp) (name : Nat) (addr : BitVec width) (s : CrepSemHOLState width σ)
    {inst : DecidablePred s.shMemaddrs} (n : Nat) :
    (@crepShMemOpExactHOL _ _ _ op name addr s inst).1 ≠ some (.continue n) := by
  unfold crepShMemOpExactHOL
  cases op <;> dsimp only <;>
    first
      | (unfold crepShMemLoadExactHOL; repeat' split) <;> simp
      | (unfold crepShMemStoreExactHOL; repeat' split) <;> simp

theorem crepNoContinue_sound {width : Nat} [NeZero width] {σ : Type} :
    ∀ (c : CrepProgHOL width) (s : CrepSemHOLState width σ), crepNoContinue c = true →
      ∀ n, (evalCrepSemHOLProgExact s c).1 ≠ some (.continue n) := by
  intro c s
  apply evalCrepSemHOLProgExact_induct
    (P := fun x => crepNoContinue x.1 = true →
      ∀ n, (evalCrepSemHOLProgExact x.2 x.1).1 ≠ some (.continue n))
  all_goals try simp only [crepExactEvalExpClassical_eq] at *
  -- skip
  · intros
    rw [evalCrepSemHOLProgExact_eq_evaluate_def]; dsimp only
    repeat' split
    all_goals simp
  -- dec
  · intro v e prog s ih hn n
    rw [evalCrepSemHOLProgExact_eq_evaluate_def]; dsimp only
    split
    · rename_i val hval
      have := ih val hval (by simpa [crepNoContinue] using hn) n
      exact this
    · simp
  -- primitive, assign, store, store32, storeByte, storeGlob
  · intros
    rw [evalCrepSemHOLProgExact_eq_evaluate_def]; dsimp only
    repeat' split
    all_goals simp
  · intros
    rw [evalCrepSemHOLProgExact_eq_evaluate_def]; dsimp only
    repeat' split
    all_goals simp
  · intros
    rw [evalCrepSemHOLProgExact_eq_evaluate_def]; dsimp only
    repeat' split
    all_goals simp
  · intros
    rw [evalCrepSemHOLProgExact_eq_evaluate_def]; dsimp only
    repeat' split
    all_goals simp
  · intros
    rw [evalCrepSemHOLProgExact_eq_evaluate_def]; dsimp only
    repeat' split
    all_goals simp
  · intros
    rw [evalCrepSemHOLProgExact_eq_evaluate_def]; dsimp only
    repeat' split
    all_goals simp
  -- shMem
  · intros
    rw [evalCrepSemHOLProgExact_eq_evaluate_def]; dsimp only
    repeat' split
    all_goals try simp
    all_goals exact crepShMemOp_ne_continue _ _ _ _ _
  -- seq
  · intro c1 c2 s ih2 ih1 hn n
    simp only [crepNoContinue, Bool.and_eq_true] at hn
    rw [evalCrepSemHOLProgExact_eq_evaluate_def]; dsimp only
    rcases h1 : evalCrepSemHOLProgExact s c1 with ⟨res, s1⟩
    dsimp only
    split
    · rename_i hr
      exact ih2 res s1 h1.symm hr hn.2 n
    · have := ih1 hn.1 n
      rw [h1] at this
      exact this
  -- ite
  · intro e c1 c2 s ih hn n
    simp only [crepNoContinue, Bool.and_eq_true] at hn
    rw [evalCrepSemHOLProgExact_eq_evaluate_def]; dsimp only
    split
    · rename_i w hw
      exact ih _ w hw rfl (by split <;> simp [hn.1, hn.2]) n
    · simp
  -- break
  · intros
    rw [evalCrepSemHOLProgExact_eq_evaluate_def]; dsimp only
    repeat' split
    all_goals simp
  -- continue
  · intro n s hn
    simp [crepNoContinue] at hn
  -- while
  · intro e c s ih1 ih2 ih3 hn n
    have hn' : crepNoContinue c = true := by simpa [crepNoContinue] using hn
    rw [evalCrepSemHOLProgExact_eq_evaluate_def]; dsimp only
    split
    · rename_i w hw
      split
      · rename_i hw0
        split
        · simp
        · rename_i hck
          have hb := ih3 _ w hw rfl hw0 hck hn'
          rcases hbody : evalCrepSemHOLProgExact (decClockCrepSemHOL s) c with ⟨res, s1⟩
          rw [hbody] at hb
          dsimp only at hb ⊢
          split
          · exact absurd rfl (hb 0)
          · exact ih2 _ w none s1 hw rfl hw0 hck hbody.symm rfl hn n
          · simp
          · rcases res with _ | r
            · simp [exitLoopCrepResult]
            · cases r <;> simp_all [exitLoopCrepResult]
      · simp
    · simp
  -- return, raise, tick
  · intros
    rw [evalCrepSemHOLProgExact_eq_evaluate_def]; dsimp only
    repeat' split
    all_goals simp
  · intros
    rw [evalCrepSemHOLProgExact_eq_evaluate_def]; dsimp only
    repeat' split
    all_goals simp
  · intros
    rw [evalCrepSemHOLProgExact_eq_evaluate_def]; dsimp only
    repeat' split
    all_goals simp
  -- call
  · intro caltyp fname argexps s ihh ihb hn n
    have hfun : crepExactEvalExpClassical s = evalCrepSemHOLExp s :=
      funext (crepExactEvalExpClassical_eq s)
    rw [evalCrepSemHOLProgExact_eq_evaluate_def]; dsimp only
    repeat' split
    all_goals try simp
    · rename_i heq _; cases heq
    · rename_i hx _ _ _; exact fun h => hx n h
    · rename_i heq heid
      cases heq
      exact ihh _ (_, _) _ _ _ _ _ _ _ _ _ _ _ _ _ (by rw [hfun]; assumption)
        (by rw [← lookupCodeFinite_eq_HOLFinite]; assumption) rfl
        (by intro hh; exact absurd hh (by assumption)) (by assumption)
        (Eq.symm (by assumption)) rfl rfl rfl rfl rfl rfl rfl heid
        (by simpa [crepNoContinue] using hn) n
    · rename_i hx _ _ _; exact fun h => hx n h
  -- extCall
  · intros
    rw [evalCrepSemHOLProgExact_eq_evaluate_def]; dsimp only
    repeat' split
    all_goals simp

end Flapjack
