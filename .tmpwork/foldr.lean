import Flapjack

namespace Flapjack

theorem foldrTransitiveProperty {α β : Type} [Nonempty α]
    (P : List α → β → Bool) (ls : List α) (f : α → β → β) (a : β)
    (h : P [] a = true ∧ ∀ n b, n < ls.length ∧ P (ls.drop (n + 1)) b = true →
      P (ls.drop n) (f (holEl n ls) b) = true) :
    P ls (ls.foldr f a) = true := by
  induction ls generalizing a with
  | nil => exact h.1
  | cons x xs ih =>
    obtain ⟨hbase, hstep⟩ := h
    have ihx : P xs (xs.foldr f a) = true := by
      refine ih a ⟨hbase, ?_⟩
      intro n b hn
      have hnext := hstep (n + 1) b ⟨by simpa using hn.1, by simpa using hn.2⟩
      simpa [holEl_cons_succ] using hnext
    have hlast := hstep 0 (xs.foldr f a) ⟨by simp, ihx⟩
    simpa [holEl, holHd] using hlast

end Flapjack
