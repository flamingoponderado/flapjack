import Flapjack.Misc.BasicFacts

@[expose] public section

namespace Flapjack

theorem lupdateInsertCommute {α : Type} (ws : List α) (pos1 pos2 : Nat) (a : List α) (w : α)
    (h : pos2 < pos1 ∧ pos1 + ws.length ≤ a.length) :
    insertAtI ws pos1 (a.set pos2 w) = (insertAtI ws pos1 a).set pos2 w := by
  induction ws generalizing pos1 with
  | nil => simp [insertAtI]
  | cons x xs ih =>
    have hlen : pos1 + xs.length < a.length := by
      simp only [List.length_cons] at h
      omega
    have hlen' : pos1 + xs.length < (a.set pos2 w).length := by
      rw [List.length_set]
      omega
    rw [insertAtICons pos1 (a.set pos2 w) x xs hlen']
    rw [insertAtICons pos1 a x xs hlen]
    rw [ih (pos1 + 1) (by
      constructor
      · omega
      · simp only [List.length_cons] at h
        omega)]
    rw [List.set_comm]
    omega

theorem injMapEq2 {α β : Type} (f : α → β) (l1 l2 : List α)
    (hinj : ∀ x y, x ∈ l1 → y ∈ l2 → f x = f y → x = y)
    (heq : l1.map f = l2.map f) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons _ _ => simp at heq
  | cons a as ih =>
    cases l2 with
    | nil => simp at heq
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at heq
      obtain ⟨hab, htail⟩ := heq
      have hb : a = b := hinj a b (by simp) (by simp) hab
      subst hb
      have hinj' : ∀ x y, x ∈ as → y ∈ bs → f x = f y → x = y := by
        intro x y hx hy hf
        exact hinj x y (by simp [hx]) (by simp [hy]) hf
      rw [ih bs hinj' htail]

theorem foldrCons5tup {α β γ δ ε ζ : Type} (f : α → β → γ → δ → ε → ζ)
    (ls : List (α × β × γ × δ × ε)) (a : List ζ) :
    ls.foldr (fun p w => f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :: w) a =
      (ls.map (fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) ++ a := by
  induction ls with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨c, d, x, y, z⟩ := p
    simp only [List.foldr_cons, List.map_cons, List.cons_append]
    rw [ih]

end Flapjack
