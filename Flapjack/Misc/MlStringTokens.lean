module

public import Flapjack.Basis.Pure.MlString.Split
public import Flapjack.Misc.List
public import Flapjack.Misc.ListEl

@[expose] public section

/-!
# HOL core `TOKENS_FRONT`

`HOL/src/string/stringScript.sml:374` states that dropping the last character of
a non-empty character list does not change its `TOKENS`, provided that last
character satisfies the separator predicate:

```
Theorem TOKENS_FRONT:
  ~NULL ls /\ P (LAST ls) ==> (TOKENS P (FRONT ls) = TOKENS P ls)
```

`TOKENS` is the tagged `tokensHOL` (`Basis/Pure/MlString/Split.lean`), `FRONT` is
the tagged `holFront` and `LAST` the tagged `holLast`. The HOL script runs
`Induct_on ls`, then a case split on `SPLITP`; the Lean proof instead reduces the
theorem to one Flapjack-only helper, `tokensHOL_append_last`: appending a
separator does not change `TOKENS`, because `TOKENS` drops separators and never
emits the empty run before one.
-/

namespace Flapjack.Basis.Pure.MlString

/-- A list with no `P` element splits into itself and an empty remainder. -/
private theorem splitP_any_false {P : HolChar → Bool} {t : List HolChar}
    (ht : t.any P = false) : splitP P t = (t, []) := by
  induction t with
  | nil => simp [splitP]
  | cons h tl ih =>
    rw [List.any_cons, Bool.or_eq_false_iff] at ht
    obtain ⟨hh, ht'⟩ := ht
    have hpf : P h = false := by simpa using hh
    rw [splitP]
    simp [hpf, ih ht']

/-- Appending a separator does not change `TOKENS`: the trailing separator is
    dropped exactly as a separator inside the list would be, and the empty run
    preceding it is never emitted. Flapjack-only helper for `TOKENS_FRONT`; HOL
    proves the consequence directly by induction with `SPLITP` case splits. -/
private theorem tokensHOL_append_last (P : HolChar → Bool) (c : HolChar)
    (hp : P c = true) :
    ∀ (l : List HolChar), tokensHOL P (l ++ [c]) = tokensHOL P l := by
  intro l
  refine Nat.strongRecOn (motive := fun n =>
      ∀ l : List HolChar, l.length = n →
        tokensHOL P (l ++ [c]) = tokensHOL P l) l.length ?_ l rfl
  intro n ih l hlen
  cases l with
  | nil =>
    have hspc : splitP P [c] = ([], [c]) := by simp [splitP, hp]
    rw [List.nil_append]
    rw [tokensHOL_split_nil P c [] [c] hspc]
    simp [tokensHOL_nil]
  | cons a t =>
    by_cases hpa : P a
    · have hsp1 : splitP P (a :: (t ++ [c])) = ([], a :: (t ++ [c])) := by
        simp [splitP, hpa]
      have hsp2 : splitP P (a :: t) = ([], a :: t) := by simp [splitP, hpa]
      rw [List.cons_append]
      rw [tokensHOL_split_nil P a (t ++ [c]) (a :: (t ++ [c])) hsp1]
      rw [tokensHOL_split_nil P a t (a :: t) hsp2]
      simp only [List.tail_cons]
      have hlt : t.length < n := by
        rw [← hlen, List.length_cons]
        omega
      exact ih t.length hlt t rfl
    · have hsp2 : splitP P (a :: t) = (a :: (splitP P t).1, (splitP P t).2) := by
        simp [splitP, hpa]
      rw [tokensHOL_split_cons P a t a (splitP P t).1 (splitP P t).2 hsp2]
      have hspc : splitP P [c] = ([], [c]) := by simp [splitP, hp]
      by_cases htany : t.any P = true
      · have hsplit : splitP P (t ++ [c]) =
            ((splitP P t).1, (splitP P t).2 ++ [c]) := by
          rw [splitP_append, hspc, htany]
          simp
        have hsp1 : splitP P (a :: (t ++ [c])) =
            (a :: (splitP P (t ++ [c])).1, (splitP P (t ++ [c])).2) := by
          simp [splitP, hpa]
        rw [List.cons_append]
        rw [tokensHOL_split_cons P a (t ++ [c]) a
          (splitP P (t ++ [c])).1 (splitP P (t ++ [c])).2 hsp1]
        rw [hsplit]
        have hlt : (splitP P t).2.length < n := by
          have hle : (splitP P t).2.length ≤ t.length := splitP_snd_length_le P t
          rw [← hlen, List.length_cons]
          omega
        exact congrArg (fun x => (a :: (splitP P t).1) :: x)
          (ih (splitP P t).2.length hlt (splitP P t).2 rfl)
      · have hf : t.any P = false := by simpa using htany
        have hsplit : splitP P (t ++ [c]) = (t, [c]) := by
          rw [splitP_append, hspc, hf]
          simp
        have htnil : splitP P t = (t, []) := splitP_any_false hf
        have hsp1 : splitP P (a :: (t ++ [c])) =
            (a :: (splitP P (t ++ [c])).1, (splitP P (t ++ [c])).2) := by
          simp [splitP, hpa]
        rw [List.cons_append]
        rw [tokensHOL_split_cons P a (t ++ [c]) a
          (splitP P (t ++ [c])).1 (splitP P (t ++ [c])).2 hsp1]
        rw [hsplit, htnil]
        have hc : tokensHOL P [c] = [] := by
          rw [tokensHOL_split_nil P c [] [c] hspc]
          simp [tokensHOL_nil]
        rw [hc, tokensHOL_nil]

/-- A non-empty list is its `FRONT` followed by its `LAST`. Flapjack-only
    decomposition used to reduce `TOKENS_FRONT` to `tokensHOL_append_last`. -/
private theorem holFront_append_last {α : Type} [Nonempty α] (ls : List α)
    (hne : ls ≠ []) : holFront ls ++ [holLast ls] = ls := by
  induction ls with
  | nil => simp at hne
  | cons x t ih =>
    cases t with
    | nil => simp [holFront, holLast]
    | cons y ys =>
      have hf : holFront (x :: y :: ys) = x :: holFront (y :: ys) := rfl
      have hl : holLast (x :: y :: ys) = holLast (y :: ys) := by simp [holLast]
      rw [hf, hl, List.cons_append]
      exact congrArg (fun z => x :: z) (ih (by simp))

/-- Original `TOKENS_FRONT`: dropping the last character of a non-empty
    character list does not change its tokens when that character is a
    separator. HOL's `NULL ls` is `ls = []`, so `~NULL ls` becomes `ls ≠ []`,
    and `P (LAST ls)` becomes `P (holLast ls) = true`; HOL's conjunct premise is
    kept as one hypothesis, in HOL's order `ls` then `P`. -/
@[hol "HOL/src/string/stringScript.sml" "TOKENS_FRONT"]
theorem tokensHOL_front (ls : List HolChar) (P : HolChar → Bool)
    (h : ls ≠ [] ∧ P (holLast ls) = true) :
    tokensHOL P (holFront ls) = tokensHOL P ls := by
  obtain ⟨hne, hp⟩ := h
  have h1 : tokensHOL P (holFront ls ++ [holLast ls]) = tokensHOL P (holFront ls) :=
    tokensHOL_append_last P (holLast ls) hp (holFront ls)
  rw [holFront_append_last ls hne] at h1
  exact h1.symm

end Flapjack.Basis.Pure.MlString
