module

public import Flapjack.Basis.Pure.MlString.Split

@[expose] public section

/-!
# HOL `TOKENS_APPEND`, `TOKENS_START` and `TOKENS_END`

Counterparts for `TOKENS_APPEND` (`HOL/src/string/stringScript.sml`) and
`TOKENS_START`, `TOKENS_END`, `TOKENS_LENGTH_END`, `TOKENS_LENGTH_START`
(`cakeml/misc/miscScript.sml`), over `tokensHOL` on HOL's `string` carrier
`List HolChar`.  HOL's `STRCAT l1 (STRING x l2)` is `l1 ++ x :: l2` and the
boolean test `\x. x = a` is the `==` comparison on `HolChar` (`BitVec 8`).
-/

namespace Flapjack.Basis.Pure.MlString

/-- `SPLITP` returns the input untouched exactly when no element satisfies `P`. -/
theorem splitP_eq_self_iff {α : Type} (P : α → Bool) (l : List α) :
    splitP P l = (l, []) ↔ l.any P = false := by
  induction l with
  | nil => simp [splitP]
  | cons h t ih =>
    by_cases hp : P h = true
    · simp [splitP, hp, List.any_cons]
    · have hpf : P h = false := by simpa using hp
      rw [splitP, ite_eq_right hp, List.any_cons, hpf, Bool.false_or, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        have hpair : splitP P t = (t, []) := by
          rw [Prod.mk.injEq]
          exact ⟨by simpa using h1, h2⟩
        exact ih.mp hpair
      · intro hany
        have hpair : splitP P t = (t, []) := ih.mpr hany
        rw [hpair]
        exact ⟨rfl, rfl⟩

/-- Helper for `TOKENS_APPEND`: a separator `x` splits the token list at its
    position, so appending across it concatenates the two token lists.  The HOL
    proof is 12 lines; this rendering is still about 7x that, so it is not
    tagged as a faithful port yet (deferred pending a `SPLITP_APPEND`-style
    functional-induction proof within about 2x). -/
theorem tokensHOL_append (P : HolChar → Bool) (l1 : List HolChar) (x : HolChar)
    (l2 : List HolChar) (hx : P x = true) :
    tokensHOL P (l1 ++ x :: l2) = tokensHOL P l1 ++ tokensHOL P l2 := by
  have hxsplit : splitP P (x :: l2) = ([], x :: l2) := by
    simp only [splitP, ite_eq_left hx]
  have key : ∀ n, ∀ l1 : List HolChar, l1.length = n →
      tokensHOL P (l1 ++ x :: l2) = tokensHOL P l1 ++ tokensHOL P l2 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro l1 hlen
      cases l1 with
      | nil =>
        rw [List.nil_append, tokensHOL_split_nil P x l2 (x :: l2) hxsplit, tokensHOL_nil]
        simp
      | cons h t =>
        have hlt : t.length < n := by
          rw [← hlen]
          simp
        have ih_t := ih t.length hlt t rfl
        rcases hp : splitP P (h :: t) with ⟨a, r⟩
        cases a with
        | nil =>
          have hph : P h = true := by
            cases hpq : P h with
            | true => rfl
            | false =>
              have hne : ¬(P h = true) := by
                rw [hpq]
                simp
              rw [splitP, ite_eq_right hne, Prod.mk.injEq] at hp
              exact (List.cons_ne_nil h _ hp.1).elim
          have hr : r = h :: t := splitP_nil_fst P (h :: t) r hp
          have hsp2 : splitP P (h :: (t ++ x :: l2)) = ([], h :: (t ++ x :: l2)) := by
            simp only [splitP, ite_eq_left hph]
          change tokensHOL P (h :: (t ++ x :: l2)) = tokensHOL P (h :: t) ++ tokensHOL P l2
          rw [tokensHOL_split_nil P h (t ++ x :: l2) _ hsp2,
            tokensHOL_split_nil P h t r hp]
          have htail : r.tail = t := by
            rw [hr]
            rfl
          rw [htail]
          exact ih_t
        | cons a as =>
          cases r with
          | nil =>
            have hcons : a :: as = h :: t :=
              ((splitP_snd_nil_iff P (h :: t) (a :: as)).mp hp).1
            have hany : (h :: t).any P = false :=
              (splitP_eq_self_iff P (h :: t)).mp (by rw [hp, hcons])
            have hsp2 : splitP P (h :: (t ++ x :: l2)) = (h :: t, x :: l2) := by
              rw [← List.cons_append, splitP_append]
              simp only [hany, hxsplit]
              simp
            change tokensHOL P (h :: (t ++ x :: l2)) = tokensHOL P (h :: t) ++ tokensHOL P l2
            rw [tokensHOL_split_cons P h (t ++ x :: l2) h t (x :: l2) hsp2,
              tokensHOL_split_cons P h t a as [] hp, tokensHOL_nil,
              List.cons_append, tokensHOL_split_nil P x l2 (x :: l2) hxsplit]
            rw [hcons]
            simp
          | cons b bs =>
            have hjoin : h :: t = (a :: as) ++ (b :: bs) :=
              splitP_join P (h :: t) (a :: as) (b :: bs) hp
            have hany : (h :: t).any P = true := by
              cases hq : (h :: t).any P with
              | true => rfl
              | false =>
                rw [(splitP_eq_self_iff P (h :: t)).mpr hq, Prod.mk.injEq] at hp
                exact (List.cons_ne_nil b bs hp.2.symm).elim
            have hrlen : (b :: bs).length < (h :: t).length := by
              rw [hjoin]
              simp only [List.length_append, List.length_cons]
              omega
            have hsp2 : splitP P (h :: (t ++ x :: l2)) = (a :: as, b :: bs ++ x :: l2) := by
              rw [← List.cons_append, splitP_append]
              simp only [hany, ite_eq_left, hp]
            change tokensHOL P (h :: (t ++ x :: l2)) = tokensHOL P (h :: t) ++ tokensHOL P l2
            rw [tokensHOL_split_cons P h (t ++ x :: l2) a as (b :: bs ++ x :: l2) hsp2,
              tokensHOL_split_cons P h t a as (b :: bs) hp, List.cons_append]
            have hrlt : (b :: bs).length < n := by
              rw [← hlen]
              exact hrlen
            exact congrArg (List.cons (a :: as))
              (ih (b :: bs).length hrlt (b :: bs) rfl)
  exact key l1.length l1 rfl

/-- Original `TOKENS_START`: a leading separator is skipped. -/
@[hol "cakeml/misc/miscScript.sml" "TOKENS_START"]
theorem tokensHOL_start (l : List HolChar) (a : HolChar) :
    tokensHOL (fun c => c == a) (a :: l) = tokensHOL (fun c => c == a) l := by
  have hsp : splitP (fun c => c == a) (a :: l) = ([], a :: l) := by
    rw [splitP, ite_eq_left (by simp)]
  rw [tokensHOL_split_nil (fun c => c == a) a l (a :: l) hsp]
  simp

/-- Original `TOKENS_END`: a trailing separator does not add a token. -/
@[hol "cakeml/misc/miscScript.sml" "TOKENS_END"]
theorem tokensHOL_end (l : List HolChar) (a : HolChar) :
    tokensHOL (fun c => c == a) (l ++ [a]) = tokensHOL (fun c => c == a) l := by
  have hx : (fun c => c == a) a = true := by simp
  rw [tokensHOL_append (fun c => c == a) l a [] hx, tokensHOL_nil]
  simp

/-- Original `TOKENS_LENGTH_END`: the token count ignores a trailing separator. -/
@[hol "cakeml/misc/miscScript.sml" "TOKENS_LENGTH_END"]
theorem tokensHOL_length_end (l : List HolChar) (a : HolChar) :
    (tokensHOL (fun c => c == a) (l ++ [a])).length
      = (tokensHOL (fun c => c == a) l).length := by
  rw [tokensHOL_end]

/-- Original `TOKENS_LENGTH_START`: the token count ignores a leading separator. -/
@[hol "cakeml/misc/miscScript.sml" "TOKENS_LENGTH_START"]
theorem tokensHOL_length_start (l : List HolChar) (a : HolChar) :
    (tokensHOL (fun c => c == a) (a :: l)).length
      = (tokensHOL (fun c => c == a) l).length := by
  rw [tokensHOL_start]

/-- Every element of the first `SPLITP` component fails the predicate
    (Flapjack infrastructure for `EVERY_TOKENS`). -/
theorem splitP_fst_not {α : Type} (P : α → Bool) :
    ∀ l : List α, ∀ c ∈ (splitP P l).1, P c = false := by
  intro l
  induction l with
  | nil =>
    intro c hc
    simp [splitP] at hc
  | cons h t ih =>
    intro c hc
    by_cases hp : P h = true
    · rw [splitP, ite_eq_left hp] at hc
      simp at hc
    · have hpf : P h = false := by simpa using hp
      rw [splitP, ite_eq_right hp] at hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hpf
      · exact ih c hc

/-- Original `EVERY_TOKENS`: every character of every token fails the separator
    predicate. HOL's nested `EVERY` is `∀ c ∈ token` inside `∀ token ∈ tokens`. -/
@[hol "cakeml/misc/miscScript.sml" "EVERY_TOKENS"]
theorem tokensHOL_every (P : HolChar → Bool) (ls : List HolChar) :
    ∀ l ∈ tokensHOL P ls, ∀ c ∈ l, P c = false := by
  induction ls using tokensHOL.induct P with
  | case1 =>
    intro l hl
    simp [tokensHOL] at hl
  | case2 h t r hsplit ih =>
    intro l hl
    rw [tokensHOL_split_nil P h t r hsplit] at hl
    exact ih l hl
  | case3 h t a as r hsplit ih =>
    intro l hl
    rw [tokensHOL_split_cons P h t a as r hsplit] at hl
    rcases List.mem_cons.mp hl with rfl | hl
    · have hnot := splitP_fst_not P (h :: t)
      rw [hsplit] at hnot
      exact hnot
    · exact ih l hl

/-- Original `TOKENS_unchanged`: a list with no separator is one token. -/
@[hol "cakeml/misc/miscScript.sml" "TOKENS_unchanged"]
theorem tokensHOL_unchanged (P : HolChar → Bool) (ls : List HolChar)
    (h : ∀ c ∈ ls, P c = false) :
    tokensHOL P ls = if ls = [] then [] else [ls] := by
  cases ls with
  | nil => simp [tokensHOL]
  | cons hd tl =>
    have hany : (hd :: tl).any P = false := by
      cases hv : (hd :: tl).any P with
      | false => rfl
      | true =>
        rw [List.any_eq_true] at hv
        obtain ⟨x, hx, hpx⟩ := hv
        rw [h x hx] at hpx
        simp at hpx
    have hsplit : splitP P (hd :: tl) = (hd :: tl, []) :=
      (splitP_eq_self_iff P (hd :: tl)).mpr hany
    rw [tokensHOL_split_cons P hd tl hd tl [] hsplit, tokensHOL_nil]
    simp

/-- Original `TOKENS_FLAT_MAP_SNOC`: appending the separator to each token of a
    list without it and flattening recovers the token list. -/
@[hol "cakeml/misc/miscScript.sml" "TOKENS_FLAT_MAP_SNOC"]
theorem tokensHOL_flat_map_snoc (x : HolChar) (ls : List (List HolChar))
    (h : (∀ l ∈ ls, ∀ c ∈ l, x ≠ c) ∧ (∀ l ∈ ls, l ≠ [])) :
    tokensHOL (fun c => x == c) (List.flatten (ls.map (fun l => l ++ [x]))) = ls := by
  obtain ⟨hnx, hnn⟩ := h
  induction ls with
  | nil => simp [tokensHOL]
  | cons hd tl ih =>
    have hhd : hd ≠ [] := hnn hd (by simp)
    have hx : (fun c => x == c) x = true := by simp
    have hmem : ∀ c ∈ hd, (fun c => x == c) c = false := by
      intro c hc
      have hne := hnx hd (by simp) c hc
      simp [hne]
    have hsplit : tokensHOL (fun c => x == c) hd = [hd] := by
      rw [tokensHOL_unchanged _ hd hmem]
      simp [hhd]
    have ih' : tokensHOL (fun c => x == c)
        (List.flatten (List.map (fun l => l ++ [x]) tl)) = tl :=
      ih (fun l hl => hnx l (by simp [hl])) (fun l hl => hnn l (by simp [hl]))
    simp only [List.map_cons, List.flatten_cons]
    rw [show hd ++ [x] ++ (List.map (fun l => l ++ [x]) tl).flatten
        = hd ++ x :: (List.map (fun l => l ++ [x]) tl).flatten by simp]
    rw [tokensHOL_append (fun c => x == c) hd x _ hx, hsplit, ih']
    simp

end Flapjack.Basis.Pure.MlString
