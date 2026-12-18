module

public import Flapjack.Compiler.Backend.FlatLang.GeneratedSize

@[expose] public section

/-!
# Size facts about flatLang expression lists

Counterparts of `cakeml/compiler/backend/flatLangScript.sml`'s `exp6_size`,
`exp1_size`, `exp3_size`, `exp6_size_APPEND`, `exp6_size_REVERSE`,
`exp_size_MAP` and `exp_size_MEM`: the generated auxiliary sizes are list
lengths plus the summed element sizes, so they add over append and reverse,
and every member is strictly smaller than the list size. HOL's `SUM` is
`List.sum`.
-/

namespace Flapjack.Compiler.Backend.FlatLang

/-- Original `exp6_size`: the expression-list size is the length plus the
summed element sizes. -/
@[hol "cakeml/compiler/backend/flatLangScript.sml" "exp6_size"]
theorem exp6SizeHOL_eq (xs : List Exp) :
    exp6SizeHOL xs = xs.length + (xs.map expSizeHOL).sum := by
  induction xs with
  | nil => simp [exp6SizeHOL]
  | cons x xs ih =>
    simp only [exp6SizeHOL, List.length_cons, List.map_cons, List.sum_cons]
    rw [ih]
    omega

/-- Original `exp1_size`: the letrec-binding-list size is the length plus the
summed pair sizes. -/
@[hol "cakeml/compiler/backend/flatLangScript.sml" "exp1_size"]
theorem exp1SizeHOL_eq (xs : List (AstHOL.VarN × AstHOL.VarN × Exp)) :
    exp1SizeHOL xs = xs.length + (xs.map exp2SizeHOL).sum := by
  induction xs with
  | nil => simp [exp1SizeHOL]
  | cons x xs ih =>
    simp only [exp1SizeHOL, List.length_cons, List.map_cons, List.sum_cons]
    rw [ih]
    omega

/-- Original `exp3_size`: the branch-list size is the length plus the summed
branch-pair sizes. -/
@[hol "cakeml/compiler/backend/flatLangScript.sml" "exp3_size"]
theorem exp3SizeHOL_eq (xs : List (Pat × Exp)) :
    exp3SizeHOL xs = xs.length + (xs.map exp5SizeHOL).sum := by
  induction xs with
  | nil => simp [exp3SizeHOL]
  | cons x xs ih =>
    simp only [exp3SizeHOL, List.length_cons, List.map_cons, List.sum_cons]
    rw [ih]
    omega

/-- Original `exp6_size_APPEND`: the expression-list size adds over append. -/
@[hol "cakeml/compiler/backend/flatLangScript.sml" "exp6_size_APPEND"]
theorem exp6SizeHOL_append (e e2 : List Exp) :
    exp6SizeHOL (e ++ e2) = exp6SizeHOL e + exp6SizeHOL e2 := by
  induction e with
  | nil => simp [exp6SizeHOL]
  | cons x xs ih =>
    simp only [List.cons_append, exp6SizeHOL]
    rw [ih]
    omega

/-- Original `exp6_size_REVERSE`: reversing an expression list keeps its
size. -/
@[hol "cakeml/compiler/backend/flatLangScript.sml" "exp6_size_REVERSE"]
theorem exp6SizeHOL_reverse (es : List Exp) :
    exp6SizeHOL es.reverse = exp6SizeHOL es := by
  induction es with
  | nil => simp [exp6SizeHOL]
  | cons x xs ih =>
    rw [List.reverse_cons, exp6SizeHOL_append, ih]
    simp only [exp6SizeHOL]
    omega

/-- Original `exp_size_MAP`: the expression size of a branch list's bodies is
smaller than the whole branch-list size, and the same for letrec bindings. -/
@[hol "cakeml/compiler/backend/flatLangScript.sml" "exp_size_MAP"]
theorem expSizeHOL_map_lt :
    (∀ xs : List (Pat × Exp),
        exp6SizeHOL (xs.map Prod.snd) < exp3SizeHOL xs + 1) ∧
      (∀ xs : List (AstHOL.VarN × AstHOL.VarN × Exp),
        exp6SizeHOL (xs.map fun p => p.2.2) < exp1SizeHOL xs + 1) := by
  constructor
  · intro xs
    induction xs with
    | nil => simp [exp6SizeHOL, exp3SizeHOL]
    | cons p rest ih =>
      obtain ⟨pat, body⟩ := p
      simp only [List.map_cons, exp6SizeHOL, exp3SizeHOL, exp5SizeHOL]
      omega
  · intro xs
    induction xs with
    | nil => simp [exp6SizeHOL, exp1SizeHOL]
    | cons p rest ih =>
      obtain ⟨name, arg, body⟩ := p
      simp only [List.map_cons, exp6SizeHOL, exp1SizeHOL, exp2SizeHOL, exp4SizeHOL]
      omega

/-- Original `exp_size_MEM`: every member's size is strictly smaller than its
list's auxiliary size. -/
@[hol "cakeml/compiler/backend/flatLangScript.sml" "exp_size_MEM"]
theorem expSizeHOL_mem :
    (∀ (xs : List Exp) (x : Exp), x ∈ xs → expSizeHOL x < exp6SizeHOL xs) ∧
      (∀ (xs : List (AstHOL.VarN × AstHOL.VarN × Exp))
        (x : AstHOL.VarN × AstHOL.VarN × Exp),
        x ∈ xs → expSizeHOL x.2.2 < exp1SizeHOL xs) ∧
      (∀ (xs : List (Pat × Exp)) (x : Pat × Exp),
        x ∈ xs → expSizeHOL x.2 < exp3SizeHOL xs) := by
  constructor
  · intro xs
    induction xs with
    | nil =>
      intro x hx
      simp at hx
    | cons h t ih =>
      intro x hx
      simp only [exp6SizeHOL, List.mem_cons] at hx ⊢
      rcases hx with rfl | hx
      · omega
      · have := ih x hx
        omega
  · constructor
    · intro xs
      induction xs with
      | nil =>
        intro x hx
        simp at hx
      | cons h t ih =>
        intro x hx
        obtain ⟨n1, n2, e⟩ := h
        obtain ⟨x1, x2, xe⟩ := x
        simp only [exp1SizeHOL, exp2SizeHOL, exp4SizeHOL, List.mem_cons, Prod.mk.injEq]
          at hx ⊢
        rcases hx with ⟨rfl, rfl, rfl⟩ | hx
        · omega
        · have := ih (x1, x2, xe) hx
          change expSizeHOL xe < exp1SizeHOL t at this
          omega
    · intro xs
      induction xs with
      | nil =>
        intro x hx
        simp at hx
      | cons h t ih =>
        intro x hx
        obtain ⟨pat, body⟩ := h
        obtain ⟨xp, xb⟩ := x
        simp only [exp3SizeHOL, exp5SizeHOL, List.mem_cons, Prod.mk.injEq] at hx ⊢
        rcases hx with ⟨rfl, rfl⟩ | hx
        · omega
        · have := ih (xp, xb) hx
          change expSizeHOL xb < exp3SizeHOL t at this
          omega

end Flapjack.Compiler.Backend.FlatLang
