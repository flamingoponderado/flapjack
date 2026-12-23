module

public import Flapjack.Misc.List.Size

@[expose] public section

namespace Flapjack

/-!
The `butlast` fragment of `cakeml/pancake/parser/panPtreeConversionScript.sml`:
the definition and its five list lemmas, which only need lists (no parse-tree
carrier).  The rest of that script is the parse-tree conversion, not ported here.
-/

/-- Exact port of HOL `butlast_def`
    (`panPtreeConversionScript.sml:487-490`): drop the last element, keeping the
    empty list. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "butlast_def"]
def holButlast {α : Type} : List α → List α
  | [] => []
  | x :: xs => if xs = [] then [] else x :: holButlast xs

/-- Exact port of HOL `butlast_length` (`panPtreeConversionScript.sml:492-497`). -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "butlast_length"]
theorem butlast_length {α : Type} (xs : List α) :
    (holButlast xs).length = xs.length - 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have h1 : holButlast (x :: y :: ys) = x :: holButlast (y :: ys) := by
        simp only [holButlast, List.cons_ne_nil, ite_false]
      rw [h1, List.length_cons, ih, List.length_cons]
      simp

/-- Exact port of HOL `butlast_tl` (`panPtreeConversionScript.sml:499-504`). -/
@[simp, hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "butlast_tl"]
theorem butlast_tl {α : Type} (xs : List α) :
    holButlast xs.tail = (holButlast xs).tail := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have h1 : holButlast (x :: y :: ys) = x :: holButlast (y :: ys) := by
        simp only [holButlast, List.cons_ne_nil, ite_false]
      rw [h1]
      rfl

/-- Exact port of HOL `butlast_append`
    (`panPtreeConversionScript.sml:506-510`). -/
@[simp, hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "butlast_append"]
theorem butlast_append {α : Type} (xs ys : List α) :
    holButlast (xs ++ ys) = if ys = [] then holButlast xs else xs ++ holButlast ys := by
  induction xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp only [List.nil_append, holButlast, List.cons_ne_nil, ite_false]
  | cons x xs ih =>
    cases ys with
    | nil => simp only [List.append_nil, holButlast, ite_true]
    | cons y ys =>
      have h1 : holButlast (x :: (xs ++ y :: ys)) = x :: holButlast (xs ++ y :: ys) := by
        simp only [holButlast, List.append_eq_nil_iff, List.cons_ne_nil, and_false, ite_false]
      rw [List.cons_append, h1, ih]
      simp only [List.cons_ne_nil, ite_false]
      rfl

/-- Exact port of HOL `list_size_butlast`
    (`panPtreeConversionScript.sml:512-517`). -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "list_size_butlast"]
theorem list_size_butlast {α : Type} (xs : List α) (f : α → Nat) :
    listSizeHOL f (holButlast xs) ≤ listSizeHOL f xs := by
  induction xs with
  | nil => simp [holButlast]
  | cons x xs ih =>
    cases xs with
    | nil => simp [holButlast, listSizeHOL]
    | cons y ys =>
      have h1 : holButlast (x :: y :: ys) = x :: holButlast (y :: ys) := by
        simp only [holButlast, List.cons_ne_nil, ite_false]
      rw [h1]
      simp only [listSizeHOL] at ih ⊢
      omega

/-- Exact port of HOL `list_size_MEM`
    (`panPtreeConversionScript.sml:519-525`): a member's weight is bounded by
    the list size.  HOL's free `f` comes after the explicit quantifiers. -/
@[hol "cakeml/pancake/parser/panPtreeConversionScript.sml" "list_size_MEM"]
theorem list_size_MEM {α : Type} (xs : List α) (x : α) (f : α → Nat) :
    x ∈ xs → f x ≤ listSizeHOL f xs := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    intro hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [listSizeHOL]
      omega
    · have := ih hx
      simp only [listSizeHOL]
      omega

end Flapjack
