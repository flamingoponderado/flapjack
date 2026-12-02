import Flapjack.Misc.Tokens

/-!
# HOL `stringTheory`'s `FIELDS` over the `string` carrier

`HOL/src/string/stringScript.sml` defines `string` as `char list`, and its
`FIELDS` splits such a list into maximal runs of non-separator characters,
always ending with one (possibly empty) field. `mlstringScript`'s `fields`
(ported in `Flapjack.Basis.Pure.MlString.Fields`) is a *different* function
over the `mlstring = implode string` datatype.

`cakeml/misc/miscScript.sml`'s `FIELDS` theorems (`CONCAT_FIELDS`,
`LENGTH_FIELDS`, `FIELDS_NEQ_NIL`, `FIELDS_next`, `FIELDS_full`) and
`splitlines` are all stated over this `char list` carrier, so they are ported
here over `List HolChar`.
-/

namespace Flapjack.Basis.Pure.MlString

open Flapjack

/-- Original `FIELDS_def`: split a character list at the first element
satisfying `P`, keeping the consumed run (or an empty field when the list
starts with a separator). `NULL l` is `l = []` and `TL r` is `r.tail`. -/
@[hol "HOL/src/string/stringScript.sml" "FIELDS_def"]
noncomputable def fieldsHOL (P : HolChar → Bool) : List HolChar → List (List HolChar)
  | [] => [[]]
  | h :: t =>
    match _hsplit : splitP P (h :: t) with
    | ([], r) => [] :: fieldsHOL P r.tail
    | (a :: as, []) => [a :: as]
    | (a :: as, _b :: bs) => (a :: as) :: fieldsHOL P bs
termination_by l => l.length
decreasing_by
  · have hr : r = h :: t := splitP_nil_fst P (h :: t) r _hsplit
    rw [hr]
    simp
  · have hjoin : h :: t = (a :: as) ++ (_b :: bs) :=
      splitP_join P (h :: t) (a :: as) (_b :: bs) _hsplit
    rw [hjoin]
    simp only [List.length_cons, List.length_append]
    omega

/-- The first element of a nonempty split remainder satisfies the predicate. -/
private theorem splitP_snd_head {α : Type} (P : α → Bool) (ls : List α) (b : α)
    (bs : List α) (h : (splitP P ls).2 = b :: bs) : P b = true := by
  induction ls with
  | nil => simp [splitP] at h
  | cons hd tl ih =>
    by_cases hp : P hd = true
    · rw [splitP, if_pos hp] at h
      simp at h
      obtain ⟨hb, _⟩ := h
      rw [← hb]
      exact hp
    · have hpf : P hd = false := by simpa using hp
      rw [splitP, if_neg hp] at h
      exact ih h

/-- A list whose elements all fail `P` is unchanged by the complement filter. -/
private theorem filter_not_eq_self {α : Type} (P : α → Bool) (l : List α)
    (h : ∀ c ∈ l, P c = false) : l.filter (fun c => !(P c)) = l := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    have hd' : P hd = false := h hd (by simp)
    have tl' : ∀ c ∈ tl, P c = false := fun c hc => h c (by simp [hc])
    simp [hd', ih tl']

/-- A list whose elements all fail `P` keeps nothing in the `P` filter. -/
private theorem filter_eq_nil_of_all_not {α : Type} (P : α → Bool) (l : List α)
    (h : ∀ c ∈ l, P c = false) : l.filter P = [] := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    have hd' : P hd = false := h hd (by simp)
    have tl' : ∀ c ∈ tl, P c = false := fun c hc => h c (by simp [hc])
    simp [hd', ih tl']

/-- Original `CONCAT_FIELDS`: concatenating the fields drops the separators. -/
@[hol "cakeml/misc/miscScript.sml" "CONCAT_FIELDS"]
theorem fieldsHOL_flatten (ls : List HolChar) (P : HolChar → Bool) :
    (fieldsHOL P ls).flatten = ls.filter (fun c => !(P c)) := by
  induction ls using fieldsHOL.induct P with
  | case1 => simp [fieldsHOL]
  | case2 h t r hsplit ih =>
    have hr : r = h :: t := splitP_nil_fst P (h :: t) r hsplit
    have hp : P h = true := by
      cases hp : P h with
      | false =>
        rw [splitP, if_neg (by simp [hp])] at hsplit
        simp at hsplit
      | true => rfl
    have hfilt : (h :: t).filter (fun c => !(P c)) = t.filter (fun c => !(P c)) := by
      simp [hp]
    rw [hr] at ih
    simp only [List.tail_cons] at ih
    rw [fieldsHOL, hsplit, hr]
    simp only [List.tail_cons, List.flatten_cons, List.nil_append]
    rw [hfilt, ih]
  | case3 h t a as hsplit =>
    have hjoin : h :: t = (a :: as) ++ [] := splitP_join P (h :: t) (a :: as) [] hsplit
    have hnot := splitP_fst_not P (h :: t)
    rw [hsplit] at hnot
    have hfilt : (h :: t).filter (fun c => !(P c)) = a :: as := by
      rw [hjoin, List.filter_append, filter_not_eq_self P (a :: as) hnot]
      simp
    rw [fieldsHOL, hsplit]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [hfilt]
  | case4 h t a as b bs hsplit ih =>
    have hjoin : h :: t = (a :: as) ++ (b :: bs) :=
      splitP_join P (h :: t) (a :: as) (b :: bs) hsplit
    have hnot := splitP_fst_not P (h :: t)
    rw [hsplit] at hnot
    have hpb : P b = true := splitP_snd_head P (h :: t) b bs (congrArg Prod.snd hsplit)
    rw [fieldsHOL, hsplit]
    simp only [List.flatten_cons]
    rw [hjoin, List.filter_append, filter_not_eq_self P (a :: as) hnot]
    simp [hpb, ih]

/-- Original `LENGTH_FIELDS`: one field more than there are separators. -/
@[hol "cakeml/misc/miscScript.sml" "LENGTH_FIELDS"]
theorem fieldsHOL_length (ls : List HolChar) (P : HolChar → Bool) :
    (fieldsHOL P ls).length = (ls.filter P).length + 1 := by
  induction ls using fieldsHOL.induct P with
  | case1 => simp [fieldsHOL]
  | case2 h t r hsplit ih =>
    have hr : r = h :: t := splitP_nil_fst P (h :: t) r hsplit
    have hp : P h = true := by
      cases hp : P h with
      | false =>
        rw [splitP, if_neg (by simp [hp])] at hsplit
        simp at hsplit
      | true => rfl
    have hfilt : (h :: t).filter P = h :: t.filter P := by
      simp [hp]
    rw [hr] at ih
    simp only [List.tail_cons] at ih
    rw [fieldsHOL, hsplit, hr]
    simp only [List.tail_cons, List.length_cons]
    rw [hfilt, List.length_cons, ih]
  | case3 h t a as hsplit =>
    have hjoin : h :: t = (a :: as) ++ [] := splitP_join P (h :: t) (a :: as) [] hsplit
    have hnot := splitP_fst_not P (h :: t)
    rw [hsplit] at hnot
    have hfilt : (h :: t).filter P = [] := by
      rw [hjoin, List.filter_append, filter_eq_nil_of_all_not P (a :: as) hnot]
      simp
    rw [fieldsHOL, hsplit]
    simp only [List.length_cons, List.length_nil]
    rw [hfilt]
    simp
  | case4 h t a as b bs hsplit ih =>
    have hjoin : h :: t = (a :: as) ++ (b :: bs) :=
      splitP_join P (h :: t) (a :: as) (b :: bs) hsplit
    have hnot := splitP_fst_not P (h :: t)
    rw [hsplit] at hnot
    have hpb : P b = true := splitP_snd_head P (h :: t) b bs (congrArg Prod.snd hsplit)
    have hfilt : (h :: t).filter P = b :: bs.filter P := by
      rw [hjoin, List.filter_append, filter_eq_nil_of_all_not P (a :: as) hnot]
      simp [hpb]
    rw [fieldsHOL, hsplit]
    simp only [List.length_cons]
    rw [hfilt, List.length_cons, ih]

/-- Original `FIELDS_NEQ_NIL`: splitting never returns the empty list. -/
@[hol "cakeml/misc/miscScript.sml" "FIELDS_NEQ_NIL"]
theorem fieldsHOL_ne_nil (P : HolChar → Bool) (ls : List HolChar) :
    fieldsHOL P ls ≠ [] := by
  induction ls using fieldsHOL.induct P with
  | case1 => simp [fieldsHOL]
  | case2 h t r hsplit ih =>
    rw [fieldsHOL, hsplit]
    simp
  | case3 h t a as hsplit =>
    rw [fieldsHOL, hsplit]
    simp
  | case4 h t a as b bs hsplit ih =>
    rw [fieldsHOL, hsplit]
    simp

/-- HOL `#"\n"`, the separator of `splitlines`. -/
abbrev newlineP : HolChar → Bool := fun c => c = BitVec.ofNat 8 10

/-- Original `splitlines_def`: split at newline characters, dropping a trailing
newline. `NULL (LAST lines)` is `lines.getLast = []` and `FRONT lines` is
`lines.dropLast`; the field list is never empty (`FIELDS_NEQ_NIL`). -/
@[hol "cakeml/misc/miscScript.sml" "splitlines_def"]
noncomputable def splitlinesHOL (ls : List HolChar) : List (List HolChar) :=
  let lines := fieldsHOL newlineP ls
  if lines.getLast (fieldsHOL_ne_nil newlineP ls) = [] then lines.dropLast else lines

/-- Flapjack infrastructure: a leading separator contributes an empty line and
recurses on the tail. -/
theorem splitlinesHOL_cons_separator (h : HolChar) (t : List HolChar)
    (hp : newlineP h = true) : splitlinesHOL (h :: t) = [] :: splitlinesHOL t := by
  have hstep : fieldsHOL newlineP (h :: t) = [] :: fieldsHOL newlineP t := by
    have hsp : splitP newlineP (h :: t) = ([], h :: t) := by simp [splitP, hp]
    rw [fieldsHOL, hsp]
    simp
  unfold splitlinesHOL
  simp only [hstep]
  obtain ⟨x, xs, hX⟩ : ∃ x xs, fieldsHOL newlineP t = x :: xs := by
    cases hv : fieldsHOL newlineP t with
    | nil => exact absurd hv (fieldsHOL_ne_nil newlineP t)
    | cons x xs => exact ⟨x, xs, rfl⟩
  simp only [hX]
  split
  · simp_all
  · simp_all

/-- Original `splitlines_nil`: splitting the empty string yields no lines. -/
@[hol "cakeml/misc/miscScript.sml" "splitlines_nil"]
theorem splitlinesHOL_nil : splitlinesHOL [] = [] := by
  unfold splitlinesHOL
  simp [fieldsHOL]

/-- Original `FIELDS_next`: a non-final field ends at a separator, and dropping
past it continues the split. -/
theorem fieldsHOL_next (ls l1 : List HolChar) (l2 : List (List HolChar))
    (P : HolChar → Bool) (hfields : fieldsHOL P ls = l1 :: l2)
    (hshort : l1.length < ls.length) :
    fieldsHOL P (ls.drop (l1.length + 1)) = l2 ∧
      ∃ c, l1 ++ [c] <+: ls ∧ P c = true := by
  induction ls using fieldsHOL.induct P with
  | case1 =>
    simp [fieldsHOL] at hfields
    exact absurd hshort (by simp)
  | case2 h t r hsplit ih =>
    rw [fieldsHOL, hsplit] at hfields
    simp only [List.cons.injEq] at hfields
    obtain ⟨hl, hr⟩ := hfields
    subst hl
    subst hr
    have hrt : r = h :: t := splitP_nil_fst P (h :: t) r hsplit
    have hp : P h = true := by
      cases hpc : P h with
      | false =>
        rw [splitP, if_neg (by simp [hpc])] at hsplit
        simp at hsplit
      | true => rfl
    rw [hrt]
    constructor
    · simp [fieldsHOL]
    · exact ⟨h, by simp, hp⟩
  | case3 h t a as hsplit =>
    rw [fieldsHOL, hsplit] at hfields
    simp only [List.cons.injEq] at hfields
    obtain ⟨hl, hr⟩ := hfields
    subst hl
    subst hr
    have hjoin : h :: t = (a :: as) ++ [] := splitP_join P (h :: t) (a :: as) [] hsplit
    rw [List.append_nil] at hjoin
    rw [hjoin] at hshort
    simp at hshort
  | case4 h t a as b bs hsplit ih =>
    rw [fieldsHOL, hsplit] at hfields
    simp only [List.cons.injEq] at hfields
    obtain ⟨hl, hr⟩ := hfields
    subst hl
    subst hr
    have hjoin : h :: t = (a :: as) ++ (b :: bs) :=
      splitP_join P (h :: t) (a :: as) (b :: bs) hsplit
    have hpb : P b = true := splitP_snd_head P (h :: t) b bs (congrArg Prod.snd hsplit)
    constructor
    · rw [hjoin, List.drop_append]
      have h1 : (a :: as).drop ((a :: as).length + 1) = [] :=
        List.drop_eq_nil_of_le (by omega)
      have h2 : (a :: as).length + 1 - (a :: as).length = 1 := by omega
      rw [h1, h2]
      simp
    · refine ⟨b, ?_, hpb⟩
      rw [hjoin]
      simp

/-- Original `FIELDS_full`: a field as long as the whole string is the whole
string and the last field. -/
theorem fieldsHOL_full (P : HolChar → Bool) (ls l1 : List HolChar)
    (l2 : List (List HolChar)) (hfields : fieldsHOL P ls = l1 :: l2)
    (hlong : ls.length ≤ l1.length) : l1 = ls ∧ l2 = [] := by
  induction ls using fieldsHOL.induct P with
  | case1 =>
    simp [fieldsHOL] at hfields
    obtain ⟨rfl, rfl⟩ := hfields
    exact ⟨rfl, rfl⟩
  | case2 h t r hsplit ih =>
    rw [fieldsHOL, hsplit] at hfields
    simp only [List.cons.injEq] at hfields
    obtain ⟨hl, hr⟩ := hfields
    subst hl
    rw [List.length_nil] at hlong
    simp at hlong
  | case3 h t a as hsplit =>
    rw [fieldsHOL, hsplit] at hfields
    simp only [List.cons.injEq] at hfields
    obtain ⟨hl, hr⟩ := hfields
    subst hl
    subst hr
    have hjoin : h :: t = (a :: as) ++ [] := splitP_join P (h :: t) (a :: as) [] hsplit
    rw [List.append_nil] at hjoin
    exact ⟨hjoin.symm, rfl⟩
  | case4 h t a as b bs hsplit ih =>
    rw [fieldsHOL, hsplit] at hfields
    simp only [List.cons.injEq] at hfields
    obtain ⟨hl, hr⟩ := hfields
    subst hl
    have hjoin : h :: t = (a :: as) ++ (b :: bs) :=
      splitP_join P (h :: t) (a :: as) (b :: bs) hsplit
    rw [hjoin, List.length_append, List.length_cons] at hlong
    omega


end Flapjack.Basis.Pure.MlStringnamespace Flapjack.Basis.Pure.MlString

open Flapjack

/-- Original `FIELDS_def`: split a character list at the first element
satisfying `P`, keeping the consumed run (or an empty field when the list
starts with a separator). `NULL l` is `l = []` and `TL r` is `r.tail`. -/
@[hol "HOL/src/string/stringScript.sml" "FIELDS_def"]
noncomputable def fieldsHOL (P : HolChar → Bool) : List HolChar → List (List HolChar)
  | [] => [[]]
  | h :: t =>
    match _hsplit : splitP P (h :: t) with
    | ([], r) => [] :: fieldsHOL P r.tail
    | (a :: as, []) => [a :: as]
    | (a :: as, _b :: bs) => (a :: as) :: fieldsHOL P bs
termination_by l => l.length
decreasing_by
  · have hr : r = h :: t := splitP_nil_fst P (h :: t) r _hsplit
    rw [hr]
    simp
  · have hjoin : h :: t = (a :: as) ++ (_b :: bs) :=
      splitP_join P (h :: t) (a :: as) (_b :: bs) _hsplit
    rw [hjoin]
    simp only [List.length_cons, List.length_append]
    omega

/-- The first element of a nonempty split remainder satisfies the predicate. -/
private theorem splitP_snd_head {α : Type} (P : α → Bool) (ls : List α) (b : α)
    (bs : List α) (h : (splitP P ls).2 = b :: bs) : P b = true := by
  induction ls with
  | nil => simp [splitP] at h
  | cons hd tl ih =>
    by_cases hp : P hd = true
    · rw [splitP, if_pos hp] at h
      simp at h
      obtain ⟨hb, _⟩ := h
      rw [← hb]
      exact hp
    · have hpf : P hd = false := by simpa using hp
      rw [splitP, if_neg hp] at h
      exact ih h

/-- A list whose elements all fail `P` is unchanged by the complement filter. -/
private theorem filter_not_eq_self {α : Type} (P : α → Bool) (l : List α)
    (h : ∀ c ∈ l, P c = false) : l.filter (fun c => !(P c)) = l := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    have hd' : P hd = false := h hd (by simp)
    have tl' : ∀ c ∈ tl, P c = false := fun c hc => h c (by simp [hc])
    simp [hd', ih tl']

/-- A list whose elements all fail `P` keeps nothing in the `P` filter. -/
private theorem filter_eq_nil_of_all_not {α : Type} (P : α → Bool) (l : List α)
    (h : ∀ c ∈ l, P c = false) : l.filter P = [] := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    have hd' : P hd = false := h hd (by simp)
    have tl' : ∀ c ∈ tl, P c = false := fun c hc => h c (by simp [hc])
    simp [hd', ih tl']

/-- Original `CONCAT_FIELDS`: concatenating the fields drops the separators. -/
@[hol "cakeml/misc/miscScript.sml" "CONCAT_FIELDS"]
theorem fieldsHOL_flatten (ls : List HolChar) (P : HolChar → Bool) :
    (fieldsHOL P ls).flatten = ls.filter (fun c => !(P c)) := by
  induction ls using fieldsHOL.induct P with
  | case1 => simp [fieldsHOL]
  | case2 h t r hsplit ih =>
    have hr : r = h :: t := splitP_nil_fst P (h :: t) r hsplit
    have hp : P h = true := by
      cases hp : P h with
      | false =>
        rw [splitP, if_neg (by simp [hp])] at hsplit
        simp at hsplit
      | true => rfl
    have hfilt : (h :: t).filter (fun c => !(P c)) = t.filter (fun c => !(P c)) := by
      simp [hp]
    rw [hr] at ih
    simp only [List.tail_cons] at ih
    rw [fieldsHOL, hsplit, hr]
    simp only [List.tail_cons, List.flatten_cons, List.nil_append]
    rw [hfilt, ih]
  | case3 h t a as hsplit =>
    have hjoin : h :: t = (a :: as) ++ [] := splitP_join P (h :: t) (a :: as) [] hsplit
    have hnot := splitP_fst_not P (h :: t)
    rw [hsplit] at hnot
    have hfilt : (h :: t).filter (fun c => !(P c)) = a :: as := by
      rw [hjoin, List.filter_append, filter_not_eq_self P (a :: as) hnot]
      simp
    rw [fieldsHOL, hsplit]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [hfilt]
  | case4 h t a as b bs hsplit ih =>
    have hjoin : h :: t = (a :: as) ++ (b :: bs) :=
      splitP_join P (h :: t) (a :: as) (b :: bs) hsplit
    have hnot := splitP_fst_not P (h :: t)
    rw [hsplit] at hnot
    have hpb : P b = true := splitP_snd_head P (h :: t) b bs (congrArg Prod.snd hsplit)
    rw [fieldsHOL, hsplit]
    simp only [List.flatten_cons]
    rw [hjoin, List.filter_append, filter_not_eq_self P (a :: as) hnot]
    simp [hpb, ih]

/-- Original `LENGTH_FIELDS`: one field more than there are separators. -/
@[hol "cakeml/misc/miscScript.sml" "LENGTH_FIELDS"]
theorem fieldsHOL_length (ls : List HolChar) (P : HolChar → Bool) :
    (fieldsHOL P ls).length = (ls.filter P).length + 1 := by
  induction ls using fieldsHOL.induct P with
  | case1 => simp [fieldsHOL]
  | case2 h t r hsplit ih =>
    have hr : r = h :: t := splitP_nil_fst P (h :: t) r hsplit
    have hp : P h = true := by
      cases hp : P h with
      | false =>
        rw [splitP, if_neg (by simp [hp])] at hsplit
        simp at hsplit
      | true => rfl
    have hfilt : (h :: t).filter P = h :: t.filter P := by
      simp [hp]
    rw [hr] at ih
    simp only [List.tail_cons] at ih
    rw [fieldsHOL, hsplit, hr]
    simp only [List.tail_cons, List.length_cons]
    rw [hfilt, List.length_cons, ih]
  | case3 h t a as hsplit =>
    have hjoin : h :: t = (a :: as) ++ [] := splitP_join P (h :: t) (a :: as) [] hsplit
    have hnot := splitP_fst_not P (h :: t)
    rw [hsplit] at hnot
    have hfilt : (h :: t).filter P = [] := by
      rw [hjoin, List.filter_append, filter_eq_nil_of_all_not P (a :: as) hnot]
      simp
    rw [fieldsHOL, hsplit]
    simp only [List.length_cons, List.length_nil]
    rw [hfilt]
    simp
  | case4 h t a as b bs hsplit ih =>
    have hjoin : h :: t = (a :: as) ++ (b :: bs) :=
      splitP_join P (h :: t) (a :: as) (b :: bs) hsplit
    have hnot := splitP_fst_not P (h :: t)
    rw [hsplit] at hnot
    have hpb : P b = true := splitP_snd_head P (h :: t) b bs (congrArg Prod.snd hsplit)
    have hfilt : (h :: t).filter P = b :: bs.filter P := by
      rw [hjoin, List.filter_append, filter_eq_nil_of_all_not P (a :: as) hnot]
      simp [hpb]
    rw [fieldsHOL, hsplit]
    simp only [List.length_cons]
    rw [hfilt, List.length_cons, ih]

/-- Original `FIELDS_NEQ_NIL`: splitting never returns the empty list. -/
@[hol "cakeml/misc/miscScript.sml" "FIELDS_NEQ_NIL"]
theorem fieldsHOL_ne_nil (P : HolChar → Bool) (ls : List HolChar) :
    fieldsHOL P ls ≠ [] := by
  induction ls using fieldsHOL.induct P with
  | case1 => simp [fieldsHOL]
  | case2 h t r hsplit ih =>
    rw [fieldsHOL, hsplit]
    simp
  | case3 h t a as hsplit =>
    rw [fieldsHOL, hsplit]
    simp
  | case4 h t a as b bs hsplit ih =>
    rw [fieldsHOL, hsplit]
    simp

/-- HOL `#"\n"`, the separator of `splitlines`. -/
abbrev newlineP : HolChar → Bool := fun c => c = BitVec.ofNat 8 10

/-- Original `splitlines_def`: split at newline characters, dropping a trailing
newline. `NULL (LAST lines)` is `lines.getLast = []` and `FRONT lines` is
`lines.dropLast`; the field list is never empty (`FIELDS_NEQ_NIL`). -/
@[hol "cakeml/misc/miscScript.sml" "splitlines_def"]
noncomputable def splitlinesHOL (ls : List HolChar) : List (List HolChar) :=
  let lines := fieldsHOL newlineP ls
  if lines.getLast (fieldsHOL_ne_nil newlineP ls) = [] then lines.dropLast else lines

/-- Flapjack infrastructure: a leading separator contributes an empty line and
recurses on the tail. -/
theorem splitlinesHOL_cons_separator (h : HolChar) (t : List HolChar)
    (hp : newlineP h = true) : splitlinesHOL (h :: t) = [] :: splitlinesHOL t := by
  have hstep : fieldsHOL newlineP (h :: t) = [] :: fieldsHOL newlineP t := by
    have hsp : splitP newlineP (h :: t) = ([], h :: t) := by simp [splitP, hp]
    rw [fieldsHOL, hsp]
    simp
  unfold splitlinesHOL
  simp only [hstep]
  obtain ⟨x, xs, hX⟩ : ∃ x xs, fieldsHOL newlineP t = x :: xs := by
    cases hv : fieldsHOL newlineP t with
    | nil => exact absurd hv (fieldsHOL_ne_nil newlineP t)
    | cons x xs => exact ⟨x, xs, rfl⟩
  simp only [hX]
  split
  · simp_all
  · simp_all

/-- Original `splitlines_nil`: splitting the empty string yields no lines. -/
@[hol "cakeml/misc/miscScript.sml" "splitlines_nil"]
theorem splitlinesHOL_nil : splitlinesHOL [] = [] := by
  unfold splitlinesHOL
  simp [fieldsHOL]

/-- Original `FIELDS_next`: a non-final field ends at a separator, and dropping
past it continues the split. -/
theorem fieldsHOL_next (ls l1 : List HolChar) (l2 : List (List HolChar))
    (P : HolChar → Bool) (hfields : fieldsHOL P ls = l1 :: l2)
    (hshort : l1.length < ls.length) :
    fieldsHOL P (ls.drop (l1.length + 1)) = l2 ∧
      ∃ c, l1 ++ [c] <+: ls ∧ P c = true := by
  induction ls using fieldsHOL.induct P with
  | case1 =>
    simp [fieldsHOL] at hfields
    exact absurd hshort (by simp)
  | case2 h t r hsplit ih =>
    rw [fieldsHOL, hsplit] at hfields
    simp only [List.cons.injEq] at hfields
    obtain ⟨hl, hr⟩ := hfields
    subst hl
    subst hr
    have hrt : r = h :: t := splitP_nil_fst P (h :: t) r hsplit
    have hp : P h = true := by
      cases hpc : P h with
      | false =>
        rw [splitP, if_neg (by simp [hpc])] at hsplit
        simp at hsplit
      | true => rfl
    rw [hrt]
    constructor
    · simp [fieldsHOL]
    · exact ⟨h, by simp, hp⟩
  | case3 h t a as hsplit =>
    rw [fieldsHOL, hsplit] at hfields
    simp only [List.cons.injEq] at hfields
    obtain ⟨hl, hr⟩ := hfields
    subst hl
    subst hr
    have hjoin : h :: t = (a :: as) ++ [] := splitP_join P (h :: t) (a :: as) [] hsplit
    rw [List.append_nil] at hjoin
    rw [hjoin] at hshort
    simp at hshort
  | case4 h t a as b bs hsplit ih =>
    rw [fieldsHOL, hsplit] at hfields
    simp only [List.cons.injEq] at hfields
    obtain ⟨hl, hr⟩ := hfields
    subst hl
    subst hr
    have hjoin : h :: t = (a :: as) ++ (b :: bs) :=
      splitP_join P (h :: t) (a :: as) (b :: bs) hsplit
    have hpb : P b = true := splitP_snd_head P (h :: t) b bs (congrArg Prod.snd hsplit)
    constructor
    · rw [hjoin, List.drop_append]
      have h1 : (a :: as).drop ((a :: as).length + 1) = [] :=
        List.drop_eq_nil_of_le (by omega)
      have h2 : (a :: as).length + 1 - (a :: as).length = 1 := by omega
      rw [h1, h2]
      simp
    · refine ⟨b, ?_, hpb⟩
      rw [hjoin]
      simp

/-- Original `FIELDS_full`: a field as long as the whole string is the whole
string and the last field. -/
theorem fieldsHOL_full (P : HolChar → Bool) (ls l1 : List HolChar)
    (l2 : List (List HolChar)) (hfields : fieldsHOL P ls = l1 :: l2)
    (hlong : ls.length ≤ l1.length) : l1 = ls ∧ l2 = [] := by
  induction ls using fieldsHOL.induct P with
  | case1 =>
    simp [fieldsHOL] at hfields
    obtain ⟨rfl, rfl⟩ := hfields
    exact ⟨rfl, rfl⟩
  | case2 h t r hsplit ih =>
    rw [fieldsHOL, hsplit] at hfields
    simp only [List.cons.injEq] at hfields
    obtain ⟨hl, hr⟩ := hfields
    subst hl
    rw [List.length_nil] at hlong
    simp at hlong
  | case3 h t a as hsplit =>
    rw [fieldsHOL, hsplit] at hfields
    simp only [List.cons.injEq] at hfields
    obtain ⟨hl, hr⟩ := hfields
    subst hl
    subst hr
    have hjoin : h :: t = (a :: as) ++ [] := splitP_join P (h :: t) (a :: as) [] hsplit
    rw [List.append_nil] at hjoin
    exact ⟨hjoin.symm, rfl⟩
  | case4 h t a as b bs hsplit ih =>
    rw [fieldsHOL, hsplit] at hfields
    simp only [List.cons.injEq] at hfields
    obtain ⟨hl, hr⟩ := hfields
    subst hl
    have hjoin : h :: t = (a :: as) ++ (b :: bs) :=
      splitP_join P (h :: t) (a :: as) (b :: bs) hsplit
    rw [hjoin, List.length_append, List.length_cons] at hlong
    omega


end Flapjack.Basis.Pure.MlString
