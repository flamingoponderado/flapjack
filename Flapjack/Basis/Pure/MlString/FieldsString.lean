module

public import Flapjack.Misc.Tokens

@[expose] public section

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
    · rw [splitP, ite_eq_left hp] at h
      simp at h
      obtain ⟨hb, _⟩ := h
      rw [← hb]
      exact hp
    · have hpf : P hd = false := by simpa using hp
      rw [splitP, ite_eq_right hp] at h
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
        rw [splitP, ite_eq_right (by simp [hp])] at hsplit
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
        rw [splitP, ite_eq_right (by simp [hp])] at hsplit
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
@[hol "cakeml/misc/miscScript.sml" "FIELDS_next"]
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
        rw [splitP, ite_eq_right (by simp [hpc])] at hsplit
        simp at hsplit
      | true => rfl
    rw [hrt]
    constructor
    · simp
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
@[hol "cakeml/misc/miscScript.sml" "FIELDS_full"]
theorem fieldsHOL_full (P : HolChar → Bool) (ls l1 : List HolChar)
    (l2 : List (List HolChar))
    (h : fieldsHOL P ls = l1 :: l2 ∧ ls.length ≤ l1.length) : l1 = ls ∧ l2 = [] := by
  obtain ⟨hfields, hlong⟩ := h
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
    rw [hjoin] at hlong
    simp only [List.length_append, List.length_cons] at hlong
    omega

/-- Flapjack infrastructure: a nonempty string always splits into at least one
line, so the only empty result comes from the empty string. -/
@[hol "cakeml/misc/miscScript.sml" "splitlines_eq_nil"]
theorem splitlinesHOL_eq_nil (ls : List HolChar) : splitlinesHOL ls = [] ↔ ls = [] := by
  constructor
  · intro h
    have hne := fieldsHOL_ne_nil newlineP ls
    unfold splitlinesHOL at h
    have hlast : (fieldsHOL newlineP ls).getLast hne = [] := by
      by_cases hc : (fieldsHOL newlineP ls).getLast hne = []
      · exact hc
      · rw [ite_eq_right hc] at h
        exact absurd h hne
    rw [ite_eq_left hlast] at h
    have hlen : (fieldsHOL newlineP ls).length = 1 := by
      have h2 := List.length_dropLast (xs := fieldsHOL newlineP ls)
      rw [h] at h2
      simp only [List.length_nil] at h2
      have hle : (fieldsHOL newlineP ls).length ≤ 1 := Nat.sub_eq_zero_iff_le.mp h2.symm
      have hpos : 0 < (fieldsHOL newlineP ls).length := List.length_pos_iff.mpr hne
      omega
    obtain ⟨x, hx⟩ : ∃ x, fieldsHOL newlineP ls = [x] := by
      cases hv : fieldsHOL newlineP ls with
      | nil => exact absurd hv hne
      | cons y ys =>
        cases ys with
        | nil => exact ⟨y, rfl⟩
        | cons z zs =>
          rw [hv] at hlen
          simp at hlen
    have hx0 : x = [] := by
      have hg := hlast
      simp only [hx] at hg
      simpa using hg
    have hP : ls.filter newlineP = [] := by
      have hlen' := fieldsHOL_length ls newlineP
      rw [hx] at hlen'
      simp only [List.length_cons, List.length_nil] at hlen'
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hnotP : ls.filter (fun c => !(newlineP c)) = [] := by
      have hflat := fieldsHOL_flatten ls newlineP
      rw [hx] at hflat
      simp only [List.flatten_cons, List.flatten_nil] at hflat
      rw [hx0] at hflat
      exact hflat.symm
    cases ls with
    | nil => rfl
    | cons hd tl =>
      have h1 := List.filter_eq_nil_iff.mp hP hd (by simp)
      have h2 := List.filter_eq_nil_iff.mp hnotP hd (by simp)
      have h1' : newlineP hd = false := by simpa using h1
      have h2' : newlineP hd = true := by simpa using h2
      rw [h1'] at h2'
      simp at h2'
  · intro h
    rw [h]
    exact splitlinesHOL_nil

/-- Flapjack infrastructure: the first field of a cons string is the first
`SPLITP` component. -/
private theorem fieldsHOL_head (P : HolChar → Bool) (h : HolChar) (t : List HolChar) :
    (fieldsHOL P (h :: t)).head? = some (splitP P (h :: t)).1 := by
  induction h :: t using fieldsHOL.induct P with
  | case1 => simp [fieldsHOL, splitP]
  | case2 h' t' r hsplit ih =>
    rw [fieldsHOL, hsplit]
    simp
  | case3 h' t' a as hsplit =>
    rw [fieldsHOL, hsplit]
    simp
  | case4 h' t' a as b bs hsplit ih =>
    rw [fieldsHOL, hsplit]
    simp

/-- Original `splitlines_CONS_FST_SPLITP`: the first line is the first `SPLITP`
component of the input. -/
@[hol "cakeml/misc/miscScript.sml" "splitlines_CONS_FST_SPLITP"]
theorem splitlinesHOL_cons_fst_splitP (ls ln : List HolChar) (lns : List (List HolChar))
    (h : splitlinesHOL ls = ln :: lns) : (splitP newlineP ls).1 = ln := by
  have hhead : (fieldsHOL newlineP ls).head? = some ln := by
    unfold splitlinesHOL at h
    have hne := fieldsHOL_ne_nil newlineP ls
    by_cases hlast : (fieldsHOL newlineP ls).getLast hne = []
    · rw [ite_eq_left hlast] at h
      cases hx : fieldsHOL newlineP ls with
      | nil => exact absurd hx hne
      | cons x xs =>
        cases xs with
        | nil =>
          rw [hx] at h
          simp at h
        | cons y ys =>
          rw [hx] at h
          simp only [List.dropLast_cons_cons] at h
          obtain ⟨hln, _⟩ := List.cons.inj h
          rw [hln]
          simp
    · rw [ite_eq_right hlast] at h
      rw [h]
      simp
  cases ls with
  | nil =>
    rw [splitlinesHOL_nil] at h
    simp at h
  | cons hd tl =>
    rw [fieldsHOL_head newlineP hd tl] at hhead
    simpa using hhead

/-- HOL's `if NULL (LAST lines) then FRONT lines else lines` on a field list,
with `LAST` read through `getLast?` so no nonemptiness proof is needed. The
empty field list can only arise from `FIELDS` on nothing, where both branches of
the HOL conditional give `[]`. -/
def dropTrailingEmpty (lines : List (List HolChar)) : List (List HolChar) :=
  match lines.getLast? with
  | some last => if last = [] then lines.dropLast else lines
  | none => []

/-- Flapjack infrastructure: `splitlines` is `dropTrailingEmpty` of the field
list, since `FIELDS` is never empty. -/
theorem splitlinesHOL_eq_dropTrailingEmpty (ls : List HolChar) :
    splitlinesHOL ls = dropTrailingEmpty (fieldsHOL newlineP ls) := by
  unfold splitlinesHOL dropTrailingEmpty
  have hne := fieldsHOL_ne_nil newlineP ls
  rw [List.getLast?_eq_some_getLast hne]

/-- Flapjack infrastructure: a nonempty field list keeps its first field and
drops the trailing empty field of the rest. -/
theorem dropTrailingEmpty_cons (ln x : List HolChar) (xs : List (List HolChar)) :
    dropTrailingEmpty (ln :: x :: xs) = ln :: dropTrailingEmpty (x :: xs) := by
  unfold dropTrailingEmpty
  have h1 : (ln :: x :: xs).getLast? = (x :: xs).getLast? := by
    rw [List.getLast?_cons, List.getLast?_cons]
    simp
  rw [h1]
  cases hg : (x :: xs).getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at hg
    simp at hg
  | some v =>
    by_cases hv : v = []
    · simp [hv, List.dropLast_cons_cons]
    · simp [hv]

/-- Original `splitlines_next`: dropping past a line continues the split, and the
line (with its separator) is a prefix of the input. -/
@[hol "cakeml/misc/miscScript.sml" "splitlines_next"]
theorem splitlinesHOL_next (ls ln : List HolChar) (lns : List (List HolChar))
    (h : splitlinesHOL ls = ln :: lns) :
    splitlinesHOL (ls.drop (ln.length + 1)) = lns ∧
      ln <+: ls ∧ (ln.length < ls.length → ln ++ [BitVec.ofNat 8 10] <+: ls) := by
  cases ls with
  | nil =>
    rw [splitlinesHOL_nil] at h
    simp at h
  | cons hd tl =>
    have hfst := splitlinesHOL_cons_fst_splitP (hd :: tl) ln lns h
    obtain ⟨f, rest, hfr⟩ : ∃ f rest, fieldsHOL newlineP (hd :: tl) = f :: rest := by
      cases hv : fieldsHOL newlineP (hd :: tl) with
      | nil => exact absurd hv (fieldsHOL_ne_nil newlineP (hd :: tl))
      | cons f rest => exact ⟨f, rest, rfl⟩
    have hfl : f = ln := by
      have hh := fieldsHOL_head newlineP hd tl
      rw [hfr] at hh
      simp only [List.head?_cons] at hh
      rw [hfst] at hh
      exact Option.some.inj hh
    have hb : ln :: lns = dropTrailingEmpty (ln :: rest) := by
      rw [← h, splitlinesHOL_eq_dropTrailingEmpty, hfr, hfl]
    cases rest with
    | nil =>
      have hlns : lns = [] := by
        have hb' : ln :: lns = dropTrailingEmpty [ln] := hb
        simp only [dropTrailingEmpty, List.getLast?_cons, Option.getD_none,
          List.getLast?_nil] at hb'
        by_cases hnil : ln = []
        · simp [hnil] at hb'
        · simp [hnil] at hb'
          exact hb'
      have hP : (hd :: tl).filter newlineP = [] := by
        have hlen := fieldsHOL_length (hd :: tl) newlineP
        rw [hfr] at hlen
        simp only [List.length_cons, List.length_nil] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hall : ∀ c ∈ hd :: tl, newlineP c = false := by
        intro c hc
        have hnot := List.filter_eq_nil_iff.mp hP c hc
        simpa using hnot
      have hfls : f = hd :: tl := by
        have hflat := fieldsHOL_flatten (hd :: tl) newlineP
        rw [hfr] at hflat
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hflat
        rw [hflat, filter_not_eq_self newlineP (hd :: tl) hall]
      have hln : ln = hd :: tl := by
        rw [← hfl, hfls]
      constructor
      · have hdrop : (hd :: tl).drop (ln.length + 1) = [] := by
          rw [hln]
          exact List.drop_eq_nil_of_le (by omega)
        rw [hdrop, splitlinesHOL_nil, hlns]
      constructor
      · rw [hln]
        exact ⟨[], by simp⟩
      · intro hshort
        rw [hln] at hshort
        omega
    | cons x xs =>
      have hb' : ln :: lns = ln :: dropTrailingEmpty (x :: xs) := by
        rw [hb]
        exact dropTrailingEmpty_cons ln x xs
      have hlns : lns = dropTrailingEmpty (x :: xs) := (List.cons.inj hb').2
      have hfr' : fieldsHOL newlineP (hd :: tl) = ln :: (x :: xs) := by
        rw [hfr, hfl]
      have hshort : ln.length < (hd :: tl).length := by
        by_cases hc : (hd :: tl).length ≤ ln.length
        · have hfull := fieldsHOL_full newlineP (hd :: tl) ln (x :: xs)
            ⟨hfr', hc⟩
          exact absurd hfull.2 (by simp)
        · omega
      have hnext := fieldsHOL_next (hd :: tl) ln (x :: xs) newlineP hfr' hshort
      obtain ⟨hdrop, c, hpre, hpc⟩ := hnext
      have hcEq : c = BitVec.ofNat 8 10 := by simpa [newlineP] using hpc
      constructor
      · rw [splitlinesHOL_eq_dropTrailingEmpty, hdrop, hlns]
      constructor
      · obtain ⟨t, ht⟩ := hpre
        have hassoc : ln ++ c :: t = (ln ++ [c]) ++ t := by simp
        refine ⟨c :: t, ?_⟩
        rw [hassoc]
        exact ht
      · intro hshort
        rw [hcEq] at hpre
        exact hpre

/-- Original `FLAT_MAP_TOKENS_FIELDS`: tokenising the fields and flattening is
the same as tokenising the whole string, when the separator predicate is
refined. -/
@[hol "cakeml/misc/miscScript.sml" "FLAT_MAP_TOKENS_FIELDS"]
theorem flat_map_tokens_fields (P' : HolChar → Bool) (ls : List HolChar)
    (P : HolChar → Bool) (h : ∀ x, P' x = true → P x = true) :
    ((fieldsHOL P' ls).map (tokensHOL P)).flatten = tokensHOL P ls := by
  have key : ∀ n, ∀ ls : List HolChar, ls.length = n →
      ((fieldsHOL P' ls).map (tokensHOL P)).flatten = tokensHOL P ls := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ls hlen
      cases ls with
      | nil => simp [fieldsHOL, tokensHOL_nil]
      | cons hd tl =>
        obtain ⟨ln, rest, hfr⟩ : ∃ ln rest, fieldsHOL P' (hd :: tl) = ln :: rest := by
          cases hv : fieldsHOL P' (hd :: tl) with
          | nil => exact absurd hv (fieldsHOL_ne_nil P' (hd :: tl))
          | cons ln rest => exact ⟨ln, rest, rfl⟩
        rw [hfr]
        simp only [List.map_cons, List.flatten_cons]
        by_cases hshort : ln.length < (hd :: tl).length
        · have hnext := fieldsHOL_next (hd :: tl) ln rest P' hfr hshort
          obtain ⟨hdrop, c, hpre, hpc⟩ := hnext
          have hpc' : P c = true := h c hpc
          obtain ⟨t, ht⟩ := hpre
          have ht' : ln ++ c :: t = hd :: tl := by
            rw [← ht]
            simp
          have htl : t = (hd :: tl).drop (ln.length + 1) := by
            rw [← ht', List.drop_append]
            have h1 : ln.drop (ln.length + 1) = [] := List.drop_eq_nil_of_le (by omega)
            have h2 : ln.length + 1 - ln.length = 1 := by omega
            rw [h1, h2]
            simp
          have hlen' : t.length < n := by
            rw [htl, List.length_drop, hlen]
            omega
          have hrest : fieldsHOL P' t = rest := by
            rw [htl]
            exact hdrop
          have ih' := ih t.length hlen' t rfl
          rw [hrest] at ih'
          rw [ih', ← ht', tokensHOL_append P ln c t hpc']
        · have hfull := fieldsHOL_full P' (hd :: tl) ln rest ⟨hfr, by omega⟩
          rw [hfull.1, hfull.2]
          simp
  exact key ls.length ls rfl

end Flapjack.Basis.Pure.MlString
