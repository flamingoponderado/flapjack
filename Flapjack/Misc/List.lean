module

public import Flapjack.HolRef
public import Flapjack.Misc.ListEl
public import Batteries.Data.List.Basic

@[expose] public section

/-! List relation results from HOL list. -/
namespace Flapjack

/-- Exact port of HOL `oHD` (`HOL/src/list/src/listScript.sml:5474`): the head
    of a list, if any. -/
@[hol "HOL/src/list/src/listScript.sml" "oHD_def"]
def oHD {α : Type} : List α → Option α
  | [] => none
  | head :: _ => some head

/-- Updating corresponding positions with related values preserves the list relation. -/
@[hol "HOL/src/list/src/listScript.sml" "EVERY2_LUPDATE_same"]
theorem forall₂_set {α β : Type} (relation : α → β → Prop)
    (left : List α) (right : List β) (value : α) (nextValue : β) (index : Nat)
    (premise : relation value nextValue ∧ List.Forall₂ relation left right) :
    List.Forall₂ relation (left.set index value) (right.set index nextValue) := by
  obtain ⟨replacement, related⟩ := premise
  induction related generalizing index with
  | nil => simp
  | cons head tail ih =>
    cases index with
    | zero => simp only [List.set_cons_zero]; exact .cons replacement tail
    | succ n => simp only [List.set_cons_succ]; exact .cons head (ih n)

/-- Flapjack infrastructure (no HOL original): related nonempty lists have
related HOL last elements, for any relation on the element type. -/
theorem holLast_related {α : Type} (inst : Nonempty α) (rel : α → α → Prop)
    {left right : List α} (related : List.Forall₂ rel left right) (nonempty : left ≠ []) :
    rel (@holLast α inst left) (@holLast α inst right) := by
  induction related with
  | nil => exact (nonempty rfl).elim
  | @cons first nextFirst rest nextRest head tail ih =>
    cases tail with
    | nil => simpa [holLast] using head
    | @cons second nextSecond tail nextTail nextHead restRel =>
      simp only [holLast]
      exact ih (by simp)

/-- Exact HOL `GENLIST` (`HOL/src/list/src/listScript.sml`):
`GENLIST f n = [f 0, …, f (n-1)]`, built by appending `f n` to the
previous list. -/
@[hol "HOL/src/list/src/listScript.sml" "GENLIST"]
def genlist {α : Type} (f : Nat → α) : Nat → List α
  | 0 => []
  | n + 1 => genlist f n ++ [f n]

/-- Flapjack infrastructure: the original `GENLIST` is the mapped range. -/
theorem genlist_range {α : Type} (f : Nat → α) (n : Nat) :
    genlist f n = (List.range n).map f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [genlist, ih, List.range_succ, List.map_append]
    rfl

/-- Original `GENLIST_eq_MAP`: a generated list equals a mapped list exactly
when the lengths agree and every index picks values related by the two
functions. -/
@[hol "cakeml/misc/miscScript.sml" "GENLIST_eq_MAP"
  (total_function_inhabitants := [β])]
theorem genlistEqMap {α β : Type} [Nonempty β] (f : Nat → α) (n : Nat) (g : β → α)
    (ls : List β) :
    genlist f n = ls.map g ↔ ls.length = n ∧ ∀ m, m < n → f m = g (holEl m ls) := by
  rw [genlist_range]
  constructor
  · intro h
    have hlen : ls.length = n := by
      have hmap := congrArg List.length h
      simpa using hmap.symm
    refine ⟨hlen, ?_⟩
    intro m hm
    have hget : ((List.range n).map f)[m]? = (ls.map g)[m]? := congrArg (fun l => l[m]?) h
    simp only [List.getElem?_map] at hget
    have hm2 : m < ls.length := by omega
    rw [List.getElem?_range hm, List.getElem?_eq_getElem hm2] at hget
    simp only [Option.map_some] at hget
    rw [holEl_eq_getElem m ls hm2]
    exact Option.some.inj hget
  · rintro ⟨hlen, hpt⟩
    apply List.ext_getElem
    · simp [hlen]
    · intro m h1 h2
      have hm : m < n := by simpa using h1
      have hm2 : m < ls.length := by simpa using h2
      rw [List.getElem_map, List.getElem_map, List.getElem_range (by simpa using hm)]
      rw [← holEl_eq_getElem m ls hm2]
      exact hpt m hm

/-- Original `ZIP_GENLIST1`: zipping a generated list with a list of the same
length regenerates the pairs index by index. -/
@[hol "cakeml/misc/miscScript.sml" "ZIP_GENLIST1"
  (total_function_inhabitants := [α])]
theorem zipGenlist1 {α β : Type} [Nonempty α] (l : List α) (f : Nat → β) (n : Nat)
    (hlen : l.length = n) :
    List.zip (genlist f n) l = genlist (fun x => (f x, holEl x l)) n := by
  rw [← hlen, genlist_range, genlist_range]
  apply List.ext_getElem
  · simp [List.length_zip]
  · intro i h1 h2
    have hi : i < l.length := by simpa using h2
    rw [List.getElem_zip, List.getElem_map, List.getElem_map,
      List.getElem_range (by simpa using hi)]
    rw [holEl_eq_getElem i l hi]

/-- Original `ALOOKUP_GENLIST`: looking up a key in the index/value list built
from a function returns that function's value at the key in bounds. -/
@[hol "cakeml/misc/miscScript.sml" "ALOOKUP_GENLIST"]
theorem alookupGenlist {α : Type} (f : Nat → α) (n k : Nat) :
    List.lookup k ((List.range n).map (fun i => (i, f i))) =
      if k < n then some (f k) else none := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    have hsingle : List.lookup k [(n, f n)] =
        if (k == n) = true then some (f n) else none := by
      rw [List.lookup_cons, List.lookup_nil]
      cases hb : (k == n) with
      | true => simp
      | false => simp
    rw [List.range_succ, List.map_append, List.lookup_append, ih]
    simp only [List.map_cons, List.map_nil]
    rw [hsingle]
    by_cases hlt : k < n
    · rw [ite_eq_left hlt]
      have hne : ¬ ((k == n) = true) := by
        rw [beq_iff_eq]
        omega
      rw [ite_eq_right hne]
      simp only [Option.or]
      rw [ite_eq_left (by omega)]
    · by_cases heq : k = n
      · subst heq
        rw [ite_eq_right hlt]
        rw [ite_eq_left (by simp)]
        simp only [Option.or]
        rw [ite_eq_left (by omega)]
      · have hne : ¬ ((k == n) = true) := by
          rw [beq_iff_eq]
          exact heq
        rw [ite_eq_right hlt, ite_eq_right hne]
        simp only [Option.or]
        rw [ite_eq_right (by omega)]

/-- Original `MEM_ALOOKUP`: with distinct keys, a pair is a member exactly when
the lookup returns its value. -/
@[hol "cakeml/misc/miscScript.sml" "MEM_ALOOKUP"]
theorem memAlookup {α β : Type} [DecidableEq α] (xs : List (α × β)) (x : α) (v : β) :
    (xs.map Prod.fst).Nodup → ((x, v) ∈ xs ↔ List.lookup x xs = some v) := by
  intro hnd
  induction xs with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.map_cons, List.nodup_cons] at hnd
    constructor
    · intro hmem
      rcases List.mem_cons.mp hmem with hpair | hmem
      · have hx : x = a := (Prod.mk.inj hpair).1
        have hv : v = b := (Prod.mk.inj hpair).2
        subst hx
        subst hv
        simp only [List.lookup_cons]
        split
        · rfl
        · rename_i hbeq
          simp at hbeq
      · have hne : x ≠ a := by
          intro heq
          exact hnd.1 (heq ▸ List.mem_map.mpr ⟨(x, v), hmem, rfl⟩)
        have hbeq : (x == a) = false := by simpa [beq_iff_eq] using hne
        simp only [List.lookup_cons, hbeq]
        exact (ih hnd.2).mp hmem
    · intro hlook
      cases hbeq : (x == a) with
      | true =>
        have hxa : x = a := by simpa [beq_iff_eq] using hbeq
        simp only [List.lookup_cons, hbeq, Option.some.injEq] at hlook
        subst hxa
        subst hlook
        exact List.mem_cons.mpr (Or.inl rfl)
      | false =>
        simp only [List.lookup_cons, hbeq] at hlook
        exact List.mem_cons.mpr (Or.inr ((ih hnd.2).mpr hlook))

/-- Original `FOLDR_CONS_5tup`: folding a five-tuple function as cons equals
mapping it and appending. -/
@[hol "cakeml/misc/miscScript.sml" "FOLDR_CONS_5tup"]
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

/-- Exact HOL `nub_def` (`HOL/src/list/src/listScript.sml:4517-4520`): drop
repeated elements, keeping the first occurrence. -/
@[hol "HOL/src/list/src/listScript.sml" "nub_def"]
def nub {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: l => if x ∈ l then nub l else x :: nub l

/-- HOL `nub_NIL` (`listScript.sml:4522`): the empty list has no duplicates. -/
@[hol "HOL/src/list/src/listScript.sml" "nub_NIL"]
theorem nub_nil {α : Type} [DecidableEq α] : nub ([] : List α) = [] := rfl

/-- HOL `nub_EQ0` (`listScript.sml:4524-4528`): `nub` is empty exactly on the
empty list. -/
@[hol "HOL/src/list/src/listScript.sml" "nub_EQ0"]
theorem nub_eq_nil {α : Type} [DecidableEq α] (l : List α) : nub l = [] ↔ l = [] := by
  induction l with
  | nil => simp [nub]
  | cons x xs ih =>
    by_cases hmem : x ∈ xs
    · have hne : xs ≠ [] := by
        intro hnil
        rw [hnil] at hmem
        simp at hmem
      simp [nub, hmem, ih, hne]
    · simp [nub, hmem]

/-- HOL `FRONT` (`listScript.sml:2056`): every element but the last.  HOL's
    equations `FRONT [] = []` and
    `FRONT (h::t) = if t = [] then [] else h :: FRONT t` are rendered by
    matching the empty, singleton and longer-list cases. -/
@[hol "HOL/src/list/src/listScript.sml" "FRONT_DEF"]
def holFront {α : Type} : List α → List α
  | [] => []
  | [_] => []
  | h :: t => h :: holFront t

/-- The `FRONT` of a cons pair recurses on the tail. -/
private theorem holFront_cons_cons {α : Type} (x y : α) (t : List α) :
    holFront (x :: y :: t) = x :: holFront (y :: t) := rfl

/-- Original `FRONT_APPEND`: appending a nonempty suffix keeps the prefix. -/
@[hol "HOL/src/list/src/rich_listScript.sml" "FRONT_APPEND"]
theorem holFront_append {α : Type} (l1 l2 : List α) (e : α) :
    holFront (l1 ++ e :: l2) = l1 ++ holFront (e :: l2) := by
  induction l1 with
  | nil => rfl
  | cons x t ih =>
    cases t with
    | nil => rfl
    | cons y t' =>
      show x :: holFront (y :: (t' ++ e :: l2)) =
        x :: ((y :: t') ++ holFront (e :: l2))
      rw [← ih]
      rfl

/-- Original `FRONT_APPEND'`: HOL's `[local]` form with the list fixed by an
    equation. -/
@[hol "cakeml/misc/miscScript.sml" "FRONT_APPEND'"]
theorem frontAppend' {α : Type} (l h : List α) (a b : α) (t : List α)
    (hl : l = h ++ [a, b] ++ t) : holFront l = h ++ holFront ([a, b] ++ t) := by
  rw [hl, List.append_assoc]
  exact holFront_append h (b :: t) a

/-- Original `PERM_ZIP`: permuting a list of pairs permutes each component list.
    HOL proves this by induction on the permutation derivation; Lean derives it
    from `List.Perm.map` plus the projections of `zip`, which is far shorter. -/
@[hol "cakeml/misc/miscScript.sml" "PERM_ZIP"]
theorem permZip {α β : Type} (l1 l2 : List (α × β)) (h : List.Perm l1 l2)
    (a : List α) (b : List β) (c : List α) (d : List β)
    (hprem : l1 = List.zip a b ∧ l2 = List.zip c d ∧
      a.length = b.length ∧ c.length = d.length) :
    List.Perm a c ∧ List.Perm b d := by
  obtain ⟨h1, h2, h3, h4⟩ := hprem
  have hfst : List.Perm (List.map Prod.fst l1) (List.map Prod.fst l2) := h.map Prod.fst
  have hsnd : List.Perm (List.map Prod.snd l1) (List.map Prod.snd l2) := h.map Prod.snd
  rw [h1, h2, List.map_fst_zip (by omega), List.map_fst_zip (by omega)] at hfst
  rw [h1, h2, List.map_snd_zip (by omega), List.map_snd_zip (by omega)] at hsnd
  exact ⟨hfst, hsnd⟩

/-- Original `take_prefix` (a `[local]` theorem of `mlstringScript.sml`): a
truncation is a prefix of the original list. -/
@[hol "cakeml/basis/pure/mlstringScript.sml" "take_prefix"]
theorem take_prefix {α : Type} (l : Nat) (s : List α) : (s.take l).IsPrefix s :=
  List.take_prefix l s

/-- Original `TAIL_MONO` (re-proved as a `[local]` theorem inside
    `HOL/src/string/stringScript.sml`): dropping the head shortens a nonempty
    list. -/
@[hol "HOL/src/string/stringScript.sml" "TAIL_MONO"]
theorem holTail_mono {α : Type} (l : List α) (h : l ≠ []) :
    l.tail.length < l.length := by
  cases l with
  | nil => simp at h
  | cons hd tl => simp

end Flapjack