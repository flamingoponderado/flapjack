module

public import Flapjack.HolRef
public import Flapjack.Misc.ListEl
public import Init.Data.List.Nat.TakeDrop

@[expose] public section

namespace Flapjack.Misc

/-- Original list-first optional indexing overload. The source uses `oEL n xs`,
whose two clauses are re-exported by `LLOOKUP_def`; native optional indexing
has the same zero-based clauses and returns none outside the list.
This does not give a value to total HOL EL outside its domain. -/
@[hol "cakeml/misc/miscScript.sml" "LLOOKUP"]
def llookup {α : Type} (xs : List α) (n : Nat) : Option α := xs[n]?

/-- Both complete re-exported optional-index equations, with arbitrary index
and payload. Natural subtraction is retained in the nonzero cons clause. -/
@[hol "cakeml/misc/miscScript.sml" "LLOOKUP_def"]
theorem llookupDef {α : Type} :
    (∀ n, llookup ([] : List α) n = none) ∧
    (∀ n (x : α) xs, llookup (x :: xs) n =
      if n = 0 then some x else llookup xs (n - 1)) := by
  constructor
  · intro n; rfl
  · intro n x xs
    exact List.getElem?_cons

/-- Full original DROP offset equation, including empty/out-of-range inputs. -/
@[hol "cakeml/misc/miscScript.sml" "LLOOKUP_DROP"]
theorem llookupDrop {α : Type} (n m : Nat) (xs : List α) :
    llookup (xs.drop m) n = llookup xs (m + n) :=
  List.getElem?_drop

/-- Full original TAKE implication; successful lookup is the source premise. -/
@[hol "cakeml/misc/miscScript.sml" "LLOOKUP_TAKE_IMP"]
theorem llookupTakeImp {α : Type} (n m : Nat) (xs : List α) (x : α) :
    llookup (xs.take m) n = some x → llookup xs n = some x := by
  unfold llookup
  rw [List.getElem?_take]
  split
  · exact id
  · intro h; contradiction

/-- Full original update/index case split. Native List.set implements LUPDATE:
updates at an out-of-range index preserve the list and lookup returns none
when that same index is observed. No update or observation bounds are assumed. -/
@[hol "cakeml/misc/miscScript.sml" "LLOOKUP_LUPDATE"]
theorem llookupLupdate {α : Type} (xs : List α) (i n : Nat) (x : α) :
    llookup (xs.set i x) n =
      if i ≠ n then llookup xs n else
        if i < xs.length then some x else none := by
  unfold llookup
  rw [List.getElem?_set]
  by_cases h : i = n <;> simp [h]

/-- Flapjack-only definitional compatibility with existing native consumers.
There is no extra HOL declaration for exposing this alias to Lean notation. -/
theorem llookupEqNative {α : Type} (xs : List α) (n : Nat) :
    llookup xs n = xs[n]? := rfl

/-- `List.lookup` returns an entry of the list. Flapjack infrastructure shared
by the PanGlobals and PanToCrep proofs; no separate HOL declaration is
claimed. -/
theorem lookupMem {α β : Type} [BEq α] [LawfulBEq α]
    (l : List (α × β)) (k : α) (v : β) (h : List.lookup k l = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    by_cases hk : k = a
    · subst hk
      simp at h
      subst h
      simp
    · have : (k == a) = false := by simp [hk]
      simp only [List.lookup_cons, this] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- Membership of a key/value pair in a list with distinct keys determines
`List.lookup`. HOL's library fact `ALOOKUP_ALL_DISTINCT_MEM`; no CakeML
declaration is claimed. Shared by the PanGlobals and PanToCrep proofs, which
previously carried private copies. -/
theorem listLookupOfMemNodup {α β : Type} [BEq α] [LawfulBEq α]
    (l : List (α × β)) (k : α) (v : β) (hmem : (k, v) ∈ l) (hnd : (l.map Prod.fst).Nodup) :
    List.lookup k l = some v := by
  induction l with
  | nil => simp at hmem
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with h | h
    · cases h; simp
    · have hka : k ≠ a := by
        intro hk; subst hk; exact hnd.1 (List.mem_map.mpr ⟨(k, v), h, rfl⟩)
      have : (k == a) = false := by simp [hka]
      simp [List.lookup_cons, this, ih h hnd.2]

/-- With distinct keys, `List.lookup` does not depend on the list order.
HOL's library fact `alookup_distinct_reverse`; no CakeML declaration is
claimed. Shared by the PanGlobals and PanToCrep proofs, which previously
carried private copies. -/
theorem listLookupReverseOfNodup {α β : Type} [BEq α] [LawfulBEq α]
    (l : List (α × β)) (k : α) (hnd : (l.map Prod.fst).Nodup) :
    List.lookup k l.reverse = List.lookup k l := by
  have hnd' : (l.reverse.map Prod.fst).Nodup := by
    rw [List.map_reverse, List.Nodup, List.pairwise_reverse]
    exact hnd.imp (fun h => Ne.symm h)
  cases h : List.lookup k l with
  | none =>
    cases h' : List.lookup k l.reverse with
    | none => rfl
    | some v =>
      have hm := lookupMem _ _ _ h'
      have := listLookupOfMemNodup l k v (List.mem_reverse.mp hm) hnd
      rw [h] at this
      cases this
  | some v =>
    exact listLookupOfMemNodup _ k v (List.mem_reverse.mpr (lookupMem _ _ _ h)) hnd'

/-- Every key in an equal-length zip has a first-match lookup result. This is
shared Flapjack proof infrastructure, not a separate HOL port. -/
theorem lookupZipExists {α β : Type} [BEq α] [LawfulBEq α]
    (names : List α) (values : List β) (lengths : names.length = values.length)
    (name : α) (member : name ∈ names) : ∃ value, (names.zip values).lookup name = some value := by
  have keys : (names.zip values).map Prod.fst = names := List.map_fst_zip (by omega)
  have keyMember : name ∈ (names.zip values).map Prod.fst := by simpa [keys] using member
  obtain ⟨entry, entryMember, entryEq⟩ := List.mem_map.mp keyMember
  cases found : (names.zip values).lookup name with
  | none =>
    have absent := List.lookup_eq_none_iff.mp found entry entryMember
    simp [entryEq] at absent
  | some value => exact ⟨value, rfl⟩

/-- Re-exported `LLOOKUP_EQ_EL` (HOL `list$oEL_EQ_EL`): a successful lookup is
the in-range element. -/
@[hol "cakeml/misc/miscScript.sml" "LLOOKUP_EQ_EL" (total_function_inhabitants := [α])]
theorem llookupEqEl {α : Type} [Nonempty α] (xs : List α) (n : Nat) (y : α) :
    llookup xs n = some y ↔ n < xs.length ∧ y = holEl n xs := by
  unfold llookup
  rw [List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨hn, hget⟩
    refine ⟨hn, ?_⟩
    rw [holEl_eq_getElem n xs hn]
    exact hget.symm
  · rintro ⟨hn, hy⟩
    refine ⟨hn, ?_⟩
    rw [holEl_eq_getElem n xs hn] at hy
    exact hy.symm

/-- Re-exported `LLOOKUP_THM` (HOL `list$oEL_THM`): the lookup is the in-range
element and `NONE` outside. -/
@[hol "cakeml/misc/miscScript.sml" "LLOOKUP_THM" (total_function_inhabitants := [α])]
theorem llookupThm {α : Type} [Nonempty α] (xs : List α) (n : Nat) :
    llookup xs n = if n < xs.length then some (holEl n xs) else none := by
  unfold llookup
  by_cases hn : n < xs.length
  · rw [ite_eq_left hn, List.getElem?_eq_getElem hn, holEl_eq_getElem n xs hn]
  · rw [ite_eq_right hn, List.getElem?_eq_none (by omega)]

end Flapjack.Misc
