module

public import Flapjack.Pancake.Semantics.LoopSemStateExact
public import Flapjack.HolRef

@[expose] public section

namespace Flapjack.Misc.SptreeAlistInsertReverse
open Flapjack

/-- Flapjack inline native paired-list append identity. Equal prefix lengths
are necessary because original alist_insert truncates at the shorter list. -/
private theorem appendInsert {α : Type} (keys : List Nat) (values : List α)
    (moreKeys : List Nat) (moreValues : List α) (tree : Spt α)
    (lengths : keys.length=values.length) :
    LoopSemStateFiniteExact.sptAlistInsert (keys++moreKeys) (values++moreValues) tree =
    LoopSemStateFiniteExact.sptAlistInsert keys values
      (LoopSemStateFiniteExact.sptAlistInsert moreKeys moreValues tree) := by
  induction keys generalizing values with
  | nil =>
    cases values with
    | nil => rfl
    | cons value values => simp at lengths
  | cons key keys ih =>
    cases values with
    | nil => simp at lengths
    | cons value values =>
      have tailLength : keys.length=values.length := by simpa using lengths
      simp only [List.cons_append,LoopSemStateFiniteExact.sptAlistInsert,ih values tailLength]

/-- Flapjack inline pull-insert law from literal native insert_swap, valid on
all trees including malformed ones. The key is absent from the inserted list. -/
private theorem pullInsert {α : Type} (keys : List Nat) (values : List α)
    (key : Nat) (value : α) (tree : Spt α) (absent : key ∉ keys) :
    LoopSemStateFiniteExact.sptAlistInsert keys values (sptInsert key value tree) =
    sptInsert key value (LoopSemStateFiniteExact.sptAlistInsert keys values tree) := by
  induction keys generalizing values with
  | nil => rfl
  | cons head keys ih =>
    cases values with
    | nil => rfl
    | cons first values =>
      have fresh : key≠head ∧ key∉keys := by simpa using absent
      simp only [LoopSemStateFiniteExact.sptAlistInsert,ih values fresh.2]
      exact sptInsert_swap head key first value _ (Ne.symm fresh.1)

/-- Full original arbitrary native-tree reversal law4086–4096. The generic
payload, distinct-key and equal-length guards are retained; no well-formedness
hypothesis is added. Native insertion uses the reviewed constructor carrier. -/
@[hol "cakeml/misc/miscScript.sml" "alist_insert_REVERSE"]
theorem alistInsertReverse {α : Type} (keys : List Nat) (values : List α) (tree : Spt α)
    (distinct : keys.Nodup) (lengths : keys.length=values.length) :
    LoopSemStateFiniteExact.sptAlistInsert keys.reverse values.reverse tree =
    LoopSemStateFiniteExact.sptAlistInsert keys values tree := by
  induction keys generalizing values tree with
  | nil =>
    cases values with
    | nil => rfl
    | cons value values => simp at lengths
  | cons key keys ih =>
    cases values with
    | nil => simp at lengths
    | cons value values =>
      have parts : key∉keys ∧ keys.Nodup := by simpa using distinct
      have tailLength : keys.length=values.length := by simpa using lengths
      rw [List.reverse_cons,List.reverse_cons,
        appendInsert keys.reverse values.reverse [key] [value] tree (by simpa using tailLength)]
      simp only [LoopSemStateFiniteExact.sptAlistInsert]
      rw [ih values (sptInsert key value tree) parts.2 tailLength]
      exact pullInsert keys values key value tree parts.1

/-- Original `alist_insert_ALL_DISTINCT` (`miscScript.sml:4097-4119`): inserting a
    distinct key list and an equally long value list agrees with inserting the two
    projections of any permutation of the zipped pair list.  The three original
    conjunction premises are kept as separate hypotheses, and the induction is
    HOL's `alist_insert_ind` rendered as structural recursion on `xs` with the
    value list and the permutation list generalised.  Length note: about 2.6x the
    22-line HOL proof; the extra lines are the explicit `append_of_mem` /
    `perm_middle` /
    `cons_inv` decomposition and the membership side condition that HOL's
    `PERM_CONS_EQ_APPEND` and `metis_tac` collapse. -/
@[hol "cakeml/misc/miscScript.sml" "alist_insert_ALL_DISTINCT"]
theorem alistInsertAllDistinct {α : Type} (xs : List Nat) (ys : List α) (t : Spt α)
    (ls : List (Nat × α)) (distinct : xs.Nodup) (lengths : xs.length = ys.length)
    (perm : ls.Perm (xs.zip ys)) :
    LoopSemStateFiniteExact.sptAlistInsert xs ys t =
    LoopSemStateFiniteExact.sptAlistInsert (ls.map Prod.fst) (ls.map Prod.snd) t := by
  induction xs generalizing ys ls with
  | nil =>
      cases ys with
      | nil =>
          have hls : ls = [] := by
            have hp : ls.Perm [] := by simpa using perm
            exact hp.eq_nil
          subst hls
          simp [LoopSemStateFiniteExact.sptAlistInsert]
      | cons y ys' => simp at lengths
  | cons x xs ih =>
      cases ys with
      | nil => simp at lengths
      | cons y ys' =>
          have hlen : xs.length = ys'.length := by simpa using lengths
          have hmem : (x, y) ∈ ls := perm.symm.subset (by simp)
          obtain ⟨M, N, hls⟩ := List.append_of_mem hmem
          have hperm' : List.Perm ((x, y) :: xs.zip ys') (M ++ (x, y) :: N) :=
            hls ▸ perm.symm
          have hperm : List.Perm (xs.zip ys') (M ++ N) :=
            (hperm'.trans List.perm_middle).cons_inv
          have hnotmem : x ∉ M.map Prod.fst := by
            intro hx
            have hx' : x ∈ (M ++ N).map Prod.fst := by
              rw [List.map_append]
              exact List.mem_append_left _ hx
            have hmap : ((M ++ N).map Prod.fst).Perm xs := by
              have hp := hperm.map Prod.fst
              rw [List.map_fst_zip (l₁ := xs) (l₂ := ys') (by omega)] at hp
              exact hp.symm
            exact (List.nodup_cons.mp distinct).1 (hmap.subset hx')
          subst hls
          simp only [List.map_append, List.map_cons]
          rw [appendInsert (M.map Prod.fst) (M.map Prod.snd) (x :: N.map Prod.fst)
              (y :: N.map Prod.snd) t (by simp)]
          simp only [LoopSemStateFiniteExact.sptAlistInsert]
          rw [pullInsert (M.map Prod.fst) (M.map Prod.snd) x y _ hnotmem]
          congr 1
          rw [ih ys' (M ++ N) (List.nodup_cons.mp distinct).2 hlen hperm.symm]
          simp only [List.map_append]
          rw [appendInsert (M.map Prod.fst) (M.map Prod.snd) (N.map Prod.fst)
              (N.map Prod.snd) t (by simp)]

end Flapjack.Misc.SptreeAlistInsertReverse
