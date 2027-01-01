module

public import Flapjack.Compiler.Backend.BvlInline.Proofs.ProgramCache
public import Flapjack.Compiler.Backend.BvlInline.Proofs.TickInlineRel
public import Flapjack.Compiler.Backend.BvlInline.RemoveTicks
public import Flapjack.Misc.SetCoe
public import Flapjack.Misc.Sptree.FromAList.Append
public import Mathlib.Data.Set.Disjoint

@[expose] public section

/-! Expression relations preserved by BVL program inlining. -/
namespace Flapjack.Compiler.Backend.BvlInline.Proofs
open Bvl

/-- A traversal maintains the source relation when every input entry is
already present in the source code. This is a proof helper, not a HOL declaration. -/
theorem tickCompileProg_related_of_entries (limit : Nat)
    (program : List (Nat × Nat × Bvl.Exp)) (source : Spt (Nat × Bvl.Exp))
    (cache : Spt (Nat × Bvl.Exp))
    (entries : ∀ name arity body, (name, arity, body) ∈ program →
      sptLookup name source = some (arity, body))
    (compatible : CacheRelated cache source) :
    ∀ key arity body, sptAListLookup key program = some (arity, body) →
      ∃ body', sptAListLookup key (tickCompileProg limit cache program).2 = some (arity, body') ∧
        ExpRel source [body] [body'] := by
  induction program generalizing cache with
  | nil => simp [sptAListLookup]
  | cons entry rest ih =>
    obtain ⟨name, argCount, original⟩ := entry
    let transformed := tickInlineSing cache original
    let nextCache := if mustInline name limit transformed then
      sptInsert name (argCount, transformed) cache else cache
    have rel : ExpRel source [original] [transformed] := by
      simpa [transformed, tickInline, tickInlineList] using
        expRelTickInline cache [original] source compatible
    have entryFound : sptLookup name source = some (argCount, original) :=
      entries name argCount original (by simp)
    have nextCompatible : CacheRelated nextCache source := by
      intro k a body found
      dsimp [nextCache] at found
      split at found
      · by_cases same : k = name
        · subst k
          rw [sptLookup_sptInsert_same] at found
          cases found
          exact ⟨original, entryFound, rel⟩
        · rw [sptLookup_sptInsert_ne name k _ cache same] at found
          exact compatible k a body found
      · exact compatible k a body found
    have restEntries : ∀ name arity body, (name, arity, body) ∈ rest →
        sptLookup name source = some (arity, body) := by
      intro n a b member
      exact entries n a b (List.mem_cons_of_mem _ member)
    have step : tickCompileProg limit cache ((name, argCount, original) :: rest) =
        ((tickCompileProg limit nextCache rest).1,
          (name, argCount, transformed) :: (tickCompileProg limit nextCache rest).2) := by
      simpa [transformed, nextCache] using tickCompileProg_cons limit cache name argCount original rest
    intro key arity body found
    rw [step]
    by_cases same : key = name
    · subst key
      simp [sptAListLookup] at found
      rcases found with ⟨rfl, rfl⟩
      exact ⟨transformed, by simp [sptAListLookup], rel⟩
    · have tailFound : sptAListLookup key rest = some (arity, body) := by
        simpa [sptAListLookup, same] using found
      obtain ⟨body', outputFound, bodyRel⟩ := ih nextCache restEntries nextCompatible key arity body tailFound
      exact ⟨body', by simpa [sptAListLookup, same] using outputFound, bodyRel⟩

/-- Distinct input labels make each member visible to association-list lookup.
This helper has no standalone HOL declaration. -/
theorem sptAListLookup_of_mem_nodup (program : List (Nat × Nat × Bvl.Exp))
    (distinct : (program.map Prod.fst).Nodup) (name arity : Nat) (body : Bvl.Exp)
    (member : (name, arity, body) ∈ program) :
    sptAListLookup name program = some (arity, body) := by
  induction program with
  | nil => simp at member
  | cons entry rest ih =>
    obtain ⟨head, headArity, headBody⟩ := entry
    simp only [List.map_cons, List.nodup_cons] at distinct
    simp only [List.mem_cons] at member
    rcases member with same | member
    · cases same
      simp [sptAListLookup]
    · have different : name ≠ head := by
        intro same
        apply distinct.1
        rw [← same]
        exact List.mem_map.mpr ⟨(name, arity, body), member, rfl⟩
      simpa [sptAListLookup, different] using ih distinct.2 member

/-- Program inlining preserves the expression relation for an input lookup.
The HOL theorem is local; its original proof and inferred types are replayed
in the BVL inlining state-relation probe. -/
@[hol "cakeml/compiler/backend/proofs/bvl_inlineProofScript.sml" "tick_compile_prog_IMP_exp_rel"]
theorem tickCompileProg_related (limit : Nat) (cache : Spt (Nat × Bvl.Exp))
    (program : List (Nat × Nat × Bvl.Exp)) (finalCache : Spt (Nat × Bvl.Exp))
    (output : List (Nat × Nat × Bvl.Exp)) (key arity : Nat) (body : Bvl.Exp)
    (source : Spt (Nat × Bvl.Exp))
    (h : tickCompileProg limit cache program = (finalCache, output) ∧
      sptAListLookup key program = some (arity, body) ∧
      (program.map Prod.fst).Nodup ∧ CacheRelated cache source ∧
      (∀ name, sptDomain source name → name ∉ program.map Prod.fst) ∧
      (∀ name, sptDomain cache name → name ∉ program.map Prod.fst)) :
    ∃ result, sptAListLookup key output = some (arity, result) ∧
      ExpRel (sptUnion source (sptFromAList program)) [body] [result] := by
  rcases h with ⟨run, found, distinct, compatible, sourceFresh, _cacheFresh⟩
  let extended := sptUnion source (sptFromAList program)
  have sub : sptSubspt source extended := sptSubsptUnion source (sptFromAList program)
  have compatible' : CacheRelated cache extended := by
    intro name a v lookup
    obtain ⟨original, sourceFound, related⟩ := compatible name a v lookup
    exact ⟨original, (sptSubsptLookup source extended).1 sub name (a, original) sourceFound,
      subsptExpRel source extended [original] [v] sub related⟩
  have entries : ∀ name a b, (name, a, b) ∈ program →
      sptLookup name extended = some (a, b) := by
    intro name a b member
    have inNames : name ∈ program.map Prod.fst :=
      List.mem_map.mpr ⟨(name, a, b), member, rfl⟩
    have absent : sptLookup name source = none := by
      cases lookup : sptLookup name source with
      | none => rfl
      | some value =>
        have present : sptDomain source name := (sptMem_iff_lookup name source).2 ⟨value, lookup⟩
        exact False.elim (sourceFresh name present inNames)
    dsimp [extended]
    rw [sptLookup_sptUnion, absent, sptLookup_sptFromAList]
    exact sptAListLookup_of_mem_nodup program distinct name a b member
  obtain ⟨result, resultFound, related⟩ :=
    tickCompileProg_related_of_entries limit program extended cache entries compatible' key arity body found
  rw [run] at resultFound
  exact ⟨result, resultFound, related⟩

/- Flapjack helpers: tick removal does not change a size budget. -/
mutual
/-- Tick removal preserves a singleton size budget. -/
theorem isSmallSing_removeTicksSing (limit : Nat) (e : Bvl.Exp) :
    isSmallSing limit (removeTicksSing e) = isSmallSing limit e := by
  cases e with
  | var n => simp [removeTicksSing, isSmallSing]
  | force loc n => simp [removeTicksSing, isSmallSing]
  | tick x =>
    have hx (n : Nat) : isSmallSing n (removeTicksSing x) = isSmallSing n x :=
      isSmallSing_removeTicksSing n x
    simp [removeTicksSing, isSmallSing, hx]
  | raise x =>
    have hx (n : Nat) : isSmallSing n (removeTicksSing x) = isSmallSing n x :=
      isSmallSing_removeTicksSing n x
    simp [removeTicksSing, isSmallSing, hx]
  | «let» xs body =>
    have hxs (n : Nat) : isSmallList n (removeTicksList xs) = isSmallList n xs :=
      isSmallList_removeTicksList n xs
    have hb (n : Nat) : isSmallSing n (removeTicksSing body) = isSmallSing n body :=
      isSmallSing_removeTicksSing n body
    simp [removeTicksSing, isSmallSing, hxs, hb]
  | ifThenElse x y z =>
    have hx (n : Nat) : isSmallSing n (removeTicksSing x) = isSmallSing n x :=
      isSmallSing_removeTicksSing n x
    have hy (n : Nat) : isSmallSing n (removeTicksSing y) = isSmallSing n y :=
      isSmallSing_removeTicksSing n y
    have hz (n : Nat) : isSmallSing n (removeTicksSing z) = isSmallSing n z :=
      isSmallSing_removeTicksSing n z
    simp [removeTicksSing, isSmallSing, hx, hy, hz]
  | handle x y =>
    have hx (n : Nat) : isSmallSing n (removeTicksSing x) = isSmallSing n x :=
      isSmallSing_removeTicksSing n x
    have hy (n : Nat) : isSmallSing n (removeTicksSing y) = isSmallSing n y :=
      isSmallSing_removeTicksSing n y
    simp [removeTicksSing, isSmallSing, hx, hy]
  | op op xs =>
    have hxs (n : Nat) : isSmallList n (removeTicksList xs) = isSmallList n xs :=
      isSmallList_removeTicksList n xs
    simp [removeTicksSing, isSmallSing, hxs]
  | call ticks dest xs =>
    have hxs (n : Nat) : isSmallList n (removeTicksList xs) = isSmallList n xs :=
      isSmallList_removeTicksList n xs
    simp [removeTicksSing, isSmallSing, hxs]
termination_by sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- Flapjack helper: tick removal does not change a list size budget. -/
theorem isSmallList_removeTicksList (limit : Nat) (xs : List Bvl.Exp) :
    isSmallList limit (removeTicksList xs) = isSmallList limit xs := by
  cases xs with
  | nil => simp [removeTicksList, isSmallList]
  | cons x rest =>
    have hx (n : Nat) : isSmallSing n (removeTicksSing x) = isSmallSing n x :=
      isSmallSing_removeTicksSing n x
    have hr (n : Nat) : isSmallList n (removeTicksList rest) = isSmallList n rest :=
      isSmallList_removeTicksList n rest
    simp [removeTicksList, isSmallList, hx, hr]
termination_by sizeOf xs
decreasing_by
  all_goals simp_wf
  all_goals omega
end

/-- Original invariance of the size-budget list traversal under tick removal.
Length note: HOL 7 lines; Lean 3 lines plus the 64-line mutual tick-removal
helper block, 67 lines total (about 9.6x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/proofs/bvl_inlineProofScript.sml" "is_small_aux_remove_ticks"]
theorem is_small_aux_remove_ticks (limit : Nat) (d : List Bvl.Exp) :
    isSmallAux limit (removeTicks d) = isSmallAux limit d := by
  simpa [isSmallAux, removeTicks] using isSmallList_removeTicksList limit d

/- Flapjack helpers: tick removal preserves recursion detection. -/
mutual
/-- Tick removal preserves singleton recursion detection. -/
theorem isRecSing_removeTicksSing (name : Nat) (e : Bvl.Exp) :
    isRecSing name (removeTicksSing e) = isRecSing name e := by
  cases e with
  | var v => simp [removeTicksSing, isRecSing]
  | force loc n => simp [removeTicksSing, isRecSing]
  | tick x =>
    have hx (w : Nat) : isRecSing w (removeTicksSing x) = isRecSing w x :=
      isRecSing_removeTicksSing w x
    simp [removeTicksSing, isRecSing, hx]
  | raise x =>
    have hx (w : Nat) : isRecSing w (removeTicksSing x) = isRecSing w x :=
      isRecSing_removeTicksSing w x
    simp [removeTicksSing, isRecSing, hx]
  | «let» xs body =>
    have hxs (w : Nat) : isRecList w (removeTicksList xs) = isRecList w xs :=
      isRecList_removeTicksList w xs
    have hb (w : Nat) : isRecSing w (removeTicksSing body) = isRecSing w body :=
      isRecSing_removeTicksSing w body
    simp [removeTicksSing, isRecSing, hxs, hb]
  | ifThenElse x y z =>
    have hx (w : Nat) : isRecSing w (removeTicksSing x) = isRecSing w x :=
      isRecSing_removeTicksSing w x
    have hy (w : Nat) : isRecSing w (removeTicksSing y) = isRecSing w y :=
      isRecSing_removeTicksSing w y
    have hz (w : Nat) : isRecSing w (removeTicksSing z) = isRecSing w z :=
      isRecSing_removeTicksSing w z
    simp [removeTicksSing, isRecSing, hx, hy, hz]
  | handle x y =>
    have hx (w : Nat) : isRecSing w (removeTicksSing x) = isRecSing w x :=
      isRecSing_removeTicksSing w x
    have hy (w : Nat) : isRecSing w (removeTicksSing y) = isRecSing w y :=
      isRecSing_removeTicksSing w y
    simp [removeTicksSing, isRecSing, hx, hy]
  | op op xs =>
    have hxs (w : Nat) : isRecList w (removeTicksList xs) = isRecList w xs :=
      isRecList_removeTicksList w xs
    simp [removeTicksSing, isRecSing, hxs]
  | call ticks dest xs =>
    have hxs (w : Nat) : isRecList w (removeTicksList xs) = isRecList w xs :=
      isRecList_removeTicksList w xs
    simp [removeTicksSing, isRecSing, hxs]
termination_by sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- Flapjack helper: tick removal preserves list recursion detection. -/
theorem isRecList_removeTicksList (name : Nat) (xs : List Bvl.Exp) :
    isRecList name (removeTicksList xs) = isRecList name xs := by
  cases xs with
  | nil => simp [removeTicksList, isRecList]
  | cons x rest =>
    have hx (w : Nat) : isRecSing w (removeTicksSing x) = isRecSing w x :=
      isRecSing_removeTicksSing w x
    have hr (w : Nat) : isRecList w (removeTicksList rest) = isRecList w rest :=
      isRecList_removeTicksList w rest
    simp [removeTicksList, isRecList, hx, hr]
termination_by sizeOf xs
decreasing_by
  all_goals simp_wf
  all_goals omega
end

/-- Tick removal preserves the recursion test.
Length note: HOL 7 lines; Lean 3 lines plus the 64-line mutual tick-removal
helper block, 67 lines total (about 9.6x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/proofs/bvl_inlineProofScript.sml" "is_rec_remove_ticks"]
theorem is_rec_remove_ticks (p_1 : Nat) (xs : List Bvl.Exp) :
    isRec p_1 (removeTicks xs) = isRec p_1 xs := by
  simpa [isRec, removeTicks] using isRecList_removeTicksList p_1 xs

/-- Tick removal does not change inlining eligibility after tick inlining.
Length note: HOL 10 lines; Lean 17 lines plus the two 64-line mutual
tick-removal helper blocks, 145 lines total (about 14.5x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/proofs/bvl_inlineProofScript.sml" "must_inline_remove_ticks"]
theorem must_inline_remove_ticks {α : Type} (p1 limit : Nat)
    (cs : Spt (α × Bvl.Exp)) (p2 : Bvl.Exp) :
    mustInline p1 limit
        (@Flapjack.holHd Bvl.Exp ⟨.var 0⟩ (removeTicks (tickInline cs [p2]))) =
      mustInline p1 limit
        (@Flapjack.holHd Bvl.Exp ⟨.var 0⟩ (tickInline cs [p2])) := by
  let d := @Flapjack.holHd Bvl.Exp ⟨.var 0⟩ (tickInline cs [p2])
  have listEq : tickInline cs [p2] = [d] := (HD_tick_inline cs p2).symm
  rw [listEq]
  have hdRemove : @Flapjack.holHd Bvl.Exp ⟨.var 0⟩ (removeTicks [d]) = removeTicksSing d := by
    rw [removeTicksSing_equivalence.1 d]
    simp [Flapjack.holHd]
  rw [hdRemove]
  have hSmall := isSmallSing_removeTicksSing limit d
  have hRec := isRecSing_removeTicksSing p1 d
  simp only [mustInline, isSmall, isRec, isRecList, Bool.or_false, hSmall, hRec,
    Flapjack.holHd]

private theorem lookup_fromAList_none_of_notMem
    (program : List (Nat × Nat × Bvl.Exp)) (key : Nat)
    (fresh : key ∉ program.map Prod.fst) :
    sptLookup key (sptFromAList program) = none := by
  induction program with
  | nil => simp [sptFromAList]
  | cons entry rest ih =>
    obtain ⟨name, arity, body⟩ := entry
    simp only [List.map_cons, List.mem_cons, not_or] at fresh
    by_cases hk : key = name
    · exact False.elim (fresh.1 hk)
    · rw [sptFromAList, sptLookup_sptInsert_ne name key (arity, body) _ hk]
      exact ih fresh.2

private theorem lookup_union_insert_fresh (x : Nat) (y : Nat × Bvl.Exp)
    (program : List (Nat × Nat × Bvl.Exp)) (acc : Spt (Nat × Bvl.Exp))
    (fresh : x ∉ program.map Prod.fst) :
    ∀ key : Nat,
      sptLookup key (sptUnion (sptInsert x y (sptFromAList program)) acc) =
      sptLookup key (sptUnion (sptFromAList program) (sptInsert x y acc)) := by
  intro key
  have absent := lookup_fromAList_none_of_notMem program x fresh
  by_cases hk : key = x
  · subst key
    simp [sptLookup_sptUnion, sptLookup_sptInsert_same, absent]
  · rw [sptLookup_sptUnion, sptLookup_sptUnion,
      sptLookup_sptInsert_ne x key y (sptFromAList program) hk,
      sptLookup_sptInsert_ne x key y acc hk]

/-- Second source rewrite for the inlining relation, moving a fresh cache
insertion across the accumulator union. Length note: HOL 12 lines; Lean 8 lines plus the 13-line
lookup_fromAList_none_of_notMem and 14-line lookup_union_insert_fresh helpers,
35 lines total (about 2.9x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/proofs/bvl_inlineProofScript.sml" "exp_rel_rw" 1077]
theorem exp_rel_rw_hash (x : Nat) (program : List (Nat × Nat × Bvl.Exp))
    (y : Nat × Bvl.Exp) (acc : Spt (Nat × Bvl.Exp))
    (exp exp2 : Bvl.Exp)
    (notMem : x ∉ program.map Prod.fst) :
    ExpRel (sptUnion (sptInsert x y (sptFromAList program)) acc) [exp] [exp2] =
    ExpRel (sptUnion (sptFromAList program) (sptInsert x y acc)) [exp] [exp2] :=
  expRelSwap _ [exp] [exp2] _
    (lookup_union_insert_fresh x y program acc notMem)

/-- Pair first-projection equality is exactly existence of a matching second
component.
Length note: HOL 3 lines; Lean 4 lines (about 1.3x). -/
@[hol "cakeml/compiler/backend/proofs/bvl_inlineProofScript.sml" "FST_EQ_LEMMA"]
theorem fstEqLemma {α β : Type} (x : α × β) (y : α) :
    x.1 = y ↔ ∃ y1 : β, x = (y, y1) := by
  cases x with
  | mk first second => simp

/-- Replacing one union operand by a lookup-equal tree preserves subspt
inclusion of the union. Length note: HOL 4 lines; Lean 13 lines (about 3.3x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/proofs/bvl_inlineProofScript.sml" "subspt_union_lemma"]
theorem subspt_union_lemma {α : Type} (t1 t2 : Spt α) (x : Spt α) (c : Spt α)
    (same : ∀ key : Nat, sptLookup key t1 = sptLookup key t2)
    (sub : sptSubspt x (sptUnion c t1)) :
    sptSubspt x (sptUnion c t2) := by
  rw [sptSubsptLookup] at sub ⊢
  intro key value found
  have h1 := sub key value found
  have ueq : ∀ k : Nat,
      sptLookup k (sptUnion c t1) = sptLookup k (sptUnion c t2) := by
    intro k
    rw [sptLookup_sptUnion, sptLookup_sptUnion, same k]
  rw [ueq key] at h1
  exact h1

/-- Inlining a whole program only adds labels already present in the input
program or its original code cache.
Length note: HOL 10 lines; Lean 51 lines (about 5.1x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/proofs/bvl_inlineProofScript.sml" "tick_inline_all_domain"]
theorem tick_inline_all_domain (limit : Nat) (cs0 : Spt (Nat × Bvl.Exp))
    (in1 : List (Nat × Nat × Bvl.Exp)) (cs1 : Spt (Nat × Bvl.Exp))
    (xs : List (Nat × Nat × Bvl.Exp))
    (run : tickInlineAll limit cs0 in1 [] = (cs1, xs)) :
    Set.Subset {key | sptDomain cs1 key}
      {key | sptDomain cs0 key ∨ key ∈ xs.map Prod.fst} := by
  induction in1 generalizing cs0 cs1 xs with
  | nil =>
    simp only [tickInlineAll] at run
    simp only [Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    intro key hkey
    exact Or.inl hkey
  | cons entry rest ih =>
    obtain ⟨p1, p2, p3⟩ := entry
    let e := tickInlineSing cs0 p3
    let cs1' := if mustInline p1 limit e then sptInsert p1 (p2, e) cs0 else cs0
    have step : tickInlineAll limit cs0 ((p1, p2, p3) :: rest) [] =
        tickInlineAll limit cs1' rest [(p1, p2, e)] := by
      simp [tickInlineAll, e, cs1']
    rw [step] at run
    rw [tickInlineAll_acc] at run
    cases hrest : tickInlineAll limit cs1' rest [] with
    | mk csRest restOut =>
      rw [hrest] at run
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      have hsub := ih cs1' csRest restOut hrest
      intro key hkey
      have keyCases := hsub hkey
      rcases keyCases with hcs1' | hmemRest
      · by_cases huse : mustInline p1 limit e = true
        · have hcs1 : cs1' = sptInsert p1 (p2, e) cs0 := by simp [cs1', huse]
          rw [hcs1] at hcs1'
          change sptMem key (sptInsert p1 (p2, e) cs0) at hcs1'
          rw [sptMem_sptInsert] at hcs1'
          rcases hcs1' with hkeyP | hkey0
          · right
            simp [hkeyP]
          · exact Or.inl hkey0
        · have hfalse : mustInline p1 limit e = false := by
            cases hc : mustInline p1 limit e
            · rfl
            · exact False.elim (huse hc)
          have hcs1 : cs1' = cs0 := by simp [cs1', hfalse]
          left
          simpa [hcs1] using hcs1'
      · right
        simp only [List.map_cons, List.mem_cons]
        exact Or.inr hmemRest

/-- The tick inlining result for an association-list lookup is present with the
same arity and related to the original body through the union of the input
program and accumulator. Length note: HOL 53 lines; Lean 160 lines plus the 13-line
lookup_fromAList_none_of_notMem and 14-line lookup_union_insert_fresh helpers,
187 lines total (about 3.5x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/proofs/bvl_inlineProofScript.sml" "lookup_tick_inline_all"]
theorem lookup_tick_inline_all (cs0 : Spt (Nat × Bvl.Exp))
    (program : List (Nat × Nat × Bvl.Exp)) (acc : Spt (Nat × Bvl.Exp))
    (limit : Nat)
    (premises :
      (∀ k arity v, sptLookup k cs0 = some (arity, v) →
        ∃ exp,
          sptLookup k (sptUnion (sptFromAList program) acc) = some (arity, exp) ∧
          ExpRel (sptUnion (sptFromAList program) acc) [exp] [v]) ∧
      Disjoint {key | key ∈ program.map Prod.fst} (sptDomain cs0) ∧
      Disjoint {key | key ∈ program.map Prod.fst} (sptDomain acc) ∧
      (program.map Prod.fst).Nodup) :
    ∀ k arity exp,
      sptLookup k (sptFromAList program) = some (arity, exp) →
      ∃ exp2,
        sptLookup k (sptFromAList (tickInlineAll limit cs0 program []).2) =
            some (arity, exp2) ∧
          ExpRel (sptUnion (sptFromAList program) acc) [exp] [exp2] := by
  induction program generalizing cs0 acc with
  | nil =>
    intro k arity exp found
    simp [sptFromAList] at found
  | cons entry rest ih =>
    obtain ⟨p1, p2, p3⟩ := entry
    rcases premises with ⟨hsource, hdisj0, hdisjAcc, hnodup⟩
    have hnodup' : p1 ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := by
      simpa using hnodup
    obtain ⟨hfresh, hrestNodup⟩ := hnodup'
    have hsource1 : ∀ k arity v, sptLookup k cs0 = some (arity, v) →
        ∃ exp,
          sptLookup k (sptUnion (sptInsert p1 (p2, p3) (sptFromAList rest)) acc) =
              some (arity, exp) ∧
          ExpRel (sptUnion (sptInsert p1 (p2, p3) (sptFromAList rest)) acc)
            [exp] [v] := by
      simpa only [sptFromAList] using hsource
    let e := tickInlineSing cs0 p3
    let cs1 := if mustInline p1 limit e then sptInsert p1 (p2, e) cs0 else cs0
    let acc' := sptInsert p1 (p2, p3) acc
    let source2 := sptUnion (sptFromAList rest) acc'
    have hstep : (tickInlineAll limit cs0 ((p1, p2, p3) :: rest) []).2 =
        (p1, p2, e) :: (tickInlineAll limit cs1 rest []).2 := by
      have firstStep : tickInlineAll limit cs0 ((p1, p2, p3) :: rest) [] =
          tickInlineAll limit cs1 rest [(p1, p2, e)] := by
        simp [tickInlineAll, e, cs1]
      rw [firstStep, tickInlineAll_acc]
      simp
    have hlookupEq : ∀ key : Nat,
        sptLookup key (sptUnion (sptInsert p1 (p2, p3) (sptFromAList rest)) acc) =
        sptLookup key source2 := by
      intro key
      simpa [source2, acc'] using lookup_union_insert_fresh p1 (p2, p3) rest acc hfresh key
    have hrelEq : ∀ (a b : Bvl.Exp),
        ExpRel (sptUnion (sptInsert p1 (p2, p3) (sptFromAList rest)) acc) [a] [b] =
        ExpRel source2 [a] [b] := by
      intro a b
      simpa [source2, acc'] using exp_rel_rw_hash p1 rest (p2, p3) acc a b hfresh
    have compatible2 : CacheRelated cs0 source2 := by
      intro key arity body found
      obtain ⟨original, sourceFound, rel⟩ := hsource1 key arity body found
      refine ⟨original, ?_, ?_⟩
      · rw [hlookupEq key] at sourceFound
        exact sourceFound
      · rw [hrelEq original body] at rel
        exact rel
    have hdisj0' : Disjoint {key | key ∈ rest.map Prod.fst} (sptDomain cs1) := by
      rw [Set.disjoint_left]
      intro key memRest memCs1
      have not0 : ¬ sptDomain cs0 key := by
        intro h0
        exact (Set.disjoint_left.mp hdisj0) (List.mem_cons_of_mem p1 memRest) h0
      have notP : key ≠ p1 := by
        intro heq
        subst key
        exact hfresh memRest
      by_cases huse : mustInline p1 limit e = true
      · have hcs1 : cs1 = sptInsert p1 (p2, e) cs0 := by simp [cs1, huse]
        rw [hcs1] at memCs1
        change sptMem key (sptInsert p1 (p2, e) cs0) at memCs1
        rw [sptMem_sptInsert] at memCs1
        rcases memCs1 with hk | h0
        · exact notP hk
        · exact not0 h0
      · have hfalse : mustInline p1 limit e = false := by
          cases hc : mustInline p1 limit e
          · rfl
          · exact False.elim (huse hc)
        have hcs1 : cs1 = cs0 := by simp [cs1, hfalse]
        rw [hcs1] at memCs1
        exact not0 memCs1
    have hdisjAcc' : Disjoint {key | key ∈ rest.map Prod.fst} (sptDomain acc') := by
      rw [Set.disjoint_left]
      intro key memRest memAcc
      have notAcc : ¬ sptDomain acc key := by
        intro h0
        exact (Set.disjoint_left.mp hdisjAcc) (List.mem_cons_of_mem p1 memRest) h0
      have notP : key ≠ p1 := by
        intro heq
        subst key
        exact hfresh memRest
      have hacc' : acc' = sptInsert p1 (p2, p3) acc := rfl
      rw [hacc'] at memAcc
      change sptMem key (sptInsert p1 (p2, p3) acc) at memAcc
      rw [sptMem_sptInsert] at memAcc
      rcases memAcc with hk | h0
      · exact notP hk
      · exact notAcc h0
    have hsourceRest : ∀ k arity v, sptLookup k cs1 = some (arity, v) →
        ∃ exp, sptLookup k source2 = some (arity, exp) ∧
          ExpRel source2 [exp] [v] := by
      intro k arity v found
      by_cases huse : mustInline p1 limit e = true
      · have hcs1 : cs1 = sptInsert p1 (p2, e) cs0 := by simp [cs1, huse]
        rw [hcs1] at found
        by_cases hk : k = p1
        · subst k
          rw [sptLookup_sptInsert_same] at found
          simp only [Option.some.injEq, Prod.mk.injEq] at found
          obtain ⟨rfl, rfl⟩ := found
          refine ⟨p3, ?_, ?_⟩
          · have absent := lookup_fromAList_none_of_notMem rest p1 hfresh
            simp [source2, acc', sptLookup_sptUnion, absent,
              sptLookup_sptInsert_same]
          · have hrel := expRelTickInline cs0 [p3] source2 compatible2
            simpa [e, tickInline, tickInlineList] using hrel
        · rw [sptLookup_sptInsert_ne p1 k (p2, e) cs0 hk] at found
          exact compatible2 k arity v found
      · have hfalse : mustInline p1 limit e = false := by
          cases hc : mustInline p1 limit e
          · rfl
          · exact False.elim (huse hc)
        have hcs1 : cs1 = cs0 := by simp [cs1, hfalse]
        rw [hcs1] at found
        exact compatible2 k arity v found
    intro k arity exp found
    by_cases hk : k = p1
    · subst k
      rw [sptFromAList] at found
      rw [sptLookup_sptInsert_same] at found
      simp only [Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl⟩ := found
      refine ⟨e, ?_, ?_⟩
      · rw [hstep]
        rw [sptFromAList]
        rw [sptLookup_sptInsert_same]
      · have hrel := expRelTickInline cs0 [p3] source2 compatible2
        have hrel2 : ExpRel source2 [p3] [e] := by
          simpa [e, tickInline, tickInlineList] using hrel
        have hrel1 := Eq.mp (hrelEq p3 e).symm hrel2
        simpa only [sptFromAList] using hrel1
    · rw [sptFromAList] at found
      rw [sptLookup_sptInsert_ne p1 k (p2, p3) (sptFromAList rest) hk] at found
      obtain ⟨exp2, outFound, rel2⟩ :=
        ih cs1 acc' ⟨hsourceRest, hdisj0', hdisjAcc', hrestNodup⟩ k arity exp found
      refine ⟨exp2, ?_, ?_⟩
      · rw [hstep]
        rw [sptFromAList]
        rw [sptLookup_sptInsert_ne p1 k (p2, e)
          (sptFromAList (tickInlineAll limit cs1 rest []).2) hk]
        exact outFound
      · have rel1 := Eq.mp (hrelEq exp exp2).symm rel2
        simpa only [sptFromAList] using rel1

/-- The inlining traversal keeps the cache contained in the association-list
image of its accumulated output program.
Length note: HOL 15 lines; Lean 106 lines plus the 13-line
lookup_fromAList_none_of_notMem helper, 119 lines total (about 7.9x, disclosed
over 2x). -/
@[hol "cakeml/compiler/backend/proofs/bvl_inlineProofScript.sml" "subspt_tick_inline"]
theorem subspt_tick_inline (program : List (Nat × Nat × Bvl.Exp))
    (cs : Spt (Nat × Bvl.Exp)) (aux : List (Nat × Nat × Bvl.Exp))
    (limit : Nat)
    (premises :
      sptSubspt cs (sptFromAList aux.reverse) ∧
      (∀ x ∈ program, ¬ sptDomain cs x.1) ∧
      (program.map Prod.fst ++ aux.map Prod.fst).Nodup) :
    sptSubspt (tickInlineAll limit cs program aux).1
      (sptFromAList (tickInlineAll limit cs program aux).2) := by
  induction program generalizing cs aux with
  | nil =>
    rcases premises with ⟨hsub, _, _⟩
    simp only [tickInlineAll]
    exact hsub
  | cons entry rest ih =>
    obtain ⟨name, arity, body⟩ := entry
    rcases premises with ⟨hsub, hEVERY, hnodup⟩
    have hnodup' : name ∉ rest.map Prod.fst ++ aux.map Prod.fst ∧
        (rest.map Prod.fst ++ aux.map Prod.fst).Nodup := by
      simpa [List.map_cons] using hnodup
    obtain ⟨hnameCombined, hrestCombined⟩ := hnodup'
    have hnameRest : name ∉ rest.map Prod.fst := by
      intro h
      exact hnameCombined (List.mem_append.mpr (Or.inl h))
    have hnameAux : name ∉ aux.map Prod.fst := by
      intro h
      exact hnameCombined (List.mem_append.mpr (Or.inr h))
    obtain ⟨hrestNodup, hAuxNodup, hdisjRestAux⟩ :=
      List.nodup_append.mp hrestCombined
    let e := tickInlineSing cs body
    let cs' := if mustInline name limit e then sptInsert name (arity, e) cs else cs
    let aux' := (name, arity, e) :: aux
    have hA' : sptSubspt cs' (sptFromAList aux'.reverse) := by
      by_cases huse : mustInline name limit e = true
      · have hcs' : cs' = sptInsert name (arity, e) cs := by simp [cs', huse]
        rw [hcs']
        have hrev : aux'.reverse = aux.reverse ++ [(name, arity, e)] := by
          simp [aux']
        rw [hrev, sptFromAList_append]
        simp only [sptFromAList]
        rw [sptSubsptLookup]
        intro key value found
        by_cases hk : key = name
        · subst key
          rw [sptLookup_sptInsert_same] at found
          simp only [Option.some.injEq] at found
          subst value
          have absent : sptLookup name (sptFromAList aux.reverse) = none := by
            apply lookup_fromAList_none_of_notMem aux.reverse name
            simpa [List.map_reverse] using hnameAux
          rw [sptLookup_sptUnion, absent]
          simpa using sptLookup_sptInsert_same name (arity, e) (.ln : Spt (Nat × Bvl.Exp))
        · rw [sptLookup_sptInsert_ne name key (arity, e) cs hk] at found
          have hsubFound := (sptSubsptLookup cs (sptFromAList aux.reverse)).mp hsub
            key value found
          rw [sptLookup_sptUnion, hsubFound]
      · have hfalse : mustInline name limit e = false := by
          cases hc : mustInline name limit e
          · rfl
          · exact False.elim (huse hc)
        have hcs' : cs' = cs := by simp [cs', hfalse]
        rw [hcs']
        have hrev : aux'.reverse = aux.reverse ++ [(name, arity, e)] := by
          simp [aux']
        rw [hrev, sptFromAList_append]
        simp only [sptFromAList]
        exact sptSubsptTrans cs (sptFromAList aux.reverse) _ ⟨hsub, sptSubsptUnion _ _⟩
    have hB' : ∀ x ∈ rest, ¬ sptDomain cs' x.1 := by
      intro x hx
      have not0 : ¬ sptDomain cs x.1 :=
        hEVERY x (List.mem_cons_of_mem _ hx)
      have hxmap : x.1 ∈ rest.map Prod.fst := List.mem_map.mpr ⟨x, hx, rfl⟩
      have notName : x.1 ≠ name := by
        intro heq
        exact hnameRest (heq ▸ hxmap)
      by_cases huse : mustInline name limit e = true
      · have hcs' : cs' = sptInsert name (arity, e) cs := by simp [cs', huse]
        intro hmem
        rw [hcs'] at hmem
        change sptMem x.1 (sptInsert name (arity, e) cs) at hmem
        rw [sptMem_sptInsert] at hmem
        rcases hmem with hxname | hxcs
        · exact notName hxname
        · exact not0 hxcs
      · have hfalse : mustInline name limit e = false := by
          cases hc : mustInline name limit e
          · rfl
          · exact False.elim (huse hc)
        have hcs' : cs' = cs := by simp [cs', hfalse]
        intro hmem
        rw [hcs'] at hmem
        exact not0 hmem
    have hC' : (rest.map Prod.fst ++ aux'.map Prod.fst).Nodup := by
      simp only [aux', List.map_cons]
      rw [List.nodup_append]
      refine ⟨hrestNodup, List.nodup_cons.mpr ⟨hnameAux, hAuxNodup⟩, ?_⟩
      intro a haRest b hb
      rcases List.mem_cons.mp hb with rfl | hbAux
      · intro hab
        exact hnameRest (hab ▸ haRest)
      · exact hdisjRestAux a haRest b hbAux
    have step : tickInlineAll limit cs ((name, arity, body) :: rest) aux =
        tickInlineAll limit cs' rest aux' := by
      simp [tickInlineAll, e, cs', aux']
    rw [step]
    exact ih cs' aux' ⟨hA', hB', hC'⟩

end Flapjack.Compiler.Backend.BvlInline.Proofs
