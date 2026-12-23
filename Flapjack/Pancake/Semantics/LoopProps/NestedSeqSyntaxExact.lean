module

public import Flapjack.Pancake.Semantics.LoopProps.NestedSeqExact
public import Flapjack.Pancake.Semantics.LoopProps.CutSets

@[expose] public section

/-!
# loopProps `survives`/`cut_sets` `nested_seq` lemmas and friends

Counterparts of `cakeml/pancake/semantics/loopPropsScript.sml`'s
`survives_nested_seq_intro` (719), `nested_assigns_survives` (729),
`cut_sets_nested_seq` (767), `lookup_alist_insert_any` (321) and
`evaluate_tail_calls_eqs` (74) over the exact carriers (bead `flapjack-pxgp.15`).
-/

namespace Flapjack

/-- HOL `alist$ALOOKUP` (`ALOOKUP [] q = NONE`,
    `ALOOKUP ((x,y)::t) q = if x = q then SOME y else ALOOKUP t q`).  HOL library,
    no tag. -/
def holAlookup {α β : Type} [DecidableEq α] : List (α × β) → α → Option β
  | [], _ => none
  | (x, y) :: t, q => if x = q then some y else holAlookup t q

/-- Flapjack list infrastructure: the `ALOOKUP` value at a present key is the
second component of the unique entry carrying that key. Shared by the
`pan_to_crep` and `pan_simp` ports; no separate HOL declaration is claimed. -/
theorem holAlookup_snd_eq_of_mem_name {α β : Type} [DecidableEq α] :
    ∀ (entries : List (α × β)) (key : α) (value : β) (entry : α × β),
      holAlookup entries key = some value →
      (entries.map Prod.fst).Nodup →
      entry ∈ entries → entry.1 = key → entry.2 = value
  | [], _, _, _, hlookup, _, hmem, _ => by simp at hmem
  | (k, v) :: t, key, value, entry, hlookup, hdistinct, hmem, hname => by
      simp only [List.map_cons, List.nodup_cons] at hdistinct
      simp only [holAlookup] at hlookup
      rcases List.mem_cons.mp hmem with hentry | hentry
      · subst hentry
        simp only at hname
        by_cases hk : k = key
        · have hv : v = value :=
            Option.some.inj (by simpa only [hk, ite_true] using hlookup)
          subst hname
          exact hv
        · exact absurd hname hk
      · by_cases hk : k = key
        · exfalso
          exact hdistinct.1 (List.mem_map.mpr ⟨entry, hentry, hname.trans hk.symm⟩)
        · simp only [hk, ite_false] at hlookup
          exact holAlookup_snd_eq_of_mem_name t key value entry hlookup hdistinct.2 hentry hname

/-- Exact HOL `alookup_el_pair_eq_el`
    (`cakeml/pancake/proofs/crep_to_loopProofScript.sml:...`): a distinct-keyed
    program whose `start` entry carries the empty parameter list and payload
    `cp` has that payload at the index whose key is `start`.

    HOL `EL` is the total `holEl` rendering (`total_function_inhabitants`
    records the `Nonempty` instances the total function needs on its element
    type `α × (List β × γ)`, discharged here from `α` and `γ`), `ALOOKUP` is
    the shared untagged `holAlookup` infrastructure, and `ALL_DISTINCT (MAP
    FST prog)` is `(prog.map Prod.fst).Nodup`. `DecidableEq α` encodes HOL's
    equality in the lookup. The four premises keep HOL's order and shape. -/
@[hol "cakeml/pancake/proofs/crep_to_loopProofScript.sml" "alookup_el_pair_eq_el"
  (total_function_inhabitants := [α, γ])]
theorem alookupElPairEqEl {α β γ : Type} [DecidableEq α] [Nonempty α] [Nonempty γ]
    (prog : List (α × (List β × γ))) (start : α) (cp : γ) (n : Nat)
    (h : holEl n prog = (start, [], (holEl n prog).2.2) ∧
      (prog.map Prod.fst).Nodup ∧ n < prog.length ∧
      holAlookup prog start = some ([], cp)) :
    holEl n prog = (start, [], cp) := by
  obtain ⟨hshape, hdistinct, hbound, halookup⟩ := h
  rw [holEl_eq_getElem n prog hbound] at hshape ⊢
  have hmem : prog[n]'hbound ∈ prog := List.getElem_mem hbound
  have hname : (prog[n]'hbound).1 = start := congrArg Prod.fst hshape
  have hsnd := holAlookup_snd_eq_of_mem_name prog start ([], cp) (prog[n]'hbound)
    halookup hdistinct hmem hname
  rw [← hname, ← hsnd]

variable {width : Nat} [NeZero width]

/-- Exact HOL `survives_nested_seq_intro` (`loopPropsScript.sml:719-723`). -/
@[hol "cakeml/pancake/semantics/loopPropsScript.sml" "survives_nested_seq_intro"
  (words_as_type_indexed_bitvec)]
theorem survives_nested_seq_intro :
    ∀ (p q : List (HolLoopProg width)) (n : Nat),
      survivesHOLExact n (loopNestedSeqHOL p) = true ∧
      survivesHOLExact n (loopNestedSeqHOL q) = true →
      survivesHOLExact n (loopNestedSeqHOL (p ++ q)) = true
  | [], q, n, ⟨_, hq⟩ => hq
  | c :: p, q, n, ⟨hp, hq⟩ => by
      simp only [List.cons_append, loopNestedSeqHOL, survivesHOLExact, Bool.and_eq_true] at hp ⊢
      exact ⟨hp.1, survives_nested_seq_intro p q n ⟨hp.2, hq⟩⟩

/-- Exact HOL `nested_assigns_survives` (`loopPropsScript.sml:729-732`). -/
@[hol "cakeml/pancake/semantics/loopPropsScript.sml" "nested_assigns_survives"
  (words_as_type_indexed_bitvec)]
theorem nested_assigns_survives :
    ∀ (xs : List Nat) (ys : List (HolLoopExp width)) (n : Nat),
      xs.length = ys.length →
      survivesHOLExact n (loopNestedSeqHOL (List.zipWith HolLoopProg.assign xs ys)) = true
  | [], [], _, _ => by simp [loopNestedSeqHOL, survivesHOLExact]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: xs, y :: ys, n, h => by
      simp only [List.zipWith_cons_cons, loopNestedSeqHOL, survivesHOLExact, Bool.true_and]
      exact nested_assigns_survives xs ys n (by simpa using h)

/-- Exact HOL `cut_sets_nested_seq` (`loopPropsScript.sml:767-769`). -/
@[hol "cakeml/pancake/semantics/loopPropsScript.sml" "cut_sets_nested_seq"
  (words_as_type_indexed_bitvec)]
theorem cut_sets_nested_seq :
    ∀ (p q : List (HolLoopProg width)) (l : NumSet),
      cutSetsHOL l (loopNestedSeqHOL (p ++ q)) =
        cutSetsHOL (cutSetsHOL l (loopNestedSeqHOL p)) (loopNestedSeqHOL q)
  | [], q, l => by simp [loopNestedSeqHOL, cutSetsHOL]
  | c :: p, q, l => by
      simp only [List.cons_append, loopNestedSeqHOL, cutSetsHOL]
      exact cut_sets_nested_seq p q (cutSetsHOL l c)

/-- Exact HOL `lookup_alist_insert_any` (`loopPropsScript.sml:321-325`):
    `lookup n (alist_insert xs ys t) = case ALOOKUP (ZIP (xs,ys)) n of
      NONE => lookup n t | SOME v => SOME v`.  HOL `ZIP` truncates to the shorter
    list exactly as `List.zip`. -/
@[hol "cakeml/pancake/semantics/loopPropsScript.sml" "lookup_alist_insert_any"]
theorem lookup_alist_insert_any {α : Type} :
    ∀ (n : Nat) (xs : List Nat) (ys : List α) (t : Spt α),
      sptLookup n (LoopSemStateFiniteExact.sptAlistInsert xs ys t) =
        match holAlookup (xs.zip ys) n with
        | none => sptLookup n t
        | some v => some v
  | n, [], _, t => by simp [LoopSemStateFiniteExact.sptAlistInsert, holAlookup]
  | n, _ :: _, [], t => by simp [LoopSemStateFiniteExact.sptAlistInsert, holAlookup]
  | n, x :: xs, y :: ys, t => by
      simp only [LoopSemStateFiniteExact.sptAlistInsert, List.zip_cons_cons, holAlookup]
      rw [sptLookup_sptInsert]
      by_cases h : n = x
      · subst h; simp
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; exact lookup_alist_insert_any n xs ys t

namespace LoopPropsNestedSeqSyntaxFiniteSupport

/-- Local same-module witness for the canonical finite-support
`LoopSemStateFiniteExact` carrier used by the `fmap_as_finite_support := [globals]`
qualified `evaluate_tail_calls_eqs` port in this module (re-exports the checked
witness of `Flapjack/Pancake/Semantics/LoopSemStateExact.lean`). -/
theorem holFmapAsFiniteSupportWitness {width : Nat} [NeZero width] {F : Type} :
    (∀ (state : LoopSemStateBroad width F) (h : state.FiniteSupport),
        (LoopSemStateBroad.ofBroad state h).toBroad = state) ∧
    (∀ state : LoopSemStateFiniteExact width F,
        LoopSemStateBroad.ofBroad state.toBroad state.toBroad_finiteSupport = state) :=
  Flapjack.LoopSemStateFiniteExact.holFmapAsFiniteSupportWitness

end LoopPropsNestedSeqSyntaxFiniteSupport

namespace LoopSemStateFiniteExact

variable {F : Type}

/-- Exact HOL `evaluate_tail_calls_eqs` (`loopPropsScript.sml:74-78`):
    `!f t lc x. find_code (SOME f) ([]:'a word_loc list) t.code = SOME x ==>
      evaluate ((Call NONE (SOME f) [] NONE), t) =
      evaluate (Call NONE (SOME f) [] NONE, t with locals := lc)`. -/
@[hol "cakeml/pancake/semantics/loopPropsScript.sml" "evaluate_tail_calls_eqs"
  (fmap_as_finite_support := [globals]) (words_as_type_indexed_bitvec)]
theorem evaluate_tail_calls_eqs (f : Nat) (t : LoopSemStateFiniteExact width F)
    (lc : Spt (WordLocW width)) (x : Spt (WordLocW width) × HolLoopProg width)
    (h : findCode (some f) ([] : List (WordLocW width)) t.code = some x) :
    evaluate (.call none (some f) [] none) t =
      evaluate (.call none (some f) [] none) { t with locals := lc } := by
  rw [evaluate, evaluate]
  simp only [getVars]
  cases x with
  | mk env prog =>
    simp only [h]
    rfl

end LoopSemStateFiniteExact

end Flapjack
