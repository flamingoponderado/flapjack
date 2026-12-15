module

public import Flapjack.Pancake.Semantics.LoopProps.CompSyntaxOk
public import Flapjack.Misc.Sptree.UnionAlgebra
public import Flapjack.Pancake.Semantics.LoopProps.NestedSeqSyntaxExact
public import Flapjack.Pancake.CrepToLoop.Proofs.CompExpLeTmpDomain

@[expose] public section

/-!
# loopProps `comp_syntax_ok` lemmas

Counterparts of `cakeml/pancake/semantics/loopPropsScript.sml`'s
`comp_syn_ok_seq2` (739), `comp_syn_ok_nested_seq` (748),
`comp_syn_ok_nested_seq2` (757), `cut_sets_union_domain_subset` (810),
`cut_sets_union_domain_union` (820), `comp_syn_impl_cut_sets_subspt` (831) and
`comp_syn_cut_sets_mem_domain` (841) over the exact `compSyntaxOkHOL`,
`cutSetsHOL` and `loopNestedSeqHOL` (bead `flapjack-pxgp.16`).  HOL's `bool`
`comp_syntax_ok` is `compSyntaxOkHOL … = true`; `domain` is `sptDomain`/`sptMem`.
-/

namespace Flapjack

variable {width : Nat} [NeZero width]

theorem holPropBool_eq_true (p : Prop) : holPropBool p = true ↔ p := by
  unfold holPropBool; by_cases h : p <;> simp [h]

theorem sptMem_sptInsert_of (k key : Nat) (v : α) (t : Spt α) (h : sptMem k t) :
    sptMem k (sptInsert key v t) := by
  unfold sptMem sptDomain at *
  rw [sptLookup_sptInsert]; split <;> simp_all

theorem sptMem_sptListInsert_of (k : Nat) (keys : List Nat) (t : NumSet) (h : sptMem k t) :
    sptMem k (sptListInsert keys t) := sptListInsert_mono k keys t h

/-- Exact HOL `comp_syn_ok_seq2` (`loopPropsScript.sml:739-741`). -/
@[hol "cakeml/pancake/semantics/loopPropsScript.sml" "comp_syn_ok_seq2"
  (words_as_type_indexed_bitvec)]
theorem comp_syn_ok_seq2 :
    ∀ (l : NumSet) (p q : HolLoopProg width),
      compSyntaxOkHOL l p = true ∧ compSyntaxOkHOL (cutSetsHOL l p) q = true →
      compSyntaxOkHOL l (.seq p q) = true := by
  intro l p q ⟨hp, hq⟩
  rw [compSyntaxOkHOL]; simp [hp, hq]

/-- Exact HOL `comp_syn_ok_nested_seq` (`loopPropsScript.sml:748-751`). -/
@[hol "cakeml/pancake/semantics/loopPropsScript.sml" "comp_syn_ok_nested_seq"
  (words_as_type_indexed_bitvec)]
theorem comp_syn_ok_nested_seq :
    ∀ (p q : List (HolLoopProg width)) (l : NumSet),
      compSyntaxOkHOL l (loopNestedSeqHOL p) = true ∧
      compSyntaxOkHOL (cutSetsHOL l (loopNestedSeqHOL p)) (loopNestedSeqHOL q) = true →
      compSyntaxOkHOL l (loopNestedSeqHOL (p ++ q)) = true
  | [], q, l, ⟨_, hq⟩ => by simpa [loopNestedSeqHOL, cutSetsHOL] using hq
  | c :: p, q, l, ⟨hp, hq⟩ => by
      simp only [List.cons_append, loopNestedSeqHOL]
      rw [loopNestedSeqHOL] at hp
      rw [compSyntaxOkHOL, Bool.and_eq_true] at hp ⊢
      refine ⟨hp.1, comp_syn_ok_nested_seq p q (cutSetsHOL l c) ⟨hp.2, ?_⟩⟩
      simpa [loopNestedSeqHOL, cutSetsHOL] using hq

/-- Exact HOL `comp_syn_ok_nested_seq2` (`loopPropsScript.sml:757-760`). -/
@[hol "cakeml/pancake/semantics/loopPropsScript.sml" "comp_syn_ok_nested_seq2"
  (words_as_type_indexed_bitvec)]
theorem comp_syn_ok_nested_seq2 :
    ∀ (p q : List (HolLoopProg width)) (l : NumSet),
      compSyntaxOkHOL l (loopNestedSeqHOL (p ++ q)) = true →
      compSyntaxOkHOL l (loopNestedSeqHOL p) = true ∧
      compSyntaxOkHOL (cutSetsHOL l (loopNestedSeqHOL p)) (loopNestedSeqHOL q) = true
  | [], q, l, h => by
      refine ⟨by simp [loopNestedSeqHOL, compSyntaxOkHOL], ?_⟩
      simpa [loopNestedSeqHOL, cutSetsHOL] using h
  | c :: p, q, l, h => by
      simp only [List.cons_append, loopNestedSeqHOL] at h
      rw [compSyntaxOkHOL, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := comp_syn_ok_nested_seq2 p q (cutSetsHOL l c) h.2
      refine ⟨?_, ?_⟩
      · rw [loopNestedSeqHOL, compSyntaxOkHOL, Bool.and_eq_true]; exact ⟨h.1, h1⟩
      · simpa [loopNestedSeqHOL, cutSetsHOL] using h2

theorem compSyntaxOk_cut_sets_mono :
    ∀ (p : HolLoopProg width) (l : NumSet), compSyntaxOkHOL l p = true →
      ∀ k, sptMem k l → sptMem k (cutSetsHOL l p) := by
  intro p l h k hk
  fun_induction cutSetsHOL l p generalizing k with
  | _ =>
      simp_all only [compSyntaxOkHOL, Bool.and_eq_true, holPropBool_eq_true] <;>
      grind only [cutSetsHOL, sptMem_sptInsert_of, sptMem_sptListInsert_of]

/-- Exact HOL `cut_sets_union_domain_subset` (`loopPropsScript.sml:810-812`). -/
@[hol "cakeml/pancake/semantics/loopPropsScript.sml" "cut_sets_union_domain_subset"
  (words_as_type_indexed_bitvec)]
theorem cut_sets_union_domain_subset :
    ∀ (p : HolLoopProg width) (l : NumSet), compSyntaxOkHOL l p = true →
      ∀ k, sptDomain l k → sptDomain (cutSetsHOL l p) k :=
  fun p l h k hk => compSyntaxOk_cut_sets_mono p l h k hk

/-- Exact HOL `cut_sets_union_domain_union` (`loopPropsScript.sml:820-822`):
    `?l'. domain (cut_sets l p) = domain l ∪ domain l'`; set union as the
    pointwise disjunction of the `sptDomain` predicates. -/
@[hol "cakeml/pancake/semantics/loopPropsScript.sml" "cut_sets_union_domain_union"
  (words_as_type_indexed_bitvec)]
theorem cut_sets_union_domain_union :
    ∀ (p : HolLoopProg width) (l : NumSet), compSyntaxOkHOL l p = true →
      ∃ l' : NumSet, sptDomain (cutSetsHOL l p) = fun k => sptDomain l k ∨ sptDomain l' k := by
  intro p l h
  refine ⟨cutSetsHOL l p, ?_⟩
  funext k
  apply propext
  constructor
  · intro hk; exact Or.inr hk
  · intro hk; rcases hk with hk | hk
    · exact compSyntaxOk_cut_sets_mono p l h k hk
    · exact hk

/-- Exact HOL `comp_syn_cut_sets_mem_domain` (`loopPropsScript.sml:841-844`). -/
@[hol "cakeml/pancake/semantics/loopPropsScript.sml" "comp_syn_cut_sets_mem_domain"
  (words_as_type_indexed_bitvec)]
theorem comp_syn_cut_sets_mem_domain :
    ∀ (p : HolLoopProg width) (l : NumSet) (n : Nat),
      compSyntaxOkHOL l p = true ∧ sptMem n l → sptMem n (cutSetsHOL l p) :=
  fun p l n ⟨h, hn⟩ => compSyntaxOk_cut_sets_mono p l h n hn

/-- Exact HOL `comp_syn_impl_cut_sets_subspt` (`loopPropsScript.sml:831-833`):
    `comp_syntax_ok l p ==> subspt l (cut_sets l p)`, with `subspt` the reviewed
    `sptSubspt`. -/
@[hol "cakeml/pancake/semantics/loopPropsScript.sml" "comp_syn_impl_cut_sets_subspt"
  (words_as_type_indexed_bitvec)]
theorem comp_syn_impl_cut_sets_subspt :
    ∀ (p : HolLoopProg width) (l : NumSet), compSyntaxOkHOL l p = true →
      sptSubspt l (cutSetsHOL l p) := by
  intro p l h k hk
  have hk2 := compSyntaxOk_cut_sets_mono p l h k hk
  refine ⟨hk2, ?_⟩
  unfold sptMem sptDomain at hk hk2
  cases h1 : sptLookup k (cutSetsHOL l p) <;> cases h2 : sptLookup k l <;> simp_all

/-- Unioning the empty set on the right is the identity, for any tree. -/
private theorem sptUnion_ln_right (t : NumSet) : sptUnion t .ln = t := by
  cases t
  all_goals simp [sptUnion]

/-- Inserting one key is a union with the singleton set on the right. -/
private theorem sptInsert_union_right (key : Nat) (live : NumSet) :
    sptInsert key () live = sptUnion live (sptInsert key () .ln) := by
  rw [sptInsert_union key () live]
  exact sptUnion_numSet_sym _ _

/-- Inserting a key list accumulates into a union with some extension set:
    `FOLDL insert live names = union live l'`. -/
private theorem sptListInsert_union_accumulate (names : List Nat) (live : NumSet) :
    ∃ l' : NumSet, sptListInsert names live = sptUnion live l' := by
  induction names generalizing live with
  | nil => exact ⟨.ln, by simp [sptListInsert, sptUnion_ln_right]⟩
  | cons key keys ih =>
      obtain ⟨l', hl'⟩ := ih (sptInsert key () live)
      refine ⟨sptUnion (sptInsert key () .ln) l', ?_⟩
      rw [sptListInsert, hl', sptInsert_union key () live,
        sptUnion_numSet_sym (sptInsert key () .ln) live,
        ← sptUnion_assoc live (sptInsert key () .ln) l']

/-- A single-key insert accumulates into a union with some extension set. -/
private theorem sptInsert_union_accumulate (key : Nat) (live : NumSet) :
    ∃ l' : NumSet, sptInsert key () live = sptUnion live l' :=
  ⟨sptInsert key () .ln, sptInsert_union_right key live⟩

/-- The long-arithmetic cut set (two inserts) accumulates into a union. -/
private theorem arith_union_accumulate (live : NumSet) (left right : Nat) :
    ∃ l' : NumSet, sptInsert left () (sptInsert right () live) = sptUnion live l' := by
  refine ⟨sptUnion (sptInsert left () .ln) (sptInsert right () .ln), ?_⟩
  rw [sptInsert_union right () live,
    sptInsert_union left () (sptUnion (sptInsert right () .ln) live),
    sptUnion_numSet_sym (sptInsert right () .ln) live,
    sptUnion_assoc (sptInsert left () .ln) live (sptInsert right () .ln),
    sptUnion_numSet_sym (sptInsert left () .ln) live,
    ← sptUnion_assoc live (sptInsert left () .ln) (sptInsert right () .ln)]

/-- Original `cut_sets_union_accumulate` (`loopPropsScript.sml:777-805`):
    under `comp_syntax_ok`, the cut set is the input live set unioned with some
    extension set.  The `If` clause's existential `FOLDL insert` extension is
    what needs the syntax hypothesis; the arithmetic clauses need union
    commutativity and associativity over unit-valued trees. -/
@[hol "cakeml/pancake/semantics/loopPropsScript.sml" "cut_sets_union_accumulate"
  (words_as_type_indexed_bitvec)]
theorem cut_sets_union_accumulate :
    ∀ (p : HolLoopProg width) (l : NumSet), compSyntaxOkHOL l p = true →
      ∃ l' : NumSet, cutSetsHOL l p = sptUnion l l' := by
  intro p l ok
  fun_induction cutSetsHOL l p with
  | case1 => exact ⟨.ln, (sptUnion_ln_right _).symm⟩
  | case2 => exact sptInsert_union_accumulate _ _
  | case3 => exact sptInsert_union_accumulate _ _
  | case4 => exact sptInsert_union_accumulate _ _
  | case5 => exact sptInsert_union_accumulate _ _
  | case6 =>
      rename_i live first second ihForFirst ihForSecond
      simp only [compSyntaxOkHOL, Bool.and_eq_true] at ok
      obtain ⟨okFirst, okSecond⟩ := ok
      obtain ⟨l1, h1⟩ := ihForFirst okFirst
      obtain ⟨l2, h2⟩ := ihForSecond okSecond
      exact ⟨sptUnion l1 l2, by rw [h2, h1, sptUnion_assoc]⟩
  | case7 =>
      rename_i live operator condition right thenBranch elseBranch live'
      simp only [compSyntaxOkHOL, Bool.and_eq_true, holPropBool_eq_true] at ok
      obtain ⟨⟨_, _⟩, hprop⟩ := ok
      obtain ⟨names, hnames⟩ := hprop
      obtain ⟨l', hl'⟩ := sptListInsert_union_accumulate names live
      exact ⟨l', by rw [hnames, hl']⟩
  | case8 => exact arith_union_accumulate _ _ _
  | case9 => exact arith_union_accumulate _ _ _
  | case10 => exact sptInsert_union_accumulate _ _
  | case11 => exact ⟨.ln, (sptUnion_ln_right _).symm⟩

end Flapjack
