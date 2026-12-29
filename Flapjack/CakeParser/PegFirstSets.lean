module

public import Flapjack.CakeParser.PegWellformed
public import Flapjack.CakeParser.CmlNTProps
public import Flapjack.CakeParser.PegComplete
public import Flapjack.CakeParser.PegSoundMain

@[expose] public section

/-! `cakeml/compiler/parsing/proofs/pegCompleteScript.sml:236-716`: the
first-set facts that follow from grammar well-formedness.
`peg_respects_firstSets` says a reachable non-`Peg0` nonterminal whose input
starts with a token outside its first set must fail; `firstSet_respect_peg_eval_not_success`
turns that into "cannot succeed", and `eOR_wrongtok` applies it to the four
tokens `nElogicOR` cannot start with.

HOL proves `peg_respects_firstSets` by contraposition (`CONTRAPOS_CONV`),
`cmlPEG_total`, `peg_deterministic`, `peg_sound` and
`rfirstSet_nonempty_fringe`.  The Lean proof keeps the same route and the same
`not_peg0_LENGTH_decreases` step; the `Gexprs` membership that HOL reads off
its computed `PEG_exprs` set is supplied here by a small reachability lemma
through `nEhandle`'s rule.
-/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

private abbrev PT := Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs
private abbrev PSym := PegSym Token Nonterminal (List PT) (List HolChar)

/-! ## Membership in `Gexprs` -/

/-- A rule in the grammar's range is a member of `Gexprs`'s generating set. -/
private theorem mem_frange_of_lookup {k : Sum Nonterminal Nat} {rule : PSym}
    (h : cmlPEG.rules.lookup k = some rule) : rule ∈ holFrange cmlPEG.rules := by
  rw [frange_image]
  refine ⟨k, ?_, ?_⟩
  · have hdom : cmlPEG.rules.lookup k ≠ none := by
      rw [h]
      simp
    simpa [HolFiniteMapExact.domain] using hdom
  · exact holFapply_of_lookup h

/-- Any sub-expression of a rule in the grammar is a member of `Gexprs`. -/
private theorem mem_Gexprs_of_mem_subexprs {g e : PSym}
    (hg : g ∈ insert cmlPEG.start (holFrange cmlPEG.rules)) (he : e ∈ subexprs g) :
    e ∈ Gexprs cmlPEG := by
  simp only [Gexprs]
  exact Set.mem_sUnion.2 ⟨subexprs g, Set.mem_image_of_mem subexprs hg, he⟩

/-- Any sub-expression of a rule read out of `cmlPEG`'s table is in `Gexprs`. -/
private theorem mem_Gexprs_of_subexprs_of_lookup {k : Sum Nonterminal Nat} {rule e : PSym}
    (h : cmlPEG.rules.lookup k = some rule) (he : e ∈ subexprs rule) :
    e ∈ Gexprs cmlPEG :=
  mem_Gexprs_of_mem_subexprs (Set.mem_insert_of_mem _ (mem_frange_of_lookup h)) he

/-- The `nElogicOR` nonterminal reference is reachable through `nEhandle`'s rule. -/
private theorem mem_Gexprs_nElogicOR : (.nt (mkNT .nElogicOR) id) ∈ Gexprs cmlPEG := by
  have hlook : ∃ rule, cmlPEG.rules.lookup (mkNT .nEhandle) = some rule ∧
      (.nt (mkNT .nElogicOR) id) ∈ subexprs rule := by
    generalize hl : cmlPEG.rules.lookup (mkNT .nEhandle) = l
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT] at hl
    simp at hl
    subst l
    refine ⟨_, rfl, ?_⟩
    simp [subexprs, seqlCml, pegfCml, tryCml, tokeq, pnt]
  obtain ⟨rule, hlk, he⟩ := hlook
  exact mem_Gexprs_of_subexprs_of_lookup hlk he

/-! ## `firstSet` respect -/

/-- Original `peg_respects_firstSets` (`pegCompleteScript.sml:236`): a
    non-`Peg0` reachable nonterminal whose first token is not in its first set
    must fail.  HOL proves it by contraposition: `cmlPEG_total` supplies a
    result, `peg_deterministic` turns "not a failure" into "a success", and
    `peg_sound` plus `rfirstSet_nonempty_fringe` place the input's first token
    in the first set.  The Lean proof takes the same route, using
    `not_peg0_LENGTH_decreases` where HOL does. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "peg_respects_firstSets"]
theorem peg_respects_firstSets (N : Sum Nonterminal Nat) (i0 : List (Token × Locs))
    (t : Token) (l : Locs)
    (h : t ∉ firstSet cmlG [Symbol.nt N] ∧ ¬ Peg0 cmlPEG (.nt N id) ∧
      (.nt N id) ∈ Gexprs cmlPEG) :
    ∃ fl fe, PegEval cmlPEG ((t, l) :: i0, .nt N id) (.failure fl fe) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨r, hr⟩ := cmlPEG_total ((t, l) :: i0) (.nt N id) h3
  cases r with
  | failure fl fe => exact ⟨fl, fe, hr⟩
  | success i pts eo =>
    obtain ⟨pt, -, hhead, hvalid, hmap⟩ := peg_sound N ((t, l) :: i0) i pts eo hr
    have hlen : i.length < ((t, l) :: i0).length :=
      not_peg0_LENGTH_decreases cmlPEG (.nt N id) ((t, l) :: i0) i pts eo h2 hr
    have hmap' : (Symbol.tok t, l) :: i0.map (Prod.map .tok id) =
        realFringe pt ++ i.map (Prod.map .tok id) := by
      simpa using hmap
    have hfr : ∃ rest, realFringe pt = (Symbol.tok t, l) :: rest := by
      cases hfringe : realFringe pt with
      | nil =>
        rw [hfringe, List.nil_append] at hmap'
        have hlen' : i.length = ((t, l) :: i0).length := by
          have h1' := congrArg List.length hmap'
          simp only [List.length_cons, List.length_map] at h1' ⊢
          omega
        omega
      | cons hd tl =>
        rw [hfringe, List.cons_append] at hmap'
        obtain ⟨hhd, -⟩ := List.cons.inj hmap'
        exact ⟨tl, by rw [hhd]⟩
    obtain ⟨rest, hfr⟩ := hfr
    have hmem : t ∈ firstSet cmlG [treeHead pt] :=
      rfirstSet_nonempty_fringe pt t l rest cmlG ⟨hfr, hvalid⟩
    rw [hhead] at hmem
    exact absurd hmem h1

/-- Original `firstSet_respect_peg_eval_not_success`
    (`pegCompleteScript.sml:699`): with the first token outside the first set,
    a non-`Peg0` reachable nonterminal cannot succeed.  HOL derives it from
    `peg_respects_firstSets` and `peg_det`; the Lean proof uses the reviewed
    `peg_deterministic` for the same step. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml"
  "firstSet_respect_peg_eval_not_success"]
theorem firstSet_respect_peg_eval_not_success (e0 : Option (Locs × List HolChar))
    (r : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (i : List (Token × Locs)) (i0 : List (Token × Locs)) (l : Locs)
    (N : Sum Nonterminal Nat) (t : Token)
    (h : t ∉ firstSet cmlG [Symbol.nt N] ∧ ¬ Peg0 cmlPEG (.nt N id) ∧
      (.nt N id) ∈ Gexprs cmlPEG) :
    ¬ PegEval cmlPEG ((t, l) :: i0, .nt N id) (.success i r e0) := by
  intro hs
  obtain ⟨fl, fe, hf⟩ := peg_respects_firstSets N i0 t l h
  have hdet := (peg_deterministic cmlPEG).1 ((t, l) :: i0) (.nt N id)
    (.failure fl fe) hf
  have hEq := (hdet (.success i r e0)).mp hs
  cases hEq

/-- Original `eOR_wrongtok` (`pegCompleteScript.sml:709`): `nElogicOR` cannot
    start with `raise`, `fn`, `case` or `if`.  HOL closes it with one `simp`
    over `firstSet_respect_peg_eval_not_success`; the Lean proof supplies the
    three premises per token, reading the first set off the ported
    `firstSet_nElogicOR`/`firstSet_nEbase` chain. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "eOR_wrongtok"]
theorem eOR_wrongtok (eo : Option (Locs × List HolChar))
    (r : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (i : List (Token × Locs)) (i0 : List (Token × Locs)) (loc : Locs) :
    ¬ PegEval cmlPEG ((.raiseT, loc) :: i0, .nt (mkNT .nElogicOR) id)
        (.success i r eo) ∧
      ¬ PegEval cmlPEG ((.fnT, loc) :: i0, .nt (mkNT .nElogicOR) id)
        (.success i r eo) ∧
      ¬ PegEval cmlPEG ((.caseT, loc) :: i0, .nt (mkNT .nElogicOR) id)
        (.success i r eo) ∧
      ¬ PegEval cmlPEG ((.ifT, loc) :: i0, .nt (mkNT .nElogicOR) id)
        (.success i r eo) := by
  have h1 : ∀ tk ∈ [Token.raiseT, Token.fnT, Token.caseT, Token.ifT],
      tk ∉ firstSet cmlG [Symbol.nt (mkNT .nElogicOR)] := by
    intro tk htk
    rw [firstSet_nElogicOR [], firstSet_nEbase, firstSet_nFQV, firstSet_nEliteral,
      firstSet_nV [], firstSet_nConstructorName []]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at htk
    rcases htk with rfl | rfl | rfl | rfl
    all_goals simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact firstSet_respect_peg_eval_not_success eo r i i0 loc (mkNT .nElogicOR) .raiseT
      ⟨h1 _ (by simp), notPeg0_nElogicOR, mem_Gexprs_nElogicOR⟩
  · exact firstSet_respect_peg_eval_not_success eo r i i0 loc (mkNT .nElogicOR) .fnT
      ⟨h1 _ (by simp), notPeg0_nElogicOR, mem_Gexprs_nElogicOR⟩
  · exact firstSet_respect_peg_eval_not_success eo r i i0 loc (mkNT .nElogicOR) .caseT
      ⟨h1 _ (by simp), notPeg0_nElogicOR, mem_Gexprs_nElogicOR⟩
  · exact firstSet_respect_peg_eval_not_success eo r i i0 loc (mkNT .nElogicOR) .ifT
      ⟨h1 _ (by simp), notPeg0_nElogicOR, mem_Gexprs_nElogicOR⟩

set_option maxHeartbeats 4000000

/-- Proof step for one `NTS_in_PEG_exprs` conjunct: read the parent rule out
of `cmlPEG`'s table (HOL's `cmlpeg_rules_applied`), show the nonterminal
reference is one of its sub-expressions, and lift it to `Gexprs`. -/
macro "ntMem " key:ident " via " parent:ident : tactic => `(tactic|
  (have hlook : ∃ rule, cmlPEG.rules.lookup (mkNT .$parent) = some rule ∧
      (.nt (mkNT .$key) id) ∈ subexprs rule := by
     generalize hl : cmlPEG.rules.lookup (mkNT .$parent) = l
     simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
       FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT] at hl
     simp (maxSteps := 500000) at hl
     subst l
     refine ⟨_, rfl, ?_⟩
     simp (maxSteps := 500000) [subexprs, choicelCml, seqlCml, pegfCml, tryCml, pegLinfix, tokeq,
       tokSymP, pnt, pegV, pegLongV, pegTypeDec, pegUQConstructorName,
       pegStructName, pegEbaseParen]
   obtain ⟨rule, hlk, he⟩ := hlook
   exact mem_Gexprs_of_subexprs_of_lookup hlk he))

/-- Original `NTS_in_PEG_exprs[simp]` (`cmlPEGScript.sml:841`): every rule key
    of the grammar appears as a reachable expression, one conjunct per key in
    the table's order.  HOL builds it as `LIST_CONJ (map p nts)`, each conjunct
    proved by `simp[pnt_def]` inside a generated SML loop; the Lean proof reads
    each key's parent rule out of the table and lifts the reference through
    `subexprs`.  Q27: the Lean proof is about 140 lines against HOL's generated
    one-`simp`-per-key loop, disclosed here and in the theorem map. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "NTS_in_PEG_exprs"]
theorem NTS_in_PEG_exprs :
    (.nt (mkNT .nV) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nTyvarN) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nFQV) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nEapp) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nElist1) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nMultOps) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nAddOps) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nRelOps) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nListOps) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nCompOps) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nOpID) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nEliteral) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nEbase) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nEseq) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nEmult) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nEadd) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nElistop) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nErel) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nEcomp) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nEbefore) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nEtyped) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nElogicAND) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nElogicOR) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nEhandle) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nE) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nPEs) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nPE) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nPEsfx) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nAndFDecls) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nFDecl) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nPbaseList1) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nType) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nDType) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nTbase) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nPTbase) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nTypeList2) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nTypeList1) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nTbaseList) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nTyOp) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nUQTyOp) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nPType) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nTypeName) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nTyVarList) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nTypeDec) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nDtypeDecl) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nDconstructor) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nUQConstructorName) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nConstructorName) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nPbase) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nPapp) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nPcons) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nPas) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nPattern) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nPatternList) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nPtuple) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nLetDec) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nLetDecs) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nDecl) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nTypeAbbrevDec) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nDecls) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nOptTypEqn) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nSpecLine) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nSpecLineList) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nSignatureValue) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nOptionalSignatureAscription) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nStructName) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nStructure) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nTopLevelDecs) id) ∈ Gexprs cmlPEG ∧
    (.nt (mkNT .nNonETopLevelDecs) id) ∈ Gexprs cmlPEG := by
  exact ⟨by ntMem nV via nFQV,
    by ntMem nTyvarN via nTyVarList,
    by ntMem nFQV via nEbase,
    by ntMem nEapp via nEmult,
    by ntMem nElist1 via nElist1,
    by ntMem nMultOps via nEmult,
    by ntMem nAddOps via nEadd,
    by ntMem nRelOps via nErel,
    by ntMem nListOps via nElistop,
    by ntMem nCompOps via nEcomp,
    by ntMem nOpID via nEbase,
    by ntMem nEliteral via nEbase,
    by ntMem nEbase via nEapp,
    by ntMem nEseq via nEbase,
    by ntMem nEmult via nEadd,
    by ntMem nEadd via nElistop,
    by ntMem nElistop via nElistop,
    by ntMem nErel via nEcomp,
    by ntMem nEcomp via nEbefore,
    by ntMem nEbefore via nEtyped,
    by ntMem nEtyped via nElogicAND,
    by ntMem nElogicAND via nElogicOR,
    by ntMem nElogicOR via nEhandle,
    by ntMem nEhandle via nE,
    by ntMem nE via nElist1,
    by ntMem nPEs via nEhandle,
    by ntMem nPE via nPEs,
    by ntMem nPEsfx via nPE,
    by ntMem nAndFDecls via nLetDec,
    by ntMem nFDecl via nAndFDecls,
    by ntMem nPbaseList1 via nFDecl,
    by ntMem nType via nEtyped,
    by ntMem nDType via nPType,
    by ntMem nTbase via nDType,
    by ntMem nPTbase via nTbaseList,
    by ntMem nTypeList2 via nTbase,
    by ntMem nTypeList1 via nTypeList2,
    by ntMem nTbaseList via nTbaseList,
    by ntMem nTyOp via nDType,
    by ntMem nUQTyOp via nTyOp,
    by ntMem nPType via nType,
    by ntMem nTypeName via nDtypeDecl,
    by ntMem nTyVarList via nTypeName,
    by ntMem nTypeDec via nDecl,
    by ntMem nDtypeDecl via nTypeDec,
    by ntMem nDconstructor via nDtypeDecl,
    by ntMem nUQConstructorName via nDconstructor,
    by ntMem nConstructorName via nEbase,
    by ntMem nPbase via nPbaseList1,
    by ntMem nPapp via nPcons,
    by ntMem nPcons via nPcons,
    by ntMem nPas via nPattern,
    by ntMem nPattern via nE,
    by ntMem nPatternList via nPbase,
    by ntMem nPtuple via nPbase,
    by ntMem nLetDec via nLetDecs,
    by ntMem nLetDecs via nEbase,
    by ntMem nDecl via nDecls,
    by ntMem nTypeAbbrevDec via nDecl,
    by ntMem nDecls via nDecl,
    by ntMem nOptTypEqn via nSpecLine,
    by ntMem nSpecLine via nSpecLineList,
    by ntMem nSpecLineList via nSpecLineList,
    by ntMem nSignatureValue via nOptionalSignatureAscription,
    by ntMem nOptionalSignatureAscription via nStructure,
    by ntMem nStructName via nStructure,
    by ntMem nStructure via nDecl,
    by
      exact mem_Gexprs_of_mem_subexprs (Set.mem_insert _ _)
        (by simp [cmlPEG, subexprs, pnt]),
    by ntMem nNonETopLevelDecs via nTopLevelDecs⟩

end Flapjack.CakeParser
