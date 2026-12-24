module

public import Flapjack.Misc.NTProperties
public import Flapjack.CakeParser.CmlGrammar

@[expose] public section

/-! Counterpart for `cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml`: the
first sets of the `cmlG` nonterminals.  HOL discharges each one with the
generated `cmlG_applied`/`cmlG_FDOM` bundles; Lean unfolds the reviewed `cmlG`
rule table directly, which is the established route in this tree. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Location
open Flapjack.Misc.Grammar
open Flapjack.Basis.Pure.MlString
open Flapjack.CakeParser.Grammar
open Classical

/-- A nonterminal with a single token-headed production has that token as its
    first set. -/
private theorem firstSet_nt_single (N : Nonterminal) (t : Token)
    (rest : List (Symbol Token Nonterminal))
    (hlook : cmlG.rules.lookup (mkNT N) = some (fun r => r = Symbol.tok t :: rest)) :
    firstSet cmlG [Symbol.nt (mkNT N)] = {t} := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, hlook⟩, hlook]
  have hnull : (if nullable cmlG [Symbol.nt (mkNT N)] then firstSet cmlG [] else ∅)
      = (∅ : Set Token) := by
    split
    · rw [firstSet_NIL]
    · rfl
  rw [hnull]
  ext tk
  simp only [Set.mem_union, Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq,
    exists_eq_left', Set.mem_empty_iff_false, or_false]
  constructor
  · rintro ⟨i, hi, ht⟩
    rw [hi, firstSet_TOK] at ht
    exact ht
  · intro h
    refine ⟨_, rfl, ?_⟩
    rw [firstSet_TOK]
    exact h

/-- The `cmlG` rule of a nonterminal, read off the reviewed table. -/
private theorem cmlG_lookup_TypeDec :
    cmlG.rules.lookup (mkNT .nTypeDec) =
      some (fun r => r = [Symbol.tok .datatypeT, Symbol.nt (mkNT .nDtypeDecls)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `firstSet_nTypeDec` (`cmlNTPropsScript.sml:97`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nTypeDec"]
theorem firstSet_nTypeDec : firstSet cmlG [Symbol.nt (mkNT .nTypeDec)] = {.datatypeT} :=
  firstSet_nt_single _ _ _ cmlG_lookup_TypeDec

/-- The `cmlG` rule of `nTypeAbbrevDec`. -/
private theorem cmlG_lookup_TypeAbbrevDec :
    cmlG.rules.lookup (mkNT .nTypeAbbrevDec) =
      some (fun r => r = [Symbol.tok .typeT, Symbol.nt (mkNT .nTypeName),
        Symbol.tok .equalsT, Symbol.nt (mkNT .nType)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `firstSet_nTypeAbbrevDec` (`cmlNTPropsScript.sml:104`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nTypeAbbrevDec"]
theorem firstSet_nTypeAbbrevDec :
    firstSet cmlG [Symbol.nt (mkNT .nTypeAbbrevDec)] = {.typeT} :=
  firstSet_nt_single _ _ _ cmlG_lookup_TypeAbbrevDec

/-- The `cmlG` rule of `nStructure`. -/
private theorem cmlG_lookup_Structure :
    cmlG.rules.lookup (mkNT .nStructure) =
      some (fun r => r = [Symbol.tok .structureT, Symbol.nt (mkNT .nStructName),
        Symbol.nt (mkNT .nOptionalSignatureAscription), Symbol.tok .equalsT,
        Symbol.tok .structT, Symbol.nt (mkNT .nDecls), Symbol.tok .endT]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `firstSet_nStructure` (`cmlNTPropsScript.sml:112`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nStructure"]
theorem firstSet_nStructure :
    firstSet cmlG [Symbol.nt (mkNT .nStructure)] = {.structureT} :=
  firstSet_nt_single _ _ _ cmlG_lookup_Structure

/-- The `cmlG` rule of `nLetDec`. -/
private theorem cmlG_lookup_LetDec :
    cmlG.rules.lookup (mkNT .nLetDec) = some (fun r =>
      r = [Symbol.tok .valT, Symbol.nt (mkNT .nPattern), Symbol.tok .equalsT,
        Symbol.nt (mkNT .nE)] ∨
      r = [Symbol.tok .funT, Symbol.nt (mkNT .nAndFDecls)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `firstSet_nLetDec` (`cmlNTPropsScript.sml:60`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nLetDec"]
theorem firstSet_nLetDec :
    firstSet cmlG [Symbol.nt (mkNT .nLetDec)] = {.valT, .funT} := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_LetDec⟩, cmlG_lookup_LetDec]
  have hnull : (if nullable cmlG [Symbol.nt (mkNT .nLetDec)] then firstSet cmlG [] else ∅)
      = (∅ : Set Token) := by
    split
    · rw [firstSet_NIL]
    · rfl
  rw [hnull]
  ext tk
  simp only [Set.mem_union, Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq,
    exists_eq_left', Set.mem_empty_iff_false, or_false, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with rfl | rfl
    · rw [firstSet_TOK] at ht
      exact Or.inl ht
    · rw [firstSet_TOK] at ht
      exact Or.inr ht
  · rintro (h | h)
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [firstSet_TOK]
      exact h
    · refine ⟨_, Or.inr rfl, ?_⟩
      rw [firstSet_TOK]
      exact h

/-- The `cmlG` rule of `nDecl`. -/
private theorem cmlG_lookup_Decl :
    cmlG.rules.lookup (mkNT .nDecl) = some (fun r =>
      r = [Symbol.tok .valT, Symbol.nt (mkNT .nPattern), Symbol.tok .equalsT,
        Symbol.nt (mkNT .nE)] ∨
      r = [Symbol.tok .funT, Symbol.nt (mkNT .nAndFDecls)] ∨
      r = [Symbol.nt (mkNT .nTypeDec)] ∨
      r = [Symbol.tok .exceptionT, Symbol.nt (mkNT .nDconstructor)] ∨
      r = [Symbol.nt (mkNT .nTypeAbbrevDec)] ∨
      r = [Symbol.tok .localT, Symbol.nt (mkNT .nDecls), Symbol.tok .inT,
        Symbol.nt (mkNT .nDecls), Symbol.tok .endT] ∨
      r = [Symbol.nt (mkNT .nStructure)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `firstSet_nDecl` (`cmlNTPropsScript.sml:94`).

    Size disclosure (Q27): HOL closes this with a three-line
    `simp[Once firstSet_NT, cmlG_FDOM, cmlG_applied, INSERT_UNION_EQ]`.  Lean has
    no `cmlG_applied`/`cmlG_FDOM` bundle, so the production union is walked by
    hand: the three single-nonterminal alternatives reduce through the already
    ported `firstSet_nTypeDec`/`firstSet_nTypeAbbrevDec`/`firstSet_nStructure`,
    the four token-headed ones through `firstSet_TOK`. -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nDecl"]
theorem firstSet_nDecl :
    firstSet cmlG [Symbol.nt (mkNT .nDecl)] =
      {.valT, .funT, .datatypeT, .exceptionT, .typeT, .localT, .structureT} := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_Decl⟩, cmlG_lookup_Decl]
  have hnull : (if nullable cmlG [Symbol.nt (mkNT .nDecl)] then firstSet cmlG [] else ∅)
      = (∅ : Set Token) := by
    split
    · rw [firstSet_NIL]
    · rfl
  rw [hnull, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left',
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_nTypeDec, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_nTypeAbbrevDec, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_nStructure, Set.mem_singleton_iff] at ht
      tauto
  · intro h
    rcases h with h | h | h | h | h | h | h
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [firstSet_TOK, Set.mem_singleton_iff]
      exact h
    · refine ⟨_, Or.inr (Or.inl rfl), ?_⟩
      rw [firstSet_TOK, Set.mem_singleton_iff]
      exact h
    · refine ⟨_, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
      rw [firstSet_nTypeDec, Set.mem_singleton_iff]
      exact h
    · refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
      rw [firstSet_TOK, Set.mem_singleton_iff]
      exact h
    · refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ?_⟩
      rw [firstSet_nTypeAbbrevDec, Set.mem_singleton_iff]
      exact h
    · refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), ?_⟩
      rw [firstSet_TOK, Set.mem_singleton_iff]
      exact h
    · refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), ?_⟩
      rw [firstSet_nStructure, Set.mem_singleton_iff]
      exact h

/-- The `cmlG` rule of `nUQTyOp`. -/
private theorem cmlG_lookup_UQTyOp :
    cmlG.rules.lookup (mkNT .nUQTyOp) = some (fun r =>
      (∃ m, r = [Symbol.tok (.alphaT m)]) ∨
      (∃ m, r = [Symbol.tok (.symbolT m)])) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nUQTyOp` has only token-headed productions, so it is never nullable. -/
private theorem not_nullable_UQTyOp : ¬ nullable cmlG [Symbol.nt (mkNT .nUQTyOp)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_UQTyOp, Option.some.injEq] at hlook
  have hmem' : (∃ m, r = [Symbol.tok (.alphaT m)]) ∨
      (∃ m, r = [Symbol.tok (.symbolT m)]) := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact nullable_CONS_TOK cmlG (.alphaT m) [] hr
  · exact nullable_CONS_TOK cmlG (.symbolT m) [] hr

/-- Original `firstSet_nUQTyOp` (`cmlNTPropsScript.sml:16`).

    Size disclosure (Q27): HOL closes this with
    `simp[Once firstSet_NT, cmlG_applied, cmlG_FDOM]` and an extensionality
    step.  Lean has no `cmlG_applied`/`cmlG_FDOM` bundle, so it additionally
    proves non-nullability by hand (both productions are single tokens) before
    walking the token-indexed union. -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nUQTyOp"]
theorem firstSet_nUQTyOp (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nUQTyOp) :: rest) =
      Set.range Token.alphaT ∪ Set.range Token.symbolT := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_UQTyOp⟩, cmlG_lookup_UQTyOp]
  rw [ite_eq_right not_nullable_UQTyOp, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left',
    Set.mem_union, Set.mem_range]
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      exact Or.inl ⟨m, ht.symm⟩
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      exact Or.inr ⟨m, ht.symm⟩
  · rintro (⟨s, hs⟩ | ⟨s, hs⟩)
    · refine ⟨_, Or.inl ⟨s, rfl⟩, ?_⟩
      rw [firstSet_TOK, Set.mem_singleton_iff]
      exact hs.symm
    · refine ⟨_, Or.inr ⟨s, rfl⟩, ?_⟩
      rw [firstSet_TOK, Set.mem_singleton_iff]
      exact hs.symm

/-- The `cmlG` rule of `nTyOp`. -/
private theorem cmlG_lookup_TyOp :
    cmlG.rules.lookup (mkNT .nTyOp) = some (fun r =>
      r = [Symbol.nt (mkNT .nUQTyOp)] ∨
      (∃ p m, r = [Symbol.tok (.longidT p m)])) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nTyOp` is never nullable: its productions are `nUQTyOp` and a longid
    token, neither of which derives the empty word. -/
private theorem not_nullable_TyOp : ¬ nullable cmlG [Symbol.nt (mkNT .nTyOp)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_TyOp, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.nt (mkNT .nUQTyOp)] ∨
      (∃ p m, r = [Symbol.tok (.longidT p m)]) := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | ⟨p, m, rfl⟩
  · exact not_nullable_UQTyOp hr
  · exact nullable_CONS_TOK cmlG (.longidT p m) [] hr

/-- Original `firstSet_nTyOp` (`cmlNTPropsScript.sml:24`).

    Size disclosure (Q27): as for `firstSet_nUQTyOp`, the Lean proof also
    discharges non-nullability by hand because Lean has no `cmlG_applied`/
    `cmlG_FDOM` bundle. -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nTyOp"]
theorem firstSet_nTyOp (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nTyOp) :: rest) =
      Set.range Token.alphaT ∪ Set.range Token.symbolT ∪
        Set.range (fun p : Path × MlString => Token.longidT p.1 p.2) := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_TyOp⟩, cmlG_lookup_TyOp]
  rw [ite_eq_right not_nullable_TyOp, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left',
    Set.mem_union, Set.mem_range]
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with rfl | ⟨p, m, rfl⟩
    · rw [firstSet_nUQTyOp] at ht
      rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩
      · exact Or.inl (Or.inl ⟨s, hs⟩)
      · exact Or.inl (Or.inr ⟨s, hs⟩)
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      exact Or.inr ⟨(p, m), ht.symm⟩
  · rintro ((⟨s, hs⟩ | ⟨s, hs⟩) | ⟨q, hq⟩)
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [firstSet_nUQTyOp]
      exact Or.inl ⟨s, hs⟩
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [firstSet_nUQTyOp]
      exact Or.inr ⟨s, hs⟩
    · refine ⟨_, Or.inr ⟨q.1, q.2, rfl⟩, ?_⟩
      rw [firstSet_TOK, Set.mem_singleton_iff]
      exact hq.symm

/-- `nTypeDec` starts with `datatype`, so it is never nullable. -/
private theorem not_nullable_TypeDec : ¬ nullable cmlG [Symbol.nt (mkNT .nTypeDec)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_TypeDec, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.tok .datatypeT, Symbol.nt (mkNT .nDtypeDecls)] := by
    rw [← hlook] at hmem
    simpa using hmem
  subst hmem'
  exact nullable_CONS_TOK cmlG .datatypeT [Symbol.nt (mkNT .nDtypeDecls)] hr

/-- `nLetDec` starts with `val` or `fun`, so it is never nullable. -/
private theorem not_nullable_LetDec : ¬ nullable cmlG [Symbol.nt (mkNT .nLetDec)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_LetDec, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.tok .valT, Symbol.nt (mkNT .nPattern), Symbol.tok .equalsT,
      Symbol.nt (mkNT .nE)] ∨
      r = [Symbol.tok .funT, Symbol.nt (mkNT .nAndFDecls)] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl
  · exact nullable_CONS_TOK cmlG .valT
      [Symbol.nt (mkNT .nPattern), Symbol.tok .equalsT, Symbol.nt (mkNT .nE)] hr
  · exact nullable_CONS_TOK cmlG .funT [Symbol.nt (mkNT .nAndFDecls)] hr

/-- The `cmlG` rule of `nLetDecs`. -/
private theorem cmlG_lookup_LetDecs :
    cmlG.rules.lookup (mkNT .nLetDecs) = some (fun r =>
      r = [Symbol.nt (mkNT .nLetDec), Symbol.nt (mkNT .nLetDecs)] ∨
      r = [Symbol.tok .semicolonT, Symbol.nt (mkNT .nLetDecs)] ∨
      r = []) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `firstSet_nLetDecs` (`cmlNTPropsScript.sml:68`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nLetDecs"]
theorem firstSet_nLetDecs :
    firstSet cmlG [Symbol.nt (mkNT .nLetDecs)] = {.valT, .funT, .semicolonT} := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_LetDecs⟩, cmlG_lookup_LetDecs]
  have hnull : (if nullable cmlG [Symbol.nt (mkNT .nLetDecs)] then firstSet cmlG [] else ∅)
      = (∅ : Set Token) := by
    split
    · rw [firstSet_NIL]
    · rfl
  rw [hnull, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left',
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with rfl | rfl | rfl
    · rw [firstSet_nt_cons_of_not_nullable cmlG _ not_nullable_LetDec, firstSet_nLetDec] at ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_NIL] at ht
      simp at ht
  · intro h
    rcases h with h | h | h
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [firstSet_nt_cons_of_not_nullable cmlG _ not_nullable_LetDec, firstSet_nLetDec]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [firstSet_nt_cons_of_not_nullable cmlG _ not_nullable_LetDec, firstSet_nLetDec]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · refine ⟨_, Or.inr (Or.inl rfl), ?_⟩
      rw [firstSet_TOK, Set.mem_singleton_iff]
      exact h

/-- The `cmlG` rule of `nSpecLine`. -/
private theorem cmlG_lookup_SpecLine :
    cmlG.rules.lookup (mkNT .nSpecLine) = some (fun r =>
      r = [Symbol.tok .valT, Symbol.nt (mkNT .nV), Symbol.tok .colonT,
        Symbol.nt (mkNT .nType)] ∨
      r = [Symbol.tok .typeT, Symbol.nt (mkNT .nTypeName), Symbol.nt (mkNT .nOptTypEqn)] ∨
      r = [Symbol.tok .exceptionT, Symbol.nt (mkNT .nDconstructor)] ∨
      r = [Symbol.nt (mkNT .nTypeDec)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nSpecLine` is never nullable: its first three productions start with a
    token and its fourth is the non-nullable `nTypeDec`. -/
private theorem not_nullable_SpecLine : ¬ nullable cmlG [Symbol.nt (mkNT .nSpecLine)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_SpecLine, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.tok .valT, Symbol.nt (mkNT .nV), Symbol.tok .colonT,
      Symbol.nt (mkNT .nType)] ∨
      r = [Symbol.tok .typeT, Symbol.nt (mkNT .nTypeName), Symbol.nt (mkNT .nOptTypEqn)] ∨
      r = [Symbol.tok .exceptionT, Symbol.nt (mkNT .nDconstructor)] ∨
      r = [Symbol.nt (mkNT .nTypeDec)] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl | rfl | rfl
  · exact nullable_CONS_TOK cmlG .valT _ hr
  · exact nullable_CONS_TOK cmlG .typeT _ hr
  · exact nullable_CONS_TOK cmlG .exceptionT _ hr
  · exact not_nullable_TypeDec hr

/-- Original `firstSet_nSpecLine` (`cmlNTPropsScript.sml:162`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nSpecLine"]
theorem firstSet_nSpecLine :
    firstSet cmlG [Symbol.nt (mkNT .nSpecLine)] =
      {.valT, .datatypeT, .typeT, .exceptionT} := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_SpecLine⟩, cmlG_lookup_SpecLine]
  have hnull : (if nullable cmlG [Symbol.nt (mkNT .nSpecLine)] then firstSet cmlG [] else ∅)
      = (∅ : Set Token) := by
    split
    · rw [firstSet_NIL]
    · rfl
  rw [hnull, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left',
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with rfl | rfl | rfl | rfl
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_nTypeDec, Set.mem_singleton_iff] at ht
      tauto
  · intro h
    rcases h with h | h | h | h
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [firstSet_TOK, Set.mem_singleton_iff]
      exact h
    · refine ⟨_, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
      rw [firstSet_nTypeDec, Set.mem_singleton_iff]
      exact h
    · refine ⟨_, Or.inr (Or.inl rfl), ?_⟩
      rw [firstSet_TOK, Set.mem_singleton_iff]
      exact h
    · refine ⟨_, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
      rw [firstSet_TOK, Set.mem_singleton_iff]
      exact h

/-- The `cmlG` rule of `nSpecLineList`. -/
private theorem cmlG_lookup_SpecLineList :
    cmlG.rules.lookup (mkNT .nSpecLineList) = some (fun r =>
      r = [Symbol.nt (mkNT .nSpecLine), Symbol.nt (mkNT .nSpecLineList)] ∨
      r = [Symbol.tok .semicolonT, Symbol.nt (mkNT .nSpecLineList)] ∨
      r = []) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `firstSet_nSpecLineList` (`cmlNTPropsScript.sml:169`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nSpecLineList"]
theorem firstSet_nSpecLineList :
    firstSet cmlG [Symbol.nt (mkNT .nSpecLineList)] =
      {.valT, .datatypeT, .typeT, .semicolonT, .exceptionT} := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_SpecLineList⟩, cmlG_lookup_SpecLineList]
  have hnull : (if nullable cmlG [Symbol.nt (mkNT .nSpecLineList)] then firstSet cmlG [] else ∅)
      = (∅ : Set Token) := by
    split
    · rw [firstSet_NIL]
    · rfl
  rw [hnull, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left',
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with rfl | rfl | rfl
    · rw [firstSet_nt_cons_of_not_nullable cmlG _ not_nullable_SpecLine, firstSet_nSpecLine] at ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_NIL] at ht
      simp at ht
  · intro h
    rcases h with h | h | h | h | h
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [firstSet_nt_cons_of_not_nullable cmlG _ not_nullable_SpecLine, firstSet_nSpecLine]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [firstSet_nt_cons_of_not_nullable cmlG _ not_nullable_SpecLine, firstSet_nSpecLine]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [firstSet_nt_cons_of_not_nullable cmlG _ not_nullable_SpecLine, firstSet_nSpecLine]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · refine ⟨_, Or.inr (Or.inl rfl), ?_⟩
      rw [firstSet_TOK, Set.mem_singleton_iff]
      exact h
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [firstSet_nt_cons_of_not_nullable cmlG _ not_nullable_SpecLine, firstSet_nSpecLine]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto

/-- The `cmlG` rule of `nCompOps`. -/
private theorem cmlG_lookup_CompOps :
    cmlG.rules.lookup (mkNT .nCompOps) = some (fun r =>
      r = [Symbol.tok (.alphaT (ofString "o"))] ∨
      r = [Symbol.tok (.symbolT (ofString ":="))]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nCompOps` has only single-token productions, so it is never nullable. -/
private theorem not_nullable_CompOps : ¬ nullable cmlG [Symbol.nt (mkNT .nCompOps)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_CompOps, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.tok (.alphaT (ofString "o"))] ∨
      r = [Symbol.tok (.symbolT (ofString ":="))] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl
  · exact nullable_CONS_TOK cmlG (.alphaT (ofString "o")) [] hr
  · exact nullable_CONS_TOK cmlG (.symbolT (ofString ":=")) [] hr

/-- Original `firstSet_nCompOps` (`cmlNTPropsScript.sml:148`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nCompOps"]
theorem firstSet_nCompOps (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nCompOps) :: rest) =
      {.alphaT (ofString "o"), .symbolT (ofString ":=")} := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_CompOps⟩, cmlG_lookup_CompOps]
  rw [ite_eq_right not_nullable_CompOps, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left',
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with rfl | rfl
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      tauto
  · intro h
    rcases h with h | h
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [firstSet_TOK, Set.mem_singleton_iff]
      exact h
    · refine ⟨_, Or.inr rfl, ?_⟩
      rw [firstSet_TOK, Set.mem_singleton_iff]
      exact h

/-- The `cmlG` rule of `nAddOps`. -/
private theorem cmlG_lookup_AddOps :
    cmlG.rules.lookup (mkNT .nAddOps) = some (fun r =>
      (∃ s, validAddSym (MlString.explode s) = true ∧
        r = [Symbol.tok (.symbolT s)])) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nAddOps` has only a token-headed production, so it is never nullable. -/
private theorem not_nullable_AddOps : ¬ nullable cmlG [Symbol.nt (mkNT .nAddOps)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_AddOps, Option.some.injEq] at hlook
  have hmem' : ∃ s, validAddSym (MlString.explode s) = true ∧
      r = [Symbol.tok (.symbolT s)] := by
    rw [← hlook] at hmem
    simpa using hmem
  obtain ⟨s, -, rfl⟩ := hmem'
  exact nullable_CONS_TOK cmlG (.symbolT s) [] hr

/-- Original `firstSet_nAddOps` (`cmlNTPropsScript.sml:141`).

    Size disclosure (Q27): HOL closes this with a `simp` through the
    `firstSetML` machinery (`firstSetML_eqn`, `firstSetML_def`,
    `INSERT_UNION_EQ`, `IMAGE_GSPEC1`).  Lean has neither `firstSetML` nor the
    generated `cmlG_applied` bundle, so the single predicate-guarded production
    is walked directly over the reviewed rule table. -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nAddOps"]
theorem firstSet_nAddOps (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nAddOps) :: rest) =
      {t : Token | ∃ s, t = .symbolT s ∧ validAddSym (MlString.explode s) = true} := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_AddOps⟩, cmlG_lookup_AddOps]
  rw [ite_eq_right not_nullable_AddOps, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left']
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with ⟨s, hs, rfl⟩
    rw [firstSet_TOK, Set.mem_singleton_iff] at ht
    exact ⟨s, ht, hs⟩
  · rintro ⟨s, hs, hvalid⟩
    refine ⟨_, ⟨s, hvalid, rfl⟩, ?_⟩
    rw [firstSet_TOK, Set.mem_singleton_iff]
    exact hs

/-- The `cmlG` rule of `nListOps`. -/
private theorem cmlG_lookup_ListOps :
    cmlG.rules.lookup (mkNT .nListOps) = some (fun r =>
      (∃ s, validListSym (MlString.explode s) = true ∧
        r = [Symbol.tok (.symbolT s)])) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nListOps` has only a token-headed production, so it is never nullable. -/
private theorem not_nullable_ListOps : ¬ nullable cmlG [Symbol.nt (mkNT .nListOps)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_ListOps, Option.some.injEq] at hlook
  have hmem' : ∃ s, validListSym (MlString.explode s) = true ∧
      r = [Symbol.tok (.symbolT s)] := by
    rw [← hlook] at hmem
    simpa using hmem
  obtain ⟨s, -, rfl⟩ := hmem'
  exact nullable_CONS_TOK cmlG (.symbolT s) [] hr

/-- Original `firstSet_nListOps` (`cmlNTPropsScript.sml:155`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nListOps"]
theorem firstSet_nListOps (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nListOps) :: rest) =
      {t : Token | ∃ s, t = .symbolT s ∧ validListSym (MlString.explode s) = true} := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_ListOps⟩, cmlG_lookup_ListOps]
  rw [ite_eq_right not_nullable_ListOps, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left']
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with ⟨s, hs, rfl⟩
    rw [firstSet_TOK, Set.mem_singleton_iff] at ht
    exact ⟨s, ht, hs⟩
  · rintro ⟨s, hs, hvalid⟩
    refine ⟨_, ⟨s, hvalid, rfl⟩, ?_⟩
    rw [firstSet_TOK, Set.mem_singleton_iff]
    exact hs

/-- The `cmlG` rule of `nRelOps`. -/
private theorem cmlG_lookup_RelOps :
    cmlG.rules.lookup (mkNT .nRelOps) = some (fun r =>
      (∃ s, validRelSym (MlString.explode s) = true ∧
        r = [Symbol.tok (.symbolT s)]) ∨
      r = [Symbol.tok .equalsT]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nRelOps` has only token-headed productions, so it is never nullable. -/
private theorem not_nullable_RelOps : ¬ nullable cmlG [Symbol.nt (mkNT .nRelOps)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_RelOps, Option.some.injEq] at hlook
  have hmem' : (∃ s, validRelSym (MlString.explode s) = true ∧
      r = [Symbol.tok (.symbolT s)]) ∨ r = [Symbol.tok .equalsT] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with ⟨s, -, rfl⟩ | rfl
  · exact nullable_CONS_TOK cmlG (.symbolT s) [] hr
  · exact nullable_CONS_TOK cmlG .equalsT [] hr

/-- Original `firstSet_nRelOps` (`cmlNTPropsScript.sml:132`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nRelOps"]
theorem firstSet_nRelOps (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nRelOps) :: rest) =
      insert .equalsT {t : Token | ∃ s, t = .symbolT s ∧
        validRelSym (MlString.explode s) = true} := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_RelOps⟩, cmlG_lookup_RelOps]
  rw [ite_eq_right not_nullable_RelOps, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left',
    Set.mem_insert_iff]
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with ⟨s, hs, rfl⟩ | rfl
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      exact Or.inr ⟨s, ht, hs⟩
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      exact Or.inl ht
  · rintro (h | ⟨s, hs, hvalid⟩)
    · refine ⟨_, Or.inr rfl, ?_⟩
      rw [firstSet_TOK, Set.mem_singleton_iff]
      exact h
    · refine ⟨_, Or.inl ⟨s, hvalid, rfl⟩, ?_⟩
      rw [firstSet_TOK, Set.mem_singleton_iff]
      exact hs

/-- The `cmlG` rule of `nMultOps`. -/
private theorem cmlG_lookup_MultOps :
    cmlG.rules.lookup (mkNT .nMultOps) = some (fun r =>
      r = [Symbol.tok (.alphaT (ofString "div"))] ∨
      r = [Symbol.tok (.alphaT (ofString "mod"))] ∨
      r = [Symbol.tok .starT] ∨
      (∃ s, validMultSym (MlString.explode s) = true ∧
        r = [Symbol.tok (.symbolT s)])) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nMultOps` has only token-headed productions, so it is never nullable. -/
private theorem not_nullable_MultOps : ¬ nullable cmlG [Symbol.nt (mkNT .nMultOps)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_MultOps, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.tok (.alphaT (ofString "div"))] ∨
      r = [Symbol.tok (.alphaT (ofString "mod"))] ∨
      r = [Symbol.tok .starT] ∨
      (∃ s, validMultSym (MlString.explode s) = true ∧
        r = [Symbol.tok (.symbolT s)]) := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl | rfl | ⟨s, -, rfl⟩
  · exact nullable_CONS_TOK cmlG (.alphaT (ofString "div")) [] hr
  · exact nullable_CONS_TOK cmlG (.alphaT (ofString "mod")) [] hr
  · exact nullable_CONS_TOK cmlG .starT [] hr
  · exact nullable_CONS_TOK cmlG (.symbolT s) [] hr

/-- Original `firstSet_nMultOps` (`cmlNTPropsScript.sml:124`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nMultOps"]
theorem firstSet_nMultOps (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nMultOps) :: rest) =
      {.alphaT (ofString "div"), .alphaT (ofString "mod"), .starT} ∪
        {t : Token | ∃ s, t = .symbolT s ∧ validMultSym (MlString.explode s) = true} := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_MultOps⟩, cmlG_lookup_MultOps]
  rw [ite_eq_right not_nullable_MultOps, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left',
    Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with rfl | rfl | rfl | ⟨s, hs, rfl⟩
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      exact Or.inr ⟨s, ht, hs⟩
  · intro h
    rcases h with (h | h | h) | ⟨s, hs, hvalid⟩
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [firstSet_TOK, Set.mem_singleton_iff]
      exact h
    · refine ⟨_, Or.inr (Or.inl rfl), ?_⟩
      rw [firstSet_TOK, Set.mem_singleton_iff]
      exact h
    · refine ⟨_, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
      rw [firstSet_TOK, Set.mem_singleton_iff]
      exact h
    · refine ⟨_, Or.inr (Or.inr (Or.inr ⟨s, hvalid, rfl⟩)), ?_⟩
      rw [firstSet_TOK, Set.mem_singleton_iff]
      exact hs

/-- The `cmlG` rule of `nEtuple`. -/
private theorem cmlG_lookup_Etuple :
    cmlG.rules.lookup (mkNT .nEtuple) = some (fun r =>
      r = [Symbol.tok .lparT, Symbol.nt (mkNT .nElist2), Symbol.tok .rparT]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `firstSet_nEtuple` (`cmlNTPropsScript.sml:242`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nEtuple"]
theorem firstSet_nEtuple : firstSet cmlG [Symbol.nt (mkNT .nEtuple)] = {.lparT} :=
  firstSet_nt_single _ _ _ cmlG_lookup_Etuple

/-- The `cmlG` rule of `nEliteral`. -/
private theorem cmlG_lookup_Eliteral :
    cmlG.rules.lookup (mkNT .nEliteral) = some (fun r =>
      (∃ i, r = [Symbol.tok (.intT i)]) ∨
      (∃ c, r = [Symbol.tok (.charT c)]) ∨
      (∃ m, r = [Symbol.tok (.stringT m)]) ∨
      (∃ n, r = [Symbol.tok (.wordT n)]) ∨
      (∃ m, r = [Symbol.tok (.ffiT m)])) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `firstSet_nEliteral` (`cmlNTPropsScript.sml:248`).

    Size disclosure (Q27): HOL closes this with `simp` plus one extensionality
    step; Lean walks the five literal productions of the reviewed rule table by
    hand because there is no `cmlG_applied` bundle. -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nEliteral"]
theorem firstSet_nEliteral :
    firstSet cmlG [Symbol.nt (mkNT .nEliteral)] =
      Set.range Token.intT ∪ Set.range Token.stringT ∪ Set.range Token.charT ∪
        Set.range Token.wordT ∪ Set.range Token.ffiT := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_Eliteral⟩, cmlG_lookup_Eliteral]
  have hnull : (if nullable cmlG [Symbol.nt (mkNT .nEliteral)] then firstSet cmlG [] else ∅)
      = (∅ : Set Token) := by
    split
    · rw [firstSet_NIL]
    · rfl
  rw [hnull, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left',
    Set.mem_union, Set.mem_range]
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with ⟨n, rfl⟩ | ⟨c, rfl⟩ | ⟨m, rfl⟩ | ⟨n, rfl⟩ | ⟨m, rfl⟩
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      exact Or.inl (Or.inl (Or.inl (Or.inl ⟨n, ht.symm⟩)))
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      exact Or.inl (Or.inl (Or.inr ⟨c, ht.symm⟩))
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨m, ht.symm⟩)))
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      exact Or.inl (Or.inr ⟨n, ht.symm⟩)
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      exact Or.inr ⟨m, ht.symm⟩
  · intro h
    rcases h with h | h
    · rcases h with h | h
      · rcases h with h | h
        · rcases h with ⟨n, hn⟩ | ⟨m, hm⟩
          · refine ⟨_, Or.inl ⟨n, rfl⟩, ?_⟩
            rw [firstSet_TOK, Set.mem_singleton_iff]
            exact hn.symm
          · refine ⟨_, Or.inr (Or.inr (Or.inl ⟨m, rfl⟩)), ?_⟩
            rw [firstSet_TOK, Set.mem_singleton_iff]
            exact hm.symm
        · rcases h with ⟨c, hc⟩
          refine ⟨_, Or.inr (Or.inl ⟨c, rfl⟩), ?_⟩
          rw [firstSet_TOK, Set.mem_singleton_iff]
          exact hc.symm
      · rcases h with ⟨n, hn⟩
        refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inl ⟨n, rfl⟩))), ?_⟩
        rw [firstSet_TOK, Set.mem_singleton_iff]
        exact hn.symm
    · rcases h with ⟨m, hm⟩
      refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inr ⟨m, rfl⟩))), ?_⟩
      rw [firstSet_TOK, Set.mem_singleton_iff]
      exact hm.symm

/-- The `cmlG` rule of `nUQConstructorName`. -/
private theorem cmlG_lookup_UQConstructorName :
    cmlG.rules.lookup (mkNT .nUQConstructorName) = some (fun r =>
      ∃ s, s ≠ ofString "" ∧ isUpperChar (strsub s 0) = true ∧
        r = [Symbol.tok (.alphaT s)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nUQConstructorName` has only a token-headed production, so it is never
    nullable. -/
private theorem not_nullable_UQConstructorName :
    ¬ nullable cmlG [Symbol.nt (mkNT .nUQConstructorName)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_UQConstructorName, Option.some.injEq] at hlook
  have hmem' : ∃ s, s ≠ ofString "" ∧ isUpperChar (strsub s 0) = true ∧
      r = [Symbol.tok (.alphaT s)] := by
    rw [← hlook] at hmem
    simpa using hmem
  obtain ⟨s, -, -, rfl⟩ := hmem'
  exact nullable_CONS_TOK cmlG (.alphaT s) [] hr

/-- Original `firstSet_nUQConstructorName` (`cmlNTPropsScript.sml:197`).

    Size disclosure (Q27): HOL closes this with `simp` plus extensionality; the
    Lean proof additionally discharges non-nullability by hand because there is
    no `cmlG_FDOM` bundle. -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nUQConstructorName"]
theorem firstSet_nUQConstructorName (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nUQConstructorName) :: rest) =
      {t : Token | ∃ s, s ≠ ofString "" ∧ isUpperChar (strsub s 0) = true ∧
        t = .alphaT s} := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_UQConstructorName⟩, cmlG_lookup_UQConstructorName]
  rw [ite_eq_right not_nullable_UQConstructorName, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left']
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with ⟨s, hne, hup, rfl⟩
    rw [firstSet_TOK, Set.mem_singleton_iff] at ht
    exact ⟨s, hne, hup, ht⟩
  · rintro ⟨s, hne, hup, hs⟩
    refine ⟨_, ⟨s, hne, hup, rfl⟩, ?_⟩
    rw [firstSet_TOK, Set.mem_singleton_iff]
    exact hs

/-- The `cmlG` rule of `nV`. -/
private theorem cmlG_lookup_V :
    cmlG.rules.lookup (mkNT .nV) = some (fun r =>
      (∃ s, s ∉ ({(ofString "before"), (ofString "div"), (ofString "mod"),
          (ofString "o")} : Set MlString) ∧
          s ≠ ofString "" ∧
          isUpperChar (strsub s 0) = false ∧
          r = [Symbol.tok (.alphaT s)]) ∨
      (∃ s, validPrefixSym (MlString.explode s) = true ∧
        r = [Symbol.tok (.symbolT s)])) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nV` has only token-headed productions, so it is never nullable. -/
private theorem not_nullable_V : ¬ nullable cmlG [Symbol.nt (mkNT .nV)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_V, Option.some.injEq] at hlook
  have hmem' : (∃ s, s ∉ ({(ofString "before"), (ofString "div"), (ofString "mod"),
          (ofString "o")} : Set MlString) ∧
          s ≠ ofString "" ∧
          isUpperChar (strsub s 0) = false ∧
          r = [Symbol.tok (.alphaT s)]) ∨
      (∃ s, validPrefixSym (MlString.explode s) = true ∧
        r = [Symbol.tok (.symbolT s)]) := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with ⟨s, -, -, -, rfl⟩ | ⟨s, -, rfl⟩
  · exact nullable_CONS_TOK cmlG (.alphaT s) [] hr
  · exact nullable_CONS_TOK cmlG (.symbolT s) [] hr

/-- Original `firstSet_nV` (`cmlNTPropsScript.sml:178`).

    Size disclosure (Q27): HOL closes this with `simp` plus extensionality; the
    Lean proof walks the two predicate-guarded productions directly (no
    `cmlG_applied`) and discharges non-nullability by hand (no `cmlG_FDOM`).
    HOL's `¬isUpper (strsub s 0)` is `isUpperChar (strsub s 0) = false`, and
    `s ∉ {before; div; mod; o}` is spelled out as the four disequalities in
    HOL's statement order. -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nV"]
theorem firstSet_nV (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nV) :: rest) =
      {t : Token | ∃ s, s ≠ ofString "" ∧ isUpperChar (strsub s 0) = false ∧
        s ≠ ofString "before" ∧ s ≠ ofString "div" ∧ s ≠ ofString "mod" ∧
        s ≠ ofString "o" ∧ t = .alphaT s} ∪
        {t : Token | ∃ s, t = .symbolT s ∧
          validPrefixSym (MlString.explode s) = true} := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_V⟩, cmlG_lookup_V]
  rw [ite_eq_right not_nullable_V, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left',
    Set.mem_union]
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with ⟨s, hnot, hne, hup, rfl⟩ | ⟨s, hvalid, rfl⟩
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      obtain ⟨h1, h2, h3, h4⟩ := hnot
      exact Or.inl ⟨s, hne, hup, h1, h2, h3, h4, ht⟩
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      exact Or.inr ⟨s, ht, hvalid⟩
  · rintro (⟨s, hne, hup, h1, h2, h3, h4, hs⟩ | ⟨s, hs, hvalid⟩)
    · refine ⟨_, Or.inl ⟨s, ?_, hne, hup, rfl⟩, ?_⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨h1, h2, h3, h4⟩
      · rw [firstSet_TOK, Set.mem_singleton_iff]
        exact hs
    · refine ⟨_, Or.inr ⟨s, hvalid, rfl⟩, ?_⟩
      rw [firstSet_TOK, Set.mem_singleton_iff]
      exact hs

/-- HOL's boolean implication `a ⇒ b` on `Bool` results. -/
private theorem boolImp_of_or (a b : Bool) :
    (a = false ∨ b = false) → (a = true → b = false) := by
  intro h ha
  rcases h with h | h
  · rw [h] at ha
    simp at ha
  · exact h

/-- The converse of `boolImp_of_or`. -/
private theorem or_of_boolImp (a b : Bool) :
    (a = true → b = false) → (a = false ∨ b = false) := by
  intro h
  cases a
  · exact Or.inl rfl
  · exact Or.inr (h rfl)

/-- The `cmlG` rule of `nConstructorName`. -/
private theorem cmlG_lookup_ConstructorName :
    cmlG.rules.lookup (mkNT .nConstructorName) = some (fun r =>
      r = [Symbol.nt (mkNT .nUQConstructorName)] ∨
      (∃ str s, s ≠ (ofString "") ∧
        isAlphaChar (strsub s 0) = true ∧
        isUpperChar (strsub s 0) = true ∧
        r = [Symbol.tok (.longidT str s)])) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nConstructorName` is never nullable: `nUQConstructorName` is not and the
    longid production is token-headed. -/
private theorem not_nullable_ConstructorName :
    ¬ nullable cmlG [Symbol.nt (mkNT .nConstructorName)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_ConstructorName, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.nt (mkNT .nUQConstructorName)] ∨
      (∃ str s, s ≠ (ofString "") ∧
        isAlphaChar (strsub s 0) = true ∧
        isUpperChar (strsub s 0) = true ∧
        r = [Symbol.tok (.longidT str s)]) := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | ⟨str, s, -, -, -, rfl⟩
  · exact not_nullable_UQConstructorName hr
  · exact nullable_CONS_TOK cmlG (.longidT str s) [] hr

/-- Original `firstSet_nConstructorName` (`cmlNTPropsScript.sml:205`).

    Size disclosure (Q27): HOL closes this with two `simp` passes plus one
    extensionality step; the Lean proof walks the two productions (the
    `nUQConstructorName` one through the ported first-set theorem) and proves
    non-nullability by hand because there is no `cmlG_FDOM` bundle. -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nConstructorName"]
theorem firstSet_nConstructorName (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nConstructorName) :: rest) =
      {t : Token | ∃ str s, s ≠ ofString "" ∧ isAlphaChar (strsub s 0) = true ∧
        isUpperChar (strsub s 0) = true ∧ t = .longidT str s} ∪
        {t : Token | ∃ s, s ≠ ofString "" ∧ isUpperChar (strsub s 0) = true ∧
          t = .alphaT s} := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_ConstructorName⟩, cmlG_lookup_ConstructorName]
  rw [ite_eq_right not_nullable_ConstructorName, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left',
    Set.mem_union]
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with rfl | ⟨str, s, hne, halpha, hup, rfl⟩
    · rw [firstSet_nUQConstructorName, Set.mem_ofPred_eq] at ht
      obtain ⟨s, hne, hup, hs⟩ := ht
      exact Or.inr ⟨s, hne, hup, hs⟩
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      exact Or.inl ⟨str, s, hne, halpha, hup, ht⟩
  · rintro (⟨str, s, hne, halpha, hup, hs⟩ | ⟨s, hne, hup, hs⟩)
    · refine ⟨_, Or.inr ⟨str, s, hne, halpha, hup, rfl⟩, ?_⟩
      rw [firstSet_TOK, Set.mem_singleton_iff]
      exact hs
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [firstSet_nUQConstructorName, Set.mem_ofPred_eq]
      exact ⟨s, hne, hup, hs⟩

/-- The `cmlG` rule of `nFQV`. -/
private theorem cmlG_lookup_FQV :
    cmlG.rules.lookup (mkNT .nFQV) = some (fun r =>
      r = [Symbol.nt (mkNT .nV)] ∨
      (∃ str s, s ≠ (ofString "") ∧
        (isAlphaChar (strsub s 0) = false ∨ isUpperChar (strsub s 0) = false) ∧
        r = [Symbol.tok (.longidT str s)])) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nFQV` is never nullable: `nV` is not and the longid production is
    token-headed. -/
private theorem not_nullable_FQV : ¬ nullable cmlG [Symbol.nt (mkNT .nFQV)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_FQV, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.nt (mkNT .nV)] ∨
      (∃ str s, s ≠ (ofString "") ∧
        (isAlphaChar (strsub s 0) = false ∨ isUpperChar (strsub s 0) = false) ∧
        r = [Symbol.tok (.longidT str s)]) := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | ⟨str, s, -, -, rfl⟩
  · exact not_nullable_V hr
  · exact nullable_CONS_TOK cmlG (.longidT str s) [] hr

/-- Original `firstSet_nFQV` (`cmlNTPropsScript.sml:188`).

    Size disclosure (Q27): HOL closes this with `simp` plus one extensionality
    step; the Lean proof walks both productions (the `nV` one through the ported
    `firstSet_nV`) and proves non-nullability by hand. HOL's boolean implication
    `isAlpha (strsub i 0) ⇒ ¬isUpper (strsub i 0)` is kept as an implication in
    the statement; the reviewed rule stores it as the equivalent disjunction,
    bridged by `boolImp_of_or`/`or_of_boolImp`. -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nFQV"]
theorem firstSet_nFQV :
    firstSet cmlG [Symbol.nt (mkNT .nFQV)] =
      firstSet cmlG [Symbol.nt (mkNT .nV)] ∪
        {t : Token | ∃ str s, s ≠ ofString "" ∧
          (isAlphaChar (strsub s 0) = true → isUpperChar (strsub s 0) = false) ∧
          t = .longidT str s} := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_FQV⟩, cmlG_lookup_FQV]
  have hnull : (if nullable cmlG [Symbol.nt (mkNT .nFQV)] then firstSet cmlG [] else ∅)
      = (∅ : Set Token) := by
    split
    · rw [firstSet_NIL]
    · rfl
  rw [hnull, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left',
    Set.mem_union]
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with rfl | ⟨str, s, hne, hor, rfl⟩
    · exact Or.inl ht
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      exact Or.inr ⟨str, s, hne, boolImp_of_or _ _ hor, ht⟩
  · rintro (h | ⟨str, s, hne, himp, hs⟩)
    · exact ⟨_, Or.inl rfl, h⟩
    · refine ⟨_, Or.inr ⟨str, s, hne, or_of_boolImp _ _ himp, rfl⟩, ?_⟩
      rw [firstSet_TOK, Set.mem_singleton_iff]
      exact hs

/-- The `cmlG` rule of `nEbase`. -/
private theorem cmlG_lookup_Ebase :
    cmlG.rules.lookup (mkNT .nEbase) = some (fun r =>
      r = [Symbol.tok .lparT, Symbol.nt (mkNT .nEseq), Symbol.tok .rparT] ∨
      r = [Symbol.nt (mkNT .nEtuple)] ∨
      r = [Symbol.tok .lparT, Symbol.tok .rparT] ∨
      r = [Symbol.nt (mkNT .nFQV)] ∨
      r = [Symbol.nt (mkNT .nConstructorName)] ∨
      r = [Symbol.nt (mkNT .nEliteral)] ∨
      r = [Symbol.tok .letT, Symbol.nt (mkNT .nLetDecs), Symbol.tok .inT,
        Symbol.nt (mkNT .nEseq), Symbol.tok .endT] ∨
      r = [Symbol.tok .lbrackT, Symbol.tok .rbrackT] ∨
      r = [Symbol.tok .lbrackT, Symbol.nt (mkNT .nElist1), Symbol.tok .rbrackT] ∨
      r = [Symbol.tok .opT, Symbol.nt (mkNT .nOpID)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `firstSet_nEbase` (`cmlNTPropsScript.sml:266`).

    Size disclosure (Q27): HOL closes this with `simp` plus one extensionality
    step; the Lean proof walks the nine productions of the reviewed rule table,
    reading the four single-nonterminal ones off the ported
    `firstSet_nEtuple`/`firstSet_nFQV`/`firstSet_nEliteral`/
    `firstSet_nConstructorName`. -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nEbase"]
theorem firstSet_nEbase :
    firstSet cmlG [Symbol.nt (mkNT .nEbase)] =
      {.letT, .lparT, .lbrackT, .opT} ∪ firstSet cmlG [Symbol.nt (mkNT .nFQV)] ∪
        firstSet cmlG [Symbol.nt (mkNT .nEliteral)] ∪
        firstSet cmlG [Symbol.nt (mkNT .nConstructorName)] := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_Ebase⟩, cmlG_lookup_Ebase]
  have hnull : (if nullable cmlG [Symbol.nt (mkNT .nEbase)] then firstSet cmlG [] else ∅)
      = (∅ : Set Token) := by
    split
    · rw [firstSet_NIL]
    · rfl
  rw [hnull, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left',
    Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_nEtuple, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      tauto
    · tauto
    · tauto
    · tauto
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      tauto
  · intro h
    rcases h with h | h
    · rcases h with h | h
      · rcases h with h | h
        · rcases h with h | h | h | h
          · refine ⟨[Symbol.tok .letT, Symbol.nt (mkNT .nLetDecs), Symbol.tok .inT,
              Symbol.nt (mkNT .nEseq), Symbol.tok .endT], ?_, ?_⟩
            · simp
            · rw [firstSet_TOK, Set.mem_singleton_iff]
              exact h
          · refine ⟨[Symbol.tok .lparT, Symbol.nt (mkNT .nEseq), Symbol.tok .rparT], ?_, ?_⟩
            · simp
            · rw [firstSet_TOK, Set.mem_singleton_iff]
              exact h
          · refine ⟨[Symbol.tok .lbrackT, Symbol.tok .rbrackT], ?_, ?_⟩
            · simp
            · rw [firstSet_TOK, Set.mem_singleton_iff]
              exact h
          · refine ⟨[Symbol.tok .opT, Symbol.nt (mkNT .nOpID)], ?_, ?_⟩
            · simp
            · rw [firstSet_TOK, Set.mem_singleton_iff]
              exact h
        · refine ⟨_, ?_, h⟩
          simp
      · refine ⟨_, ?_, h⟩
        simp
    · refine ⟨_, ?_, h⟩
      simp

/-- `nEtuple` starts with `(`, so it is never nullable. -/
private theorem not_nullable_Etuple : ¬ nullable cmlG [Symbol.nt (mkNT .nEtuple)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_Etuple, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.tok .lparT, Symbol.nt (mkNT .nElist2), Symbol.tok .rparT] := by
    rw [← hlook] at hmem
    simpa using hmem
  subst hmem'
  exact nullable_CONS_TOK cmlG .lparT _ hr

/-- `nEliteral` has only token-headed productions, so it is never nullable. -/
private theorem not_nullable_Eliteral : ¬ nullable cmlG [Symbol.nt (mkNT .nEliteral)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_Eliteral, Option.some.injEq] at hlook
  have hmem' : (∃ i, r = [Symbol.tok (.intT i)]) ∨
      (∃ c, r = [Symbol.tok (.charT c)]) ∨
      (∃ m, r = [Symbol.tok (.stringT m)]) ∨
      (∃ n, r = [Symbol.tok (.wordT n)]) ∨
      (∃ m, r = [Symbol.tok (.ffiT m)]) := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with ⟨i, rfl⟩ | ⟨c, rfl⟩ | ⟨m, rfl⟩ | ⟨n, rfl⟩ | ⟨m, rfl⟩
  · exact nullable_CONS_TOK cmlG (.intT i) [] hr
  · exact nullable_CONS_TOK cmlG (.charT c) [] hr
  · exact nullable_CONS_TOK cmlG (.stringT m) [] hr
  · exact nullable_CONS_TOK cmlG (.wordT n) [] hr
  · exact nullable_CONS_TOK cmlG (.ffiT m) [] hr

/-- A word headed by a non-nullable nonterminal is never nullable. -/
private theorem not_nullable_cons_of {N : Nonterminal}
    (h : ¬ nullable cmlG [Symbol.nt (mkNT N)])
    (rest : List (Symbol Token Nonterminal)) :
    ¬ nullable cmlG (Symbol.nt (mkNT N) :: rest) := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  refine h ?_
  rw [mkNT, nullable_CONS_NT]
  exact ⟨nullable_NIL cmlG, ⟨prods, hlook⟩, ⟨r, ⟨prods, hlook, hmem⟩, hr⟩⟩

/-- Original `nullable_Ebase` (`gramPropsScript.sml`): `nEbase` is never
    nullable: every production is token-headed or a single non-nullable
    nonterminal.

    Not tagged: HOL builds this name at build time inside the `appthis`
    `save_thm` loop (`gramPropsScript.sml:268`), so the name is absent from
    the script text; the pinned copy in this repository therefore does not
    textually declare it.  Same class of gap as `nextNOracle_length`. -/
theorem not_nullable_Ebase : ¬ nullableNT cmlG (mkNT .nEbase) := by
  simp only [nullableNT]
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_Ebase, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.tok .lparT, Symbol.nt (mkNT .nEseq), Symbol.tok .rparT] ∨
      r = [Symbol.nt (mkNT .nEtuple)] ∨
      r = [Symbol.tok .lparT, Symbol.tok .rparT] ∨
      r = [Symbol.nt (mkNT .nFQV)] ∨
      r = [Symbol.nt (mkNT .nConstructorName)] ∨
      r = [Symbol.nt (mkNT .nEliteral)] ∨
      r = [Symbol.tok .letT, Symbol.nt (mkNT .nLetDecs), Symbol.tok .inT,
        Symbol.nt (mkNT .nEseq), Symbol.tok .endT] ∨
      r = [Symbol.tok .lbrackT, Symbol.tok .rbrackT] ∨
      r = [Symbol.tok .lbrackT, Symbol.nt (mkNT .nElist1), Symbol.tok .rbrackT] ∨
      r = [Symbol.tok .opT, Symbol.nt (mkNT .nOpID)] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact nullable_CONS_TOK cmlG .lparT _ hr
  · exact not_nullable_Etuple hr
  · exact nullable_CONS_TOK cmlG .lparT _ hr
  · exact not_nullable_FQV hr
  · exact not_nullable_ConstructorName hr
  · exact not_nullable_Eliteral hr
  · exact nullable_CONS_TOK cmlG .letT _ hr
  · exact nullable_CONS_TOK cmlG .lbrackT _ hr
  · exact nullable_CONS_TOK cmlG .lbrackT _ hr
  · exact nullable_CONS_TOK cmlG .opT _ hr

/-- The `cmlG` rule of `nEapp`. -/
private theorem cmlG_lookup_Eapp :
    cmlG.rules.lookup (mkNT .nEapp) = some (fun r =>
      r = [Symbol.nt (mkNT .nEapp), Symbol.nt (mkNT .nEbase)] ∨
      r = [Symbol.nt (mkNT .nEbase)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `nullable_Eapp` (`gramPropsScript.sml`): `nEapp` is never
    nullable: its two productions are headed by `nEapp` and `nEbase`, whose
    tail `nEbase` is not nullable.

    Not tagged, for the same reason as `not_nullable_Ebase`: HOL generates the
    name inside the `appthis` `save_thm` loop, so no textual declaration exists
    in the pinned script. -/
theorem not_nullable_Eapp : ¬ nullableNT cmlG (mkNT .nEapp) := by
  simp only [nullableNT]
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_Eapp, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.nt (mkNT .nEapp), Symbol.nt (mkNT .nEbase)] ∨
      r = [Symbol.nt (mkNT .nEbase)] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl
  · rw [mkNT, nullable_CONS_NT] at hr
    exact not_nullable_Ebase hr.1
  · exact not_nullable_Ebase hr

/-- Original `firstSet_nEapp` (`cmlNTPropsScript.sml:288`).

    Size disclosure (Q27): HOL closes this through the `firstSetML` machinery
    (`firstSetML_eqn` plus two `firstSetML_def` unfoldings).  Lean has no
    `firstSetML`, so the inclusion that unfolding `firstSet_NT` cannot give is
    supplied by the grammar-generic `firstSet_nt_chain_subset` (a derivation
    induction showing every derivation from `nEapp` must switch to `nEbase`),
    and the reverse inclusion by the `nEbase` production. -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nEapp"]
theorem firstSet_nEapp :
    firstSet cmlG [Symbol.nt (mkNT .nEapp)] = firstSet cmlG [Symbol.nt (mkNT .nEbase)] := by
  apply Set.Subset.antisymm
  · refine firstSet_nt_chain_subset cmlG not_nullable_Ebase ?_
    intro r hr
    obtain ⟨prods, hlook, hmem⟩ := hr
    rw [cmlG_lookup_Eapp, Option.some.injEq] at hlook
    have hmem' : r = [Symbol.nt (mkNT .nEapp), Symbol.nt (mkNT .nEbase)] ∨
        r = [Symbol.nt (mkNT .nEbase)] := by
      rw [← hlook] at hmem
      simpa using hmem
    rcases hmem' with rfl | rfl
    · exact Or.inl ⟨[Symbol.nt (mkNT .nEbase)], rfl⟩
    · exact Or.inr ⟨[], rfl⟩
  · intro tk ht
    rw [firstSet_NT]
    rw [ite_eq_left ⟨_, cmlG_lookup_Eapp⟩, cmlG_lookup_Eapp]
    rw [ite_eq_right not_nullable_Eapp, Set.union_empty]
    refine Set.mem_iUnion₂.mpr ⟨[Symbol.nt (mkNT .nEbase)], ?_, ht⟩
    simp only [Set.mem_ofPred_eq]
    exact ⟨_, cmlG_lookup_Eapp, Or.inr rfl⟩

/-- The `cmlG` rule of `nEmult`. -/
private theorem cmlG_lookup_Emult :
    cmlG.rules.lookup (mkNT .nEmult) = some (fun r =>
      r = [Symbol.nt (mkNT .nEmult), Symbol.nt (mkNT .nMultOps),
        Symbol.nt (mkNT .nEapp)] ∨
      r = [Symbol.nt (mkNT .nEapp)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nEmult` is never nullable. -/
private theorem not_nullable_Emult : ¬ nullable cmlG [Symbol.nt (mkNT .nEmult)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_Emult, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.nt (mkNT .nEmult), Symbol.nt (mkNT .nMultOps),
      Symbol.nt (mkNT .nEapp)] ∨ r = [Symbol.nt (mkNT .nEapp)] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl
  · rw [mkNT, nullable_CONS_NT] at hr
    exact not_nullable_cons_of not_nullable_MultOps [Symbol.nt (mkNT .nEapp)] hr.1
  · exact not_nullable_Eapp hr

/-- Original `firstSet_nEmult` (`cmlNTPropsScript.sml:305`).

    Size disclosure (Q27): as for `firstSet_nEapp`, HOL uses the `firstSetML`
    machinery; Lean supplies the inclusion through `firstSet_nt_chain_subset`
    and composes the reverse one through the ported `firstSet_nEapp`. -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nEmult"]
theorem firstSet_nEmult :
    firstSet cmlG [Symbol.nt (mkNT .nEmult)] = firstSet cmlG [Symbol.nt (mkNT .nEbase)] := by
  apply Set.Subset.antisymm
  · have hsub : firstSet cmlG [Symbol.nt (mkNT .nEmult)] ⊆
        firstSet cmlG [Symbol.nt (mkNT .nEapp)] := by
      refine firstSet_nt_chain_subset (M := mkNT .nEapp) cmlG not_nullable_Eapp ?_
      intro r hr
      obtain ⟨prods, hlook, hmem⟩ := hr
      rw [cmlG_lookup_Emult, Option.some.injEq] at hlook
      have hmem' : r = [Symbol.nt (mkNT .nEmult), Symbol.nt (mkNT .nMultOps),
          Symbol.nt (mkNT .nEapp)] ∨ r = [Symbol.nt (mkNT .nEapp)] := by
        rw [← hlook] at hmem
        simpa using hmem
      rcases hmem' with rfl | rfl
      · exact Or.inl ⟨[Symbol.nt (mkNT .nMultOps), Symbol.nt (mkNT .nEapp)], rfl⟩
      · exact Or.inr ⟨[], rfl⟩
    intro tk ht
    rw [← firstSet_nEapp]
    exact hsub ht
  · intro tk ht
    rw [← firstSet_nEapp] at ht
    rw [firstSet_NT]
    rw [ite_eq_left ⟨_, cmlG_lookup_Emult⟩, cmlG_lookup_Emult]
    rw [ite_eq_right not_nullable_Emult, Set.union_empty]
    refine Set.mem_iUnion₂.mpr ⟨[Symbol.nt (mkNT .nEapp)], ?_, ht⟩
    simp only [Set.mem_ofPred_eq]
    exact ⟨_, cmlG_lookup_Emult, Or.inr rfl⟩

/-- The `cmlG` rule of `nEadd`. -/
private theorem cmlG_lookup_Eadd :
    cmlG.rules.lookup (mkNT .nEadd) = some (fun r =>
      r = [Symbol.nt (mkNT .nEadd), Symbol.nt (mkNT .nAddOps),
        Symbol.nt (mkNT .nEmult)] ∨
      r = [Symbol.nt (mkNT .nEmult)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nEadd` is never nullable. -/
private theorem not_nullable_Eadd : ¬ nullable cmlG [Symbol.nt (mkNT .nEadd)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_Eadd, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.nt (mkNT .nEadd), Symbol.nt (mkNT .nAddOps),
      Symbol.nt (mkNT .nEmult)] ∨ r = [Symbol.nt (mkNT .nEmult)] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl
  · rw [mkNT, nullable_CONS_NT] at hr
    exact not_nullable_cons_of not_nullable_AddOps [Symbol.nt (mkNT .nEmult)] hr.1
  · exact not_nullable_Emult hr

/-- Original `firstSet_nEadd` (`cmlNTPropsScript.sml:326`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nEadd"]
theorem firstSet_nEadd :
    firstSet cmlG [Symbol.nt (mkNT .nEadd)] = firstSet cmlG [Symbol.nt (mkNT .nEbase)] := by
  apply Set.Subset.antisymm
  · have hsub : firstSet cmlG [Symbol.nt (mkNT .nEadd)] ⊆
        firstSet cmlG [Symbol.nt (mkNT .nEmult)] := by
      refine firstSet_nt_chain_subset (M := mkNT .nEmult) cmlG not_nullable_Emult ?_
      intro r hr
      obtain ⟨prods, hlook, hmem⟩ := hr
      rw [cmlG_lookup_Eadd, Option.some.injEq] at hlook
      have hmem' : r = [Symbol.nt (mkNT .nEadd), Symbol.nt (mkNT .nAddOps),
          Symbol.nt (mkNT .nEmult)] ∨ r = [Symbol.nt (mkNT .nEmult)] := by
        rw [← hlook] at hmem
        simpa using hmem
      rcases hmem' with rfl | rfl
      · exact Or.inl ⟨[Symbol.nt (mkNT .nAddOps), Symbol.nt (mkNT .nEmult)], rfl⟩
      · exact Or.inr ⟨[], rfl⟩
    intro tk ht
    rw [← firstSet_nEmult]
    exact hsub ht
  · intro tk ht
    rw [← firstSet_nEmult] at ht
    rw [firstSet_NT]
    rw [ite_eq_left ⟨_, cmlG_lookup_Eadd⟩, cmlG_lookup_Eadd]
    rw [ite_eq_right not_nullable_Eadd, Set.union_empty]
    refine Set.mem_iUnion₂.mpr ⟨[Symbol.nt (mkNT .nEmult)], ?_, ht⟩
    simp only [Set.mem_ofPred_eq]
    exact ⟨_, cmlG_lookup_Eadd, Or.inr rfl⟩

/-- The `cmlG` rule of `nElistop`. -/
private theorem cmlG_lookup_Elistop :
    cmlG.rules.lookup (mkNT .nElistop) = some (fun r =>
      r = [Symbol.nt (mkNT .nEadd), Symbol.nt (mkNT .nListOps),
        Symbol.nt (mkNT .nElistop)] ∨
      r = [Symbol.nt (mkNT .nEadd)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nElistop` is never nullable. -/
private theorem not_nullable_Elistop : ¬ nullable cmlG [Symbol.nt (mkNT .nElistop)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_Elistop, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.nt (mkNT .nEadd), Symbol.nt (mkNT .nListOps),
      Symbol.nt (mkNT .nElistop)] ∨ r = [Symbol.nt (mkNT .nEadd)] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl
  · rw [mkNT, nullable_CONS_NT] at hr
    exact not_nullable_cons_of not_nullable_ListOps [Symbol.nt (mkNT .nElistop)] hr.1
  · exact not_nullable_Eadd hr

/-- Original `firstSet_nElistop` (`cmlNTPropsScript.sml:343`).  Both
    productions start with `nEadd`, so the first set is that of `nEadd`; HOL
    reaches the same through `firstSetML_eqn` and two `firstSetML_def`
    unfoldings (size disclosure, Q27). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nElistop"]
theorem firstSet_nElistop (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nElistop) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nEbase)] := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_Elistop⟩, cmlG_lookup_Elistop]
  rw [ite_eq_right not_nullable_Elistop, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left']
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with rfl | rfl
    · rw [firstSet_nt_cons_of_not_nullable cmlG
        [Symbol.nt (mkNT .nListOps), Symbol.nt (mkNT .nElistop)] not_nullable_Eadd,
        firstSet_nEadd] at ht
      exact ht
    · rw [firstSet_nEadd] at ht
      exact ht
  · intro ht
    refine ⟨[Symbol.nt (mkNT .nEadd)], ?_, ?_⟩
    · simp
    · rw [firstSet_nEadd]
      exact ht

/-- The `cmlG` rule of `nErel`. -/
private theorem cmlG_lookup_Erel :
    cmlG.rules.lookup (mkNT .nErel) = some (fun r =>
      r = [Symbol.nt (mkNT .nErel), Symbol.nt (mkNT .nRelOps),
        Symbol.nt (mkNT .nElistop)] ∨
      r = [Symbol.nt (mkNT .nElistop)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nErel` is never nullable. -/
private theorem not_nullable_Erel : ¬ nullable cmlG [Symbol.nt (mkNT .nErel)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_Erel, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.nt (mkNT .nErel), Symbol.nt (mkNT .nRelOps),
      Symbol.nt (mkNT .nElistop)] ∨ r = [Symbol.nt (mkNT .nElistop)] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl
  · rw [mkNT, nullable_CONS_NT] at hr
    exact not_nullable_cons_of not_nullable_RelOps [Symbol.nt (mkNT .nElistop)] hr.1
  · exact not_nullable_Elistop hr

private theorem firstSet_nErel_single :
    firstSet cmlG [Symbol.nt (mkNT .nErel)] = firstSet cmlG [Symbol.nt (mkNT .nEbase)] := by
  apply Set.Subset.antisymm
  · have hsub : firstSet cmlG [Symbol.nt (mkNT .nErel)] ⊆
        firstSet cmlG [Symbol.nt (mkNT .nElistop)] := by
      refine firstSet_nt_chain_subset (M := mkNT .nElistop) cmlG not_nullable_Elistop ?_
      intro r hr
      obtain ⟨prods, hlook, hmem⟩ := hr
      rw [cmlG_lookup_Erel, Option.some.injEq] at hlook
      have hmem' : r = [Symbol.nt (mkNT .nErel), Symbol.nt (mkNT .nRelOps),
          Symbol.nt (mkNT .nElistop)] ∨ r = [Symbol.nt (mkNT .nElistop)] := by
        rw [← hlook] at hmem
        simpa using hmem
      rcases hmem' with rfl | rfl
      · exact Or.inl ⟨[Symbol.nt (mkNT .nRelOps), Symbol.nt (mkNT .nElistop)], rfl⟩
      · exact Or.inr ⟨[], rfl⟩
    intro tk ht
    rw [← firstSet_nElistop (rest := [])]
    exact hsub ht
  · intro tk ht
    rw [← firstSet_nElistop (rest := [])] at ht
    rw [firstSet_NT]
    rw [ite_eq_left ⟨_, cmlG_lookup_Erel⟩, cmlG_lookup_Erel]
    rw [ite_eq_right not_nullable_Erel, Set.union_empty]
    refine Set.mem_iUnion₂.mpr ⟨[Symbol.nt (mkNT .nElistop)], ?_, ht⟩
    simp only [Set.mem_ofPred_eq]
    exact ⟨_, cmlG_lookup_Erel, Or.inr rfl⟩

/-- Original `firstSet_nErel` (`cmlNTPropsScript.sml:363`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nErel"]
theorem firstSet_nErel (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nErel) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nEbase)] := by
  rw [firstSet_nt_cons_of_not_nullable cmlG rest not_nullable_Erel]
  exact firstSet_nErel_single

/-- The `cmlG` rule of `nEcomp`. -/
private theorem cmlG_lookup_Ecomp :
    cmlG.rules.lookup (mkNT .nEcomp) = some (fun r =>
      r = [Symbol.nt (mkNT .nEcomp), Symbol.nt (mkNT .nCompOps),
        Symbol.nt (mkNT .nErel)] ∨
      r = [Symbol.nt (mkNT .nErel)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nEcomp` is never nullable. -/
private theorem not_nullable_Ecomp : ¬ nullable cmlG [Symbol.nt (mkNT .nEcomp)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_Ecomp, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.nt (mkNT .nEcomp), Symbol.nt (mkNT .nCompOps),
      Symbol.nt (mkNT .nErel)] ∨ r = [Symbol.nt (mkNT .nErel)] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl
  · rw [mkNT, nullable_CONS_NT] at hr
    exact not_nullable_cons_of not_nullable_CompOps [Symbol.nt (mkNT .nErel)] hr.1
  · exact not_nullable_Erel hr

private theorem firstSet_nEcomp_single :
    firstSet cmlG [Symbol.nt (mkNT .nEcomp)] = firstSet cmlG [Symbol.nt (mkNT .nEbase)] := by
  apply Set.Subset.antisymm
  · have hsub : firstSet cmlG [Symbol.nt (mkNT .nEcomp)] ⊆
        firstSet cmlG [Symbol.nt (mkNT .nErel)] := by
      refine firstSet_nt_chain_subset (M := mkNT .nErel) cmlG not_nullable_Erel ?_
      intro r hr
      obtain ⟨prods, hlook, hmem⟩ := hr
      rw [cmlG_lookup_Ecomp, Option.some.injEq] at hlook
      have hmem' : r = [Symbol.nt (mkNT .nEcomp), Symbol.nt (mkNT .nCompOps),
          Symbol.nt (mkNT .nErel)] ∨ r = [Symbol.nt (mkNT .nErel)] := by
        rw [← hlook] at hmem
        simpa using hmem
      rcases hmem' with rfl | rfl
      · exact Or.inl ⟨[Symbol.nt (mkNT .nCompOps), Symbol.nt (mkNT .nErel)], rfl⟩
      · exact Or.inr ⟨[], rfl⟩
    intro tk ht
    rw [← firstSet_nErel (rest := [])]
    exact hsub ht
  · intro tk ht
    rw [← firstSet_nErel (rest := [])] at ht
    rw [firstSet_NT]
    rw [ite_eq_left ⟨_, cmlG_lookup_Ecomp⟩, cmlG_lookup_Ecomp]
    rw [ite_eq_right not_nullable_Ecomp, Set.union_empty]
    refine Set.mem_iUnion₂.mpr ⟨[Symbol.nt (mkNT .nErel)], ?_, ht⟩
    simp only [Set.mem_ofPred_eq]
    exact ⟨_, cmlG_lookup_Ecomp, Or.inr rfl⟩

/-- Original `firstSet_nEcomp` (`cmlNTPropsScript.sml:381`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nEcomp"]
theorem firstSet_nEcomp (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nEcomp) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nEbase)] := by
  rw [firstSet_nt_cons_of_not_nullable cmlG rest not_nullable_Ecomp]
  exact firstSet_nEcomp_single

/-- The `cmlG` rule of `nEbefore`. -/
private theorem cmlG_lookup_Ebefore :
    cmlG.rules.lookup (mkNT .nEbefore) = some (fun r =>
      r = [Symbol.nt (mkNT .nEbefore), Symbol.tok (.alphaT (ofString "before")),
        Symbol.nt (mkNT .nEcomp)] ∨
      r = [Symbol.nt (mkNT .nEcomp)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nEbefore` is never nullable. -/
private theorem not_nullable_Ebefore : ¬ nullable cmlG [Symbol.nt (mkNT .nEbefore)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_Ebefore, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.nt (mkNT .nEbefore), Symbol.tok (.alphaT (ofString "before")),
      Symbol.nt (mkNT .nEcomp)] ∨ r = [Symbol.nt (mkNT .nEcomp)] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl
  · rw [mkNT, nullable_CONS_NT] at hr
    exact nullable_CONS_TOK cmlG (.alphaT (ofString "before")) _ hr.1
  · exact not_nullable_Ecomp hr

private theorem firstSet_nEbefore_single :
    firstSet cmlG [Symbol.nt (mkNT .nEbefore)] = firstSet cmlG [Symbol.nt (mkNT .nEbase)] := by
  apply Set.Subset.antisymm
  · have hsub : firstSet cmlG [Symbol.nt (mkNT .nEbefore)] ⊆
        firstSet cmlG [Symbol.nt (mkNT .nEcomp)] := by
      refine firstSet_nt_chain_subset (M := mkNT .nEcomp) cmlG not_nullable_Ecomp ?_
      intro r hr
      obtain ⟨prods, hlook, hmem⟩ := hr
      rw [cmlG_lookup_Ebefore, Option.some.injEq] at hlook
      have hmem' : r = [Symbol.nt (mkNT .nEbefore), Symbol.tok (.alphaT (ofString "before")),
          Symbol.nt (mkNT .nEcomp)] ∨ r = [Symbol.nt (mkNT .nEcomp)] := by
        rw [← hlook] at hmem
        simpa using hmem
      rcases hmem' with rfl | rfl
      · exact Or.inl ⟨[Symbol.tok (.alphaT (ofString "before")), Symbol.nt (mkNT .nEcomp)],
          rfl⟩
      · exact Or.inr ⟨[], rfl⟩
    intro tk ht
    rw [← firstSet_nEcomp (rest := [])]
    exact hsub ht
  · intro tk ht
    rw [← firstSet_nEcomp (rest := [])] at ht
    rw [firstSet_NT]
    rw [ite_eq_left ⟨_, cmlG_lookup_Ebefore⟩, cmlG_lookup_Ebefore]
    rw [ite_eq_right not_nullable_Ebefore, Set.union_empty]
    refine Set.mem_iUnion₂.mpr ⟨[Symbol.nt (mkNT .nEcomp)], ?_, ht⟩
    simp only [Set.mem_ofPred_eq]
    exact ⟨_, cmlG_lookup_Ebefore, Or.inr rfl⟩

/-- Original `firstSet_nEbefore` (`cmlNTPropsScript.sml:398`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nEbefore"]
theorem firstSet_nEbefore (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nEbefore) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nEbase)] := by
  rw [firstSet_nt_cons_of_not_nullable cmlG rest not_nullable_Ebefore]
  exact firstSet_nEbefore_single

/-- The `cmlG` rule of `nEtyped`. -/
private theorem cmlG_lookup_Etyped :
    cmlG.rules.lookup (mkNT .nEtyped) = some (fun r =>
      r = [Symbol.nt (mkNT .nEbefore)] ∨
      r = [Symbol.nt (mkNT .nEbefore), Symbol.tok .colonT, Symbol.nt (mkNT .nType)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nEtyped` is never nullable: both productions are headed by `nEbefore`. -/
private theorem not_nullable_Etyped : ¬ nullable cmlG [Symbol.nt (mkNT .nEtyped)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_Etyped, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.nt (mkNT .nEbefore)] ∨
      r = [Symbol.nt (mkNT .nEbefore), Symbol.tok .colonT, Symbol.nt (mkNT .nType)] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl
  · exact not_nullable_Ebefore hr
  · exact not_nullable_cons_of not_nullable_Ebefore
      [Symbol.tok .colonT, Symbol.nt (mkNT .nType)] hr

/-- Original `firstSet_nEtyped` (`cmlNTPropsScript.sml:416`).  Both productions
    start with `nEbefore`, so the first set is that of `nEbefore`; HOL reaches
    the same through `firstSetML_eqn` and two `firstSetML_def` unfoldings (size
    disclosure, Q27). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nEtyped"]
theorem firstSet_nEtyped (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nEtyped) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nEbase)] := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_Etyped⟩, cmlG_lookup_Etyped]
  rw [ite_eq_right not_nullable_Etyped, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left']
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with rfl | rfl
    · rw [firstSet_nEbefore (rest := [])] at ht
      exact ht
    · rw [firstSet_nt_cons_of_not_nullable cmlG
        [Symbol.tok .colonT, Symbol.nt (mkNT .nType)] not_nullable_Ebefore,
        firstSet_nEbefore (rest := [])] at ht
      exact ht
  · intro ht
    refine ⟨[Symbol.nt (mkNT .nEbefore)], ?_, ?_⟩
    · simp
    · rw [firstSet_nEbefore (rest := [])]
      exact ht

/-- The `cmlG` rule of `nElogicAND`. -/
private theorem cmlG_lookup_ElogicAND :
    cmlG.rules.lookup (mkNT .nElogicAND) = some (fun r =>
      r = [Symbol.nt (mkNT .nElogicAND), Symbol.tok .andalsoT,
        Symbol.nt (mkNT .nEtyped)] ∨
      r = [Symbol.nt (mkNT .nEtyped)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nElogicAND` is never nullable. -/
private theorem not_nullable_ElogicAND : ¬ nullable cmlG [Symbol.nt (mkNT .nElogicAND)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_ElogicAND, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.nt (mkNT .nElogicAND), Symbol.tok .andalsoT,
      Symbol.nt (mkNT .nEtyped)] ∨ r = [Symbol.nt (mkNT .nEtyped)] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl
  · rw [mkNT, nullable_CONS_NT] at hr
    exact nullable_CONS_TOK cmlG .andalsoT _ hr.1
  · exact not_nullable_Etyped hr

private theorem firstSet_nElogicAND_single :
    firstSet cmlG [Symbol.nt (mkNT .nElogicAND)] =
      firstSet cmlG [Symbol.nt (mkNT .nEbase)] := by
  apply Set.Subset.antisymm
  · have hsub : firstSet cmlG [Symbol.nt (mkNT .nElogicAND)] ⊆
        firstSet cmlG [Symbol.nt (mkNT .nEtyped)] := by
      refine firstSet_nt_chain_subset (M := mkNT .nEtyped) cmlG not_nullable_Etyped ?_
      intro r hr
      obtain ⟨prods, hlook, hmem⟩ := hr
      rw [cmlG_lookup_ElogicAND, Option.some.injEq] at hlook
      have hmem' : r = [Symbol.nt (mkNT .nElogicAND), Symbol.tok .andalsoT,
          Symbol.nt (mkNT .nEtyped)] ∨ r = [Symbol.nt (mkNT .nEtyped)] := by
        rw [← hlook] at hmem
        simpa using hmem
      rcases hmem' with rfl | rfl
      · exact Or.inl ⟨[Symbol.tok .andalsoT, Symbol.nt (mkNT .nEtyped)], rfl⟩
      · exact Or.inr ⟨[], rfl⟩
    intro tk ht
    rw [← firstSet_nEtyped (rest := [])]
    exact hsub ht
  · intro tk ht
    rw [← firstSet_nEtyped (rest := [])] at ht
    rw [firstSet_NT]
    rw [ite_eq_left ⟨_, cmlG_lookup_ElogicAND⟩, cmlG_lookup_ElogicAND]
    rw [ite_eq_right not_nullable_ElogicAND, Set.union_empty]
    refine Set.mem_iUnion₂.mpr ⟨[Symbol.nt (mkNT .nEtyped)], ?_, ht⟩
    simp only [Set.mem_ofPred_eq]
    exact ⟨_, cmlG_lookup_ElogicAND, Or.inr rfl⟩

/-- Original `firstSet_nElogicAND` (`cmlNTPropsScript.sml:435`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nElogicAND"]
theorem firstSet_nElogicAND (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nElogicAND) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nEbase)] := by
  rw [firstSet_nt_cons_of_not_nullable cmlG rest not_nullable_ElogicAND]
  exact firstSet_nElogicAND_single

/-- The `cmlG` rule of `nElogicOR`. -/
private theorem cmlG_lookup_ElogicOR :
    cmlG.rules.lookup (mkNT .nElogicOR) = some (fun r =>
      r = [Symbol.nt (mkNT .nElogicOR), Symbol.tok .orelseT,
        Symbol.nt (mkNT .nElogicAND)] ∨
      r = [Symbol.nt (mkNT .nElogicAND)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nElogicOR` is never nullable. -/
private theorem not_nullable_ElogicOR : ¬ nullable cmlG [Symbol.nt (mkNT .nElogicOR)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_ElogicOR, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.nt (mkNT .nElogicOR), Symbol.tok .orelseT,
      Symbol.nt (mkNT .nElogicAND)] ∨ r = [Symbol.nt (mkNT .nElogicAND)] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl
  · rw [mkNT, nullable_CONS_NT] at hr
    exact nullable_CONS_TOK cmlG .orelseT _ hr.1
  · exact not_nullable_ElogicAND hr

private theorem firstSet_nElogicOR_single :
    firstSet cmlG [Symbol.nt (mkNT .nElogicOR)] =
      firstSet cmlG [Symbol.nt (mkNT .nEbase)] := by
  apply Set.Subset.antisymm
  · have hsub : firstSet cmlG [Symbol.nt (mkNT .nElogicOR)] ⊆
        firstSet cmlG [Symbol.nt (mkNT .nElogicAND)] := by
      refine firstSet_nt_chain_subset (M := mkNT .nElogicAND) cmlG not_nullable_ElogicAND ?_
      intro r hr
      obtain ⟨prods, hlook, hmem⟩ := hr
      rw [cmlG_lookup_ElogicOR, Option.some.injEq] at hlook
      have hmem' : r = [Symbol.nt (mkNT .nElogicOR), Symbol.tok .orelseT,
          Symbol.nt (mkNT .nElogicAND)] ∨ r = [Symbol.nt (mkNT .nElogicAND)] := by
        rw [← hlook] at hmem
        simpa using hmem
      rcases hmem' with rfl | rfl
      · exact Or.inl ⟨[Symbol.tok .orelseT, Symbol.nt (mkNT .nElogicAND)], rfl⟩
      · exact Or.inr ⟨[], rfl⟩
    intro tk ht
    rw [← firstSet_nElogicAND (rest := [])]
    exact hsub ht
  · intro tk ht
    rw [← firstSet_nElogicAND (rest := [])] at ht
    rw [firstSet_NT]
    rw [ite_eq_left ⟨_, cmlG_lookup_ElogicOR⟩, cmlG_lookup_ElogicOR]
    rw [ite_eq_right not_nullable_ElogicOR, Set.union_empty]
    refine Set.mem_iUnion₂.mpr ⟨[Symbol.nt (mkNT .nElogicAND)], ?_, ht⟩
    simp only [Set.mem_ofPred_eq]
    exact ⟨_, cmlG_lookup_ElogicOR, Or.inr rfl⟩

/-- Original `firstSet_nElogicOR` (`cmlNTPropsScript.sml:455`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nElogicOR"]
theorem firstSet_nElogicOR (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nElogicOR) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nEbase)] := by
  rw [firstSet_nt_cons_of_not_nullable cmlG rest not_nullable_ElogicOR]
  exact firstSet_nElogicOR_single

/-- The `cmlG` rule of `nEhandle`. -/
private theorem cmlG_lookup_Ehandle :
    cmlG.rules.lookup (mkNT .nEhandle) = some (fun r =>
      r = [Symbol.nt (mkNT .nElogicOR)] ∨
      r = [Symbol.nt (mkNT .nElogicOR), Symbol.tok .handleT, Symbol.nt (mkNT .nPEs)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nEhandle` is never nullable: both productions are headed by `nElogicOR`. -/
private theorem not_nullable_Ehandle : ¬ nullable cmlG [Symbol.nt (mkNT .nEhandle)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_Ehandle, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.nt (mkNT .nElogicOR)] ∨
      r = [Symbol.nt (mkNT .nElogicOR), Symbol.tok .handleT, Symbol.nt (mkNT .nPEs)] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl
  · exact not_nullable_ElogicOR hr
  · exact not_nullable_cons_of not_nullable_ElogicOR
      [Symbol.tok .handleT, Symbol.nt (mkNT .nPEs)] hr

/-- Original `firstSet_nEhandle` (`cmlNTPropsScript.sml:475`).  Both productions
    start with `nElogicOR`, so the first set is that of `nElogicOR` (size
    disclosure, Q27: HOL uses `firstSetML_eqn` plus two `firstSetML_def`
    unfoldings). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nEhandle"]
theorem firstSet_nEhandle (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nEhandle) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nEbase)] := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_Ehandle⟩, cmlG_lookup_Ehandle]
  rw [ite_eq_right not_nullable_Ehandle, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left']
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with rfl | rfl
    · rw [firstSet_nElogicOR (rest := [])] at ht
      exact ht
    · rw [firstSet_nt_cons_of_not_nullable cmlG
        [Symbol.tok .handleT, Symbol.nt (mkNT .nPEs)] not_nullable_ElogicOR,
        firstSet_nElogicOR (rest := [])] at ht
      exact ht
  · intro ht
    refine ⟨[Symbol.nt (mkNT .nElogicOR)], ?_, ?_⟩
    · simp
    · rw [firstSet_nElogicOR (rest := [])]
      exact ht

/-- The `cmlG` rule of `nE`. -/
private theorem cmlG_lookup_E :
    cmlG.rules.lookup (mkNT .nE) = some (fun r =>
      r = [Symbol.tok .ifT, Symbol.nt (mkNT .nE), Symbol.tok .thenT,
        Symbol.nt (mkNT .nE), Symbol.tok .elseT, Symbol.nt (mkNT .nE)] ∨
      r = [Symbol.tok .caseT, Symbol.nt (mkNT .nE), Symbol.tok .ofT,
        Symbol.nt (mkNT .nPEs)] ∨
      r = [Symbol.tok .fnT, Symbol.nt (mkNT .nPattern), Symbol.tok .darrowT,
        Symbol.nt (mkNT .nE)] ∨
      r = [Symbol.tok .raiseT, Symbol.nt (mkNT .nE)] ∨
      r = [Symbol.nt (mkNT .nEhandle)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nE` is never nullable: four token-headed productions and the non-nullable
    `nEhandle`. -/
private theorem not_nullable_E : ¬ nullable cmlG [Symbol.nt (mkNT .nE)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_E, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.tok .ifT, Symbol.nt (mkNT .nE), Symbol.tok .thenT,
      Symbol.nt (mkNT .nE), Symbol.tok .elseT, Symbol.nt (mkNT .nE)] ∨
      r = [Symbol.tok .caseT, Symbol.nt (mkNT .nE), Symbol.tok .ofT,
        Symbol.nt (mkNT .nPEs)] ∨
      r = [Symbol.tok .fnT, Symbol.nt (mkNT .nPattern), Symbol.tok .darrowT,
        Symbol.nt (mkNT .nE)] ∨
      r = [Symbol.tok .raiseT, Symbol.nt (mkNT .nE)] ∨
      r = [Symbol.nt (mkNT .nEhandle)] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl | rfl | rfl | rfl
  · exact nullable_CONS_TOK cmlG .ifT _ hr
  · exact nullable_CONS_TOK cmlG .caseT _ hr
  · exact nullable_CONS_TOK cmlG .fnT _ hr
  · exact nullable_CONS_TOK cmlG .raiseT _ hr
  · exact not_nullable_Ehandle hr

/-- Original `firstSet_nE` (`cmlNTPropsScript.sml:496`).

    Size disclosure (Q27): HOL closes this through `firstSetML_eqn` and two
    `firstSetML_def` unfoldings; the Lean proof walks the five productions
    (the `nEhandle` one through the ported `firstSet_nEhandle`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nE"]
theorem firstSet_nE (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nE) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nEbase)] ∪ {.ifT, .caseT, .fnT, .raiseT} := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_E⟩, cmlG_lookup_E]
  rw [ite_eq_right not_nullable_E, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left',
    Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_nEhandle (rest := [])] at ht
      exact Or.inl ht
  · intro h
    rcases h with h | h | h | h | h
    · refine ⟨[Symbol.nt (mkNT .nEhandle)], ?_, ?_⟩
      · simp
      · rw [firstSet_nEhandle (rest := [])]
        exact h
    · refine ⟨[Symbol.tok .ifT, Symbol.nt (mkNT .nE), Symbol.tok .thenT,
        Symbol.nt (mkNT .nE), Symbol.tok .elseT, Symbol.nt (mkNT .nE)], ?_, ?_⟩
      · simp
      · rw [firstSet_TOK, Set.mem_singleton_iff]
        exact h
    · refine ⟨[Symbol.tok .caseT, Symbol.nt (mkNT .nE), Symbol.tok .ofT,
        Symbol.nt (mkNT .nPEs)], ?_, ?_⟩
      · simp
      · rw [firstSet_TOK, Set.mem_singleton_iff]
        exact h
    · refine ⟨[Symbol.tok .fnT, Symbol.nt (mkNT .nPattern), Symbol.tok .darrowT,
        Symbol.nt (mkNT .nE)], ?_, ?_⟩
      · simp
      · rw [firstSet_TOK, Set.mem_singleton_iff]
        exact h
    · refine ⟨[Symbol.tok .raiseT, Symbol.nt (mkNT .nE)], ?_, ?_⟩
      · simp
      · rw [firstSet_TOK, Set.mem_singleton_iff]
        exact h

/-- The `cmlG` rule of `nEseq`. -/
private theorem cmlG_lookup_Eseq :
    cmlG.rules.lookup (mkNT .nEseq) = some (fun r =>
      r = [Symbol.nt (mkNT .nE), Symbol.tok .semicolonT, Symbol.nt (mkNT .nEseq)] ∨
      r = [Symbol.nt (mkNT .nE)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nEseq` is never nullable: both productions are headed by `nE`. -/
private theorem not_nullable_Eseq : ¬ nullable cmlG [Symbol.nt (mkNT .nEseq)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_Eseq, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.nt (mkNT .nE), Symbol.tok .semicolonT,
      Symbol.nt (mkNT .nEseq)] ∨ r = [Symbol.nt (mkNT .nE)] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl
  · exact not_nullable_cons_of not_nullable_E
      [Symbol.tok .semicolonT, Symbol.nt (mkNT .nEseq)] hr
  · exact not_nullable_E hr

/-- Original `firstSet_nEseq` (`cmlNTPropsScript.sml:527`).  Both productions
    start with `nE`, so the first set is that of `nE`; HOL reaches the same
    through `firstSet_NT` plus `firstSet_nE` (size disclosure, Q27). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nEseq"]
theorem firstSet_nEseq (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nEseq) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nE)] := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_Eseq⟩, cmlG_lookup_Eseq]
  rw [ite_eq_right not_nullable_Eseq, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left']
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with rfl | rfl
    · rw [firstSet_nt_cons_of_not_nullable cmlG
        [Symbol.tok .semicolonT, Symbol.nt (mkNT .nEseq)] not_nullable_E] at ht
      exact ht
    · exact ht
  · intro ht
    refine ⟨[Symbol.nt (mkNT .nE)], ?_, ?_⟩
    · simp
    · exact ht

/-- The `cmlG` rule of `nElist1`. -/
private theorem cmlG_lookup_Elist1 :
    cmlG.rules.lookup (mkNT .nElist1) = some (fun r =>
      r = [Symbol.nt (mkNT .nE)] ∨
      r = [Symbol.nt (mkNT .nE), Symbol.tok .commaT, Symbol.nt (mkNT .nElist1)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nElist1` is never nullable: both productions are headed by `nE`. -/
private theorem not_nullable_Elist1 : ¬ nullable cmlG [Symbol.nt (mkNT .nElist1)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_Elist1, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.nt (mkNT .nE)] ∨
      r = [Symbol.nt (mkNT .nE), Symbol.tok .commaT, Symbol.nt (mkNT .nElist1)] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl
  · exact not_nullable_E hr
  · exact not_nullable_cons_of not_nullable_E
      [Symbol.tok .commaT, Symbol.nt (mkNT .nElist1)] hr

/-- Original `firstSet_nElist1` (`cmlNTPropsScript.sml:562`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nElist1"]
theorem firstSet_nElist1 (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nElist1) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nE)] := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_Elist1⟩, cmlG_lookup_Elist1]
  rw [ite_eq_right not_nullable_Elist1, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left']
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with rfl | rfl
    · exact ht
    · rw [firstSet_nt_cons_of_not_nullable cmlG
        [Symbol.tok .commaT, Symbol.nt (mkNT .nElist1)] not_nullable_E] at ht
      exact ht
  · intro ht
    refine ⟨[Symbol.nt (mkNT .nE)], ?_, ?_⟩
    · simp
    · exact ht

/-- The `cmlG` rule of `nElist2`. -/
private theorem cmlG_lookup_Elist2 :
    cmlG.rules.lookup (mkNT .nElist2) = some (fun r =>
      r = [Symbol.nt (mkNT .nE), Symbol.tok .commaT, Symbol.nt (mkNT .nElist1)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nElist2` is never nullable: its only production is headed by `nE`. -/
private theorem not_nullable_Elist2 : ¬ nullable cmlG [Symbol.nt (mkNT .nElist2)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_Elist2, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.nt (mkNT .nE), Symbol.tok .commaT, Symbol.nt (mkNT .nElist1)] := by
    rw [← hlook] at hmem
    simpa using hmem
  subst hmem'
  exact not_nullable_cons_of not_nullable_E
    [Symbol.tok .commaT, Symbol.nt (mkNT .nElist1)] hr

/-- Original `firstSet_nElist2` (`cmlNTPropsScript.sml:569`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nElist2"]
theorem firstSet_nElist2 (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nElist2) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nE)] := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_Elist2⟩, cmlG_lookup_Elist2]
  rw [ite_eq_right not_nullable_Elist2, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left']
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with rfl
    rw [firstSet_nt_cons_of_not_nullable cmlG
      [Symbol.tok .commaT, Symbol.nt (mkNT .nElist1)] not_nullable_E] at ht
    exact ht
  · intro ht
    refine ⟨[Symbol.nt (mkNT .nE), Symbol.tok .commaT, Symbol.nt (mkNT .nElist1)], ?_, ?_⟩
    · simp
    · rw [firstSet_nt_cons_of_not_nullable cmlG
        [Symbol.tok .commaT, Symbol.nt (mkNT .nElist1)] not_nullable_E]
      exact ht

/-- The `cmlG` rule of `nPtuple`. -/
private theorem cmlG_lookup_Ptuple :
    cmlG.rules.lookup (mkNT .nPtuple) = some (fun r =>
      r = [Symbol.tok .lparT, Symbol.tok .rparT] ∨
      r = [Symbol.tok .lparT, Symbol.nt (mkNT .nPatternList), Symbol.tok .rparT]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nPtuple` has only token-headed productions, so it is never nullable. -/
private theorem not_nullable_Ptuple : ¬ nullable cmlG [Symbol.nt (mkNT .nPtuple)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_Ptuple, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.tok .lparT, Symbol.tok .rparT] ∨
      r = [Symbol.tok .lparT, Symbol.nt (mkNT .nPatternList), Symbol.tok .rparT] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl
  · exact nullable_CONS_TOK cmlG .lparT _ hr
  · exact nullable_CONS_TOK cmlG .lparT _ hr

/-- Original `firstSet_nPtuple` (`cmlNTPropsScript.sml:582`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nPtuple"]
theorem firstSet_nPtuple (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nPtuple) :: rest) = {.lparT} := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_Ptuple⟩, cmlG_lookup_Ptuple]
  rw [ite_eq_right not_nullable_Ptuple, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left',
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with rfl | rfl
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      exact ht
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      exact ht
  · intro ht
    refine ⟨[Symbol.tok .lparT, Symbol.tok .rparT], ?_, ?_⟩
    · simp
    · rw [firstSet_TOK, Set.mem_singleton_iff]
      exact ht

/-- The `cmlG` rule of `nPbase`. -/
private theorem cmlG_lookup_Pbase :
    cmlG.rules.lookup (mkNT .nPbase) = some (fun rhs =>
      rhs = [Symbol.nt (mkNT .nV)] ∨
      rhs = [Symbol.nt (mkNT .nConstructorName)] ∨
      (∃ i, rhs = [Symbol.tok (.intT i)]) ∨
      (∃ s, rhs = [Symbol.tok (.stringT s)]) ∨
      (∃ c, rhs = [Symbol.tok (.charT c)]) ∨
      rhs = [Symbol.nt (mkNT .nPtuple)] ∨
      rhs = [Symbol.tok .underbarT] ∨
      rhs = [Symbol.tok .lbrackT, Symbol.tok .rbrackT] ∨
      rhs = [Symbol.tok .lbrackT, Symbol.nt (mkNT .nPatternList), Symbol.tok .rbrackT] ∨
      rhs = [Symbol.tok .opT, Symbol.nt (mkNT .nOpID)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nPbase` is never nullable: every production is token-headed or headed by a
    non-nullable nonterminal. -/
private theorem not_nullable_Pbase : ¬ nullable cmlG [Symbol.nt (mkNT .nPbase)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_Pbase, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.nt (mkNT .nV)] ∨
      r = [Symbol.nt (mkNT .nConstructorName)] ∨
      (∃ i, r = [Symbol.tok (.intT i)]) ∨
      (∃ s, r = [Symbol.tok (.stringT s)]) ∨
      (∃ c, r = [Symbol.tok (.charT c)]) ∨
      r = [Symbol.nt (mkNT .nPtuple)] ∨
      r = [Symbol.tok .underbarT] ∨
      r = [Symbol.tok .lbrackT, Symbol.tok .rbrackT] ∨
      r = [Symbol.tok .lbrackT, Symbol.nt (mkNT .nPatternList), Symbol.tok .rbrackT] ∨
      r = [Symbol.tok .opT, Symbol.nt (mkNT .nOpID)] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl | ⟨i, rfl⟩ | ⟨s, rfl⟩ | ⟨c, rfl⟩ | rfl | rfl | rfl | rfl | rfl
  · exact not_nullable_cons_of not_nullable_V [] hr
  · exact not_nullable_cons_of not_nullable_ConstructorName [] hr
  · exact nullable_CONS_TOK cmlG (.intT i) _ hr
  · exact nullable_CONS_TOK cmlG (.stringT s) _ hr
  · exact nullable_CONS_TOK cmlG (.charT c) _ hr
  · exact not_nullable_cons_of not_nullable_Ptuple [] hr
  · exact nullable_CONS_TOK cmlG .underbarT _ hr
  · exact nullable_CONS_TOK cmlG .lbrackT _ hr
  · exact nullable_CONS_TOK cmlG .lbrackT _ hr
  · exact nullable_CONS_TOK cmlG .opT _ hr

/-- Original `firstSet_nPbase` (`cmlNTPropsScript.sml:588`).  The HOL proof
    unfolds `firstSetML_eqn`/`Once firstSetML_def`; Lean instead uses
    `firstSet_NT` over the ten `nPbase` productions, `firstSet_TOK` for the
    token-headed ones and the ported `firstSet_nPtuple`.

    Size disclosure (Q27): the HOL proof is four lines of `simp` over the
    well-founded `firstSetML` recursion; Lean has no `firstSetML` layer, so the
    ten productions are enumerated explicitly and the proof is about 80 lines
    (roughly 20x), far above the 2x budget. -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nPbase"]
theorem firstSet_nPbase (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nPbase) :: rest) =
      ({.lparT, .underbarT, .lbrackT, .opT} : Set Token) ∪ {tk | ∃ i, tk = .intT i}
        ∪ {tk | ∃ s, tk = .stringT s} ∪ {tk | ∃ c, tk = .charT c}
        ∪ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]
        ∪ firstSet cmlG [Symbol.nt (mkNT .nV)] := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_Pbase⟩, cmlG_lookup_Pbase]
  rw [ite_eq_right not_nullable_Pbase, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left']
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with rfl | rfl | ⟨i', rfl⟩ | ⟨s', rfl⟩ | ⟨c', rfl⟩ | rfl | rfl | rfl | rfl | rfl
    · simp only [Set.mem_union]
      exact Or.inr ht
    · simp only [Set.mem_union]
      exact Or.inl (Or.inr ht)
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      simp only [Set.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i', ht⟩))))
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      simp only [Set.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨s', ht⟩)))
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      simp only [Set.mem_union]
      exact Or.inl (Or.inl (Or.inr ⟨c', ht⟩))
    · rw [firstSet_nPtuple, Set.mem_singleton_iff] at ht
      simp only [Set.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by simp [ht])))))
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      simp only [Set.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by simp [ht])))))
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      simp only [Set.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by simp [ht])))))
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      simp only [Set.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by simp [ht])))))
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      simp only [Set.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by simp [ht])))))
  · intro ht
    simp only [Set.mem_union] at ht
    rcases ht with ((((hA | hB) | hC) | hD) | hE) | hF
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA
      rcases hA with rfl | rfl | rfl | rfl
      · refine ⟨[Symbol.nt (mkNT .nPtuple)], ?_, ?_⟩
        · simp
        · rw [firstSet_nPtuple]
          simp
      · refine ⟨[Symbol.tok .underbarT], ?_, ?_⟩
        · simp
        · rw [firstSet_TOK]
          simp
      · refine ⟨[Symbol.tok .lbrackT, Symbol.tok .rbrackT], ?_, ?_⟩
        · simp
        · rw [firstSet_TOK]
          simp
      · refine ⟨[Symbol.tok .opT, Symbol.nt (mkNT .nOpID)], ?_, ?_⟩
        · simp
        · rw [firstSet_TOK]
          simp
    · rw [Set.mem_ofPred_eq] at hB
      obtain ⟨i', hi⟩ := hB
      refine ⟨[Symbol.tok (.intT i')], ?_, ?_⟩
      · simp
      · rw [firstSet_TOK]
        simpa using hi
    · rw [Set.mem_ofPred_eq] at hC
      obtain ⟨s', hi⟩ := hC
      refine ⟨[Symbol.tok (.stringT s')], ?_, ?_⟩
      · simp
      · rw [firstSet_TOK]
        simpa using hi
    · rw [Set.mem_ofPred_eq] at hD
      obtain ⟨c', hi⟩ := hD
      refine ⟨[Symbol.tok (.charT c')], ?_, ?_⟩
      · simp
      · rw [firstSet_TOK]
        simpa using hi
    · refine ⟨[Symbol.nt (mkNT .nConstructorName)], ?_, ?_⟩
      · simp
      · exact hE
    · refine ⟨[Symbol.nt (mkNT .nV)], ?_, ?_⟩
      · simp
      · exact hF

/-- Original `NOTIN_firstSet_nE` (`cmlNTPropsScript.sml:534`).  HOL's `NT
    (mkNT nE)` and `NN nE` are the same term (`NN = λnt. NT (mkNT nt)`), so all
    nine conjuncts are about the same first set. -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "NOTIN_firstSet_nE"]
theorem NOTIN_firstSet_nE (rest : List (Symbol Token Nonterminal)) :
    (.valT ∉ firstSet cmlG (Symbol.nt (mkNT .nE) :: rest)) ∧
      (.structureT ∉ firstSet cmlG (Symbol.nt (mkNT .nE) :: rest)) ∧
      (.funT ∉ firstSet cmlG (Symbol.nt (mkNT .nE) :: rest)) ∧
      (.datatypeT ∉ firstSet cmlG (Symbol.nt (mkNT .nE) :: rest)) ∧
      (.exceptionT ∉ firstSet cmlG (Symbol.nt (mkNT .nE) :: rest)) ∧
      (.semicolonT ∉ firstSet cmlG (Symbol.nt (mkNT .nE) :: rest)) ∧
      (.rparT ∉ firstSet cmlG (Symbol.nt (mkNT .nE) :: rest)) ∧
      (.rbrackT ∉ firstSet cmlG (Symbol.nt (mkNT .nE) :: rest)) ∧
      (.typeT ∉ firstSet cmlG (Symbol.nt (mkNT .nE) :: rest)) := by
  rw [firstSet_nE, firstSet_nEbase, firstSet_nFQV, firstSet_nV,
    firstSet_nEliteral, firstSet_nConstructorName]
  simp

/-- The `cmlG` rule of `nPTbase`. -/
private theorem cmlG_lookup_PTbase :
    cmlG.rules.lookup (mkNT .nPTbase) = some (fun rhs =>
      (∃ m, rhs = [Symbol.tok (.tyvarT m)]) ∨
      rhs = [Symbol.nt (mkNT .nTyOp)] ∨
      rhs = [Symbol.tok .lparT, Symbol.nt (mkNT .nType), Symbol.tok .rparT]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nPTbase` is never nullable: every production is token-headed or headed by
    the non-nullable `nTyOp`. -/
private theorem not_nullable_PTbase : ¬ nullable cmlG [Symbol.nt (mkNT .nPTbase)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_PTbase, Option.some.injEq] at hlook
  have hmem' : (∃ m, r = [Symbol.tok (.tyvarT m)]) ∨
      r = [Symbol.nt (mkNT .nTyOp)] ∨
      r = [Symbol.tok .lparT, Symbol.nt (mkNT .nType), Symbol.tok .rparT] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with ⟨m, rfl⟩ | rfl | rfl
  · exact nullable_CONS_TOK cmlG (.tyvarT m) _ hr
  · exact not_nullable_cons_of not_nullable_TyOp [] hr
  · exact nullable_CONS_TOK cmlG .lparT _ hr

/-- Original `firstSet_nPTbase` (`cmlNTPropsScript.sml:32`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nPTbase"]
theorem firstSet_nPTbase (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nPTbase) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nTyOp)] ∪ ({.lparT} : Set Token)
        ∪ Set.range Token.tyvarT := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_PTbase⟩, cmlG_lookup_PTbase]
  rw [ite_eq_right not_nullable_PTbase, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left',
    Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with ⟨m, rfl⟩ | rfl | rfl
    all_goals simp_all [firstSet_TOK]
  · intro ht
    rcases ht with (ht | ht) | ht
    · refine ⟨[Symbol.nt (mkNT .nTyOp)], ?_, ht⟩
      simp
    · subst ht
      refine ⟨[Symbol.tok .lparT, Symbol.nt (mkNT .nType), Symbol.tok .rparT], ?_, ?_⟩
      · simp
      · rw [firstSet_TOK]
        simp
    · obtain ⟨m, hm⟩ := ht
      refine ⟨[Symbol.tok (.tyvarT m)], ?_, ?_⟩
      · simp
      · rw [firstSet_TOK]
        exact hm.symm

/-- The `cmlG` rule of `nTbaseList`. -/
private theorem cmlG_lookup_TbaseList :
    cmlG.rules.lookup (mkNT .nTbaseList) = some (fun rhs =>
      rhs = [] ∨ rhs = [Symbol.nt (mkNT .nPTbase), Symbol.nt (mkNT .nTbaseList)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nTbaseList` is nullable through its empty production. -/
private theorem nullable_TbaseList : nullable cmlG [Symbol.nt (mkNT .nTbaseList)] := by
  rw [mkNT, nullable_CONS_NT]
  refine ⟨nullable_NIL cmlG, ⟨_, cmlG_lookup_TbaseList⟩,
    ⟨[], ⟨_, cmlG_lookup_TbaseList, by simp⟩, nullable_NIL cmlG⟩⟩

/-- Original `firstSet_nTbaseList` (`cmlNTPropsScript.sml:40`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nTbaseList"]
theorem firstSet_nTbaseList (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nTbaseList) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nPTbase)] ∪ firstSet cmlG rest := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_TbaseList⟩, cmlG_lookup_TbaseList]
  rw [ite_eq_left nullable_TbaseList]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left',
    Set.mem_union]
  constructor
  · rintro (⟨i, hi, ht⟩ | ht)
    · rcases hi with rfl | rfl
      · rw [firstSet_NIL] at ht
        simp at ht
      · rw [firstSet_nt_cons_of_not_nullable cmlG [Symbol.nt (mkNT .nTbaseList)]
          not_nullable_PTbase] at ht
        exact Or.inl ht
    · exact Or.inr ht
  · intro ht
    rcases ht with ht | ht
    · refine Or.inl ⟨[Symbol.nt (mkNT .nPTbase), Symbol.nt (mkNT .nTbaseList)], ?_, ?_⟩
      · simp
      · rw [firstSet_nt_cons_of_not_nullable cmlG [Symbol.nt (mkNT .nTbaseList)]
          not_nullable_PTbase]
        exact ht
    · exact Or.inr ht

/-- The `cmlG` rule of `nTyvarN`. -/
private theorem cmlG_lookup_TyvarN :
    cmlG.rules.lookup (mkNT .nTyvarN) = some (fun rhs =>
      ∃ m, rhs = [Symbol.tok (.tyvarT m)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nTyvarN` is never nullable: its only production is token-headed. -/
private theorem not_nullable_TyvarN : ¬ nullable cmlG [Symbol.nt (mkNT .nTyvarN)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_TyvarN, Option.some.injEq] at hlook
  obtain ⟨m, hm⟩ : ∃ m, r = [Symbol.tok (.tyvarT m)] := by
    rw [← hlook] at hmem
    simpa using hmem
  subst hm
  exact nullable_CONS_TOK cmlG (.tyvarT m) _ hr

/-- The first set of `nTyvarN` is exactly the `TyvarT` tokens. -/
private theorem firstSet_nTyvarN :
    firstSet cmlG [Symbol.nt (mkNT .nTyvarN)] = Set.range Token.tyvarT := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_TyvarN⟩, cmlG_lookup_TyvarN]
  rw [ite_eq_right not_nullable_TyvarN, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left',
    Set.mem_range]
  constructor
  · rintro ⟨i, ⟨m, rfl⟩, ht⟩
    rw [firstSet_TOK, Set.mem_singleton_iff] at ht
    exact ⟨m, ht.symm⟩
  · rintro ⟨m, hm⟩
    refine ⟨[Symbol.tok (.tyvarT m)], ⟨m, rfl⟩, ?_⟩
    rw [firstSet_TOK]
    exact hm.symm

/-- The `cmlG` rule of `nTyVarList`. -/
private theorem cmlG_lookup_TyVarList :
    cmlG.rules.lookup (mkNT .nTyVarList) = some (fun rhs =>
      rhs = [Symbol.nt (mkNT .nTyvarN)] ∨
      rhs = [Symbol.nt (mkNT .nTyVarList), Symbol.tok .commaT,
        Symbol.nt (mkNT .nTyvarN)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nTyVarList` is never nullable: both productions are headed by a
    nonterminal (`nTyVarList` or `nTyvarN`). -/
private theorem not_nullable_TyVarList : ¬ nullable cmlG [Symbol.nt (mkNT .nTyVarList)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_TyVarList, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.nt (mkNT .nTyvarN)] ∨
      r = [Symbol.nt (mkNT .nTyVarList), Symbol.tok .commaT,
        Symbol.nt (mkNT .nTyvarN)] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl
  · exact not_nullable_cons_of not_nullable_TyvarN [] hr
  · rw [mkNT, nullable_CONS_NT] at hr
    exact nullable_CONS_TOK cmlG .commaT [Symbol.nt (mkNT .nTyvarN)] hr.1

/-- Every `nTyVarList` production starts with `nTyVarList` or `nTyvarN`. -/
private theorem tyVarList_chain_prods :
    ∀ r, (∃ prods, cmlG.rules.lookup (mkNT .nTyVarList) = some prods ∧ prods r) →
      (∃ a, r = Symbol.nt (mkNT .nTyVarList) :: a) ∨
      (∃ b, r = Symbol.nt (mkNT .nTyvarN) :: b) := by
  intro r hr
  obtain ⟨prods, hlook, hmem⟩ := hr
  rw [cmlG_lookup_TyVarList, Option.some.injEq] at hlook
  rw [← hlook] at hmem
  have hmem' : r = [Symbol.nt (mkNT .nTyvarN)] ∨
      r = [Symbol.nt (mkNT .nTyVarList), Symbol.tok .commaT,
        Symbol.nt (mkNT .nTyvarN)] := by
    simpa using hmem
  rcases hmem' with rfl | rfl
  · exact Or.inr ⟨[], rfl⟩
  · exact Or.inl ⟨[Symbol.tok .commaT, Symbol.nt (mkNT .nTyvarN)], rfl⟩

/-- The `nTyvarN` first set is inside the `nTyVarList` first set, because the
    single `nTyvarN` production is one of `nTyVarList`'s productions. -/
private theorem tyvarN_subset_tyVarList :
    firstSet cmlG [Symbol.nt (mkNT .nTyvarN)] ⊆
      firstSet cmlG [Symbol.nt (mkNT .nTyVarList)] := by
  intro tk ht
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_TyVarList⟩, cmlG_lookup_TyVarList]
  rw [ite_eq_right not_nullable_TyVarList, Set.union_empty]
  refine Set.mem_iUnion₂.mpr ⟨[Symbol.nt (mkNT .nTyvarN)], ?_, ht⟩
  simp only [Set.mem_ofPred_eq]
  exact ⟨_, cmlG_lookup_TyVarList, Or.inl rfl⟩

/-- Original `firstSet_nTyVarList` (`cmlNTPropsScript.sml:48`).  HOL derives it
    from the well-founded `firstSetML` recursion; Lean uses the left-recursive
    chain law `firstSet_nt_chain_subset` plus the `nTyvarN` production. -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nTyVarList"]
theorem firstSet_nTyVarList :
    firstSet cmlG [Symbol.nt (mkNT .nTyVarList)] = Set.range Token.tyvarT := by
  have hsub : firstSet cmlG [Symbol.nt (mkNT .nTyVarList)] ⊆
      firstSet cmlG [Symbol.nt (mkNT .nTyvarN)] :=
    firstSet_nt_chain_subset cmlG (N := mkNT .nTyVarList) (M := mkNT .nTyvarN)
      not_nullable_TyvarN tyVarList_chain_prods
  rw [Set.Subset.antisymm hsub tyvarN_subset_tyVarList, firstSet_nTyvarN]

/-- The `cmlG` rule of `nPConApp`. -/
private theorem cmlG_lookup_PConApp :
    cmlG.rules.lookup (mkNT .nPConApp) = some (fun rhs =>
      rhs = [Symbol.nt (mkNT .nConstructorName)] ∨
      rhs = [Symbol.nt (mkNT .nPConApp), Symbol.nt (mkNT .nPbase)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nPConApp` is never nullable. -/
private theorem not_nullable_PConApp : ¬ nullable cmlG [Symbol.nt (mkNT .nPConApp)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_PConApp, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.nt (mkNT .nConstructorName)] ∨
      r = [Symbol.nt (mkNT .nPConApp), Symbol.nt (mkNT .nPbase)] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl
  · exact not_nullable_cons_of not_nullable_ConstructorName [] hr
  · rw [mkNT, nullable_CONS_NT] at hr
    exact not_nullable_Pbase hr.1

/-- Every `nPConApp` production starts with `nPConApp` or `nConstructorName`. -/
private theorem pconApp_chain_prods :
    ∀ r, (∃ prods, cmlG.rules.lookup (mkNT .nPConApp) = some prods ∧ prods r) →
      (∃ a, r = Symbol.nt (mkNT .nPConApp) :: a) ∨
      (∃ b, r = Symbol.nt (mkNT .nConstructorName) :: b) := by
  intro r hr
  obtain ⟨prods, hlook, hmem⟩ := hr
  rw [cmlG_lookup_PConApp, Option.some.injEq] at hlook
  rw [← hlook] at hmem
  have hmem' : r = [Symbol.nt (mkNT .nConstructorName)] ∨
      r = [Symbol.nt (mkNT .nPConApp), Symbol.nt (mkNT .nPbase)] := by
    simpa using hmem
  rcases hmem' with rfl | rfl
  · exact Or.inr ⟨[], rfl⟩
  · exact Or.inl ⟨[Symbol.nt (mkNT .nPbase)], rfl⟩

/-- Original `firstSet_nPConApp` (`cmlNTPropsScript.sml:608`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nPConApp"]
theorem firstSet_nPConApp (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nPConApp) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nConstructorName)] := by
  rw [firstSet_nt_cons_of_not_nullable cmlG rest not_nullable_PConApp]
  apply le_antisymm
  · exact firstSet_nt_chain_subset cmlG (N := mkNT .nPConApp)
      (M := mkNT .nConstructorName) not_nullable_ConstructorName pconApp_chain_prods
  · intro tk ht
    exact firstSet_mem_prod_subset cmlG ⟨_, cmlG_lookup_PConApp, by simp⟩ ht

/-- The `nConstructorName` first set is inside `nPbase`'s. -/
private theorem constructorName_subset_Pbase :
    firstSet cmlG [Symbol.nt (mkNT .nConstructorName)] ⊆
      firstSet cmlG [Symbol.nt (mkNT .nPbase)] := by
  intro tk ht
  exact firstSet_mem_prod_subset cmlG ⟨_, cmlG_lookup_Pbase, by simp⟩ ht

/-- The `cmlG` rule of `nPapp`. -/
private theorem cmlG_lookup_Papp :
    cmlG.rules.lookup (mkNT .nPapp) = some (fun rhs =>
      rhs = [Symbol.nt (mkNT .nPConApp), Symbol.nt (mkNT .nPbase)] ∨
      rhs = [Symbol.nt (mkNT .nPbase)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nPapp` is never nullable. -/
private theorem not_nullable_Papp : ¬ nullable cmlG [Symbol.nt (mkNT .nPapp)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_Papp, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.nt (mkNT .nPConApp), Symbol.nt (mkNT .nPbase)] ∨
      r = [Symbol.nt (mkNT .nPbase)] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl
  · rw [mkNT, nullable_CONS_NT] at hr
    exact not_nullable_Pbase hr.1
  · exact not_nullable_cons_of not_nullable_Pbase [] hr

/-- Original `firstSet_nPapp` (`cmlNTPropsScript.sml:627`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nPapp"]
theorem firstSet_nPapp (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nPapp) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nPbase)] := by
  rw [firstSet_nt_cons_of_not_nullable cmlG rest not_nullable_Papp]
  apply le_antisymm
  · refine firstSet_nt_subset_of_prods cmlG not_nullable_Papp
      ⟨_, cmlG_lookup_Papp⟩ ?_
    intro r hr
    obtain ⟨prods, hlook, hmem⟩ := hr
    rw [cmlG_lookup_Papp, Option.some.injEq] at hlook
    rw [← hlook] at hmem
    have hmem' : r = [Symbol.nt (mkNT .nPConApp), Symbol.nt (mkNT .nPbase)] ∨
        r = [Symbol.nt (mkNT .nPbase)] := by
      simpa using hmem
    rcases hmem' with rfl | rfl
    · rw [firstSet_nt_cons_of_not_nullable cmlG [Symbol.nt (mkNT .nPbase)]
        not_nullable_PConApp]
      rw [firstSet_nPConApp]
      exact constructorName_subset_Pbase
    · intro tk ht
      exact ht
  · intro tk ht
    exact firstSet_mem_prod_subset cmlG ⟨_, cmlG_lookup_Papp, by simp⟩ ht

/-- The `cmlG` rule of `nPcons`. -/
private theorem cmlG_lookup_Pcons :
    cmlG.rules.lookup (mkNT .nPcons) = some (fun rhs =>
      rhs = [Symbol.nt (mkNT .nPapp), Symbol.tok (.symbolT (ofString "::")),
        Symbol.nt (mkNT .nPcons)] ∨
      rhs = [Symbol.nt (mkNT .nPapp)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nPcons` is never nullable. -/
private theorem not_nullable_Pcons : ¬ nullable cmlG [Symbol.nt (mkNT .nPcons)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_Pcons, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.nt (mkNT .nPapp), Symbol.tok (.symbolT (ofString "::")),
      Symbol.nt (mkNT .nPcons)] ∨ r = [Symbol.nt (mkNT .nPapp)] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl
  · rw [mkNT, nullable_CONS_NT] at hr
    exact nullable_CONS_TOK cmlG (.symbolT (ofString "::"))
      [Symbol.nt (mkNT .nPcons)] hr.1
  · exact not_nullable_cons_of not_nullable_Papp [] hr

/-- Original `firstSet_nPcons` (`cmlNTPropsScript.sml:645`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nPcons"]
theorem firstSet_nPcons (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nPcons) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nPbase)] := by
  rw [firstSet_nt_cons_of_not_nullable cmlG rest not_nullable_Pcons]
  apply le_antisymm
  · refine firstSet_nt_subset_of_prods cmlG not_nullable_Pcons
      ⟨_, cmlG_lookup_Pcons⟩ ?_
    intro r hr
    obtain ⟨prods, hlook, hmem⟩ := hr
    rw [cmlG_lookup_Pcons, Option.some.injEq] at hlook
    rw [← hlook] at hmem
    have hmem' : r = [Symbol.nt (mkNT .nPapp), Symbol.tok (.symbolT (ofString "::")),
        Symbol.nt (mkNT .nPcons)] ∨ r = [Symbol.nt (mkNT .nPapp)] := by
      simpa using hmem
    rcases hmem' with rfl | rfl
    · rw [firstSet_nt_cons_of_not_nullable cmlG
        [Symbol.tok (.symbolT (ofString "::")), Symbol.nt (mkNT .nPcons)]
        not_nullable_Papp]
      rw [firstSet_nPapp]
    · rw [firstSet_nPapp]
  · intro tk ht
    rw [← firstSet_nPapp (rest := [])] at ht
    exact firstSet_mem_prod_subset cmlG ⟨_, cmlG_lookup_Pcons, by simp⟩ ht

/-- The `nV` first set is inside `nPbase`'s. -/
private theorem v_subset_Pbase :
    firstSet cmlG [Symbol.nt (mkNT .nV)] ⊆ firstSet cmlG [Symbol.nt (mkNT .nPbase)] := by
  intro tk ht
  exact firstSet_mem_prod_subset cmlG ⟨_, cmlG_lookup_Pbase, by simp⟩ ht

/-- The `cmlG` rule of `nPas`. -/
private theorem cmlG_lookup_Pas :
    cmlG.rules.lookup (mkNT .nPas) = some (fun rhs =>
      rhs = [Symbol.nt (mkNT .nV), Symbol.tok .asT, Symbol.nt (mkNT .nPcons)] ∨
      rhs = [Symbol.nt (mkNT .nPcons)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nPas` is never nullable. -/
private theorem not_nullable_Pas : ¬ nullable cmlG [Symbol.nt (mkNT .nPas)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_Pas, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.nt (mkNT .nV), Symbol.tok .asT, Symbol.nt (mkNT .nPcons)] ∨
      r = [Symbol.nt (mkNT .nPcons)] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl
  · rw [mkNT, nullable_CONS_NT] at hr
    exact nullable_CONS_TOK cmlG .asT [Symbol.nt (mkNT .nPcons)] hr.1
  · exact not_nullable_cons_of not_nullable_Pcons [] hr

/-- Original `firstSet_nPas` (`cmlNTPropsScript.sml:661`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nPas"]
theorem firstSet_nPas (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nPas) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nPbase)] := by
  rw [firstSet_nt_cons_of_not_nullable cmlG rest not_nullable_Pas]
  apply le_antisymm
  · refine firstSet_nt_subset_of_prods cmlG not_nullable_Pas
      ⟨_, cmlG_lookup_Pas⟩ ?_
    intro r hr
    obtain ⟨prods, hlook, hmem⟩ := hr
    rw [cmlG_lookup_Pas, Option.some.injEq] at hlook
    rw [← hlook] at hmem
    have hmem' : r = [Symbol.nt (mkNT .nV), Symbol.tok .asT, Symbol.nt (mkNT .nPcons)] ∨
        r = [Symbol.nt (mkNT .nPcons)] := by
      simpa using hmem
    rcases hmem' with rfl | rfl
    · rw [firstSet_nt_cons_of_not_nullable cmlG
        [Symbol.tok .asT, Symbol.nt (mkNT .nPcons)] not_nullable_V]
      exact v_subset_Pbase
    · rw [firstSet_nPcons]
  · intro tk ht
    rw [← firstSet_nPcons (rest := [])] at ht
    exact firstSet_mem_prod_subset cmlG ⟨_, cmlG_lookup_Pas, by simp⟩ ht

/-- The `cmlG` rule of `nPattern`. -/
private theorem cmlG_lookup_Pattern :
    cmlG.rules.lookup (mkNT .nPattern) = some (fun rhs =>
      rhs = [Symbol.nt (mkNT .nPas)] ∨
      rhs = [Symbol.nt (mkNT .nPas), Symbol.tok .colonT, Symbol.nt (mkNT .nType)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nPattern` is never nullable. -/
private theorem not_nullable_Pattern : ¬ nullable cmlG [Symbol.nt (mkNT .nPattern)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_Pattern, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.nt (mkNT .nPas)] ∨
      r = [Symbol.nt (mkNT .nPas), Symbol.tok .colonT, Symbol.nt (mkNT .nType)] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl
  · exact not_nullable_cons_of not_nullable_Pas [] hr
  · rw [mkNT, nullable_CONS_NT] at hr
    exact nullable_CONS_TOK cmlG .colonT [Symbol.nt (mkNT .nType)] hr.1

/-- Original `firstSet_nPattern` (`cmlNTPropsScript.sml:679`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nPattern"]
theorem firstSet_nPattern (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nPattern) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nPbase)] := by
  rw [firstSet_nt_cons_of_not_nullable cmlG rest not_nullable_Pattern]
  apply le_antisymm
  · refine firstSet_nt_subset_of_prods cmlG not_nullable_Pattern
      ⟨_, cmlG_lookup_Pattern⟩ ?_
    intro r hr
    obtain ⟨prods, hlook, hmem⟩ := hr
    rw [cmlG_lookup_Pattern, Option.some.injEq] at hlook
    rw [← hlook] at hmem
    have hmem' : r = [Symbol.nt (mkNT .nPas)] ∨
        r = [Symbol.nt (mkNT .nPas), Symbol.tok .colonT, Symbol.nt (mkNT .nType)] := by
      simpa using hmem
    rcases hmem' with rfl | rfl
    · rw [firstSet_nPas]
    · rw [firstSet_nt_cons_of_not_nullable cmlG
        [Symbol.tok .colonT, Symbol.nt (mkNT .nType)] not_nullable_Pas]
      rw [firstSet_nPas]
  · intro tk ht
    rw [← firstSet_nPas (rest := [])] at ht
    exact firstSet_mem_prod_subset cmlG ⟨_, cmlG_lookup_Pattern, by simp⟩ ht

/-- The `cmlG` rule of `nPatternList`. -/
private theorem cmlG_lookup_PatternList :
    cmlG.rules.lookup (mkNT .nPatternList) = some (fun rhs =>
      rhs = [Symbol.nt (mkNT .nPattern)] ∨
      rhs = [Symbol.nt (mkNT .nPattern), Symbol.tok .commaT,
        Symbol.nt (mkNT .nPatternList)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nPatternList` is never nullable. -/
private theorem not_nullable_PatternList : ¬ nullable cmlG [Symbol.nt (mkNT .nPatternList)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_PatternList, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.nt (mkNT .nPattern)] ∨
      r = [Symbol.nt (mkNT .nPattern), Symbol.tok .commaT,
        Symbol.nt (mkNT .nPatternList)] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl
  · exact not_nullable_cons_of not_nullable_Pattern [] hr
  · rw [mkNT, nullable_CONS_NT] at hr
    exact nullable_CONS_TOK cmlG .commaT [Symbol.nt (mkNT .nPatternList)] hr.1

/-- Every `nPatternList` production starts with `nPattern`. -/
private theorem patternList_chain_prods :
    ∀ r, (∃ prods, cmlG.rules.lookup (mkNT .nPatternList) = some prods ∧ prods r) →
      (∃ a, r = Symbol.nt (mkNT .nPatternList) :: a) ∨
      (∃ b, r = Symbol.nt (mkNT .nPattern) :: b) := by
  intro r hr
  obtain ⟨prods, hlook, hmem⟩ := hr
  rw [cmlG_lookup_PatternList, Option.some.injEq] at hlook
  rw [← hlook] at hmem
  have hmem' : r = [Symbol.nt (mkNT .nPattern)] ∨
      r = [Symbol.nt (mkNT .nPattern), Symbol.tok .commaT,
        Symbol.nt (mkNT .nPatternList)] := by
    simpa using hmem
  rcases hmem' with rfl | rfl
  · exact Or.inr ⟨[], rfl⟩
  · exact Or.inr ⟨[Symbol.tok .commaT, Symbol.nt (mkNT .nPatternList)], rfl⟩

/-- Original `firstSet_nPatternList` (`cmlNTPropsScript.sml:687`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nPatternList"]
theorem firstSet_nPatternList (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nPatternList) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nPattern)] := by
  rw [firstSet_nt_cons_of_not_nullable cmlG rest not_nullable_PatternList]
  apply le_antisymm
  · exact firstSet_nt_chain_subset cmlG (N := mkNT .nPatternList)
      (M := mkNT .nPattern) not_nullable_Pattern patternList_chain_prods
  · intro tk ht
    exact firstSet_mem_prod_subset cmlG ⟨_, cmlG_lookup_PatternList, by simp⟩ ht

/-- The `cmlG` rule of `nPbaseList1`. -/
private theorem cmlG_lookup_PbaseList1 :
    cmlG.rules.lookup (mkNT .nPbaseList1) = some (fun rhs =>
      rhs = [Symbol.nt (mkNT .nPbase)] ∨
      rhs = [Symbol.nt (mkNT .nPbase), Symbol.nt (mkNT .nPbaseList1)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nPbaseList1` is never nullable. -/
private theorem not_nullable_PbaseList1 : ¬ nullable cmlG [Symbol.nt (mkNT .nPbaseList1)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_PbaseList1, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.nt (mkNT .nPbase)] ∨
      r = [Symbol.nt (mkNT .nPbase), Symbol.nt (mkNT .nPbaseList1)] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl
  · exact not_nullable_cons_of not_nullable_Pbase [] hr
  · exact not_nullable_cons_of not_nullable_Pbase
      [Symbol.nt (mkNT .nPbaseList1)] hr

/-- Every `nPbaseList1` production starts with `nPbase`. -/
private theorem pbaseList1_chain_prods :
    ∀ r, (∃ prods, cmlG.rules.lookup (mkNT .nPbaseList1) = some prods ∧ prods r) →
      (∃ a, r = Symbol.nt (mkNT .nPbaseList1) :: a) ∨
      (∃ b, r = Symbol.nt (mkNT .nPbase) :: b) := by
  intro r hr
  obtain ⟨prods, hlook, hmem⟩ := hr
  rw [cmlG_lookup_PbaseList1, Option.some.injEq] at hlook
  rw [← hlook] at hmem
  have hmem' : r = [Symbol.nt (mkNT .nPbase)] ∨
      r = [Symbol.nt (mkNT .nPbase), Symbol.nt (mkNT .nPbaseList1)] := by
    simpa using hmem
  rcases hmem' with rfl | rfl
  · exact Or.inr ⟨[], rfl⟩
  · exact Or.inr ⟨[Symbol.nt (mkNT .nPbaseList1)], rfl⟩

/-- Original `firstSet_nPbaseList1` (`cmlNTPropsScript.sml:693`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nPbaseList1"]
theorem firstSet_nPbaseList1 (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nPbaseList1) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nPbase)] := by
  rw [firstSet_nt_cons_of_not_nullable cmlG rest not_nullable_PbaseList1]
  apply le_antisymm
  · exact firstSet_nt_chain_subset cmlG (N := mkNT .nPbaseList1)
      (M := mkNT .nPbase) not_nullable_Pbase pbaseList1_chain_prods
  · intro tk ht
    exact firstSet_mem_prod_subset cmlG ⟨_, cmlG_lookup_PbaseList1, by simp⟩ ht

/-- The `cmlG` rule of `nPEsfx`. -/
private theorem cmlG_lookup_PEsfx :
    cmlG.rules.lookup (mkNT .nPEsfx) = some (fun rhs =>
      rhs = [] ∨
      rhs = [Symbol.tok .handleT, Symbol.nt (mkNT .nPEs)] ∨
      rhs = [Symbol.tok .barT, Symbol.nt (mkNT .nPEs)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nPEsfx` is nullable through its empty production. -/
private theorem nullable_PEsfx : nullable cmlG [Symbol.nt (mkNT .nPEsfx)] := by
  rw [mkNT, nullable_CONS_NT]
  refine ⟨nullable_NIL cmlG, ⟨_, cmlG_lookup_PEsfx⟩,
    ⟨[], ⟨_, cmlG_lookup_PEsfx, by simp⟩, nullable_NIL cmlG⟩⟩

/-- Original `firstSet_nPEsfx` (`cmlNTPropsScript.sml:699`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nPEsfx"]
theorem firstSet_nPEsfx (rest : List (Symbol Token Nonterminal)) :
    firstSet cmlG (Symbol.nt (mkNT .nPEsfx) :: rest) =
      ({.barT} : Set Token) ∪ {.handleT} ∪ firstSet cmlG rest := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_PEsfx⟩, cmlG_lookup_PEsfx]
  rw [ite_eq_left nullable_PEsfx]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left',
    Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro (⟨i, hi, ht⟩ | ht)
    · rcases hi with rfl | rfl | rfl
      · rw [firstSet_NIL] at ht
        simp at ht
      · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
        tauto
      · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
        tauto
    · tauto
  · intro ht
    rcases ht with (ht | ht) | ht
    · refine Or.inl ⟨[Symbol.tok .barT, Symbol.nt (mkNT .nPEs)], ?_, ?_⟩
      · simp
      · rw [firstSet_TOK, Set.mem_singleton_iff]
        exact ht
    · refine Or.inl ⟨[Symbol.tok .handleT, Symbol.nt (mkNT .nPEs)], ?_, ?_⟩
      · simp
      · rw [firstSet_TOK, Set.mem_singleton_iff]
        exact ht
    · exact Or.inr ht

/-- `nTypeAbbrevDec` is never nullable: its only production is token-headed. -/
private theorem not_nullable_TypeAbbrevDec :
    ¬ nullable cmlG [Symbol.nt (mkNT .nTypeAbbrevDec)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_TypeAbbrevDec, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.tok .typeT, Symbol.nt (mkNT .nTypeName), Symbol.tok .equalsT,
      Symbol.nt (mkNT .nType)] := by
    rw [← hlook] at hmem
    simpa using hmem
  subst hmem'
  exact nullable_CONS_TOK cmlG .typeT _ hr

/-- `nStructure` is never nullable: its only production is token-headed. -/
private theorem not_nullable_Structure : ¬ nullable cmlG [Symbol.nt (mkNT .nStructure)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_Structure, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.tok .structureT, Symbol.nt (mkNT .nStructName),
      Symbol.nt (mkNT .nOptionalSignatureAscription), Symbol.tok .equalsT,
      Symbol.tok .structT, Symbol.nt (mkNT .nDecls), Symbol.tok .endT] := by
    rw [← hlook] at hmem
    simpa using hmem
  subst hmem'
  exact nullable_CONS_TOK cmlG .structureT _ hr

/-- `nDecl` is never nullable: every production is token-headed or headed by a
    non-nullable nonterminal. -/
private theorem not_nullable_Decl : ¬ nullable cmlG [Symbol.nt (mkNT .nDecl)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_Decl, Option.some.injEq] at hlook
  have hmem' : r = [Symbol.tok .valT, Symbol.nt (mkNT .nPattern), Symbol.tok .equalsT,
      Symbol.nt (mkNT .nE)] ∨
      r = [Symbol.tok .funT, Symbol.nt (mkNT .nAndFDecls)] ∨
      r = [Symbol.nt (mkNT .nTypeDec)] ∨
      r = [Symbol.tok .exceptionT, Symbol.nt (mkNT .nDconstructor)] ∨
      r = [Symbol.nt (mkNT .nTypeAbbrevDec)] ∨
      r = [Symbol.tok .localT, Symbol.nt (mkNT .nDecls), Symbol.tok .inT,
        Symbol.nt (mkNT .nDecls), Symbol.tok .endT] ∨
      r = [Symbol.nt (mkNT .nStructure)] := by
    rw [← hlook] at hmem
    simpa using hmem
  rcases hmem' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact nullable_CONS_TOK cmlG .valT _ hr
  · exact nullable_CONS_TOK cmlG .funT _ hr
  · exact not_nullable_cons_of not_nullable_TypeDec [] hr
  · exact nullable_CONS_TOK cmlG .exceptionT _ hr
  · exact not_nullable_cons_of not_nullable_TypeAbbrevDec [] hr
  · exact nullable_CONS_TOK cmlG .localT _ hr
  · exact not_nullable_cons_of not_nullable_Structure [] hr

/-- The `cmlG` rule of `nDecls`. -/
private theorem cmlG_lookup_Decls :
    cmlG.rules.lookup (mkNT .nDecls) = some (fun rhs =>
      rhs = [Symbol.nt (mkNT .nDecl), Symbol.nt (mkNT .nDecls)] ∨
      rhs = [Symbol.tok .semicolonT, Symbol.nt (mkNT .nDecls)] ∨
      rhs = []) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nDecls` is nullable through its empty production. -/
private theorem nullable_Decls : nullable cmlG [Symbol.nt (mkNT .nDecls)] := by
  rw [mkNT, nullable_CONS_NT]
  refine ⟨nullable_NIL cmlG, ⟨_, cmlG_lookup_Decls⟩,
    ⟨[], ⟨_, cmlG_lookup_Decls, by simp⟩, nullable_NIL cmlG⟩⟩

/-- Original `firstSet_nDecls` (`cmlNTPropsScript.sml:102`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nDecls"]
theorem firstSet_nDecls :
    firstSet cmlG [Symbol.nt (mkNT .nDecls)] =
      ({.valT, .datatypeT, .funT, .semicolonT, .exceptionT, .typeT, .localT,
        .structureT} : Set Token) := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_Decls⟩, cmlG_lookup_Decls]
  rw [ite_eq_left nullable_Decls, firstSet_NIL, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left']
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with rfl | rfl | rfl
    · rw [firstSet_nt_cons_of_not_nullable cmlG [Symbol.nt (mkNT .nDecls)]
        not_nullable_Decl, firstSet_nDecl] at ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
      tauto
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
      tauto
    · rw [firstSet_NIL] at ht
      simp at ht
  · intro ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    by_cases hsemi : tk = .semicolonT
    · subst hsemi
      exact ⟨[Symbol.tok .semicolonT, Symbol.nt (mkNT .nDecls)], by simp, by
        rw [firstSet_TOK]
        simp⟩
    · have hmem : tk ∈ firstSet cmlG [Symbol.nt (mkNT .nDecl)] := by
        rw [firstSet_nDecl]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
        tauto
      exact ⟨[Symbol.nt (mkNT .nDecl), Symbol.nt (mkNT .nDecls)], by simp, by
        rw [firstSet_nt_cons_of_not_nullable cmlG [Symbol.nt (mkNT .nDecls)]
          not_nullable_Decl]
        exact hmem⟩

/-- The `cmlG` rule of `nTopLevelDecs`. -/
private theorem cmlG_lookup_TopLevelDecs :
    cmlG.rules.lookup (mkNT .nTopLevelDecs) = some (fun rhs =>
      rhs = [Symbol.nt (mkNT .nE), Symbol.tok .semicolonT,
        Symbol.nt (mkNT .nTopLevelDecs)] ∨
      rhs = [Symbol.nt (mkNT .nDecl), Symbol.nt (mkNT .nNonETopLevelDecs)] ∨
      rhs = [Symbol.tok .semicolonT, Symbol.nt (mkNT .nTopLevelDecs)] ∨
      rhs = []) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nTopLevelDecs` is nullable through its empty production. -/
private theorem nullable_TopLevelDecs : nullable cmlG [Symbol.nt (mkNT .nTopLevelDecs)] := by
  rw [mkNT, nullable_CONS_NT]
  refine ⟨nullable_NIL cmlG, ⟨_, cmlG_lookup_TopLevelDecs⟩,
    ⟨[], ⟨_, cmlG_lookup_TopLevelDecs, by simp⟩, nullable_NIL cmlG⟩⟩

/-- The `cmlG` rule of `nNonETopLevelDecs`. -/
private theorem cmlG_lookup_NonETopLevelDecs :
    cmlG.rules.lookup (mkNT .nNonETopLevelDecs) = some (fun rhs =>
      rhs = [Symbol.nt (mkNT .nDecl), Symbol.nt (mkNT .nNonETopLevelDecs)] ∨
      rhs = [Symbol.tok .semicolonT, Symbol.nt (mkNT .nTopLevelDecs)] ∨
      rhs = []) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nNonETopLevelDecs` is nullable through its empty production. -/
private theorem nullable_NonETopLevelDecs :
    nullable cmlG [Symbol.nt (mkNT .nNonETopLevelDecs)] := by
  rw [mkNT, nullable_CONS_NT]
  refine ⟨nullable_NIL cmlG, ⟨_, cmlG_lookup_NonETopLevelDecs⟩,
    ⟨[], ⟨_, cmlG_lookup_NonETopLevelDecs, by simp⟩, nullable_NIL cmlG⟩⟩

/-- Original `firstSet_nNonETopLevelDecs` (`cmlNTPropsScript.sml:517`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nNonETopLevelDecs"]
theorem firstSet_nNonETopLevelDecs :
    firstSet cmlG [Symbol.nt (mkNT .nNonETopLevelDecs)] =
      ({.valT, .funT, .semicolonT, .datatypeT, .structureT, .exceptionT, .typeT,
        .localT} : Set Token) := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_NonETopLevelDecs⟩, cmlG_lookup_NonETopLevelDecs]
  rw [ite_eq_left nullable_NonETopLevelDecs, firstSet_NIL, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left']
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with rfl | rfl | rfl
    · rw [firstSet_nt_cons_of_not_nullable cmlG
        [Symbol.nt (mkNT .nNonETopLevelDecs)] not_nullable_Decl, firstSet_nDecl] at ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
      tauto
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
      tauto
    · rw [firstSet_NIL] at ht
      simp at ht
  · intro ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    by_cases hsemi : tk = .semicolonT
    · subst hsemi
      exact ⟨[Symbol.tok .semicolonT, Symbol.nt (mkNT .nTopLevelDecs)], by simp, by
        rw [firstSet_TOK]
        simp⟩
    · have hmem : tk ∈ firstSet cmlG [Symbol.nt (mkNT .nDecl)] := by
        rw [firstSet_nDecl]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
        tauto
      exact ⟨[Symbol.nt (mkNT .nDecl), Symbol.nt (mkNT .nNonETopLevelDecs)], by simp, by
        rw [firstSet_nt_cons_of_not_nullable cmlG
          [Symbol.nt (mkNT .nNonETopLevelDecs)] not_nullable_Decl]
        exact hmem⟩

/-- Original `firstSet_nTopLevelDecs` (`cmlNTPropsScript.sml:505`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSet_nTopLevelDecs"]
theorem firstSet_nTopLevelDecs :
    firstSet cmlG [Symbol.nt (mkNT .nTopLevelDecs)] =
      ({.valT, .funT, .semicolonT, .datatypeT, .structureT, .exceptionT, .typeT,
        .localT} : Set Token) ∪ firstSet cmlG [Symbol.nt (mkNT .nE)] := by
  rw [firstSet_NT]
  rw [ite_eq_left ⟨_, cmlG_lookup_TopLevelDecs⟩, cmlG_lookup_TopLevelDecs]
  rw [ite_eq_left nullable_TopLevelDecs, firstSet_NIL, Set.union_empty]
  ext tk
  simp only [Set.mem_iUnion₂, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left',
    Set.mem_union]
  constructor
  · rintro ⟨i, hi, ht⟩
    rcases hi with rfl | rfl | rfl | rfl
    · rw [firstSet_nt_cons_of_not_nullable cmlG
        [Symbol.tok .semicolonT, Symbol.nt (mkNT .nTopLevelDecs)] not_nullable_E] at ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
      tauto
    · rw [firstSet_nt_cons_of_not_nullable cmlG
        [Symbol.nt (mkNT .nNonETopLevelDecs)] not_nullable_Decl, firstSet_nDecl] at ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
      tauto
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
      tauto
    · rw [firstSet_NIL] at ht
      simp at ht
  · intro ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with ht | ht
    · by_cases hsemi : tk = .semicolonT
      · subst hsemi
        exact ⟨[Symbol.tok .semicolonT, Symbol.nt (mkNT .nTopLevelDecs)], by simp, by
          rw [firstSet_TOK]
          simp⟩
      · have hmem : tk ∈ firstSet cmlG [Symbol.nt (mkNT .nDecl)] := by
          rw [firstSet_nDecl]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
          tauto
        exact ⟨[Symbol.nt (mkNT .nDecl), Symbol.nt (mkNT .nNonETopLevelDecs)], by simp, by
          rw [firstSet_nt_cons_of_not_nullable cmlG
            [Symbol.nt (mkNT .nNonETopLevelDecs)] not_nullable_Decl]
          exact hmem⟩
    · exact ⟨[Symbol.nt (mkNT .nE), Symbol.tok .semicolonT,
          Symbol.nt (mkNT .nTopLevelDecs)], by simp, by
          rw [firstSet_nt_cons_of_not_nullable cmlG
            [Symbol.tok .semicolonT, Symbol.nt (mkNT .nTopLevelDecs)] not_nullable_E]
          exact ht⟩

/-- Original `NOTIN_firstSet_nV` (`cmlNTPropsScript.sml:707`): none of these
    tokens can start a `nV`, whose first set is the lowercase `alphaT` words
    plus the valid prefix symbols. -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "NOTIN_firstSet_nV"]
theorem NOTIN_firstSet_nV (s : MlString) (i : Int) (c : HolChar) (w : Nat) :
    (.commaT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.lparT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.rparT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.underbarT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.barT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.opT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.fnT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.ifT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.equalsT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.darrowT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.valT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.exceptionT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.endT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.andT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.ffiT s ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.funT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.lbrackT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.localT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.rbrackT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.inT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.intT i ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.stringT s ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.charT c ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.thenT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.elseT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.caseT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.letT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.ofT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.raiseT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.datatypeT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.typeT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.semicolonT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.colonT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.structureT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.wordT w ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.symbolT (ofString "::") ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) ∧
    (.handleT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) := by
  rw [firstSet_nV]
  simp [validPrefixSym]

/-- Original `NOTIN_firstSet_nFQV` (`cmlNTPropsScript.sml:742`).  The final
    conjunct is over `NN nV` in the HOL source; that is reproduced verbatim. -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "NOTIN_firstSet_nFQV"]
theorem NOTIN_firstSet_nFQV (c : HolChar) (s : MlString) (i : Int) (w : Nat) :
    (.andT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.barT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.caseT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.charT c ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.colonT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.commaT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.darrowT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.datatypeT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.elseT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.endT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.equalsT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.exceptionT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.ffiT s ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.fnT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.funT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.ifT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.inT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.intT i ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.lbrackT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.letT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.localT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.lparT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.ofT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.opT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.raiseT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.rbrackT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.rparT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.semicolonT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.stringT s ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.structureT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.thenT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.typeT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.underbarT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.valT ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.wordT w ∉ firstSet cmlG [Symbol.nt (mkNT .nFQV)]) ∧
    (.handleT ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) := by
  rw [firstSet_nFQV, firstSet_nV]
  simp [validPrefixSym]

/-- Original `NOTIN_firstSet_nConstructorName` (`cmlNTPropsScript.sml:783`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "NOTIN_firstSet_nConstructorName"]
theorem NOTIN_firstSet_nConstructorName (c : HolChar) (s : MlString) (i : Int) (w : Nat) :
    (.andT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.barT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.colonT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.caseT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.charT c ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.commaT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.darrowT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.datatypeT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.elseT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.endT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.equalsT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.exceptionT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.ffiT s ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.fnT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.funT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.ifT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.inT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.intT i ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.lbrackT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.letT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.localT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.lparT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.ofT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.opT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.raiseT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.rbrackT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.rparT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.semicolonT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.stringT s ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.structureT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.symbolT (ofString "::") ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.symbolT (ofString "ref") ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.thenT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.typeT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.underbarT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.valT ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) ∧
    (.wordT w ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) := by
  rw [firstSet_nConstructorName]
  simp

/-- Original `firstSets_nV_nConstructorName` (`cmlNTPropsScript.sml:825`): the
    `nV` and `nConstructorName` first sets are disjoint. -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSets_nV_nConstructorName"]
theorem firstSets_nV_nConstructorName (t : Token) :
    ¬(t ∈ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)] ∧
      t ∈ firstSet cmlG [Symbol.nt (mkNT .nV)]) := by
  rw [firstSet_nConstructorName, firstSet_nV]
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  rintro ⟨hleft, hright⟩
  rcases hleft with ⟨str, s1, -, -, -, h1⟩ | ⟨s1, -, hupper, h1⟩
  · rcases hright with ⟨s2, -, hlower, -, -, -, -, h2⟩ | ⟨s2, h2, -⟩
    · subst h1
      simp_all
    · subst h1
      simp_all
  · rcases hright with ⟨s2, -, hlower, -, -, -, -, h2⟩ | ⟨s2, h2, -⟩
    · subst h1
      simp_all
    · subst h1
      simp_all

/- The `firstSetML` counterparts of the `firstSet_*` first-set theorems: away
   from the seen set, the approximate first set of the head nonterminal's word
   is the first set itself. -/

/-- Original `firstSetML_nV` (`cmlNTPropsScript.sml:224`): away from the seen
    set, the approximate first set of `nV`'s word is the first set itself,
    because every `nV` production is token-headed. -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSetML_nV"]
theorem firstSetML_nV (sn : Set (Sum Nonterminal Nat)) (rest : List (Symbol Token Nonterminal))
    (h : mkNT .nV ∉ sn) :
    firstSetML cmlG sn (Symbol.nt (mkNT .nV) :: rest) = firstSet cmlG [Symbol.nt (mkNT .nV)] := by
  rw [firstSetML_eqn]
  exact firstSetML_nt_flat cmlG cmlG_lookup_V not_nullable_V sn rest h
    (fun r hr => by
      rcases hr with ⟨s, -, -, -, rfl⟩ | ⟨s, -, rfl⟩
      · simp only [firstSetML]
      · simp only [firstSetML])

/-- Original `firstSetML_nEliteral` (`cmlNTPropsScript.sml:257`): every
    `nEliteral` production is a single literal token. -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSetML_nEliteral"]
theorem firstSetML_nEliteral (sn : Set (Sum Nonterminal Nat))
    (rest : List (Symbol Token Nonterminal)) (h : mkNT .nEliteral ∉ sn) :
    firstSetML cmlG sn (Symbol.nt (mkNT .nEliteral) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nEliteral)] := by
  rw [firstSetML_eqn]
  exact firstSetML_nt_flat cmlG cmlG_lookup_Eliteral not_nullable_Eliteral sn rest h
    (fun r hr => by
      rcases hr with ⟨i, rfl⟩ | ⟨c, rfl⟩ | ⟨m, rfl⟩ | ⟨n, rfl⟩ | ⟨m, rfl⟩
      · simp only [firstSetML]
      · simp only [firstSetML]
      · simp only [firstSetML]
      · simp only [firstSetML]
      · simp only [firstSetML])

/-- Original `firstSetML_nConstructorName` (`cmlNTPropsScript.sml:214`): the
    two `nConstructorName` productions are a single `nUQConstructorName`
    nonterminal (itself token-headed) and a single `longidT` token. -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSetML_nConstructorName"]
theorem firstSetML_nConstructorName (sn : Set (Sum Nonterminal Nat))
    (rest : List (Symbol Token Nonterminal))
    (h : mkNT .nConstructorName ∉ sn ∧ mkNT .nUQConstructorName ∉ sn) :
    firstSetML cmlG sn (Symbol.nt (mkNT .nConstructorName) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nConstructorName)] := by
  rw [firstSetML_eqn]
  exact firstSetML_nt_flat cmlG cmlG_lookup_ConstructorName not_nullable_ConstructorName
    sn rest h.1
    (fun r hr => by
      rcases hr with rfl | ⟨str, s, -, -, -, rfl⟩
      · exact firstSetML_nt_token_eq cmlG sn cmlG_lookup_UQConstructorName
          not_nullable_UQConstructorName
          (fun r' hr' => by
            obtain ⟨s', -, -, rfl⟩ := hr'
            exact ⟨_, [], rfl⟩)
          (by simp [mkNT]) h.2 []
      · simp only [firstSetML])

/-- Original `firstSetML_nFQV` (`cmlNTPropsScript.sml:233`): the
    `nFQV` productions are a single `nV` nonterminal (token-headed) and a single
    `longidT` token. -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSetML_nFQV"]
theorem firstSetML_nFQV (sn : Set (Sum Nonterminal Nat))
    (rest : List (Symbol Token Nonterminal))
    (h : mkNT .nFQV ∉ sn ∧ mkNT .nV ∉ sn) :
    firstSetML cmlG sn (Symbol.nt (mkNT .nFQV) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nFQV)] := by
  rw [firstSetML_eqn]
  exact firstSetML_nt_flat cmlG cmlG_lookup_FQV not_nullable_FQV sn rest h.1
    (fun r hr => by
      rcases hr with rfl | ⟨str, s, -, -, rfl⟩
      · exact firstSetML_nt_token_eq cmlG sn cmlG_lookup_V not_nullable_V
          (fun r' hr' => by
            rcases hr' with ⟨s', -, -, -, rfl⟩ | ⟨s', -, rfl⟩
            · exact ⟨_, [], rfl⟩
            · exact ⟨_, [], rfl⟩)
          (by simp [mkNT]) h.2 []
      · simp only [firstSetML])

/-- Original `firstSetML_nEbase` (`cmlNTPropsScript.sml:276`).

    Size disclosure (Q27): HOL closes this with one `Cases_on` and three `simp`
    passes.  The Lean proof separates the two unions over the ten `nEbase`
    productions: every production but `[nt nEtuple]` contributes the same set on
    both sides, and when `nEtuple` is already seen the left contribution is
    empty while the right one is `{lparT}`, which the two token-headed `lparT`
    productions already supply. -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSetML_nEbase"]
theorem firstSetML_nEbase (sn : Set (Sum Nonterminal Nat))
    (rest : List (Symbol Token Nonterminal))
    (h : mkNT .nConstructorName ∉ sn ∧ mkNT .nUQConstructorName ∉ sn ∧
      mkNT .nEbase ∉ sn ∧ mkNT .nFQV ∉ sn ∧ mkNT .nV ∉ sn ∧ mkNT .nEliteral ∉ sn) :
    firstSetML cmlG sn (Symbol.nt (mkNT .nEbase) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nEbase)] := by
  obtain ⟨hCN, hUQ, hEb, hFQV, hV, hElt⟩ := h
  rw [firstSetML_eqn]
  let prods : List (Symbol Token Nonterminal) → Prop := fun r =>
    r = [Symbol.tok .lparT, Symbol.nt (mkNT .nEseq), Symbol.tok .rparT] ∨
    r = [Symbol.nt (mkNT .nEtuple)] ∨
    r = [Symbol.tok .lparT, Symbol.tok .rparT] ∨
    r = [Symbol.nt (mkNT .nFQV)] ∨
    r = [Symbol.nt (mkNT .nConstructorName)] ∨
    r = [Symbol.nt (mkNT .nEliteral)] ∨
    r = [Symbol.tok .letT, Symbol.nt (mkNT .nLetDecs), Symbol.tok .inT,
      Symbol.nt (mkNT .nEseq), Symbol.tok .endT] ∨
    r = [Symbol.tok .lbrackT, Symbol.tok .rbrackT] ∨
    r = [Symbol.tok .lbrackT, Symbol.nt (mkNT .nElist1), Symbol.tok .rbrackT] ∨
    r = [Symbol.tok .opT, Symbol.nt (mkNT .nOpID)]
  have hlook : cmlG.rules.lookup (mkNT .nEbase) = some prods := cmlG_lookup_Ebase
  have hL : firstSetML cmlG sn (Symbol.nt (mkNT .nEbase) :: rest) =
      ⋃ r ∈ {r | (⟨prods, hlook⟩ :
            ∃ p, cmlG.rules.lookup (mkNT .nEbase) = some p).choose r},
        firstSetML cmlG (insert (mkNT .nEbase) sn) r := by
    simp only [firstSetML]
    rw [dite_eq_left (⟨prods, hlook⟩ : ∃ p, cmlG.rules.lookup (mkNT .nEbase) = some p)]
    rw [ite_eq_right hEb]
    rw [ite_eq_right not_nullable_Ebase]
    rw [Set.union_empty]
  have hR : firstSetML cmlG ∅ [Symbol.nt (mkNT .nEbase)] =
      ⋃ r ∈ {r | (⟨prods, hlook⟩ :
            ∃ p, cmlG.rules.lookup (mkNT .nEbase) = some p).choose r},
        firstSetML cmlG (insert (mkNT .nEbase) (∅ : Set (Sum Nonterminal Nat))) r := by
    simp only [firstSetML]
    rw [dite_eq_left (⟨prods, hlook⟩ : ∃ p, cmlG.rules.lookup (mkNT .nEbase) = some p)]
    rw [ite_eq_right (by simp)]
    rw [ite_eq_right not_nullable_Ebase]
    rw [Set.union_empty]
  have hIns : ∀ (M : Nonterminal), M ≠ .nEbase → mkNT M ∉ sn →
      mkNT M ∉ insert (mkNT .nEbase) sn := by
    intro M hM hMs
    rw [Set.mem_insert_iff]
    rintro (h | h)
    · exact hM (by simpa [mkNT] using h)
    · exact hMs h
  have hIns0 : ∀ (M : Nonterminal), M ≠ .nEbase →
      mkNT M ∉ insert (mkNT .nEbase) (∅ : Set (Sum Nonterminal Nat)) := by
    intro M hM
    rw [Set.mem_insert_iff]
    rintro (h | h)
    · exact hM (by simpa [mkNT] using h)
    · exact h
  apply Set.Subset.antisymm
  · have h := firstSetML_firstSet cmlG sn (Symbol.nt (mkNT .nEbase) :: rest)
    rw [firstSet_nt_cons_of_not_nullable cmlG rest not_nullable_Ebase] at h
    rw [firstSetML_eqn] at h
    exact h
  · intro x hx
    rw [hR] at hx
    rw [hL]
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨r, hr, hx⟩ := hx
    have hrS : r ∈ {r | (⟨prods, hlook⟩ :
        ∃ p, cmlG.rules.lookup (mkNT .nEbase) = some p).choose r} := hr
    rw [Set.mem_ofPred_eq] at hr
    rw [firstSetML_choose_mem cmlG hlook _ r] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Set.mem_iUnion₂.mpr ⟨_, hrS, by
        simp only [firstSetML] at hx ⊢
        exact hx⟩
    · by_cases hEt : mkNT .nEtuple ∈ sn
      · have hEtR : firstSetML cmlG
            (insert (mkNT .nEbase) (∅ : Set (Sum Nonterminal Nat)))
            [Symbol.nt (mkNT .nEtuple)] = {.lparT} := by
          rw [firstSetML_nt_token cmlG cmlG_lookup_Etuple not_nullable_Etuple
            (fun r' hr' => ⟨_, _, hr'⟩)
            (insert (mkNT .nEbase) (∅ : Set (Sum Nonterminal Nat))) [] (by simp [mkNT])]
          rw [← firstSetML_eqn, firstSet_nEtuple]
        rw [hEtR, Set.mem_singleton_iff] at hx
        subst hx
        exact Set.mem_iUnion₂.mpr
          ⟨[Symbol.tok .lparT, Symbol.nt (mkNT .nEseq), Symbol.tok .rparT],
            mem_prod_set cmlG hlook ⟨prods, hlook⟩ (Or.inl rfl), by
            simp only [firstSetML]
            exact Set.mem_singleton _⟩
      · have heq := firstSetML_nt_token_eq (N := mkNT .nEbase) cmlG sn cmlG_lookup_Etuple
          not_nullable_Etuple (fun r' hr' => ⟨_, _, hr'⟩) (by simp [mkNT]) hEt []
        exact Set.mem_iUnion₂.mpr ⟨_, hrS, by
          rw [heq]
          exact hx⟩
    · exact Set.mem_iUnion₂.mpr ⟨_, hrS, by
        simp only [firstSetML] at hx ⊢
        exact hx⟩
    · rw [firstSetML_nFQV (insert (mkNT .nEbase) (∅ : Set (Sum Nonterminal Nat))) []
          ⟨hIns0 .nFQV (by simp), hIns0 .nV (by simp)⟩] at hx
      exact Set.mem_iUnion₂.mpr ⟨_, hrS, by
        rw [firstSetML_nFQV (insert (mkNT .nEbase) sn) []
          ⟨hIns .nFQV (by simp) hFQV, hIns .nV (by simp) hV⟩]
        exact hx⟩
    · rw [firstSetML_nConstructorName (insert (mkNT .nEbase) (∅ : Set (Sum Nonterminal Nat))) []
          ⟨hIns0 .nConstructorName (by simp), hIns0 .nUQConstructorName (by simp)⟩] at hx
      exact Set.mem_iUnion₂.mpr ⟨_, hrS, by
        rw [firstSetML_nConstructorName (insert (mkNT .nEbase) sn) []
          ⟨hIns .nConstructorName (by simp) hCN,
            hIns .nUQConstructorName (by simp) hUQ⟩]
        exact hx⟩
    · have heq := firstSetML_nt_token_eq (N := mkNT .nEbase) cmlG sn cmlG_lookup_Eliteral
          not_nullable_Eliteral
          (fun r' hr' => by
            rcases hr' with ⟨i, rfl⟩ | ⟨c, rfl⟩ | ⟨m, rfl⟩ | ⟨n, rfl⟩ | ⟨m, rfl⟩
            · exact ⟨_, [], rfl⟩
            · exact ⟨_, [], rfl⟩
            · exact ⟨_, [], rfl⟩
            · exact ⟨_, [], rfl⟩
            · exact ⟨_, [], rfl⟩)
          (by simp [mkNT]) hElt []
      exact Set.mem_iUnion₂.mpr ⟨_, hrS, by
        rw [heq]
        exact hx⟩
    · exact Set.mem_iUnion₂.mpr ⟨_, hrS, by
        simp only [firstSetML] at hx ⊢
        exact hx⟩
    · exact Set.mem_iUnion₂.mpr ⟨_, hrS, by
        simp only [firstSetML] at hx ⊢
        exact hx⟩
    · exact Set.mem_iUnion₂.mpr ⟨_, hrS, by
        simp only [firstSetML] at hx ⊢
        exact hx⟩
    · exact Set.mem_iUnion₂.mpr ⟨_, hrS, by
        simp only [firstSetML] at hx ⊢
        exact hx⟩

/-- `mkNT M ∉ s` lifts to `mkNT M ∉ insert (mkNT N) s` when `M ≠ N`. -/
private theorem notMem_insert_nt {M N : Nonterminal} {s : Set (Sum Nonterminal Nat)}
    (hMN : M ≠ N) (hMs : mkNT M ∉ s) : mkNT M ∉ insert (mkNT N) s := by
  refine notMem_insert_of_ne ?_ hMs
  intro hEq
  exact hMN (by simpa [mkNT] using hEq)

/-- A chain step of the `firstSetML` family: an unseen, non-nullable head `N`
    whose rule table contains the production `[nt M]`, whose own first set is
    `T`, and whose `M`-production already approximates `T` at the extended seen
    set, has approximate first set `T`. -/
private theorem firstSetML_nt_chain {N M : Nonterminal}
    {prodsN : List (Symbol Token Nonterminal) → Prop}
    (hlookN : cmlG.rules.lookup (mkNT N) = some prodsN)
    (hnullN : ¬ nullable cmlG [Symbol.nt (mkNT N)])
    (hprod : prodsN [Symbol.nt (mkNT M)]) {T : Set Token}
    (hNfirst : firstSet cmlG [Symbol.nt (mkNT N)] = T)
    (sn : Set (Sum Nonterminal Nat)) (rest : List (Symbol Token Nonterminal))
    (hN : mkNT N ∉ sn)
    (hML : firstSetML cmlG (insert (mkNT N) sn) [Symbol.nt (mkNT M)] = T) :
    firstSetML cmlG sn (Symbol.nt (mkNT N) :: rest) = T := by
  apply Set.Subset.antisymm
  · have hle := firstSetML_firstSet cmlG sn (Symbol.nt (mkNT N) :: rest)
    rw [firstSet_nt_cons_of_not_nullable cmlG rest hnullN, hNfirst] at hle
    exact hle
  · intro x hx
    have hL : firstSetML cmlG sn (Symbol.nt (mkNT N) :: rest) =
        ⋃ r ∈ {r | (⟨prodsN, hlookN⟩ :
              ∃ p, cmlG.rules.lookup (mkNT N) = some p).choose r},
          firstSetML cmlG (insert (mkNT N) sn) r := by
      simp only [firstSetML]
      rw [dite_eq_left (⟨prodsN, hlookN⟩ : ∃ p, cmlG.rules.lookup (mkNT N) = some p)]
      rw [ite_eq_right hN]
      rw [ite_eq_right hnullN]
      rw [Set.union_empty]
    rw [hL]
    refine Set.mem_iUnion₂.mpr ⟨[Symbol.nt (mkNT M)], ?_, ?_⟩
    · exact mem_prod_set cmlG hlookN ⟨prodsN, hlookN⟩ hprod
    · rw [hML]
      exact hx

/-- Original `firstSetML_nEapp` (`cmlNTPropsScript.sml:296`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSetML_nEapp"]
theorem firstSetML_nEapp (sn : Set (Sum Nonterminal Nat))
    (rest : List (Symbol Token Nonterminal))
    (h : mkNT .nConstructorName ∉ sn ∧ mkNT .nUQConstructorName ∉ sn ∧
      mkNT .nEbase ∉ sn ∧ mkNT .nFQV ∉ sn ∧ mkNT .nV ∉ sn ∧ mkNT .nEapp ∉ sn ∧
      mkNT .nEliteral ∉ sn) :
    firstSetML cmlG sn (Symbol.nt (mkNT .nEapp) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nEbase)] := by
  obtain ⟨hCN, hUQ, hEb, hFQV, hV, hEapp, hElt⟩ := h
  exact firstSetML_nt_chain cmlG_lookup_Eapp not_nullable_Eapp (Or.inr rfl) firstSet_nEapp
    sn rest hEapp
    (firstSetML_nEbase (insert (mkNT .nEapp) sn) []
      ⟨notMem_insert_nt (by simp) hCN, notMem_insert_nt (by simp) hUQ,
        notMem_insert_nt (by simp) hEb, notMem_insert_nt (by simp) hFQV,
        notMem_insert_nt (by simp) hV, notMem_insert_nt (by simp) hElt⟩)

/-- Original `firstSetML_nEmult` (`cmlNTPropsScript.sml:315`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSetML_nEmult"]
theorem firstSetML_nEmult (sn : Set (Sum Nonterminal Nat))
    (rest : List (Symbol Token Nonterminal))
    (h : mkNT .nConstructorName ∉ sn ∧ mkNT .nUQConstructorName ∉ sn ∧
      mkNT .nEbase ∉ sn ∧ mkNT .nFQV ∉ sn ∧ mkNT .nV ∉ sn ∧ mkNT .nEapp ∉ sn ∧
      mkNT .nEmult ∉ sn ∧ mkNT .nEliteral ∉ sn) :
    firstSetML cmlG sn (Symbol.nt (mkNT .nEmult) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nEbase)] := by
  obtain ⟨hCN, hUQ, hEb, hFQV, hV, hEapp, hEmult, hElt⟩ := h
  exact firstSetML_nt_chain cmlG_lookup_Emult not_nullable_Emult (Or.inr rfl) firstSet_nEmult
    sn rest hEmult
    (firstSetML_nEapp (insert (mkNT .nEmult) sn) []
      ⟨notMem_insert_nt (by simp) hCN, notMem_insert_nt (by simp) hUQ,
        notMem_insert_nt (by simp) hEb, notMem_insert_nt (by simp) hFQV,
        notMem_insert_nt (by simp) hV, notMem_insert_nt (by simp) hEapp,
        notMem_insert_nt (by simp) hElt⟩)

/-- Original `firstSetML_nEadd` (`cmlNTPropsScript.sml:333`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSetML_nEadd"]
theorem firstSetML_nEadd (sn : Set (Sum Nonterminal Nat))
    (rest : List (Symbol Token Nonterminal))
    (h : mkNT .nConstructorName ∉ sn ∧ mkNT .nUQConstructorName ∉ sn ∧
      mkNT .nEbase ∉ sn ∧ mkNT .nFQV ∉ sn ∧ mkNT .nV ∉ sn ∧ mkNT .nEapp ∉ sn ∧
      mkNT .nEmult ∉ sn ∧ mkNT .nEadd ∉ sn ∧ mkNT .nEliteral ∉ sn) :
    firstSetML cmlG sn (Symbol.nt (mkNT .nEadd) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nEbase)] := by
  obtain ⟨hCN, hUQ, hEb, hFQV, hV, hEapp, hEmult, hEadd, hElt⟩ := h
  exact firstSetML_nt_chain cmlG_lookup_Eadd not_nullable_Eadd (Or.inr rfl) firstSet_nEadd
    sn rest hEadd
    (firstSetML_nEmult (insert (mkNT .nEadd) sn) []
      ⟨notMem_insert_nt (by simp) hCN, notMem_insert_nt (by simp) hUQ,
        notMem_insert_nt (by simp) hEb, notMem_insert_nt (by simp) hFQV,
        notMem_insert_nt (by simp) hV, notMem_insert_nt (by simp) hEapp,
        notMem_insert_nt (by simp) hEmult, notMem_insert_nt (by simp) hElt⟩)

/-- Original `firstSetML_nElistop` (`cmlNTPropsScript.sml:351`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSetML_nElistop"]
theorem firstSetML_nElistop (sn : Set (Sum Nonterminal Nat))
    (rest : List (Symbol Token Nonterminal))
    (h : mkNT .nConstructorName ∉ sn ∧ mkNT .nUQConstructorName ∉ sn ∧
      mkNT .nEbase ∉ sn ∧ mkNT .nFQV ∉ sn ∧ mkNT .nV ∉ sn ∧ mkNT .nEapp ∉ sn ∧
      mkNT .nEmult ∉ sn ∧ mkNT .nEadd ∉ sn ∧ mkNT .nElistop ∉ sn ∧
      mkNT .nEliteral ∉ sn) :
    firstSetML cmlG sn (Symbol.nt (mkNT .nElistop) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nEbase)] := by
  obtain ⟨hCN, hUQ, hEb, hFQV, hV, hEapp, hEmult, hEadd, hElistop, hElt⟩ := h
  exact firstSetML_nt_chain cmlG_lookup_Elistop not_nullable_Elistop (Or.inr rfl)
    (firstSet_nElistop []) sn rest hElistop
    (firstSetML_nEadd (insert (mkNT .nElistop) sn) []
      ⟨notMem_insert_nt (by simp) hCN, notMem_insert_nt (by simp) hUQ,
        notMem_insert_nt (by simp) hEb, notMem_insert_nt (by simp) hFQV,
        notMem_insert_nt (by simp) hV, notMem_insert_nt (by simp) hEapp,
        notMem_insert_nt (by simp) hEmult, notMem_insert_nt (by simp) hEadd,
        notMem_insert_nt (by simp) hElt⟩)

/-- Original `firstSetML_nErel` (`cmlNTPropsScript.sml:370`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSetML_nErel"]
theorem firstSetML_nErel (sn : Set (Sum Nonterminal Nat))
    (rest : List (Symbol Token Nonterminal))
    (h : mkNT .nConstructorName ∉ sn ∧ mkNT .nUQConstructorName ∉ sn ∧
      mkNT .nEbase ∉ sn ∧ mkNT .nFQV ∉ sn ∧ mkNT .nV ∉ sn ∧ mkNT .nEapp ∉ sn ∧
      mkNT .nEmult ∉ sn ∧ mkNT .nEadd ∉ sn ∧ mkNT .nErel ∉ sn ∧
      mkNT .nElistop ∉ sn ∧ mkNT .nEliteral ∉ sn) :
    firstSetML cmlG sn (Symbol.nt (mkNT .nErel) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nEbase)] := by
  obtain ⟨hCN, hUQ, hEb, hFQV, hV, hEapp, hEmult, hEadd, hErel, hElistop, hElt⟩ := h
  exact firstSetML_nt_chain cmlG_lookup_Erel not_nullable_Erel (Or.inr rfl)
    (firstSet_nErel []) sn rest hErel
    (firstSetML_nElistop (insert (mkNT .nErel) sn) []
      ⟨notMem_insert_nt (by simp) hCN, notMem_insert_nt (by simp) hUQ,
        notMem_insert_nt (by simp) hEb, notMem_insert_nt (by simp) hFQV,
        notMem_insert_nt (by simp) hV, notMem_insert_nt (by simp) hEapp,
        notMem_insert_nt (by simp) hEmult, notMem_insert_nt (by simp) hEadd,
        notMem_insert_nt (by simp) hElistop, notMem_insert_nt (by simp) hElt⟩)

/-- Original `firstSetML_nEcomp` (`cmlNTPropsScript.sml:388`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSetML_nEcomp"]
theorem firstSetML_nEcomp (sn : Set (Sum Nonterminal Nat))
    (rest : List (Symbol Token Nonterminal))
    (h : mkNT .nConstructorName ∉ sn ∧ mkNT .nUQConstructorName ∉ sn ∧
      mkNT .nEbase ∉ sn ∧ mkNT .nFQV ∉ sn ∧ mkNT .nV ∉ sn ∧ mkNT .nEapp ∉ sn ∧
      mkNT .nEmult ∉ sn ∧ mkNT .nEadd ∉ sn ∧ mkNT .nErel ∉ sn ∧ mkNT .nEcomp ∉ sn ∧
      mkNT .nElistop ∉ sn ∧ mkNT .nEliteral ∉ sn) :
    firstSetML cmlG sn (Symbol.nt (mkNT .nEcomp) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nEbase)] := by
  obtain ⟨hCN, hUQ, hEb, hFQV, hV, hEapp, hEmult, hEadd, hErel, hEcomp, hElistop, hElt⟩ := h
  exact firstSetML_nt_chain cmlG_lookup_Ecomp not_nullable_Ecomp (Or.inr rfl)
    (firstSet_nEcomp []) sn rest hEcomp
    (firstSetML_nErel (insert (mkNT .nEcomp) sn) []
      ⟨notMem_insert_nt (by simp) hCN, notMem_insert_nt (by simp) hUQ,
        notMem_insert_nt (by simp) hEb, notMem_insert_nt (by simp) hFQV,
        notMem_insert_nt (by simp) hV, notMem_insert_nt (by simp) hEapp,
        notMem_insert_nt (by simp) hEmult, notMem_insert_nt (by simp) hEadd,
        notMem_insert_nt (by simp) hErel, notMem_insert_nt (by simp) hElistop,
        notMem_insert_nt (by simp) hElt⟩)

/-- Original `firstSetML_nEbefore` (`cmlNTPropsScript.sml:406`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSetML_nEbefore"]
theorem firstSetML_nEbefore (sn : Set (Sum Nonterminal Nat))
    (rest : List (Symbol Token Nonterminal))
    (h : mkNT .nConstructorName ∉ sn ∧ mkNT .nUQConstructorName ∉ sn ∧
      mkNT .nEbase ∉ sn ∧ mkNT .nFQV ∉ sn ∧ mkNT .nV ∉ sn ∧ mkNT .nEapp ∉ sn ∧
      mkNT .nEmult ∉ sn ∧ mkNT .nEadd ∉ sn ∧ mkNT .nErel ∉ sn ∧ mkNT .nEcomp ∉ sn ∧
      mkNT .nEbefore ∉ sn ∧ mkNT .nElistop ∉ sn ∧ mkNT .nEliteral ∉ sn) :
    firstSetML cmlG sn (Symbol.nt (mkNT .nEbefore) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nEbase)] := by
  obtain ⟨hCN, hUQ, hEb, hFQV, hV, hEapp, hEmult, hEadd, hErel, hEcomp, hEbefore,
    hElistop, hElt⟩ := h
  exact firstSetML_nt_chain cmlG_lookup_Ebefore not_nullable_Ebefore (Or.inr rfl)
    (firstSet_nEbefore []) sn rest hEbefore
    (firstSetML_nEcomp (insert (mkNT .nEbefore) sn) []
      ⟨notMem_insert_nt (by simp) hCN, notMem_insert_nt (by simp) hUQ,
        notMem_insert_nt (by simp) hEb, notMem_insert_nt (by simp) hFQV,
        notMem_insert_nt (by simp) hV, notMem_insert_nt (by simp) hEapp,
        notMem_insert_nt (by simp) hEmult, notMem_insert_nt (by simp) hEadd,
        notMem_insert_nt (by simp) hErel, notMem_insert_nt (by simp) hEcomp,
        notMem_insert_nt (by simp) hElistop, notMem_insert_nt (by simp) hElt⟩)

/-- Original `firstSetML_nEtyped` (`cmlNTPropsScript.sml:423`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSetML_nEtyped"]
theorem firstSetML_nEtyped (sn : Set (Sum Nonterminal Nat))
    (rest : List (Symbol Token Nonterminal))
    (h : mkNT .nConstructorName ∉ sn ∧ mkNT .nUQConstructorName ∉ sn ∧
      mkNT .nEbase ∉ sn ∧ mkNT .nFQV ∉ sn ∧ mkNT .nV ∉ sn ∧ mkNT .nEapp ∉ sn ∧
      mkNT .nEmult ∉ sn ∧ mkNT .nEadd ∉ sn ∧ mkNT .nErel ∉ sn ∧ mkNT .nEcomp ∉ sn ∧
      mkNT .nEbefore ∉ sn ∧ mkNT .nEtyped ∉ sn ∧ mkNT .nElistop ∉ sn ∧
      mkNT .nEliteral ∉ sn) :
    firstSetML cmlG sn (Symbol.nt (mkNT .nEtyped) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nEbase)] := by
  obtain ⟨hCN, hUQ, hEb, hFQV, hV, hEapp, hEmult, hEadd, hErel, hEcomp, hEbefore,
    hEtyped, hElistop, hElt⟩ := h
  exact firstSetML_nt_chain cmlG_lookup_Etyped not_nullable_Etyped (Or.inl rfl)
    (firstSet_nEtyped []) sn rest hEtyped
    (firstSetML_nEbefore (insert (mkNT .nEtyped) sn) []
      ⟨notMem_insert_nt (by simp) hCN, notMem_insert_nt (by simp) hUQ,
        notMem_insert_nt (by simp) hEb, notMem_insert_nt (by simp) hFQV,
        notMem_insert_nt (by simp) hV, notMem_insert_nt (by simp) hEapp,
        notMem_insert_nt (by simp) hEmult, notMem_insert_nt (by simp) hEadd,
        notMem_insert_nt (by simp) hErel, notMem_insert_nt (by simp) hEcomp,
        notMem_insert_nt (by simp) hEbefore, notMem_insert_nt (by simp) hElistop,
        notMem_insert_nt (by simp) hElt⟩)

/-- Original `firstSetML_nElogicAND` (`cmlNTPropsScript.sml:442`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSetML_nElogicAND"]
theorem firstSetML_nElogicAND (sn : Set (Sum Nonterminal Nat))
    (rest : List (Symbol Token Nonterminal))
    (h : mkNT .nConstructorName ∉ sn ∧ mkNT .nUQConstructorName ∉ sn ∧
      mkNT .nEbase ∉ sn ∧ mkNT .nFQV ∉ sn ∧ mkNT .nV ∉ sn ∧ mkNT .nEapp ∉ sn ∧
      mkNT .nEmult ∉ sn ∧ mkNT .nEadd ∉ sn ∧ mkNT .nErel ∉ sn ∧ mkNT .nEcomp ∉ sn ∧
      mkNT .nEbefore ∉ sn ∧ mkNT .nEtyped ∉ sn ∧ mkNT .nElogicAND ∉ sn ∧
      mkNT .nElistop ∉ sn ∧ mkNT .nEliteral ∉ sn) :
    firstSetML cmlG sn (Symbol.nt (mkNT .nElogicAND) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nEbase)] := by
  obtain ⟨hCN, hUQ, hEb, hFQV, hV, hEapp, hEmult, hEadd, hErel, hEcomp, hEbefore,
    hEtyped, hElogicAND, hElistop, hElt⟩ := h
  exact firstSetML_nt_chain cmlG_lookup_ElogicAND not_nullable_ElogicAND (Or.inr rfl)
    (firstSet_nElogicAND []) sn rest hElogicAND
    (firstSetML_nEtyped (insert (mkNT .nElogicAND) sn) []
      ⟨notMem_insert_nt (by simp) hCN, notMem_insert_nt (by simp) hUQ,
        notMem_insert_nt (by simp) hEb, notMem_insert_nt (by simp) hFQV,
        notMem_insert_nt (by simp) hV, notMem_insert_nt (by simp) hEapp,
        notMem_insert_nt (by simp) hEmult, notMem_insert_nt (by simp) hEadd,
        notMem_insert_nt (by simp) hErel, notMem_insert_nt (by simp) hEcomp,
        notMem_insert_nt (by simp) hEbefore, notMem_insert_nt (by simp) hEtyped,
        notMem_insert_nt (by simp) hElistop, notMem_insert_nt (by simp) hElt⟩)

/-- Original `firstSetML_nElogicOR` (`cmlNTPropsScript.sml:462`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSetML_nElogicOR"]
theorem firstSetML_nElogicOR (sn : Set (Sum Nonterminal Nat))
    (rest : List (Symbol Token Nonterminal))
    (h : mkNT .nConstructorName ∉ sn ∧ mkNT .nUQConstructorName ∉ sn ∧
      mkNT .nEbase ∉ sn ∧ mkNT .nFQV ∉ sn ∧ mkNT .nV ∉ sn ∧ mkNT .nEapp ∉ sn ∧
      mkNT .nEmult ∉ sn ∧ mkNT .nEadd ∉ sn ∧ mkNT .nErel ∉ sn ∧ mkNT .nEcomp ∉ sn ∧
      mkNT .nEbefore ∉ sn ∧ mkNT .nEtyped ∉ sn ∧ mkNT .nElogicAND ∉ sn ∧
      mkNT .nElogicOR ∉ sn ∧ mkNT .nElistop ∉ sn ∧ mkNT .nEliteral ∉ sn) :
    firstSetML cmlG sn (Symbol.nt (mkNT .nElogicOR) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nEbase)] := by
  obtain ⟨hCN, hUQ, hEb, hFQV, hV, hEapp, hEmult, hEadd, hErel, hEcomp, hEbefore,
    hEtyped, hElogicAND, hElogicOR, hElistop, hElt⟩ := h
  exact firstSetML_nt_chain cmlG_lookup_ElogicOR not_nullable_ElogicOR (Or.inr rfl)
    (firstSet_nElogicOR []) sn rest hElogicOR
    (firstSetML_nElogicAND (insert (mkNT .nElogicOR) sn) []
      ⟨notMem_insert_nt (by simp) hCN, notMem_insert_nt (by simp) hUQ,
        notMem_insert_nt (by simp) hEb, notMem_insert_nt (by simp) hFQV,
        notMem_insert_nt (by simp) hV, notMem_insert_nt (by simp) hEapp,
        notMem_insert_nt (by simp) hEmult, notMem_insert_nt (by simp) hEadd,
        notMem_insert_nt (by simp) hErel, notMem_insert_nt (by simp) hEcomp,
        notMem_insert_nt (by simp) hEbefore, notMem_insert_nt (by simp) hEtyped,
        notMem_insert_nt (by simp) hElogicAND, notMem_insert_nt (by simp) hElistop,
        notMem_insert_nt (by simp) hElt⟩)

/-- Original `firstSetML_nEhandle` (`cmlNTPropsScript.sml:482`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSetML_nEhandle"]
theorem firstSetML_nEhandle (sn : Set (Sum Nonterminal Nat))
    (rest : List (Symbol Token Nonterminal))
    (h : mkNT .nConstructorName ∉ sn ∧ mkNT .nUQConstructorName ∉ sn ∧
      mkNT .nEbase ∉ sn ∧ mkNT .nFQV ∉ sn ∧ mkNT .nV ∉ sn ∧ mkNT .nEapp ∉ sn ∧
      mkNT .nEmult ∉ sn ∧ mkNT .nEadd ∉ sn ∧ mkNT .nErel ∉ sn ∧ mkNT .nEcomp ∉ sn ∧
      mkNT .nEbefore ∉ sn ∧ mkNT .nEtyped ∉ sn ∧ mkNT .nElogicAND ∉ sn ∧
      mkNT .nElogicOR ∉ sn ∧ mkNT .nEhandle ∉ sn ∧ mkNT .nElistop ∉ sn ∧
      mkNT .nEliteral ∉ sn) :
    firstSetML cmlG sn (Symbol.nt (mkNT .nEhandle) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nEbase)] := by
  obtain ⟨hCN, hUQ, hEb, hFQV, hV, hEapp, hEmult, hEadd, hErel, hEcomp, hEbefore,
    hEtyped, hElogicAND, hElogicOR, hEhandle, hElistop, hElt⟩ := h
  exact firstSetML_nt_chain cmlG_lookup_Ehandle not_nullable_Ehandle (Or.inl rfl)
    (firstSet_nEhandle []) sn rest hEhandle
    (firstSetML_nElogicOR (insert (mkNT .nEhandle) sn) []
      ⟨notMem_insert_nt (by simp) hCN, notMem_insert_nt (by simp) hUQ,
        notMem_insert_nt (by simp) hEb, notMem_insert_nt (by simp) hFQV,
        notMem_insert_nt (by simp) hV, notMem_insert_nt (by simp) hEapp,
        notMem_insert_nt (by simp) hEmult, notMem_insert_nt (by simp) hEadd,
        notMem_insert_nt (by simp) hErel, notMem_insert_nt (by simp) hEcomp,
        notMem_insert_nt (by simp) hEbefore, notMem_insert_nt (by simp) hEtyped,
        notMem_insert_nt (by simp) hElogicAND, notMem_insert_nt (by simp) hElogicOR,
        notMem_insert_nt (by simp) hElistop, notMem_insert_nt (by simp) hElt⟩)

/-- Original `firstSetML_nE` (`cmlNTPropsScript.sml:549`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSetML_nE"]
theorem firstSetML_nE (sn : Set (Sum Nonterminal Nat)) (rest : List (Symbol Token Nonterminal))
    (h : mkNT .nConstructorName ∉ sn ∧ mkNT .nUQConstructorName ∉ sn ∧
      mkNT .nEbase ∉ sn ∧ mkNT .nFQV ∉ sn ∧ mkNT .nV ∉ sn ∧ mkNT .nEapp ∉ sn ∧
      mkNT .nEmult ∉ sn ∧ mkNT .nEadd ∉ sn ∧ mkNT .nErel ∉ sn ∧ mkNT .nEcomp ∉ sn ∧
      mkNT .nEbefore ∉ sn ∧ mkNT .nEtyped ∉ sn ∧ mkNT .nElogicAND ∉ sn ∧
      mkNT .nElogicOR ∉ sn ∧ mkNT .nEhandle ∉ sn ∧ mkNT .nE ∉ sn ∧
      mkNT .nElistop ∉ sn ∧ mkNT .nEliteral ∉ sn) :
    firstSetML cmlG sn (Symbol.nt (mkNT .nE) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nE)] := by
  obtain ⟨hCN, hUQ, hEb, hFQV, hV, hEapp, hEmult, hEadd, hErel, hEcomp, hEbefore,
    hEtyped, hElogicAND, hElogicOR, hEhandle, hE, hElistop, hElt⟩ := h
  apply Set.Subset.antisymm
  · have hle := firstSetML_firstSet cmlG sn (Symbol.nt (mkNT .nE) :: rest)
    rw [firstSet_nt_cons_of_not_nullable cmlG rest not_nullable_E] at hle
    exact hle
  · intro x hx
    have hL : firstSetML cmlG sn (Symbol.nt (mkNT .nE) :: rest) =
        ⋃ r ∈ {r | (⟨_, cmlG_lookup_E⟩ :
              ∃ p, cmlG.rules.lookup (mkNT .nE) = some p).choose r},
          firstSetML cmlG (insert (mkNT .nE) sn) r := by
      simp only [firstSetML]
      rw [dite_eq_left (⟨_, cmlG_lookup_E⟩ : ∃ p, cmlG.rules.lookup (mkNT .nE) = some p)]
      rw [ite_eq_right hE]
      rw [ite_eq_right not_nullable_E]
      rw [Set.union_empty]
    rw [hL]
    rw [firstSet_nE []] at hx
    rw [Set.mem_union] at hx
    rcases hx with hx | hx
    · refine Set.mem_iUnion₂.mpr ⟨[Symbol.nt (mkNT .nEhandle)], ?_, ?_⟩
      · exact mem_prod_set cmlG cmlG_lookup_E ⟨_, cmlG_lookup_E⟩ (by simp)
      · rw [firstSetML_nEhandle (insert (mkNT .nE) sn) []
          ⟨notMem_insert_nt (by simp) hCN, notMem_insert_nt (by simp) hUQ,
            notMem_insert_nt (by simp) hEb, notMem_insert_nt (by simp) hFQV,
            notMem_insert_nt (by simp) hV, notMem_insert_nt (by simp) hEapp,
            notMem_insert_nt (by simp) hEmult, notMem_insert_nt (by simp) hEadd,
            notMem_insert_nt (by simp) hErel, notMem_insert_nt (by simp) hEcomp,
            notMem_insert_nt (by simp) hEbefore, notMem_insert_nt (by simp) hEtyped,
            notMem_insert_nt (by simp) hElogicAND, notMem_insert_nt (by simp) hElogicOR,
            notMem_insert_nt (by simp) hEhandle, notMem_insert_nt (by simp) hElistop,
            notMem_insert_nt (by simp) hElt⟩]
        exact hx
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · refine Set.mem_iUnion₂.mpr
          ⟨[Symbol.tok .ifT, Symbol.nt (mkNT .nE), Symbol.tok .thenT, Symbol.nt (mkNT .nE),
            Symbol.tok .elseT, Symbol.nt (mkNT .nE)], ?_, ?_⟩
        · exact mem_prod_set cmlG cmlG_lookup_E ⟨_, cmlG_lookup_E⟩ (by simp)
        · simp only [firstSetML]
          exact Set.mem_singleton _
      · refine Set.mem_iUnion₂.mpr
          ⟨[Symbol.tok .caseT, Symbol.nt (mkNT .nE), Symbol.tok .ofT,
            Symbol.nt (mkNT .nPEs)], ?_, ?_⟩
        · exact mem_prod_set cmlG cmlG_lookup_E ⟨_, cmlG_lookup_E⟩ (by simp)
        · simp only [firstSetML]
          exact Set.mem_singleton _
      · refine Set.mem_iUnion₂.mpr
          ⟨[Symbol.tok .fnT, Symbol.nt (mkNT .nPattern), Symbol.tok .darrowT,
            Symbol.nt (mkNT .nE)], ?_, ?_⟩
        · exact mem_prod_set cmlG cmlG_lookup_E ⟨_, cmlG_lookup_E⟩ (by simp)
        · simp only [firstSetML]
          exact Set.mem_singleton _
      · refine Set.mem_iUnion₂.mpr ⟨[Symbol.tok .raiseT, Symbol.nt (mkNT .nE)], ?_, ?_⟩
        · exact mem_prod_set cmlG cmlG_lookup_E ⟨_, cmlG_lookup_E⟩ (by simp)
        · simp only [firstSetML]
          exact Set.mem_singleton _

/-- Original `firstSetML_nPtuple` (`cmlNTPropsScript.sml:576`): both `nPtuple`
    productions are `lparT`-headed. -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSetML_nPtuple"]
theorem firstSetML_nPtuple (sn : Set (Sum Nonterminal Nat))
    (rest : List (Symbol Token Nonterminal)) (h : mkNT .nPtuple ∉ sn) :
    firstSetML cmlG sn (Symbol.nt (mkNT .nPtuple) :: rest) = {.lparT} := by
  rw [firstSetML_nt_flat cmlG cmlG_lookup_Ptuple not_nullable_Ptuple sn rest h
    (fun r hr => by
      rcases hr with rfl | rfl
      · simp only [firstSetML]
      · simp only [firstSetML])]
  rw [← firstSetML_eqn]
  exact firstSet_nPtuple []

/-- Original `firstSetML_nPbase` (`cmlNTPropsScript.sml:599`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSetML_nPbase"]
theorem firstSetML_nPbase (sn : Set (Sum Nonterminal Nat))
    (rest : List (Symbol Token Nonterminal))
    (h : mkNT .nPbase ∉ sn ∧ mkNT .nV ∉ sn ∧ mkNT .nConstructorName ∉ sn ∧
      mkNT .nUQConstructorName ∉ sn ∧ mkNT .nPtuple ∉ sn) :
    firstSetML cmlG sn (Symbol.nt (mkNT .nPbase) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nPbase)] := by
  obtain ⟨hPbase, hV, hCN, hUQ, hPtuple⟩ := h
  apply Set.Subset.antisymm
  · have hle := firstSetML_firstSet cmlG sn (Symbol.nt (mkNT .nPbase) :: rest)
    rw [firstSet_nt_cons_of_not_nullable cmlG rest not_nullable_Pbase] at hle
    exact hle
  · intro x hx
    have hL : firstSetML cmlG sn (Symbol.nt (mkNT .nPbase) :: rest) =
        ⋃ r ∈ {r | (⟨_, cmlG_lookup_Pbase⟩ :
              ∃ p, cmlG.rules.lookup (mkNT .nPbase) = some p).choose r},
          firstSetML cmlG (insert (mkNT .nPbase) sn) r := by
      simp only [firstSetML]
      rw [dite_eq_left (⟨_, cmlG_lookup_Pbase⟩ : ∃ p, cmlG.rules.lookup (mkNT .nPbase) = some p)]
      rw [ite_eq_right hPbase]
      rw [ite_eq_right not_nullable_Pbase]
      rw [Set.union_empty]
    rw [hL]
    rw [firstSet_NT (rest := [])] at hx
    rw [ite_eq_left ⟨_, cmlG_lookup_Pbase⟩, ite_eq_right not_nullable_Pbase, Set.union_empty] at hx
    obtain ⟨r, hr, hx⟩ := Set.mem_iUnion₂.mp hx
    rw [Set.mem_ofPred_eq] at hr
    obtain ⟨prods', hlook', hmem⟩ := hr
    rw [Option.some.inj (hlook'.symm.trans cmlG_lookup_Pbase)] at hmem
    have hmemS : r ∈ {r | (⟨_, cmlG_lookup_Pbase⟩ :
        ∃ p, cmlG.rules.lookup (mkNT .nPbase) = some p).choose r} :=
      mem_prod_set cmlG cmlG_lookup_Pbase ⟨_, cmlG_lookup_Pbase⟩ hmem
    refine Set.mem_iUnion₂.mpr ⟨r, hmemS, ?_⟩
    rcases hmem with rfl | rfl | ⟨i, rfl⟩ | ⟨m, rfl⟩ | ⟨c, rfl⟩ | rfl | rfl | rfl | rfl | rfl
    · rw [firstSetML_nV (insert (mkNT .nPbase) sn) []
        (notMem_insert_nt (by simp) hV)]
      exact hx
    · rw [firstSetML_nConstructorName (insert (mkNT .nPbase) sn) []
        ⟨notMem_insert_nt (by simp) hCN, notMem_insert_nt (by simp) hUQ⟩]
      exact hx
    · rw [firstSet_TOK] at hx
      simp only [firstSetML]
      exact hx
    · rw [firstSet_TOK] at hx
      simp only [firstSetML]
      exact hx
    · rw [firstSet_TOK] at hx
      simp only [firstSetML]
      exact hx
    · rw [firstSet_nPtuple []] at hx
      rw [firstSetML_nPtuple (insert (mkNT .nPbase) sn) []
        (notMem_insert_nt (by simp) hPtuple)]
      exact hx
    · rw [firstSet_TOK] at hx
      simp only [firstSetML]
      exact hx
    · rw [firstSet_TOK] at hx
      simp only [firstSetML]
      exact hx
    · rw [firstSet_TOK] at hx
      simp only [firstSetML]
      exact hx
    · rw [firstSet_TOK] at hx
      simp only [firstSetML]
      exact hx

/-- Original `firstSetML_nPConApp` (`cmlNTPropsScript.sml:617`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSetML_nPConApp"]
theorem firstSetML_nPConApp (sn : Set (Sum Nonterminal Nat))
    (rest : List (Symbol Token Nonterminal))
    (h : mkNT .nConstructorName ∉ sn ∧ mkNT .nPConApp ∉ sn ∧
      mkNT .nUQConstructorName ∉ sn) :
    firstSetML cmlG sn (Symbol.nt (mkNT .nPConApp) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nConstructorName)] := by
  obtain ⟨hCN, hPConApp, hUQ⟩ := h
  exact firstSetML_nt_chain cmlG_lookup_PConApp not_nullable_PConApp (Or.inl rfl)
    (firstSet_nPConApp []) sn rest hPConApp
    (firstSetML_nConstructorName (insert (mkNT .nPConApp) sn) []
      ⟨notMem_insert_nt (by simp) hCN, notMem_insert_nt (by simp) hUQ⟩)

/-- Original `firstSetML_nPapp` (`cmlNTPropsScript.sml:635`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSetML_nPapp"]
theorem firstSetML_nPapp (sn : Set (Sum Nonterminal Nat))
    (rest : List (Symbol Token Nonterminal))
    (h : mkNT .nPbase ∉ sn ∧ mkNT .nV ∉ sn ∧ mkNT .nConstructorName ∉ sn ∧
      mkNT .nUQConstructorName ∉ sn ∧ mkNT .nPtuple ∉ sn ∧ mkNT .nPapp ∉ sn ∧
      mkNT .nPConApp ∉ sn) :
    firstSetML cmlG sn (Symbol.nt (mkNT .nPapp) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nPbase)] := by
  obtain ⟨hPbase, hV, hCN, hUQ, hPtuple, hPapp, hPConApp⟩ := h
  exact firstSetML_nt_chain cmlG_lookup_Papp not_nullable_Papp (Or.inr rfl)
    (firstSet_nPapp []) sn rest hPapp
    (firstSetML_nPbase (insert (mkNT .nPapp) sn) []
      ⟨notMem_insert_nt (by simp) hPbase, notMem_insert_nt (by simp) hV,
        notMem_insert_nt (by simp) hCN, notMem_insert_nt (by simp) hUQ,
        notMem_insert_nt (by simp) hPtuple⟩)

/-- Original `firstSetML_nPcons` (`cmlNTPropsScript.sml:652`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSetML_nPcons"]
theorem firstSetML_nPcons (sn : Set (Sum Nonterminal Nat))
    (rest : List (Symbol Token Nonterminal))
    (h : mkNT .nPbase ∉ sn ∧ mkNT .nV ∉ sn ∧ mkNT .nConstructorName ∉ sn ∧
      mkNT .nUQConstructorName ∉ sn ∧ mkNT .nPtuple ∉ sn ∧ mkNT .nPapp ∉ sn ∧
      mkNT .nPcons ∉ sn ∧ mkNT .nPConApp ∉ sn) :
    firstSetML cmlG sn (Symbol.nt (mkNT .nPcons) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nPbase)] := by
  obtain ⟨hPbase, hV, hCN, hUQ, hPtuple, hPapp, hPcons, hPConApp⟩ := h
  exact firstSetML_nt_chain cmlG_lookup_Pcons not_nullable_Pcons (Or.inr rfl)
    (firstSet_nPcons []) sn rest hPcons
    (firstSetML_nPapp (insert (mkNT .nPcons) sn) []
      ⟨notMem_insert_nt (by simp) hPbase, notMem_insert_nt (by simp) hV,
        notMem_insert_nt (by simp) hCN, notMem_insert_nt (by simp) hUQ,
        notMem_insert_nt (by simp) hPtuple, notMem_insert_nt (by simp) hPapp,
        notMem_insert_nt (by simp) hPConApp⟩)

/-- Original `firstSetML_nPas` (`cmlNTPropsScript.sml:669`). -/
@[hol "cakeml/compiler/parsing/proofs/cmlNTPropsScript.sml" "firstSetML_nPas"]
theorem firstSetML_nPas (sn : Set (Sum Nonterminal Nat))
    (rest : List (Symbol Token Nonterminal))
    (h : mkNT .nPbase ∉ sn ∧ mkNT .nV ∉ sn ∧ mkNT .nConstructorName ∉ sn ∧
      mkNT .nUQConstructorName ∉ sn ∧ mkNT .nPtuple ∉ sn ∧ mkNT .nPapp ∉ sn ∧
      mkNT .nPcons ∉ sn ∧ mkNT .nPConApp ∉ sn ∧ mkNT .nPas ∉ sn) :
    firstSetML cmlG sn (Symbol.nt (mkNT .nPas) :: rest) =
      firstSet cmlG [Symbol.nt (mkNT .nPbase)] := by
  obtain ⟨hPbase, hV, hCN, hUQ, hPtuple, hPapp, hPcons, hPConApp, hPas⟩ := h
  exact firstSetML_nt_chain cmlG_lookup_Pas not_nullable_Pas (Or.inr rfl)
    (firstSet_nPas []) sn rest hPas
    (firstSetML_nPcons (insert (mkNT .nPas) sn) []
      ⟨notMem_insert_nt (by simp) hPbase, notMem_insert_nt (by simp) hV,
        notMem_insert_nt (by simp) hCN, notMem_insert_nt (by simp) hUQ,
        notMem_insert_nt (by simp) hPtuple, notMem_insert_nt (by simp) hPapp,
        notMem_insert_nt (by simp) hPcons, notMem_insert_nt (by simp) hPConApp⟩)

end Flapjack.CakeParser
