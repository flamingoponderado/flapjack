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
open Classical

/-- A nonterminal with a single token-headed production has that token as its
    first set. -/
private theorem firstSet_nt_single (N : Nonterminal) (t : Token)
    (rest : List (Symbol Token Nonterminal))
    (hlook : cmlG.rules.lookup (mkNT N) = some (fun r => r = Symbol.tok t :: rest)) :
    firstSet cmlG [Symbol.nt (mkNT N)] = {t} := by
  rw [firstSet_NT]
  rw [if_pos ⟨_, hlook⟩, hlook]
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
  rw [if_pos ⟨_, cmlG_lookup_LetDec⟩, cmlG_lookup_LetDec]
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
  rw [if_pos ⟨_, cmlG_lookup_Decl⟩, cmlG_lookup_Decl]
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
  rw [if_pos ⟨_, cmlG_lookup_UQTyOp⟩, cmlG_lookup_UQTyOp]
  rw [if_neg not_nullable_UQTyOp, Set.union_empty]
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
  rw [if_pos ⟨_, cmlG_lookup_TyOp⟩, cmlG_lookup_TyOp]
  rw [if_neg not_nullable_TyOp, Set.union_empty]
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

end Flapjack.CakeParser
