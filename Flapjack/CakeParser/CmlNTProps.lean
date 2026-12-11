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

/-- A non-nullable nonterminal contributes only its own first set. -/
private theorem firstSet_nt_cons_of_not_nullable {N : Nonterminal}
    (rest : List (Symbol Token Nonterminal))
    (h : ¬ nullable cmlG [Symbol.nt (mkNT N)]) :
    firstSet cmlG (Symbol.nt (mkNT N) :: rest) = firstSet cmlG [Symbol.nt (mkNT N)] := by
  rw [mkNT]
  rw [firstSet_NT (rest := rest)]
  rw [firstSet_NT (rest := [])]
  simp only [if_neg h, Set.union_empty]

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
  rw [if_pos ⟨_, cmlG_lookup_LetDecs⟩, cmlG_lookup_LetDecs]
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
    · rw [firstSet_nt_cons_of_not_nullable _ not_nullable_LetDec, firstSet_nLetDec] at ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_NIL] at ht
      simp at ht
  · intro h
    rcases h with h | h | h
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [firstSet_nt_cons_of_not_nullable _ not_nullable_LetDec, firstSet_nLetDec]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [firstSet_nt_cons_of_not_nullable _ not_nullable_LetDec, firstSet_nLetDec]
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
  rw [if_pos ⟨_, cmlG_lookup_SpecLine⟩, cmlG_lookup_SpecLine]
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
  rw [if_pos ⟨_, cmlG_lookup_SpecLineList⟩, cmlG_lookup_SpecLineList]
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
    · rw [firstSet_nt_cons_of_not_nullable _ not_nullable_SpecLine, firstSet_nSpecLine] at ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      tauto
    · rw [firstSet_NIL] at ht
      simp at ht
  · intro h
    rcases h with h | h | h | h | h
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [firstSet_nt_cons_of_not_nullable _ not_nullable_SpecLine, firstSet_nSpecLine]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [firstSet_nt_cons_of_not_nullable _ not_nullable_SpecLine, firstSet_nSpecLine]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [firstSet_nt_cons_of_not_nullable _ not_nullable_SpecLine, firstSet_nSpecLine]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · refine ⟨_, Or.inr (Or.inl rfl), ?_⟩
      rw [firstSet_TOK, Set.mem_singleton_iff]
      exact h
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [firstSet_nt_cons_of_not_nullable _ not_nullable_SpecLine, firstSet_nSpecLine]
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
  rw [if_pos ⟨_, cmlG_lookup_CompOps⟩, cmlG_lookup_CompOps]
  rw [if_neg not_nullable_CompOps, Set.union_empty]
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
  rw [if_pos ⟨_, cmlG_lookup_AddOps⟩, cmlG_lookup_AddOps]
  rw [if_neg not_nullable_AddOps, Set.union_empty]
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
  rw [if_pos ⟨_, cmlG_lookup_ListOps⟩, cmlG_lookup_ListOps]
  rw [if_neg not_nullable_ListOps, Set.union_empty]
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
  rw [if_pos ⟨_, cmlG_lookup_RelOps⟩, cmlG_lookup_RelOps]
  rw [if_neg not_nullable_RelOps, Set.union_empty]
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
  rw [if_pos ⟨_, cmlG_lookup_MultOps⟩, cmlG_lookup_MultOps]
  rw [if_neg not_nullable_MultOps, Set.union_empty]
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
  rw [if_pos ⟨_, cmlG_lookup_Eliteral⟩, cmlG_lookup_Eliteral]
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
  rw [if_pos ⟨_, cmlG_lookup_UQConstructorName⟩, cmlG_lookup_UQConstructorName]
  rw [if_neg not_nullable_UQConstructorName, Set.union_empty]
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
  rw [if_pos ⟨_, cmlG_lookup_V⟩, cmlG_lookup_V]
  rw [if_neg not_nullable_V, Set.union_empty]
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
  rw [if_pos ⟨_, cmlG_lookup_ConstructorName⟩, cmlG_lookup_ConstructorName]
  rw [if_neg not_nullable_ConstructorName, Set.union_empty]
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
  rw [if_pos ⟨_, cmlG_lookup_FQV⟩, cmlG_lookup_FQV]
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
  rw [if_pos ⟨_, cmlG_lookup_Ebase⟩, cmlG_lookup_Ebase]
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

end Flapjack.CakeParser
