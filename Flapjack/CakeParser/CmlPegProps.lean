module

public import Flapjack.CakeParser.PegLinfix

@[expose] public section

namespace Flapjack.CakeParser

open Flapjack.Misc.Location
open Flapjack.Misc.Peg
open Flapjack.Basis.Pure.MlString

private abbrev PT := Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs
private abbrev PSym := PegSym Token Nonterminal (List PT) (List HolChar)

/-- Original `NT_rank_def` (`gramPropsScript.sml:38`): the rank of a
    nonterminal, the well-founded measure of the parser soundness induction.
    HOL's `INR _`/`INL n` are `Sum.inr`/`Sum.inl`. -/
@[hol "cakeml/semantics/proofs/gramPropsScript.sml" "NT_rank_def"]
def ntRank (N : Sum Nonterminal Nat) : Nat :=
  match N with
  | .inr _ => 0
  | .inl n =>
    if n = .nElist1 then 16
    else if n = .nEseq then 16
    else if n = .nTopLevelDecs then 16
    else if n = .nElist2 then 16
    else if n = .nE then 15
    else if n = .nEhandle then 14
    else if n = .nPE then 14
    else if n = .nElogicOR then 13
    else if n = .nElogicAND then 12
    else if n = .nEtyped then 11
    else if n = .nEbefore then 10
    else if n = .nEcomp then 9
    else if n = .nErel then 8
    else if n = .nElistop then 7
    else if n = .nEadd then 6
    else if n = .nEmult then 5
    else if n = .nEapp then 4
    else if n = .nEbase then 3
    else if n = .nFQV then 2
    else if n = .nV then 1
    else if n = .nDtypeCons then 3
    else if n = .nDconstructor then 2
    else if n = .nConstructorName then 2
    else if n = .nUQConstructorName then 1
    else if n = .nTypeList2 then 8
    else if n = .nTypeList1 then 7
    else if n = .nType then 6
    else if n = .nPType then 5
    else if n = .nDType then 4
    else if n = .nTbaseList then 4
    else if n = .nPTbase then 3
    else if n = .nTbase then 3
    else if n = .nTyOp then 2
    else if n = .nTypeName then 2
    else if n = .nUQTyOp then 1
    else if n = .nNonETopLevelDecs then 4
    else if n = .nDecls then 3
    else if n = .nStructure then 1
    else if n = .nDecl then 2
    else if n = .nTypeDec then 1
    else if n = .nSpecLineList then 3
    else if n = .nSpecLine then 2
    else if n = .nPtuple then 2
    else if n = .nPbase then 3
    else if n = .nPbaseList1 then 4
    else if n = .nPapp then 4
    else if n = .nPcons then 5
    else if n = .nPas then 6
    else if n = .nPattern then 7
    else if n = .nPatternList then 8
    else if n = .nPEs then 9
    else if n = .nLetDecs then 2
    else if n = .nLetDec then 1
    else if n = .nDtypeDecl then 3
    else if n = .nAndFDecls then 3
    else if n = .nFDecl then 2
    else if n = .nTyVarList then 2
    else if n = .nTyvarN then 1
    else 0

/-! The `peg0_nX` facts below are the per-nonterminal instances of HOL's
`¬peg0 cmlPEG (pnt nX)`.  HOL generates them in `cmlPEGScript.sml` with
`save_thm(nm, …)` inside the `pegnt` fold, so the script declares no
`peg0_nX` theorem for `@[hol]` to cite; they are therefore carried as
untagged lemmas, exactly as `not_peg0_nV` and friends already are.  Their
statements and proofs follow HOL's generated argument: invert the `Peg0`
derivation at the rule table, unfold the reviewed `cmlPEG` entry for the
nonterminal and discharge each alternative with the reviewed `peg0_*` laws
and the earlier facts, which is the rewrite set HOL's `peg0_rwts @ acc`
supplies. -/

/-- The empty `choicelCml` is never `Peg0`. -/
private theorem not_peg0_choicel_nil :
    ¬ Peg0 cmlPEG (choicelCml ([] : List PSym)) := by
  rw [(peg0_choicel cmlPEG (.empty ([] : List PT)) []).1]
  exact fun h => h

/-- The recursive `choicelCml` `Peg0` equation, as a rewrite rule. -/
private theorem peg0_choicel_cons (h : PSym) (t : List PSym) :
    Peg0 cmlPEG (choicelCml (h :: t)) ↔
      Peg0 cmlPEG h ∨ PegFail cmlPEG h ∧ Peg0 cmlPEG (choicelCml t) :=
  (peg0_choicel cmlPEG h t).2

/-- A `choicelCml` over non-`Peg0` expressions is non-`Peg0`. -/
private theorem not_peg0_choicel_all : ∀ (l : List PSym),
    (∀ s, s ∈ l → ¬ Peg0 cmlPEG s) → ¬ Peg0 cmlPEG (choicelCml l)
  | [], _ => not_peg0_choicel_nil
  | h :: t, hh => by
    rw [peg0_choicel_cons]
    rintro (h1 | ⟨-, h2⟩)
    · exact hh h (by simp) h1
    · exact not_peg0_choicel_all t (fun s hs => hh s (by simp [hs])) h2

/-- A `seqlCml` whose head is non-`Peg0` is non-`Peg0`. -/
private theorem not_peg0_seqlCml_cons (h : PSym) (t : List PSym)
    (f : List PT → List PT) (hh : ¬ Peg0 cmlPEG h) :
    ¬ Peg0 cmlPEG (seqlCml (h :: t) f) := by
  simp only [seqlCml, List.foldr_cons, peg0_pegf, peg0_seq]
  exact fun h' => hh h'.1

/-- A `pegfCml` whose body is non-`Peg0` is non-`Peg0`. -/
private theorem not_peg0_pegf (s : PSym) (f : List PT → List PT)
    (hh : ¬ Peg0 cmlPEG s) : ¬ Peg0 cmlPEG (pegfCml s f) := by
  rw [peg0_pegf]
  exact hh

/-- A `tokeq` is never `Peg0`. -/
private theorem not_peg0_tokeq (t : Token) : ¬ Peg0 cmlPEG (tokeq t) :=
  (peg0_tokeq cmlPEG t).mp

/-- A token matcher is never `Peg0`. -/
private theorem not_peg0_tok (P : Token → Bool) (f : Token × Locs → List PT) :
    ¬ Peg0 cmlPEG (.tok P f) :=
  peg0_tok cmlPEG P f

/-- `nTypeDec` is never `Peg0`. -/
theorem notPeg0_nTypeDec : ¬ Peg0 cmlPEG (.nt (mkNT .nTypeDec) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    simp only [pegTypeDec] at hrule
    cases hrule with
    | seq _ _ _ h1 _ => exact not_peg0_tokeq _ h1

/-- `nTypeAbbrevDec` is never `Peg0`. -/
theorem notPeg0_nTypeAbbrevDec : ¬ Peg0 cmlPEG (.nt (mkNT .nTypeAbbrevDec) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _) hrule

/-- `nOpID` is never `Peg0`. -/
theorem notPeg0_nOpID : ¬ Peg0 cmlPEG (.nt (mkNT .nOpID) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    refine not_peg0_choicel_all _ ?_ hrule
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact not_peg0_tok _ _
    · exact not_peg0_tok _ _
    · exact not_peg0_tok _ _
    · exact not_peg0_pegf _ _ (not_peg0_tokeq _)
    · exact not_peg0_pegf _ _ (not_peg0_tokeq _)

/-- `nStructure` is never `Peg0`. -/
theorem notPeg0_nStructure : ¬ Peg0 cmlPEG (.nt (mkNT .nStructure) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _) hrule

/-- `nV` is never `Peg0`. -/
theorem notPeg0_nV : ¬ Peg0 cmlPEG (.nt (mkNT .nV) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    simp only [pegV] at hrule
    refine not_peg0_choicel_all _ ?_ hrule
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact not_peg0_tok _ _
    · exact not_peg0_pegf _ _ (peg0_tokSymP cmlPEG _).mp

/-- `nUQTyOp` is never `Peg0`. -/
theorem notPeg0_nUQTyOp : ¬ Peg0 cmlPEG (.nt (mkNT .nUQTyOp) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_pegf _ _ (not_peg0_tok _ _) hrule

/-- `nUQConstructorName` is never `Peg0`. -/
theorem notPeg0_nUQConstructorName : ¬ Peg0 cmlPEG (.nt (mkNT .nUQConstructorName) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    simp only [pegUQConstructorName] at hrule
    exact not_peg0_tok _ _ hrule

/-- `nStructName` is never `Peg0`. -/
theorem notPeg0_nStructName : ¬ Peg0 cmlPEG (.nt (mkNT .nStructName) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    simp only [pegStructName] at hrule
    exact not_peg0_tok _ _ hrule

/-- `nConstructorName` is never `Peg0`. -/
theorem notPeg0_nConstructorName : ¬ Peg0 cmlPEG (.nt (mkNT .nConstructorName) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    refine not_peg0_choicel_all _ ?_ hrule
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact not_peg0_pegf _ _ notPeg0_nUQConstructorName
    · exact not_peg0_tok _ _

/-- `nTypeName` is never `Peg0`. -/
theorem notPeg0_nTypeName : ¬ Peg0 cmlPEG (.nt (mkNT .nTypeName) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    refine not_peg0_choicel_all _ ?_ hrule
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact not_peg0_pegf _ _ notPeg0_nUQTyOp
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tok _ _)

/-- `nDtypeDecl` is never `Peg0`. -/
theorem notPeg0_nDtypeDecl : ¬ Peg0 cmlPEG (.nt (mkNT .nDtypeDecl) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_seqlCml_cons _ _ _ notPeg0_nTypeName hrule

/-- `nDecl` is never `Peg0`. -/
theorem notPeg0_nDecl : ¬ Peg0 cmlPEG (.nt (mkNT .nDecl) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    refine not_peg0_choicel_all _ ?_ hrule
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)
    · exact not_peg0_seqlCml_cons _ _ _ notPeg0_nTypeDec
    · exact not_peg0_seqlCml_cons _ _ _ notPeg0_nTypeAbbrevDec
    · exact not_peg0_seqlCml_cons _ _ _ notPeg0_nStructure

/-- `nTyvarN` is never `Peg0`. -/
theorem notPeg0_nTyvarN : ¬ Peg0 cmlPEG (.nt (mkNT .nTyvarN) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_pegf _ _ (not_peg0_tok _ _) hrule

/-- `nTyOp` is never `Peg0`. -/
theorem notPeg0_nTyOp : ¬ Peg0 cmlPEG (.nt (mkNT .nTyOp) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    refine not_peg0_pegf _ _ ?_ hrule
    refine not_peg0_choicel_all _ ?_
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact notPeg0_nUQTyOp
    · exact not_peg0_tok _ _

/-- `nTbase` is never `Peg0`. -/
theorem notPeg0_nTbase : ¬ Peg0 cmlPEG (.nt (mkNT .nTbase) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    refine not_peg0_choicel_all _ ?_ hrule
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)
    · exact not_peg0_tok _ _
    · exact not_peg0_pegf _ _ notPeg0_nTyOp

/-- `nPTbase` is never `Peg0`. -/
theorem notPeg0_nPTbase : ¬ Peg0 cmlPEG (.nt (mkNT .nPTbase) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    refine not_peg0_choicel_all _ ?_ hrule
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)
    · exact not_peg0_tok _ _
    · exact not_peg0_pegf _ _ notPeg0_nTyOp

/-- `nDType` is never `Peg0`. -/
theorem notPeg0_nDType : ¬ Peg0 cmlPEG (.nt (mkNT .nDType) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_seqlCml_cons _ _ _ notPeg0_nTbase hrule

/-- `nPType` is never `Peg0`. -/
theorem notPeg0_nPType : ¬ Peg0 cmlPEG (.nt (mkNT .nPType) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_seqlCml_cons _ _ _ notPeg0_nDType hrule

/-- `nType` is never `Peg0`. -/
theorem notPeg0_nType : ¬ Peg0 cmlPEG (.nt (mkNT .nType) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_seqlCml_cons _ _ _ notPeg0_nPType hrule

/-- `nTypeList1` is never `Peg0`. -/
theorem notPeg0_nTypeList1 : ¬ Peg0 cmlPEG (.nt (mkNT .nTypeList1) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_seqlCml_cons _ _ _ notPeg0_nType hrule

/-- `nTypeList2` is never `Peg0`. -/
theorem notPeg0_nTypeList2 : ¬ Peg0 cmlPEG (.nt (mkNT .nTypeList2) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_seqlCml_cons _ _ _ notPeg0_nType hrule

/-- `nRelOps` is never `Peg0`. -/
theorem notPeg0_nRelOps : ¬ Peg0 cmlPEG (.nt (mkNT .nRelOps) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    refine not_peg0_pegf _ _ ?_ hrule
    refine not_peg0_choicel_all _ ?_
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact not_peg0_tokeq _
    · exact (peg0_tokSymP cmlPEG _).mp

/-- `nPtuple` is never `Peg0`. -/
theorem notPeg0_nPtuple : ¬ Peg0 cmlPEG (.nt (mkNT .nPtuple) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    refine not_peg0_choicel_all _ ?_ hrule
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)

/-- A `seqlCml` containing a non-`Peg0` element is non-`Peg0`. -/
private theorem not_peg0_foldr : ∀ (l : List PSym),
    (∃ s ∈ l, ¬ Peg0 cmlPEG s) →
    ¬ Peg0 cmlPEG (l.foldr (fun p acc => .seq p acc (· ++ ·)) (.empty ([] : List PT)))
  | [], h => by
    obtain ⟨s, hs, _⟩ := h
    simp at hs
  | hd :: tl, h => by
    simp only [List.foldr_cons, peg0_seq]
    rintro ⟨h1, h2⟩
    obtain ⟨s, hs, hns⟩ := h
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact hns h1
    · exact not_peg0_foldr tl ⟨s, hs', hns⟩ h2

/-- A `seqlCml` containing a non-`Peg0` element is non-`Peg0`. -/
private theorem not_peg0_seqlCml_mem (l : List PSym) (f : List PT → List PT)
    (h : ∃ s ∈ l, ¬ Peg0 cmlPEG s) : ¬ Peg0 cmlPEG (seqlCml l f) := by
  simp only [seqlCml, peg0_pegf]
  exact not_peg0_foldr l h

/-- `nPbase` is never `Peg0`. -/
theorem notPeg0_nPbase : ¬ Peg0 cmlPEG (.nt (mkNT .nPbase) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    refine not_peg0_pegf _ _ ?_ hrule
    refine not_peg0_choicel_all _ ?_
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact notPeg0_nV
    · exact notPeg0_nConstructorName
    · exact not_peg0_tok _ _
    · exact not_peg0_tok _ _
    · exact not_peg0_tok _ _
    · exact notPeg0_nPtuple
    · exact not_peg0_tokeq _
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)

/-- `nPapp` is never `Peg0`. -/
theorem notPeg0_nPapp : ¬ Peg0 cmlPEG (.nt (mkNT .nPapp) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    refine not_peg0_choicel_all _ ?_ hrule
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact not_peg0_seqlCml_cons _ _ _ notPeg0_nConstructorName
    · exact not_peg0_pegf _ _ notPeg0_nPbase

/-- `nPcons` is never `Peg0`. -/
theorem notPeg0_nPcons : ¬ Peg0 cmlPEG (.nt (mkNT .nPcons) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_seqlCml_cons _ _ _ notPeg0_nPapp hrule

/-- `nPas` is never `Peg0`. -/
theorem notPeg0_nPas : ¬ Peg0 cmlPEG (.nt (mkNT .nPas) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_seqlCml_mem _ _ ⟨pnt .nPcons, by simp, notPeg0_nPcons⟩ hrule

/-- `nPattern` is never `Peg0`. -/
theorem notPeg0_nPattern : ¬ Peg0 cmlPEG (.nt (mkNT .nPattern) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_seqlCml_cons _ _ _ notPeg0_nPas hrule

/-- `nPatternList` is never `Peg0`. -/
theorem notPeg0_nPatternList : ¬ Peg0 cmlPEG (.nt (mkNT .nPatternList) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_seqlCml_cons _ _ _ notPeg0_nPattern hrule

/-- `nPbaseList1` is never `Peg0`. -/
theorem notPeg0_nPbaseList1 : ¬ Peg0 cmlPEG (.nt (mkNT .nPbaseList1) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_seqlCml_cons _ _ _ notPeg0_nPbase hrule

/-- `nLetDec` is never `Peg0`. -/
theorem notPeg0_nLetDec : ¬ Peg0 cmlPEG (.nt (mkNT .nLetDec) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    refine not_peg0_choicel_all _ ?_ hrule
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)

/-- `nMultOps` is never `Peg0`. -/
theorem notPeg0_nMultOps : ¬ Peg0 cmlPEG (.nt (mkNT .nMultOps) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    refine not_peg0_pegf _ _ ?_ hrule
    refine not_peg0_choicel_all _ ?_
    intro s hs
    simp only [List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact (peg0_tokSymP cmlPEG _).mp
    · simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
      obtain ⟨a, -, rfl⟩ := hs
      exact not_peg0_tokeq _

/-- `nListOps` is never `Peg0`. -/
theorem notPeg0_nListOps : ¬ Peg0 cmlPEG (.nt (mkNT .nListOps) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_pegf _ _ (peg0_tokSymP cmlPEG _).mp hrule

/-- `nFQV` is never `Peg0`. -/
theorem notPeg0_nFQV : ¬ Peg0 cmlPEG (.nt (mkNT .nFQV) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    refine not_peg0_choicel_all _ ?_ hrule
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact not_peg0_pegf _ _ notPeg0_nV
    · exact not_peg0_tok _ _

/-- `nAddOps` is never `Peg0`. -/
theorem notPeg0_nAddOps : ¬ Peg0 cmlPEG (.nt (mkNT .nAddOps) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_pegf _ _ (peg0_tokSymP cmlPEG _).mp hrule

/-- A `pegLinfix` whose repetition symbol is non-`Peg0` is non-`Peg0`. -/
private theorem not_peg0_pegLinfix (tgtnt : Sum Nonterminal Nat) (sym opsym : PSym)
    (h : ¬ Peg0 cmlPEG sym) : ¬ Peg0 cmlPEG (pegLinfix tgtnt sym opsym) := by
  intro h0
  simp only [pegLinfix] at h0
  cases h0 with
  | seq _ _ _ h1 _ => exact h h1

/-- `nCompOps` is never `Peg0`. -/
theorem notPeg0_nCompOps : ¬ Peg0 cmlPEG (.nt (mkNT .nCompOps) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    refine not_peg0_pegf _ _ ?_ hrule
    refine not_peg0_choicel_all _ ?_
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact not_peg0_tokeq _
    · exact not_peg0_tokeq _

/-- `nEliteral` is never `Peg0`. -/
theorem notPeg0_nEliteral : ¬ Peg0 cmlPEG (.nt (mkNT .nEliteral) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    refine not_peg0_choicel_all _ ?_ hrule
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact not_peg0_tok _ _
    · exact not_peg0_tok _ _
    · exact not_peg0_tok _ _
    · exact not_peg0_tok _ _
    · exact not_peg0_tok _ _

/-- `nEbase` is never `Peg0`. -/
theorem notPeg0_nEbase : ¬ Peg0 cmlPEG (.nt (mkNT .nEbase) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    refine not_peg0_choicel_all _ ?_ hrule
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_peg0_pegf _ _ notPeg0_nEliteral
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)
    · exact not_peg0_pegf _ _ notPeg0_nFQV
    · exact not_peg0_pegf _ _ notPeg0_nConstructorName
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)

/-- `nEapp` is never `Peg0`. -/
theorem notPeg0_nEapp : ¬ Peg0 cmlPEG (.nt (mkNT .nEapp) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_seqlCml_cons _ _ _ notPeg0_nEbase hrule

/-- `nEmult` is never `Peg0`. -/
theorem notPeg0_nEmult : ¬ Peg0 cmlPEG (.nt (mkNT .nEmult) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_pegLinfix _ _ _ notPeg0_nEapp hrule

/-- `nEadd` is never `Peg0`. -/
theorem notPeg0_nEadd : ¬ Peg0 cmlPEG (.nt (mkNT .nEadd) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_pegLinfix _ _ _ notPeg0_nEmult hrule

/-- `nElistop` is never `Peg0`. -/
theorem notPeg0_nElistop : ¬ Peg0 cmlPEG (.nt (mkNT .nElistop) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_seqlCml_cons _ _ _ notPeg0_nEadd hrule

/-- `nErel` is never `Peg0`. -/
theorem notPeg0_nErel : ¬ Peg0 cmlPEG (.nt (mkNT .nErel) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_pegLinfix _ _ _ notPeg0_nElistop hrule

/-- `nEcomp` is never `Peg0`. -/
theorem notPeg0_nEcomp : ¬ Peg0 cmlPEG (.nt (mkNT .nEcomp) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_pegLinfix _ _ _ notPeg0_nErel hrule

/-- `nEbefore` is never `Peg0`. -/
theorem notPeg0_nEbefore : ¬ Peg0 cmlPEG (.nt (mkNT .nEbefore) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_pegLinfix _ _ _ notPeg0_nEcomp hrule

/-- `nEtyped` is never `Peg0`. -/
theorem notPeg0_nEtyped : ¬ Peg0 cmlPEG (.nt (mkNT .nEtyped) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_seqlCml_cons _ _ _ notPeg0_nEbefore hrule

/-- `nElogicAND` is never `Peg0`. -/
theorem notPeg0_nElogicAND : ¬ Peg0 cmlPEG (.nt (mkNT .nElogicAND) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_pegLinfix _ _ _ notPeg0_nEtyped hrule

/-- `nElogicOR` is never `Peg0`. -/
theorem notPeg0_nElogicOR : ¬ Peg0 cmlPEG (.nt (mkNT .nElogicOR) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_pegLinfix _ _ _ notPeg0_nElogicAND hrule

/-- `nEhandle` is never `Peg0`. -/
theorem notPeg0_nEhandle : ¬ Peg0 cmlPEG (.nt (mkNT .nEhandle) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_seqlCml_cons _ _ _ notPeg0_nElogicOR hrule

/-- `nE` is never `Peg0`. -/
theorem notPeg0_nE : ¬ Peg0 cmlPEG (.nt (mkNT .nE) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    refine not_peg0_choicel_all _ ?_ hrule
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)
    · exact not_peg0_pegf _ _ notPeg0_nEhandle
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)

/-- `nPE` is never `Peg0`. -/
theorem notPeg0_nPE : ¬ Peg0 cmlPEG (.nt (mkNT .nPE) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    refine not_peg0_choicel_all _ ?_ hrule
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)
    · exact not_peg0_seqlCml_cons _ _ _ notPeg0_nElogicOR

/-- `nPEs` is never `Peg0`. -/
theorem notPeg0_nPEs : ¬ Peg0 cmlPEG (.nt (mkNT .nPEs) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_seqlCml_cons _ _ _ notPeg0_nPattern hrule

/-- `nElist1` is never `Peg0`. -/
theorem notPeg0_nElist1 : ¬ Peg0 cmlPEG (.nt (mkNT .nElist1) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_seqlCml_cons _ _ _ notPeg0_nE hrule

/-- `nSpecLine` is never `Peg0`. -/
theorem notPeg0_nSpecLine : ¬ Peg0 cmlPEG (.nt (mkNT .nSpecLine) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    refine not_peg0_choicel_all _ ?_ hrule
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)
    · exact not_peg0_seqlCml_cons _ _ _ (not_peg0_tokeq _)
    · exact not_peg0_pegf _ _ notPeg0_nTypeDec

/-- `nDconstructor` is never `Peg0`. -/
theorem notPeg0_nDconstructor : ¬ Peg0 cmlPEG (.nt (mkNT .nDconstructor) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_seqlCml_cons _ _ _ notPeg0_nUQConstructorName hrule

/-- `nFDecl` is never `Peg0`. -/
theorem notPeg0_nFDecl : ¬ Peg0 cmlPEG (.nt (mkNT .nFDecl) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    exact not_peg0_seqlCml_cons _ _ _ notPeg0_nV hrule

end Flapjack.CakeParser
