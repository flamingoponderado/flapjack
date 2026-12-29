module

public import Flapjack.CakeParser.CmlPegProps
public import Flapjack.CakeParser.PegExecCorrect
public import Flapjack.Misc.PegLaws

@[expose] public section

/-! `cakeml/compiler/parsing/cmlPEGScript.sml:785` (`PEG_wellformed`) and
`cakeml/compiler/parsing/proofs/pegCompleteScript.sml:201` (`cmlPEG_total`):
the CakeML grammar is well formed, so every reachable expression has a parse
result at every input.

HOL proves `PEG_wellformed` by simplifying `wfG cmlPEG` against
`cml_wfpeg_thm` (one `wfpeg cmlPEG (pnt n)` fact per nonterminal, built by the
`wfnt` fold in `topo_nts` order), the `wfpeg_cases` constructor laws and the
`npeg0_rwts`/`peg0_rwts` tables.  This port keeps the same shape: one
`wfPeg_nX` fact per nonterminal in HOL's topological order, then the `AllWf`
closure lemma below, which turns `wfG`'s membership condition over `Gexprs`
into a structural recursion over each rule's sub-expressions.

`AllWf G e` says every expression in `subexprs e` is `WfPeg`.  It is a proof
device only: HOL's `simp` proves `WfPeg` for each member of the computed
`Gexprs` set directly, and `AllWf` is the Lean rendering of that same
membership enumeration, one constructor equation per `PegSym` constructor.

Q27 disclosure: HOL proves `PEG_wellformed` in one `simp` over the generated
`cml_wfpeg_thm` table (about 235 lines of script, including `FDOM_cmlPEG` and
the `pegnt`/`wfnt` folds).  This port states the 69 `wfPeg_nX` facts explicitly
and discharges the rule enumeration by a 69-case `rcases`, which is about 2.9x
the HOL script; the statements and carriers are unchanged.
-/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

private abbrev PT := Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs
private abbrev PSym := PegSym Token Nonterminal (List PT) MlString

set_option maxHeartbeats 4000000

/-! ## The sub-expression closure predicate -/

/-- `AllWf G e`: every expression in `subexprs e`, `e` included, is `WfPeg`. -/
def AllWf {α β γ ε : Type} (G : Peg α β γ ε) (e : PegSym α β γ ε) : Prop :=
  ∀ e' ∈ subexprs e, WfPeg G e'

theorem allWf_empty {α β γ ε : Type} (G : Peg α β γ ε) (c : γ) :
    AllWf G (.empty c) := by
  intro e he
  simp only [subexprs, Set.mem_singleton_iff] at he
  subst he
  exact .empty c

theorem allWf_tok {α β γ ε : Type} (G : Peg α β γ ε) (P : α → Bool)
    (f : α × Locs → γ) : AllWf G (.tok P f) := by
  intro e he
  simp only [subexprs, Set.mem_singleton_iff] at he
  subst he
  exact .tok P f

theorem allWf_any {α β γ ε : Type} (G : Peg α β γ ε) (f : α × Locs → γ) :
    AllWf G (.any f) := by
  intro e he
  simp only [subexprs, Set.mem_singleton_iff] at he
  subst he
  exact .any f

theorem allWf_error {α β γ ε : Type} (G : Peg α β γ ε) (x : ε) :
    AllWf G (.error x) := by
  intro e he
  simp only [subexprs, Set.mem_singleton_iff] at he
  subst he
  exact .error x

theorem allWf_not_iff {α β γ ε : Type} (G : Peg α β γ ε) (e : PegSym α β γ ε) (c : γ) :
    AllWf G (.not e c) ↔ WfPeg G (.not e c) ∧ AllWf G e := by
  unfold AllWf
  rw [subexprs]
  simp only [Set.mem_insert_iff]
  constructor
  · intro h
    exact ⟨h _ (Or.inl rfl), fun e' he' => h e' (Or.inr he')⟩
  · rintro ⟨h1, h2⟩ e' he'
    rcases he' with rfl | he'
    · exact h1
    · exact h2 e' he'

theorem allWf_seq_iff {α β γ ε : Type} (G : Peg α β γ ε) (e1 e2 : PegSym α β γ ε)
    (f : γ → γ → γ) :
    AllWf G (.seq e1 e2 f) ↔ WfPeg G (.seq e1 e2 f) ∧ AllWf G e1 ∧ AllWf G e2 := by
  unfold AllWf
  rw [subexprs]
  simp only [Set.mem_insert_iff, Set.mem_union]
  constructor
  · intro h
    exact ⟨h _ (Or.inl rfl), (fun e' he' => h e' (Or.inr (Or.inl he'))),
      (fun e' he' => h e' (Or.inr (Or.inr he')))⟩
  · rintro ⟨h1, h2, h3⟩ e' he'
    rcases he' with rfl | he' | he'
    · exact h1
    · exact h2 e' he'
    · exact h3 e' he'

theorem allWf_choice_iff {α β γ ε : Type} (G : Peg α β γ ε) (e1 e2 : PegSym α β γ ε)
    (f : Sum γ γ → γ) :
    AllWf G (.choice e1 e2 f) ↔ WfPeg G (.choice e1 e2 f) ∧ AllWf G e1 ∧ AllWf G e2 := by
  unfold AllWf
  rw [subexprs]
  simp only [Set.mem_insert_iff, Set.mem_union]
  constructor
  · intro h
    exact ⟨h _ (Or.inl rfl), (fun e' he' => h e' (Or.inr (Or.inl he'))),
      (fun e' he' => h e' (Or.inr (Or.inr he')))⟩
  · rintro ⟨h1, h2, h3⟩ e' he'
    rcases he' with rfl | he' | he'
    · exact h1
    · exact h2 e' he'
    · exact h3 e' he'

theorem allWf_rpt_iff {α β γ ε : Type} (G : Peg α β γ ε) (e : PegSym α β γ ε)
    (f : List γ → γ) :
    AllWf G (.rpt e f) ↔ WfPeg G (.rpt e f) ∧ AllWf G e := by
  unfold AllWf
  rw [subexprs]
  simp only [Set.mem_insert_iff]
  constructor
  · intro h
    exact ⟨h _ (Or.inl rfl), fun e' he' => h e' (Or.inr he')⟩
  · rintro ⟨h1, h2⟩ e' he'
    rcases he' with rfl | he'
    · exact h1
    · exact h2 e' he'

theorem allWf_nt_iff {α β γ ε : Type} (G : Peg α β γ ε) (n : Sum β Nat) (f : γ → γ) :
    AllWf G (.nt n f) ↔ WfPeg G (.nt n f) := by
  unfold AllWf
  rw [subexprs]
  simp only [Set.mem_singleton_iff]
  constructor
  · intro h
    exact h _ rfl
  · intro h e' he'
    subst he'
    exact h

/-! ## The `WfPeg` constructor laws (HOL's `wfpeg_cases`) -/

theorem wfPeg_nt_iff {α β γ ε : Type} (G : Peg α β γ ε) (n : Sum β Nat) (f : γ → γ) :
    WfPeg G (.nt n f) ↔ ∃ rule, G.rules.lookup n = some rule ∧ WfPeg G rule := by
  constructor
  · intro h
    cases h with
    | nt _ _ _ hlook hwf => exact ⟨_, hlook, hwf⟩
  · rintro ⟨rule, hlook, hwf⟩
    exact .nt n f rule hlook hwf

theorem wfPeg_seq_iff {α β γ ε : Type} (G : Peg α β γ ε) (e1 e2 : PegSym α β γ ε)
    (f : γ → γ → γ) :
    WfPeg G (.seq e1 e2 f) ↔ WfPeg G e1 ∧ (Peg0 G e1 → WfPeg G e2) := by
  constructor
  · intro h
    cases h with
    | seq _ _ _ h1 h2 => exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact .seq e1 e2 f h1 h2

theorem wfPeg_choice_iff {α β γ ε : Type} (G : Peg α β γ ε) (e1 e2 : PegSym α β γ ε)
    (f : Sum γ γ → γ) :
    WfPeg G (.choice e1 e2 f) ↔ WfPeg G e1 ∧ WfPeg G e2 := by
  constructor
  · intro h
    cases h with
    | choice _ _ _ h1 h2 => exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact .choice e1 e2 f h1 h2

theorem wfPeg_not_iff {α β γ ε : Type} (G : Peg α β γ ε) (e : PegSym α β γ ε) (c : γ) :
    WfPeg G (.not e c) ↔ WfPeg G e := by
  constructor
  · intro h
    cases h with
    | not _ _ h1 => exact h1
  · intro h
    exact .not e c h

theorem wfPeg_rpt_iff {α β γ ε : Type} (G : Peg α β γ ε) (e : PegSym α β γ ε)
    (f : List γ → γ) :
    WfPeg G (.rpt e f) ↔ WfPeg G e ∧ ¬ Peg0 G e := by
  constructor
  · intro h
    cases h with
    | rpt _ _ h1 h2 => exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact .rpt e f h1 h2

theorem wfPeg_empty_iff {α β γ ε : Type} (G : Peg α β γ ε) (c : γ) :
    WfPeg G (.empty c) ↔ True := by
  constructor
  · intro _
    trivial
  · intro _
    exact .empty c

theorem wfPeg_tok_iff {α β γ ε : Type} (G : Peg α β γ ε) (P : α → Bool)
    (f : α × Locs → γ) : WfPeg G (.tok P f) ↔ True := by
  constructor
  · intro _
    trivial
  · intro _
    exact .tok P f

theorem wfPeg_any_iff {α β γ ε : Type} (G : Peg α β γ ε) (f : α × Locs → γ) :
    WfPeg G (.any f) ↔ True := by
  constructor
  · intro _
    trivial
  · intro _
    exact .any f

theorem wfPeg_error_iff {α β γ ε : Type} (G : Peg α β γ ε) (e : ε) :
    WfPeg G (.error e) ↔ True := by
  constructor
  · intro _
    trivial
  · intro _
    exact .error e

/-! ## The rewrite set shared by every well-formedness step -/

set_option linter.unusedSimpArgs false

attribute [local simp] allWf_empty allWf_tok allWf_any allWf_error allWf_not_iff
  allWf_seq_iff allWf_choice_iff allWf_rpt_iff allWf_nt_iff
  wfPeg_seq_iff wfPeg_choice_iff wfPeg_not_iff wfPeg_rpt_iff wfPeg_empty_iff
  wfPeg_tok_iff wfPeg_any_iff wfPeg_error_iff
  peg0_seq peg0_choice peg0_not peg0_choicel peg0_pegf peg0_seql peg0_tokeq
  peg0_tokSymP peg0_tok peg0_empty pegFail_empty
  choicelCml seqlCml pegfCml tryCml pegLinfix tokeq tokSymP pnt pegV pegLongV
  pegTypeDec pegUQConstructorName pegStructName pegEbaseParen

attribute [local simp]
  notPeg0_nAddOps notPeg0_nCompOps notPeg0_nConstructorName notPeg0_nDType
  notPeg0_nDconstructor notPeg0_nDecl notPeg0_nDtypeDecl notPeg0_nE
  notPeg0_nEadd notPeg0_nEapp notPeg0_nEbase notPeg0_nEbefore
  notPeg0_nEcomp notPeg0_nEhandle notPeg0_nElist1 notPeg0_nElistop
  notPeg0_nEliteral notPeg0_nElogicAND notPeg0_nElogicOR notPeg0_nEmult
  notPeg0_nErel notPeg0_nEtyped notPeg0_nFDecl notPeg0_nFQV
  notPeg0_nLetDec notPeg0_nListOps notPeg0_nMultOps notPeg0_nOpID
  notPeg0_nPE notPeg0_nPEs notPeg0_nPTbase notPeg0_nPType
  notPeg0_nPapp notPeg0_nPas notPeg0_nPattern notPeg0_nPatternList
  notPeg0_nPbase notPeg0_nPbaseList1 notPeg0_nPcons notPeg0_nPtuple
  notPeg0_nRelOps notPeg0_nSpecLine notPeg0_nStructName notPeg0_nStructure
  notPeg0_nTbase notPeg0_nTyOp notPeg0_nType notPeg0_nTypeAbbrevDec
  notPeg0_nTypeDec notPeg0_nTypeList1 notPeg0_nTypeList2 notPeg0_nTypeName
  notPeg0_nTyvarN notPeg0_nUQConstructorName notPeg0_nUQTyOp notPeg0_nV

/-! ## One `WfPeg` fact per nonterminal (HOL's `cml_wfpeg_thm`)

The facts are proved in HOL's `topo_nts` order, so every rule only needs
the facts of the nonterminals below it; the `Peg0` guards cut the
grammar's cycles exactly as they do in HOL's `wfnt` fold. -/

/-- Proof step for one nonterminal fact: invert the `nt` constructor, read
the rule out of `cmlPEG`'s table (HOL's `cmlpeg_rules_applied`), and
discharge the rule's structure against the constructor laws and the
earlier facts, which is the rewrite set HOL's `wfpeg_rwts @ npeg0_rwts @
peg0_rwts @ acc` supplies. -/
macro "wfPegStep " n:ident : tactic => `(tactic|
  (rw [wfPeg_nt_iff]
   generalize hlook : cmlPEG.rules.lookup (mkNT .$n) = l
   simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
     FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT] at hlook
   simp at hlook
   subst l
   simp))

/-- `nV` is well formed. -/
theorem wfPeg_nV : WfPeg cmlPEG (.nt (mkNT .nV) id) := by
  wfPegStep nV
attribute [local simp] wfPeg_nV

/-- `nTyvarN` is well formed. -/
theorem wfPeg_nTyvarN : WfPeg cmlPEG (.nt (mkNT .nTyvarN) id) := by
  wfPegStep nTyvarN
attribute [local simp] wfPeg_nTyvarN

/-- `nTypeDec` is well formed. -/
theorem wfPeg_nTypeDec : WfPeg cmlPEG (.nt (mkNT .nTypeDec) id) := by
  wfPegStep nTypeDec
attribute [local simp] wfPeg_nTypeDec

/-- `nTypeAbbrevDec` is well formed. -/
theorem wfPeg_nTypeAbbrevDec : WfPeg cmlPEG (.nt (mkNT .nTypeAbbrevDec) id) := by
  wfPegStep nTypeAbbrevDec
attribute [local simp] wfPeg_nTypeAbbrevDec

/-- `nSpecLine` is well formed. -/
theorem wfPeg_nSpecLine : WfPeg cmlPEG (.nt (mkNT .nSpecLine) id) := by
  wfPegStep nSpecLine
attribute [local simp] wfPeg_nSpecLine

/-- `nSpecLineList` is well formed. -/
theorem wfPeg_nSpecLineList : WfPeg cmlPEG (.nt (mkNT .nSpecLineList) id) := by
  wfPegStep nSpecLineList
attribute [local simp] wfPeg_nSpecLineList

/-- `nSignatureValue` is well formed. -/
theorem wfPeg_nSignatureValue : WfPeg cmlPEG (.nt (mkNT .nSignatureValue) id) := by
  wfPegStep nSignatureValue
attribute [local simp] wfPeg_nSignatureValue

/-- `nStructure` is well formed. -/
theorem wfPeg_nStructure : WfPeg cmlPEG (.nt (mkNT .nStructure) id) := by
  wfPegStep nStructure
attribute [local simp] wfPeg_nStructure

/-- `nDecl` is well formed. -/
theorem wfPeg_nDecl : WfPeg cmlPEG (.nt (mkNT .nDecl) id) := by
  wfPegStep nDecl
attribute [local simp] wfPeg_nDecl

/-- `nUQTyOp` is well formed. -/
theorem wfPeg_nUQTyOp : WfPeg cmlPEG (.nt (mkNT .nUQTyOp) id) := by
  wfPegStep nUQTyOp
attribute [local simp] wfPeg_nUQTyOp

/-- `nUQConstructorName` is well formed. -/
theorem wfPeg_nUQConstructorName : WfPeg cmlPEG (.nt (mkNT .nUQConstructorName) id) := by
  wfPegStep nUQConstructorName
attribute [local simp] wfPeg_nUQConstructorName

/-- `nStructName` is well formed. -/
theorem wfPeg_nStructName : WfPeg cmlPEG (.nt (mkNT .nStructName) id) := by
  wfPegStep nStructName
attribute [local simp] wfPeg_nStructName

/-- `nConstructorName` is well formed. -/
theorem wfPeg_nConstructorName : WfPeg cmlPEG (.nt (mkNT .nConstructorName) id) := by
  wfPegStep nConstructorName
attribute [local simp] wfPeg_nConstructorName

/-- `nTyVarList` is well formed. -/
theorem wfPeg_nTyVarList : WfPeg cmlPEG (.nt (mkNT .nTyVarList) id) := by
  wfPegStep nTyVarList
attribute [local simp] wfPeg_nTyVarList

/-- `nTypeName` is well formed. -/
theorem wfPeg_nTypeName : WfPeg cmlPEG (.nt (mkNT .nTypeName) id) := by
  wfPegStep nTypeName
attribute [local simp] wfPeg_nTypeName

/-- `nTyOp` is well formed. -/
theorem wfPeg_nTyOp : WfPeg cmlPEG (.nt (mkNT .nTyOp) id) := by
  wfPegStep nTyOp
attribute [local simp] wfPeg_nTyOp

/-- `nTbase` is well formed. -/
theorem wfPeg_nTbase : WfPeg cmlPEG (.nt (mkNT .nTbase) id) := by
  wfPegStep nTbase
attribute [local simp] wfPeg_nTbase

/-- `nPTbase` is well formed. -/
theorem wfPeg_nPTbase : WfPeg cmlPEG (.nt (mkNT .nPTbase) id) := by
  wfPegStep nPTbase
attribute [local simp] wfPeg_nPTbase

/-- `nTbaseList` is well formed. -/
theorem wfPeg_nTbaseList : WfPeg cmlPEG (.nt (mkNT .nTbaseList) id) := by
  wfPegStep nTbaseList
attribute [local simp] wfPeg_nTbaseList

/-- `nDType` is well formed. -/
theorem wfPeg_nDType : WfPeg cmlPEG (.nt (mkNT .nDType) id) := by
  wfPegStep nDType
attribute [local simp] wfPeg_nDType

/-- `nPType` is well formed. -/
theorem wfPeg_nPType : WfPeg cmlPEG (.nt (mkNT .nPType) id) := by
  wfPegStep nPType
attribute [local simp] wfPeg_nPType

/-- `nListOps` is well formed. -/
theorem wfPeg_nListOps : WfPeg cmlPEG (.nt (mkNT .nListOps) id) := by
  wfPegStep nListOps
attribute [local simp] wfPeg_nListOps

/-- `nRelOps` is well formed. -/
theorem wfPeg_nRelOps : WfPeg cmlPEG (.nt (mkNT .nRelOps) id) := by
  wfPegStep nRelOps
attribute [local simp] wfPeg_nRelOps

/-- `nPtuple` is well formed. -/
theorem wfPeg_nPtuple : WfPeg cmlPEG (.nt (mkNT .nPtuple) id) := by
  wfPegStep nPtuple
attribute [local simp] wfPeg_nPtuple

/-- `nPbase` is well formed. -/
theorem wfPeg_nPbase : WfPeg cmlPEG (.nt (mkNT .nPbase) id) := by
  wfPegStep nPbase
attribute [local simp] wfPeg_nPbase

/-- `nPapp` is well formed. -/
theorem wfPeg_nPapp : WfPeg cmlPEG (.nt (mkNT .nPapp) id) := by
  wfPegStep nPapp
attribute [local simp] wfPeg_nPapp

/-- `nPcons` is well formed. -/
theorem wfPeg_nPcons : WfPeg cmlPEG (.nt (mkNT .nPcons) id) := by
  wfPegStep nPcons
attribute [local simp] wfPeg_nPcons

/-- `nPas` is well formed. -/
theorem wfPeg_nPas : WfPeg cmlPEG (.nt (mkNT .nPas) id) := by
  wfPegStep nPas
attribute [local simp] wfPeg_nPas

/-- `nPattern` is well formed. -/
theorem wfPeg_nPattern : WfPeg cmlPEG (.nt (mkNT .nPattern) id) := by
  wfPegStep nPattern
attribute [local simp] wfPeg_nPattern

/-- `nPatternList` is well formed. -/
theorem wfPeg_nPatternList : WfPeg cmlPEG (.nt (mkNT .nPatternList) id) := by
  wfPegStep nPatternList
attribute [local simp] wfPeg_nPatternList

/-- `nPbaseList1` is well formed. -/
theorem wfPeg_nPbaseList1 : WfPeg cmlPEG (.nt (mkNT .nPbaseList1) id) := by
  wfPegStep nPbaseList1
attribute [local simp] wfPeg_nPbaseList1

/-- `nPEs` is well formed. -/
theorem wfPeg_nPEs : WfPeg cmlPEG (.nt (mkNT .nPEs) id) := by
  wfPegStep nPEs
attribute [local simp] wfPeg_nPEs

/-- `nMultOps` is well formed. -/
theorem wfPeg_nMultOps : WfPeg cmlPEG (.nt (mkNT .nMultOps) id) := by
  wfPegStep nMultOps
attribute [local simp] wfPeg_nMultOps

/-- `nLetDec` is well formed. -/
theorem wfPeg_nLetDec : WfPeg cmlPEG (.nt (mkNT .nLetDec) id) := by
  wfPegStep nLetDec
attribute [local simp] wfPeg_nLetDec

/-- `nLetDecs` is well formed. -/
theorem wfPeg_nLetDecs : WfPeg cmlPEG (.nt (mkNT .nLetDecs) id) := by
  wfPegStep nLetDecs
attribute [local simp] wfPeg_nLetDecs

/-- `nFQV` is well formed. -/
theorem wfPeg_nFQV : WfPeg cmlPEG (.nt (mkNT .nFQV) id) := by
  wfPegStep nFQV
attribute [local simp] wfPeg_nFQV

/-- `nFDecl` is well formed. -/
theorem wfPeg_nFDecl : WfPeg cmlPEG (.nt (mkNT .nFDecl) id) := by
  wfPegStep nFDecl
attribute [local simp] wfPeg_nFDecl

/-- `nAddOps` is well formed. -/
theorem wfPeg_nAddOps : WfPeg cmlPEG (.nt (mkNT .nAddOps) id) := by
  wfPegStep nAddOps
attribute [local simp] wfPeg_nAddOps

/-- `nCompOps` is well formed. -/
theorem wfPeg_nCompOps : WfPeg cmlPEG (.nt (mkNT .nCompOps) id) := by
  wfPegStep nCompOps
attribute [local simp] wfPeg_nCompOps

/-- `nOpID` is well formed. -/
theorem wfPeg_nOpID : WfPeg cmlPEG (.nt (mkNT .nOpID) id) := by
  wfPegStep nOpID
attribute [local simp] wfPeg_nOpID

/-- `nEliteral` is well formed. -/
theorem wfPeg_nEliteral : WfPeg cmlPEG (.nt (mkNT .nEliteral) id) := by
  wfPegStep nEliteral
attribute [local simp] wfPeg_nEliteral

/-- `nEbase` is well formed. -/
theorem wfPeg_nEbase : WfPeg cmlPEG (.nt (mkNT .nEbase) id) := by
  wfPegStep nEbase
attribute [local simp] wfPeg_nEbase

/-- `nEapp` is well formed. -/
theorem wfPeg_nEapp : WfPeg cmlPEG (.nt (mkNT .nEapp) id) := by
  wfPegStep nEapp
attribute [local simp] wfPeg_nEapp

/-- `nEmult` is well formed. -/
theorem wfPeg_nEmult : WfPeg cmlPEG (.nt (mkNT .nEmult) id) := by
  wfPegStep nEmult
attribute [local simp] wfPeg_nEmult

/-- `nEadd` is well formed. -/
theorem wfPeg_nEadd : WfPeg cmlPEG (.nt (mkNT .nEadd) id) := by
  wfPegStep nEadd
attribute [local simp] wfPeg_nEadd

/-- `nElistop` is well formed. -/
theorem wfPeg_nElistop : WfPeg cmlPEG (.nt (mkNT .nElistop) id) := by
  wfPegStep nElistop
attribute [local simp] wfPeg_nElistop

/-- `nErel` is well formed. -/
theorem wfPeg_nErel : WfPeg cmlPEG (.nt (mkNT .nErel) id) := by
  wfPegStep nErel
attribute [local simp] wfPeg_nErel

/-- `nEcomp` is well formed. -/
theorem wfPeg_nEcomp : WfPeg cmlPEG (.nt (mkNT .nEcomp) id) := by
  wfPegStep nEcomp
attribute [local simp] wfPeg_nEcomp

/-- `nEbefore` is well formed. -/
theorem wfPeg_nEbefore : WfPeg cmlPEG (.nt (mkNT .nEbefore) id) := by
  wfPegStep nEbefore
attribute [local simp] wfPeg_nEbefore

/-- `nEtyped` is well formed. -/
theorem wfPeg_nEtyped : WfPeg cmlPEG (.nt (mkNT .nEtyped) id) := by
  wfPegStep nEtyped
attribute [local simp] wfPeg_nEtyped

/-- `nElogicAND` is well formed. -/
theorem wfPeg_nElogicAND : WfPeg cmlPEG (.nt (mkNT .nElogicAND) id) := by
  wfPegStep nElogicAND
attribute [local simp] wfPeg_nElogicAND

/-- `nElogicOR` is well formed. -/
theorem wfPeg_nElogicOR : WfPeg cmlPEG (.nt (mkNT .nElogicOR) id) := by
  wfPegStep nElogicOR
attribute [local simp] wfPeg_nElogicOR

/-- `nPE` is well formed. -/
theorem wfPeg_nPE : WfPeg cmlPEG (.nt (mkNT .nPE) id) := by
  wfPegStep nPE
attribute [local simp] wfPeg_nPE

/-- `nPEsfx` is well formed. -/
theorem wfPeg_nPEsfx : WfPeg cmlPEG (.nt (mkNT .nPEsfx) id) := by
  wfPegStep nPEsfx
attribute [local simp] wfPeg_nPEsfx

/-- `nEhandle` is well formed. -/
theorem wfPeg_nEhandle : WfPeg cmlPEG (.nt (mkNT .nEhandle) id) := by
  wfPegStep nEhandle
attribute [local simp] wfPeg_nEhandle

/-- `nE` is well formed. -/
theorem wfPeg_nE : WfPeg cmlPEG (.nt (mkNT .nE) id) := by
  wfPegStep nE
attribute [local simp] wfPeg_nE

/-- `nType` is well formed. -/
theorem wfPeg_nType : WfPeg cmlPEG (.nt (mkNT .nType) id) := by
  wfPegStep nType
attribute [local simp] wfPeg_nType

/-- `nTypeList1` is well formed. -/
theorem wfPeg_nTypeList1 : WfPeg cmlPEG (.nt (mkNT .nTypeList1) id) := by
  wfPegStep nTypeList1
attribute [local simp] wfPeg_nTypeList1

/-- `nTypeList2` is well formed. -/
theorem wfPeg_nTypeList2 : WfPeg cmlPEG (.nt (mkNT .nTypeList2) id) := by
  wfPegStep nTypeList2
attribute [local simp] wfPeg_nTypeList2

/-- `nEseq` is well formed. -/
theorem wfPeg_nEseq : WfPeg cmlPEG (.nt (mkNT .nEseq) id) := by
  wfPegStep nEseq
attribute [local simp] wfPeg_nEseq

/-- `nElist1` is well formed. -/
theorem wfPeg_nElist1 : WfPeg cmlPEG (.nt (mkNT .nElist1) id) := by
  wfPegStep nElist1
attribute [local simp] wfPeg_nElist1

/-- `nDtypeDecl` is well formed. -/
theorem wfPeg_nDtypeDecl : WfPeg cmlPEG (.nt (mkNT .nDtypeDecl) id) := by
  wfPegStep nDtypeDecl
attribute [local simp] wfPeg_nDtypeDecl

/-- `nOptTypEqn` is well formed. -/
theorem wfPeg_nOptTypEqn : WfPeg cmlPEG (.nt (mkNT .nOptTypEqn) id) := by
  wfPegStep nOptTypEqn
attribute [local simp] wfPeg_nOptTypEqn

/-- `nDecls` is well formed. -/
theorem wfPeg_nDecls : WfPeg cmlPEG (.nt (mkNT .nDecls) id) := by
  wfPegStep nDecls
attribute [local simp] wfPeg_nDecls

/-- `nDconstructor` is well formed. -/
theorem wfPeg_nDconstructor : WfPeg cmlPEG (.nt (mkNT .nDconstructor) id) := by
  wfPegStep nDconstructor
attribute [local simp] wfPeg_nDconstructor

/-- `nAndFDecls` is well formed. -/
theorem wfPeg_nAndFDecls : WfPeg cmlPEG (.nt (mkNT .nAndFDecls) id) := by
  wfPegStep nAndFDecls
attribute [local simp] wfPeg_nAndFDecls

/-- `nOptionalSignatureAscription` is well formed. -/
theorem wfPeg_nOptionalSignatureAscription :
    WfPeg cmlPEG (.nt (mkNT .nOptionalSignatureAscription) id) := by
  wfPegStep nOptionalSignatureAscription
attribute [local simp] wfPeg_nOptionalSignatureAscription

/-- `nTopLevelDecs` is well formed. -/
theorem wfPeg_nTopLevelDecs : WfPeg cmlPEG (.nt (mkNT .nTopLevelDecs) id) := by
  wfPegStep nTopLevelDecs
attribute [local simp] wfPeg_nTopLevelDecs

/-- `nNonETopLevelDecs` is well formed. -/
theorem wfPeg_nNonETopLevelDecs : WfPeg cmlPEG (.nt (mkNT .nNonETopLevelDecs) id) := by
  wfPegStep nNonETopLevelDecs
attribute [local simp] wfPeg_nNonETopLevelDecs

/-! ## `wfG cmlPEG` -/

/-- Every rule of the grammar is `AllWf`, hence every member of `Gexprs` is
`WfPeg`: HOL's `PEG_exprs` membership enumeration, discharged one rule at a
time against `FDOM_cmlPEG` and the `wfPeg_nX` facts. -/
theorem allWf_range
    (g : PegSym Token Nonterminal
      (List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs)) (List HolChar))
    (hg : g ∈ holFrange cmlPEG.rules) : AllWf cmlPEG g := by
  rw [frange_image] at hg
  obtain ⟨k, hk, rfl⟩ := hg
  have hk' : k ∈ cmlPEG.rules.dom := hk
  rw [FDOM_cmlPEG] at hk'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk'
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [holFapply]
    split
    · rename_i rule hlook
      simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
        FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT] at hlook
      simp at hlook
      subst rule
      simp
    · rename_i hnone
      simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
        FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT] at hnone
      simp at hnone

/-- Original `PEG_wellformed` (`cmlPEGScript.sml:785`): the CakeML grammar is
    well formed. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "PEG_wellformed"]
theorem PEG_wellformed : wfG cmlPEG := by
  intro e he
  rw [Gexprs] at he
  rw [Set.mem_sUnion] at he
  obtain ⟨s, hs, hes⟩ := he
  rw [Set.mem_image] at hs
  obtain ⟨g, hg, rfl⟩ := hs
  rw [Set.mem_insert_iff] at hg
  rcases hg with rfl | hg
  · exact (allWf_nt_iff cmlPEG _ _).2 wfPeg_nTopLevelDecs e hes
  · exact (allWf_range g hg) e hes

/-- Original `cmlPEG_total` (`pegCompleteScript.sml:201`): every expression
    reachable in `cmlPEG` has a parse result at every input. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "cmlPEG_total"]
theorem cmlPEG_total (s : List (Token × Locs))
    (e : PegSym Token Nonterminal
      (List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs)) (List HolChar))
    (he : e ∈ Gexprs cmlPEG) :
    ∃ r, PegEval cmlPEG (s, e) r :=
  peg_eval_total cmlPEG PEG_wellformed s e he

/-- Original `parse_TopLevelDecs_total` (`cmlPEGScript.sml:797`): the PEG
    machine terminates on `nTopLevelDecs` at every input.  HOL derives it as
    `MATCH_MP peg_exec_total PEG_wellformed |> REWRITE_RULE [peg_start]`, whose
    `peg_start` rewrite is `cmlPEG.start = pnt nTopLevelDecs`. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "parse_TopLevelDecs_total"]
theorem parse_TopLevelDecs_total (i : List (Token × Locs)) :
    ∃ r, pegExec cmlPEG (pnt .nTopLevelDecs) i [] none [] .done .failed = .result r :=
  pegExecTotal cmlPEG i PEG_wellformed

/-- Original `coreloop_TopLevelDecs_total` (`cmlPEGScript.sml:801`): the PEG
    loop terminates on `nTopLevelDecs` at every input.  HOL derives it as
    `MATCH_MP coreloop_total PEG_wellformed |> REWRITE_RULE [peg_start]`. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "coreloop_TopLevelDecs_total"]
theorem coreloop_TopLevelDecs_total (i : List (Token × Locs)) :
    ∃ r, coreloop cmlPEG (.ev (pnt .nTopLevelDecs) i [] none [] .done .failed) =
      some (.result r) :=
  coreloopTotal cmlPEG i PEG_wellformed

/-- Original `owhile_TopLevelDecs_total` (`cmlPEGScript.sml:805`): the unfolded
    `OWHILE` form of `coreloop_TopLevelDecs_total`.  HOL derives it by
    rewriting with `coreloop_def`.  Length note: HOL is 2 lines as a one-line
    `SIMP_RULE` theorem (1 proof line); Lean statement and proof are 11 lines
    (7 proof lines), about 5.5x whole (7x proof against proof). -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "owhile_TopLevelDecs_total"]
theorem owhile_TopLevelDecs_total (i : List (Token × Locs)) :
    ∃ r, holOWHILE (fun s => match s with | .result _ => false | _ => true)
      (coreStep cmlPEG) (.ev (pnt .nTopLevelDecs) i [] none [] .done .failed) =
        some (.result r) := by
  obtain ⟨r, hr⟩ := coreloop_TopLevelDecs_total i
  refine ⟨r, ?_⟩
  unfold coreloop at hr
  rw [← hr]
  congr 1
  funext s
  cases s with | ev => rfl | ap => rfl | result => rfl | looped => rfl

end Flapjack.CakeParser
