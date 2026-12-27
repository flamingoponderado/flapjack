module

public import Flapjack.Pancake.Parser.PanPEG
public import Flapjack.CakeParser.PegWellformed

@[expose] public section

/-! `cakeml/pancake/parser/panPEGScript.sml`: the `peg0_*` laws and
wellformedness of `pancake_peg`.  The generic PEG carriers and inversion laws
come from `Flapjack.Misc.Peg` and `Flapjack.CakeParser.PegWellformed`. -/
namespace Flapjack.Pancake.Parser

open Flapjack.Basis.Pure.MlString
open Flapjack.Misc.Location
open Flapjack.Misc.Peg
open Flapjack.Misc.Grammar
open Flapjack.CakeParser (AllWf allWf_empty allWf_tok allWf_any allWf_error
  allWf_not_iff allWf_seq_iff allWf_choice_iff allWf_rpt_iff allWf_nt_iff
  wfPeg_nt_iff wfPeg_seq_iff wfPeg_choice_iff wfPeg_not_iff wfPeg_rpt_iff
  wfPeg_empty_iff wfPeg_tok_iff wfPeg_any_iff wfPeg_error_iff)
open PancakeNT

private theorem peg0_nt_iff {α β γ ε : Type} (G : Peg α β γ ε)
    (n : Sum β Nat) (f : γ → γ) :
    Peg0 G (.nt n f) ↔ ∃ rule, G.rules.lookup n = some rule ∧ Peg0 G rule := by
  constructor
  · intro h
    cases h with
    | nt _ _ _ hlook h0 => exact ⟨_, hlook, h0⟩
  · rintro ⟨rule, hlook, h0⟩
    exact .nt n f rule hlook h0

private theorem peg0_tok_iff {α β γ ε : Type} (G : Peg α β γ ε) (P : α → Bool)
    (f : α × Locs → γ) : Peg0 G (.tok P f) ↔ False := by
  constructor
  · intro h
    cases h
  · intro h
    exact h.elim

private theorem peg0_any_iff {α β γ ε : Type} (G : Peg α β γ ε)
    (f : α × Locs → γ) : Peg0 G (.any f) ↔ False := by
  constructor
  · intro h
    cases h
  · intro h
    exact h.elim

private theorem peg0_rpt_iff {α β γ ε : Type} (G : Peg α β γ ε)
    (e : PegSym α β γ ε) (f : List γ → γ) :
    Peg0 G (.rpt e f) ↔ PegFail G e := by
  constructor
  · intro h
    cases h with
    | rpt _ _ hf => exact hf
  · intro hf
    exact .rpt e f hf

private theorem peg0_error_iff {α β γ ε : Type} (G : Peg α β γ ε) (e : ε) :
    Peg0 G (.error e) ↔ False := by
  constructor
  · intro h
    cases h
  · intro h
    exact h.elim

private theorem allWf_mknt (n : PancakeNT) :
    AllWf pancakePeg (mknt n) ↔ WfPeg pancakePeg (mknt n) := by
  have h := allWf_nt_iff pancakePeg (.inl n) id
  simpa [mknt] using h

/-- Original `peg0_pegf` (`panPEGScript.sml:629`). -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "peg0_pegf"]
theorem peg0_pegf {α β γ δ : Type} (G : Peg α β (List γ) δ)
    (s : PegSym α β (List γ) δ) (f : List γ → List γ) :
    Peg0 G (pegf s f) ↔ Peg0 G s := by
  rw [pegf, Flapjack.Misc.Peg.peg0_seq]
  exact ⟨fun h => h.1, fun h => ⟨h, Flapjack.Misc.Peg.peg0_empty G []⟩⟩

/-- Original `peg0_seql` (`panPEGScript.sml:635`). Proof length: HOL's proof is
1 line; this port is 6 lines (6x). -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "peg0_seql"]
theorem peg0_seql {α β γ δ : Type} (G : Peg α β (List γ) δ)
    (f : List γ → List γ) (h : PegSym α β (List γ) δ)
    (t : List (PegSym α β (List γ) δ)) :
    (Peg0 G (seql [] f) ↔ True) ∧
      (Peg0 G (seql (h :: t) f) ↔ Peg0 G h ∧ Peg0 G (seql t id)) := by
  constructor
  · rw [seql]
    simp only [List.foldr_nil, peg0_pegf]
    exact ⟨fun _ => trivial, fun _ => .empty []⟩
  · simp only [seql, List.foldr_cons, peg0_pegf,
      Flapjack.Misc.Peg.peg0_seq]

/-- Original `peg0_keep_tok` (`panPEGScript.sml:642`). -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "peg0_keep_tok"]
theorem peg0_keep_tok {α β γ δ : Type} [DecidableEq α]
    (G : Peg α β (List (ParseTree α γ Locs)) δ) (t : α) :
    Peg0 G (keepTok t) ↔ False := by
  rw [keepTok, peg0_tok_iff]

/-- Original `peg0_consume_tok` (`panPEGScript.sml:648`). -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "peg0_consume_tok"]
theorem peg0_consume_tok {α β γ δ : Type} [DecidableEq α]
    (G : Peg α β (List γ) δ) (t : α) :
    Peg0 G (consumeTok t) ↔ False := by
  rw [consumeTok, peg0_tok_iff]

/-- Original `peg0_keep_kw` (`panPEGScript.sml:654`). -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "peg0_keep_kw"]
theorem peg0_keep_kw {α β γ : Type}
    (G : Peg Token α (List (ParseTree Token β Locs)) γ) (k : Keyword) :
    Peg0 G (keepKw k) ↔ False := by
  rw [keepKw, keepTok, peg0_tok_iff]

/-- Original `peg0_consume_kw` (`panPEGScript.sml:660`). -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "peg0_consume_kw"]
theorem peg0_consume_kw {α β γ : Type}
    (G : Peg Token α (List β) γ) (k : Keyword) :
    Peg0 G (consumeKw k) ↔ False := by
  rw [consumeKw, consumeTok, peg0_tok_iff]

/-- Original `peg0_keep_int` (`panPEGScript.sml:666`). -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "peg0_keep_int"]
theorem peg0_keep_int {α β γ : Type}
    (G : Peg Token α (List (ParseTree Token β Locs)) γ) :
    Peg0 G keepInt ↔ False := by
  rw [keepInt, peg0_tok_iff]

/-- Original `peg0_keep_nat` (`panPEGScript.sml:672`).  HOL's theorem statement
    says `keep_int` (a source typo); the statement is preserved verbatim and
    the proof uses `keepInt`. -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "peg0_keep_nat"]
theorem peg0_keep_nat {α β γ : Type}
    (G : Peg Token α (List (ParseTree Token β Locs)) γ) :
    Peg0 G keepInt ↔ False := by
  rw [keepInt, peg0_tok_iff]

/-- Original `peg0_keep_ident` (`panPEGScript.sml:678`). -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "peg0_keep_ident"]
theorem peg0_keep_ident {α β γ : Type}
    (G : Peg Token α (List (ParseTree Token β Locs)) γ) :
    Peg0 G keepIdent ↔ False := by
  rw [keepIdent, peg0_tok_iff]

/-- Original `peg0_keep_ffi_ident` (`panPEGScript.sml:684`). -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "peg0_keep_ffi_ident"]
theorem peg0_keep_ffi_ident {α β γ : Type}
    (G : Peg Token α (List (ParseTree Token β Locs)) γ) :
    Peg0 G keepFfiIdent ↔ False := by
  rw [keepFfiIdent, peg0_tok_iff]

/-- Original `peg0_choicel` (`panPEGScript.sml:690`). Proof length: HOL's proof
is 1 line; this port is 5 lines (5x). -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "peg0_choicel"]
theorem peg0_choicel {α β γ δ : Type} (G : Peg α β (List γ) δ)
    (h : PegSym α β (List γ) δ) (t : List (PegSym α β (List γ) δ)) :
    (Peg0 G (choicel []) ↔ False) ∧
      (Peg0 G (choicel (h :: t)) ↔
        Peg0 G h ∨ PegFail G h ∧ Peg0 G (choicel t)) := by
  constructor
  · rw [choicel, Flapjack.Misc.Peg.peg0_not]
    exact ⟨fun h => absurd h (Flapjack.Misc.Peg.pegfail_empty G []),
      fun h => h.elim⟩
  · rw [choicel, Flapjack.Misc.Peg.peg0_choice]

attribute [local simp] choicel pegf seql tryPeg tryDefault consumeTok keepTok
  consumeKw keepKw keepIdent keepAnnot keepFfiIdent keepInt keepNat
  peg0_seq peg0_choice peg0_not peg0_empty peg0_tok_iff peg0_any_iff
  peg0_rpt_iff peg0_error_iff pegfail_empty
  wfPeg_seq_iff wfPeg_choice_iff wfPeg_not_iff wfPeg_rpt_iff
  wfPeg_empty_iff wfPeg_tok_iff wfPeg_any_iff wfPeg_error_iff

/-- Proof step for a generated `peg0_<nt>` fact: read the nonterminal's rule
    out of `pancakePeg.rules` and simplify `¬ Peg0` against the earlier facts. -/
macro "notPeg0Step " n:ident : tactic => `(tactic|
  (rw [mknt, peg0_nt_iff]
   generalize hlook : pancakePeg.rules.lookup (Sum.inl $n) = l
   simp only [pancakePeg, HolFiniteMapExact.updateListEq,
     HolFiniteMapExact.empty, FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil,
     FUPDATE_HOL] at hlook
   simp at hlook
   subst l
   simp))

private theorem notPeg0_MulOpsNT : ¬ Peg0 pancakePeg (mknt MulOpsNT) := by
  notPeg0Step MulOpsNT
attribute [local simp] notPeg0_MulOpsNT

private theorem notPeg0_AddOpsNT : ¬ Peg0 pancakePeg (mknt AddOpsNT) := by
  notPeg0Step AddOpsNT
attribute [local simp] notPeg0_AddOpsNT

private theorem notPeg0_ShiftOpsNT : ¬ Peg0 pancakePeg (mknt ShiftOpsNT) := by
  notPeg0Step ShiftOpsNT
attribute [local simp] notPeg0_ShiftOpsNT

private theorem notPeg0_CmpOpsNT : ¬ Peg0 pancakePeg (mknt CmpOpsNT) := by
  notPeg0Step CmpOpsNT
attribute [local simp] notPeg0_CmpOpsNT

private theorem notPeg0_EqOpsNT : ¬ Peg0 pancakePeg (mknt EqOpsNT) := by
  notPeg0Step EqOpsNT
attribute [local simp] notPeg0_EqOpsNT

private theorem notPeg0_ShapeNT : ¬ Peg0 pancakePeg (mknt ShapeNT) := by
  notPeg0Step ShapeNT
attribute [local simp] notPeg0_ShapeNT

private theorem notPeg0_ShapeCombNT : ¬ Peg0 pancakePeg (mknt ShapeCombNT) := by
  notPeg0Step ShapeCombNT
attribute [local simp] notPeg0_ShapeCombNT

private theorem notPeg0_ShapedIdentNT :
    ¬ Peg0 pancakePeg (mknt ShapedIdentNT) := by
  notPeg0Step ShapedIdentNT
attribute [local simp] notPeg0_ShapedIdentNT

private theorem notPeg0_RawStructNT : ¬ Peg0 pancakePeg (mknt RawStructNT) := by
  notPeg0Step RawStructNT
attribute [local simp] notPeg0_RawStructNT

private theorem notPeg0_NmdFieldNT : ¬ Peg0 pancakePeg (mknt NmdFieldNT) := by
  notPeg0Step NmdFieldNT
attribute [local simp] notPeg0_NmdFieldNT

private theorem notPeg0_NmdFieldListNT :
    ¬ Peg0 pancakePeg (mknt NmdFieldListNT) := by
  notPeg0Step NmdFieldListNT
attribute [local simp] notPeg0_NmdFieldListNT

private theorem notPeg0_NmdStructNT : ¬ Peg0 pancakePeg (mknt NmdStructNT) := by
  notPeg0Step NmdStructNT
attribute [local simp] notPeg0_NmdStructNT

private theorem notPeg0_EBaseNT : ¬ Peg0 pancakePeg (mknt EBaseNT) := by
  notPeg0Step EBaseNT
attribute [local simp] notPeg0_EBaseNT

private theorem notPeg0_EFieldNT : ¬ Peg0 pancakePeg (mknt EFieldNT) := by
  notPeg0Step EFieldNT
attribute [local simp] notPeg0_EFieldNT

private theorem notPeg0_ENotNT : ¬ Peg0 pancakePeg (mknt ENotNT) := by
  notPeg0Step ENotNT
attribute [local simp] notPeg0_ENotNT

private theorem notPeg0_EMulNT : ¬ Peg0 pancakePeg (mknt EMulNT) := by
  notPeg0Step EMulNT
attribute [local simp] notPeg0_EMulNT

private theorem notPeg0_EAddNT : ¬ Peg0 pancakePeg (mknt EAddNT) := by
  notPeg0Step EAddNT
attribute [local simp] notPeg0_EAddNT

private theorem notPeg0_EShiftNT : ¬ Peg0 pancakePeg (mknt EShiftNT) := by
  notPeg0Step EShiftNT
attribute [local simp] notPeg0_EShiftNT

private theorem notPeg0_EAndNT : ¬ Peg0 pancakePeg (mknt EAndNT) := by
  notPeg0Step EAndNT
attribute [local simp] notPeg0_EAndNT

private theorem notPeg0_EXorNT : ¬ Peg0 pancakePeg (mknt EXorNT) := by
  notPeg0Step EXorNT
attribute [local simp] notPeg0_EXorNT

private theorem notPeg0_EOrNT : ¬ Peg0 pancakePeg (mknt EOrNT) := by
  notPeg0Step EOrNT
attribute [local simp] notPeg0_EOrNT

private theorem notPeg0_ELoad32NT : ¬ Peg0 pancakePeg (mknt ELoad32NT) := by
  notPeg0Step ELoad32NT
attribute [local simp] notPeg0_ELoad32NT

private theorem notPeg0_ELoadByteNT : ¬ Peg0 pancakePeg (mknt ELoadByteNT) := by
  notPeg0Step ELoadByteNT
attribute [local simp] notPeg0_ELoadByteNT

private theorem notPeg0_ELoadNT : ¬ Peg0 pancakePeg (mknt ELoadNT) := by
  notPeg0Step ELoadNT
attribute [local simp] notPeg0_ELoadNT

private theorem notPeg0_ECmpNT : ¬ Peg0 pancakePeg (mknt ECmpNT) := by
  notPeg0Step ECmpNT
attribute [local simp] notPeg0_ECmpNT

private theorem notPeg0_EEqNT : ¬ Peg0 pancakePeg (mknt EEqNT) := by
  notPeg0Step EEqNT
attribute [local simp] notPeg0_EEqNT

private theorem notPeg0_EBoolAndNT : ¬ Peg0 pancakePeg (mknt EBoolAndNT) := by
  notPeg0Step EBoolAndNT
attribute [local simp] notPeg0_EBoolAndNT

private theorem notPeg0_ExpNT : ¬ Peg0 pancakePeg (mknt ExpNT) := by
  notPeg0Step ExpNT
attribute [local simp] notPeg0_ExpNT

private theorem notPeg0_ArgListNT : ¬ Peg0 pancakePeg (mknt ArgListNT) := by
  notPeg0Step ArgListNT
attribute [local simp] notPeg0_ArgListNT

private theorem notPeg0_ReturnNT : ¬ Peg0 pancakePeg (mknt ReturnNT) := by
  notPeg0Step ReturnNT
attribute [local simp] notPeg0_ReturnNT

private theorem notPeg0_ThrowNT : ¬ Peg0 pancakePeg (mknt ThrowNT) := by
  notPeg0Step ThrowNT
attribute [local simp] notPeg0_ThrowNT

private theorem notPeg0_ExtCallNT : ¬ Peg0 pancakePeg (mknt ExtCallNT) := by
  notPeg0Step ExtCallNT
attribute [local simp] notPeg0_ExtCallNT

private theorem notPeg0_HandleNT : ¬ Peg0 pancakePeg (mknt HandleNT) := by
  notPeg0Step HandleNT
attribute [local simp] notPeg0_HandleNT

private theorem notPeg0_RetNT : ¬ Peg0 pancakePeg (mknt RetNT) := by
  notPeg0Step RetNT
attribute [local simp] notPeg0_RetNT

private theorem notPeg0_RetCallNT : ¬ Peg0 pancakePeg (mknt RetCallNT) := by
  notPeg0Step RetCallNT
attribute [local simp] notPeg0_RetCallNT

private theorem notPeg0_CallNT : ¬ Peg0 pancakePeg (mknt CallNT) := by
  notPeg0Step CallNT
attribute [local simp] notPeg0_CallNT

private theorem notPeg0_WhileNT : ¬ Peg0 pancakePeg (mknt WhileNT) := by
  notPeg0Step WhileNT
attribute [local simp] notPeg0_WhileNT

private theorem notPeg0_IfNT : ¬ Peg0 pancakePeg (mknt IfNT) := by
  notPeg0Step IfNT
attribute [local simp] notPeg0_IfNT

private theorem notPeg0_StoreByteNT : ¬ Peg0 pancakePeg (mknt StoreByteNT) := by
  notPeg0Step StoreByteNT
attribute [local simp] notPeg0_StoreByteNT

private theorem notPeg0_Store32NT : ¬ Peg0 pancakePeg (mknt Store32NT) := by
  notPeg0Step Store32NT
attribute [local simp] notPeg0_Store32NT

private theorem notPeg0_StoreNT : ¬ Peg0 pancakePeg (mknt StoreNT) := by
  notPeg0Step StoreNT
attribute [local simp] notPeg0_StoreNT

private theorem notPeg0_AssignNT : ¬ Peg0 pancakePeg (mknt AssignNT) := by
  notPeg0Step AssignNT
attribute [local simp] notPeg0_AssignNT

private theorem notPeg0_SharedLoadByteNT :
    ¬ Peg0 pancakePeg (mknt SharedLoadByteNT) := by
  notPeg0Step SharedLoadByteNT
attribute [local simp] notPeg0_SharedLoadByteNT

private theorem notPeg0_SharedLoad16NT :
    ¬ Peg0 pancakePeg (mknt SharedLoad16NT) := by
  notPeg0Step SharedLoad16NT
attribute [local simp] notPeg0_SharedLoad16NT

private theorem notPeg0_SharedLoad32NT :
    ¬ Peg0 pancakePeg (mknt SharedLoad32NT) := by
  notPeg0Step SharedLoad32NT
attribute [local simp] notPeg0_SharedLoad32NT

private theorem notPeg0_SharedLoadNT :
    ¬ Peg0 pancakePeg (mknt SharedLoadNT) := by
  notPeg0Step SharedLoadNT
attribute [local simp] notPeg0_SharedLoadNT

private theorem notPeg0_SharedStoreByteNT :
    ¬ Peg0 pancakePeg (mknt SharedStoreByteNT) := by
  notPeg0Step SharedStoreByteNT
attribute [local simp] notPeg0_SharedStoreByteNT

private theorem notPeg0_SharedStore16NT :
    ¬ Peg0 pancakePeg (mknt SharedStore16NT) := by
  notPeg0Step SharedStore16NT
attribute [local simp] notPeg0_SharedStore16NT

private theorem notPeg0_SharedStore32NT :
    ¬ Peg0 pancakePeg (mknt SharedStore32NT) := by
  notPeg0Step SharedStore32NT
attribute [local simp] notPeg0_SharedStore32NT

private theorem notPeg0_SharedStoreNT :
    ¬ Peg0 pancakePeg (mknt SharedStoreNT) := by
  notPeg0Step SharedStoreNT
attribute [local simp] notPeg0_SharedStoreNT

private theorem notPeg0_DecNT : ¬ Peg0 pancakePeg (mknt DecNT) := by
  notPeg0Step DecNT
attribute [local simp] notPeg0_DecNT

private theorem notPeg0_DecCallNT : ¬ Peg0 pancakePeg (mknt DecCallNT) := by
  notPeg0Step DecCallNT
attribute [local simp] notPeg0_DecCallNT

private theorem notPeg0_StmtNT : ¬ Peg0 pancakePeg (mknt StmtNT) := by
  notPeg0Step StmtNT
attribute [local simp] notPeg0_StmtNT

private theorem notPeg0_BlockNT : ¬ Peg0 pancakePeg (mknt BlockNT) := by
  notPeg0Step BlockNT
attribute [local simp] notPeg0_BlockNT

private theorem notPeg0_ParamListNT : ¬ Peg0 pancakePeg (mknt ParamListNT) := by
  notPeg0Step ParamListNT
attribute [local simp] notPeg0_ParamListNT

private theorem notPeg0_GlobalDecNT : ¬ Peg0 pancakePeg (mknt GlobalDecNT) := by
  notPeg0Step GlobalDecNT
attribute [local simp] notPeg0_GlobalDecNT

private theorem notPeg0_FunNT : ¬ Peg0 pancakePeg (mknt FunNT) := by
  notPeg0Step FunNT
attribute [local simp] notPeg0_FunNT

private theorem notPeg0_FieldNameListNT :
    ¬ Peg0 pancakePeg (mknt FieldNameListNT) := by
  notPeg0Step FieldNameListNT
attribute [local simp] notPeg0_FieldNameListNT

private theorem notPeg0_StructNameNT :
    ¬ Peg0 pancakePeg (mknt StructNameNT) := by
  notPeg0Step StructNameNT
attribute [local simp] notPeg0_StructNameNT

private theorem notPeg0_ExnDecNT : ¬ Peg0 pancakePeg (mknt ExnDecNT) := by
  notPeg0Step ExnDecNT
attribute [local simp] notPeg0_ExnDecNT

/-- Proof step for a generated `wfPeg_<nt>` fact: read the nonterminal's rule
    out of `pancakePeg.rules` and simplify `WfPeg` against the earlier facts. -/
macro "wfPegStep " n:ident : tactic => `(tactic|
  (rw [mknt, wfPeg_nt_iff]
   generalize hlook : pancakePeg.rules.lookup (Sum.inl $n) = l
   simp only [pancakePeg, HolFiniteMapExact.updateListEq,
     HolFiniteMapExact.empty, FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil,
     FUPDATE_HOL] at hlook
   simp at hlook
   subst l
   simp))

private theorem wfPeg_MulOpsNT : WfPeg pancakePeg (mknt MulOpsNT) := by
  wfPegStep MulOpsNT
attribute [local simp] wfPeg_MulOpsNT

private theorem wfPeg_AddOpsNT : WfPeg pancakePeg (mknt AddOpsNT) := by
  wfPegStep AddOpsNT
attribute [local simp] wfPeg_AddOpsNT

private theorem wfPeg_ShiftOpsNT : WfPeg pancakePeg (mknt ShiftOpsNT) := by
  wfPegStep ShiftOpsNT
attribute [local simp] wfPeg_ShiftOpsNT

private theorem wfPeg_CmpOpsNT : WfPeg pancakePeg (mknt CmpOpsNT) := by
  wfPegStep CmpOpsNT
attribute [local simp] wfPeg_CmpOpsNT

private theorem wfPeg_EqOpsNT : WfPeg pancakePeg (mknt EqOpsNT) := by
  wfPegStep EqOpsNT
attribute [local simp] wfPeg_EqOpsNT

private theorem wfPeg_ShapeNT : WfPeg pancakePeg (mknt ShapeNT) := by
  wfPegStep ShapeNT
attribute [local simp] wfPeg_ShapeNT

private theorem wfPeg_ShapeCombNT : WfPeg pancakePeg (mknt ShapeCombNT) := by
  wfPegStep ShapeCombNT
attribute [local simp] wfPeg_ShapeCombNT

private theorem wfPeg_ShapedIdentNT : WfPeg pancakePeg (mknt ShapedIdentNT) := by
  wfPegStep ShapedIdentNT
attribute [local simp] wfPeg_ShapedIdentNT

private theorem wfPeg_RawStructNT : WfPeg pancakePeg (mknt RawStructNT) := by
  wfPegStep RawStructNT
attribute [local simp] wfPeg_RawStructNT

private theorem wfPeg_NmdFieldNT : WfPeg pancakePeg (mknt NmdFieldNT) := by
  wfPegStep NmdFieldNT
attribute [local simp] wfPeg_NmdFieldNT

private theorem wfPeg_NmdFieldListNT :
    WfPeg pancakePeg (mknt NmdFieldListNT) := by
  wfPegStep NmdFieldListNT
attribute [local simp] wfPeg_NmdFieldListNT

private theorem wfPeg_NmdStructNT : WfPeg pancakePeg (mknt NmdStructNT) := by
  wfPegStep NmdStructNT
attribute [local simp] wfPeg_NmdStructNT

private theorem wfPeg_EBaseNT : WfPeg pancakePeg (mknt EBaseNT) := by
  wfPegStep EBaseNT
attribute [local simp] wfPeg_EBaseNT

private theorem wfPeg_EFieldNT : WfPeg pancakePeg (mknt EFieldNT) := by
  wfPegStep EFieldNT
attribute [local simp] wfPeg_EFieldNT

private theorem wfPeg_ENotNT : WfPeg pancakePeg (mknt ENotNT) := by
  wfPegStep ENotNT
attribute [local simp] wfPeg_ENotNT

private theorem wfPeg_EMulNT : WfPeg pancakePeg (mknt EMulNT) := by
  wfPegStep EMulNT
attribute [local simp] wfPeg_EMulNT

private theorem wfPeg_EAddNT : WfPeg pancakePeg (mknt EAddNT) := by
  wfPegStep EAddNT
attribute [local simp] wfPeg_EAddNT

private theorem wfPeg_EShiftNT : WfPeg pancakePeg (mknt EShiftNT) := by
  wfPegStep EShiftNT
attribute [local simp] wfPeg_EShiftNT

private theorem wfPeg_EAndNT : WfPeg pancakePeg (mknt EAndNT) := by
  wfPegStep EAndNT
attribute [local simp] wfPeg_EAndNT

private theorem wfPeg_EXorNT : WfPeg pancakePeg (mknt EXorNT) := by
  wfPegStep EXorNT
attribute [local simp] wfPeg_EXorNT

private theorem wfPeg_EOrNT : WfPeg pancakePeg (mknt EOrNT) := by
  wfPegStep EOrNT
attribute [local simp] wfPeg_EOrNT

private theorem wfPeg_ELoad32NT : WfPeg pancakePeg (mknt ELoad32NT) := by
  wfPegStep ELoad32NT
attribute [local simp] wfPeg_ELoad32NT

private theorem wfPeg_ELoadByteNT : WfPeg pancakePeg (mknt ELoadByteNT) := by
  wfPegStep ELoadByteNT
attribute [local simp] wfPeg_ELoadByteNT

private theorem wfPeg_ELoadNT : WfPeg pancakePeg (mknt ELoadNT) := by
  wfPegStep ELoadNT
attribute [local simp] wfPeg_ELoadNT

private theorem wfPeg_ECmpNT : WfPeg pancakePeg (mknt ECmpNT) := by
  wfPegStep ECmpNT
attribute [local simp] wfPeg_ECmpNT

private theorem wfPeg_EEqNT : WfPeg pancakePeg (mknt EEqNT) := by
  wfPegStep EEqNT
attribute [local simp] wfPeg_EEqNT

private theorem wfPeg_EBoolAndNT : WfPeg pancakePeg (mknt EBoolAndNT) := by
  wfPegStep EBoolAndNT
attribute [local simp] wfPeg_EBoolAndNT

private theorem wfPeg_ExpNT : WfPeg pancakePeg (mknt ExpNT) := by
  wfPegStep ExpNT
attribute [local simp] wfPeg_ExpNT

private theorem wfPeg_ArgListNT : WfPeg pancakePeg (mknt ArgListNT) := by
  wfPegStep ArgListNT
attribute [local simp] wfPeg_ArgListNT

private theorem wfPeg_ReturnNT : WfPeg pancakePeg (mknt ReturnNT) := by
  wfPegStep ReturnNT
attribute [local simp] wfPeg_ReturnNT

private theorem wfPeg_ThrowNT : WfPeg pancakePeg (mknt ThrowNT) := by
  wfPegStep ThrowNT
attribute [local simp] wfPeg_ThrowNT

private theorem wfPeg_ExtCallNT : WfPeg pancakePeg (mknt ExtCallNT) := by
  wfPegStep ExtCallNT
attribute [local simp] wfPeg_ExtCallNT

private theorem wfPeg_HandleNT : WfPeg pancakePeg (mknt HandleNT) := by
  wfPegStep HandleNT
attribute [local simp] wfPeg_HandleNT

private theorem wfPeg_RetNT : WfPeg pancakePeg (mknt RetNT) := by
  wfPegStep RetNT
attribute [local simp] wfPeg_RetNT

private theorem wfPeg_RetCallNT : WfPeg pancakePeg (mknt RetCallNT) := by
  wfPegStep RetCallNT
attribute [local simp] wfPeg_RetCallNT

private theorem wfPeg_CallNT : WfPeg pancakePeg (mknt CallNT) := by
  wfPegStep CallNT
attribute [local simp] wfPeg_CallNT

private theorem wfPeg_WhileNT : WfPeg pancakePeg (mknt WhileNT) := by
  wfPegStep WhileNT
attribute [local simp] wfPeg_WhileNT

private theorem wfPeg_IfNT : WfPeg pancakePeg (mknt IfNT) := by
  wfPegStep IfNT
attribute [local simp] wfPeg_IfNT

private theorem wfPeg_StoreByteNT : WfPeg pancakePeg (mknt StoreByteNT) := by
  wfPegStep StoreByteNT
attribute [local simp] wfPeg_StoreByteNT

private theorem wfPeg_Store32NT : WfPeg pancakePeg (mknt Store32NT) := by
  wfPegStep Store32NT
attribute [local simp] wfPeg_Store32NT

private theorem wfPeg_StoreNT : WfPeg pancakePeg (mknt StoreNT) := by
  wfPegStep StoreNT
attribute [local simp] wfPeg_StoreNT

private theorem wfPeg_AssignNT : WfPeg pancakePeg (mknt AssignNT) := by
  wfPegStep AssignNT
attribute [local simp] wfPeg_AssignNT

private theorem wfPeg_SharedLoadByteNT :
    WfPeg pancakePeg (mknt SharedLoadByteNT) := by
  wfPegStep SharedLoadByteNT
attribute [local simp] wfPeg_SharedLoadByteNT

private theorem wfPeg_SharedLoad16NT :
    WfPeg pancakePeg (mknt SharedLoad16NT) := by
  wfPegStep SharedLoad16NT
attribute [local simp] wfPeg_SharedLoad16NT

private theorem wfPeg_SharedLoad32NT :
    WfPeg pancakePeg (mknt SharedLoad32NT) := by
  wfPegStep SharedLoad32NT
attribute [local simp] wfPeg_SharedLoad32NT

private theorem wfPeg_SharedLoadNT :
    WfPeg pancakePeg (mknt SharedLoadNT) := by
  wfPegStep SharedLoadNT
attribute [local simp] wfPeg_SharedLoadNT

private theorem wfPeg_SharedStoreByteNT :
    WfPeg pancakePeg (mknt SharedStoreByteNT) := by
  wfPegStep SharedStoreByteNT
attribute [local simp] wfPeg_SharedStoreByteNT

private theorem wfPeg_SharedStore16NT :
    WfPeg pancakePeg (mknt SharedStore16NT) := by
  wfPegStep SharedStore16NT
attribute [local simp] wfPeg_SharedStore16NT

private theorem wfPeg_SharedStore32NT :
    WfPeg pancakePeg (mknt SharedStore32NT) := by
  wfPegStep SharedStore32NT
attribute [local simp] wfPeg_SharedStore32NT

private theorem wfPeg_SharedStoreNT :
    WfPeg pancakePeg (mknt SharedStoreNT) := by
  wfPegStep SharedStoreNT
attribute [local simp] wfPeg_SharedStoreNT

private theorem wfPeg_DecNT : WfPeg pancakePeg (mknt DecNT) := by
  wfPegStep DecNT
attribute [local simp] wfPeg_DecNT

private theorem wfPeg_DecCallNT : WfPeg pancakePeg (mknt DecCallNT) := by
  wfPegStep DecCallNT
attribute [local simp] wfPeg_DecCallNT

private theorem wfPeg_StmtNT : WfPeg pancakePeg (mknt StmtNT) := by
  wfPegStep StmtNT
attribute [local simp] wfPeg_StmtNT

private theorem wfPeg_BlockNT : WfPeg pancakePeg (mknt BlockNT) := by
  wfPegStep BlockNT
attribute [local simp] wfPeg_BlockNT

private theorem wfPeg_ParamListNT : WfPeg pancakePeg (mknt ParamListNT) := by
  wfPegStep ParamListNT
attribute [local simp] wfPeg_ParamListNT

private theorem wfPeg_GlobalDecNT : WfPeg pancakePeg (mknt GlobalDecNT) := by
  wfPegStep GlobalDecNT
attribute [local simp] wfPeg_GlobalDecNT

private theorem wfPeg_FunNT : WfPeg pancakePeg (mknt FunNT) := by
  wfPegStep FunNT
attribute [local simp] wfPeg_FunNT

private theorem wfPeg_FieldNameListNT :
    WfPeg pancakePeg (mknt FieldNameListNT) := by
  wfPegStep FieldNameListNT
attribute [local simp] wfPeg_FieldNameListNT

private theorem wfPeg_StructNameNT : WfPeg pancakePeg (mknt StructNameNT) := by
  wfPegStep StructNameNT
attribute [local simp] wfPeg_StructNameNT

private theorem wfPeg_ExnDecNT : WfPeg pancakePeg (mknt ExnDecNT) := by
  wfPegStep ExnDecNT
attribute [local simp] wfPeg_ExnDecNT

private theorem wfPeg_ProgNT : WfPeg pancakePeg (mknt ProgNT) := by
  wfPegStep ProgNT
attribute [local simp] wfPeg_ProgNT

private theorem wfPeg_TopDecListNT : WfPeg pancakePeg (mknt TopDecListNT) := by
  wfPegStep TopDecListNT
attribute [local simp] wfPeg_TopDecListNT

/-- Original `pancake_wfpeg_thm` (`panPEGScript.sml:759`): every Pancake
    nonterminal is well formed in the generated order. -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "pancake_wfpeg_thm"]
theorem pancake_wfpeg_thm :
    WfPeg pancakePeg (mknt TopDecListNT) ∧
    WfPeg pancakePeg (mknt ProgNT) ∧
    WfPeg pancakePeg (mknt ExnDecNT) ∧
    WfPeg pancakePeg (mknt StructNameNT) ∧
    WfPeg pancakePeg (mknt FieldNameListNT) ∧
    WfPeg pancakePeg (mknt FunNT) ∧
    WfPeg pancakePeg (mknt GlobalDecNT) ∧
    WfPeg pancakePeg (mknt ParamListNT) ∧
    WfPeg pancakePeg (mknt BlockNT) ∧
    WfPeg pancakePeg (mknt StmtNT) ∧
    WfPeg pancakePeg (mknt DecCallNT) ∧
    WfPeg pancakePeg (mknt DecNT) ∧
    WfPeg pancakePeg (mknt SharedStoreNT) ∧
    WfPeg pancakePeg (mknt SharedStore32NT) ∧
    WfPeg pancakePeg (mknt SharedStore16NT) ∧
    WfPeg pancakePeg (mknt SharedStoreByteNT) ∧
    WfPeg pancakePeg (mknt SharedLoadNT) ∧
    WfPeg pancakePeg (mknt SharedLoad32NT) ∧
    WfPeg pancakePeg (mknt SharedLoad16NT) ∧
    WfPeg pancakePeg (mknt SharedLoadByteNT) ∧
    WfPeg pancakePeg (mknt AssignNT) ∧
    WfPeg pancakePeg (mknt StoreNT) ∧
    WfPeg pancakePeg (mknt Store32NT) ∧
    WfPeg pancakePeg (mknt StoreByteNT) ∧
    WfPeg pancakePeg (mknt IfNT) ∧
    WfPeg pancakePeg (mknt WhileNT) ∧
    WfPeg pancakePeg (mknt CallNT) ∧
    WfPeg pancakePeg (mknt RetCallNT) ∧
    WfPeg pancakePeg (mknt RetNT) ∧
    WfPeg pancakePeg (mknt HandleNT) ∧
    WfPeg pancakePeg (mknt ExtCallNT) ∧
    WfPeg pancakePeg (mknt ThrowNT) ∧
    WfPeg pancakePeg (mknt ReturnNT) ∧
    WfPeg pancakePeg (mknt ArgListNT) ∧
    WfPeg pancakePeg (mknt ExpNT) ∧
    WfPeg pancakePeg (mknt EBoolAndNT) ∧
    WfPeg pancakePeg (mknt EEqNT) ∧
    WfPeg pancakePeg (mknt ECmpNT) ∧
    WfPeg pancakePeg (mknt ELoadNT) ∧
    WfPeg pancakePeg (mknt ELoadByteNT) ∧
    WfPeg pancakePeg (mknt ELoad32NT) ∧
    WfPeg pancakePeg (mknt EOrNT) ∧
    WfPeg pancakePeg (mknt EXorNT) ∧
    WfPeg pancakePeg (mknt EAndNT) ∧
    WfPeg pancakePeg (mknt EShiftNT) ∧
    WfPeg pancakePeg (mknt EAddNT) ∧
    WfPeg pancakePeg (mknt EMulNT) ∧
    WfPeg pancakePeg (mknt ENotNT) ∧
    WfPeg pancakePeg (mknt EFieldNT) ∧
    WfPeg pancakePeg (mknt EBaseNT) ∧
    WfPeg pancakePeg (mknt NmdStructNT) ∧
    WfPeg pancakePeg (mknt NmdFieldListNT) ∧
    WfPeg pancakePeg (mknt NmdFieldNT) ∧
    WfPeg pancakePeg (mknt RawStructNT) ∧
    WfPeg pancakePeg (mknt ShapedIdentNT) ∧
    WfPeg pancakePeg (mknt ShapeCombNT) ∧
    WfPeg pancakePeg (mknt ShapeNT) ∧
    WfPeg pancakePeg (mknt EqOpsNT) ∧
    WfPeg pancakePeg (mknt CmpOpsNT) ∧
    WfPeg pancakePeg (mknt ShiftOpsNT) ∧
    WfPeg pancakePeg (mknt AddOpsNT) ∧
    WfPeg pancakePeg (mknt MulOpsNT) := by
  simp

attribute [local simp] allWf_empty allWf_tok allWf_any allWf_error
  allWf_not_iff allWf_seq_iff allWf_choice_iff allWf_rpt_iff allWf_nt_iff
  allWf_mknt tryProgNT

/-- Original `frange_image` (`panPEGScript.sml:494`, local): the range of a
    finite map is the image of its domain under FAPPLY. -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "frange_image"
  (fmap_as_finite_support_parameters := [fm])
  (total_function_inhabitants := [α])]
theorem frange_image {α β : Type} [Nonempty α] (fm : HolFiniteMapExact β α) :
    holFrange fm = Set.image (holFapply fm) fm.domain := rfl

/-- Canonical-map codec witness for `frange_image`'s map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_frange_image_fm {α β : Type}
    (fm : HolFiniteMapExact β α) (key : β) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad fm)).lookup key = fm.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad fm)).finiteSupport =
        fm.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad fm) = fm := by
  cases fm
  exact ⟨rfl, rfl, rfl⟩

/-- Original `subexprs_mknt` (`panPEGScript.sml:765`, local): the
    sub-expression set of a nonterminal reference is the singleton of itself. -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "subexprs_mknt"]
theorem subexprs_mknt {α β γ : Type} (n : PancakeNT) :
    subexprs (mknt (α := α) (β := β) (γ := γ) n) =
      ({mknt (α := α) (β := β) (γ := γ) n} :
        Set (PegSym α PancakeNT β γ)) := by
  rfl

private theorem allWf_range
    (g : PegSym Token PancakeNT
      (List (ParseTree Token PancakeNT Locs)) (List HolChar))
    (hg : g ∈ holFrange pancakePeg.rules) : AllWf pancakePeg g := by
  rw [frange_image] at hg
  obtain ⟨k, hk, rfl⟩ := hg
  have hk' : k ∈ pancakePeg.rules.dom := hk
  rw [FDOM_pancake_peg] at hk'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk'
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [holFapply]
    split
    · rename_i rule hlook
      simp only [pancakePeg, HolFiniteMapExact.updateListEq,
        HolFiniteMapExact.empty, FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil,
        FUPDATE_HOL] at hlook
      simp at hlook
      subst rule
      simp
    · rename_i hnone
      simp only [pancakePeg, HolFiniteMapExact.updateListEq,
        HolFiniteMapExact.empty, FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil,
        FUPDATE_HOL] at hnone
      simp at hnone

/-- Original `PEG_wellformed` (`panPEGScript.sml:771`): the Pancake grammar is
    well formed. Q27 disclosure: HOL proves it in 7 nonblank proof lines; the
    Lean 12-line proof plus the 29-line private `allWf_range` helper is 41
    lines (about 5.9x), the excess being the explicit 62-key rule enumeration
    and `AllWf` closure. -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "PEG_wellformed"]
theorem PEG_wellformed : wfG pancakePeg := by
  intro e he
  rw [Gexprs] at he
  rw [Set.mem_sUnion] at he
  obtain ⟨s, hs, hes⟩ := he
  rw [Set.mem_image] at hs
  obtain ⟨g, hg, rfl⟩ := hs
  rw [Set.mem_insert_iff] at hg
  rcases hg with rfl | hg
  · have hwf : AllWf pancakePeg (mknt TopDecListNT) :=
      (allWf_mknt TopDecListNT).2 wfPeg_TopDecListNT
    exact hwf e hes
  · exact (allWf_range g hg) e hes

private abbrev pancakePegFun :
    Peg Token PancakeNT
      (List (ParseTree Token PancakeNT Locs)) (List HolChar) :=
  { pancakePeg with start := mknt FunNT }

macro "notPeg0FunStep " n:ident : tactic => `(tactic|
  (rw [mknt, peg0_nt_iff]
   generalize hlook : pancakePegFun.rules.lookup (Sum.inl $n) = l
   simp only [pancakePegFun, pancakePeg, HolFiniteMapExact.updateListEq,
     HolFiniteMapExact.empty, FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil,
     FUPDATE_HOL] at hlook
   simp at hlook
   subst l
   simp))

macro "wfPegFunStep " n:ident : tactic => `(tactic|
  (rw [mknt, wfPeg_nt_iff]
   generalize hlook : pancakePegFun.rules.lookup (Sum.inl $n) = l
   simp only [pancakePegFun, pancakePeg, HolFiniteMapExact.updateListEq,
     HolFiniteMapExact.empty, FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil,
     FUPDATE_HOL] at hlook
   simp at hlook
   subst l
   simp))

private theorem notPeg0Fun_MulOpsNT :
    ¬ Peg0 pancakePegFun (mknt MulOpsNT) := by
  notPeg0FunStep MulOpsNT
attribute [local simp] notPeg0Fun_MulOpsNT

private theorem wfPegFun_MulOpsNT : WfPeg pancakePegFun (mknt MulOpsNT) := by
  wfPegFunStep MulOpsNT
attribute [local simp] wfPegFun_MulOpsNT

private theorem notPeg0Fun_AddOpsNT :
    ¬ Peg0 pancakePegFun (mknt AddOpsNT) := by
  notPeg0FunStep AddOpsNT
attribute [local simp] notPeg0Fun_AddOpsNT

private theorem notPeg0Fun_ShiftOpsNT :
    ¬ Peg0 pancakePegFun (mknt ShiftOpsNT) := by
  notPeg0FunStep ShiftOpsNT
attribute [local simp] notPeg0Fun_ShiftOpsNT

private theorem notPeg0Fun_CmpOpsNT :
    ¬ Peg0 pancakePegFun (mknt CmpOpsNT) := by
  notPeg0FunStep CmpOpsNT
attribute [local simp] notPeg0Fun_CmpOpsNT

private theorem notPeg0Fun_EqOpsNT :
    ¬ Peg0 pancakePegFun (mknt EqOpsNT) := by
  notPeg0FunStep EqOpsNT
attribute [local simp] notPeg0Fun_EqOpsNT

private theorem notPeg0Fun_ShapeNT :
    ¬ Peg0 pancakePegFun (mknt ShapeNT) := by
  notPeg0FunStep ShapeNT
attribute [local simp] notPeg0Fun_ShapeNT

private theorem notPeg0Fun_ShapeCombNT :
    ¬ Peg0 pancakePegFun (mknt ShapeCombNT) := by
  notPeg0FunStep ShapeCombNT
attribute [local simp] notPeg0Fun_ShapeCombNT

private theorem notPeg0Fun_ShapedIdentNT :
    ¬ Peg0 pancakePegFun (mknt ShapedIdentNT) := by
  notPeg0FunStep ShapedIdentNT
attribute [local simp] notPeg0Fun_ShapedIdentNT

private theorem notPeg0Fun_RawStructNT :
    ¬ Peg0 pancakePegFun (mknt RawStructNT) := by
  notPeg0FunStep RawStructNT
attribute [local simp] notPeg0Fun_RawStructNT

private theorem notPeg0Fun_NmdFieldNT :
    ¬ Peg0 pancakePegFun (mknt NmdFieldNT) := by
  notPeg0FunStep NmdFieldNT
attribute [local simp] notPeg0Fun_NmdFieldNT

private theorem notPeg0Fun_NmdFieldListNT :
    ¬ Peg0 pancakePegFun (mknt NmdFieldListNT) := by
  notPeg0FunStep NmdFieldListNT
attribute [local simp] notPeg0Fun_NmdFieldListNT

private theorem notPeg0Fun_NmdStructNT :
    ¬ Peg0 pancakePegFun (mknt NmdStructNT) := by
  notPeg0FunStep NmdStructNT
attribute [local simp] notPeg0Fun_NmdStructNT

private theorem notPeg0Fun_EBaseNT :
    ¬ Peg0 pancakePegFun (mknt EBaseNT) := by
  notPeg0FunStep EBaseNT
attribute [local simp] notPeg0Fun_EBaseNT

private theorem notPeg0Fun_EFieldNT :
    ¬ Peg0 pancakePegFun (mknt EFieldNT) := by
  notPeg0FunStep EFieldNT
attribute [local simp] notPeg0Fun_EFieldNT

private theorem notPeg0Fun_ENotNT :
    ¬ Peg0 pancakePegFun (mknt ENotNT) := by
  notPeg0FunStep ENotNT
attribute [local simp] notPeg0Fun_ENotNT

private theorem notPeg0Fun_EMulNT :
    ¬ Peg0 pancakePegFun (mknt EMulNT) := by
  notPeg0FunStep EMulNT
attribute [local simp] notPeg0Fun_EMulNT

private theorem notPeg0Fun_EAddNT :
    ¬ Peg0 pancakePegFun (mknt EAddNT) := by
  notPeg0FunStep EAddNT
attribute [local simp] notPeg0Fun_EAddNT

private theorem notPeg0Fun_EShiftNT :
    ¬ Peg0 pancakePegFun (mknt EShiftNT) := by
  notPeg0FunStep EShiftNT
attribute [local simp] notPeg0Fun_EShiftNT

private theorem notPeg0Fun_EAndNT :
    ¬ Peg0 pancakePegFun (mknt EAndNT) := by
  notPeg0FunStep EAndNT
attribute [local simp] notPeg0Fun_EAndNT

private theorem notPeg0Fun_EXorNT :
    ¬ Peg0 pancakePegFun (mknt EXorNT) := by
  notPeg0FunStep EXorNT
attribute [local simp] notPeg0Fun_EXorNT

private theorem notPeg0Fun_EOrNT :
    ¬ Peg0 pancakePegFun (mknt EOrNT) := by
  notPeg0FunStep EOrNT
attribute [local simp] notPeg0Fun_EOrNT

private theorem notPeg0Fun_ELoad32NT :
    ¬ Peg0 pancakePegFun (mknt ELoad32NT) := by
  notPeg0FunStep ELoad32NT
attribute [local simp] notPeg0Fun_ELoad32NT

private theorem notPeg0Fun_ELoadByteNT :
    ¬ Peg0 pancakePegFun (mknt ELoadByteNT) := by
  notPeg0FunStep ELoadByteNT
attribute [local simp] notPeg0Fun_ELoadByteNT

private theorem notPeg0Fun_ELoadNT :
    ¬ Peg0 pancakePegFun (mknt ELoadNT) := by
  notPeg0FunStep ELoadNT
attribute [local simp] notPeg0Fun_ELoadNT

private theorem notPeg0Fun_ECmpNT :
    ¬ Peg0 pancakePegFun (mknt ECmpNT) := by
  notPeg0FunStep ECmpNT
attribute [local simp] notPeg0Fun_ECmpNT

private theorem notPeg0Fun_EEqNT :
    ¬ Peg0 pancakePegFun (mknt EEqNT) := by
  notPeg0FunStep EEqNT
attribute [local simp] notPeg0Fun_EEqNT

private theorem notPeg0Fun_EBoolAndNT :
    ¬ Peg0 pancakePegFun (mknt EBoolAndNT) := by
  notPeg0FunStep EBoolAndNT
attribute [local simp] notPeg0Fun_EBoolAndNT

private theorem notPeg0Fun_ExpNT :
    ¬ Peg0 pancakePegFun (mknt ExpNT) := by
  notPeg0FunStep ExpNT
attribute [local simp] notPeg0Fun_ExpNT

private theorem notPeg0Fun_ArgListNT :
    ¬ Peg0 pancakePegFun (mknt ArgListNT) := by
  notPeg0FunStep ArgListNT
attribute [local simp] notPeg0Fun_ArgListNT

private theorem notPeg0Fun_ReturnNT :
    ¬ Peg0 pancakePegFun (mknt ReturnNT) := by
  notPeg0FunStep ReturnNT
attribute [local simp] notPeg0Fun_ReturnNT

private theorem notPeg0Fun_ThrowNT :
    ¬ Peg0 pancakePegFun (mknt ThrowNT) := by
  notPeg0FunStep ThrowNT
attribute [local simp] notPeg0Fun_ThrowNT

private theorem notPeg0Fun_ExtCallNT :
    ¬ Peg0 pancakePegFun (mknt ExtCallNT) := by
  notPeg0FunStep ExtCallNT
attribute [local simp] notPeg0Fun_ExtCallNT

private theorem notPeg0Fun_HandleNT :
    ¬ Peg0 pancakePegFun (mknt HandleNT) := by
  notPeg0FunStep HandleNT
attribute [local simp] notPeg0Fun_HandleNT

private theorem notPeg0Fun_RetNT :
    ¬ Peg0 pancakePegFun (mknt RetNT) := by
  notPeg0FunStep RetNT
attribute [local simp] notPeg0Fun_RetNT

private theorem notPeg0Fun_RetCallNT :
    ¬ Peg0 pancakePegFun (mknt RetCallNT) := by
  notPeg0FunStep RetCallNT
attribute [local simp] notPeg0Fun_RetCallNT

private theorem notPeg0Fun_CallNT :
    ¬ Peg0 pancakePegFun (mknt CallNT) := by
  notPeg0FunStep CallNT
attribute [local simp] notPeg0Fun_CallNT

private theorem notPeg0Fun_WhileNT :
    ¬ Peg0 pancakePegFun (mknt WhileNT) := by
  notPeg0FunStep WhileNT
attribute [local simp] notPeg0Fun_WhileNT

private theorem notPeg0Fun_IfNT :
    ¬ Peg0 pancakePegFun (mknt IfNT) := by
  notPeg0FunStep IfNT
attribute [local simp] notPeg0Fun_IfNT

private theorem notPeg0Fun_StoreByteNT :
    ¬ Peg0 pancakePegFun (mknt StoreByteNT) := by
  notPeg0FunStep StoreByteNT
attribute [local simp] notPeg0Fun_StoreByteNT

private theorem notPeg0Fun_Store32NT :
    ¬ Peg0 pancakePegFun (mknt Store32NT) := by
  notPeg0FunStep Store32NT
attribute [local simp] notPeg0Fun_Store32NT

private theorem notPeg0Fun_StoreNT :
    ¬ Peg0 pancakePegFun (mknt StoreNT) := by
  notPeg0FunStep StoreNT
attribute [local simp] notPeg0Fun_StoreNT

private theorem notPeg0Fun_AssignNT :
    ¬ Peg0 pancakePegFun (mknt AssignNT) := by
  notPeg0FunStep AssignNT
attribute [local simp] notPeg0Fun_AssignNT

private theorem notPeg0Fun_SharedLoadByteNT :
    ¬ Peg0 pancakePegFun (mknt SharedLoadByteNT) := by
  notPeg0FunStep SharedLoadByteNT
attribute [local simp] notPeg0Fun_SharedLoadByteNT

private theorem notPeg0Fun_SharedLoad16NT :
    ¬ Peg0 pancakePegFun (mknt SharedLoad16NT) := by
  notPeg0FunStep SharedLoad16NT
attribute [local simp] notPeg0Fun_SharedLoad16NT

private theorem notPeg0Fun_SharedLoad32NT :
    ¬ Peg0 pancakePegFun (mknt SharedLoad32NT) := by
  notPeg0FunStep SharedLoad32NT
attribute [local simp] notPeg0Fun_SharedLoad32NT

private theorem notPeg0Fun_SharedLoadNT :
    ¬ Peg0 pancakePegFun (mknt SharedLoadNT) := by
  notPeg0FunStep SharedLoadNT
attribute [local simp] notPeg0Fun_SharedLoadNT

private theorem notPeg0Fun_SharedStoreByteNT :
    ¬ Peg0 pancakePegFun (mknt SharedStoreByteNT) := by
  notPeg0FunStep SharedStoreByteNT
attribute [local simp] notPeg0Fun_SharedStoreByteNT

private theorem notPeg0Fun_SharedStore16NT :
    ¬ Peg0 pancakePegFun (mknt SharedStore16NT) := by
  notPeg0FunStep SharedStore16NT
attribute [local simp] notPeg0Fun_SharedStore16NT

private theorem notPeg0Fun_SharedStore32NT :
    ¬ Peg0 pancakePegFun (mknt SharedStore32NT) := by
  notPeg0FunStep SharedStore32NT
attribute [local simp] notPeg0Fun_SharedStore32NT

private theorem notPeg0Fun_SharedStoreNT :
    ¬ Peg0 pancakePegFun (mknt SharedStoreNT) := by
  notPeg0FunStep SharedStoreNT
attribute [local simp] notPeg0Fun_SharedStoreNT

private theorem notPeg0Fun_DecNT :
    ¬ Peg0 pancakePegFun (mknt DecNT) := by
  notPeg0FunStep DecNT
attribute [local simp] notPeg0Fun_DecNT

private theorem notPeg0Fun_DecCallNT :
    ¬ Peg0 pancakePegFun (mknt DecCallNT) := by
  notPeg0FunStep DecCallNT
attribute [local simp] notPeg0Fun_DecCallNT

private theorem notPeg0Fun_StmtNT :
    ¬ Peg0 pancakePegFun (mknt StmtNT) := by
  notPeg0FunStep StmtNT
attribute [local simp] notPeg0Fun_StmtNT

private theorem notPeg0Fun_BlockNT :
    ¬ Peg0 pancakePegFun (mknt BlockNT) := by
  notPeg0FunStep BlockNT
attribute [local simp] notPeg0Fun_BlockNT

private theorem notPeg0Fun_ParamListNT :
    ¬ Peg0 pancakePegFun (mknt ParamListNT) := by
  notPeg0FunStep ParamListNT
attribute [local simp] notPeg0Fun_ParamListNT

private theorem notPeg0Fun_GlobalDecNT :
    ¬ Peg0 pancakePegFun (mknt GlobalDecNT) := by
  notPeg0FunStep GlobalDecNT
attribute [local simp] notPeg0Fun_GlobalDecNT

private theorem notPeg0Fun_FunNT :
    ¬ Peg0 pancakePegFun (mknt FunNT) := by
  notPeg0FunStep FunNT
attribute [local simp] notPeg0Fun_FunNT

private theorem notPeg0Fun_FieldNameListNT :
    ¬ Peg0 pancakePegFun (mknt FieldNameListNT) := by
  notPeg0FunStep FieldNameListNT
attribute [local simp] notPeg0Fun_FieldNameListNT

private theorem notPeg0Fun_StructNameNT :
    ¬ Peg0 pancakePegFun (mknt StructNameNT) := by
  notPeg0FunStep StructNameNT
attribute [local simp] notPeg0Fun_StructNameNT

private theorem notPeg0Fun_ExnDecNT :
    ¬ Peg0 pancakePegFun (mknt ExnDecNT) := by
  notPeg0FunStep ExnDecNT
attribute [local simp] notPeg0Fun_ExnDecNT

private theorem wfPegFun_AddOpsNT : WfPeg pancakePegFun (mknt AddOpsNT) := by
  wfPegFunStep AddOpsNT
attribute [local simp] wfPegFun_AddOpsNT

private theorem wfPegFun_ShiftOpsNT : WfPeg pancakePegFun (mknt ShiftOpsNT) := by
  wfPegFunStep ShiftOpsNT
attribute [local simp] wfPegFun_ShiftOpsNT

private theorem wfPegFun_CmpOpsNT : WfPeg pancakePegFun (mknt CmpOpsNT) := by
  wfPegFunStep CmpOpsNT
attribute [local simp] wfPegFun_CmpOpsNT

private theorem wfPegFun_EqOpsNT : WfPeg pancakePegFun (mknt EqOpsNT) := by
  wfPegFunStep EqOpsNT
attribute [local simp] wfPegFun_EqOpsNT

private theorem wfPegFun_ShapeNT : WfPeg pancakePegFun (mknt ShapeNT) := by
  wfPegFunStep ShapeNT
attribute [local simp] wfPegFun_ShapeNT

private theorem wfPegFun_ShapeCombNT :
    WfPeg pancakePegFun (mknt ShapeCombNT) := by
  wfPegFunStep ShapeCombNT
attribute [local simp] wfPegFun_ShapeCombNT

private theorem wfPegFun_ShapedIdentNT :
    WfPeg pancakePegFun (mknt ShapedIdentNT) := by
  wfPegFunStep ShapedIdentNT
attribute [local simp] wfPegFun_ShapedIdentNT

private theorem wfPegFun_RawStructNT :
    WfPeg pancakePegFun (mknt RawStructNT) := by
  wfPegFunStep RawStructNT
attribute [local simp] wfPegFun_RawStructNT

private theorem wfPegFun_NmdFieldNT :
    WfPeg pancakePegFun (mknt NmdFieldNT) := by
  wfPegFunStep NmdFieldNT
attribute [local simp] wfPegFun_NmdFieldNT

private theorem wfPegFun_NmdFieldListNT :
    WfPeg pancakePegFun (mknt NmdFieldListNT) := by
  wfPegFunStep NmdFieldListNT
attribute [local simp] wfPegFun_NmdFieldListNT

private theorem wfPegFun_NmdStructNT :
    WfPeg pancakePegFun (mknt NmdStructNT) := by
  wfPegFunStep NmdStructNT
attribute [local simp] wfPegFun_NmdStructNT

private theorem wfPegFun_EBaseNT : WfPeg pancakePegFun (mknt EBaseNT) := by
  wfPegFunStep EBaseNT
attribute [local simp] wfPegFun_EBaseNT

private theorem wfPegFun_EFieldNT : WfPeg pancakePegFun (mknt EFieldNT) := by
  wfPegFunStep EFieldNT
attribute [local simp] wfPegFun_EFieldNT

private theorem wfPegFun_ENotNT : WfPeg pancakePegFun (mknt ENotNT) := by
  wfPegFunStep ENotNT
attribute [local simp] wfPegFun_ENotNT

private theorem wfPegFun_EMulNT : WfPeg pancakePegFun (mknt EMulNT) := by
  wfPegFunStep EMulNT
attribute [local simp] wfPegFun_EMulNT

private theorem wfPegFun_EAddNT : WfPeg pancakePegFun (mknt EAddNT) := by
  wfPegFunStep EAddNT
attribute [local simp] wfPegFun_EAddNT

private theorem wfPegFun_EShiftNT : WfPeg pancakePegFun (mknt EShiftNT) := by
  wfPegFunStep EShiftNT
attribute [local simp] wfPegFun_EShiftNT

private theorem wfPegFun_EAndNT : WfPeg pancakePegFun (mknt EAndNT) := by
  wfPegFunStep EAndNT
attribute [local simp] wfPegFun_EAndNT

private theorem wfPegFun_EXorNT : WfPeg pancakePegFun (mknt EXorNT) := by
  wfPegFunStep EXorNT
attribute [local simp] wfPegFun_EXorNT

private theorem wfPegFun_EOrNT : WfPeg pancakePegFun (mknt EOrNT) := by
  wfPegFunStep EOrNT
attribute [local simp] wfPegFun_EOrNT

private theorem wfPegFun_ELoad32NT :
    WfPeg pancakePegFun (mknt ELoad32NT) := by
  wfPegFunStep ELoad32NT
attribute [local simp] wfPegFun_ELoad32NT

private theorem wfPegFun_ELoadByteNT :
    WfPeg pancakePegFun (mknt ELoadByteNT) := by
  wfPegFunStep ELoadByteNT
attribute [local simp] wfPegFun_ELoadByteNT

private theorem wfPegFun_ELoadNT : WfPeg pancakePegFun (mknt ELoadNT) := by
  wfPegFunStep ELoadNT
attribute [local simp] wfPegFun_ELoadNT

private theorem wfPegFun_ECmpNT : WfPeg pancakePegFun (mknt ECmpNT) := by
  wfPegFunStep ECmpNT
attribute [local simp] wfPegFun_ECmpNT

private theorem wfPegFun_EEqNT : WfPeg pancakePegFun (mknt EEqNT) := by
  wfPegFunStep EEqNT
attribute [local simp] wfPegFun_EEqNT

private theorem wfPegFun_EBoolAndNT :
    WfPeg pancakePegFun (mknt EBoolAndNT) := by
  wfPegFunStep EBoolAndNT
attribute [local simp] wfPegFun_EBoolAndNT

private theorem wfPegFun_ExpNT : WfPeg pancakePegFun (mknt ExpNT) := by
  wfPegFunStep ExpNT
attribute [local simp] wfPegFun_ExpNT

private theorem wfPegFun_ArgListNT : WfPeg pancakePegFun (mknt ArgListNT) := by
  wfPegFunStep ArgListNT
attribute [local simp] wfPegFun_ArgListNT

private theorem wfPegFun_ReturnNT : WfPeg pancakePegFun (mknt ReturnNT) := by
  wfPegFunStep ReturnNT
attribute [local simp] wfPegFun_ReturnNT

private theorem wfPegFun_ThrowNT : WfPeg pancakePegFun (mknt ThrowNT) := by
  wfPegFunStep ThrowNT
attribute [local simp] wfPegFun_ThrowNT

private theorem wfPegFun_ExtCallNT : WfPeg pancakePegFun (mknt ExtCallNT) := by
  wfPegFunStep ExtCallNT
attribute [local simp] wfPegFun_ExtCallNT

private theorem wfPegFun_HandleNT : WfPeg pancakePegFun (mknt HandleNT) := by
  wfPegFunStep HandleNT
attribute [local simp] wfPegFun_HandleNT

private theorem wfPegFun_RetNT : WfPeg pancakePegFun (mknt RetNT) := by
  wfPegFunStep RetNT
attribute [local simp] wfPegFun_RetNT

private theorem wfPegFun_RetCallNT : WfPeg pancakePegFun (mknt RetCallNT) := by
  wfPegFunStep RetCallNT
attribute [local simp] wfPegFun_RetCallNT

private theorem wfPegFun_CallNT : WfPeg pancakePegFun (mknt CallNT) := by
  wfPegFunStep CallNT
attribute [local simp] wfPegFun_CallNT

private theorem wfPegFun_WhileNT : WfPeg pancakePegFun (mknt WhileNT) := by
  wfPegFunStep WhileNT
attribute [local simp] wfPegFun_WhileNT

private theorem wfPegFun_IfNT : WfPeg pancakePegFun (mknt IfNT) := by
  wfPegFunStep IfNT
attribute [local simp] wfPegFun_IfNT

private theorem wfPegFun_StoreByteNT :
    WfPeg pancakePegFun (mknt StoreByteNT) := by
  wfPegFunStep StoreByteNT
attribute [local simp] wfPegFun_StoreByteNT

private theorem wfPegFun_Store32NT : WfPeg pancakePegFun (mknt Store32NT) := by
  wfPegFunStep Store32NT
attribute [local simp] wfPegFun_Store32NT

private theorem wfPegFun_StoreNT : WfPeg pancakePegFun (mknt StoreNT) := by
  wfPegFunStep StoreNT
attribute [local simp] wfPegFun_StoreNT

private theorem wfPegFun_AssignNT : WfPeg pancakePegFun (mknt AssignNT) := by
  wfPegFunStep AssignNT
attribute [local simp] wfPegFun_AssignNT

private theorem wfPegFun_SharedLoadByteNT :
    WfPeg pancakePegFun (mknt SharedLoadByteNT) := by
  wfPegFunStep SharedLoadByteNT
attribute [local simp] wfPegFun_SharedLoadByteNT

private theorem wfPegFun_SharedLoad16NT :
    WfPeg pancakePegFun (mknt SharedLoad16NT) := by
  wfPegFunStep SharedLoad16NT
attribute [local simp] wfPegFun_SharedLoad16NT

private theorem wfPegFun_SharedLoad32NT :
    WfPeg pancakePegFun (mknt SharedLoad32NT) := by
  wfPegFunStep SharedLoad32NT
attribute [local simp] wfPegFun_SharedLoad32NT

private theorem wfPegFun_SharedLoadNT :
    WfPeg pancakePegFun (mknt SharedLoadNT) := by
  wfPegFunStep SharedLoadNT
attribute [local simp] wfPegFun_SharedLoadNT

private theorem wfPegFun_SharedStoreByteNT :
    WfPeg pancakePegFun (mknt SharedStoreByteNT) := by
  wfPegFunStep SharedStoreByteNT
attribute [local simp] wfPegFun_SharedStoreByteNT

private theorem wfPegFun_SharedStore16NT :
    WfPeg pancakePegFun (mknt SharedStore16NT) := by
  wfPegFunStep SharedStore16NT
attribute [local simp] wfPegFun_SharedStore16NT

private theorem wfPegFun_SharedStore32NT :
    WfPeg pancakePegFun (mknt SharedStore32NT) := by
  wfPegFunStep SharedStore32NT
attribute [local simp] wfPegFun_SharedStore32NT

private theorem wfPegFun_SharedStoreNT :
    WfPeg pancakePegFun (mknt SharedStoreNT) := by
  wfPegFunStep SharedStoreNT
attribute [local simp] wfPegFun_SharedStoreNT

private theorem wfPegFun_DecNT : WfPeg pancakePegFun (mknt DecNT) := by
  wfPegFunStep DecNT
attribute [local simp] wfPegFun_DecNT

private theorem wfPegFun_DecCallNT : WfPeg pancakePegFun (mknt DecCallNT) := by
  wfPegFunStep DecCallNT
attribute [local simp] wfPegFun_DecCallNT

private theorem wfPegFun_StmtNT : WfPeg pancakePegFun (mknt StmtNT) := by
  wfPegFunStep StmtNT
attribute [local simp] wfPegFun_StmtNT

private theorem wfPegFun_BlockNT : WfPeg pancakePegFun (mknt BlockNT) := by
  wfPegFunStep BlockNT
attribute [local simp] wfPegFun_BlockNT

private theorem wfPegFun_ParamListNT :
    WfPeg pancakePegFun (mknt ParamListNT) := by
  wfPegFunStep ParamListNT
attribute [local simp] wfPegFun_ParamListNT

private theorem wfPegFun_GlobalDecNT :
    WfPeg pancakePegFun (mknt GlobalDecNT) := by
  wfPegFunStep GlobalDecNT
attribute [local simp] wfPegFun_GlobalDecNT

private theorem wfPegFun_FunNT : WfPeg pancakePegFun (mknt FunNT) := by
  wfPegFunStep FunNT
attribute [local simp] wfPegFun_FunNT

private theorem wfPegFun_FieldNameListNT :
    WfPeg pancakePegFun (mknt FieldNameListNT) := by
  wfPegFunStep FieldNameListNT
attribute [local simp] wfPegFun_FieldNameListNT

private theorem wfPegFun_StructNameNT :
    WfPeg pancakePegFun (mknt StructNameNT) := by
  wfPegFunStep StructNameNT
attribute [local simp] wfPegFun_StructNameNT

private theorem wfPegFun_ExnDecNT : WfPeg pancakePegFun (mknt ExnDecNT) := by
  wfPegFunStep ExnDecNT
attribute [local simp] wfPegFun_ExnDecNT

private theorem wfPegFun_ProgNT : WfPeg pancakePegFun (mknt ProgNT) := by
  wfPegFunStep ProgNT
attribute [local simp] wfPegFun_ProgNT

/-- Original `pancake_wfpeg_FunNT_thm` (`panPEGScript.sml:762`): the grammar
    with `start := mknt FunNT` is well formed on every remaining Pancake
    nonterminal. -/
@[hol "cakeml/pancake/parser/panPEGScript.sml" "pancake_wfpeg_FunNT_thm"]
theorem pancake_wfpeg_FunNT_thm :
    WfPeg { pancakePeg with start := mknt FunNT } (mknt ProgNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt ExnDecNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt StructNameNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt FieldNameListNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt FunNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt GlobalDecNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt ParamListNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt BlockNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt StmtNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt DecCallNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt DecNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt SharedStoreNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt SharedStore32NT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt SharedStore16NT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt SharedStoreByteNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt SharedLoadNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt SharedLoad32NT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt SharedLoad16NT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt SharedLoadByteNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt AssignNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt StoreNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt Store32NT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt StoreByteNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt IfNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt WhileNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt CallNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt RetCallNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt RetNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt HandleNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt ExtCallNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt ThrowNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt ReturnNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt ArgListNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt ExpNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt EBoolAndNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt EEqNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt ECmpNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt ELoadNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt ELoadByteNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt ELoad32NT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt EOrNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt EXorNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt EAndNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt EShiftNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt EAddNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt EMulNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt ENotNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt EFieldNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt EBaseNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt NmdStructNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt NmdFieldListNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt NmdFieldNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt RawStructNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt ShapedIdentNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt ShapeCombNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt ShapeNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt EqOpsNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt CmpOpsNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt ShiftOpsNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt AddOpsNT) ∧
    WfPeg { pancakePeg with start := mknt FunNT } (mknt MulOpsNT) := by
  simp

end Flapjack.Pancake.Parser
