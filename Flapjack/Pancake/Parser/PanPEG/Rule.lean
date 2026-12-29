module

public import Flapjack.Pancake.Parser.PanPEG.Applied

@[expose] public section

/-! Flapjack infrastructure: direct rule lookup for the executable Pancake PEG
runner. It has no standalone HOL original; `pancakeRule_lookup_eq` relates it to
the tagged `pancakePeg.rules.lookup` through `pancake_peg_applied`. -/

namespace Flapjack.Pancake.Parser

open Flapjack.Basis.Pure.MlString
open Flapjack.Misc.Location
open Flapjack.Misc.Peg
open Flapjack.Misc.Grammar
open PancakeNT

/-- Direct rule dispatch for the Pancake grammar, in datatype order. -/
def pancakeRule (n : PancakeNT) :
    PegSym Token PancakeNT (List (ParseTree Token PancakeNT Locs))
      (List HolChar) :=
  match n with
  | TopDecListNT => choicel [
      .not (.any (fun _ : Token × Locs => mksubtree TopDecListNT []))
        (mksubtree TopDecListNT []),
      seql [mknt FunNT, mknt TopDecListNT] (mksubtree TopDecListNT),
      seql [mknt GlobalDecNT, mknt TopDecListNT] (mksubtree TopDecListNT),
      seql [mknt ExnDecNT, mknt TopDecListNT] (mksubtree TopDecListNT),
      seql [mknt StructNameNT, mknt TopDecListNT] (mksubtree TopDecListNT),
      seql [keepAnnot, mknt TopDecListNT] (mksubtree TopDecListNT)]
  | StructNameNT => seql [consumeKw .namedK, keepIdent,
      consumeTok .lCurT, mknt FieldNameListNT, consumeTok .rCurT]
      (mksubtree StructNameNT)
  | FieldNameListNT => seql [mknt ShapedIdentNT,
      .rpt (seql [consumeTok .commaT, mknt ShapedIdentNT] id) List.flatten]
      (mksubtree FieldNameListNT)
  | FunNT => seql [tryDefault (keepKw .inlineK) .noinlineT,
      tryDefault (keepKw .exportK) .staticT,
      consumeKw .funK,
      mknt ShapedIdentNT,
      consumeTok .lParT,
      choicel [mknt ParamListNT, .empty (mksubtree ParamListNT [])],
      consumeTok .rParT,
      consumeTok .lCurT,
      tryProgNT]
      (mksubtree FunNT)
  | ParamListNT => seql [mknt ShapedIdentNT,
      .rpt (seql [consumeTok .commaT, mknt ShapedIdentNT] id) List.flatten]
      (mksubtree ParamListNT)
  | ProgNT => choicel [
      seql [mknt BlockNT, mknt ProgNT] (mksubtree ProgNT),
      seql [mknt DecCallNT, tryProgNT] (mksubtree DecCallNT),
      seql [mknt DecNT, tryProgNT] (mksubtree DecNT),
      seql [keepAnnot, mknt ProgNT] (mksubtree ProgNT),
      seql [mknt StmtNT, consumeTok .semiT, mknt ProgNT] (mksubtree ProgNT),
      consumeTok .rCurT]
  | BlockNT => choicel [mknt HandleNT, mknt IfNT, mknt WhileNT]
  | StmtNT => choicel [keepKw .skipK,
      mknt CallNT,
      mknt AssignNT, mknt StoreNT,
      mknt StoreByteNT,
      mknt Store32NT,
      mknt SharedLoadByteNT,
      mknt SharedLoad16NT,
      mknt SharedLoad32NT,
      mknt SharedLoadNT,
      mknt SharedStoreByteNT,
      mknt SharedStore16NT,
      mknt SharedStore32NT,
      mknt SharedStoreNT,
      keepKw .brK, keepKw .contK,
      mknt ExtCallNT,
      mknt ThrowNT, mknt RetCallNT, mknt ReturnNT,
      keepKw .ticK,
      seql [consumeTok .lCurT, tryProgNT] id]
  | DecCallNT => seql [consumeKw .varK, mknt ShapedIdentNT,
      consumeTok .assignT, keepIdent,
      consumeTok .lParT, tryPeg (mknt ArgListNT),
      consumeTok .rParT, consumeTok .semiT]
      (mksubtree DecCallNT)
  | DecNT => seql [consumeKw .varK, mknt ShapedIdentNT,
      consumeTok .assignT, mknt ExpNT, consumeTok .semiT]
      (mksubtree DecNT)
  | GlobalDecNT => seql [consumeKw .varK, mknt ShapedIdentNT,
      consumeTok .assignT, mknt ExpNT, consumeTok .semiT]
      (mksubtree GlobalDecNT)
  | ExnDecNT => seql [consumeKw .exceptionK, keepIdent,
      consumeTok .colonT, mknt ShapeNT, consumeTok .semiT]
      (mksubtree ExnDecNT)
  | AssignNT => seql [keepIdent, consumeTok .assignT, mknt ExpNT]
      (mksubtree AssignNT)
  | StoreNT => seql [consumeKw .stK, mknt ExpNT,
      consumeTok .commaT, mknt ExpNT] (mksubtree StoreNT)
  | StoreByteNT => seql [consumeKw .st8K, mknt ExpNT,
      consumeTok .commaT, mknt ExpNT] (mksubtree StoreByteNT)
  | Store32NT => seql [consumeKw .st32K, mknt ExpNT,
      consumeTok .commaT, mknt ExpNT] (mksubtree Store32NT)
  | IfNT => seql [consumeKw .ifK, mknt ExpNT, consumeTok .lCurT,
      tryProgNT,
      tryDefault (seql [consumeKw .elseK, consumeTok .lCurT, tryProgNT] id)
        (.keywordT .skipK)]
      (mksubtree IfNT)
  | WhileNT => seql [consumeKw .whileK, mknt ExpNT,
      consumeTok .lCurT, tryProgNT] (mksubtree WhileNT)
  | CallNT => seql [tryDefault (choicel [keepKw .retK, mknt RetNT])
        .notT,
      keepIdent,
      consumeTok .lParT, tryDefault (mknt ArgListNT) .notT,
      consumeTok .rParT]
      (mksubtree CallNT)
  | RetNT => seql [keepIdent, consumeTok .assignT]
      (mksubtree RetNT)
  | HandleNT => seql [consumeKw .tryK,
      tryDefault (mknt RetNT) .notT,
      keepIdent,
      consumeTok .lParT, tryDefault (mknt ArgListNT) .notT,
      consumeTok .rParT,
      consumeKw .catchK,
      keepIdent,
      consumeTok .arrowT,
      keepIdent,
      consumeTok .lCurT, tryProgNT]
      (mksubtree HandleNT)
  | ExtCallNT => seql [keepFfiIdent,
      consumeTok .lParT, mknt ExpNT,
      consumeTok .commaT, mknt ExpNT,
      consumeTok .commaT, mknt ExpNT,
      consumeTok .commaT, mknt ExpNT,
      consumeTok .rParT]
      (mksubtree ExtCallNT)
  | ThrowNT => seql [consumeKw .throwK, keepIdent, mknt ExpNT]
      (mksubtree ThrowNT)
  | ReturnNT => seql [consumeKw .retK, mknt ExpNT]
      (mksubtree ReturnNT)
  | RetCallNT => seql [consumeKw .retK, keepIdent,
      consumeTok .lParT, tryPeg (mknt ArgListNT),
      consumeTok .rParT]
      (mksubtree RetCallNT)
  | ArgListNT => seql [mknt ExpNT,
      .rpt (seql [consumeTok .commaT, mknt ExpNT] id) List.flatten]
      (mksubtree ArgListNT)
  | ExpNT => seql [mknt EBoolAndNT,
      .rpt (seql [consumeTok .boolOrT, mknt EBoolAndNT] id) List.flatten]
      (mksubtree ExpNT)
  | EBoolAndNT => seql [mknt EEqNT,
      .rpt (seql [consumeTok .boolAndT, mknt EEqNT] id) List.flatten]
      (mksubtree EBoolAndNT)
  | EEqNT => seql [mknt ECmpNT,
      tryPeg (seql [mknt EqOpsNT, mknt ECmpNT] id)]
      (mksubtree EEqNT)
  | ECmpNT => seql [mknt ELoadNT,
      tryPeg (seql [mknt CmpOpsNT, mknt ELoadNT] id)]
      (mksubtree ECmpNT)
  | ELoadNT => choicel [
      seql [consumeKw .ldsK, mknt ShapeNT, mknt ELoadByteNT]
        (mksubtree ELoadNT),
      mknt ELoadByteNT]
  | ELoadByteNT => choicel [
      seql [consumeKw .ld8K, mknt ELoad32NT] (mksubtree ELoadByteNT),
      mknt ELoad32NT]
  | ELoad32NT => choicel [
      seql [consumeKw .ld32K, mknt EOrNT] (mksubtree ELoad32NT),
      mknt EOrNT]
  | EOrNT => seql [mknt EXorNT,
      .rpt (seql [keepTok .orT, mknt EXorNT] id) List.flatten]
      (mksubtree EOrNT)
  | EXorNT => seql [mknt EAndNT,
      .rpt (seql [keepTok .xorT, mknt EAndNT] id) List.flatten]
      (mksubtree EXorNT)
  | EAndNT => seql [mknt EShiftNT,
      .rpt (seql [keepTok .andT, mknt EShiftNT] id) List.flatten]
      (mksubtree EAndNT)
  | EShiftNT => seql [mknt EAddNT,
      .rpt (seql [mknt ShiftOpsNT, mknt EAddNT] id) List.flatten]
      (mksubtree EShiftNT)
  | EAddNT => seql [mknt EMulNT,
      .rpt (seql [mknt AddOpsNT, mknt EMulNT] id) List.flatten]
      (mksubtree EAddNT)
  | EMulNT => seql [mknt ENotNT,
      .rpt (seql [mknt MulOpsNT, mknt ENotNT] id) List.flatten]
      (mksubtree EMulNT)
  | ENotNT => seql [tryPeg (keepTok .notT), mknt EFieldNT]
      (mksubtree ENotNT)
  | EFieldNT => seql [mknt EBaseNT,
      .rpt (seql [consumeTok .dotT,
        choicel [keepNat, keepIdent]] id) List.flatten]
      (mksubtree EFieldNT)
  | EBaseNT => choicel [
      seql [consumeTok .lParT, mknt ExpNT, consumeTok .rParT] id,
      keepKw .trueK, keepKw .falseK,
      mknt RawStructNT, mknt NmdStructNT,
      keepKw .baseK, keepKw .biwK, keepKw .topK,
      keepInt, keepIdent]
  | RawStructNT => seql [consumeTok .lessT, mknt ArgListNT,
      consumeTok .greaterT] (mksubtree RawStructNT)
  | NmdStructNT => seql [keepIdent, consumeTok .lessT,
      mknt NmdFieldListNT, consumeTok .greaterT]
      (mksubtree NmdStructNT)
  | NmdFieldListNT => seql [mknt NmdFieldNT,
      .rpt (seql [consumeTok .commaT, mknt NmdFieldNT] id) List.flatten]
      (mksubtree NmdFieldListNT)
  | NmdFieldNT => seql [keepIdent,
      consumeTok .assignT,
      mknt ExpNT]
      (mksubtree NmdFieldNT)
  | ShapedIdentNT => choicel [
      seql [mknt ShapeNT, keepIdent] id,
      seql [.empty (mkleaf (α := Token) (β := PancakeNT) (loc := Locs)
          (.defaultShT, unknownLoc)), keepIdent] id]
  | ShapeNT => choicel [keepInt,
      seql [consumeTok .lCurT, mknt ShapeCombNT, consumeTok .rCurT] id,
      keepIdent]
  | ShapeCombNT => seql [mknt ShapeNT,
      .rpt (.seq (consumeTok .commaT) (mknt ShapeNT) (fun _ b => b))
        List.flatten]
      (mksubtree ShapeCombNT)
  | EqOpsNT => choicel [keepTok .eqT, keepTok .neqT]
  | CmpOpsNT => choicel [keepTok .lessT, keepTok .geqT,
      keepTok .greaterT, keepTok .leqT, keepTok .lowerT, keepTok .higherT,
      keepTok .higheqT, keepTok .loweqT]
  | ShiftOpsNT => choicel [keepTok .lslT, keepTok .lsrT,
      keepTok .asrT, keepTok .rorT]
  | AddOpsNT => choicel [keepTok .plusT, keepTok .minusT]
  | MulOpsNT => keepTok .starT
  | SharedLoadNT => seql [consumeTok .notT, consumeKw .ldwK,
      keepIdent, consumeTok .commaT, mknt ExpNT]
      (mksubtree SharedLoadNT)
  | SharedLoadByteNT => seql [consumeTok .notT, consumeKw .ld8K,
      keepIdent, consumeTok .commaT, mknt ExpNT]
      (mksubtree SharedLoadByteNT)
  | SharedLoad16NT => seql [consumeTok .notT, consumeKw .ld16K,
      keepIdent, consumeTok .commaT, mknt ExpNT]
      (mksubtree SharedLoad16NT)
  | SharedLoad32NT => seql [consumeTok .notT, consumeKw .ld32K,
      keepIdent, consumeTok .commaT, mknt ExpNT]
      (mksubtree SharedLoad32NT)
  | SharedStoreNT => seql [consumeTok .notT, consumeKw .stwK,
      mknt ExpNT, consumeTok .commaT, mknt ExpNT]
      (mksubtree SharedStoreNT)
  | SharedStoreByteNT => seql [consumeTok .notT, consumeKw .st8K,
      mknt ExpNT, consumeTok .commaT, mknt ExpNT]
      (mksubtree SharedStoreByteNT)
  | SharedStore16NT => seql [consumeTok .notT, consumeKw .st16K,
      mknt ExpNT, consumeTok .commaT, mknt ExpNT]
      (mksubtree SharedStore16NT)
  | SharedStore32NT => seql [consumeTok .notT, consumeKw .st32K,
      mknt ExpNT, consumeTok .commaT, mknt ExpNT]
      (mksubtree SharedStore32NT)

/-- Direct lookup view of the Pancake grammar's rule map. -/
def pancakeRuleSym :
    Sum PancakeNT Nat → Option
      (PegSym Token PancakeNT (List (ParseTree Token PancakeNT Locs))
        (List HolChar))
  | .inl n => some (pancakeRule n)
  | .inr _ => none

private theorem lookup_of_holFapply_of_dom {α β : Type} [Nonempty β]
    {f : HolFiniteMapExact α β} {x : α} {v : β}
    (hdom : x ∈ f.dom) (h : holFapply f x = v) :
    f.lookup x = some v := by
  have hne : f.lookup x ≠ none := hdom
  cases hl : f.lookup x with
  | none => exact absurd hl hne
  | some w =>
      simp only [holFapply, hl] at h
      rw [h]

private theorem inl_mem_dom (n : PancakeNT) :
    (Sum.inl n : Sum PancakeNT Nat) ∈ pancakePeg.rules.dom := by
  rw [FDOM_pancake_peg]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq]
  cases n
  all_goals simp

private theorem lookup_inr (k : Nat) :
    pancakePeg.rules.lookup (Sum.inr k) = none := by
  have hnot : (Sum.inr k : Sum PancakeNT Nat) ∉ pancakePeg.rules.dom := by
    rw [FDOM_pancake_peg]
    simp
  by_contra hne
  exact hnot hne

/-- Flapjack infrastructure: the direct rule dispatch agrees with the tagged
grammar's rule lookup. -/
theorem pancakeRule_lookup_eq (n : PancakeNT) :
    pancakePeg.rules.lookup (Sum.inl n) = some (pancakeRule n) := by
  apply lookup_of_holFapply_of_dom (inl_mem_dom n)
  have h := pancake_peg_applied
  cases n
  all_goals simp only [pancakeRule]
  all_goals simp_all

/-- Flapjack infrastructure: the direct rule dispatch as a total lookup agrees
with the tagged grammar's rule lookup on every key. -/
theorem pancakeRuleSym_eq :
    pancakeRuleSym = fun key => pancakePeg.rules.lookup key := by
  funext key
  cases key with
  | inl n => exact (pancakeRule_lookup_eq n).symm
  | inr k => exact (lookup_inr k).symm

end Flapjack.Pancake.Parser
