module

public import Flapjack.Compiler.Backend.WordInst

@[expose] public section

/-!
# `word_inst`: the original `pmatch` equations

Counterparts of the `*_pmatch` theorems in `cakeml/compiler/backend/word_instScript.sml`:
each restates the definition's clause list as one `match` over the scrutinee, with
the same clause order and the same right-hand sides as the HOL `PMATCH`.
-/

namespace Flapjack.Compiler.Backend.WordInst
open Flapjack Flapjack.Compiler.Encoders.Asm

/-- Original `convert_sub_pmatch`: the three `convert_sub` clauses as one match. -/
@[hol "cakeml/compiler/backend/word_instScript.sml" "convert_sub_pmatch"
  (words_as_type_indexed_bitvec)]
theorem convertSub_pmatch {width : Nat} [NeZero width]
    (ls : List (WordLangExpHOL (BitVec width))) :
    convertSub ls =
      match ls with
      | [.const w1, .const w2] => .const (w1 - w2)
      | [x, .const w] => .op .add [.const (-w), x]
      | ls => .op .sub ls := by
  rfl

/-- Original `op_consts_pmatch`: `And` folds to all ones, every other operator to
zero. -/
@[hol "cakeml/compiler/backend/word_instScript.sml" "op_consts_pmatch"
  (words_as_type_indexed_bitvec)]
theorem opConsts_pmatch {width : Nat} [NeZero width] (op : BinOp) :
    opConsts op =
      (match op with
        | .and => .const (~~~(0 : BitVec width))
        | _ => .const (0 : BitVec width)) := by
  rfl

/-- Original `pull_exp_pmatch`: the `pull_exp` clauses as one match. -/
@[hol "cakeml/compiler/backend/word_instScript.sml" "pull_exp_pmatch"
  (words_as_type_indexed_bitvec)]
theorem pullExp_pmatch {width : Nat} [NeZero width]
    (expression : WordLangExpHOL (BitVec width)) :
    pullExp expression =
      match expression with
      | .op .sub ls => convertSub (ls.map pullExp)
      | .op op [] => opConsts op
      | .op _ [x] => pullExp x
      | .op op ls => optimizeConsts op (pullOps op (ls.map pullExp) [])
      | .load exp => .load (pullExp exp)
      | .shift shift exp nexp => .shift shift (pullExp exp) (pullExp nexp)
      | exp => exp := by
  cases expression with
  | op op ls =>
      cases op
      all_goals cases ls with
        | nil => simp [pullExp]
        | cons x rest =>
            cases rest with
            | nil => simp [pullExp]
            | cons y ys => simp [pullExp]
  | var v => simp [pullExp]
  | load exp => simp [pullExp]
  | shift shift exp nexp => simp [pullExp]
  | const w => simp [pullExp]
  | lookup storeName => simp [pullExp]

/-- Original `is_Lookup_CurrHeap_pmatch`: exactly the `Lookup CurrHeap` shape. -/
@[hol "cakeml/compiler/backend/word_instScript.sml" "is_Lookup_CurrHeap_pmatch"
  (words_as_type_indexed_bitvec)]
theorem isLookupCurrHeap_pmatch {width : Nat} [NeZero width]
    (expression : WordLangExpHOL (BitVec width)) :
    isLookupCurrHeap expression =
      (match expression with | .lookup .currHeap => true | _ => false) := by
  rfl

/-- Original `inst_select_exp_pmatch`: the expression selector clauses as one
match, including the nested `Op Add [exp'; Const w]` load case and the nested
constant case of the binary-operator arm. -/
@[hol "cakeml/compiler/backend/word_instScript.sml" "inst_select_exp_pmatch"
  (words_as_type_indexed_bitvec)]
theorem instSelectExp_pmatch {width : Nat} [NeZero width] (c : AsmConfigExact width)
    (tar temp : Nat) (expression : WordLangExpHOL (BitVec width)) :
    instSelectExp c tar temp expression =
      match expression with
      | .load (.op .add [exp', .const w]) =>
          if addrOffsetOk c w then
            let prog := instSelectExp c temp temp exp'
            .seq prog (.inst (.mem .load tar (.addr temp w)))
          else
            let prog := instSelectExp c temp temp (.op .add [exp', .const w])
            .seq prog (.inst (.mem .load tar (.addr temp 0)))
      | .load exp =>
          let prog := instSelectExp c temp temp exp
          .seq prog (.inst (.mem .load tar (.addr temp 0)))
      | .const w => .inst (.const tar w)
      | .var v => .move 0 [(tar, v)]
      | .lookup storeName => .get tar storeName
      | .op op [e1, e2] =>
          if isLookupCurrHeap e2 then
            let p1 := instSelectExp c temp temp e1
            .seq p1 (.opCurrHeap op tar temp)
          else if isLookupCurrHeap e1 ∧ op ≠ .sub then
            let p2 := instSelectExp c temp temp e2
            .seq p2 (.opCurrHeap op tar temp)
          else
            match e2 with
            | .const w =>
                if c.validImm (.inl op) w then
                  .seq (instSelectExp c temp temp e1)
                    (.inst (.arith (.binop op tar temp (.imm w))))
                else if op = .add ∧ c.validImm (.inl .sub) (-w) then
                  .seq (instSelectExp c temp temp e1)
                    (.inst (.arith (.binop .sub tar temp (.imm (-w)))))
                else
                  let p2 : WordLangProgHOL (BitVec width) := .inst (.const (temp + 1) w)
                  .seq (instSelectExp c temp temp e1)
                    (.seq p2 (.inst (.arith (.binop op tar temp (.reg (temp + 1))))))
            | _ =>
                let p2 := instSelectExp c (temp + 1) (temp + 1) e2
                .seq (instSelectExp c temp temp e1)
                  (.seq p2 (.inst (.arith (.binop op tar temp (.reg (temp + 1))))))
      | .shift sh exp e1 =>
          match e1 with
          | .const shiftLen =>
              let n := shiftLen.toNat
              if n < width then
                let prog := instSelectExp c temp temp exp
                if n = 0 then .seq prog (.move 0 [(tar, temp)])
                else .seq prog (.inst (.arith (.shift sh tar temp (.imm (BitVec.ofNat width n)))))
              else .inst (.const tar 0)
          | _ =>
              let p := instSelectExp c temp temp exp
              let p1 := instSelectExp c (temp + 1) (temp + 1) e1
              .seq p (.seq p1 (.inst (.arith (.shift sh tar temp (.reg (temp + 1))))))
      | _ => .skip := by
  cases expression with
  | load exp =>
      cases exp with
      | op op args =>
          cases op
          all_goals cases args with
            | nil => simp [instSelectExp]
            | cons x rest =>
                cases rest with
                | nil => simp [instSelectExp]
                | cons y ys =>
                    cases ys with
                    | nil =>
                        cases y with
                        | const w => simp [instSelectExp]
                        | _ => simp [instSelectExp]
                    | cons z zs => simp [instSelectExp]
      | _ => simp [instSelectExp]
  | op op args =>
      cases args with
      | nil => simp [instSelectExp]
      | cons x rest =>
          cases rest with
          | nil => simp [instSelectExp]
          | cons y ys =>
              cases ys with
              | nil =>
                  cases y with
                  | const w => simp [instSelectExp]
                  | _ => simp [instSelectExp]
              | cons z zs => simp [instSelectExp]
  | shift sh exp e1 =>
      cases e1 with
      | const shiftLen => simp [instSelectExp]
      | _ => simp [instSelectExp]
  | var v => simp [instSelectExp]
  | const w => simp [instSelectExp]
  | lookup storeName => simp [instSelectExp]

/-- Original `inst_select_pmatch`: the program selector clauses as one match. -/
@[hol "cakeml/compiler/backend/word_instScript.sml" "inst_select_pmatch"
  (words_as_type_indexed_bitvec)]
theorem instSelect_pmatch {width : Nat} [NeZero width] (c : AsmConfigExact width)
    (temp : Nat) (prog : WordLangProgHOL (BitVec width)) :
    instSelect c temp prog =
      match prog with
      | .assign v exp => instSelectExp c v temp (flattenExp (pullExp exp))
      | .set store exp =>
          let p := instSelectExp c temp temp (flattenExp (pullExp exp))
          .seq p (.set store (.var temp))
      | .store exp var =>
          let exp := flattenExp (pullExp exp)
          match exp with
          | .op .add [exp', .const w] =>
              if addrOffsetOk c w then
                let p := instSelectExp c temp temp exp'
                .seq p (.inst (.mem .store var (.addr temp w)))
              else
                let p := instSelectExp c temp temp exp
                .seq p (.inst (.mem .store var (.addr temp 0)))
          | _ =>
              let p := instSelectExp c temp temp exp
              .seq p (.inst (.mem .store var (.addr temp 0)))
      | .seq p1 p2 => .seq (instSelect c temp p1) (instSelect c temp p2)
      | .mustTerminate p1 => .mustTerminate (instSelect c temp p1)
      | .shareInst op v exp =>
          let exp := flattenExp (pullExp exp)
          match exp with
          | .op .add [exp', .const w] =>
              if ((op = .load ∨ op = .store) ∧ addrOffsetOk c w) ∨
                  ((op = .load32 ∨ op = .store32) ∧ addrOffsetOk c w) ∨
                  ((op = .load16 ∨ op = .store16) ∧ hwOffsetOk c w) ∨
                  ((op = .load8 ∨ op = .store8) ∧ byteOffsetOk c w) then
                let p := instSelectExp c temp temp exp'
                .seq p (.shareInst op v (.op .add [.var temp, .const w]))
              else
                let p := instSelectExp c temp temp exp
                .seq p (.shareInst op v (.var temp))
          | _ =>
              let p := instSelectExp c temp temp exp
              .seq p (.shareInst op v (.var temp))
      | .ite cmp r1 ri c1 c2 => .ite cmp r1 ri (instSelect c temp c1) (instSelect c temp c2)
      | .call ret dest args handler =>
          let retsel :=
            match ret with
            | none => none
            | some (n, names, retHandler, l1, l2) =>
                some (n, names, instSelect c temp retHandler, l1, l2)
          let handlersel :=
            match handler with
            | none => none
            | some (n, h, l1, l2) => some (n, instSelect c temp h, l1, l2)
          .call retsel dest args handlersel
      | .loop names body exitNames => .loop names (instSelect c temp body) exitNames
      | prog => prog := by
  cases prog
  all_goals simp [instSelect]
  case store address value => rfl
  case shareInst operator name address => rfl
  case call returns target arguments handler =>
    cases returns with
    | none =>
        cases handler with
        | none => simp [instSelect]
        | some hand =>
            obtain ⟨hn, h, hl1, hl2⟩ := hand
            simp [instSelect]
    | some ret =>
        obtain ⟨rn, rnames, retHandler, rl1, rl2⟩ := ret
        cases handler with
        | none => simp [instSelect]
        | some hand =>
            obtain ⟨hn, h, hl1, hl2⟩ := hand
            simp [instSelect]

/-- Original `three_to_two_reg_pmatch`: the three-to-two-register rewrite
clauses as one match. -/
@[hol "cakeml/compiler/backend/word_instScript.sml" "three_to_two_reg_pmatch"
  (words_as_type_indexed_bitvec)]
theorem threeToTwoReg_pmatch {width : Nat} [NeZero width]
    (prog : WordLangProgHOL (BitVec width)) :
    threeToTwoReg prog =
      match prog with
      | .inst (.arith (.binop bop r1 r2 ri)) =>
          .seq (.move 0 [(r1, r2)]) (.inst (.arith (.binop bop r1 r1 ri)))
      | .inst (.arith (.shift l r1 r2 n)) =>
          .seq (.move 0 [(r1, r2)]) (.inst (.arith (.shift l r1 r1 n)))
      | .inst (.arith (.addCarry r1 r2 r3 r4)) =>
          .seq (.move 0 [(r1, r2)]) (.inst (.arith (.addCarry r1 r1 r3 r4)))
      | .inst (.arith (.addOverflow r1 r2 r3 r4)) =>
          .seq (.move 0 [(r1, r2)]) (.inst (.arith (.addOverflow r1 r1 r3 r4)))
      | .inst (.arith (.subOverflow r1 r2 r3 r4)) =>
          .seq (.move 0 [(r1, r2)]) (.inst (.arith (.subOverflow r1 r1 r3 r4)))
      | .opCurrHeap bop r1 r2 => .seq (.move 0 [(r1, r2)]) (.opCurrHeap bop r1 r1)
      | .seq p1 p2 => .seq (threeToTwoReg p1) (threeToTwoReg p2)
      | .mustTerminate p1 => .mustTerminate (threeToTwoReg p1)
      | .ite cmp r1 ri c1 c2 => .ite cmp r1 ri (threeToTwoReg c1) (threeToTwoReg c2)
      | .call ret dest args handler =>
          let retsel :=
            match ret with
            | none => none
            | some (n, names, retHandler, l1, l2) =>
                some (n, names, threeToTwoReg retHandler, l1, l2)
          let handlersel :=
            match handler with
            | none => none
            | some (n, h, l1, l2) => some (n, threeToTwoReg h, l1, l2)
          .call retsel dest args handlersel
      | .loop names body exitNames => .loop names (threeToTwoReg body) exitNames
      | prog => prog := by
  cases prog
  all_goals simp [threeToTwoReg]
  case inst instruction =>
    cases instruction
    all_goals try simp [threeToTwoReg]
    case arith arithOp =>
      cases arithOp
      all_goals simp [threeToTwoReg]
  case call returns target arguments handler =>
    cases returns with
    | none =>
        cases handler with
        | none => simp [threeToTwoReg]
        | some hand =>
            obtain ⟨hn, h, hl1, hl2⟩ := hand
            simp [threeToTwoReg]
    | some ret =>
        obtain ⟨rn, rnames, retHandler, rl1, rl2⟩ := ret
        cases handler with
        | none => simp [threeToTwoReg]
        | some hand =>
            obtain ⟨hn, h, hl1, hl2⟩ := hand
            simp [threeToTwoReg]

end Flapjack.Compiler.Backend.WordInst
