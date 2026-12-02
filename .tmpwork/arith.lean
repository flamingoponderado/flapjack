import Flapjack

namespace Flapjack.Compiler.Encoders.AsmProps

open Flapjack Flapjack.Compiler.Encoders.Asm Flapjack.Compiler.Encoders.AsmSem

theorem arithUpd_mem {width : Nat} [NeZero width] (a : HolArith width) (s : AsmState width)
    (x : BitVec width) : (arithUpd a s).mem x = s.mem x := by
  cases a with
  | binop op d src ri => simp [arithUpd, binopUpd, updReg]
  | shift op d src ri => simp [arithUpd, updReg, assertState]
  | div d p q => simp [arithUpd, updReg, assertState]
  | longMul dl dr sl sr => simp [arithUpd, updReg]
  | longDiv dl dr sl sr q => simp [arithUpd, updReg, assertState]
  | addCarry d c sl sr => simp [arithUpd, updReg]
  | addOverflow d c sl sr => simp [arithUpd, updReg]
  | subOverflow d c sl sr => simp [arithUpd, updReg]


theorem fpUpd_mem {width : Nat} [NeZero width] (f : HolFp) (s : AsmState width)
    (x : BitVec width) : (fpUpd f s).mem x = s.mem x := by
  cases f with
  | fpLess d l r => simp [fpUpd, updReg]
  | fpLessEqual d l r => simp [fpUpd, updReg]
  | fpEqual d l r => simp [fpUpd, updReg]
  | fpAbs d src => simp [fpUpd, updFpReg]
  | fpNeg d src => simp [fpUpd, updFpReg]
  | fpSqrt d src => simp [fpUpd, updFpReg]
  | fpAdd d l r => simp [fpUpd, updFpReg]
  | fpSub d l r => simp [fpUpd, updFpReg]
  | fpMul d l r => simp [fpUpd, updFpReg]
  | fpDiv d l r => simp [fpUpd, updFpReg]
  | fpFma d l r => simp [fpUpd, updFpReg]
  | fpMov d src => simp [fpUpd, updFpReg]
  | fpMovToReg d1 d2 src =>
    simp only [fpUpd]
    split
    · simp [updReg]
    · simp [updReg]
  | fpMovFromReg d src1 src2 => simp [fpUpd, updFpReg]
  | fpToInt d src =>
    simp only [fpUpd]
    split
    · simp [assertState]
    · simp only [updFpReg, assertState]
      split
      · simp
      · simp
  | fpFromInt d src => simp [fpUpd, updFpReg]

end Flapjack.Compiler.Encoders.AsmProps
