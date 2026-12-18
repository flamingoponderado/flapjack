module

public import Flapjack.Compiler.Encoders.Asm

@[expose] public section

/-!
# Monadic encoder hashes

Counterpart of `cakeml/compiler/encoders/monadic_enc/monadic_encScript.sml`:
the rolling-hash functions the monadic encoder uses to hash assembler
instructions.  Every clause is a plain structural definition over the faithful
`asm` carriers already present in `Flapjack.Compiler.Encoders.Asm`
(`HolAsm`/`HolInst`/`HolArith`/`HolFp`/`HolMemop`/`HolCmp`/`HolRegImm`/
`HolAddr`), with HOL's `w2n` rendered by `BitVec.toNat` and HOL's `MOD` by
`Nat.mod`.  `Nat.mod` agrees with HOL's `MOD` at modulus zero (`a % 0 = a`),
so no side condition on `m` is added.
-/

namespace Flapjack.Compiler.Encoders.MonadicEnc

open Flapjack Flapjack.Compiler.Encoders.Asm

/-- Exact port of HOL `hash_reg_imm_def`
    (`monadic_encScript.sml:14-17`): a register hashes to its number and an
    immediate to `67 + (w2n imm MOD m)`. -/
@[hol "cakeml/compiler/encoders/monadic_enc/monadic_encScript.sml" "hash_reg_imm_def"
  (words_as_type_indexed_bitvec)]
def hashRegImm {width : Nat} [NeZero width] (m : Nat) : HolRegImm width → Nat
  | .reg name => name
  | .imm value => 67 + value.toNat % m

/-- Exact port of HOL `hash_binop_def` (`monadic_encScript.sml:19-25`). -/
@[hol "cakeml/compiler/encoders/monadic_enc/monadic_encScript.sml" "hash_binop_def"]
def hashBinop : BinOp → Nat
  | .add => 0
  | .sub => 1
  | .and => 2
  | .or => 3
  | .xor => 4

/-- Exact port of HOL `hash_cmp_def` (`monadic_encScript.sml:27-36`). -/
@[hol "cakeml/compiler/encoders/monadic_enc/monadic_encScript.sml" "hash_cmp_def"]
def hashCmp : Cmp → Nat
  | .equal => 5
  | .lower => 6
  | .less => 7
  | .test => 8
  | .notEqual => 9
  | .notLower => 10
  | .notLess => 11
  | .notTest => 12

/-- Exact port of HOL `hash_shift_def` (`monadic_encScript.sml:38-43`). -/
@[hol "cakeml/compiler/encoders/monadic_enc/monadic_encScript.sml" "hash_shift_def"]
def hashShift : Shift → Nat
  | .lsl => 13
  | .lsr => 14
  | .asr => 15
  | .ror => 16

/-- Exact port of HOL `hash_memop_def` (`monadic_encScript.sml:45-54`). -/
@[hol "cakeml/compiler/encoders/monadic_enc/monadic_encScript.sml" "hash_memop_def"]
def hashMemop : WordMemOp → Nat
  | .load => 17
  | .load8 => 18
  | .load16 => 57
  | .load32 => 56
  | .store => 19
  | .store8 => 20
  | .store16 => 57
  | .store32 => 56

/-- Exact port of HOL `roll_hash_def` (`monadic_encScript.sml:56-59`): a rolling
    hash `31 * acc + x` over the list, starting from `acc`. -/
@[hol "cakeml/compiler/encoders/monadic_enc/monadic_encScript.sml" "roll_hash_def"]
def rollHash : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => rollHash xs (31 * acc + x)

/-- Exact port of HOL `hash_arith_def` (`monadic_encScript.sml:69-86`). -/
@[hol "cakeml/compiler/encoders/monadic_enc/monadic_encScript.sml" "hash_arith_def"
  (words_as_type_indexed_bitvec)]
def hashArith {width : Nat} [NeZero width] (m : Nat) : HolArith width → Nat
  | .binop bop r1 r2 ri => rollHash [hashBinop bop, r1, r2, hashRegImm m ri] 21
  | .shift sh r1 r2 ri => rollHash [hashShift sh, r1, r2, hashRegImm m ri] 22
  | .div r1 r2 r3 => rollHash [r1, r2, r3] 23
  | .longMul r1 r2 r3 r4 => rollHash [r1, r2, r3, r4] 24
  | .longDiv r1 r2 r3 r4 r5 => rollHash [r1, r2, r3, r4, r5] 25
  | .addCarry r1 r2 r3 r4 => rollHash [r1, r2, r3, r4] 26
  | .addOverflow r1 r2 r3 r4 => rollHash [r1, r2, r3, r4] 27
  | .subOverflow r1 r2 r3 r4 => rollHash [r1, r2, r3, r4] 28

/-- Exact port of HOL `hash_fp_def` (`monadic_encScript.sml:88-125`). -/
@[hol "cakeml/compiler/encoders/monadic_enc/monadic_encScript.sml" "hash_fp_def"]
def hashFp : WordLangFp → Nat
  | .fpLess r f1 f2 => rollHash [r, f1, f2] 29
  | .fpLessEqual r f1 f2 => rollHash [r, f1, f2] 30
  | .fpEqual r f1 f2 => rollHash [r, f1, f2] 31
  | .fpAbs f1 f2 => rollHash [f1, f2] 32
  | .fpNeg f1 f2 => rollHash [f1, f2] 33
  | .fpSqrt f1 f2 => rollHash [f1, f2] 34
  | .fpAdd f1 f2 f3 => rollHash [f1, f2, f3] 35
  | .fpSub f1 f2 f3 => rollHash [f1, f2, f3] 36
  | .fpMul f1 f2 f3 => rollHash [f1, f2, f3] 37
  | .fpDiv f1 f2 f3 => rollHash [f1, f2, f3] 38
  | .fpFma f1 f2 f3 => rollHash [f1, f2, f3] 39
  | .fpMov f1 f2 => rollHash [f1, f2] 40
  | .fpMovToReg r1 r2 f => rollHash [r1, r2, f] 41
  | .fpMovFromReg f r1 r2 => rollHash [f, r1, r2] 42
  | .fpToInt f1 f2 => rollHash [f1, f2] 43
  | .fpFromInt f1 f2 => rollHash [f1, f2] 44

/-- Exact port of HOL `hash_inst_def` (`monadic_encScript.sml:127-137`). -/
@[hol "cakeml/compiler/encoders/monadic_enc/monadic_encScript.sml" "hash_inst_def"
  (words_as_type_indexed_bitvec)]
def hashInst {width : Nat} [NeZero width] (m : Nat) : HolInst width → Nat
  | .skip => 45
  | .const r w => rollHash [r, w.toNat % m] 46
  | .arith a => rollHash [hashArith m a] 47
  | .mem mop r (.addr rr w) => rollHash [hashMemop mop, r, rr, w.toNat % m] 48
  | .fp fp => rollHash [hashFp fp] 49

/-- Exact port of HOL `hash_asm_def` (`monadic_encScript.sml:139-153`). -/
@[hol "cakeml/compiler/encoders/monadic_enc/monadic_encScript.sml" "hash_asm_def"
  (words_as_type_indexed_bitvec)]
def hashAsm {width : Nat} [NeZero width] (m : Nat) : HolAsm width → Nat
  | .inst i => rollHash [hashInst m i] 50
  | .jump w => rollHash [w.toNat % m] 51
  | .jumpCmp c r ri w => rollHash [hashCmp c, r, hashRegImm m ri, w.toNat % m] 52
  | .call w => rollHash [w.toNat % m] 53
  | .jumpReg r => rollHash [r] 54
  | .loc r w => rollHash [r, w.toNat % m] 55

end Flapjack.Compiler.Encoders.MonadicEnc
