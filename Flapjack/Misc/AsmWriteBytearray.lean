module

public import Flapjack.HolRef

@[expose] public section

/-!
Exact port of HOL `misc$asm_write_bytearray_def`
(`cakeml/misc/miscScript.sml:3758-3760`), used by the target semantics
`post_ffi_asm` successor state to write the bytes returned by the FFI call.

`asm_write_bytearray a [] m = m` and
`asm_write_bytearray a (x::xs) m = (a =+ x) (asm_write_bytearray (a+1w) xs m)`.

The recursion writes the tail first and then overwrites the head address, so an
earlier (head) byte overwrites a later one when the address wraps around; the
Lean renderer keeps that head-update-after-tail-recursion order, so the first
byte of the list wins at a wrapped address.

`'a word` is rendered as `BitVec width` with the reviewed `[NeZero width]`
discharge; `word8` is `BitVec 8`.
-/

namespace Flapjack

/-- Exact HOL `asm_write_bytearray_def` (`cakeml/misc/miscScript.sml:3758-3760`):
    `asm_write_bytearray a [] m = m` and
    `asm_write_bytearray a (x::xs) m = (a =+ x) (asm_write_bytearray (a+1w) xs m)`. -/
@[hol "cakeml/misc/miscScript.sml" "asm_write_bytearray_def" (words_as_type_indexed_bitvec)]
def asmWriteBytearrayHOL {width : Nat} [NeZero width] (address : BitVec width)
    (bytes : List (BitVec 8)) (memory : BitVec width → BitVec 8) : BitVec width → BitVec 8 :=
  match bytes with
  | [] => memory
  | x :: xs => fun k => if k = address then x else asmWriteBytearrayHOL (address + 1) xs memory k

/-- Original `mem_eq_imp_asm_write_bytearray_eq`: two memories that agree at
`k` stay equal at `k` after the same byte-array write. -/
@[hol "cakeml/misc/miscScript.sml" "mem_eq_imp_asm_write_bytearray_eq"
  (words_as_type_indexed_bitvec)]
theorem memEqImpAsmWriteBytearrayEq {width : Nat} [NeZero width]
    (a : BitVec width) (bs : List (BitVec 8)) (m1 : BitVec width → BitVec 8)
    (k : BitVec width) (m2 : BitVec width → BitVec 8) :
    m1 k = m2 k →
      asmWriteBytearrayHOL a bs m1 k = asmWriteBytearrayHOL a bs m2 k := by
  intro h
  induction bs generalizing a m1 m2 with
  | nil => exact h
  | cons x xs ih =>
      simp only [asmWriteBytearrayHOL]
      by_cases hk : k = a
      · simp only [if_pos hk]
      · simp only [if_neg hk]
        exact ih _ _ _ h

end Flapjack
