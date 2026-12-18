module

public import Flapjack.Byte.SetByte
public import Flapjack.Compiler.Backend.LabSem.State

@[expose] public section

/-!
# Byte-memory word assembly

Counterparts of `set_bytes_def` and `make_word_def`
(`cakeml/compiler/backend/proofs/lab_to_targetProofScript.sml:9535-9549`):
assemble a word from consecutive bytes of a byte-addressed memory, using the
tagged `setByte` (HOL `set_byte_def` in `HOL/src/n-bit/byteScript.sml`).
-/

namespace Flapjack.Compiler.Backend.LabToTarget
open Flapjack.HolByte Flapjack.Pancake

/-- Original `set_bytes_def`: write the bytes `bs` at consecutive addresses
starting at `a` (tail first) into the zero word, returning the result. -/
@[hol "cakeml/compiler/backend/proofs/lab_to_targetProofScript.sml" "set_bytes_def"
  (words_as_type_indexed_bitvec)]
def setBytes {width : Nat} [NeZero width] (a : BitVec width) (be : Bool) :
    List (BitVec 8) → BitVec width
  | [] => 0
  | b :: bs => setByte a b (setBytes (a + 1) be bs) be

/-- Original `make_word_def`: at width 32 a word is four bytes, at every other
width eight; both are assembled by `set_bytes` from the byte memory `m` and
returned as a `word_loc` word. -/
@[hol "cakeml/compiler/backend/proofs/lab_to_targetProofScript.sml" "make_word_def"
  (words_as_type_indexed_bitvec)]
def makeWord {width : Nat} [NeZero width] (be : Bool) (m : BitVec width → BitVec 8)
    (a : BitVec width) : WordLocW width :=
  if width = 32 then
    .word (setBytes a be [m a, m (a + 1), m (a + 2), m (a + 3)])
  else
    .word (setBytes a be
      [m a, m (a + 1), m (a + 2), m (a + 3),
       m (a + 4), m (a + 5), m (a + 6), m (a + 7)])

end Flapjack.Compiler.Backend.LabToTarget
