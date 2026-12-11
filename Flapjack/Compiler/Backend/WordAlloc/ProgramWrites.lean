module

public import Flapjack.Compiler.Backend.WordAlloc.ProgramLiveness
public import Flapjack.Compiler.Backend.WordAlloc.InstructionWrites

@[expose] public section

namespace Flapjack.WordAlloc

/-- Literal program write sets: this is the source's local write operation,
not a recursive collection of writes from subprograms. Compound programs and
all unlisted constructors return LN. Shared Load16 writes its destination,
whereas the instruction-level Load16 uses getWritesInst's source catchall.
The separate production-route obligation remains open. -/
@[hol "cakeml/compiler/backend/word_allocScript.sml" "get_writes_def"
  (words_as_type_indexed_bitvec)]
def getWrites {width : Nat} [NeZero width] : WordLangProgHOL (BitVec width) → NumSet
  | .move _ moves => numsetListInsert (moves.map Prod.fst) .ln
  | .inst instruction => getWritesInst instruction
  | .assign name _
  | .get name _
  | .locValue name _
  | .install name _ _ _ _
  | .opCurrHeap _ name _ => sptInsert name () .ln
  | .storeConsts a b c d _ =>
      sptInsert a () (sptInsert b () (sptInsert c () (sptInsert d () .ln)))
  | .shareInst .load name _
  | .shareInst .load8 name _
  | .shareInst .load16 name _
  | .shareInst .load32 name _ => sptInsert name () .ln
  | _ => .ln

/-- HOL `get_writes_pmatch` (`word_allocScript.sml:1025`): the immediate-write
    set in the original `pmatch` form, clause for clause with the reviewed
    `get_writes_def` row. -/
@[hol "cakeml/compiler/backend/word_allocScript.sml" "get_writes_pmatch"
  (words_as_type_indexed_bitvec)]
theorem getWrites_pmatch {width : Nat} [NeZero width]
    (p : WordLangProgHOL (BitVec width)) :
    getWrites p = (match p with
      | .move _ moves => numsetListInsert (moves.map Prod.fst) .ln
      | .inst instruction => getWritesInst instruction
      | .assign name _ => sptInsert name () .ln
      | .get name _ => sptInsert name () .ln
      | .locValue name _ => sptInsert name () .ln
      | .install name _ _ _ _ => sptInsert name () .ln
      | .opCurrHeap _ name _ => sptInsert name () .ln
      | .storeConsts a b c d _ =>
          sptInsert a () (sptInsert b () (sptInsert c () (sptInsert d () .ln)))
      | .shareInst .load name _ => sptInsert name () .ln
      | .shareInst .load8 name _ => sptInsert name () .ln
      | .shareInst .load16 name _ => sptInsert name () .ln
      | .shareInst .load32 name _ => sptInsert name () .ln
      | _ => .ln) := by
  rw [getWrites.eq_def]

end Flapjack.WordAlloc
