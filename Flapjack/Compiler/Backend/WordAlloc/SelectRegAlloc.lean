module

public import Flapjack.HolRef
public import Flapjack.Compiler.Backend.RegAlloc.Allocator
public import Flapjack.Compiler.Backend.RegAlloc.Executable
public import Flapjack.Compiler.Backend.LinearScan.TopLevel
public import Flapjack.Compiler.Backend.LinearScan.ProductionTopLevel

@[expose] public section

/-!
# word_alloc register-allocator dispatcher

Literal port of `word_allocScript.sml:1697-1703`, `select_reg_alloc`: algorithms
from 4 on run the linear-scan allocator, lower algorithms the graph-colouring
allocator (`Simple` for 0 and 1, `IRC` otherwise). The executed compiler calls
this tagged definition; compiled code uses the reviewed array-backed allocator
replacements imported below.
-/

namespace Flapjack.WordAlloc

open Flapjack Flapjack.RegAlloc

/-- Literal `select_reg_alloc` (`word_allocScript.sml:1697-1703`). -/
@[hol "cakeml/compiler/backend/word_allocScript.sml" "select_reg_alloc_def"]
def selectRegAlloc (alg : Nat) (spillcosts : Option (Spt Nat)) (k : Nat)
    (heu_moves : List (Nat × (Nat × Nat))) (tree : ClashTree) (forced : List (Nat × Nat))
    (fs : NumSet) : Translator.Monadic.MonadBase.Exc (Spt Nat) StateException :=
  if 4 ≤ alg then LinearScan.linearScanRegAlloc k heu_moves tree forced
  else regAlloc (if alg ≤ 1 then .Simple else .IRC) spillcosts k heu_moves tree forced fs

end Flapjack.WordAlloc
