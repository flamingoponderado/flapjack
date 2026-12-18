module

public import Flapjack.Compiler.Backend.BvlInline.SourceCompile
public import Flapjack.Compiler.Backend.BvlToBvi.Names
public import Flapjack.Compiler.Backend.BvlToBvi.Config
public import Flapjack.Compiler.Backend.BvlToBvi.SourceProgram
public import Flapjack.Compiler.Backend.BviTailrec.Proofs.RewriteCorrespondence
public import Flapjack.Compiler.Backend.BviTmc.Proofs.RewriteCorrespondence
public import Flapjack.Compiler.Backend.BviInline.Source

@[expose] public section

/-! Source-shaped composition of the complete BVL-to-BVI compiler. -/
namespace Flapjack.Compiler.Backend.BvlToBvi
open Flapjack.Basis.Pure.MlString

/-- Run the original whole-program BVL-to-BVI pipeline. -/
@[hol "cakeml/compiler/backend/bvl_to_bviScript.sml" "compile_def"]
def compileSource (start : Nat) (c : Config) (names : Spt MlString)
    (prog : List (Nat × Nat × Bvl.Exp)) :
    Nat × List (Nat × Nat × Bvi.Exp) × Spt (Nat × Bvl.Exp) × Spt (Nat × Bvi.Exp) ×
      Nat × Nat × Nat × Spt MlString :=
  let (inlines, prog) := BvlInline.compileProg c.inlineSizeLimit c.splitMainAtSeq c.expCut prog
  let (loc, code, n1) := compileProgSource start 0 prog
  let (n2, code) := BviTailrec.compileProgSource c.doTailrec (bvlNumStubs + 2) code
  let (n3, code) := BviTmc.compileProgSource c.doTmc (bvlNumStubs + 3) code
  let (bviInlines, code) := BviInline.compileProgSource code
  (loc, code, inlines, bviInlines, n1, n2, n3, getNames (code.map Prod.fst) names)

/-- HOL `bvl_to_bvi_compile_inc_all_def` (`bvl_to_bviScript.sml:586`): the whole
    incremental BVL-to-BVI pipeline: `bvl_inline`'s incremental pass,
    `bvl_to_bvi`'s program pass, the `bvi_tailrec` and `bvi_tmc` rewrites and
    finally `bvi_inline`'s incremental pass, threading both inline caches and
    the three fresh-name counters through the configuration. -/
@[hol "cakeml/compiler/backend/bvl_to_bviScript.sml" "bvl_to_bvi_compile_inc_all_def"]
def compileIncAllSource (c : Config) (prog : List (Nat × Nat × Bvl.Exp)) :
    Config × List (Nat × Nat × Bvi.Exp) :=
  let (inlines, prog) :=
    BvlInline.compileInc c.inlineSizeLimit c.splitMainAtSeq c.expCut c.inlines prog
  let c := { c with inlines := inlines }
  let (n1, prog) := compileIncSource c.nextName1 prog
  let c := { c with nextName1 := n1 }
  let (n2, prog) := BviTailrec.compileProgSource c.doTailrec c.nextName2 prog
  let c := { c with nextName2 := n2 }
  let (n3, prog) := BviTmc.compileProgSource c.doTmc c.nextName3 prog
  let c := { c with nextName3 := n3 }
  let (bviInlines, prog) := BviInline.compileIncSource c.bviInlines prog
  let c := { c with bviInlines := bviInlines }
  (c, prog)

end Flapjack.Compiler.Backend.BvlToBvi
