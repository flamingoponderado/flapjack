module

public import Flapjack.Compiler.Backend.Mips32Config.Names
public import Flapjack.Compiler.Backend.Backend
public import Flapjack.Compiler.Backend.Backend.PrimSrcConfig
public import Flapjack.Compiler.Backend.ClosToBvl.Config
public import Flapjack.Compiler.Backend.BvlToBvi.Config
public import Flapjack.Compiler.Backend.PresLang.Config
public import Flapjack.Compiler.Compiler

@[expose] public section

/-!
# HOL's `mips_backend_config`

The faithful port of HOL's `mips_backend_config`
(`cakeml/compiler/backend/mips/mips_configScript.sml`). MIPS32 backend support
has been removed from the executed compiler; this configuration remains only as
a HOL port.
-/

namespace Flapjack.Compiler.Backend.Mips32Config
open Flapjack.Compiler.Backend

/-- HOL `mips_backend_config` over a given source configuration. -/
def mipsBackendConfigWith (sourceConf : SourceToFlat.Config) : Backend.Config where
  sourceConf := sourceConf
  closConf :=
    { nextLoc := 0, start := 1, doMti := true,
      knownConf := some
        { inlineMaxBodySize := 88, inlineFactor := 8, initialInlineFactor := 8,
          valApproxSpt := .ln },
      doCall := true, callState := (.ln, []), maxApp := 10 }
  bvlConf :=
    { inlineSizeLimit := 10, expCut := 1000, splitMainAtSeq := true,
      nextName1 := 73, nextName2 := 74, nextName3 := 75,
      doTailrec := true, doTmc := true, inlines := .ln, bviInlines := .ln }
  dataConf :=
    { tagBits := 4, lenBits := 4, padBits := 2, lenSize := 32,
      hasDiv := true, hasLongdiv := false, hasFpOps := false, hasFpTern := false,
      be := true, callEmptyFfi := false, gcKind := .simple }
  wordToWordConf := { regAlg := 2, colOracle := [] }
  wordConf := { bitmapsLength := 0, stackFrameSize := .ln }
  stackConf := { jump := false, regNames := mipsNames, perfCalls := false }
  labConf :=
    { pos := 0, ffiNames := none, labels := .ln, secPosLen := [], initClock := 5,
      hashSize := 104729, shmemExtra := [] }
  symbols := []
  tapConf := PresLang.defaultTapConfig
  exported := []

/-- Original `mips_backend_config_def` (`mips_configScript.sml:46`). -/
@[hol "cakeml/compiler/backend/mips/mips_configScript.sml" "mips_backend_config_def"]
noncomputable def mipsBackendConfig : Backend.Config :=
  mipsBackendConfigWith Backend.primSrcConfig

end Flapjack.Compiler.Backend.Mips32Config
