module

public import Flapjack.Compiler.Backend.Mips32Config.Names
public import Flapjack.Compiler.Backend.Backend
public import Flapjack.Compiler.Backend.Backend.PrimSrcConfig
public import Flapjack.Compiler.Backend.Backend.PrimSrcConfig.Executable
public import Flapjack.Compiler.Backend.ClosToBvl.Config
public import Flapjack.Compiler.Backend.BvlToBvi.Config
public import Flapjack.Compiler.Backend.PresLang.Config
public import Flapjack.Compiler.Compiler

@[expose] public section

/-!
# The MIPS32 (Ziren) backend configuration

CakeML's `mips_backend_config` (`cakeml/compiler/backend/mips/mips_configScript.sml`), which
is for MIPS64, adapted to Ziren's 32-bit little-endian guest: little-endian data
(`be := false`) and the data-layout fields of CakeML's 32-bit targets (`arm7`/`ag32`:
`tag_bits := 0`, `len_bits := 0`, `pad_bits := 1`, `len_size := 20`), which
`data_to_word$conf_ok` requires at word width 32. Every other field is CakeML's MIPS value.
`mips32BackendConfig` is therefore not HOL's `mips_backend_config` and stays untagged;
HOL's declaration is ported separately below as the tagged `mipsBackendConfig`.
-/

namespace Flapjack.Compiler.Backend.Mips32Config
open Flapjack.Compiler.Backend

/-- The MIPS32 backend configuration over a given source configuration. -/
def mips32BackendConfigWith (sourceConf : SourceToFlat.Config) : Backend.Config where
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
    { tagBits := 0, lenBits := 0, padBits := 1, lenSize := 20,
      hasDiv := true, hasLongdiv := false, hasFpOps := false, hasFpTern := false,
      be := false, callEmptyFfi := false, gcKind := .simple }
  wordToWordConf := { regAlg := 2, colOracle := [] }
  wordConf := { bitmapsLength := 0, stackFrameSize := .ln }
  stackConf := { jump := false, regNames := mipsNames, perfCalls := false }
  labConf :=
    { pos := 0, ffiNames := none, labels := .ln, secPosLen := [], initClock := 5,
      hashSize := 104729, shmemExtra := [] }
  symbols := []
  tapConf := PresLang.defaultTapConfig
  exported := []

/-- The MIPS32 backend configuration. -/
noncomputable def mips32BackendConfig : Backend.Config :=
  mips32BackendConfigWith Backend.primSrcConfig

/-- `mips32BackendConfig` with the executable primitive-source configuration. -/
def mips32BackendConfigExecutable : Backend.Config :=
  mips32BackendConfigWith Backend.primSrcConfigExecutable

@[csimp] theorem mips32BackendConfig_eq_executable :
    mips32BackendConfig = mips32BackendConfigExecutable := by
  unfold mips32BackendConfig mips32BackendConfigExecutable
  rw [Backend.primSrcConfig_eq_executable]

/-- The configuration Pancake compiles with: `pancake_backend_conf` (no garbage collector)
of `mips32BackendConfig`. -/
def pancakeMips32BackendConfig : Backend.Config :=
  Flapjack.Compiler.pancakeBackendConf mips32BackendConfig

/-! ### HOL's `mips_backend_config`

`mips32BackendConfig` above is the configuration this repository actually
compiles MIPS with, and it deliberately differs from HOL's declaration: its data
layout is `tag_bits 0`, `len_bits 0`, `pad_bits 1`, `len_size 20` and
little-endian, which `data_to_word$conf_ok` requires at word width 32. HOL's
`mips_backend_config` instead carries the `4/4/2/32` layout and big-endian data.
The definition below is the faithful port of that HOL declaration and is not
used by the executed compiler. -/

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
