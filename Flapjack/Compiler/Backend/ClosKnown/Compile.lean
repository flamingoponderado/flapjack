module

public import Flapjack.Compiler.Backend.ClosKnown.Total
public import Flapjack.Compiler.Backend.ClosFvs.Source
public import Flapjack.Compiler.Backend.ClosTicks.Source
public import Flapjack.Compiler.Backend.ClosLetop.Source

@[expose] public section

/-! Executable known-function pass. The whole-pass correctness proof remains
unported. -/
namespace Flapjack.Compiler.Backend.ClosKnown
open ClosLang

/-- Run the incremental known-function traversal, retaining the auxiliary
program component unchanged. -/
@[hol "cakeml/compiler/backend/clos_knownScript.sml" "compile_inc_def"]
def compileInc {α : Type} (c : Config) (g : Spt ValApprox) (program : List Exp × α) :
    Spt ValApprox × List Exp × α :=
  let (eas, next) := knownListTotal (resetInlineFactor c) program.1 [] g
  (next, eas.map Prod.fst, program.2)

/-- Apply the original source closure optimizer, including its disabled case. -/
@[hol "cakeml/compiler/backend/clos_knownScript.sml" "compile_def"]
noncomputable def compileSource : Option Config → List Exp → Option Config × List Exp
  | none, es => (none, es)
  | some c, es =>
      let (eas, globals) := knownListTotal c (ClosFvs.compileSource es) [] .ln
      (some { c with valApproxSpt := globals },
        ClosLetop.compileSource (ClosTicks.removeSource (eas.map Prod.fst)))

/-- Executable kernel-checked replacement for the source optimizer; production
calls `compileSource` and this replacement is installed by `@[csimp]`. -/
def compile : Option Config → List Exp → Option Config × List Exp
  | none, es => (none, es)
  | some c, es =>
      let (eas, globals) := knownListTotal c (ClosFvs.compile es) [] .ln
      (some { c with valApproxSpt := globals },
        ClosLetop.compileList (ClosTicks.removeList (eas.map Prod.fst)))

/-- The executed closure optimizer agrees with the original source pass. -/
@[simp] theorem compileSource_eq_compile (config : Option Config) (es : List Exp) :
    compileSource config es = compile config es := by
  cases config <;> simp [compileSource, compile]

/-- Kernel-checked compiler replacement for the noncomputable source
`compileSource` definition. -/
@[csimp] theorem compileSource_eq_executable : @compileSource = @compile := by
  funext config es
  exact compileSource_eq_compile config es

/-- Prepare the static settings for incremental known-function optimization. -/
@[hol "cakeml/compiler/backend/clos_knownScript.sml" "known_static_conf_def"]
def knownStaticConf : Option Config → Option Config
  | none => none
  | some c => some { resetInlineFactor c with valApproxSpt := .ln }

/-- The original incremental optimizer threads its approximation tree. -/
@[hol "cakeml/compiler/backend/clos_knownScript.sml" "known_compile_inc_def"]
noncomputable def knownCompileIncSource {α : Type} (config : Option Config) (globals : Spt ValApprox)
    (program : List Exp × List α) : Spt ValApprox × (List Exp × List α) :=
  match config with
  | none => (globals, program)
  | some c =>
      let p : List Exp × List (Nat × Nat × Exp) := ClosFvs.compileIncSource program
      let (globals, es, aux) := compileInc c globals p
      let p : List Exp × List (Nat × Nat × Exp) := ClosTicks.compileIncSource (es, aux)
      let p : List Exp × List α := ClosLetop.compileIncSource p
      (globals, p)

/-- Executable replacement for the source incremental optimizer; production
calls `knownCompileIncSource` and this replacement is installed by `@[csimp]`. -/
def knownCompileInc {α : Type} (config : Option Config) (globals : Spt ValApprox)
    (program : List Exp × List α) : Spt ValApprox × (List Exp × List α) :=
  match config with
  | none => (globals, program)
  | some c =>
      let p : List Exp × List (Nat × Nat × Exp) := ClosFvs.compileInc program
      let (globals, es, aux) := compileInc c globals p
      let p : List Exp × List (Nat × Nat × Exp) := ClosTicks.compileInc (es, aux)
      let p : List Exp × List α := ClosLetop.compileInc p
      (globals, p)

/-- Source and executable incremental optimization agree. -/
@[simp] theorem knownCompileIncSource_eq {α : Type} (config : Option Config)
    (globals : Spt ValApprox) (program : List Exp × List α) :
    knownCompileIncSource config globals program = knownCompileInc config globals program := by
  cases config <;> simp [knownCompileIncSource, knownCompileInc]

/-- Kernel-checked compiler replacement for the noncomputable source
`knownCompileIncSource` definition. -/
@[csimp] theorem knownCompileIncSource_eq_executable :
    @knownCompileIncSource = @knownCompileInc := by
  funext α config globals program
  exact knownCompileIncSource_eq (α := α) config globals program

/-- Incremental known-function optimization retains the incoming global
approximations, resets the inline factor, and discards incoming auxiliary
code when enabled. The traversal is total; HOL correspondence of the complete pass remains to
be proved. -/
def compileIncFuel (fuel : Nat) (config : Option Config)
    (program : List Exp × List (Nat × Nat × Exp)) :
    Option (Option Config × (List Exp × List (Nat × Nat × Exp))) := do
  let previousGlobals := optionValApproxSpt config
  match config with
  | none => pure (none, program)
  | some c =>
      let es ← program.1.mapM (ClosFvs.removeBounded fuel 0)
      let static := { resetInlineFactor c with valApproxSpt := .ln }
      let (globals, es, _) := compileInc static previousGlobals (es, program.2)
      let es ← es.mapM fun e => do
        let e ← ClosTicks.removeBounded fuel e
        ClosLetop.compileBounded fuel e
      pure (optionUpdValSpt globals config, (es, []))

end Flapjack.Compiler.Backend.ClosKnown
