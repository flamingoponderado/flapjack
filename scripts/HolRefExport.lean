import Flapjack.HolRef.GeneraliseLengthAudit
import Flapjack.HolRef.InferSubstSubmapAudit
import Flapjack.HolRef.TypeSubstWalkstarAudit
import Flapjack.HolRef.JoinEnvLocalsAudit
import Flapjack.Compiler.Backend.StackProps.EvaluateMono
import Flapjack.Compiler.Backend.StackProps.EvaluateNeutral
import Flapjack.Compiler.Backend.StackProps.EvaluateCodeBitmaps.Nonrecursive
import Flapjack.Misc.BytesInMemory.Domain
import Flapjack.Compiler.Backend.StackRemove.Proofs.CompCorrect.FFI
import Flapjack.Compiler.Backend.StackRemove.Proofs.CompCorrect.ShMemOp
import Flapjack.Compiler.Backend.StackRemove.Proofs.WriteBytearrayFrame
import Flapjack.Compiler.Backend.StackRemove.Proofs.WriteBytearray
import Flapjack.Misc.Sptree.Subspt
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSARenameMoveDistinct
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSACutEnvsDomain
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticStoreConsts
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSALocalsDelete
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticBufferWrites
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticMove
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSALocalsForceRename
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticSeq
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticIf
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticHeap
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticRaise
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticReturn
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticInstConst
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticInstBinop
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticInstShift
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticInstDiv
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticInstLongMul
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticInstLongDiv
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticInstAddCarry
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticInstAddOverflow
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticInstSubOverflow
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticInstLoad
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticInstLoad8
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticInstLoad32
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticInstStore
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticInstStore8
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticInstStore32
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticInstFPCompare
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticInstFPUnary
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticInstFPArith
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticInstFPInt
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticInstFPMovToReg
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticInstFPMovFromReg
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticInstCommon
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticInst
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticMustTerminate
import Flapjack.Compiler.Backend.StackRemove.ProgComp
import Flapjack.Compiler.Backend.StackRemove.Comp
import Flapjack.Compiler.Backend.StackRemove.CopyLoop
import Flapjack.Compiler.Backend.StackLang.InstBuilders
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticStateWrites
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticRegisterWrites
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSALocalsGetVar
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSALocalsGetVars
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSAReconcileListProps
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSAReconcileLookupProps
import Flapjack.Compiler.Backend.StackRemove.StoreAddress
import Flapjack.Compiler.Backend.StackRemove.StackAlloc
import Flapjack.Compiler.Backend.StackRemove.StackAddress
import Flapjack.Compiler.Backend.StackRemove.StackFree
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSAReconcileGetVars
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSAReconcileEmpty
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSAReconcile
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSALoopTable
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticControl
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticPrimitives
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSAProgramProps
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSAProgramPropsControl
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSAProgramPropsPrimitives
import Flapjack.Compiler.Backend.LabToTarget.CodeSimilar.Encoding
import Flapjack.Compiler.Backend.LabToTarget.CodeSimilar.Padding
import Flapjack.Compiler.Encoders.AsmProps.ArithmeticPreservation
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSAProgramPropsCalls
import Flapjack.Compiler.Backend.StackProps.InstructionConstants
import Flapjack.Compiler.Backend.StackProps.ClockSupport
import Flapjack.Compiler.Backend.StackProps.ExpressionClock
import Flapjack.Compiler.Backend.StackProps.StateConstants
import Flapjack.Compiler.Backend.WordToStack.Proofs.AsmConventions
import Flapjack.Compiler.Backend.WordToStack.Proofs.AsmNameCompiler
import Flapjack.Compiler.Backend.WordToStack.Proofs.AsmNameFlat
import Flapjack.Compiler.Backend.WordToStack.Proofs.AsmNameInstructions
import Flapjack.Compiler.Backend.WordToStack.Proofs.AsmNameShare
import Flapjack.Pancake.WordConvs.FullInstOkLess
import Flapjack.Compiler.Backend.WordToStack.Proofs.AsmNameHelpers
import Flapjack.Compiler.Backend.WordToStack.Proofs.AsmRemoveCompiler
import Flapjack.Compiler.Backend.WordToStack.Proofs.AsmRemoveHelpers
import Flapjack.Compiler.Backend.WordToStack.Proofs.StackConventions
import Flapjack.Compiler.Backend.WordToStack.Proofs.RegisterBoundCompiler
import Flapjack.Compiler.Backend.WordToStack.Proofs.RegisterBoundRecursive
import Flapjack.Compiler.Backend.WordToStack.Proofs.RegisterBoundFlat
import Flapjack.Compiler.Backend.WordToStack.Proofs.RegisterBoundInstructions
import Flapjack.Compiler.Backend.WordToStack.Proofs.CallArgsCompiler
import Flapjack.Compiler.Backend.WordToStack.Proofs.ReturnCallArgs
import Flapjack.Compiler.Backend.WordToStack.Proofs.RegisterBoundMono
import Flapjack.Compiler.Backend.WordToStack.Proofs.ReturnRegisterBounds
import Flapjack.Compiler.Backend.WordToStack.Proofs.AllocArgs.Compiler
import Flapjack.Compiler.Backend.WordToStack.Proofs.AllocArgs.RecursiveCalls
import Flapjack.Compiler.Backend.WordToStack.Proofs.AllocArgs.Flat
import Flapjack.Compiler.Backend.WordToStack.Proofs.AllocArgs.Instructions
import Flapjack.Compiler.Backend.WordToStack.Proofs.ReturnAllocArgs
import Flapjack.Compiler.Backend.WordToStack.Proofs.ReturnLabels
import Flapjack.Compiler.Backend.WordToStack.Proofs.LoadContinuations
import Flapjack.Compiler.Backend.WordToStack.Proofs.MoveReconstruction
import Flapjack.Compiler.Backend.WordToStack.Proofs.ALookupMap
import Flapjack.Compiler.Backend.WordToStack.Proofs.NativeInsertWf
import Flapjack.Compiler.Backend.WordToStack.Proofs.ConstMemoryAppend
import Flapjack.Compiler.Backend.WordToStack.Proofs.NativeAccessors
import Flapjack.Compiler.Backend.WordToStack.Proofs.CallLocalRecovery
import Flapjack.Compiler.Backend.WordToStack.Proofs.StackSuffix
import Flapjack.Compiler.Backend.WordToStack.Proofs.IndexReconstruction
import Flapjack.Compiler.Backend.WordToStack.Proofs.SourceFrameSize
import Flapjack.Compiler.Backend.WordToStack.Proofs.SortedAList
import Flapjack.Compiler.Backend.WordToStack.Proofs.FrameOffsets
import Flapjack.Compiler.Backend.WordToStack.Proofs.DecodedFrameShape
import Flapjack.Compiler.Backend.WordToStack.Proofs.StackAbstractionLength
import Flapjack.Compiler.Backend.WordToStack.Proofs.MapBitmap
import Flapjack.Compiler.Backend.WordToStack.Proofs.FilterBitmap
import Flapjack.Compiler.Backend.WordToStack.Proofs.ListUpdate
import Flapjack.Compiler.Backend.WordToStack.Proofs.ListUpdateSlices
import Flapjack.Compiler.Backend.WordToStack.Proofs.TopLabelSafety
import Flapjack.Compiler.Backend.WordToStack.Proofs.WordExtraction
import Flapjack.Compiler.Backend.WordToStack.Proofs.WordListLength
import Flapjack.Compiler.Backend.WordToStack.Proofs.LiveListSupport
import Flapjack.Compiler.Backend.WordToStack.Proofs.SortedRelations
import Flapjack.Compiler.Backend.WordToStack.Proofs.SortedKeys
import Flapjack.Compiler.Backend.WordToStack.Proofs.BitmapWrite
import Flapjack.Compiler.Backend.WordToStack.Proofs.BitmapFrameUpdates
import Flapjack.Compiler.Backend.WordToStack.Proofs.BitmapInsert
import Flapjack.Compiler.Backend.WordToStack.Proofs.BitmapDecode
import Flapjack.Compiler.Backend.WordToStack.Proofs.KeyValueOrder
import Flapjack.Compiler.Backend.WordToStack.Proofs.BitmapSentinelLength
import Flapjack.Compiler.Backend.WordToStack.Proofs.BitmapBitStructure
import Flapjack.Compiler.Backend.WordToStack.Proofs.BitmapWordLemmas
import Flapjack.Compiler.Backend.StackProps.RegisterBounds
import Flapjack.Compiler.Backend.WordCse.Proofs.ListOrder
import Flapjack.Compiler.Backend.WordCse.Proofs.DeletionFrames
import Flapjack.Compiler.Backend.WordCse.Proofs.EvaluationFrames
import Flapjack.Compiler.Backend.WordCse.Proofs.LoadEvaluation
import Flapjack.Compiler.Backend.WordCse.Proofs.ArithmeticKeys
import Flapjack.Compiler.Backend.WordCse.Proofs.InsertEquality
import Flapjack.Compiler.Backend.WordCse.Proofs.KeyInjectivity
import Flapjack.Compiler.Backend.WordCse.InstructionKeys
import Flapjack.Compiler.Backend.WordToStack.Proofs.NoInstallTop
import Flapjack.Compiler.Backend.Semantics.WordSem.Props.NoInstallCode
import Flapjack.Compiler.Backend.WordToStack.Proofs.NoInstallPrograms
import Flapjack.Compiler.Backend.WordToStack.Proofs.NoInstallCompiler
import Flapjack.Compiler.Backend.WordToStack.Proofs.NoShmemopTop
import Flapjack.Compiler.Backend.WordToStack.Proofs.NoShmemopPrograms
import Flapjack.Compiler.Backend.WordToStack.Proofs.NoShmemop
import Flapjack.Compiler.Backend.LabProps.Native
import Flapjack.Compiler.Backend.StackToLab.Native
import Flapjack.Compiler.Backend.WordToStack.Proofs.NoShmemopPrimitives
import Flapjack.Compiler.Backend.WordToStack.Proofs.NoShmemopCalls
import Flapjack.Compiler.Backend.WordToStack.Proofs.NoShmemop.Handlers
import Flapjack.Compiler.Backend.WordAlloc.Proofs.LimitVar.Properties
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSARenameMovePreserve
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSAOptionLookupSubset
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSARenamePropertyWrappers
import Flapjack.Pancake.LoopToWord.Proofs.ProgramNames
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSAMergeMoveLookups
import Flapjack.Pancake.LoopToWord.Proofs.LabelHandlers
import Flapjack.Pancake.WordConvs.PredicateEquations
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSALocalsPhysicalStateUpdates
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSAMergeMoves.CorrectLeft
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSAMapStep
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSALocalsInsert
import Flapjack.Compiler.Backend.WordToStack.Proofs.CodeLabelSafety
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSALocalsSwap
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSALocalsPhysicalInsert
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSAMapPreservation
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSALocalsBounds
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSAMapBounds
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSAMergeMoveDomains
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASetup.EvenListDistinct
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSAMergeMoveFrame
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSAMergeMoves.MoveHead
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSAMergeMoves.CorrectRight
import Flapjack.Compiler.Backend.WordAlloc.LimitVar
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSARenameProperties
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSARegisterFlip
import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSAMapExtend
import Flapjack
import Flapjack.Test.NestedRelationAudit
import Flapjack.Compiler.Backend.WordAlloc.Instructions
import Flapjack.Compiler.Backend.Semantics.StackSem.StoreConsts
import Flapjack.Compiler.Backend.Semantics.StackSem.StoreConstsGuard
import Flapjack.Compiler.Backend.Semantics.StackSem.FpRegisterInstructions
import Flapjack.Compiler.Encoders.Asm
import Flapjack.Pancake.CrepInline.Pass
import Flapjack.Pancake.CrepToLoop.Proofs.CompExpPreservesEval.Load
import Flapjack.Pancake.PanCommon
import Flapjack.Pancake.PanToCrep.CompileProg
import Flapjack.Pancake.Proofs.PanStructs
import Flapjack.Pancake.Proofs.PanToCrep.CodeRelExact
import Flapjack.Pancake.Semantics.CrepSem.Primop
import Flapjack.Pancake.Semantics.LoopSem
import Flapjack.Pancake.Semantics.PanCommonProps
import Flapjack.Pancake.Semantics.PanProps
import Flapjack.Pancake.Semantics.PanSem.Primop
import Flapjack.Pancake.Semantics.PanSemStateEval
import Flapjack.Pancake.WordLang





open Lean Elab Command Flapjack

/-! List every `@[hol]`-tagged declaration with the qualifiers recorded by its
elaborated attribute and, for declarations without `(reals_as_rational_cuts)`,
whether its constant closure reaches one that carries it. Consumed by
`check_hol_ref_export.py`, which compares both against the theorem map. -/

/-- The body of a tagged definition or `opaque` declaration, if present. -/
private def definitionBody? : ConstantInfo → Option Expr
  | .defnInfo value => some value.value
  | .opaqueInfo value => some value.value
  | _ => none

/-- Constants mentioned by a declaration for the inherited-assumption closure:
    its type, its body when it is a definition, and, if `constructors` is set, its
    constructors when it is an inductive type or relation. Theorem proofs are not
    followed. -/
private def closureEdges (info : ConstantInfo) (constructors : Bool) : Array Name :=
  let fromType := info.type.getUsedConstants
  match info with
  | .inductInfo value => if constructors then fromType ++ value.ctors.toArray else fromType
  | _ => match definitionBody? info with
    | some body => fromType ++ body.getUsedConstants
    | none => fromType

/-- Whether a declaration's type (and body or constructors) transitively
    reaches one of the `targets` (the `(reals_as_rational_cuts)`-tagged
    declarations, or the substitution renderings below) through Flapjack
    definitions and datatypes. Constructors are entered only on request: the
    recorded `inherits_reals_as_rational_cuts` markers are for the walk without
    them. `known` caches both outcomes soundly: a `true`
    result is cached when found, and when a traversal is exhausted without a
    hit every visited constant is cached as `false` (its closure lies inside
    the visited set). -/
private def reachesAny (env : Environment) (targets : NameSet)
    (known : Std.HashMap Name Bool) (root : Name) (constructors : Bool := false) :
    Bool × Std.HashMap Name Bool := Id.run do
  let flapjackModule (constName : Name) : Bool :=
    match env.getModuleIdxFor? constName with
    | some idx => (env.header.moduleNames[idx.toNat]!).getRoot == `Flapjack
    | none => true
  let mut known := known
  let mut visited : NameSet := {}
  let mut stack : Array Name :=
    match env.find? root with
    | some info => closureEdges info constructors
    | none => #[]
  while !stack.isEmpty do
    let current := stack.back!
    stack := stack.pop
    if visited.contains current then continue
    visited := visited.insert current
    if targets.contains current then
      return (true, known.insert root true)
    match known.get? current with
    | some true => return (true, known.insert root true)
    | some false => continue
    | none => pure ()
    if !flapjackModule current then continue
    match env.find? current with
    | some info =>
        match info with
        | .thmInfo _ => pure ()
        | _ => stack := stack ++ closureEdges info constructors
    | none => pure ()
  for constName in visited.toList do
    known := known.insert constName false
  return (false, known.insert root false)

/-- Renderings that HOL constrains under `wfs` only. Every inference `t_*` form
(`tWalkstar`, `tUnifyModel`, ...) is defined through them. Export batches import
part of the library, so a missing name is not an error here. Update this list when
one is renamed: `check_hol_ref_export.py` fails for a qualified definition that no
longer reaches any of them, but not while it still reaches another. -/
private def wfsOnlyRenderings : List Name :=
  [`Flapjack.HOL.Unification.vwalk, `Flapjack.HOL.Unification.walkstar,
    `Flapjack.HOL.Unification.specifiedUnify]

/-- Declarations known to reach a rendering, checked in every batch that imports
them: `Oc` does so only inside a constructor, the other two through `Oc`. -/
private def wfsClosureRegressions : List Name :=
  [`Flapjack.HOL.Unification.Oc, `Flapjack.Compiler.Inference.Unify.tOc,
    `Flapjack.Compiler.Inference.Unify.tExtSCheck]

elab "#emit_hol_ref_export" : command => do
  let env ← getEnv
  for name in wfsClosureRegressions do
    if env.contains name then
      unless (reachesAny env (wfsOnlyRenderings.foldl (·.insert ·) {}) {} name
          (constructors := true)).1 do
        throwError "closure walk no longer finds the wfs-only rendering used by {name}"
  let realsTagged : NameSet := (HolRef.all env).foldl
    (fun acc (entry : Name × HolRef) => if entry.2.realsAsRationalCuts then acc.insert entry.1 else acc) {}
  let wfsOnly : NameSet := wfsOnlyRenderings.foldl (fun acc name => acc.insert name) {}
  let mut wfsKnown : Std.HashMap Name Bool := {}
  let mut known : Std.HashMap Name Bool := {}
  let mut nestedKnown : Std.HashMap Name (Bool × Bool) := {}
  for (name, ref) in HolRef.all env do
    let joinTargets := #[
      (`Flapjack.Compiler.Backend.DataToWord.Proofs.Gc.joinEnvLocals, "join_env_locals_def"),
      (`Flapjack.Compiler.Backend.DataToWord.Proofs.Gc.joinEnvLocals_insertOdd, "join_env_locals_insert_odd"),
      (`Flapjack.Compiler.Backend.DataToWord.Proofs.Gc.joinEnvLocals_insertDestOdd,
        "join_env_locals_insert_dest_odd")]
    let joinPath := "cakeml/compiler/backend/proofs/data_to_word_gcProofScript.sml"
    let expectedJoin := joinTargets.find? (fun entry => entry.1 == name)
    if expectedJoin.isSome || (ref.path == joinPath && joinTargets.any (fun entry => entry.2 == ref.name)) then
      let some (_, holName) := expectedJoin
        | throwError "unexpected joined-local HOL target: {name}"
      let expectedRef : HolRef := {
        path := joinPath, name := holName,
        totalFunctionInhabitants := #["α"] }
      unless ref == expectedRef do throwError "invalid joined-local HOL metadata: {name}"
      let problems ← liftTermElabM <| joinEnvLocalsBundleProblems name
      unless problems.isEmpty do throwError "invalid joined-local declaration {name}: {problems}"
    let directJoinTargets := #[
      (`Flapjack.Compiler.Backend.DataToWord.Proofs.Gc.joinEnv_nil, "join_env_NIL", "α", false),
      (`Flapjack.Compiler.Backend.DataToWord.Proofs.Gc.joinEnv_eq_zip, "join_env_EQ_ZIP", "β", true),
      (`Flapjack.Compiler.Backend.DataToWord.Proofs.Gc.length_filter_snd_joinEnv_imp,
        "LENGTH_MAP_SND_join_env_IMP", "β", true)]
    let directJoin := directJoinTargets.find? (fun entry => entry.1 == name)
    if directJoin.isSome || (ref.path == joinPath && directJoinTargets.any (fun entry => entry.2.1 == ref.name)) then
      let some (_, holName, binder, words) := directJoin
        | throwError "unexpected direct joinEnv HOL target: {name}"
      let expectedRef : HolRef := {
        path := joinPath, name := holName, wordsAsTypeIndexedBitvec := words,
        totalFunctionInhabitants := #[binder] }
      unless ref == expectedRef do throwError "invalid direct joinEnv HOL metadata: {name}"
      let problems ← liftTermElabM <| joinEnvDirectProblems name
      unless problems.isEmpty do throwError "invalid direct joinEnv declaration {name}: {problems}"
    let gcTarget := `Flapjack.Compiler.Backend.DataToWord.Proofs.Gc.stateRel_gcGen
    let gcRef : HolRef := {
      path := "cakeml/compiler/backend/proofs/data_to_word_gcProofScript.sml",
      name := "state_rel_gc_gen",
      fmapAsFiniteSupportRelation := #[("", "st"), ("WordSemStateFiniteExact", "fpRegs"),
        ("WordSemStateFiniteExact", "store")],
      wordsAsTypeIndexedBitvec := true,
      holExistentialInhabitants := #["T2._t2", "W1._w1", "W2._w2"] }
    let gcLemmaTarget := `Flapjack.Compiler.Backend.DataToWord.Proofs.Gc.gcLemma_gen
    let gcLemmaRef : HolRef := {
      path := "cakeml/compiler/backend/proofs/data_to_word_gcProofScript.sml",
      name := "gc_lemma_gen",
      fmapAsFiniteSupportRelation := #[("", "st"), ("WordSemStateFiniteExact", "fpRegs"),
        ("WordSemStateFiniteExact", "store")],
      wordsAsTypeIndexedBitvec := true,
      gcLemmaExistentialInhabitants := #["W1._w1", "W2._w2"] }
    if name == gcTarget || (ref.path == gcRef.path && ref.name == gcRef.name) ||
        name == gcLemmaTarget || (ref.path == gcLemmaRef.path && ref.name == gcLemmaRef.name) ||
        !ref.holExistentialInhabitants.isEmpty || !ref.gcLemmaExistentialInhabitants.isEmpty then
      unless (name == gcTarget && ref == gcRef) || (name == gcLemmaTarget && ref == gcLemmaRef) do
        throwError "invalid existential inhabitance reference or target: {name}"
      match env.find? name with
      | some (.thmInfo info) =>
        let problems ← liftTermElabM <| if name == gcTarget then stateRelGcTelescopeProblems info.type
          else gcLemmaGenTelescopeProblems info.type
        unless problems.isEmpty do
          throwError "invalid existential inhabitance theorem {name}: {problems}"
      | _ => throwError "existential inhabitance target must be a theorem: {name}"
    if ref.path == "cakeml/compiler/inference/inferPropsScript.sml" &&
        (ref.name == "infer_subst_submap" || ref.name == "subst_infer_subst_swap") &&
        ref.fmapAsFiniteSupportConjunctUniversals.isEmpty then
      throwError "the inference theorem requires its conjunct-universal qualifier: {name}"
    unless ref.fmapAsFiniteSupportConjunctUniversals.isEmpty do
      let submap : HolRef := {
        path := "cakeml/compiler/inference/inferPropsScript.sml", name := "infer_subst_submap",
        fmapAsFiniteSupportConjunctUniversals := #["type_s1", "type_s2", "list_s1", "list_s2"] }
      let walkstar : HolRef := {
        path := "cakeml/compiler/inference/inferPropsScript.sml", name := "subst_infer_subst_swap",
        fmapAsFiniteSupportConjunctUniversals := #["type_s", "list_s"] }
      let problems ← if ref == submap then
        liftTermElabM <| inferSubstSubmapBundleProblems name
      else if ref == walkstar then
        liftTermElabM <| typeSubstWalkstarBundleProblems name
      else throwError "invalid conjunct-universal qualifier metadata: {name}"
      unless problems.isEmpty do throwError "invalid conjunct-universal declaration {name}: {problems}"
    if ref.path == "cakeml/compiler/inference/inferPropsScript.sml" &&
        ref.name == "generalise_list_length" && ref.fmapAsFiniteSupportParameterTupleObservations.isEmpty then
      throwError "generalise_list_length requires its combined tuple-observer qualifier: {name}"
    unless ref.fmapAsFiniteSupportParameterTupleObservations.isEmpty do
      let expected : HolRef := {
        path := "cakeml/compiler/inference/inferPropsScript.sml", name := "generalise_list_length",
        fmapAsFiniteSupportParameterTupleObservations := #["subst", "out",
          "Flapjack.Compiler.Inference.Infer.Generalise.generaliseListMap", "component_2"] }
      unless ref == expected do
        throwError "invalid generalization length qualifier metadata: {name}"
      let problems ← liftTermElabM <| generaliseLengthQualifiedProblems name ref.path ref.name
        ref.line? #["subst", "out"]
        "Flapjack.Compiler.Inference.Infer.Generalise.generaliseListMap" "component_2" false
      unless problems.isEmpty do
        throwError "invalid generalization length declaration {name}: {problems}"
    if ref.path == "cakeml/compiler/inference/inferScript.sml" && ref.name == "generalise_def" &&
        ref.fmapAsFiniteSupportParameterTupleResult.isEmpty then
      throwError "generalise_def requires its combined map qualifier: {name}"
    if !ref.fmapAsFiniteSupportParameterTupleResult.isEmpty then
      let expected : HolRef := {
        path := "cakeml/compiler/inference/inferScript.sml", name := "generalise_def",
        fmapAsFiniteSupportParameterTupleResult := #["subst", "component_2"] }
      unless ref == expected do
        throwError "invalid generalization qualifier metadata: {name}"
      let problems ← liftTermElabM <| generaliseMapQualifiedProblems name ref.path ref.name
        ref.line? "subst" "component_2" false
      unless problems.isEmpty do
        throwError "invalid generalization map declaration {name}: {problems}"
    if !ref.nestedListRelAsMutual.isEmpty then
      let marker := ``Flapjack.Test.nestedRelationAudit_passed
      match env.getModuleIdxFor? marker with
      | some idx =>
        unless env.header.moduleNames[idx.toNat]! == `Flapjack.Test.NestedRelationAudit do
          throwError "nested-list relation audit marker has the wrong defining module"
      | none => throwError "missing elaborated audit marker for nested-list relation {name}"
    match env.find? name with
    | none => throwError "missing declaration {name}"
    | some info =>
        if ref.path == "HOL/examples/algorithms/unification/triangular/first-order/unifDefScript.sml" &&
            ref.name == "WF_uR" then
          let expected : HolRef := {
            path := "HOL/examples/algorithms/unification/triangular/first-order/unifDefScript.sml",
            name := "WF_uR", fmapAsFiniteSupportTuple := #["component_1"] }
          unless name == `Flapjack.HOL.Unification.uRWellFounded && ref == expected do
            throwError "invalid unification tuple reference on {name}"
          unless unificationRelationReferenceValid
              (HolRef.get? env `Flapjack.HOL.Unification.uREq) do
            throwError "changed imported unification relation reference for {name}"
          let problems ← liftTermElabM unificationTupleElaboratedProblems
          unless problems.isEmpty do
            throwError "invalid unification tuple declaration {name}: {problems}"
        if ref.path == "cakeml/compiler/backend/proofs/bvi_tmcProofScript.sml" &&
            (ref.name == "hypothesis_def" || ref.name == "evaluate_cb") &&
            ref.fmapAsFiniteSupportUniversals.isEmpty then
          throwError "missing TMC universal map qualifier on {name}"
        if !ref.fmapAsFiniteSupportUniversals.isEmpty then
          let hypothesis := ref.name == "hypothesis_def" && ref.fmapAsFiniteSupportUniversals == #["f"] &&
              ref.fmapAsFiniteSupportRelation == #[("BviState", "refs")] &&
              ref.fmapAsFiniteSupportExistentials == #["nextMap", "wrapMap", "workMap"]
          let callBlock := ref.name == "evaluate_cb" && ref.fmapAsFiniteSupportUniversals == #["refs"] &&
              ref.fmapAsFiniteSupportRelation == #[("BviState", "refs"), ("", "f")] &&
              ref.fmapAsFiniteSupportExistentials == #["ordinaryMap", "wrapMap", "auxMap", "workMap"]
          unless ref.path == "cakeml/compiler/backend/proofs/bvi_tmcProofScript.sml" &&
              (hypothesis || callBlock) && ref.line?.isNone && ref.listAsArray.isEmpty && ref.namesAsString.isEmpty &&
              ref.namesAsStringBoundary.isEmpty && ref.fmapAsFiniteSupport.isEmpty &&
              !ref.fmapAsFiniteSupportResult && ref.fmapAsFiniteSupportFunction.isEmpty &&
              ref.fmapAsFiniteSupportTuple.isEmpty && ref.fmapAsFiniteSupportHeterogeneousFunction.isEmpty &&
              ref.fmapAsFiniteSupportParameters.isEmpty && ref.fmapAsFiniteSupportParameterPredicateDomain.isEmpty &&
              !ref.fmapAsFiniteSupportEqualities && !ref.fmapAsFiniteSupportEquality &&
              ref.fmapAsFiniteSupportResultObservations.isEmpty && !ref.fmapAsFiniteSupportParameterObservations &&
              !ref.wordsAsTypeIndexedBitvec && ref.wordDimensionAsWidth.isNone &&
              ref.wordDimensionsAsWidths.isEmpty && !ref.realsAsRationalCuts && ref.nestedListRelAsMutual.isEmpty do
            throwError "invalid TMC universal map reference or binders on {name}"
          if callBlock then
            unless tmcHypothesisReferenceValid
                (HolRef.get? env `Flapjack.Compiler.Backend.BviTmc.Induction.hypothesis) do
              throwError "changed imported TMC hypothesis reference for {name}"
          let problems ← liftTermElabM (if hypothesis then
            tmcHypothesisDeclarationProblems name else tmcCallBlockDeclarationProblems name)
          unless problems.isEmpty do
            throwError "invalid TMC hypothesis {name}: {problems}"
        if !ref.fmapAsFiniteSupportParameterPredicateDomain.isEmpty then
          unless ref.path == "cakeml/compiler/backend/proofs/clos_to_bvlProofScript.sml" &&
              (ref.name == "eval_sim_def" || ref.name == "IMP_semantics_eq") &&
              ref.fmapAsFiniteSupportParameterPredicateDomain == #["code1", "rel"] do
            throwError "invalid predicate-domain reference or binders on {name}"
          let problems ← liftTermElabM
            (predicateDomainDeclarationProblems name (ref.name == "IMP_semantics_eq"))
          unless problems.isEmpty do
            throwError "invalid predicate-domain declaration {name}: {problems}"
        let isRelation := ref.path == "cakeml/compiler/backend/proofs/clos_annotateProofScript.sml" &&
          ref.name == "v_rel" &&
          (name == `Flapjack.Compiler.Backend.ClosAnnotate.ValueRel ||
           name == `Flapjack.Compiler.Backend.ClosAnnotate.EnvOk)
        if ref.path == "cakeml/compiler/backend/proofs/clos_annotateProofScript.sml" &&
            ref.name == "v_rel" && !isRelation then
          throwError "invalid nested-list relation producer {name}"
        if isRelation && !ref.fmapAsFiniteSupport.isEmpty then
          throwError "nested-list relation producer has finite-map qualifier {name}"
        let ((observes, exposes), nestedKnown') := nestedListRelationDependenciesCached env info nestedKnown
        nestedKnown := nestedKnown'
        if !ref.nestedListRelAsMutual.isEmpty then
          if !ref.fmapAsFiniteSupportRelation.isEmpty || !ref.fmapAsFiniteSupportExistentials.isEmpty then
            unless name == `Flapjack.Compiler.Backend.ClosAnnotate.relUpdateThunkSource &&
                ref.path == "cakeml/compiler/backend/proofs/clos_annotateProofScript.sml" &&
                ref.name == "rel_update_thunk" &&
                ref.nestedListRelAsMutual == #["FunctionsRel"] &&
                ref.fmapAsFiniteSupportRelation == #[("State", "refs"), ("State", "code"), ("", "sourceRefs")] &&
                ref.fmapAsFiniteSupportExistentials == #["targetRefs"] &&
                ref.listAsArray.isEmpty && ref.namesAsString.isEmpty && ref.namesAsStringBoundary.isEmpty &&
                ref.fmapAsFiniteSupport.isEmpty && !ref.fmapAsFiniteSupportResult &&
                ref.fmapAsFiniteSupportFunction.isEmpty && ref.fmapAsFiniteSupportTuple.isEmpty &&
                ref.fmapAsFiniteSupportHeterogeneousFunction.isEmpty && ref.fmapAsFiniteSupportParameters.isEmpty &&
                ref.fmapAsFiniteSupportParameterPredicateDomain.isEmpty &&
                !ref.fmapAsFiniteSupportParameterObservations &&
                ref.fmapAsFiniteSupportResultObservations.isEmpty && !ref.fmapAsFiniteSupportEqualities &&
                !ref.fmapAsFiniteSupportEquality && !ref.wordsAsTypeIndexedBitvec &&
                ref.wordDimensionAsWidth.isNone && ref.wordDimensionsAsWidths.isEmpty && !ref.realsAsRationalCuts do
              throwError "invalid nested-list and finite-map thunk-update qualification on {name}"
          let observerScope := name.toString.startsWith "Flapjack.Compiler.Backend.ClosAnnotate." &&
            (ref.path == "cakeml/compiler/backend/proofs/clos_annotateProofScript.sml" ||
             ref.path == "cakeml/compiler/backend/clos_annotateScript.sml")
          unless isRelation || (observerScope && observes && !exposes) do
            throwError "invalid nested-list relation observer {name}"
        else if isRelation || observes || exposes then
          throwError "missing nested-list relation qualifier on {name}"
        let mut qualifiers : List (String × Json) := [
          ("list_as_array", toJson ref.listAsArray),
          ("names_as_string", toJson ref.namesAsString),
          ("names_as_string_boundary", toJson ref.namesAsStringBoundary),
          ("cake_display_word", toJson ref.cakeDisplayWord),
          ("fmap_as_finite_support", toJson ref.fmapAsFiniteSupport),
          ("fmap_as_finite_support_result", toJson ref.fmapAsFiniteSupportResult),
          ("fmap_as_finite_support_function", toJson ref.fmapAsFiniteSupportFunction),
          ("fmap_as_finite_support_result_observations", toJson ref.fmapAsFiniteSupportResultObservations),
          ("fmap_as_finite_support_parameters", toJson ref.fmapAsFiniteSupportParameters),
          ("fmap_as_finite_support_existentials", toJson ref.fmapAsFiniteSupportExistentials),
          ("fmap_as_finite_support_relation",
            toJson (ref.fmapAsFiniteSupportRelation.map (fun entry => if entry.1.isEmpty then entry.2 else s!"{entry.1}.{entry.2}"))),
          ("fmap_as_finite_support_equalities", toJson ref.fmapAsFiniteSupportEqualities),
          ("words_as_type_indexed_bitvec", toJson ref.wordsAsTypeIndexedBitvec)]
        if ref.equalOnWfsSubstitutions then
          qualifiers := qualifiers ++ [("equal_on_wfs_substitutions", toJson true)]
        if ref.setAsListCanonical then
          qualifiers := qualifiers ++ [("set_as_list_canonical", toJson true)]
        if ref.strTreeAsStrings then
          qualifiers := qualifiers ++ [("str_tree_as_strings", toJson true)]
        if ref.fmapAsFiniteSupportEquality then
          qualifiers := qualifiers ++ [("fmap_as_finite_support_equality", toJson true)]
        if ref.fmapAsFiniteSupportEmpty then
          qualifiers := qualifiers ++ [("fmap_as_finite_support_empty", toJson true)]
        if !ref.fmapAsFiniteSupportParameterProductResult.isEmpty then
          qualifiers := qualifiers ++ [
            ("fmap_as_finite_support_parameter_product_result",
              toJson ref.fmapAsFiniteSupportParameterProductResult)]
        if !ref.fmapAsFiniteSupportParameterState.isEmpty then
          qualifiers := qualifiers ++ [
            ("fmap_as_finite_support_parameter_state",
              toJson ref.fmapAsFiniteSupportParameterState)]
        if ref.fmapAsFiniteSupportParameterObservations then
          qualifiers := qualifiers ++ [("fmap_as_finite_support_parameter_observations", toJson true)]
        if !ref.fmapAsFiniteSupportParameterPredicateDomain.isEmpty then
          qualifiers := qualifiers ++ [("fmap_as_finite_support_parameter_predicate_domain",
            toJson ref.fmapAsFiniteSupportParameterPredicateDomain)]
        if !ref.fmapAsFiniteSupportUniversals.isEmpty then
          qualifiers := qualifiers ++ [("fmap_as_finite_support_universals",
            toJson ref.fmapAsFiniteSupportUniversals)]
        if !ref.fmapAsFiniteSupportHeterogeneousFunction.isEmpty then
          qualifiers := qualifiers ++ [
            ("fmap_as_finite_support_heterogeneous_function",
              toJson ref.fmapAsFiniteSupportHeterogeneousFunction)]
        if !ref.fmapAsFiniteSupportParameterTupleResult.isEmpty then
          qualifiers := qualifiers ++ [
            ("fmap_as_finite_support_parameter_tuple_result",
              toJson ref.fmapAsFiniteSupportParameterTupleResult)]
        if !ref.fmapAsFiniteSupportParameterTupleObservations.isEmpty then
          qualifiers := qualifiers ++ [
            ("fmap_as_finite_support_parameter_tuple_observations",
              toJson ref.fmapAsFiniteSupportParameterTupleObservations)]
        if !ref.fmapAsFiniteSupportConjunctUniversals.isEmpty then
          qualifiers := qualifiers ++ [
            ("fmap_as_finite_support_conjunct_universals",
              toJson ref.fmapAsFiniteSupportConjunctUniversals)]
        if !ref.fmapAsFiniteSupportTuple.isEmpty then
          qualifiers := qualifiers ++ [
            ("fmap_as_finite_support_tuple", toJson ref.fmapAsFiniteSupportTuple)]
        if !ref.nestedListRelAsMutual.isEmpty then
          qualifiers := qualifiers ++ [("nested_list_rel_as_mutual", toJson ref.nestedListRelAsMutual)]
        if let some width := ref.wordDimensionAsWidth then
          qualifiers := qualifiers ++ [("word_dimension_as_width", toJson width)]
        if !ref.wordDimensionsAsWidths.isEmpty then
          qualifiers := qualifiers ++ [("word_dimensions_as_widths", toJson ref.wordDimensionsAsWidths)]
        if ref.realsAsRationalCuts then
          qualifiers := qualifiers ++ [("reals_as_rational_cuts", toJson true)]
        if !ref.totalFunctionInhabitants.isEmpty then
          qualifiers := qualifiers ++
            [("total_function_inhabitants", toJson ref.totalFunctionInhabitants)]
        if !ref.holExistentialInhabitants.isEmpty then
          qualifiers := qualifiers ++
            [("hol_existential_inhabitants", toJson ref.holExistentialInhabitants)]
        if !ref.gcLemmaExistentialInhabitants.isEmpty then
          qualifiers := qualifiers ++
            [("gc_lemma_existential_inhabitants", toJson ref.gcLemmaExistentialInhabitants)]
        if !ref.newRefExistentialInhabitants.isEmpty then
          qualifiers := qualifiers ++
            [("new_ref_existential_inhabitants", toJson ref.newRefExistentialInhabitants)]
        if !ref.writeWord64ExistentialInhabitants.isEmpty then
          qualifiers := qualifiers ++
            [("write_word64_existential_inhabitants", toJson ref.writeWord64ExistentialInhabitants)]
        if !ref.holUnusedExistentialInhabitants.isEmpty then
          qualifiers := qualifiers ++
            [("hol_unused_existential_inhabitants", toJson ref.holUnusedExistentialInhabitants)]
        if !ref.holChoiceInhabitants.isEmpty then
          qualifiers := qualifiers ++
            [("hol_choice_inhabitants", toJson ref.holChoiceInhabitants)]
        if !ref.fmapAsFiniteSupportCrossCarrier.isEmpty then
          qualifiers := qualifiers ++
            [("fmap_as_finite_support_cross_carrier",
              toJson ref.fmapAsFiniteSupportCrossCarrier)]
        let mut fields : List (String × Json) := [
          ("lean_name", toJson name.toString),
          ("hol_path", toJson ref.path),
          ("hol_name", toJson ref.name),
          ("qualifiers", Json.mkObj qualifiers)]
        if !ref.realsAsRationalCuts then
          let (reaches, known') := reachesAny env realsTagged known name
          known := known'
          if reaches then
            fields := fields ++ [("inherits_reals_as_rational_cuts", toJson true)]
        -- Theorems state their own `wfs` premises; the domain qualifier is for
        -- definitions, which have no hypothesis to carry the restriction.
        if let some info := env.find? name then
          unless info matches .thmInfo _ do
            let (reaches, wfsKnown') := reachesAny env wfsOnly wfsKnown name (constructors := true)
            wfsKnown := wfsKnown'
            if reaches then
              fields := fields ++ [("reaches_wfs_only_rendering", toJson true)]
        liftIO <| IO.println (Json.mkObj fields).compress

#emit_hol_ref_export
