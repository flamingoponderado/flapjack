# HOL source layout

The primary Pancake modules now use the paths and names of the corresponding
scripts under `cakeml/pancake`. This is a location guide, not a claim that
every definition or theorem in a script has been ported. Declaration-level
provenance is recorded by `@[hol ...]` and checked by
`scripts/check-hol-refs.py --mapping`. The declaration inventory is in
[`HOL-THEOREM-MAP.json`](HOL-THEOREM-MAP.json); CI checks that every tagged
declaration and every theorem or lemma under `Flapjack/Pancake/Proofs` has an
entry, its HOL tag matches the entry, and reviewer and statement-status fields
are present. `pending_statement_review` and
`no_hol_reference_pending_classification` entries are open review work, not
claims of HOL correspondence. `documented_mismatch` records a known source
candidate whose Lean analogue remains untagged because its statement differs;
the mismatch must be explained beside the Lean declaration. The inventory
uses `reviewed_list_as_array` when the HOL list fields are represented by Lean
arrays. For each qualified field, the reference checker requires a same-module
structure field and a `holListArrayWitness_<field>` theorem relating that field
to its HOL list with `RepresentsHOLNodeList`, without assuming that relation in
the witness premises. This checks witness shape and Lean kernel acceptance; it
does not establish cross-language equivalence by itself. Ordinary exact tags retain
`reviewed_exact`. The inventory
recognizes `theorem` and `lemma` declarations only; `#check` commands and
comments do not count as theorem entries or tests. Correctness claims are described in
[`SOUNDNESS.md`](SOUNDNESS.md).

The qualifier covers only the named representation fields; evaluator,
state-transition, error, hypothesis, and conclusion details must still match
HOL. See [`AGENTS.md`](../AGENTS.md#qualify-only-named-list-to-array-state-fields)
for the review rule.

The checked-in `hol4/` directory contains selected vendored HOL scripts used
by existing references. The `HOL/` submodule pins the complete source tree;
references use it for scripts absent from the vendored subset. For example,
the vendored option and sptree scripts match the corresponding files in the
pinned `HOL/` checkout, while `alistScript.sml` is taken from `HOL/`.

## ML bindings versus declarations

`scripts/check-hol-refs.py` recognizes a HOL declaration in two forms: a
definition/theorem header (`Theorem`, `Triviality`, `Definition`, `Datatype`,
`Inductive`, `CoInductive`, `Overload`, `Type`) or an ML `val NAME = ...`
binding. A theorem-valued binding such as
`val llist_shorter_lnth = Q.prove (...)` is a proved result, so a Lean
counterpart may cite it from `@[hol]`. The scanner accepts every
`val NAME =` line and cannot distinguish a proved binding from an arbitrary ML
value, so it does not enforce theorem status: source review is responsible for
never tagging a non-theorem value, and the reference checker only verifies that
the cited name occurs in one of the two syntactic forms.

| HOL script | Lean counterpart |
| --- | --- |
| `HOL/examples/algorithms/unification/triangular/first-order/termScript.sml` | `Flapjack/HOL/Unification/Term.lean` (first-order term carrier) |
| `HOL/examples/algorithms/unification/triangular/first-order/substScript.sml` | `Flapjack/HOL/Unification/Subst.lean` (substitution dependency relation) |
| `HOL/examples/algorithms/unification/triangular/first-order/unifDefScript.sml` | `Flapjack/HOL/Unification/UnifDef.lean` (unification update dependencies) |
| `HOL/examples/algorithms/unification/triangular/first-order/unifPropsScript.sml` | `Flapjack/HOL/Unification/UnifProps.lean` (first-order unifier properties) |
| `HOL/examples/algorithms/unification/triangular/first-order/walkScript.sml` | `Flapjack/HOL/Unification/Walk.lean` (first-order variable walking) |
| `HOL/examples/algorithms/unification/triangular/first-order/walkstarScript.sml` | `Flapjack/HOL/Unification/Walkstar.lean` (first-order substitution normalization) |
| `HOL/examples/algorithms/unification/triangular/first-order/compilation/tcallUnifScript.sml` | `Flapjack/HOL/Unification/TcallUnif.lean` (tail-recursive unification prerequisites) |
| `HOL/examples/algorithms/unification/triangular/first-order/compilation/rmfmapScript.sml` | `Flapjack/HOL/Unification/Rmfmap.lean` (sparse-tree substitution well-formedness) |
| `HOL/src/bag/bagScript.sml` | `Flapjack/Misc/Bag.lean` (polymorphic bag carrier and union laws) |
| `HOL/src/transfer/examples/fmspScript.sml` | `Flapjack/HOL/Transfer/Fmsp.lean` (sparse-tree to finite-map conversion) |
| `HOL/src/finite_maps/alistScript.sml` | `Flapjack/FiniteMap/AlistExact.lean` and its `Lookup.lean` submodule (canonical finite-support association-list map and HOL ALOOKUP) |
| `HOL/src/finite_maps/finite_mapScript.sml` | `Flapjack/FiniteMap/Exact.lean` and its `Exact/` submodules (canonical finite-support maps) |
| `HOL/src/list/src/listScript.sml` | `Flapjack/Misc/List.lean` (shared list-relation results) |
| `HOL/src/list/src/rich_listScript.sml` | `Flapjack/Misc/RichList.lean` (shared rich-list relation results) |
| `HOL/src/num/theories/WhileScript.sml` | `Flapjack/Misc/OptionLeast.lean` (optional least natural witness) |
| `compiler/backend/backend_passesScript.sml` | `Flapjack/Compiler/Backend/BackendPasses/Frontend.lean`, `BackendPasses/Closure.lean`, `BackendPasses/Bvi.lean`, `BackendPasses/Data.lean`, `BackendPasses/Word.lean`, `BackendPasses/WordOptimise.lean` and `BackendPasses/Stack.lean` (explorer snapshots through lab filtering) |
| `compiler/backend/presLangScript.sml` | `Flapjack/Compiler/Backend/PresLang/Config.lean`, `PresLang/Source.lean`, `PresLang/Flat.lean`, `PresLang/Clos.lean`, `PresLang/Bvl.lean`, `PresLang/Bvi.lean`, `PresLang/Data.lean`, `PresLang/Asm.lean`, `PresLang/Lab.lean`, `PresLang/Word.lean` and `PresLang/Stack.lean` (explorer display; representation review and explorer wiring remain open) |
| `compiler/inference/unifyScript.sml` | `Flapjack/Compiler/Inference/Unify.lean` and its `Unify/` submodules (inference unification) |
| `semantics/tokensScript.sml` | `Flapjack/CakeParser/Tokens.lean` |
| `semantics/tokenUtilsScript.sml` | `Flapjack/CakeParser/Tokens.lean` (token destructors) and `Flapjack/Misc/Grammar.lean` (`destTOK`, `destTyvarPT`, `destLf`) |
| `HOL/src/string/stringScript.sml` | `Flapjack/Basis/Pure/MlString.lean` (character classification on the `HolChar` carrier) |
| `compiler/backend/gc/gc_sharedScript.sml` | `Flapjack/Compiler/Backend/GcShared.lean` |
| `compiler/backend/gc/copying_gcScript.sml` | `Flapjack/Compiler/Backend/CopyingGc.lean` (abstract collector definitions; correctness proof remains open) |
| `semantics/lexer_funScript.sml` | `Flapjack/CakeParser/Lexer.lean` |
| `compiler/inference/infer_tScript.sml` | `Flapjack/Compiler/Inference/InferT.lean` and `Flapjack/Compiler/Inference/InferT/Display.lean` (inference types and rendering; source review pending) |
| `compiler/inference/inferScript.sml` | `Flapjack/Compiler/Inference/Infer.lean` and `Flapjack/Compiler/Inference/Infer/` (including executable inference, source-shaped pattern inference, and type-output modules) |
| `compiler/inference/proofs/type_dCanonScript.sml` | `Flapjack/Compiler/Inference/TypeDCanon.lean` and submodules under `Flapjack/Compiler/Inference/TypeDCanon/` |
| `compiler/inference/proofs/inferCompleteScript.sml` | `Flapjack/Compiler/Inference/InferComplete.lean` and submodules under `Flapjack/Compiler/Inference/InferComplete/` |
| `compiler/inference/proofs/infer_eCompleteScript.sml` | `Flapjack/Compiler/Inference/InferEComplete.lean` and submodules under `Flapjack/Compiler/Inference/InferEComplete/` |
| `compiler/inference/proofs/type_eDetermScript.sml` | `Flapjack/Compiler/Inference/TypeEDeterm.lean` and submodules under `Flapjack/Compiler/Inference/TypeEDeterm/` |
| `compiler/parsing/lexer_implScript.sml` | `Flapjack/CakeParser/LexerImpl.lean` |
| `semantics/gramScript.sml` | `Flapjack/CakeParser/Grammar.lean` |
| `compiler/parsing/pegexec_cml_foScript.sml` | `Flapjack/CakeParser/PegChecks.lean` and `Flapjack/CakeParser/PegActions.lean` |
| `compiler/parsing/cmlParseScript.sml` | `Flapjack/CakeParser/CmlParse.lean` |
| `compiler/parsing/fromSexpScript.sml` | `Flapjack/CakeParser/FromSexp.lean` and `Flapjack/CakeParser/FromSexp/Operators.lean`, `Ast.lean`, `Encode.lean`, `Control.lean`, `RoundTrip.lean` (total AST decoders, source-shaped encoders and declaration-level round-trip lemmas; full input-parser correspondence review is open; the translator-bootstrapping `*_alt` decoder family (`sexptype_alt_def`, `sexppat_alt_def`, `sexpexp_alt_def`, `sexpdec_alt_def` and their intro/intro1 theorems) is deliberately unported, because each `_alt_intro` only proves the alt decoder extensionally equal to the main decoder Lean already has, adding no semantics) |
| `HOL/examples/formal-languages/context-free/simpleSexpPEGScript.sml` | `Flapjack/CakeParser/Sexp.lean` (untagged direct, bounded parser; PEG equivalence and CakeML AST conversion remain open) |
| `pancake/pan_to_targetScript.sml` | `Flapjack/Pancake/PanToTarget.lean` |
| `pancake/proofs/pan_to_targetProofScript.sml` | `Flapjack/Pancake/Proofs/PanToTarget.lean` and its `PanToTarget/` submodules |
| `panLangScript.sml` | `Flapjack/Pancake/PanLang.lean` (exact `mlstring`-named syntax over the faithful carriers in `Flapjack/Pancake/PanLang/Shape.lean`, `Flapjack/Pancake/PanLang/Exp.lean` and `Flapjack/Pancake/PanLang/Prog.lean` and `Flapjack/Pancake/PanLang/Decl.lean` (`fun_decl`, `decl`, `struct_info`, byte-ranged production roundtrips and the MlString-keyed struct-context pass-boundary bridge), and follow-ups) |
| `pancake/parser/panLexerScript.sml` | `Flapjack/Pancake/Parser/PanLexer.lean` (faithful `keyword`, `token`, `atom` carriers over `List HolChar` and `MlString`; all definitions and `read_while_thm`, `next_atom_LESS`, `next_token_LESS` ports) |
| `pancake/parser/panPEGScript.sml` | `Flapjack/Pancake/Parser/PanPEG.lean` and submodules under `Flapjack/Pancake/Parser/PanPEG/` (`pancakeNT`, all grammar helpers, `pancake_peg_def`, `FDOM_pancake_peg`, `parse_statement_def`, `parse_def`, `pancake_exec_thm`, `peg0_*` and wellformedness) |
| `pancake/parser/panPtreeConversionScript.sml` | `Flapjack/Pancake/Parser/PanPtreeConversion.lean` (parse-tree conversion definitions over the reviewed PanPEG/PanLexer/PanLang carriers; `butlast` lemmas in `Flapjack/Misc/List/Butlast.lean`) |
| `compiler/backend/word_simpScript.sml` | `Flapjack/Compiler/Backend/WordSimp.lean` |
| `compiler/backend/proofs/word_simpProofScript.sml` | `Flapjack/Compiler/Backend/WordSimp/Proofs/` (`GcWordConst.lean` `is_gc_word_const`) |
| `compiler/backend/proofs/wordConvsProofScript.sml` | `Flapjack/Pancake/Proofs/WordConvs/` |
| `compiler/backend/wordLangScript.sml` | `Flapjack/Pancake/WordLang.lean` |
| `compiler/backend/backendScript.sml` | `Flapjack/Compiler/Backend/Backend.lean`, `Flapjack/Compiler/Backend/Backend/PrimSrcConfig.lean` (`prim_src_config_def`, `prim_src_config_eq`) |
| `compiler/backend/backend_commonScript.sml` | `Flapjack/Compiler/Backend/BackendCommon.lean` and its `BackendCommon/BvlStubs.lean` and `BackendCommon/SmallInt.lean` submodules (`BackendCommon/BoolTags.lean`: Boolean tags; `BackendCommon/ConstructorTags.lean`: list and exception tags) |
| `compiler/backend/proofs/word_depthProofScript.sml` | `Flapjack/Compiler/Backend/WordDepthProof/` (`Helpers.lean` lines 12-146 helper lemmas; `CallGraphLemma.lean` `max_depth_call_graph_lemma` assembled from the per-case `CallGraphLemma/*` pieces; `CallGraph.lean` `max_depth_call_graph`, `max_depth_Call_NONE`) |
| `compiler/backend/flatLangScript.sml` | `Flapjack/Compiler/Backend/FlatLang.lean` (`op`, `ctor_id`, `type_id`, `type_group_id`, `pat`, `pat_bindings_def`, `exp`, `bool_id_def`, `Bool_def`, `SmartIf_def`; the script has no `dec` datatype) |
| `compiler/backend/source_letScript.sml` | `Flapjack/Compiler/Backend/SourceLet.lean` (source `Let`/`Letrec` lifting) |
| `compiler/backend/proofs/source_letProofScript.sml` | `Flapjack/Compiler/Backend/SourceLet/Proofs.lean`, `SourceLet/Proofs/Evaluate.lean`, `SourceLet/Proofs/Repeated.lean`, `SourceLet/Proofs/Correct.lean`, and `SourceLet/Proofs/Semantics.lean` (clocked evaluation, observable semantics preservation, and oracle adjustment) |
| `compiler/backend/proofs/source_to_sourceProofScript.sml` | `Flapjack/Compiler/Backend/SourceToSource/Proofs.lean` (observable semantics preservation and oracle adjustment) |
| `compiler/backend/source_to_sourceScript.sml` | `Flapjack/Compiler/Backend/SourceToSource.lean` (source pass driver; pending statement review) |
| `compiler/backend/proofs/clos_to_bvlProofScript.sml` | `Flapjack/Compiler/Backend/ClosToBvl/Proofs/ClosureArguments.lean`, `InstalledCode.lean`, `ClosureRelation.lean`, `ValueRelation.lean`, `Oracle.lean`, and `StateRelation.lean`, alongside the `Integer.lean` and `Word.lean` primitive results. Evaluation and state-relation candidates are in the adjacent `Evaluate*.lean` and `ValueGrowth.lean` modules. `Semantics.lean` connects initial evaluation to proof-side observable behavior; `InitialState.lean` establishes the entry simulation, `ProgramCode.lean` derives its code premise, and `StubCode.lean` connects generated stubs and prepared compiler output to that simulation. `OracleAnnotations.lean`, `AnnotatedPrepared.lean`, `ChainSyntactic.lean`, `ChainLocations.lean`, `SortPermutation.lean`, `LabelOrigins.lean`, and `NumberedPrepared.lean` incorporate annotation and numbering on the no-optimization path, including distinct prepared labels and future oracle label ranges and distinctness conditional on source auxiliary-code invariants. `NumberKnownSemantics.lean` composes numbering, free-variable removal, known-function optimization and annotation observational results under their source invariants. It also composes tick removal with annotation under their source invariants. Connecting these segments, let-operation optimization and the complete preprocessing driver, proving its auxiliary-code invariants, and reviewing closure-to-BVL carriers remain open. |
| `compiler/backend/clos_to_bvlScript.sml` | `Flapjack/Compiler/Backend/ClosToBvl/Config.lean`, `ClosToBvl/Constants.lean`, `ClosToBvl/Layout.lean`, `ClosToBvl/Layout/Auxiliary.lean`, `ClosToBvl/Sort.lean`, `ClosToBvl/Names.lean`, `ClosToBvl/ExtractName.lean`, `ClosToBvl/ExtractName/Original.lean`, `ClosToBvl/Compile.lean`, `ClosToBvl/SourceCompile.lean`, `ClosToBvl/SourceExps.lean`, `ClosToBvl/SourceInc.lean`, `ClosToBvl/Incremental.lean`, `ClosToBvl/ToBviIncremental.lean`, `ClosToBvl/Proofs/Incremental.lean`, `ClosToBvl/Proofs/SourceCompile.lean`, `ClosToBvl/Proofs/ExpsEquivalence.lean`, `ClosToBvl/Proofs/Accumulator.lean`, `ClosToBvl/Stubs.lean`, `ClosToBvl/Prepared.lean` and `ClosToBvl/Proofs/Total.lean` (checked expression lowering and the wrapper with optional optimizations disabled are proved to succeed; checked conversion equals the source singleton and list forms and original compile_exps/program forms. The incremental wrapper and callback/oracle adapters cover all three optional passes but inlining may exhaust fuel; they are not wired into the executed runtime pipeline and still need HOL correspondence review. Pass semantic correctness remains open). `SourceToFlat/ToBvi.lean` and `SourceToFlat/ToData.lean` compose the restricted checked passes. |
| `compiler/backend/bvl_jumpScript.sml` | `Flapjack/Compiler/Backend/BvlJump.lean` (statement review remains open) |
| `compiler/backend/db_varsScript.sml` | `Flapjack/Compiler/Backend/DbVars.lean` (reviewed variable-set carrier, membership and sparse-tree enumeration) |
| `compiler/backend/clos_annotateScript.sml` | `Flapjack/Compiler/Backend/ClosAnnotate/Free.lean`, `ClosAnnotate/Free/Original.lean`, `ClosAnnotate/Free/OriginalEquivalence.lean`, `ClosAnnotate/Shift.lean`, `ClosAnnotate/Shift/Original.lean`, `ClosAnnotate/Shift/OriginalEquivalence.lean`, and `ClosAnnotate/Original.lean` (source-shaped and optimized traversals and annotation entry points, with their equivalences) |
| `compiler/backend/proofs/clos_annotateProofScript.sml` | `Flapjack/Compiler/Backend/ClosAnnotate/Proofs/` contains the annotation invariants, free-variable and code-location results, primitive and value/state relations, and evaluation proofs. The original-shaped declarations include `AnnotationInvariants/Original.lean`, `CodeLocations/Original.lean`, `FreeVariables/Original.lean`, `Primitive.lean`, `ValueRelation.lean`, `StateRelation/Original.lean`, and `PureEvaluate.lean`; `InstalledSemantics.lean` contains the whole-program observational theorem for arbitrary installed code. |
| `compiler/backend/flat_elimScript.sml` | `Flapjack/Compiler/Backend/FlatElim/Analysis.lean`, `FlatElim/Reachability.lean` and `FlatElim/Proofs/Reachability.lean` (analyses, removal criterion and total closure with a proved sufficient bound; exact whole-pass correspondence remains open, declarations pending statement review); `SourceToFlat/Eliminate.lean` composes the pass with program compilation |
| `compiler/backend/proofs/flat_elimProofScript.sml` | `Flapjack/Compiler/Backend/FlatElim/Proofs/` (global-dependency properties, state relations and elimination simulation; `GlobalLists.lean` covers the append and indexed list properties) |
| `compiler/backend/flat_patternScript.sml` | `Flapjack/Compiler/Backend/FlatPattern/Config.lean`, `FlatPattern/Names.lean`, `FlatPattern/Encode.lean`, `FlatPattern/Decode.lean`, `FlatPattern/BindingsTotal.lean`, `FlatPattern/NaiveTotal.lean`, `FlatPattern/Patterns.lean`, `FlatPattern/CompileTotal.lean` (total pattern branch and expression compilation; declarations pending statement review) |
| `compiler/backend/proofs/flat_patternProofScript.sml` | `Flapjack/Compiler/Backend/FlatPattern/Proofs/` (pattern compiler proof components, including `PatternRowsSame.lean`, source-shaped value-relation rules, induction and cases, maximum-offset bounds, global-initialization invariants, and installation relation) |
| `compiler/backend/flat_to_closScript.sml` | `Flapjack/Compiler/Backend/FlatToClos/Helpers.lean`, `FlatToClos/Arith.lean`, `FlatToClos/CopyByte.lean`, `FlatToClos/Op.lean`, `FlatToClos/Compile.lean` (reviewed expression and declaration lowering, with source equations in `Compile/SourceEquations.lean`; program and incremental lowering remain under review) |
| `compiler/backend/proofs/flat_to_closProofScript.sml` | `Flapjack/Compiler/Backend/FlatToClos/Proofs/` (list-relation prerequisites in `ListRel.lean`, reviewed mutual value/environment and state relations, source-shaped cases and induction in `ValueRelInduction.lean`, the two-conjunct simulation in `CompileCorrectShape.lean`, global-write, closure-safety and syntax preservation, executable initialization, and source-to-closure observational composition). |
| `compiler/backend/proofs/clos_constantProofScript.sml` | `Flapjack/Compiler/Backend/ClosConstant/Proofs/Build.lean`, `ClosConstant/Proofs/Flatten.lean`, `ClosConstant/Proofs/Bounds.lean`, `ClosConstant/Proofs/Reconstruct.lean`, `ClosConstant/Proofs/Hash.lean`, and `ClosConstant/Proofs/HashParts.lean` (source constant-part builder, flattening and reconstruction proofs, and hash-consed compiler correspondence) |
| `compiler/backend/proofs/clos_interpProofScript.sml` | `Flapjack/Compiler/Backend/ClosInterp/Proofs/Globals.lean` (global-write and closure-safety preservation for interpreter insertion), `ClosInterp/Proofs/NoMti.lean` (pre-MTI syntax preservation for interpreter insertion), and other `ClosInterp/Proofs/` modules for interpreter and insertion simulations. |
| `compiler/backend/clos_interpScript.sml` | `Flapjack/Compiler/Backend/ClosInterp/Interpreter.lean`, `ClosInterp/Optimise.lean` (interpreter attachment, runtime expression and incremental optimization; statement review remains open) |
| `compiler/backend/clos_numberScript.sml` | `Flapjack/Compiler/Backend/ClosNumber.lean` (closure location numbering and incremental wrapper; statement review remains open) |
| `compiler/backend/proofs/clos_numberProofScript.sml` | `Flapjack/Compiler/Backend/ClosNumber/Proofs/LocationInvariants.lean`, `LocationBounds.lean`, `LocationDistinct.lean`, `LocationParity.lean`, `LocationLabels.lean`, `NoLabels.lean`, `ObeysMaxApp.lean`, `AnyDests.lean`, `ValueRelation.lean`, `ValueRelationSimp.lean`, `StateRelation.lean`, `SimpleStateRelation.lean`, `Primitive.lean`, `ClosureApplication.lean`, `EvaluateCases.lean`, `LookupVars.lean`, `ThunkUpdate.lean`, `Install.lean`, `InstallTheorem.lean`, `EvaluateInstall.lean`, `Evaluate.lean`, and `Semantics.lean` (location invariants, reviewed value and canonical finite-map state relations, dynamic installation, the reviewed complete mutual evaluator simulation and whole-program observational theorem, and MTI compositions; the latter compositions remain Flapjack-specific). |
| `compiler/backend/clos_fvsScript.sml` | `Flapjack/Compiler/Backend/ClosFvs/Source.lean`, `ClosFvs.lean` and `ClosFvs/Proofs/Production.lean` (reviewed source traversal and kernel-checked agreement with the executed bounded retry, including the production list pass; `Simulation.lean` and `Semantics.lean` connect it to evaluator and whole-program observations) |
| `compiler/backend/proofs/clos_fvsProofScript.sml` | `ClosFvs/Proofs/Relations.lean`, `Primitive.lean`, `Install.lean`, `Force.lean`, `Evaluate.lean`, `EvaluateOp.lean`, `EvaluateApp.lean`, `Simulation.lean`, `Semantics.lean` and `CodeLabels.lean` (reviewed code, function, value, reference and state relations, primitive dispatcher, dynamic installation, thunk updates, clock decrement, full closure inspection, the mutual evaluator theorem, traversal corollary, whole-program observational theorem and code-label preservation) |
| `compiler/backend/clos_callScript.sml` | `Flapjack/Compiler/Backend/ClosCall.lean` and `ClosCall/Proofs/` (free-variable analysis and direct-call conversion with proved sufficient traversal bounds; HOL correspondence remains open) |
| `compiler/backend/proofs/clos_callProofScript.sml` | `Flapjack/Compiler/Backend/ClosCall/Proofs/` |
| `compiler/backend/clos_knownScript.sml` | `Flapjack/Compiler/Backend/ClosKnown/Total.lean`, `ClosKnown/Compile.lean`, `ClosKnown/Inline.lean`, `ClosKnown/Inline/Free.lean`, and `ClosKnown/Proofs/` (known-function analysis, inlining, incremental compilation, and supporting proofs). |
| `compiler/backend/proofs/clos_knownProofScript.sml` | `Flapjack/Compiler/Backend/ClosKnown/Proofs/SimulationTotal.lean` and the surrounding `ClosKnown/Proofs/` modules (optimizer relations, safety, approximation, and mutual evaluator simulation); `ClosKnown/Proofs/Semantics.lean` contains the reviewed whole-program observational theorem. |
| `compiler/backend/clos_ticksScript.sml` | `Flapjack/Compiler/Backend/ClosTicks/Source.lean`, `ClosTicks.lean` and `ClosTicks/Proofs/Production.lean` (source-shaped traversal and kernel-checked agreement with the executed bounded retry) |
| `compiler/backend/proofs/clos_ticksProofScript.sml` | `Flapjack/Compiler/Backend/ClosTicks/Proofs/Relations.lean` ports the simulation relations and basic clock facts; the adjacent `Evaluate*.lean`, `Apply.lean`, `Primitive.lean`, `Install.lean`, `Force.lean` and `Operation.lean` cover the evaluator induction cases. `Simulation.lean` assembles the mutual evaluator theorem, and `Semantics.lean` proves the original whole-program observation theorem and connects it to the executed bounded traversal. |
| `compiler/backend/clos_letopScript.sml` | `Flapjack/Compiler/Backend/ClosLetop/Source.lean`, `ClosLetop.lean` and `ClosLetop/Proofs/Production.lean` (source-shaped traversal and kernel-checked agreement with the executed bounded retry) |
| `compiler/backend/proofs/clos_letopProofScript.sml` | `Flapjack/Compiler/Backend/ClosLetop/Proofs/` contains the reviewed relations, evaluator cases and mutual evaluator theorem in `Simulation.lean`, whole-program observation theorem in `Semantics.lean`, and syntactic invariants including `CodeLocations.lean`, `AppCallDests.lean` and `CodeLabels.lean`. Declaration-specific representation and inherited-assumption details are recorded alongside the declarations and in the theorem map. |
| `compiler/backend/pattern_matching/pattern_commonScript.sml` | `Flapjack/Compiler/Backend/PatternCommon.lean` (position and match-result carriers) |
| `compiler/backend/pattern_matching/pattern_semanticsScript.sml` | `Flapjack/Compiler/Backend/PatternSemantics.lean` (pattern and decision-tree carriers; semantics remains open) |
| `compiler/backend/pattern_matching/pattern_compScript.sml` | `Flapjack/Compiler/Backend/PatternComp/Decision.lean`, `PatternComp/Proofs/RowSelection.lean`, `PatternComp/Proofs/GuardCompilation.lean`, and `PatternComp/Proofs/Correctness.lean` (row rearrangement, decision-tree construction and compiler correctness) |
| `compiler/backend/pattern_matching/pattern_exhScript.sml` | `Flapjack/Compiler/Backend/PatternExh/Matrix.lean`, `PatternExh/Weights.lean`, `PatternExh/Measures.lean`, `PatternExh/Exhaustive.lean`, `PatternExh/Proofs/Match.lean`, and `PatternExh/Proofs/Soundness.lean` (matrix transformations, exhaustiveness recursion, and soundness proofs; source review continues declaration by declaration) |
| `compiler/backend/proofs/source_evalProofScript.sml` | `Flapjack/Compiler/Backend/SourceEval/Proofs.lean` and `Flapjack/Compiler/Backend/SourceEval/Proofs/` (compiler instance and source Eval oracle operations) |
| `compiler/backend/source_to_flatScript.sml` | `Flapjack/Compiler/Backend/SourceToFlat/Config.lean` (carriers `var_name`, `environment`, stores, `next_indices`, `config`), `SourceToFlat/Helpers.lean` (`compile_var` .. `simple_dlet`, lines 46-340 except `compile_exp`), `SourceToFlat/CompileExp.lean` (mutual `compile_exp_def`), `SourceToFlat/CompileDecs.lean` (`compile_decs_def`, `empty_config_def`), `SourceToFlat/CompileProg.lean` (program and incremental compilation before flat elimination and pattern compilation; pending statement review), `SourceToFlat/ToClos.lean`, `SourceToFlat/ToBviIncremental.lean`, `SourceToFlat/ToDataIncremental.lean` and `SourceToFlat/ToWordIncremental.lean` and `SourceToFlat/ToRiscVIncremental.lean` (whole-program closure lowering and checked incremental source-to-RISC-V composition; runtime integration and HOL correspondence remain open) |
| `compiler/backend/proofs/source_to_flatProofScript.sml` | `Flapjack/Compiler/Backend/SourceToFlat/Proofs/CompileExp.lean` (expression-list length prerequisite), `CompileGlobals.lean` (expression global-initialization invariant), `CompileDecGlobals.lean` (declaration and program global-initialization invariants), `BindingCount.lean` (declaration binding counts and counter growth), `BindingGlobals.lean` (allocated global bags and distinct initialization), `GlobalOracle.lean` (incremental oracle global ordering), `CompileFlatGlobals.lean` (complete and incremental pass safety), `SourceToFlat/Proofs/BindLocals.lean` (local-binding definition, namespace composition and pattern binding), `SourceToFlat/Proofs/GlobalEnv.lean` and `GlobalEnvConditions.lean` (global environment carrier and constructor-map assumptions), `SourceToFlat/Proofs/EvaluateLocal.lean` (source-shaped initial global-environment condition and factored simulation), and `SourceToFlat/Proofs/ValueRel.lean`, `ValueRelCases.lean`, `Equality.lean`, `ListConversion.lean`, `PrimitiveType.lean` and `PrimitiveTest.lean` (reviewed value and global-environment relations, with supporting inversion and equality simulation infrastructure); `SourceToFlat/Proofs/PatternStamps.lean` contains constructor-map prerequisites, `SourceToFlat/Proofs/PatternRows.lean` contains pattern-binding preservation and untagged row-selection infrastructure, `SourceToFlat/Proofs/EvaluateMatch.lean` composes row selection with evaluator and body simulations, `SourceToFlat/Proofs/EvaluateApply.lean` composes operand evaluation with primitive operations, and `StateRel.lean`, `StoreUpdate.lean`, `MemoryOps.lean`, `ThunkRel.lean`, `PatternRel.lean`, `PatternSimulation.lean`, `EvaluateCases.lean` and `EvaluateControl.lean` contain untagged state, store-update, memory-operation, thunk, pattern and expression-composition simulations over the factored relations. `SourceToFlat/Proofs/CompileSemantics.lean` composes the factored program simulation with elimination and pattern compilation; `SourceToFlat/Proofs/CompileCorrectShape.lean` assembles the reviewed source-to-flat `compile_correct` statement from its three simulations; end-to-end frontend-to-RISC-V correctness remains open. |
| `compiler/backend/semantics/flatSemScript.sml` | `Flapjack/Compiler/Backend/Semantics/FlatSem.lean` (value, local environment, install configuration and state carriers), `FlatSem/Operations.lean` (value equality and closure application), `FlatSem/Conversions.lean` (list and string conversions), `FlatSem/Primitives.lean` (primitive type checks and literal projection), `FlatSem/Test.lean` (primitive comparisons), `FlatSem/PatternMatch.lean` (pattern and row matching), `FlatSem/Eval.lean` (clock and dynamic-compilation helpers), `FlatSem/Thunk.lean` (thunk inspection and updates), `FlatSem/Apply.lean` with `ApplyFlat.lean`, `ApplyMemory.lean`, `ApplyData.lean`, `ApplyCopy.lean` and `ApplyNumeric.lean` (assembled primitive application), `FlatSem/Evaluate.lean` (untagged fuel-bounded evaluator), `FlatSem/EvaluateExact.lean` with `Measure.lean` (well-founded clocked evaluator and termination infrastructure), and `FlatSem/ApplyClock.lean` and `FlatSem/EvaluateClock.lean` (clock preservation for primitive operations and the complete clocked evaluator, proved by explicit induction). |
| `compiler/backend/semantics/closSemScript.sml` | `Flapjack/Compiler/Backend/Semantics/ClosSem.lean` (value and reference carriers, global lookup, list conversions and equality), `ClosSem/State.lean` (reviewed state and clock operations), `ClosSem/Int.lean` and `ClosSem/Word.lean` (numeric operations), `ClosSem/ApplyBasic.lean`, `ClosSem/ApplyMemory.lean`, `ClosSem/Apply.lean` and `ClosSem/ApplyClock.lean` (primitive dispatcher and clock invariant), `ClosSem/Call.lean` (reviewed closure application and code lookup), `ClosSem/Thunk.lean`, `ClosSem/Install.lean`, and `ClosSem/EvaluateFuel.lean`, `EvaluateExact.lean`, `EvaluateClock.lean` and `Measure.lean` (bounded and clocked unbounded evaluators and clock bounds). Primitive dispatcher and evaluator source review remain pending. |
| `compiler/backend/semantics/bvlSemScript.sml` | `Flapjack/Compiler/Backend/Semantics/BvlSem/Value.lean` and `BvlSem/Int.lean`, `BvlSem/Word.lean`, `BvlSem/Equality.lean`, `BvlSem/State.lean`, `BvlSem/Call.lean`, `BvlSem/Thunk.lean`, `BvlSem/Build.lean`, `BvlSem/ApplyBasic.lean`, `BvlSem/ApplyMemory.lean`, `BvlSem/Conversions.lean`, `BvlSem/MemoryChoice.lean`, `BvlSem/Apply.lean`, `BvlSem/ApplyClock.lean`, `BvlSem/ApplyCode.lean`, `BvlSem/Evaluate.lean`, `BvlSem/EvaluateClock.lean`, `BvlSem/EvaluateLength.lean` and `BvlSem/EvaluateHOL.lean` (value and reference-cell carriers, list encodings, integer, word and equality operations, state, code lookup, thunk inspection, source-shaped constant construction, primitive application with code-frame properties, and clocked evaluation with clock bounds and successful-result length; finite-map product-result qualification remains open). |
| `compiler/backend/semantics/bvlPropsScript.sml` | `Flapjack/Compiler/Backend/Semantics/BvlProps/EvaluateLength.lean`, `BvlProps/EvaluateList.lean`, `BvlProps/EvaluateClockShift.lean`, `BvlProps/EvaluateEvents.lean`, `BvlProps/EvaluateEventsClock.lean`, `BvlProps/ApplyError.lean`, `BvlProps/ApplyClock.lean`, `BvlProps/ApplyCode.lean`, `BvlProps/ApplyEvents.lean`, `BvlProps/FindCode.lean`, `BvlProps/VarBound.lean`, `BvlProps/GetVars.lean`, `BvlProps/BuildRefs.lean`, `BvlProps/ApplyRefs.lean`, and `BvlProps/EvaluateRefs.lean` (reviewed variable-bound predicates, constant-builder, primitive and evaluator domain preservation, result-length, list-sequencing, clock extension, evaluator and primitive event-prefix, primitive-error, primitive clock and code replacement, and code-lookup properties; remaining BVL evaluator properties are open). |
| `compiler/backend/semantics/closPropsScript.sml` | `Flapjack/Compiler/Backend/Semantics/ClosProps/Evaluate.lean` (untagged singleton and error sequencing properties; full append theorem and source correspondence remain open), `ClosProps/Globals.lean` (global-write bags and closure safety), `ClosProps/AppCallDests.lean` (original application and call destination sets), `ClosProps/CodeLocations.lean` (source-shaped closure location traversal; correspondence review remains open), `ClosProps/NoMti.lean` (pre-multi-argument syntax invariant), `ClosProps/Syntactic.lean` (application and function-annotation predicates), and `ClosProps/NoMtiSyntactic.lean` (relationships among the predicates). |
| `compiler/backend/semantics/flatPropsScript.sml` | `Flapjack/Compiler/Backend/FlatProps/` (flat evaluator and simulation properties, including `DoAppState.lean`, `SimpleRelations.lean`, `SimpleEquality.lean`, `SimpleStore.lean`, `SimpleConversions.lean`, `SimpleType.lean`, `SimpleDoApp.lean`, `PatternStructure.lean`, `PatternMatch.lean`, `PatternAppend.lean`, `PatternOutcome.lean`, `PatternList.lean`, `EvaluateList.lean`, `DoAppClock.lean`, `DoAppIO.lean`, `EvaluateClockShift.lean`, `EvaluateClockEvents.lean`, `EvaluateIO.lean`, `EvaluateVars.lean`, `InitialClock.lean`, `SemanticsSimulation.lean`, `StoreValues.lean`, the reviewed `EvaluateMatch.lean` and `InstallConfig.lean` definitions, and `NoMat.lean` for flat-to-closure lowering; remaining correspondence review is pending). |
| `compiler/backend/semantics/bviPropsScript.sml` | `Flapjack/Compiler/Backend/Semantics/BviProps/Clock.lean`, `ApplyGlobal.lean`, `ApplyCode.lean`, and `EvaluateGrowth.lean` (clock facts, untagged primitive clock replacement and evaluator clock extension, and primitive and evaluator global-pointer and code-tree preservation; BVI evaluator correspondence remains open). |
| `compiler/backend/semantics/bviSemScript.sml` | `Flapjack/Compiler/Backend/Semantics/BviSem/State.lean` and `BviSem/Thunk.lean`, `BviSem/Finalise.lean`, `BviSem/ApplyAux.lean`, `BviSem/Install.lean`, `BviSem/Apply.lean`, `BviSem/ApplyClock.lean`, `BviSem/Evaluate.lean`, `BviSem/EvaluateClock.lean` and `BviSem/EvaluateClockFull.lean` (result, reference-map state, clock, thunk inspection, source-shaped primitive dispatch and evaluator, plus primitive and evaluator clock preservation; finalisation, full dispatch and evaluator remain untagged, and pass simulation remains open). |
| `compiler/backend/proofs/bvl_to_bviProofScript.sml` | `Flapjack/Compiler/Backend/BvlToBvi/Proofs/Values.lean`, `AuxCode.lean`, `Names.lean`, `Refs.lean`, `ValueOk.lean`, `RelocationOk.lean`, `BuildOk.lean`, `ApplyOk.lean`, `GlobalOk.lean`, `ThunkOk.lean`, `BlockOk.lean`, `MemoryOk.lean`, `ApplyAllOk.lean`, `EvaluateOk.lean`, `EvaluateAllOk.lean`, `StateRel.lean`, `StateOk.lean`, `CompileCases.lean`, `CompileListCase.lean`, `CompileIfCase.lean`, `CompileLetCase.lean`, `VarList.lean`, `BoundEvaluation.lean`, `AuxCall.lean`, `CompileEmptyLet.lean`, `AuxHandle.lean`, `CompileHandle.lean`, `FindCode.lean`, `CompileForce.lean`, `CompileCall.lean`, `CompileOpError.lean`, `CompileInt.lean`, `CompileNumeric.lean`, `CompileWord.lean`, `CompileLabel.lean`, `CompileBlock.lean`, `CompileBlockObserve.lean`, `CompileBoolTest.lean`, `CompileBlockBounds.lean`, `CompileArrayLength.lean`, `CompileElement.lean`, `RefUpdate.lean`, `CompileArrayUpdate.lean`, `CompileByteUpdate.lean`, `CompileByteRead.lean`, `RefRelocate.lean`, `CompileRef.lean`, `CompileRefArray.lean`, `CompileRefByte.lean`, `CompileArrayBounds.lean`, `CompileByteBounds.lean`, `CompileGlobal.lean`, `CompileDynamicGlobal.lean`, `CompileThunkUpdate.lean`, `CompileThunkAlloc.lean`, `CompileFfi.lean`, `CompileCorrect.lean`, `ListDistinct.lean`, `EqualityRel.lean`, `CompileEquality.lean`, `CompileEqualConst.lean`, `CompileListAppend.lean`, `CompileConsExtend.lean`, `ListLengthStub.lean`, `CompileFromList.lean`, `CompileElemAt.lean`, `CompileCopyByte.lean`, `CompileXorByte.lean`, `CompileStringCmp.lean`, `BuildSimulation.lean`, `CompileUnsupported.lean`, `CopyByteAllocate.lean`, `FromListByteStub.lean`, `CompileFromListByte.lean`, and `DataSemantics.lean` (value relocation, auxiliary-code installation, code-name and reference invariants, evaluator well-formedness, bound-expression environment independence, code lookup correspondence, and untagged list, variable, conditional, let, tick, raise, handler, force, call, operand-failure, integer, word, label, block-constructor, Boolean, block-observation, block-bounds, array-length, indexed-read, array-update, byte-array read/write, reference-allocation, replicated-array allocation, array bounds-check, direct and dynamic global read/write, thunk allocation/update, FFI, reference-aware equality, constant comparison, list-append, block-extension simulation cases, the list-length stub evaluation, list-to-block, fixed-index read, in-place byte-copy, byte XOR, string-comparison, constant-build, GC-configuration, source type-error, allocating byte-copy, byte-list conversion simulations, complete block and thunk operation case dispatch, the reviewed complete BVL-to-BVI expression and whole-program evaluation simulations and generated-label distinctness and namespace properties, and composed BVL-to-data observational agreement through BVL optimization, tail recursion, TMC, and BVI inlining under the pass and oracle conditions; end-to-end compiler correctness remains open). |
| `compiler/backend/bvl_to_bviScript.sml` | `Flapjack/Compiler/Backend/BvlToBvi.lean` and its `BvlToBvi/Config.lean`, `BvlToBvi/Analysis.lean`, `BvlToBvi/CompileOp.lean`, `BvlToBvi/Stubs.lean`, `BvlToBvi/Names.lean`, `BvlToBvi/Compile.lean`, `BvlToBvi/Incremental.lean`, `BvlToBvi/SourceSing.lean`, `BvlToBvi/SourceProgram.lean`, `BvlToBvi/Proofs/AuxCompiler.lean` and `BvlToBvi/Proofs/SourceAgreement.lean` and `BvlToBvi/Proofs/ProgramAgreement.lean` submodules (source-shaped expression and incremental conversion with the original auxiliary tree; the checked incremental conversion agrees for every initial fuel; the configured incremental optimization pipeline threads caches and counters but still needs HOL correspondence review and runtime integration. Semantic pass correctness remains open) |
| `compiler/backend/bvl_inlineScript.sml` | `Flapjack/Compiler/Backend/BvlInline.lean`, `BvlInline/RemoveTicks.lean` and `BvlInline/Proofs/` (inlining, cache analysis, tick removal, let-operation reduction and handler processing with proved sufficient traversal bounds; total tick removal is source-reviewed and connected to the executed bounded traversal; other HOL correspondences remain open) |
| `compiler/backend/proofs/bvl_inlineProofScript.sml` | `Flapjack/Compiler/Backend/BvlInline/Proofs/StateRel.lean`, `BvlInline/Proofs/ApplySimulation.lean`, `BvlInline/Proofs/FindCode.lean`, `BvlInline/Proofs/RemoveTicksSimulation.lean` and `BvlInline/Proofs/CompileProg.lean` (tick-removal state relation, complete primitive and evaluator simulations, and the initial-program evaluation consequence; semantic pass correctness remains open). |
| `compiler/backend/proofs/bvl_handleProofScript.sml` | `Flapjack/Compiler/Backend/BvlHandle/Proofs/` (handler compilation, evaluation, variable-bound, sequence and code-label proofs). |
| `compiler/backend/bvl_handleScript.sml` | `Flapjack/Compiler/Backend/BvlHandle.lean` and `BvlHandle/Proofs/` (handler simplification, live-variable compilation and sequence splitting with proved sufficient traversal bounds; HOL correspondence remains open) |
| `compiler/backend/bvl_constScript.sml` | `Flapjack/Compiler/Backend/BvlConst.lean` and `BvlConst/Proofs/Total.lean` (constant propagation with a proved sufficient traversal bound; HOL correspondence remains open) |
| `compiler/backend/clos_mtiScript.sml` | `Flapjack/Compiler/Backend/ClosMti.lean` and `ClosMti/Proofs/` (argument collection and total multi-argument traversal, with a proof connecting its equations to the executed fuel-based pass) |
| `compiler/backend/proofs/clos_mtiProofScript.sml` | `Flapjack/Compiler/Backend/ClosMti/Proofs/`, including `ValueRelSimps.lean` for the complete value-relation constructor characterization |
| `compiler/backend/bvi_inlineScript.sml` | `Flapjack/Compiler/Backend/BviInline.lean` and `BviInline/Proofs/Total.lean` (wrapper inlining and tick removal with proved sufficient traversal bounds; HOL correspondence and whole-pipeline correctness remain open) |
| `compiler/backend/bvi_tmcScript.sml` | `Flapjack/Compiler/Backend/BviTmc.lean` and `BviTmc/Proofs/` (purity, constructor extraction and TMC conversion with proved sufficient traversal bounds; HOL correspondence and pass correctness remain open) |
| `compiler/backend/bvi_tailrecScript.sml` | `Flapjack/Compiler/Backend/BviTailrec.lean`, `BviTailrec/Analysis.lean`, `BviTailrec/Rewrite.lean` and `BviTailrec/Proofs/` (recursion and type analysis, scans and rewriting with proved sufficient traversal bounds; HOL correspondence and pass correctness remain open) |
| `compiler/backend/bvi_to_dataScript.sml` | `Flapjack/Compiler/Backend/BviToData/Assign.lean`, `BviToData/Compile.lean`, `BviToData/CompileTotal.lean`, `BviToData/CompileSource.lean`, `BviToData/Optimise.lean`, `BviToData/Proofs/Total.lean` and `BviToData/Proofs/CompileSource.lean` (original and rewritten traversals, their agreement, structural properties, and executable compiler agreement; the pass-correctness proof is in the proof-script counterpart below) |
| `compiler/backend/data_liveScript.sml` | `Flapjack/Compiler/Backend/DataLive.lean` (statement review remains open) |
| `compiler/backend/proofs/data_liveProofScript.sml` | `Flapjack/Compiler/Backend/DataLive/Proofs/State.lean`, `Simulation.lean`, `PureError.lean`, `PureBlock.lean`, `PureGlobal.lean`, `PureMemory.lean`, `PureSuccess.lean`, `Accounting.lean`, `PrimitiveGlobal.lean`, `PrimitiveFfi.lean`, `PrimitiveInstall.lean`, `PrimitiveThunk.lean`, `PrimitiveBlockRead.lean`, `PrimitiveBlockAlloc.lean`, `PrimitiveMemoryAlloc.lean`, `PrimitiveMemoryRead.lean`, `PrimitiveMemoryUpdate.lean`, `PrimitiveAll.lean`, `Force.lean`, `ForceTail.lean`, `CallTail.lean`, `CallFrame.lean`, `ForceCall.lean`, `CallNonTail.lean`, `CallHandler.lean`, `EvaluatorForce.lean`, `EvaluatorCall.lean`, `EvaluatorAll.lean`, `CompileAll.lean`, `CompileCorrect.lean` (data liveness state relation, pure-operation lemmas, evaluator simulation, and compiler correctness) |
| `compiler/backend/data_simpScript.sml` | `Flapjack/Compiler/Backend/DataSimp.lean` (statement review remains open) |
| `compiler/backend/proofs/data_simpProofScript.sml` | `Flapjack/Compiler/Backend/DataSimp/Proofs/Correct.lean` (untagged evaluation-preservation proof, including call handlers; HOL evaluator correspondence review remains open) |
| `compiler/backend/data_spaceScript.sml` | `Flapjack/Compiler/Backend/DataSpace/Requirements.lean` and `DataSpace/Compile.lean` (statement review remains open) |
| `compiler/backend/proofs/data_spaceProofScript.sml` | `Flapjack/Compiler/Backend/DataSpace/Proofs/` (code-label preservation, sparse-tree inclusion, cuts, assignment operand preservation, reservation accounting and primitive-space properties; the full resource-variation and pass-correctness results remain open) |
| `compiler/backend/semantics/dataSemScript.sml` | `Flapjack/Compiler/Backend/Semantics/DataSem/Value.lean`, `DataSem/State.lean`, `DataSem/Control.lean`, `DataSem/ControlClock.lean`, `DataSem/Build.lean`, `DataSem/Int.lean`, `DataSem/Finalise.lean`, `DataSem/Equality.lean`, `DataSem/Word.lean`, `DataSem/Heap.lean`, `DataSem/Space.lean`, `DataSem/Stack.lean`, `DataSem/Limits.lean`, `DataSem/ApplyAux.lean`, `DataSem/Conversions.lean`, `DataSem/Apply.lean`, `DataSem/ApplyFields.lean`, `DataSem/ApplyFrame.lean`, `DataSem/ApplyClock.lean`, `DataSem/EvaluateClock.lean`, `DataSem/Evaluate.lean` and `DataSem/Semantics.lean` (value and state carriers, control, primitive dispatch, installation, resource accounting, limits, clocked evaluation, a proved clock bound and observable behavior; full semantic correspondence remains open) |
| `compiler/backend/semantics/dataPropsScript.sml` | `Flapjack/Compiler/Backend/Semantics/DataProps/` (variable lookup, code labels, resource and frame properties, and the resource-field swap results in `HeapSwap.lean`, `CutSwap.lean`, `ResourceSwap.lean`, and `EvaluateResourceSwap.lean`; other evaluator and source-correspondence results remain open) |
| `compiler/backend/proofs/bvi_to_dataProofScript.sml` | `Flapjack/Compiler/Backend/BviToData/Proofs/` (value and state relations, compiler simulation, whole-program behavior and code-label preservation) |
| `compiler/backend/dataLangScript.sml` | `Flapjack/Compiler/Backend/DataLang/Syntax.lean` (syntax and allocation classifications; statement review remains open) |
| `compiler/backend/bvi_letScript.sml` | `Flapjack/Compiler/Backend/BviLet/Helpers.lean`, `BviLet/Compile.lean`, `BviLet/SourceSing.lean`, `BviLet/Proofs/Total.lean` and `BviLet/Proofs/SourceAgreement.lean` (source-shaped total optimizer and its agreement with the executed traversal for every initial fuel) |
| `compiler/backend/proofs/bvi_letProofScript.sml` | `Flapjack/Compiler/Backend/BviLet/Proofs/Environment.lean`, `BviLet/Proofs/EvaluateList.lean`, `BviLet/Proofs/DeleteVar.lean`, `BviLet/Proofs/Let.lean`, `BviLet/Proofs/LetLast.lean`, `BviLet/Proofs/Cases.lean`, `BviLet/Proofs/Calls.lean`, `BviLet/Proofs/Simulation.lean`, `BviLet/Proofs/GeneratedSize.lean`, `BviLet/Proofs/ListCompiler.lean`, and `BviLet/Proofs/CodeLabels.lean` (environment relation, recursive optimizer simulation, evaluation-list and compiler properties, and code-label preservation) |
| `compiler/backend/semantics/wordConvsScript.sml` | `Flapjack/Pancake/WordConvs.lean` |
| `compiler/backend/stackLangScript.sml` | `Flapjack/Compiler/Backend/StackLang.lean`, `Flapjack/Compiler/Encoders/Asm.lean`, `Flapjack/Compiler/Backend/StackLang/Prog.lean`, `Flapjack/Compiler/Backend/StackLang/Overloads.lean` (`While`/`move`/arithmetic overloads, `list_Seq`, `gc_stub_location`), `Flapjack/Compiler/Backend/StackCarrier.lean`, `Flapjack/Compiler/Backend/MlStringBridge.lean` |
| `basis/pure/mlstringScript.sml` | `Flapjack/Basis/Pure/MlString.lean` (`mlstring = implode string`, `string = char list`; HOL `char` modeled by `HolChar = BitVec 8`, the canonical 256-element carrier; `concat_def`), `MlString/CharWord.lean` (byte-character conversions); kernel-checked `String`<->`mlstring` bridge and stack-program embedding in `Flapjack/Compiler/Backend/MlStringBridge.lean` |
| `basis/pure/mllistScript.sml` (`sort`) | `Flapjack/Basis/Pure/MlList.lean` (tagged `sort_def`, with an untagged clause-for-clause rendering of HOL `mergesort_tail`) |
| `compiler/backend/word_allocScript.sml` | `Flapjack/Compiler/Backend/WordAlloc/` (`Expressions.lean` exact expression renaming and live sets) |
| `compiler/backend/word_removeScript.sml` | `Flapjack/Compiler/Backend/WordRemove.lean` |
| `compiler/backend/word_unreachScript.sml` | `Flapjack/Compiler/Backend/WordUnreach.lean` |
| `compiler/backend/word_copyScript.sml` | `Flapjack/Compiler/Backend/WordCopy.lean` |
| `compiler/backend/word_to_wordScript.sml` | `Flapjack/Compiler/Backend/WordToWord/` (`Config.lean` config and `next_n_oracle`; `Compile.lean` `compile_single`, `full_compile_single` and `compile`) |
| `compiler/backend/proofs/word_to_wordProofScript.sml` | `Flapjack/Compiler/Backend/WordToWord/Proofs/` (`CodeRel.lean` `code_rel` and its helpers; `CompileSingle.lean` `FST_compile_single` and `compile_single_lem`; `CompileSingleCorrect/` the `compile_single_correct` case pieces and assembly; `CompileWordToWord.lean` `compile_word_to_word_thm`) |
| `misc/miscScript.sml` (`anub`) | `Flapjack/Misc/Anub.lean` |
| `compiler/backend/data_to_wordScript.sml` | `Flapjack/Compiler/Backend/DataToWord/` (`Config.lean`, `Variables.lean`, `Header.lean`, `Numbers.lean`, `Bytes.lean`, `Locations.lean`, `WordOp.lean`, `Control.lean`, `Stubs.lean`, `Names.lean`, `CallTree.lean` and pointer-layout helpers; partial conversion, full compiler and statement review remain open) |
| `compiler/backend/word_bignumScript.sml` | `Flapjack/Compiler/Backend/WordBignum/` (source-reviewed expression translation, code-construction helpers and total mini compiler, used with a captured polymorphic mini-program; the shallow-to-deep generator and semantic correctness remain open) |
| `compiler/backend/proofs/word_gcFunctionsScript.sml` | `Flapjack/Compiler/Backend/WordGcFunctions.lean` (copying, generational and partial GC definitions and `word_gc_fun`); `WordGcFunctions/Roots.lean` (root `EVERY2`/`LENGTH` theorems) |
| `compiler/backend/proofs/word_allocProofScript.sml` | `Flapjack/Compiler/Backend/WordAlloc/Proofs/` (`StrongLocalsRel.lean` live-scoped lookup transport) |
| `compiler/backend/proofs/word_unreachProofScript.sml` | `Flapjack/Compiler/Backend/WordUnreach/Proofs.lean` |
| `compiler/backend/proofs/word_instProofScript.sml` | `Flapjack/Compiler/Backend/WordInst/Proofs/` (`PullExp.lean` pull_exp/optimize_consts/flatten_exp group, `InstSelect.lean` inst_select_exp_thm/inst_select_thm/inst_select_Loop_helper, `ThreeToTwo.lean` three_to_two_reg family) |
| `compiler/backend/proofs/word_removeProofScript.sml` | `Flapjack/Compiler/Backend/WordRemove/Proofs/` (`CompileState.lean` compile_state group, `Correct.lean` word_remove_correct) |
| `compiler/backend/word_elimScript.sml` | `Flapjack/Compiler/Backend/WordElim/Definitions.lean` (`find_word_loc`, `find_word_ref`, `analyse_word_code`, `remove_word_code`, `remove_word_prog`; not used by `backend_compile`, so no executable-path obligation) |
| `compiler/backend/proofs/word_elimProofScript.sml` | `Flapjack/Compiler/Backend/WordElim/Proofs/` (`Definitions.lean` the location helpers and `word_state_rel`; the analysis, location, stack, memory and state-relation theorem groups follow) |
| `compiler/backend/proofs/word_copyProofScript.sml` | `Flapjack/Compiler/Backend/WordCopy/Proofs/` (`Invariant.lean` CPstate_inv group, `Models.lean` CPstate_models group, `Move.lean` copy_prop_move and invariant preservation, `Store.lean` move/store models and expression congruences, `Inst.lean` copy_prop_inst semantics, `Correct.lean` copy_prop_correct and evaluate_copy_prop) |
| `compiler/backend/word_cseScript.sml` | `Flapjack/Compiler/Backend/WordCse/` (`Knowledge.lean`, `RegisterData.lean`, `InstructionKeys.lean`, `RegisterUses.lean`, `Canonical*.lean`, `FactProducers.lean`, `Join.lean` and `Production*.lean` definitions and clause bodies; `Transform.lean` `word_cseInst`, `word_cse`, `word_common_subexp_elim` and `Seqs`) |
| `compiler/backend/proofs/word_cseProofScript.sml` | `Flapjack/Compiler/Backend/WordCse/Proofs/` (`ListOrder.lean` listCmp laws, `IntersectionInvariant.lean` `invariant_bm_inter_eq`, `IntersectionAccumulator.lean` `bm_inter_eq_acc_thm` and `lookup_bm_inter_eq`, `KnowledgeLemmas.lean` the listCmp-map and `register_read(s)` lemmas, `WfDataPreservation.lean` the `wf_data` preservation section, `DataInvTransport.lean` the `data_inv` transport lemmas, `DataInvUpdates.lean` the `data_inv` knowledge-update lemmas, `FactInsert.lean` the fact-producer correctness group, `MoveLemmas.lean` the move and clock lemmas, `CompCorrect.lean` with `CompCorrect/` cases `comp_correct` and `word_common_subexp_elim_correct`, `Conventions.lean` the syntactic-convention section) |
| `compiler/backend/semantics/wordSemScript.sml` | `Flapjack/Compiler/Backend/Semantics/WordSem/` (`State.lean` carriers, `Accessors.lean` state accessors and `word_exp`, `Env.lean` env/stack/cut helpers, `CallHelpers.lean` call/loop helpers, `Alloc.lean` find_code/gc/alloc/assign, `ShMem.lean` sh_mem_*/share_inst, `Inst.lean` inst_def, `Evaluate.lean` evaluate_def, `EvaluateClock.lean` clock lemmas, `EvaluateInd.lean` rebound evaluate_ind/evaluate_def, `Semantics.lean` semantics_def) |
| `compiler/backend/semantics/wordPropsScript.sml` | `Flapjack/Compiler/Backend/Semantics/WordSem/EnvListSupport.lean` (`env_to_list_lookup_equiv`, over the exact `wordSemEnvToList` result and Spt lookup carriers); `Flapjack/Compiler/Backend/Semantics/WordSem/Props/` (`EvaluateAddClock.lean` clock-constancy lemmas and `evaluate_add_clock`, `EvaluateDecClock.lean` `evaluate_dec_clock`, `LocalsRel.lean` locals_rel family through `locals_rel_evaluate_thm`, `StateConst.lean` the `*_const`/`*_with_const` state-constancy group, `CodeOnlyGrows.lean` `evaluate_code_only_grows` and `evaluate_NONE_stack_size_const`) |
| `compiler/backend/semantics/stackPropsScript.sml` | `Flapjack/Compiler/Backend/StackProps.lean` (recursive `stack_asm_ok` clauses and `addr_ok`, linked to the `asm_config` predicates; `StackProps/EvaluateAddClock.lean` and `StackProps/EvaluateConsts.lean` prove `evaluate_add_clock` and `evaluate_consts` over the exact StackSem evaluator; `StackProps/CallArgs.lean` `call_args_def`) |
| `compiler/backend/semantics/backendPropsScript.sml` | `Flapjack/Compiler/Backend/BackendProps.lean` and `Flapjack/Compiler/Backend/BackendProps/` (label restrictions, set support, pure and stateful compiler/oracle operations, and oracle-state sequences) |
| `compiler/backend/semantics/stackSemScript.sml` | `Flapjack/Compiler/Backend/Semantics/StackSem/State.lean` (exact state/result carriers and canonical finite-support state roundtrip), `StackSem/StateOps.lean` (memory/register/clock primitives), `StackSem/Control.lean` (code lookup and clock clamp/bound), `StackSem/Bitmap.lean` (polymorphic bitmap filter/map and length theorems), `StackSem/WordBitmap.lean` (word bit length and bitmap decoding), `StackSem/StackCodec.lean` (descriptor and recursive stack codecs), `StackSem/Evaluate.lean` (assembled total evaluator), `StackSem/EvaluateDef.lean` (`evaluate` and the 34-clause `evaluate_def`), `StackSem/Semantics.lean` (observational `semantics_def`) |
| `compiler/encoders/asm/asmScript.sml` | `Flapjack/Compiler/Encoders/Asm.lean` (asm_config validity predicates: `reg_ok`, `fp_reg_ok`, `reg_imm_ok`, `offset_ok`, `arith_ok`, `fp_ok`, `cmp_ok`, `inst_ok`; exact carriers `reg_imm`, `addr`, `inst`, `arith`, `fp`, `binop`, `cmp`, `memop`, `asm`) |
| `compiler/encoders/asm/asmSemScript.sml` | `Flapjack/Compiler/Encoders/AsmSem/` (`State.lean` asm_state, `Arithmetic.lean` register/arith updates, `FpUpdates.lean` fp_upd, `Memory.lean` addr/read_mem_word/write_mem_word, `MemOps.lean` mem_load/mem_store/mem_op, `Step.lean` inst/jump_to_offset/asm/asm_step) |
| `compiler/encoders/asm/asmPropsScript.sml` | `Flapjack/Compiler/Encoders/AsmProps/` (`Target.lean` target carrier and target_state_rel, `Encoding.lean` enc_ok/target_ok, `Interference.lean`, `Assertions.lean` asserts/asserts2, `PcCoverage.lean` all_pcs, `Memory.lean` memory-word invariants, `EncoderCorrect.lean` encoder_correct) |
| `compiler/backend/labLangScript.sml` | `Flapjack/Compiler/Backend/LabLang.lean` (generic HOL `lab`, `line`, and `sec` syntax) |
| `compiler/backend/lab_to_targetScript.sml` | `Flapjack/Compiler/Backend/LabProps.lean` (`cbw_to_asm` carrier boundary only; target encoding remains open), `Flapjack/Compiler/Backend/LabToTarget/` (exact encoding/labels/positions/second-pass/padding/remove-labels/shmem-info and the `config`/`compile_lab`/`compile` entry) |
| `compiler/backend/lab_filterScript.sml` | `Flapjack/Compiler/Backend/LabFilter.lean` |
| `misc/miscScript.sml` (`list_subset`) | `Flapjack/Misc/ListSubset.lean` |
| `misc/miscScript.sml` (`opt_bind`) | `Flapjack/Misc/OptBind.lean` |
| `misc/miscScript.sml` (`make_even`) | `Flapjack/Misc/MakeEven.lean` |
| `misc/miscScript.sml` (`toAList_domain`, `empty_sub`) | `Flapjack/Misc/Sptree/ToAList.lean` |
| `misc/miscScript.sml` (`asm_write_bytearray_unchanged_all_words`) | `Flapjack/Misc/AsmWriteBytearrayAllWords.lean` |
| `misc/miscScript.sml` (`copy_shape_def`, `lookup_copy_shape`, `eq_shape_IMP_domain`) | `Flapjack/Misc/Sptree/CopyShape.lean` |
| `misc/miscScript.sml` (`list_size_pair_size_MAP_FST_SND`) | `Flapjack/Misc/List/SizePair.lean` |
| `misc/miscScript.sml` (`ALL_DISTINCT_FLAT`) | `Flapjack/Misc/List/Flatten.lean` |
| `misc/miscScript.sml` (`asm_write_bytearray_def`, `mem_eq_imp_asm_write_bytearray_eq`) | `Flapjack/Misc/AsmWriteBytearray.lean` |
| `misc/miscScript.sml` (`lookup_vars`) | `Flapjack/Misc/LookupVars.lean` |
| `compiler/backend/proofs/lab_filterProofScript.sml` | `Flapjack/Compiler/Backend/LabFilter/Proofs.lean` (submodules in `LabFilter/Proofs/`) |
| `compiler/backend/proofs/lab_to_targetProofScript.sml` | `Flapjack/Compiler/Backend/LabToTarget/` (code similarity and structural preservation; `ShareMemDomain.lean` share_mem_domain_code_rel, `ShareMemState.lean` share_mem_state_rel) |
| `compiler/backend/proofs/backendProofScript.sml` | `Flapjack/Compiler/Backend/BackendProof/` (`MachineInit.lean`, `WordToStackSfs.lean`, `CompileLab.lean`, `ConfigOk.lean`, `ConfigTuple.lean`, and `ReadLimits.lean`) |
| `compiler/backend/proofs/backend_itreeProofScript.sml` | `Flapjack/Compiler/Backend/Proofs/BackendItreeProof.lean` (the itree compiler-correctness relations and definitions through `trace_rel_IMP_bisimilar_up_to_oom`) and `Flapjack/Compiler/Backend/Proofs/BackendItreeProof/OraclePreservation.lean` (its private trace-prefix helpers and `oracle_IMP_itree_preservation`) |
| `compiler/backend/proofs/data_to_wordProofScript.sml` | `Flapjack/Compiler/Backend/DataToWord/Proofs/` (`OptionLe.lean`, `Space.lean`, `Control.lean`, `JoinEnv.lean`, `WordTest.lean`, `ThunkBits.lean`, `JumpExc.lean`, and `ValueLoc.lean` for option, space-accounting, environment-cut, thunk-bit, exception-unwinding and value-location lemmas; `Gc/` for the gc section) |
| `compiler/backend/proofs/data_to_word_bignumProofScript.sml` | `Flapjack/Compiler/Backend/DataToWord/Proofs/Bignum/` (address expression evaluation) |
| `compiler/backend/semantics/labPropsScript.sml` | `Flapjack/Compiler/Backend/LabProps.lean` (`line_ok_pre`, `sec_ok_pre`, and `all_enc_ok_pre`; asm/config carrier bridge remains explicit) |
| `compiler/backend/semantics/labPropsScript.sml` | `Flapjack/Compiler/Backend/LabProps.lean` (`line_ok_pre`, `sec_ok_pre`, and `all_enc_ok_pre`; asm/config carrier bridge remains explicit) |
| `compiler/backend/semantics/labSemScript.sml` | `Flapjack/Compiler/Backend/LabSem.lean` (`is_Label`) |
| `semantics/astScript.sml` | `Flapjack/AstHOL.lean` (exact `ast$shift`, `opb`), `Flapjack/AstHOL/BackendOperators.lean` (`word_size`, `thunk_mode`, `thunk_op`, `test`), `Flapjack/AstHOL/LitOp.lean` (`lit`, `arith`, name abbreviations, `prim_type`, `op`, `op_class`, `getOpClass_def`, `lop`), `Flapjack/AstHOL/Syntax.lean` (`ast_t`, `pat`, `exp`, `type_def`, `dec`, `pat_bindings_def`, `every_exp_def`) |
| `semantics/gramScript.sml` | `Flapjack/CakeParser/Grammar.lean`, `Flapjack/CakeParser/CfgGrammarCore.lean`, and `Flapjack/CakeParser/CfgGrammar.lean` (operator classes and grammar patterns generated from pinned HOL capture). `CfgValidation.lean` and `CfgLocation.lean` prove Flapjack's executable checks agree with generic grammar and location validity; full grammar and PEG correspondence remain open. |
| `semantics/typeSystemScript.sml` | `Flapjack/TypeSystemHOL.lean` and `Flapjack/TypeSystemHOL/Environments.lean`, `Flapjack/TypeSystemHOL/TypeNames.lean`, and `Flapjack/TypeSystemHOL/Patterns.lean`, `Flapjack/TypeSystemHOL/Operators.lean` and `Flapjack/TypeSystemHOL/Expressions.lean`, `Flapjack/TypeSystemHOL/Values.lean`, and `Flapjack/TypeSystemHOL/Declarations.lean` (type carrier, environments, pattern and operator typing; expression and declaration encodings and source review remain open) |
| `HOL/examples/formal-languages/context-free/grammarScript.sml` | `Flapjack/Misc/Grammar.lean` (generic parse trees, grammar and validity; CakeML grammar correspondence remains open) |
| `HOL/examples/formal-languages/context-free/locationScript.sml` | `Flapjack/Misc/Location.lean` and `Flapjack/Misc/Location/Merge.lean` (source positions and location merging) |
| `semantics/semanticsScript.sml` | `Flapjack/SemanticsHOL.lean` and `Flapjack/SemanticsHOL/Typed.lean` (clock-indexed behavior, source state, parser relation, post-parse semantics and source initialization) |
| `semantics/semanticPrimitivesScript.sml` | `Flapjack/SemanticPrimitivesHOL.lean` and its `PatternMatch`, `Operations`, `Conversions`, `Thunk`, `EvalState`, `Concrete`, `Eval`, `Control`, `Array`, `Primitives`, `Compare`, `Test`, `Apply`, `ApplyNumericCore`, `NumericConversion`, `Arithmetic`, `ConversionCorrespondence`, `ArithmeticCorrespondence`, and `ApplyNumeric` submodules (source values, evaluator state, pattern matching, primitive helpers, guarded conversions and source application) |
| `semantics/alt_semantics/smallStepScript.sml` | `Flapjack/AltSemantics/SmallStep.lean` (`exp_val_exn`, `decl_ctxt_frame`, `decl_ctxt`, `empty_dec_env`, `lift_dec_env`, `collapse_env`, and the complete smallStep expression/declaration step semantics) |
| `semantics/alt_semantics/proofs/smallStepPropsScript.sml` | `Flapjack/AltSemantics/SmallStepProps.lean` (complete port of the small-step properties script, including safety, application errors, declaration contexts and divergence) |
| `semantics/alt_semantics/bigStepScript.sml` | `Flapjack/AltSemantics/BigStep.lean` (the four inductive blocks `opClass`, `evaluate`, `evaluate_dec` and `dec_diverges`, plus `evaluate_dec_cases`) |
| `semantics/alt_semantics/proofs/bigStepPropsScript.sml` | `Flapjack/AltSemantics/BigStepProps.lean` (stamp/eval-state preservation, `opClass_11`, type/exception-state independence, and IO-event monotonicity of the relational big-step semantics) |
| `semantics/alt_semantics/proofs/bigClockScript.sml` | `Flapjack/AltSemantics/BigClock.lean` (expression clock properties and `add_to_counter` through `big_clocked_to_unclocked_list`) and `Flapjack/AltSemantics/BigClock/Decs.lean` (declaration clock properties, well-founded declaration induction, total declaration evaluation and no-timeout; complete port of the script) |
| `semantics/alt_semantics/proofs/interpScript.sml` | `Flapjack/AltSemantics/Interp.lean` (the functional big-step result functions and result-state monad helpers, the `run_eval`/`run_eval_list`/`run_eval_match` equations, the `run_eval_dec`/`run_eval_decs` equations and their evaluation specifications and determinism; complete port of the script) |
| `semantics/alt_semantics/proofs/funBigStepEquivScript.sml` | `Flapjack/AltSemantics/FunBigStepEquiv.lean` (complete port of the functional-to-relational big-step equivalence script, including `list_result_INJ`, the expression/match interpretation equality, declaration interpretation equality, and the four functional-evaluation equivalences) |
| `semantics/alt_semantics/proofs/bigSmallInvariantsScript.sml` | `Flapjack/AltSemantics/BigSmallInvariants.lean` (the auxiliary relations `evaluate_ctxt`, `evaluate_ctxts`, `evaluate_state`, `evaluate_dec_ctxt`, `evaluate_dec_ctxts`, `evaluate_dec_state`, and `lift_dec_result`) |
| `semantics/alt_semantics/proofs/bigSmallEquivScript.sml` | `Flapjack/AltSemantics/BigSmallEquiv/Basic.lean` (state/result projections and the first local lemmas), `Flapjack/AltSemantics/BigSmallEquiv/ExpToSmall.lean` (`big_exp_to_small_exp`), `Flapjack/AltSemantics/BigSmallEquiv.lean` (remaining expression and local lemmas), `Flapjack/AltSemantics/BigSmallEquiv/Decs.lean` (`e_diverges_big_clocked` through `small_big_decs_equiv_diverge`) and `Flapjack/AltSemantics/BigSmallEquiv/DecProps.lean` (the declaration-result, empty-context, totality, io-event monotonicity and prefix-lub helper lemmas), and `Flapjack/AltSemantics/BigSmallEquiv/Timeout.lean` (`big_exp_to_small_exp_timeout` and the declaration timeout lemmas) |
| `semantics/alt_semantics/proofs/determScript.sml` | `Flapjack/AltSemantics/Determ.lean` (big-step expression and declaration determinism, TC/RTC confluence and determinism, `Rerr_to_decl_step_result`, and the small-step declaration evaluation characterization and determinism) |
| `semantics/alt_semantics/itree_semanticsScript.sml` | `Flapjack/AltSemantics/ItreeSemantics.lean` (the itree-based source semantics definitions over the path-function `HolDivItree` carrier from `Flapjack/Misc/DivItree.lean`, and the greatest-fixed-point `safe_itree` relation) |
| `semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml` | `Flapjack/AltSemantics/ItreeSemanticsProps.lean` (step-counting and relation definitions, and the first group of properties through `lprefix_lub_LTL`; the remaining properties are still to port) |
| `semantics/alt_semantics/proofs/alt_semanticsScript.sml` | `Flapjack/AltSemantics/AltSemantics.lean` (`big_step_semantics`, `small_step_semantics` and `itree_semantics`, relating the top-level observational semantics to the relational big-step, relational small-step and itree semantics) |
| `HOL/src/coalgebras/itreeScript.sml` | `Flapjack/Misc/DivItree.lean` (the Div-carrying `HolDivItree` carrier over HOL's exact three-constructor `itree_el`, with `Return ARB` rendered by `holArb`/`total_function_inhabitants`; constructors, case principle and `itree_unfold_err`, plus `iset`, `ifinite`, `itruncate`, `at_path`, `ievery` and `iexists`) |
| `semantics/proofs/semanticPrimitivesPropsScript.sml` | `Flapjack/SemanticPrimitivesProps/` (store-entry, match-result mapping in `MatchMap.lean`, result relation, environment extension, recursive lookup and primitive conversion and arithmetic properties; remaining correspondence review is pending) |
| `semantics/evaluateScript.sml` | `Flapjack/EvaluateHOL.lean` and its `Definition`, `Measure`, `Clock`, `ClockFull`, and `Induction` submodules (clock and result helpers, the mutually recursive evaluator, and its induction principle; full source and carrier review pending) |
| `semantics/namespaceScript.sml` | `Flapjack/NamespaceHOL.lean` (`alist`, `namespace`, `id` and every namespace operation of lines 14-117) |
| `semantics/proofs/namespacePropsScript.sml` | `Flapjack/NamespaceProps.lean` (namespace operation properties) |
| `semantics/primTypesScript.sml` | `Flapjack/PrimTypesHOL.lean` and `Flapjack/PrimTypesHOL/Types.lean` (primitive declaration program, semantic initialization and declarative type environment) |
| `semantics/proofs/primSemEnvScript.sml` | `Flapjack/PrimSemEnv.lean` (primitive semantic environment proof) |
| `semantics/proofs/typeSoundInvariantsScript.sml` | `Flapjack/TypeSoundInvariants.lean` and submodules (source type-soundness invariant) |
| `semantics/proofs/weakeningScript.sml` | `Flapjack/TypeSysProps/Weakening.lean` (constructor-environment, type-environment and pattern weakening, including the local `type_e_weakening_lem`, `weak_tenvE_bind_tvar2` and `remove_lambda_prod` ports) |
| `semantics/proofs/typeSysPropsScript.sml` | `Flapjack/TypeSysProps/` (`Abbrev`, `Constructor`, `CtMap`, `CtMapOk`, `CtorTenvMap`, `DbSubst`, `DeclTyping`, `DeclTypingTenvOk`, `Environment`, `Expression`, `ExpressionSubst`, `Freevars`, `Pattern`, `PatternBvl`, `PatternSubst`, `SubstInc`, `TenvEmpty`, `TenvValExp`, `TypingLists`, `ValueTypingFreevars`, `ValueTypingSubst`, `Weakening`) |
| `compiler/backend/stack_namesScript.sml` | `Flapjack/Compiler/Backend/StackNames.lean` |
| `compiler/backend/proofs/stack_namesProofScript.sml` | `Flapjack/Compiler/Backend/StackNames/` (`NamesOk.lean` names_ok lemmas, `AsmAdmissibility/` stack_asm_ok, `Proofs/RenameState.lean` rename_state group over the MAP_KEYS rendering in `Flapjack/FiniteMap/MapKeys.lean`, `Proofs/CompCorrect.lean` comp_correct, `Proofs/CompileSemantics.lean` compile_semantics(_alt), `Proofs/MakeInit.lean` make_init_def/make_init_semantics, `Proofs/LabelsCallArgs.lean` stack_names_lab_pres/stack_names_call_args) |
| `compiler/backend/riscv/export_riscvScript.sml` | `Flapjack/RiscV/CakeArtifactFormat.lean` and `Flapjack/RiscV/ArtifactFormat.lean` (Flapjack formatting infrastructure; returning and non-returning outputs tested against the pinned HOL exporter, source correspondence remains pending) |
| `compiler/backend/riscv/riscv_configScript.sml` | `Flapjack/Compiler/Backend/RiscVConfig/Names.lean` (submodules in `RiscVConfig/`, e.g. `BackendConfig.lean`) |
| `compiler/compilerScript.sml` | `Flapjack/Compiler/Compiler.lean` (`pancake_backend_conf_def`; the GC-free RISC-V `backend_config_ok` corollary is untagged in `Flapjack/Compiler/Backend/RiscVConfig/PancakeConfigOk.lean`) |
| `compiler/backend/riscv/proofs/riscv_configProofScript.sml` | `Flapjack/Compiler/Backend/RiscVConfig/Proofs.lean` |
| `compiler/backend/mips/mips_configScript.sml` | `Flapjack/Compiler/Backend/Mips32Config/Names.lean` (`mips_names_def`) and `Flapjack/Compiler/Backend/Mips32Config/BackendConfig.lean` (`mips_backend_config_def`) |
| `compiler/encoders/arm8/arm8_targetScript.sml` | `Flapjack/Compiler/Encoders/Arm8/Target.lean` (`arm8_ast`/`arm8_enc` for the emitted instruction subset), `Flapjack/Compiler/Encoders/Arm8/Encode.lean` (instruction encodings and `EncodeBitMask`), `Flapjack/Compiler/Encoders/Arm8/Configuration.lean`; the L3 instances are `Flapjack/Compiler/Encoders/Arm8/L3/Ast.lean` (`arm8_encode`/`arm8_encode_fail`/`arm8_ast`/`arm8_enc`), `L3/Configuration.lean` (`arm8_config`, `arm8ConfigL3_encOk`), `L3/Target.lean` (`arm8_proj_def`, `arm8_ok_def`, `arm8_next_def` over the L3 `arm8_state` carrier) and `L3/Target/State.lean` (`arm8_target_def`), see `docs/ARM8.md` |
| `HOL/examples/l3-machine-code/arm8/model/arm8Script.sml` | `Flapjack/Compiler/Encoders/Arm8/Encode.lean` (`ShiftType` and `MoveWideOp` L3 datatype ports), `Flapjack/Compiler/Encoders/Arm8/L3/Types.lean` (`arm8_state`, `instruction`, `LoadStore`, `Data`, `System` and the other model datatype carriers), `Flapjack/Compiler/Encoders/Arm8/L3/Defs.lean` (the mechanical renderings of `Fetch`/`Decode`/`Run`/`Next`/`NextStateARM8`/`Encode` and their closure, drift-checked against the committed `scripts/l3/arm8_defs.sexp.gz` export by `scripts/l3/check-renderings.py`), see `docs/ARM8.md` |
| `compiler/backend/arm8/arm8_configScript.sml` | `Flapjack/Compiler/Backend/Arm8Config/Names.lean` (`arm8_names_def`) and `Flapjack/Compiler/Backend/Arm8Config/BackendConfig.lean` (Flapjack-specific full configuration) |
| `compiler/backend/arm8/proofs/arm8_configProofScript.sml` | `Flapjack/Compiler/Backend/Arm8Config/ProofsL3.lean` (`is_arm8_machine_config_def`, `arm8_machine_config_ok` and `arm8_init_ok` over the L3 `arm8_state`/`arm8_proj` carriers; `Flapjack/Compiler/Backend/Arm8Config/Proofs.lean` is the deliberately untagged closed-model instance) |
| `compiler/backend/arm8/export_arm8Script.sml` | `Flapjack/Arm8/NativeCLIAdapter.lean` (Pancake `ret = F`, `pk = T` assembly frame) |
| `compiler/encoders/arm8/proofs/arm8_targetProofScript.sml` | `Flapjack/Compiler/Encoders/Arm8/TargetProof.lean` (structural length lemmas), `Flapjack/Compiler/Encoders/Arm8/L3/CorrectnessEncoding/` (`arm8_encoder_correct`'s 64 case theorems, `arm8_target_ok` as `arm8TargetL3_targetOk`, and the assembling `arm8EncoderCorrectL3`) and `Flapjack/Compiler/Encoders/Arm8/Machine/` (Flapjack-specific closed ARMv8 machine model with `arm8EncoderCorrect`; its decoder/executor are not ports of `arm8Script.sml`, unlike the `ShiftType`/`MoveWideOp` types above) |
| `compiler/backend/x64/x64_configScript.sml` | `Flapjack/Compiler/Backend/X64Config/Names.lean` (`x64_names_def`) and `Flapjack/Compiler/Backend/X64Config/BackendConfig.lean` (Flapjack-specific full configuration) |
| `compiler/encoders/x64/x64_targetScript.sml` | `Flapjack/Compiler/Encoders/X64/Target.lean` (`x64_ast`/`x64_encode`/`x64_enc` for the emitted instruction subset), `Flapjack/Compiler/Encoders/X64/Encode.lean` (instruction encodings); see `docs/X64.md` |
| `HOL/examples/l3-machine-code/x64/model/x64Script.sml` | `Flapjack/Compiler/Encoders/X64/Encode.lean` (the encoding helpers and emitted ModRM/SSE forms only); the machine model is Flapjack-specific, see `docs/X64.md` |
| `compiler/backend/x64/export_x64Script.sml` | `Flapjack/X64/NativeCLIAdapter.lean` (Pancake `ret = F`, `pk = T` assembly frame) |
| `compiler/encoders/x64/proofs/x64_targetProofScript.sml` | `Flapjack/Compiler/Encoders/X64/TargetProof.lean` (encoded lengths, `encOk x64Config`, `targetOk x64Target`; `x64_encoder_correct` is not ported) and `Flapjack/Compiler/Encoders/X64/Machine/` (Flapjack-specific closed x86-64 machine model with `x64EncoderCorrect`; its decoder/executor are not ports of `x64Script.sml`) |
| `compiler/backend/stackLangScript.sml` (shared-word `prog`) | `Flapjack/Compiler/Backend/StackCarrier.lean` |
| `compiler/backend/stack_removeScript.sml` | `Flapjack/Compiler/Backend/StackRemove.lean` (`max_stack_alloc`, `word_offset`, `store_list`, `store_length`, `stack_err_lab`, `halt_inst`; also the tagged stackLang instruction overloads `left_shift_inst`/`right_shift_inst`/`const_inst`/`load_inst`/`store_inst` over the exact `HolProg` carrier) |
| `compiler/backend/proofs/stack_removeProofScript.sml` | `Flapjack/Compiler/Backend/StackRemove.lean` (`is_SOME_Word`, `read_mem`/`LENGTH_read_mem`, `addresses`/`IN_addresses`; `names_ok` Prop-shaped tag); full native code relation in `Flapjack/Compiler/Backend/StackRemove/Proofs/CodeRelation.lean` |
| `HOL/examples/machine-code/hoare-triple/set_sepScript.sml` | `Flapjack/Misc/SetSep.lean` (generic paired function graph and heap predicates) |
| `compiler/backend/proofs/stack_allocProofScript.sml` | `Flapjack/Compiler/Backend/StackAlloc/Proofs/` (`WordLemmas.lean` word/bit-length lemmas, `Bitmap.lean` bitmap list lemmas and `enc_dec_stack`, `GcBitmaps.lean` proof-side GC definitions, `Unroll.lean` bitmap-collector unrolling theorems, `Submap.lean` SUBMAP lemmas, `CodeThm/` GC code simulation theorems) |
| `compiler/backend/stack_allocScript.sml` | `Flapjack/Compiler/Backend/StackAlloc.lean` (generic `next_lab`; executable pass counterpart remains `Flapjack/StackAlloc.lean`); `StackAlloc/GcCode.lean` (GC stub code); `StackAlloc/Compile.lean` (`next_lab`, `comp`, `prog_comp`, `stubs`, `compile` over `HolProg`) |
| `compiler/backend/stack_to_labScript.sml` | `Flapjack/Compiler/Backend/StackToLab.lean`, `Flapjack/Compiler/Backend/StackToLab/Native.lean` (`flatten`, `prog_to_section`), `Flapjack/Compiler/Backend/StackToLab/Compile.lean` (`is_gen_gc`, `config`, `compile`, `compile_no_stubs`) |
| `compiler/backend/reg_alloc/parmoveScript.sml` | `Flapjack/Compiler/Backend/Parmove.lean` |
| `compiler/backend/word_to_stackScript.sml` | `Flapjack/Compiler/Backend/WordToStack.lean`, `Flapjack/Compiler/Backend/WordToStackRegFormat.lean` |
| `compiler/backend/proofs/word_to_stackProofScript.sml` | `Flapjack/Compiler/Backend/WordToStack/Proofs/` (theorem groups, including `StackSize.lean`) |
| `panStaticScript.sml` | `Flapjack/Pancake/PanStatic.lean` |
| `pan_simpScript.sml` | `Flapjack/Pancake/PanSimp.lean` |
| `pan_structsScript.sml` | `Flapjack/Pancake/PanStructs.lean` |
| `proofs/pan_structsProofScript.sml` | `Flapjack/Pancake/Proofs/PanStructs.lean` |
| `pan_globalsScript.sml` | `Flapjack/Pancake/PanGlobals.lean` |
| `proofs/pan_globalsProofScript.sml` | `Flapjack/Pancake/Proofs/PanGlobals.lean`, `PanGlobals/ShapeInfrastructure.lean` |
| `proofs/pan_to_crepProofScript.sml` | `Flapjack/Pancake/Proofs/PanToCrep.lean`, `PanToCrep/CompileProgParams.lean`, `PanToCrep/Primop.lean` |
| `pan_to_crepScript.sml` | `Flapjack/Pancake/PanToCrep.lean`, `PanToCrep/Compile.lean`, `PanToCrep/CompileProg.lean` |
| `pan_to_wordScript.sml` | `Flapjack/Pancake/PanToWord.lean` |
| `crepLangScript.sml` | `Flapjack/Pancake/CrepLang.lean`, `Flapjack/Pancake/CrepLang/Exp.lean` (exact width-indexed `CrepExpHOL`), `Flapjack/Pancake/CrepLang/Prog.lean` (exact width-indexed `CrepProgHOL`) |
| `crep_arithScript.sml` | `Flapjack/Pancake/CrepArith.lean` |
| `crep_inlineScript.sml` | `Flapjack/Pancake/CrepInline.lean`, `CrepInline/Pass.lean` |
| `crep_to_loopScript.sml` | `Flapjack/Pancake/CrepToLoop.lean`, `CrepToLoop/Optimise.lean` |
| `proofs/crep_to_loopProofScript.sml` | `Flapjack/Pancake/CrepToLoop/StateRel.lean` (proof relations and exact `mem_lookup_fromalist_some` port) |
| `misc/miscScript.sml` (`spt`/`num_set`) | `Flapjack/Misc/Sptree.lean` (exact `spt` inductive carrier + tagged `num_set` abbrev; `Spt` itself untagged because HOL/src is outside cakeml) |
| `loopLangScript.sml` | `Flapjack/Pancake/LoopLang.lean` (exact exp/loop_arith/prog carriers, now over the exact `unit spt`-backed `NumSet`; executable `LoopProg` bridge tracked by .18.5.17.1.1) |
| `loop_callScript.sml` | `Flapjack/Pancake/LoopCall.lean`, `LoopCall/IsLoad.lean` |
| `proofs/loop_callProofScript.sml` | `Flapjack/Pancake/Proofs/LoopCall/CompileCorrect.lean` (`labels_in_def`, `compile_correct`) |
| `loop_liveScript.sml` | `Flapjack/Pancake/LoopLive.lean`, `LoopLive/Fixedpoint.lean` |
| `proofs/loop_liveProofScript.sml` | `Flapjack/Pancake/Proofs/LoopLive/CompileCorrect.lean` (`compile_correct` and its case pieces), `LoopLive/Optimise.lean` (`mark_correct`, `comp_correct`, `optimise_correct`) |
| `proofs/loop_to_wordProofScript.sml` | `Flapjack/Pancake/Proofs/LoopToWord/` (`EveryInstOkLess.lean`: `loop_inst_ok_def` and the `every_inst_ok_less` section, lines 2285-2380; other sections in sibling modules) |
| `loop_to_wordScript.sml` | `Flapjack/Pancake/LoopToWord.lean` |
| `semantics/panSemScript.sml` | `Flapjack/PanValueFfiClockSemantics.lean`, `Flapjack/Pancake/Semantics/PanSem.lean`, `PanSem/Primop.lean`, `PanSem/ValueHOL.lean`, `PanSem/MemLoadHOL.lean`, `PanSemStateEval.lean`, `PanSem/Semantics.lean` (exact `semantics_def` over `evaluateHOLFiniteState`) |
| `semantics/pan_itreeSemScript.sml` | `Flapjack/Misc/Itree.lean` (the `HolItree` carrier and the `itreeTau`/`itree` operations), `Flapjack/Misc/LList.lean` (`llist`), `Flapjack/PanBst.lean` (`bst`/`bstate`), `PanBStateUpdates.lean`, `PanBStateEmptyLocals.lean`, `PanSetGlobal.lean`, `PanSetKvar.lean`, `PanValues.lean`, `PanEval.lean`, `PanExt.lean`, `PanItreeFfi.lean` (the untagged fuel-based `comp_ffi` observation, kept until its faithful port lands), and `Flapjack/Pancake/Semantics/PanItree/{Sem,BState,Handlers,Ltree,Trace,Eval,Defs}.lean` (`mrec`, `mrec_sem`, `itree_evaluate`, the per-statement `h_prog` handlers, `ext`/`bst` and their field-copy lemmas, `eval_ext`/`eval_bst`/`eval_eq`, `ltree`, `div`, `spin`, `trace_prefix`, `trace_prefix0`, the `*_defs` bundles). 99 of 102 declarations are tagged; the 3 untagged ones are `comp_ffi_def`/`comp_ffi_simps` (the `WHILE` rendering question) and `h_prog_simple_defs` (a deliberately redundant `LIST_CONJ` of already tagged equations) |
| `semantics/pan_itreePropsScript.sml` | `Flapjack/Misc/Itree.lean` (`itree_bind`, `itree_iter`, `strip_tau`, `itree_unfold_spin`), `Flapjack/Pancake/Semantics/PanItree/{Ltree,Trace,Equiv}.lean` (`ltree_spin`, `div_imp_spin`, `div_eq_ltree_spin`, `trace_eq_lemma`, `trace_prefix0_eq_trace_prefix`, `trace_prefix_spin`, `trace_prefix0_spin`). 18 of 27 declarations are tagged; the remaining nine are the `comp_ffi`-dependent family (`comp_ffi_FUNPOW_Tau`, `ltree_bind`, `comp_ffi_bind`, `div_bind2`, `div_bind_cases`, `nondiv_ltree_bind_lemma`, `nondiv_ltree_bind_lemma'`, `nondiv_INR`, `trace_prefix_bind_append`). `nondiv_INR` states no `comp_ffi` but rests on the same `mrec` equations |
| `proofs/pan_itreeEquivProofScript.sml` | `Flapjack/Pancake/Semantics/PanItree/Equiv.lean` (`evaluate_invariant_oracle`, `explode_eq_implode`, `LFINITE_LAPPEND_EQ_NIL`) and `EquivMrec.lean` (`mrec_Ret_evaluate`, the agreement of `mrec_sem` with the functional evaluator on a `Ret` answer, one induction case per program constructor). The remaining theorems need `comp_ffi` (the `WHILE` rendering) or the `Diverge` carrier; `Flapjack/Misc/LList.lean` carries the `LAPPEND`/`LFLATTEN` characterising equations that `itree_behaviour` needs |
| `semantics/pan_commonPropsScript.sml` | `Flapjack/Pancake/Semantics/PanCommonProps.lean` |
| `pan_commonScript.sml` | `Flapjack/Pancake/PanCommon.lean` |
| `misc/miscScript.sml` (`app_list`/`append`) | `Flapjack/Misc/AppList.lean` |
| `misc/miscScript.sml` (`good_dimindex`) | `Flapjack/Misc/GoodDimindex.lean` (exact `good_dimindex` predicate) |
| `misc/miscScript.sml` (`fun2set_disjoint_union`) | `Flapjack/Misc/Fun2SetUnion.lean` |
| `misc/miscScript.sml` (`UPDATE_LIST`/`=++`, `APPLY_UPDATE_LIST_ALOOKUP`) | `Flapjack/Misc/UpdateList.lean` |
| `misc/miscScript.sml` (`MOD_SUB_LEMMA`, `IMP_MULT_DIV_LESS`, `DIV_LESS_DIV`, `MOD_2EXP_0_EVEN`, `MOD_MINUS`) | `Flapjack/Misc/DivModLemmas.lean` |
| `misc/miscScript.sml` (`FST_pair`/`SND_pair` and the elementary facts at the head of the script, `FUNPOW_SUC_PLUS`) | `Flapjack/Misc/BasicFacts.lean` |
| `misc/miscScript.sml` (`DISJOINT_INTER`) | `Flapjack/Misc/DisjointInter.lean` |
| `misc/miscScript.sml` (successor set images) | `Flapjack/Misc/SuccSet.lean` |
| `misc/miscScript.sml` (sparse subtree domain) | `Flapjack/Misc/Sptree/Subspt/DomainSubset.lean` |
| `misc/miscScript.sml` (`WORD_LS_IMP`) | `Flapjack/Misc/WordLsImp.lean` |
| `compiler/backend/proofs/data_to_word_memoryProofScript.sml` | `Flapjack/Compiler/Backend/DataToWord/Proofs/Memory/Representation.lean`, `Memory/Heap.lean`, `Memory/Store.lean`, `Memory/Abstract.lean`, `Memory/Values.lean`, `Memory/Values/Thunk.lean`, `Memory/ValueInv.lean`, `Memory/ValueInv/Reference.lean`, `Memory/Relation.lean`, `Memory/Relation/SmallNumber.lean`, `Memory/Relation/ThunkHeap.lean`, and `Memory/Relation/Thunk.lean` (heap representation, store and GC conditions, value/reference traversals, and preliminary unreviewed value and full memory relations; monotonicity and all unbounded value cases are proved for the preliminary relation) |
| `compiler/backend/proofs/data_to_word_gcProofScript.sml` | `Flapjack/Compiler/Backend/DataToWord/Proofs/Gc/` (`WordLemmas.lean` opening word lemmas: `lsr_lsl`; `InitStoreOk.lean`, `GcFunOk.lean`, `GcFunConstOk.lean`, `StackRel.lean` for stack-frame, environment-join, stack-flattening, global-value and handler-location relations, and `Limits.lean` for architecture and heap limits) |
| `semantics/panPropsScript.sml` | `Flapjack/Pancake/Semantics/PanProps.lean`, `PanProps/EvalInvariant.lean`, `PanProps/MemByteArray.lean` (exact `write_bytearray_update_byte` / `read_write_bytearray_lemma`), `PanProps/LocalisedExpSimps.lean`, `PanProps/NamelessExpSimps.lean`, `PanProps/EvaluateAddClockIoEventsMono.lean` |
| `semantics/crepSemScript.sml` | `Flapjack/Pancake/Semantics/CrepSem.lean`, `CrepSem/Eval.lean`, `CrepSem/TotalEval.lean`, `CrepSem/Primop.lean`, `CrepSem/LookupCode.lean` |
| `semantics/crepPropsScript.sml` | `Flapjack/Pancake/Semantics/CrepProps.lean` |
| `semantics/loopSemScript.sml` | `Flapjack/Pancake/Semantics/LoopSem.lean`; exact width-indexed `state` carrier + production bridge in `Flapjack/Pancake/Semantics/LoopSemState.lean` (untagged pending exact sub-carriers) |
| `semantics/ffi/ffiScript.sml` | `Flapjack/Ffi.lean` (production FFI state/events), `Flapjack/FfiHOL.lean` (exact ffi_outcome/oracle_result/shmem_op/ffiname/oracle/oracle_function/io_event/final_event/ffi_state/ffi_result carriers + call_FFI) |
| `semantics/fpSemScript.sml` | `Flapjack/FpSemHOL.lean` (tagged `fpfma_def`, over the HOL `binary_ieee`/`machine_ieee` renderings in `Flapjack/Misc/BinaryIeee*.lean` and `Flapjack/Misc/MachineIeee*.lean`) |
| `semantics/proofs/evaluatePropsScript.sml` | `Flapjack/EvaluateProps.lean`, `Flapjack/EvaluateProps/Declarations.lean` (declaration head and append equations), `Flapjack/EvaluateProps/DoApp.lean`, `Flapjack/EvaluateProps/EvaluateFfi.lean`, `Flapjack/EvaluateProps/EvaluateFfiFull.lean`, `Flapjack/EvaluateProps/ClockIo.lean`, `Flapjack/EvaluateProps/ClockIoBind.lean`, `Flapjack/EvaluateProps/PrimitiveLength.lean`, `Flapjack/EvaluateProps/Length.lean` (untagged successful expression and match result lengths), `Flapjack/EvaluateProps/ClockIoSafe.lean`, `Flapjack/EvaluateProps/ClockIoCases.lean`, `Flapjack/EvaluateProps/ClockIoExpr.lean`, `Flapjack/EvaluateProps/ClockIoApp.lean`, `Flapjack/EvaluateProps/ClockIoFull.lean`, and `Flapjack/EvaluateProps/ClockIoConsequences.lean` (FFI call relation, evaluator trace monotonicity, and clock-I/O invariant; source and carrier review pending) |
| `semantics/proofs/semanticsPropsScript.sml` | `Flapjack/SemanticsProps/Implements.lean` (behavior extension and implementation), `Flapjack/SemanticsProps/Clock.lean`, `Flapjack/SemanticsProps/StateInvariant.lean`, `Flapjack/SemanticsProps/Determinism.lean` (clocked trace chain, source behavior totality and determinism, type-soundness invariant, and top-level determinism; source and carrier review pending) |
| `proofs/pan_simpProofScript.sml` | `Flapjack/Pancake/Proofs/PanSimp.lean` and its `PanSimp/` submodules |
| `proofs/pan_to_wordProofScript.sml` | `Flapjack/Pancake/Proofs/PanToWord.lean` (submodules in `Pancake/Proofs/PanToWord/`, e.g. `EveryInstOkLess.lean` for the `inst_ok_less` section) |

Placement under `Proofs` does not imply that a whole pass correctness theorem
has been established. For declaration-level provenance, use
`scripts/check-hol-refs.py --mapping`; CI validates the review inventory with
`scripts/check_hol_theorem_map.py`. For untagged port candidates, use
`scripts/next-hol-port.py`. Track individual gaps and progress in
[GitHub issues](https://github.com/pirapira/flapjack/issues), not in this
layout guide.
| compiler/backend/reg_alloc/reg_allocScript.sml | Flapjack/Compiler/Backend/RegAlloc.lean |
| compiler/backend/reg_alloc/proofs/reg_allocProofScript.sml | Flapjack/Compiler/Backend/RegAlloc/Proofs.lean |
| compiler/backend/reg_alloc/linear_scanScript.sml | Flapjack/Compiler/Backend/LinearScan.lean |
| compiler/backend/reg_alloc/proofs/linear_scanProofScript.sml | Flapjack/Compiler/Backend/LinearScan/Proofs.lean |
| translator/monadic/monad_base/ml_monadBaseScript.sml | Flapjack/Translator/Monadic/MonadBase.lean (fixed arrays in `MonadBase/Arrays.lean`) |
| `misc/miscScript.sml` (`the`) | `Flapjack/Misc/MiscThe.lean` |
| `misc/miscScript.sml` (`LLOOKUP` optional indexing and list-update laws) | `Flapjack/Misc/ListLookup.lean` |
| `misc/miscScript.sml` (`enumerate`) | `Flapjack/Misc/Enumerate.lean` |

The pinned external `hol4/src/coretypes/optionScript.sml` counterpart is
`Flapjack/Misc/Option.lean`, with `OPTREL_def` in the
`Flapjack/Misc/Option/Rel.lean` submodule.

The pinned `HOL/src/finite_maps/alistScript.sml` counterpart for
`ALOOKUP_def` is `Flapjack/FiniteMap/AlistExact/Lookup.lean`.

The pinned external `hol4/src/coalgebras/llistScript.sml` counterpart is
`Flapjack/Misc/LList.lean`; `lprefix_lubScript.sml` chain and least-upper-bound
declarations remain in `Flapjack/Misc/LprefixLub.lean`.

The pinned external `HOL/src/n-bit/byteScript.sml` counterpart is
`Flapjack/Byte.lean` and its `Flapjack/Byte/` submodules (byte extraction,
arbitrary-count word serialization, and bounded byte updates).

The pinned external `HOL/examples/formal-languages/context-free/locationScript.sml` counterpart is
`Flapjack/Misc/Location.lean` (`locn`, `locs`, `default_loc`, `start_locs`, `unknown_loc`).

The pinned external `HOL/examples/machine-code/hoare-triple/addressScript.sml` counterpart is
`Flapjack/Misc/Address.lean` (`word_arith_lemma2`).

The pinned external `HOL/src/n-bit/alignmentScript.sml` counterpart is
`Flapjack/Misc/Alignment.lean` (`align`, `aligned`, `byte_align`, `byte_aligned`, `aligned_add_sub`, and
the `wordsScript.sml` word-slice, bitwise, word-bit, shift, predecessor and arithmetic
ports), with production bridges in `Flapjack/Misc/Alignment/Production.lean`.

The pinned external `HOL/examples/l3-machine-code/riscv/model/riscvScript.sml` (the L3-generated
RISC-V model) counterpart is `Flapjack/RiscV/L3/` (`Types.lean`: every `Construct`/`Record`
datatype and the `riscv_state` record; `Defs.lean`: the selected complete
FP/state equations and their source dependency closure; `Support.lean`:
library-rendering infrastructure sharing the canonical `Flapjack.holArb`).
The full original dependency export is reproduced by
`scripts/l3/regenerate-export.sh` from the pinned HOL. Generator self-consistency
checks are distinct from source review and the finite original HOL probes.

The pinned external `HOL/src/pred_set/src/pred_setScript.sml` counterpart is
`Flapjack/Misc/PredSet.lean` (the left inverse `LINV_OPT`/`LINV`, sets as predicates).

The pinned external `HOL/src/integer/integerScript.sml` division and remainder specifications are in `Flapjack/Misc/Integer.lean`.

The pinned external `HOL/src/num/extra_theories/logrootScript.sml` counterpart is
`Flapjack/Misc/Logroot.lean` (the specified `LOG`, rendered by Hilbert choice like HOL's
`new_specification`), and `HOL/src/num/extra_theories/bitScript.sml`'s is `Flapjack/Misc/Bit.lean`
(`LOG2`).

The pinned external `hol4/src/finite_maps/sptreeScript.sml` counterpart is
`Flapjack/Misc/Sptree.lean` with submodules under `Flapjack/Misc/Sptree/` (for example
`Map.lean` for `map_def`/`lookup_map` and `InterEq.lean` for `inter_eq_def`).

The pinned external `HOL/src/sort/mergesortScript.sml` counterpart is
`Flapjack/Misc/Mergesort.lean` (the non-tail `sort2`/`sort3`/`merge`/`mergesortN`, their
sortedness, and the tail-recursive correctness lemmas over the untagged tail rendering in
`Flapjack/Basis/Pure/MlList.lean`).

The pinned external `HOL/src/floating-point/binary_ieeeScript.sml` counterpart is
`Flapjack/Misc/BinaryIeee.lean` with its rendering family `BinaryIeeeRound.lean`,
`BinaryIeeeArith.lean`, `BinaryIeeeConvert.lean` and `BinaryIeeeSqrt.lean`; the
arbitrary-real (Mathlib `ℝ`) ports of its real-argument declarations are in
`Flapjack/Misc/BinaryIeeeSqrt/RealCarrier.lean`. `HOL/src/floating-point/machine_ieeeScript.sml`,
including the declarations `machine_ieeeLib` generates at its fp32/fp64 encoding calls,
maps to `Flapjack/Misc/MachineIeee.lean` with submodules `Arith.lean`, `Convert.lean`,
`ConvertInt.lean`, `ConvertReal.lean` and `SqrtReal.lean` under `Flapjack/Misc/MachineIeee/`.


### Computed finite-map result observations

`(fmap_as_finite_support_result_observations := [Producer, ...])` records
only the canonical finite-support representation of explicitly named imported
map producers used in a tagged declaration's type. Each producer must return
`HolFiniteMapExact`, carry the standalone result qualifier, have its checked
same-module lookup witness, and have a source-reviewed result manifest record.
The observer has its own `reviewed_fmap_as_finite_support_result_observations`
record with exactly the same producer list and a complete source comparison.
Producer acceptance does not establish observer acceptance. The checker rejects
unused, ambiguous, shadowed, unqualified, unreviewed, non-map, and unwitnessed
producers. This narrow qualifier cannot combine with other representations and
permits no changed quantifiers, hypotheses, evaluator, or conclusion. The
syntactic checks and kernel witnesses do not prove cross-language equivalence;
the complete observer still requires manual HOL source comparison.

The pinned `HOL/src/monad/more_monads/state_transformerScript.sml` iteration counterpart is `Flapjack/Misc/StateTransformer.lean` (`FOR_def`).

`Flapjack/Misc/Words/Replicate.lean` is the `word_replicate_def` group counterpart of pinned `HOL/src/n-bit/wordsScript.sml`.

Pinned `HOL/src/list/src/numposrepScript.sml` digit conversion maps to `Flapjack/Misc/Numposrep.lean`; `HOL/src/string/ASCIInumbersScript.sml` character conversion maps to `Flapjack/Misc/ASCIInumbers.lean`; wordsScript `w2s_def`/`word_to_hex_string_def` map to `Flapjack/Misc/Words/Formatting.lean`.

The riscvScript MMU exception group counterpart is `Flapjack/RiscV/L3/Defs/MMU/Exception.lean`; `Nonempty` records HOL type variables intrinsic nonempty kind, as in the reviewed HD/EL/THE/LINV counterparts.

The primary counterpart of `cakeml/compiler/encoders/riscv/riscv_targetScript.sml`
is `Flapjack/Compiler/Encoders/RiscV/Target.lean`. Its native RISC-V instruction
carrier and Encode body are in the original L3 model counterpart under
`Flapjack/RiscV/L3/`; the exact assembly carrier is in
`Flapjack/Compiler/Encoders/Asm.lean`.

## Measuring port size

Three informational reports (not gates) measure how much larger a port is than
its HOL source:

- `scripts/check-lemma-density.py [ROOT ...]` (default `Flapjack/Pancake`)
  attributes each Lean file to the HOL script that its `@[hol]` tags cite most
  (an untagged file goes to the script most cited in its nearest tagged
  enclosing directory, never above the scanned root) and prints, per cited
  script, HOL lines and declarations next to Lean files, lines, theorems and
  tags, with the two ratios. See the script's docstring for the attribution
  rule and its limits.
- `scripts/report-proof-duplication.py [ROOT ...]` (default
  `Flapjack/Compiler/Encoders`) lists clusters of near-identical Lean proofs,
  which are candidates for a shared lemma.
- `scripts/report-unused-theorems.py [--prefix MODULE]` (default
  `Flapjack.Pancake`) lists the untagged theorems under a module prefix that
  no other declaration of the `Flapjack` library uses, following proof terms
  (rule in `scripts/UnusedTheorems.lean`). Names mentioned in tests,
  documentation and scripts, theorems with any attribute other than `hol`
  (simp, grind, ext, ...: automation can use them unnamed), and the
  representation witnesses that `check-hol-refs.py` requires by name, and
  theorems whose inventory row cites HOL (such as `documented_mismatch`) are
  kept as roots. A theorem whose name occurs in the source of a surviving
  Lean declaration is kept too, because a `rfl` theorem used in `simp`
  leaves no trace in the proof term. It loads the built
  library through `lake env lean`, so run it after `lake build Flapjack` and
  not alongside other Lake commands.

All three accept `--json`. Use them to choose and measure deduplication work; a
lower ratio is not by itself evidence of a faithful port.
