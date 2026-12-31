# Agent Notes

## Lean/Lake cache artifacts

Mathlib is a pinned proof dependency. Run `lake exe cache get` after dependency
updates to fetch its compiled cache; CI explicitly enables the same command via
Lean Action's `use-mathlib-cache` input. Keep the real-sqrt agreement module
reachable from the umbrella build. The compiler executable does not depend on
Mathlib's real-analysis modules.

For a one-off check of a Lean source file, prefer `lake lean path/to/File.lean`
over `lake env lean path/to/File.lean`. `lake lean` builds the file's imports
through Lake first, so it can reuse and restore cached build artifacts, and
passes the root package's configured Lean arguments. `lake env lean` sets up
the environment but does not build missing or stale imports. For a module's
normal build, continue to use `lake build Module.Name`.

Prefer a targeted repair over a global cache reset. When a build is blocked by
one bad or hardlinked cache artifact, remove that individual local `.olean`
(and its matching generated `.ilean`, `.ilean.hash`, or `.trace` metadata when
present) and rebuild the affected target. Do not use `lake clean` for this
class of problem: it discards unrelated, reusable cache state.

OLean files under `.lake/` are local build outputs, not source artifacts. If
Lake reports that an expected `.olean` is missing or a hardlink is stale,
identify the exact module path and remove only that module's local generated
`.olean`/`.ilean` file (and, when the OLean is absent, its matching generated
trace/hash metadata), then rebuild the required target from source. The
recommended repair is to remove the individual problematic OLean, not to run
`lake clean`; a broad clean throws away unrelated useful cache state and is
unnecessary for this failure mode.

In particular, when a hardlink is the immediate cause, resolve the exact
`.olean` path first and remove that individual generated file; do not replace it
with a copied OLean from another worktree. This keeps the rebuilt artifact
source-derived and ensures later source changes are observed.

Do not copy `.olean` files between worktrees or overwrite one with a copied
artifact: a copied OLean can be newer than its source and hide subsequent
source changes. Cache cleanup is local-only; do not stage `.lake` outputs.

When the local `.olean` files of a target are absent but the Lake artifact cache
has them, `scripts/lake-restore-oleans.sh [TARGET ...]` (which runs
`LAKE_RESTORE_ARTIFACTS=true lake build`) is the sanctioned restore route: Lake
re-checks each cached output against the current sources and re-materializes the
missing `.olean` files, rebuilding anything whose inputs changed. A restored
`.olean` is a hardlink into the content-addressed cache, so never edit a
restored hardlinked `.olean` in place: that mutates the shared cache entry.
Treat restored outputs as read-only and rebuild the affected module from source
instead. Restored modules carry synthetic `.trace` files whose logs omit
diagnostics, so `scripts/check-warnings.sh` reports them; delete those `.trace`
files and rebuild with `LAKE_ARTIFACT_CACHE=false lake build` to see warnings.

## Fleet workflow

This section coordinates internal fleet agents. External contributors may open
their own focused PRs and do not need access to the fleet's bead database.

Initialize both reference submodules in your own checkout with
`git submodule update --init -- cakeml HOL`; use their committed revisions,
not an unrelated local HOL installation. Keep both submodules read-only.
Put HOL probes and captured oracle
outputs on the Flapjack side under `scripts/hol-probes/`; follow that directory's
README and `docs/PARITY-TESTING.md` for the detailed procedure.

Before closing a porting bead backed by a HOL probe, regenerate its captured
outputs from the original CakeML/HOL source. Probes provide regression evidence,
not a HOL-to-Lean equivalence proof.

Prefer a whole HOL script or a large coherent section as an agent work area,
with different agents owning distant areas. Keep declaration-level beads and
real dependency edges underneath it for traceability; they are not necessarily
separate reporting events. Split an oversized script along its own theorem
groups. Agree on ownership before crossing into another agent's area, and
change areas only between tasks, without interrupting ongoing work.

Claim a ready bead before starting work. Record the pushed branch and
commit, verification results, or exact blocked reason on the bead. Keep
dependency beads open until their own acceptance criteria are met.

Report a completed file or substantial coherent section as soon as its checks
are finished, even if it took fewer than ten commits. For smaller scattered
work, roughly ten meaningful content commits is a useful reporting interval,
not a quota. Keep pushing your own branch and
updating individual beads throughout the batch; do not wait to publish work.
Send one summary with the branch/head, covered beads, and actual checks instead
of a message for every commit or small task. Report urgent blockers, conflicts,
coordination needs, or a requested delivery sooner. Do not interrupt ongoing
work merely to report; use a clean between-task boundary.

Before creating or claiming a child bead, read the fleet inbox and list the
parent's children in the shared bead database. Do not duplicate a constructor
or case already assigned to another agent, even if its bead is still open.
Use your fleet agent name as the assignee (not a generic tool name). If an
assignment conflicts with a new message, stop and ask the coordinator which
case to keep before editing.

Use `bd ready` to choose the next unblocked task within your assigned area. The shared bead
database is the source of truth for current priorities; do not hard-code a
temporary strategic focus here or claim a blocked parent merely because it is
high priority. The coordinator keeps bead priorities aligned with the current
goal.

Do not wait for a coordinator assignment to continue. Claim ready work in your
area and coordinate directly with peers about sharing or taking over a
prerequisite, especially one blocking your own work. Check existing claims and
pending deliveries first; agree on ownership before taking over active work.
If blocked, record the genuine dependency, release the blocked parent, and pick
an available prerequisite or another ready task. Work awaiting integration may
be consumed by an ordinary peer merge; its acceptance status stays unchanged.

Persistent agent goals describe the overall fleet mission, not a particular
bead or temporary assignment. Send individual assignments as ordinary messages
and use the shared database to choose subsequent work. Completing a bead is a
checkpoint, not completion of the persistent goal; continue with the next ready
task. Keep wake-up prompts generic for the same reason.

Keep one explicit correctness critical path in the shared bead dependency
graph, from faithful source semantics through each required compiler pass to
the RISC-V result. Give every missing HOL declaration a bead; split a large
declaration into commit-sized children along its HOL cases or prerequisites.
Before adding a blocking edge, check the HOL proof or definition to confirm it
really needs that prerequisite. Do not serialize independent ports merely to
make a tidy-looking chain. Assign P1 work only from unblocked
leaves; leave blocked parents unassigned and record the exact frontier there.

Agents leave completed slices open, record readiness on their beads, and include
them in the next batched report with branch, commit, and checks. The coordinator reviews the source and Lean
statement, merges the commit into the single integration PR, then closes the
bead only if its acceptance criteria are met. A pushed agent branch alone is
not completion.

Close a theorem-port bead only after the theorem itself is source-reviewed and
kernel-checked in Lean, with a justified `@[hol]` qualifier when needed. A
mismatch classification or other disposition is not a completed port. If an
unqualified port is specifically required, track it on a bead that explicitly
says so in its title and acceptance criteria.

If a claimed porting bead needs an unported prerequisite, create a commit-sized
bead for that prerequisite, add a blocking dependency from the original bead,
record the exact blocker, then unassign yourself from the original bead. Claim
the prerequisite or another ready bead rather than holding the blocked bead;
notify the coordinator of the new dependency and assignment change.

For an executable HOL definition, landing a tagged proof-side duplicate is
partial progress: keep its inventory bead open until the executed compiler
uses the reviewed definition, or a documented, measured performance exception
is in place. Record the remaining production-path work on a linked bead.

Maintain one fleet integration PR. Agents push their own branches but do not
open separate PRs; the coordinator merges reviewed work into the integration
branch. Merge the updated integration branch back into agent branches with
ordinary merges. Do not rebase or cherry-pick shared work.

Ordinary-merge a peer's pushed branch when it supplies a dependency needed for
your work; do not wait for coordinator integration just to consume that
dependency. Coordinate overlapping file ownership, inspect the peer's reported
verification scope, and run affected checks after merging. Record the peer
branch and commit on your bead and in your next batch report. A peer merge does
not close its beads or certify its ports: coordinator acceptance and the usual
source-comparison requirements still apply.

Before reporting a port complete, build affected Lean modules, run `lake test`,
`scripts/check-hol-refs.py`, and `scripts/check-warnings.sh`. The warning gate
excludes diagnostics from `Flapjack/Test/`, as requested by the maintainer;
warnings from other modules and all build errors still fail the gate. Tests
remain default build targets and must pass `lake test`. For executable
compiler changes, compare the executed output with original Pancake where an
oracle exists; see `docs/PARITY-TESTING.md`. State which checks actually ran and
which remain pending (including CI).

Keep the edit-check loop short without weakening that completion gate. While
working, build the affected module with `lake build Module.Name` (or use
`lake lean path/to/File.lean` for a one-off source check), preserve reusable
Lake artifacts, and run focused tests first. Independent reference, mapping,
and probe checks may run concurrently. `check-warnings.sh` invokes Lake, so
run it sequentially with other Lake commands; do not run multiple Lake builds
against the same worktree at once.
Treat `check_hol_ref_export.py` as a Lake user: its export can build modules.
Run it sequentially with builds, `lake test`, and the warning check to avoid
artifact-write races. The HOL checker unit suite mocks the exporter and does
not invoke Lake; it may run concurrently with these commands. Keep actual
elaborated-export coverage in the separate export gate.
Run the full required suite before reporting a branch ready and again on the
coordinator's merged tree before integration. Profile a persistently slow
theorem or checker and fix the bottleneck; never shorten default build targets
or skip a required gate merely to obtain a faster green result.

## Porting HOL theorems: placement, cross-reference, and shape

Every Lean declaration that ports a declaration from the CakeML/HOL4
development must be traceable to its original without a lookup table.

**Keep declaration notes local.** `docs/HOL-LAYOUT.md` maps HOL scripts to
Lean modules; it is not a declaration-status log. Put assumptions, statement
differences, and other declaration-specific caveats beside the relevant Lean
definition or theorem. Track open work in GitHub issues, not in
`docs/SOUNDNESS.md`, which records assurance limits and external assumptions.

**Place it in the counterpart file.** Each HOL script has one primary Lean
counterpart (for example `cakeml/pancake/proofs/pan_to_crepProofScript.sml`
maps to the Lean module for the pan_to_crep proof). A ported declaration lives
in that counterpart, or in a submodule beneath it named after the HOL theorem
group or case it covers. Do not create catch-all "bridge", "adapter", or
"evidence" modules that collect fragments from several HOL scripts.

**Tag it with `@[hol ...]`.** Import `Flapjack.HolRef` and write

```lean
@[hol "cakeml/pancake/proofs/pan_to_crepProofScript.sml" "pc_compile_correct"]
theorem pcCompileCorrect ... := ...
```

giving the repository-relative HOL file and the exact HOL declaration name
(`Theorem`, `Triviality`, `Definition`, `Datatype`, ...). The attribute is
mandatory for every declaration whose docstring or purpose is "this is
HOL's X". `scripts/check-hol-refs.py` runs in CI and fails when the cited
file or declaration does not exist; `scripts/check-hol-refs.py --mapping`
prints the HOL-to-Lean mapping, and `#hol_refs` lists tagged declarations
from inside Lean. A declaration without the attribute is Flapjack-specific
infrastructure; if it has correctness content, say in its docstring why it
has no HOL original.

If the HOL script declares the same name more than once, append the exact
source line to the tag, for example `@[hol "cakeml/...Script.sml" "name" 123]`.
The reference checker rejects ambiguous names without a line and lines that
do not declare that name.

**Lean names may differ; the tag may not.** Naming may follow Lean
conventions (`pcCompileCorrect`, `stateRel`), and keeping the HOL name
verbatim is also fine. Whatever the name, the `@[hol]` tag carries the exact
original, so the docstring need not repeat the path.

**Splitting is allowed along HOL's own case structure.** When one HOL theorem
is too large to port at once (for example `pc_compile_correct`, whose proof is
marked case by case: `Skip`, `Dec`, `Call`, `DecCall`, ...), each piece carries
the same `@[hol]` tag and a suffix naming the case, and an assembling theorem
with that tag states the HOL result itself. Each piece must be a genuine case
of the target statement: the same hypotheses as the HOL theorem, the same
conclusion shape, plus induction hypotheses for sub-programs and nothing
else. If a piece needs an extra hypothesis to go through, record it as an
open gap in the docstring; do not leave it as a permanent parameter.

**The statement must have HOL's shape.** A ported pass-correctness theorem
may not take as a hypothesis: the target evaluation or its result (HOL proves
the existential), the pass simulation predicate being established, post-state
`code_rel`/`excp_rel` facts that HOL proves, a universally quantified context
fact that no instance satisfies, or bidirectional event-prefix facts that
already imply the trace-equality conclusion. Theorems about simplified
evaluators (no clock, no memory domain, compile-and-execute "semantics") are
not ports of HOL theorems about the faithful semantics and must not carry
the tag of one.

**Reviewed rows must match the elaborated attributes.** CI runs
`scripts/check_hol_ref_export.py`, which exports every `@[hol]`-tagged
declaration through `scripts/HolRefExport.lean` and requires each `reviewed_*`
row of `docs/HOL-THEOREM-MAP.json` to match exactly one tagged declaration
(by HOL reference and Lean leaf name) whose elaborated qualifiers equal the
manifest's. Declaration statements and bodies are not pinned: a change to a
reviewed Lean statement or definition body must be compared with its HOL source
again before merging, and the gate does not prove HOL-to-Lean equivalence or
replace source-level review. After rebuilding a tagged declaration, run
`lake build Flapjack` before this check: it refreshes
`.lake/build/ir/Flapjack.setup.json`, which can otherwise still point at an
older cached OLean even when `lake test` passes.

For qualifier checks, `check-hol-refs.py` extracts the tagged declaration's
header through its first top-level `:=`, recognizing definitions, theorems,
lemmas, abbreviations, instances, structures, inductives, opaque declarations,
classes, axioms, and constants. When several carriers could own the named
fields, an explicitly qualified declaration name can disambiguate a local or
imported carrier; ambiguous or shadowed names remain ineligible. This syntax
check does not replace elaborated-attribute checking or source review.

Entries marked `pending_statement_review` or
`no_hol_reference_pending_classification` must not be described as exact HOL
ports. A reference tag or a successful build does not substitute for the
required source review and manifest classification.

**A matching name is not enough.** Before adding `@[hol]`, compare the HOL and
Lean declarations' definitions, quantified variables, hypotheses, side
conditions, and conclusions. A different evaluator, an extra successful-pass
assumption, a weaker result, or a key comparison that does not implement HOL
equality is a mismatch even if a proof builds and the reference checker accepts
the name. Also compare the imported datatype carriers: constructor arity, field
types, and fixed word widths must match before a definition or theorem using
them is tagged as an exact HOL port. A generic parameter in place of a fixed
HOL width is a mismatch, even when the function ignores that field. Fix such a
mismatch when tractable. Otherwise, remove the `@[hol]` tag, explain the precise
mismatch and missing HOL result in the declaration's
docstring, and file a bead for the faithful port. Preserve useful Flapjack-only
infrastructure; delete a declaration only when it is unsalvageable or itself
implements behavior that must be replaced. Do not merge a known mismatch as a
claimed HOL port.

Capture the original declaration with inferred types (`show_types` or `type_of`)
when adding reviewed rows. Check independent type variables inside each conjunct
and recursive premise, not just the outer state carrier. Do not identify generic
result widths, input/output payload types, or unrelated instruction widths.
For local declarations that cannot be exported, record the exact source typing
and a typed replay where available; untyped printed statements are insufficient
evidence for claims about inferred carriers.

**Qualify only named list-to-array state fields.** An unqualified tag records a
statement reviewed as exact and has manifest status `reviewed_exact`. When a
HOL data structure uses a reviewed *different Lean representation* (for
example, HOL list as Lean `Array`), name that standard translation in the
`@[hol]` tag of every declaration that relies on it, using a supported
qualifier. Ordinary constructor-for-constructor ports such as HOL list to
Lean `List` need no qualifier. Do not treat acceptance of a representation
difference for one declaration as a blanket exception for others or leave it
implicit under an unqualified tag. Add a new qualifier and its checker/review
rules before using another non-identity representation; a qualifier records
only that translation, not unrelated statement or behavior differences. (The one
domain qualifier, `equal_on_wfs_substitutions`, is described below.)
The `(list_as_array := [field, ...])` qualifier is only for specific HOL list
fields represented by Lean arrays; it does not allow any other difference in
the theorem statement or semantics. Review the fields against the surrounding
HOL state relation, list lengths, index bounds, and update behavior. The
manifest must list the same fields and use `reviewed_list_as_array` after that
comparison; never call a qualified theorem `reviewed_exact`.

Each qualified field must be a field of a structure in the same Lean module
and have a kernel-checked theorem named `holListArrayWitness_<field>`. Its
result type must establish `RepresentsHOLNodeList` for that field and a HOL
list, without assuming `RepresentsHOLNodeList` in its premises. The reference
checker enforces this shape and Lake checks the theorem proof, but those gates
do not independently establish the cross-language correspondence. Review the
witness and HOL/Lean theorem statements manually; the qualifier does not
authorize changed evaluators, errors, quantified types, side conditions, or
conclusions. If bounds or out-of-range behavior differ, leave the theorem
untagged and document the mismatch beside it.

Representation witnesses alone do not establish transition equivalence.
Review successful updates, invalid representations, and out-of-range errors
separately before tagging any transition theorem.

**Qualify String-backed HOL `mlstring` names.** Use
`(names_as_string := [name, ...])` when a Lean `String` identifier models HOL
`mlstring`; identifiers can be parameters or uses, not just structure fields.
Use manifest status `reviewed_names_as_string` only after comparing the cited
HOL declaration. Classify each identifier in the reviewer note as
`equality/map-key-only` or `byte-observable`; the latter must also appear in
`(names_as_string_boundary := [...])`. For each byte-observable declaration,
provide a same-module `holMlStringWitness_<LeanDeclaration>` whose conclusion
is `NameRanged` on that declaration's output, or `DisplayExprRanged` when the
output is a display tree (`Flapjack/Display.lean`): the tree predicate requires
every payload string in the tree to satisfy `NameRanged`, which is the
byte-range obligation for the whole result. Input premises such as
`NameRanged name` are allowed; source review must verify that the executed path
supplies them. A declaration whose HOL statement has an `mlstring` payload but
no named identifier binder (for example a numeral printed by `toString`, or a
literal display name) is written with the empty list
`(names_as_string := [])` (and `(names_as_string_boundary := [])` when the
boundary list is written): that records the `mlstring`-to-`String` payload
rendering without inventing an identifier. The empty form still requires the
same-module checked witness `holMlStringWitness_<LeanDeclaration>` with a
`NameRanged` or `DisplayExprRanged` result, the reviewer note must contain the
words `no named binder` and explain why every payload is byte-rangeable, and
the theorem map must record the empty lists rather than omit the fields. The
reference checker verifies the witness name/result shape and
manifest classification, while Lake checks the proof. Neither check establishes
HOL correspondence or premise discharge; record those in source review. The
theorem map records both qualifier lists, and `check_hol_ref_export.py` compares
them with the elaborated attribute. Do not add this
qualifier to production declarations until checker tests and source review pass.

**Qualify the CakeDisplayWord rendering of HOL words.** Use
`(cake_display_word := [α, ...])` when a display declaration renders HOL's
`'a word` carrier through the reviewed `CakeDisplayWord` class
(`Flapjack/Display.lean`), the executable production rendering whose reviewed
instance is `BitVec width` with `CakeDisplayWord.toNat = BitVec.toNat`. Each
listed name must be a type binder carrying exactly one `[CakeDisplayWord _]`
instance in the tagged declaration's signature, and the module must contain a
same-module checked witness `holCakeDisplayWordWitness_<declaration>` stating an
unconditional equality between `CakeDisplayWord.toNat` and `BitVec.toNat`
applied to the same term, with the canonical `[NeZero width]` discharge of the
positive-width instance. The qualifier may combine only with
`names_as_string` (the display output is a `String`-backed tree): then the
manifest keeps status `reviewed_names_as_string`; alone it uses
`reviewed_cake_display_word`. The manifest records the ordered binder list, the
reviewer note names the source and every binder, and
`check_hol_ref_export.py` compares the field with the elaborated attribute in
both directions. The checker and the witness establish syntax and kernel
validity only; source review must compare the complete typed HOL declaration,
including which `w2n` occurrences are rendered by the class, and the qualifier
authorizes no other change to hypotheses, results or word models. Do not add
this qualifier to production declarations until checker tests and source review
pass.

**Qualify canonical finite-map carriers.** Use
`(fmap_as_finite_support := [field, ...])` when a HOL `|->` finite-map field is
represented by the reviewed canonical Lean translation `HolFiniteMapExact`
(a `lookup` function plus a `finiteSupport` proposition). Every named field must
be declared by ONE owning carrier structure whose field types use
`HolFiniteMapExact`; a raw function-backed `α → Option β` map is ineligible, and
fields split across several structures are rejected. Only HOL `|->` fields are
eligible: an `sptree$num_map` (for example `loopSem$state`'s `locals`/`code`) is
a tree map, not a `|->` finite map, so it must not be named here even when the
Lean field uses `HolFiniteMapExact`. Represent such fields with their own
reviewed carrier (for example `Flapjack/Misc/Sptree.lean`'s `Spt`) or wait for a
dedicated qualifier, and leave the affected declaration untagged until then.
The owning carrier may be
declared in the tagged module or reached through its transitive imports (for
example a tagged evaluator whose state carrier lives in a dedicated `HOLState`
module). Do not declare a local duplicate of an imported state carrier just to
satisfy placement; a same-named local copy that shadows the imported owner is
rejected as ambiguous. When several in-scope structures declare the same field
names, the tagged declaration's own signature disambiguates: the owner must be
named there as a whole identifier. The tagged module must contain the checked
canonical witness `holFmapAsFiniteSupportWitness`, whose statement names that
owning structure and states a real `toX`/`ofX` roundtrip between it and its broad
counterpart (a bare `State -> Broad -> State` arrow, or an unrelated counterpart
mention, is rejected; the broad counterpart need not be declared in the same
module). A witness declared under a fresh local namespace (to avoid clashing with
an imported witness of the same name) is acceptable, and an imported witness may
be re-exported as a local one. The reference checker verifies
field/owner/carrier/witness shape and Lake checks the proof; neither establishes
HOL correspondence. Source review must additionally confirm the imported owner is
the reviewed carrier the evaluator actually uses, that no local duplicate carrier
shadows it, and that the witness is non-vacuous. The qualifier is a
representation statement only: it does not authorize changed quantifiers,
hypotheses, conclusions, `BEq` side conditions, or word-model differences, and
every tagged declaration still needs its own statement/side-condition review.

**Qualify the unification relation's tuple map.** The narrow
`(fmap_as_finite_support_tuple := [component_1])` qualifier is restricted to
`WF_uR` and the `uRWellFounded` theorem in the unification counterpart. It
records the canonical finite map in the first component of the shared
three-component relation domain, on both operands. It cannot combine with
another representation qualifier. The source, elaborated attribute and export
audits require the reviewed `uR`/`uREq` owner and metadata, exact relation and
theorem types and bodies, and unconditional bidirectional tuple codec witnesses
preserving the map and both term slots. Use status
`reviewed_fmap_as_finite_support_tuple` only after independent source review.
These checks do not establish cross-language equivalence or authorize changes
to the relation or theorem. The existing value-context tuple case remains
separately restricted and requires its word qualifier.

**Qualify finite maps nested in a function type.** For a HOL type abbreviation
whose function argument and optional result are products containing `|->` maps,
use `(fmap_as_finite_support_function := [argument_N, result_M])` with one-based
product positions. The Lean abbreviation must use `HolFiniteMapExact` at both
named positions with the same map type, and account for every such map in the
abbreviation. Keep the same-module `holFmapAsFiniteSupportWitness` and record
the two positions and the source comparison in the manifest; use status
`reviewed_fmap_as_finite_support_function` (or its combined
`_words_as_type_indexed_bitvec` status). This qualifier is mutually exclusive
with the other finite-map qualifiers, except that a declaration may add
`(set_as_list_canonical)` when its own source also enumerates `SET_TO_LIST`.
A `Prop`-valued predicate whose only argument is the reviewed `WordSemGcFun`
alias inherits the alias's slots with `[argument_4, result_3]` together with
`(words_as_type_indexed_bitvec)`; the approved references are
`wordPropsScript.sml gc_fun_ok_def`, `word_simpProofScript.sml
gc_fun_const_ok_def` and `word_elimProofScript.sml gc_no_new_locs_def`. Its
syntactic checker and Lean witness
do not prove HOL-to-Lean equivalence; review the entire function domain,
codomain, and surrounding word/set carriers against HOL before tagging.

**Qualify generalization's map input and tuple result.** The narrow
`(fmap_as_finite_support_parameter_tuple_result :=
  (map_parameter := subst) (result_component := component_2))` qualifier is
reserved for `generaliseMap` and `generaliseListMap` in the inference
generalization counterpart of `infer$generalise_def`. Their post-mutual
`attribute [hol ...]` command attaches the shared HOL reference to exactly
those two definitions; declaration-site attributes also reach Lean's
generated mutual helper and are rejected. The source checker pins the complete
mutual bodies and witnesses, the elaborated export audits their types, owners
and axiom closures, and the theorem map records the same positions under
`reviewed_fmap_as_finite_support_parameter_tuple_result`. This qualifier
permits only the canonical finite-support translation of the HOL finite-map
input and returned map; it does not authorize other statement or behavior
differences. Review the typed HOL source and both witnesses independently.

**Qualify generalization length's map observations.** The narrow
`(fmap_as_finite_support_parameter_tuple_observations :=
  (map_parameters := [subst, out])
  (map_producer := Flapjack.Compiler.Inference.Infer.Generalise.generaliseListMap)
  (result_component := component_2))` qualifier is reserved for
`generaliseListLength`, the counterpart of `generalise_list_length`. The
theorem's two map binders use the canonical finite-support translation, and
the observed tuple map is the separately reviewed producer's second component.
The source checker validates the complete theorem and unconditional codec
witnesses, the exporter audits their elaborated types, owners, axiom closures,
and the producer bundle, and the manifest uses
`reviewed_fmap_as_finite_support_parameter_tuple_observations`. These checks
do not replace comparison with the typed HOL statement, and the qualifier
permits no other change to its statement or semantics.

**Qualify independently quantified maps in substitution submap.** The narrow
`(fmap_as_finite_support_conjunct_universals :=
  [type_s1, type_s2, list_s1, list_s2])` qualifier applies only to
`inferSubstSubmap`, the counterpart of `infer_subst_submap`. It names the two
canonical finite maps independently quantified in each HOL conjunct; it does
not identify maps across conjuncts. The same-module unconditional codec witness
applies to each map. The source gate checks the complete statement, fixed
producer, variable-set and domain/submap definitions; the elaborated audit checks both
quantifier groups, all premises and conclusions, carrier and operation owners,
references, witness and axiom closure. Record the identical ordered list with
status `reviewed_fmap_as_finite_support_conjunct_universals`. These checks do
not establish HOL-to-Lean equivalence or permit other statement differences;
compare the typed HOL statement independently.

For `substInferSubstSwap` (`subst_infer_subst_swap`), the same qualifier uses
the distinct ordered occurrences `[type_s, list_s]`, one finite map in each
conjunct. Its same-module unconditional codec witness has `Nat` keys and
`InferT` values. The source gate pins the complete statement and reviewed
substitution and guarded-walk dependencies; the elaborated audit checks both
groups, the original well-formedness premises, full conclusions, references,
owners, witness and axiom closure. Record the exact list under the same
reviewed status. The qualifier permits no other difference and does not replace
independent comparison with the typed HOL theorem.

**Qualify a heterogeneous finite-map function.** Use
`(fmap_as_finite_support_heterogeneous_function := [argument_N, result_M])`
only for a direct function definition with a typed result whose named explicit
input binder and `Option`-wrapped product result slot are each exactly one
`HolFiniteMapExact` carrier. `argument_N` counts explicit input binders;
`result_M` counts one-based top-level tuple components. The two map types may
be distinct, but every `HolFiniteMapExact` occurrence in the declaration
signature must be one of those two slots. Raw maps and products/functions that
merely contain a map are ineligible. The same module must provide
`holFmapAsFiniteSupportHeterogeneousFunctionWitness_<declaration>` over exactly
the same explicit inputs and exactly the same implicit/typeclass binders as
the operation; extra proof premises or instances are rejected.
The qualifier requires self-contained declaration and witness binders in a
module without ambient `variable`/`variables`/`include`/`omit` commands, since
Lean can insert inherited proof premises absent from the written header.
Bind width/type parameters and `NeZero` instances in each declaration header.
This conservative syntax restriction does not independently prove absence of
elaborated assumptions for arbitrary Lean syntax or replace source review.
Its unconditional equality must compare the tagged
operation's `Option.map` result projection (using the returned map's `.lookup`)
with an independent raw lookup operation applied through the canonical input
map's `.lookup`. Each complete equality side must have that application shape:
embedded mentions, discarded arguments, inert wrappers, and trailing terms do
not qualify. This narrowly permits different input/result map types; it
does not authorize changes to the HOL function's clauses or any other carriers.
Use manifest status `reviewed_fmap_as_finite_support_heterogeneous_function`
(or its `_words_as_type_indexed_bitvec` combination) only after source review
compares the complete HOL declaration and projection witness. The checker and
Lean theorem establish syntax/kernel validity, not HOL correspondence.

**Qualify standalone finite-map carriers.** Use
`(fmap_as_finite_support_result)` when a tagged declaration is not a structure
field but whose own input or result carrier is the reviewed canonical
`HolFiniteMapExact` translation (for example a HOL definition that returns a
finite map directly, such as `get_eids_from_decls_def`). This is distinct from
`fmap_as_finite_support`, which names the fields of an owning carrier; the two
qualifiers are mutually exclusive. When the same declaration also translates
HOL words to positive-width BitVecs, include `words_as_type_indexed_bitvec`
and use manifest status
`reviewed_fmap_as_finite_support_result_words_as_type_indexed_bitvec`.
Both qualifiers and the existing lookup witness remain mandatory; their
combination permits no additional statement or semantic difference.
The tagged declaration's own signature must
mention `HolFiniteMapExact`; a raw function-backed `α → Option β` map is
ineligible. The module must contain a checked canonical witness named
`holFmapAsFiniteSupportResultWitness_<declaration>`, whose final equality/iff
conclusion mentions the tagged declaration on exactly one side, applies a lookup
operation to that side, and states an unconditional or premise-independent
lookup-level correspondence to an independent HOL-shaped raw map operation or
codec on the other side. A witness is rejected when it is missing, vacuous,
type-name-only, wrongly-named, unrelated, a self-equality (both sides
syntactically identical), mentions the tagged declaration on both sides or
neither side, does not apply a lookup to the tagged declaration's side, or
assumes the target relation in a premise. The reference checker verifies
carrier/witness shape and Lake checks the proof; neither establishes HOL
correspondence. The qualifier is a representation statement only: it does not
authorize changed quantifiers, hypotheses, conclusions, `BEq` side conditions,
or word-model differences, and the manifest must use status
`reviewed_fmap_as_finite_support_result` after source comparison.

**Qualify standalone finite-map input parameters.** Use
`(fmap_as_finite_support_parameters := [binder, ...])` for explicitly named
HOL `|->` inputs represented directly by `HolFiniteMapExact`, when the result
is not a finite map. Each binder must have that explicit carrier and a
same-module kernel-checked
`holFmapAsFiniteSupportParamWitness_<declaration>_<binder>` establishing its
lookup/finite-support codec roundtrip. This is distinct from qualifiers for
structure fields and map-valued results. Source review must preserve binder
order, hypotheses, and conclusions; the representation witness and checker
do not prove HOL-to-Lean correspondence or permit other statement differences.
Record the named parameters in the reviewed manifest, with the matching
`reviewed_fmap_as_finite_support_parameters` status (or its supported combined
status).

**Qualify a map parameter and a finite-map product component.** Use
`(fmap_as_finite_support_parameter_product_result := (map_parameter := binder)
(result_component := component_N))` when a declaration consumes one explicitly
named HOL `|->` input and returns a bare product (not a named structure) whose
`N`-th top-level component is a finite map. The binder must be an explicit
`HolFiniteMapExact` parameter and the result type must split on top-level `×`
into exactly `N` components with the `N`-th one at that carrier. The same-module
`holFmapAsFiniteSupportParamWitness_<declaration>_<binder>` codec roundtrip and
`holFmapAsFiniteSupportResultWitness_<declaration>` lookup-level witness are both
mandatory, and the qualifier cannot combine with any other representation
qualifier. Source review must compare the complete typed HOL declaration and
both carriers; the syntactic and kernel checks do not establish HOL
correspondence. Use manifest status
`reviewed_fmap_as_finite_support_parameter_product_result` after that
comparison.

**Qualify map parameters and a state-carrier result.** Use
`(fmap_as_finite_support_parameter_state := [binder, ...])` when a direct
`def` consumes one or more explicitly named HOL `|->` input maps represented by
`HolFiniteMapExact` and returns a state carrier whose finite-map fields use the
canonical translation. Every listed binder must be an explicit
`HolFiniteMapExact` parameter with a same-module
`holFmapAsFiniteSupportParamWitness_<declaration>_<binder>` codec roundtrip, and
the result carrier must resolve to one structure in the module or its imports
with a `HolFiniteMapExact` field and a same-module canonical carrier roundtrip
witness (`holFmapAsFiniteSupportWitness` or, for an imported carrier, the
reviewed `holFmapAsFiniteSupportRelationWitness_<Carrier>` re-export). The
qualifier cannot combine with any other representation qualifier. Source review
must compare the complete typed HOL declaration and both carriers; the syntactic
and kernel checks do not establish HOL correspondence. Use manifest status
`reviewed_fmap_as_finite_support_parameter_state` after that comparison.

**Qualify a constant empty finite-map carrier.** Use
`(fmap_as_finite_support_empty)` when a tagged declaration states its map as
HOL's constant `FEMPTY` (a bare constant empty `|->` map), which Lean renders
with the reviewed constant `HolFiniteMapExact.empty`. The qualifier covers only
that constant occurrence: the tagged declaration's own signature must mention
`HolFiniteMapExact.empty`, and no `HolFiniteMapExact` binder may appear (a named
input map needs `fmap_as_finite_support_parameters`, and a map-valued result
needs `fmap_as_finite_support_result`). It cannot combine with any other
representation qualifier except `total_function_inhabitants`, whose instances
may still render HOL's total functions inside the same statement. The module
must contain a checked `holFmapAsFiniteSupportEmptyWitness_<declaration>` whose
statement is an unconditional equality applying `.lookup` to
`HolFiniteMapExact.empty` on one side and relating it to the raw constant-`none`
map on the other, without mentioning the tagged declaration. The reference
checker verifies carrier and witness shape and Lake checks the proof; neither
establishes HOL correspondence. The qualifier is a representation statement
only: it authorizes no changed quantifiers, hypotheses, conclusions, side
conditions, or word-model differences, and the manifest uses status
`reviewed_fmap_as_finite_support_empty` after source comparison.

**Qualify map parameters and existential map results together.** Use both
`(fmap_as_finite_support_parameters := [binder, ...])` and
`(fmap_as_finite_support_existentials := [binder, ...])` when a declaration
consumes a canonical finite-map parameter and asserts a canonical finite map
through an existential binder (for example HOL `INJ_has_fmap_linv`, which takes
`f : α |-> β` and concludes `∃ g : β |-> α. fmap_linv f g`). Both lists are
nonempty and their binders are distinct; the parameter witnesses
(`holFmapAsFiniteSupportParamWitness_<declaration>_<binder>`) and existential
witnesses (`holFmapAsFiniteSupportExistentialWitness_<declaration>_<binder>`)
remain required, and the qualifiers cannot combine with any other finite-map
qualifier. Use manifest status
`reviewed_fmap_as_finite_support_parameters_existentials` with both
`fmap_as_finite_support_parameters` and `fmap_as_finite_support_existentials`
fields and a source-comparison note naming every parameter and every
existential binder. The combination with `words_as_type_indexed_bitvec` is not
supported yet; add its checker rules before tagging such a declaration. The
syntactic checks and Lean witnesses do not establish HOL correspondence, so
review the complete HOL statement and both map binders independently.

**Qualify the closure simulation's predicate map domain.** The narrow
`(fmap_as_finite_support_parameter_predicate_domain := [code1, rel])`
qualifier covers both the direct HOL `|->` input `code1` and the first map
domain of the higher-order predicate `rel`. It is restricted to `eval_sim_def`
and `IMP_semantics_eq` in the closure-to-BVL proof counterpart `EvalSim.lean`;
it cannot combine with another representation qualifier. Record the exact
ordered binder list and status
`reviewed_fmap_as_finite_support_parameter_predicate_domain` after comparing
the full HOL declarations and inferred types. The source checker requires the
direct-map witness, both predicate codec roundtrips and the complete simulation
definition; the attribute and export audit the fixed checked declarations,
codec bodies, witness type, axiom closure and elaborated simulation shapes.
These gates do not replace source review or authorize any other carrier,
premise, result, evaluator, or semantic difference. Record the inherited
real-model assumption separately when it applies.

**Qualify the TMC declarations' body-bound maps.** The narrow
`(fmap_as_finite_support_universals := [...])` qualifier is restricted to two
reviewed declarations of
`cakeml/compiler/backend/proofs/bvi_tmcProofScript.sml`, and to no others.

- `hypothesis_def`, ported as `Induction.hypothesis`: universals `[f]`, with
  `(fmap_as_finite_support_relation := [BviState.refs])` and
  `(fmap_as_finite_support_existentials := [nextMap, wrapMap, workMap])`. The
  theorem must bind `f` as a universal `HolFiniteMapExact Nat Nat`.
- `evaluate_cb`, ported as `CallBlockCorrectness.evaluate_cb`: universals
  `[refs]`, with
  `(fmap_as_finite_support_relation := [BviState.refs, f])` and
  `(fmap_as_finite_support_existentials :=
  [ordinaryMap, wrapMap, auxMap, workMap])`. The theorem must bind `refs` as a
  universal `HolFiniteMapExact Nat (Ref Value)`.

Neither site may combine with any other representation qualifier. Record the
exact ordered lists for the site you tag and status
`reviewed_fmap_as_finite_support_relation_existentials_universals` after
comparing the complete typed HOL declaration. The source checker validates
the map binders and the same-module codec witness for that site
(`holFmapAsFiniteSupportUniversalWitness_hypothesis_f` for the hypothesis and
`holFmapAsFiniteSupportUniversalWitness_evaluate_cb_refs` for the call block);
the attribute and export additionally audit the checked declaration,
map-binder scopes, witness types, owners, codec bodies and axiom closure. These
checks do not establish HOL correspondence or authorize other semantic
differences. Record inherited real-model assumptions separately. The qualifier
covers only these two declarations, not any other TMC declaration.

**Qualify observations of computed finite-map results.** Use
`(fmap_as_finite_support_result_observations := [Producer, ...])` only
for explicitly named imported map producers used in the tagged observer's
type. Each producer must resolve uniquely to an imported tagged declaration,
return `HolFiniteMapExact` directly, carry `fmap_as_finite_support_result`,
and have its checked same-module canonical lookup witness and a
`reviewed_fmap_as_finite_support_result` manifest row with source review.
Local declarations or observer binders must not shadow the producer; short
names ambiguous among imported declarations are rejected. The producer list
must be nonempty, distinct, used in the observer signature, and identical in
the attribute and observer manifest row. Use status
`reviewed_fmap_as_finite_support_result_observations` after separately
comparing the observer's complete HOL statement and carriers.

This qualifier records only the canonical representation of those computed
map results. It does not qualify an observer's own map parameters, authorize
raw function maps, change any quantifier or hypothesis, or establish the
observer from producer acceptance. It cannot combine with any other
representation qualifier. The reference checker validates producer resolution,
usage, result carrier, witness and manifest evidence syntactically; the
elaborated-attribute export checks manifest agreement and Lean checks the
witness. None establishes cross-language correspondence. Complete source
review of both the producer and observer remains required.

**Qualify map parameters and observed map results together.** Use the single
`(fmap_as_finite_support_parameter_observations :=
  (map_parameters := [code, ...]) (map_producers := [Flapjack.Producer, ...]))`
qualifier when the same declaration needs both translations. Both lists are
nonempty and distinct; producer names are fully qualified. It cannot combine
with another representation qualifier. Every input map binder must be named,
have the same canonical parameter witness as the standalone parameter qualifier,
and no carrier with finite-map fields is covered. Each producer must meet all
requirements of the observation qualifier, including imported reviewed status,
its witness, and occurrence in the elaborated type. Use manifest status
`reviewed_fmap_as_finite_support_parameter_observations` with both existing
parameter and producer lists. The source-review note names every listed input
and producer and compares the entire HOL declaration, including all computed
maps. Syntactic and elaborated checks do not establish HOL correspondence.
The checker supports `chain_exps_semantics`, `chain_exps_semantics_call`, and
`semantics_cond_call_compile_inc` in their closure-to-BVL counterpart modules,
and `FUNION_FEMPTY_FUPDATE_LIST` in its closure-call counterpart. Expand that
scope only after adding checks and source review for the new carrier shape.
The elaborated binder guard examines top-level map binders after reduction; it
does not inspect maps nested inside binder types or within propositions.

**Qualify the factored closure list relation.** The narrowly scoped
`(nested_list_rel_as_mutual := [FunctionsRel])` qualifier records the
recursive-closure `LIST_REL` factoring in `clos_annotateProof$v_rel` into the
mutually inductive `FunctionsRel`. Both `ValueRel` and `EnvOk` members in
`ClosAnnotate/Proofs/ValueRelation.lean` must carry it. An observer must depend on
`ValueRel` or `EnvOk` and must not expose `FunctionsRel`; tagged declarations
with those dependencies require the qualifier. The attribute and exporter
follow elaborated types and definition bodies, stopping at the public relations;
they do not follow theorem proofs. Observers are restricted to ClosAnnotate
modules and the corresponding annotation scripts. An observer may combine it
only with `(fmap_as_finite_support := [refs, code])`, retaining all finite-map
owner and witness checks; use status
`reviewed_fmap_as_finite_support_nested_list_rel_as_mutual` for that
combination. The sole additional combination is the source-shaped
`ClosAnnotate.relUpdateThunkSource` theorem for `rel_update_thunk`, with
`fmap_as_finite_support_relation := [State.refs, State.code, sourceRefs]`
and `fmap_as_finite_support_existentials := [targetRefs]`, in that order.
It retains the separate state and existential roundtrip witnesses and uses
`reviewed_fmap_as_finite_support_relation_existentials_nested_list_rel_as_mutual`.
Producers cannot combine qualifiers, and all other combinations remain
disallowed. Use manifest status `reviewed_nested_list_rel_as_mutual`
for the nested qualifier alone after comparing every source rule and the
`functionsRel_iff` witness with the typed HOL capture. The elaborated audit
checks the mutual block, constructor and witness types, and witness axioms; it
does not establish HOL correspondence. The qualifier authorizes only this
factoring, not any changed rule, hypothesis, carrier, or conclusion.
Edits to `Flapjack/Test/NestedRelationAudit.lean` require re-review of the
qualifier and its source comparison, followed by updating its audit-file digest
in `scripts/check_hol_ref_export.py`. The digest covers the audit, not the
ported declarations or their proof bodies.

**Qualify multi-carrier finite-map relations.** Use
`(fmap_as_finite_support_relation := [Carrier.field, ...])` when a HOL relation
mentions multiple carrier structures and needs explicit ownership for the
finite-map fields it actually traverses (for example HOL `state_rel_def`,
whose only translated finite-map field is `PanSemStateFiniteExact.globals`). Each
entry names one field of one carrier; the carrier must be declared in the module
or reachable through its imports and that field's type must be the reviewed
canonical `HolFiniteMapExact` translation (a raw `α → Option β` map is
ineligible). The tagged declaration must name every entry carrier; the one
reviewed body-only exception is the allowlisted `Prop`-valued `def`
`InterpAssum` (`interp_assum_def`) in
`Flapjack/Compiler/Backend/ClosInterp/Proofs/Simulation.lean`, keyed on module
plus declaration name; its relation body traverses an imported carrier that may
occur only in the body, with the manifest source-review note recording that
body-only reachability. Widen the checker's explicit allowlist only after
reviewing another declaration. The qualifier
covers only the listed maps (and their HOL vs Lean representation); a bare
entry (a name without a dot) records a standalone finite-map binder of the
tagged declaration, including a universally quantified binder inside an induction
hypothesis. The declaration must bind that name at the reviewed canonical
`HolFiniteMapExact` translation and needs no carrier witness, while a
`Carrier.field` entry must name one field of one carrier that is declared in the
module or reachable through its imports with a `HolFiniteMapExact` field. The
qualifier does not authorize changed quantifiers, hypotheses, conclusions, `BEq`
side conditions, or word-model differences. Each distinct entry carrier needs a
same-module checked canonical witness
`holFmapAsFiniteSupportRelationWitness_<Carrier>` naming the carrier and stating a
genuine `toX`/`ofX` roundtrip with its broad counterpart (a carrier named in the
statement that contributes no translated finite-map field needs no witness). This
qualifier is mutually exclusive with `fmap_as_finite_support` and
`fmap_as_finite_support_result`, cannot use `reviewed_exact`, and requires
manifest status `reviewed_fmap_as_finite_support_relation` with a
source-comparison note after the reviewer compares each HOL conjunct. The
source checker conservatively requires `Prop` or an arrow chain of identifier
or fully parenthesized domains ending in `Prop` for a relation-valued
definition; it does not
infer a result through an alias. It
rejects raw-string header syntax, let/have expressions in definition headers,
and unrecognized declaration names rather than inferring their shape. For a
theorem, it ignores owner evidence after the first let/have expression. A
state-valued conversion cannot use this qualifier.

**Qualify a state-valued field copy between two carriers.** Use
`(fmap_as_finite_support_cross_carrier := (src := C1) (dst := C2)
(fields := [f, ...]))` for a HOL definition that copies the named `|->` fields
between two reviewed carriers that both declare them, such as the state-valued
`ext_def`/`bst_def` conversions, where `fmap_as_finite_support` has no unique
owner and `fmap_as_finite_support_relation` is restricted to `Prop`-valued
relations. The two carriers must be distinct, resolve to one structure each in
the module or its imports, and both declare every listed field with the
canonical `HolFiniteMapExact` translation; the tagged declaration must name both
carriers as whole identifiers. The module must contain a checked witness
`holFmapAsFiniteSupportCrossCarrierWitness_<declaration>` naming both carriers
and stating their field correspondence (for example, that dropping the copied
fields from the converted value returns the original). A carrier whose leaf name
is declared by more than one structure — HOL's `bvl_to_bvi_def` converts
`bvlSem$state` into `state`, both named `state` — is written with Lean's
identifier escape, `(src := «BvlSem.State»)`, and must then appear as that
qualified name in the tagged declaration. The qualifier is restricted to
`ext_def`, `bst_def`, `bvl_to_bvi_def` and `bvi_to_bvl_def`; widen it only after
adding checker and source-review rules for the new carriers. It records only
that translation and authorises no change to quantifiers, hypotheses,
conclusions, `BEq` conditions or word models; it may combine only with
`words_as_type_indexed_bitvec`, giving manifest status
`reviewed_fmap_as_finite_support_cross_carrier` or its
`_words_as_type_indexed_bitvec` form, and can never be `reviewed_exact`.
`check_hol_ref_export.py` compares the manifest field with the elaborated
attribute in both directions.

**Qualify existential finite maps.** Use
`(fmap_as_finite_support_existentials := [binder, ...])` for explicit HOL
existential finite-map binders represented by `HolFiniteMapExact`. Each binder
needs a same-module checked
`holFmapAsFiniteSupportExistentialWitness_<declaration>_<binder>` establishing
the lookup and finite-support roundtrip. Source review must preserve the
quantifier's scope and role. Use manifest status
`reviewed_fmap_as_finite_support_existentials` and a source-comparison note
naming each binder. When a declaration also needs the multi-carrier relation
qualifier, use `reviewed_fmap_as_finite_support_relation_existentials`; both
sets of witnesses and reviews remain required. The supported word-translation
combinations append `_words_as_type_indexed_bitvec` to the corresponding status.

Unused HOL binders may be retained or omitted only when source review confirms
that they are vacuous for the particular statement or case. Document any omission
beside the declaration; never drop a guard, hypothesis, or conclusion dependency.

**Combine multi-carrier relation and word translation.** When a HOL relation
must be represented both through the canonical finite-support map translation
and through the type-indexed `'a word`/`'ffi` translation, tag the declaration
with `(fmap_as_finite_support_relation := [...])` and
`(words_as_type_indexed_bitvec)` together. The manifest status is
`reviewed_fmap_as_finite_support_relation_words_as_type_indexed_bitvec`, both
qualifiers are required together, and neither single status is accepted. The
word-carrier and positivity obligations are checked on the tagged signature as
for the field-based combination, and the same-module per-carrier relation
witnesses remain required. This combination is limited to the relation
qualifier: it cannot be combined with `fmap_as_finite_support`,
`fmap_as_finite_support_result`, or `fmap_as_finite_support_equalities`.

**Qualify theorem-level finite-map equalities.** Use
`(fmap_as_finite_support_equalities)` when the tagged declaration is a theorem
whose conclusion is a conjunction of `HolFiniteMapExact` map *equalities* (for
example HOL `slc_tlc_rw`), rather than a declaration whose own result/input
carrier is a finite map. This is a conjunction-specific qualifier, so at least
two top-level equality conjuncts are required. The checker counts the top-level
conjuncts `N` of the theorem's conclusion and requires, in the same module, one
checked witness `holFmapAsFiniteSupportEqualityWitness_<declaration>_<i>` for
each `i = 1..N`.
Every witness must state an unconditional equality with each side shaped
precisely as `<map expression>.lookup <key>` (only safe outer parentheses may
wrap a side), where the key is a universally bound identifier in the statement
(no fixed keys, no wrapping `let`, prefix lookup, or nested term), must apply
both lookups at the same key, must be syntactically associated with its numbered
conjunct (each side of the `i`-th witness must be exactly the corresponding side
of the `i`-th conjunct), must not be an `↔`, a self-equality, or have a premise
that already assumes the relation, and must NOT mention the tagged theorem at all
(this rejects the ignored-proof / threaded-argument pattern that passes a theorem
application as a term, and the inert-`let` bypass that hides a reference to the
tagged theorem behind a discarded binder). The qualifier is mutually exclusive
with `fmap_as_finite_support`, `fmap_as_finite_support_result`, and
`fmap_as_finite_support_relation`, cannot use `reviewed_exact`, and requires
manifest status `reviewed_fmap_as_finite_support_equalities` with a
source-comparison note in the reviewer field. The checker's checks are syntactic:
it validates witness count, naming, exact equality shape, same-key application, a
universally bound key, and per-conjunct association, but it does not prove that
the Lean witnesses and conjuncts correspond to the HOL map equalities, so source
review must still compare each numbered witness against the
HOL equality and record that comparison in the reviewer note.

**Qualify a single theorem-level finite-map equality.** Use
`(fmap_as_finite_support_equality)` when the tagged declaration is a theorem
whose entire conclusion is exactly one `HolFiniteMapExact` map *equality* (for
example HOL `res_var_FEMPTY` or numeric `fperm_code` empty), rather than a
conjunction of equalities. The checker requires the conclusion to contain
exactly one top-level conjunct, splits the stripped conclusion on `=`, and
requires, in the same module, one checked witness
`holFmapAsFiniteSupportEqualityWitness_<declaration>` whose two sides are shaped
precisely as `<map expression>.lookup <key>` (only safe outer parentheses),
applied at the same universally bound key, unconditional, not a self-equality,
not mentioning the tagged theorem, and with no premise assuming the relation.
A conjunction must use the plural `(fmap_as_finite_support_equalities)` instead,
and a raw `alpha -> Option beta` map is rejected (the canonical carrier is
`HolFiniteMapExact`). The qualifier is mutually exclusive with
`fmap_as_finite_support`, `fmap_as_finite_support_result`,
`fmap_as_finite_support_relation`, `fmap_as_finite_support_equalities`, and the
function/heterogeneous-function qualifiers, cannot use `reviewed_exact`, and
requires manifest status `reviewed_fmap_as_finite_support_equality` with a
reviewer note containing both `source` and `fmap_as_finite_support_equality`.
The checker is syntactic and does not prove the Lean witness equals the HOL
equality, so source review must compare the single witness against the HOL
equality and record the comparison in the reviewer note.

**Qualify the HOL word-dimension and FFI-universe translation.** Use
`(words_as_type_indexed_bitvec)` when the only carrier difference from the HOL
declaration is the standard translation of HOL's type-indexed `'a word`
(dimension `dimindex (:α)`) to Lean's positive-width `BitVec width` and of HOL's
`'ffi ffi_state` to a universe-0 Lean host type `σ : Type`. The tagged
declaration must name `BitVec`, or name a reviewed width-indexed carrier
structure or inductive family (declared locally or reached through imports)
whose own header carries `[NeZero <width>]` for its width parameter and some
field or constructor payload of that SAME owner mentions `BitVec <width>`
(directly, or through the single reviewed word abbrev
`RiscV.Word <width>` at `Flapjack/RiscV/Model.lean:17` (`abbrev Word (width :
Nat) := BitVec width`), which counts as the same `BitVec` carrier at that same
width identifier) with that same width identifier; the carrier is
resolved from its declaration, never accepted by name alone, and the
`[NeZero <width>]` discharge and the word-carrier field must come from the
SAME owning declaration and the same width identifier (a header with
`[NeZero other]` or a field such as `BitVec 5 × HolWordLab width` does not
qualify); the check is syntactic and resolves only the known reviewed abbrev
`RiscV.Word`, not arbitrary abbrev unfolding, so any other word alias does not
qualify until it is added to the reviewed abbrev list; a name with several owners (a
local duplicate shadowing an imported owner) is rejected as ambiguous unless the
signature uniquely resolves it. Every word dimension occurring in the tagged
signature (not only the first) must be bound at its own `Nat` width with its own
`[NeZero <id>]` discharge; a literal `BitVec 0` dimension and a `[NeZero 0]`
discharge are rejected as non-positive. The
declaration must retain `[NeZero width]` as the
discharge of HOL's `dimindex (:α) ≥ 1`, and must not restate word-dimension
positivity as an extra hypothesis (`width ≠ 0`, `0 < width`, `Nat.pos`,
`NeZero.out`); when it mentions the FFI carrier `HolFfiState`, the host type must
be bound as `{σ : Type}` (or `Type 0`) without a universe-level variable or a
`Sort`, and `Type n` for `n ≥ 1` is rejected. This is a
conventional data-structure translation only: it authorizes no change to
quantifiers, hypotheses, side conditions, or conclusions, and no cross-assistant
agreement theorem is required. It cannot use `reviewed_exact`; use manifest
status `reviewed_words_as_type_indexed_bitvec` after comparing the HOL and Lean
declarations. When the same declaration also carries
`fmap_as_finite_support`, use the combined status
`reviewed_fmap_as_finite_support_words_as_type_indexed_bitvec` (both qualifiers
required together; the checker rejects either one missing). The reference
checker reads the tagged declaration's signature, not its proof or body, when
verifying the `BitVec`/`NeZero`/`Type` obligations; it remains syntactic and
does not prove HOL-to-Lean correspondence, so source review must compare the
declaration itself.

**Combine the mlstring and word renderings.** Use the empty-list
`(names_as_string := [])` (with `(names_as_string_boundary := [])`) together
with `(words_as_type_indexed_bitvec)` when a declaration's only carrier
differences are HOL's anonymous `mlstring` literals rendered as Lean `String`
and HOL's type-indexed `'a word` rendered as `BitVec width`. The declaration
must carry `[NeZero width]`, name a word carrier as the words qualifier
requires, and keep the same-module `holMlStringWitness_<declaration>` proving a
`NameRanged` or `DisplayExprRanged` result; the reviewer note must say "no
named binder" because no named binder carries the `mlstring` payload. The
combined status is
`reviewed_names_as_string_words_as_type_indexed_bitvec`; the checker rejects
either qualifier alone under that status and rejects `reviewed_names_as_string`
when the words qualifier is also present. It authorizes no other carrier,
hypothesis, or conclusion difference, and source review must compare the
complete HOL clause list. `check_hol_theorem_map.py`, the reference checker and
the export audit each enforce one part of this shape; none proves
cross-language correspondence.

**Qualify the string-tree rendering.** Use `(str_tree_as_strings)` on a
declaration whose own source composes HOL's `map_to_append`,
`str_tree_to_strs` and `display_to_str_tree` over a per-stage display function
(the `*_to_strs_def` family). The qualifier records that HOL's `mlstring`
separator and string-tree payloads are rendered with Lean `String` through the
reviewed `mapAppendDisplayStrings`/`displayStrTreeToStrings`/`displayToStrTree`
layer, and that every fragment fed to the tree renderer is byte-rangeable. The
module must contain a checked `holStrTreeWitness_<declaration>` whose conclusion
is `DisplayStrTreeRanged` (or `DisplayPrettyRanged`), either directly or under
a universal quantifier prefix. The qualifier is mutually exclusive with every
other representation qualifier, requires manifest status
`reviewed_str_tree_as_strings` with a source-review note naming the qualifier,
and authorizes no other carrier, hypothesis, or conclusion difference. Source
review must compare the complete HOL clause list; the witness and the checkers
do not establish HOL correspondence.

**Qualify a word-free HOL dimension used numerically.** Use
`(word_dimension_as_width := width)` only when the HOL declaration takes a
type dimension `(:'a)` but has no word-valued carrier, and uses that dimension
only through its numeric size (`dimindex`/`dimword`). Lean must bind the named
`(width : Nat)` explicitly with `[NeZero width]`; `dimword` becomes `2 ^ width`.
The qualifier is mutually exclusive with `words_as_type_indexed_bitvec` and
requires manifest status `reviewed_word_dimension_as_width`. The reference
checker verifies the Lean binder, positivity discharge, word-free signature,
and exclusivity, but cannot verify that HOL actually has the dimension argument
or uses it only numerically. Source review must check both points, compare the
entire equation and its operator associativity, and record the comparison in
the manifest. The qualifier permits no changed hypotheses or behavior and does
not itself prove cross-language equivalence.

**Qualify two independent word-free dimensions.** Use
`(word_dimensions_as_widths := [t, w])` for a dimension-only real definition
such as original binary_ieee `largest_def` or `threshold_def`. The declaration
must bind exactly two distinct explicit `(t : Nat)` / `(w : Nat)` parameters,
each with its own `[NeZero ...]`, and return Mathlib `ℝ`/`Real` without
word-valued arguments, extra binders, or positivity premises. Keep HOL's two
independent dimensions and compare the entire formula: dimindex is the named
width, dimword is `2 ^ width`, and all UINT_MAX/INT_MAX uses retain the original
dimension. The qualifier permits no fixed-width specialization, real-domain
restriction, changed equation, or cross-language equivalence claim. It is
mutually exclusive with all other representation qualifiers except the
separately reviewed `reals_as_rational_cuts` family marker. Use manifest status
`reviewed_word_dimensions_as_widths`, the identical ordered pair and a local
source-comparison note naming both dimensions. The singular
`word_dimension_as_width` route remains separate and unchanged. Parser,
source/manifest checkers and native attribute export validate this scope and
agreement; none independently proves HOL-to-Lean correspondence.

**Qualify the reviewed binary64 real rendering.** Use
`(reals_as_rational_cuts)` on a tagged declaration whose own source uses a
declaration of the reviewed HOL-standard-library IEEE renderings
(`Flapjack/Misc/MachineIeee.lean`, `Flapjack/Misc/BinaryIeee*.lean`). Those
renderings represent each HOL `real` inside `binary_ieee`/`machine_ieee`
rounding by a Lean `Rat` when the real is rational, and the square root of
`fp64_sqrt` by its rational cut. This is admissible only because HOL's rounding
specification (`float_round_with_flags`, `float_round`, `round`,
`closest_such`, `is_closest`, `threshold`) inspects its real argument only
through order, equality and absolute-difference comparisons with rationals,
which the cut decides exactly, and because the rounded value does not depend
on HOL's choice operator. Agreement with HOL's real-number specification
remains the external assumption of `docs/SOUNDNESS.md` item 8. The qualifier
records that representation only: it authorizes no change to clauses,
hypotheses, conclusions, NaN or flag behavior. `check-hol-refs.py` requires
the qualifier exactly on the tagged declarations whose own source (signature
and body, comments excluded) names a rendering declaration, and rejects it
elsewhere, except for the reviewed bit-only forms `HolFloat`,
`holFloatIsNormal`, `holFloatIsSubnormal`, `holFloatNegate`, `holFloatAbs`,
`holFp64ToFloat`, `holFloatToFp64`, `holFp64Abs`, `holFp64Negate`,
`holFp32ToFloat`, and `holFloatToFp32`.
The checker exempts these forms only while their canonical bodies, namespace,
and unique declaration ownership pass its fail-closed checks; real-dependent
operations still require the qualifier. These checks do not establish
HOL-to-Lean equivalence or replace source review.
A declaration that merely calls a qualified declaration (for
example the wordSem `evaluate` calling `inst`) is a dependent: it does not
carry the qualifier but must record `"inherits_reals_as_rational_cuts": true`
and a note naming the inherited assumption in the theorem map.
`check_hol_ref_export.py` compares that field, in both directions, with the
constant closure computed by `scripts/HolRefExport.lean` (types, bodies of
definitions, and constructors of inductive types and relations, through Flapjack
definitions and datatypes; theorem proofs are not followed). The inherited
marker propagates the assumption only; it is not a review of the untagged
definitions on the path. NaN results (`float_some_qnan`, HOL choice rendered by
`Classical.epsilon`) are outside
the qualifier. The status is `reviewed_reals_as_rational_cuts` when no other qualifier
applies; otherwise the status the other qualifiers require is kept and the
manifest records `"reals_as_rational_cuts": true`. The manifest note must
name the qualifier and SOUNDNESS item 8, and it can never be `reviewed_exact`.

**Qualify canonical finite-set enumerations.** Use
`(set_as_list_canonical)` on a tagged declaration whose own source (signature
or body, comments excluded) names HOL's `SET_TO_LIST` (`HOL/src/list/src/
listScript.sml:2757`). HOL builds that list by repeatedly taking `CHOICE` of the
non-empty remainder, so the order of the result is unspecified; the Lean
counterpart uses the reviewed canonical `setToList`
(`Flapjack/Misc/SetToList.lean`), the `Finset.toList` order of
`s.Finite.toFinset`, and the empty list for an infinite set (HOL's definition
diverges there). The qualifier records that order-independence is claimed only
up to the observed domain: every observed use consumes the enumeration through
order-insensitive sparse-tree insertion, and the sets involved are finite, so
no downstream statement depends on the enumeration order. It authorizes no
other statement, hypothesis, carrier, evaluator or word-model difference. It
may combine with `words_as_type_indexed_bitvec` (the usual word carrier in
those declarations), and with `fmap_as_finite_support`,
`fmap_as_finite_support_parameters`, `fmap_as_finite_support_relation` or
`fmap_as_finite_support_function` when the declaration's own signature names
the `HolFiniteMapExact` carrier, field, relation or function alias the
enumeration reads (for example a `word_elimProof` location collector over a
`|->` store, over a state carrier with finite-map fields, or a gc predicate
over the reviewed `WordSemGcFun` alias); those combinations keep the
finite-map qualifier's witness and field checks. It may not combine with any
array, string-name, nested-relation or real-rendering qualifier. Source review
must compare the complete typed HOL declaration and confirm both the
finiteness of the enumerated set and that the consuming operation is
order-insensitive. The status is
`reviewed_set_as_list_canonical` when no other qualifier applies; otherwise the
status the other qualifiers require is kept and the manifest records
`"set_as_list_canonical": true`. `check_hol_ref_export.py` compares that field
in both directions with the elaborated `@[hol]` attribute; the attribute and
export checks validate the shape only and do not establish HOL correspondence.

**Qualify definitions equal to HOL's on well-formed substitutions only.** Use
`(equal_on_wfs_substitutions)` on a tagged *definition* whose clauses are HOL's
but whose value depends on a substitution walker, normalizer or unifier. HOL
constrains these (`vwalk`, `walkstar`, `unify`, and the inference forms
`t_walkstar` and `t_unify` built on them) by equations conditional on `wfs`;
outside `wfs` HOL leaves the value unspecified and the Lean rendering makes a
choice. This is the one exception to the rule that a qualifier records only a
representation: it records the domain on which the two definitions are equal. It
authorizes no changed clause, order, message, hypothesis or result, and no
difference on well-formed substitutions. It is never for theorems. A theorem
states HOL's own `t_wfs` premise; where HOL's theorem has none, its docstring and
row carry the caveat instead.

The qualifier accompanies exactly one of `fmap_as_finite_support` and
`fmap_as_finite_support_parameters`, and no other qualifier. That finite-map
qualifier keeps its witness and field checks and determines the status; the row
also records `"equal_on_wfs_substitutions": true`, and its source-comparison note
names the qualifier and `t_wfs`. The status is never `reviewed_exact`.
The attribute rejects the qualifier on a theorem. For reviewed rows,
`check_hol_ref_export.py` requires it on exactly the tagged definitions whose
elaborated closure (types, definition bodies and constructors; theorem proofs are
not followed) reaches `vwalk`, `walkstar` or `specifiedUnify` in
`Flapjack.HOL.Unification`. A definition that reaches them but equals HOL's on
every input belongs in `WFS_UNCONDITIONAL_DEFINITIONS` in that script instead,
with the reason: `compatible` and `tCompat` conjoin `wfs` or `t_wfs` of both
maps, `infer_d` resets the substitution to the empty map before using it,
`configOk` uses only the empty substitution, and `initialCondition` uses it only
at the fixed empty substitution. The checks find the dependency; they
do not prove equality, under `t_wfs` or on every input, which remains a
source-review obligation.

**Qualify total-function inhabitant instances.** HOL's total functions `EL`,
`HD`, `THE`, `LAST`, `ALOOKUP`, `LINV` and `ARB` return an unspecified value on
bad input, so their HOL statements need no inhabitancy premise. The Lean
renderings (`holEl`, `holHd`, `holLast`, `holThe`, `holLinv`, `holArb`,
`holHdNil`, `holFapply`, `holFapplyOutside`) instead take a `[Nonempty _]` or
`[Inhabited _]` instance on the element type. `holFrange` (`FRANGE_DEF`) and
`fevery` (`FEVERY_DEF`) are reviewed renderings whose own bodies apply
`holFapply`, so a declaration that names only one of them inherits the same
instance and may list its type binder (as `IN_FRANGE_FLOOKUP` and
`fevery_funion` do). Record that rendering with
`(total_function_inhabitants := [α, β, ...])`, naming the declaration's type
binders whose single instance exists only for it:

```lean
@[hol "hol4/src/coretypes/optionScript.sml" "THE_DEF"
  (total_function_inhabitants := [α])]
noncomputable def holThe {α : Type} [Nonempty α] : Option α → α
```

Every listed name must be a type binder with exactly one
`Nonempty`/`Inhabited` instance, every such instance in the signature must be
listed, and the declaration's own source must use at least one reviewed
rendering. The qualifier may combine with any other representation qualifier
that allows company (it cannot join the qualifiers that require being the
declaration's only qualifier, such as
`fmap_as_finite_support_parameter_tuple_result`) and can never have
`reviewed_exact` status: keep the status the other qualifiers require,
otherwise use `reviewed_total_function_inhabitants`, with a note naming the
qualifier and the HOL total function(s) rendered. It records
only that the instance renders HOL's unspecified value; it authorises no other
instance, hypothesis, or statement change, and source review must confirm the
instance is used only through those renderings. `check_hol_ref_export.py`
compares the manifest field with the elaborated attribute in both directions.

The Div-carrying `itreeScript` carrier `HolDivItree` is also a reviewed
rendering whose bad paths are HOL's `Return ARB` through `holArb`; its
constructors `holDivTreeRet`/`holDivDiv`/`holDivVis`, its unfold
`holDivUnfoldErr` and the `tracePrefix` observer inherit that inhabitant
instance, so a declaration naming one of those tokens in its signature may
list the result-type binder. `HolDivItreeRepOk`, `holDivRetRep`,
`holDivDivRep` and the path equation use `holArb` directly. The carrier keeps
HOL's exact three-constructor `itree_el`; it has no extra sentinel invariant.

The only approved transitive use is the `joinEnvLocals` definition and its
two odd-insertion theorems in the data-to-word GC counterpart. Their one
`Nonempty α` instance flows through `joinEnvLocals` to the reviewed `joinEnv`
rendering of HOL `THE`; the independent payload type `β` has no instance.
The source checker restricts this exception to those three declarations, and
the elaborated exporter checks the producer metadata, complete wrapper body,
theorem binders, premises and conclusions. The manifest note must explain the
transitive rendering. Three additional GC theorems, `joinEnv_nil`,
`joinEnv_eq_zip`, and `length_filter_snd_joinEnv_imp`, use `joinEnv` directly
in their signatures; their exception is restricted to those declarations and
the exporter checks their complete independently written types and producer
metadata. Proof-body mentions do not justify this qualifier. These checks do
not replace comparison with typed HOL.

**Record a reviewed transitive total-function rendering.** When a declaration's
own source names only a *tagged producer* that itself carries
`total_function_inhabitants`, and no reviewed rendering appears directly in its
signature, record the producer in the manifest field
`"inherited_from": "<producer Lean name>"` on the dependent row instead of
extending the hard-wired `joinEnv` list. The named producer must resolve to
another row in the same manifest that carries a non-empty
`total_function_inhabitants` list, and its identifier must occur in the
dependent declaration's own signature (a proof-body mention does not count).
The reviewer note must name `inherited_from` and the inherited rendering.
`check-hol-refs.py` feeds the named producer into the same
`total_function_inhabitants` validation used for the hard-wired sites, and
`check_hol_theorem_map.py` rejects an unknown producer and an `inherited_from`
field on a declaration without the qualifier. The field records only that the
instance renders HOL's unspecified value through that producer; it authorises
no other instance, hypothesis, or statement change, and the elaborated
exporter's checks are unchanged. The hard-wired `joinEnv`/`joinEnvLocals`
restriction remains binding for those declarations.

**Record the balanced-map delete family's transitive rendering.**
`deleteFindMax` and `deleteFindMin` carry `total_function_inhabitants := [κ,
ν]` directly: HOL's `ARB` pair on `Tip` is the reviewed `holArb (κ × ν)`.
`glue`, balanced-map `delete` and mlmap's `delete` name no reviewed rendering in
their own signatures; each records `inherited_from` — `glue` from
`deleteFindMax`, balanced-map `delete` from `glue`, mlmap `delete` from the
balanced-map `delete` — and the producer identifier occurs in the dependent
definition's own body, which is the definition case of the rule above. The
manifest notes name each producer and the inherited rendering; the source
checker, theorem-map checker and elaborated exporter are unchanged.

**Qualify unused HOL existential types.** The narrow
`hol_existential_inhabitants := [T2._t2, W1._w1, W2._w2]` qualifier applies
only to `stateRel_gcGen` for HOL `state_rel_gc_gen`. HOL's three independent
type variables have nonempty domains, whereas Lean requires one `Nonempty`
instance per independent type to construct the unused witnesses. The named
existentials must each have exactly their own named type and occur only as
unused witnesses. The audit checks the outer binder count and names, exact
original premises, instances, and all seven existential domains; source review
must also check the complete conclusion. This qualifier must accompany the reviewed finite-map
relation and word qualifiers and the manifest records the exact ordered list
and a source comparison note naming this qualifier. Keep the combined map/word
review status. The elaborated audit and export check enforce the metadata and
witness restrictions; neither proves that the rest of the statement matches
HOL. Independently compare the complete typed HOL theorem before review.

**Qualify generalized collection's unused HOL witnesses.** The distinct
`gc_lemma_existential_inhabitants := [W1._w1, W2._w2]` qualifier is reserved
for `gcLemma_gen`, the counterpart of `gc_lemma_gen`. It records the two
independent, inhabited HOL types used only for unused existential witnesses.
The theorem must retain both witnesses and one canonical `Nonempty` instance
for each type, with no other occurrences or added inhabitance assumptions.
Its dedicated telescope audit checks the original four premises and all seven
existential domains. Use it with the exact finite-map relation and word
qualifiers, and record the same ordered witness list and source comparison in
the theorem map. The audits do not establish correspondence of the remaining
conclusion: review the complete typed HOL statement and proof independently.

**Qualify fresh-reference allocation's unused HOL witness.** The narrow
`new_ref_existential_inhabitants := [β._p]` qualifier is reserved for `newRef`,
the counterpart of `new_ref_thm`. Its independent HOL witness type is inhabited;
Lean retains the unused witness and one `Nonempty β` instance. Use the word
qualifier and record both qualifiers in the theorem map. The source gate pins
the complete theorem header and the elaborated audit checks that the carrier
occurs only in its instance and unused existential. These checks do not prove
HOL correspondence: independently review the typed HOL statement and proof.

**Qualify Word64 evaluator unused HOL witnesses.** The narrow
`write_word64_existential_inhabitants := [β._unused]` qualifier is reserved
for `evaluateWriteWord64` and `evaluateWriteWord64On32`, the counterparts of
`evaluate_WriteWord64` and `evaluate_WriteWord64_on_32`. Each retains HOL's
independent unused existential witness and one `Nonempty β` instance. Combine
it with the target state's finite-map and word qualifiers and record all three
in the theorem map. The source gate pins each complete theorem header; the
elaborated audit checks that β occurs only in its instance and unused witness.
These checks do not establish HOL correspondence: independently review each
typed HOL statement and proof, including the order of the 32-bit payload words.

**Qualify reviewed unused HOL witnesses.** The narrow
`hol_unused_existential_inhabitants := [β._unused]` qualifier applies only to
`memoryRel_consAlt` (`memory_rel_Cons_alt`), `makePtrBits_correct`
(`Make_ptr_bits_thm`), and `memoryRel_byteArrayImp` (`memory_rel_ByteArray_IMP`).
Each retains the independent inhabited HOL type of its unused existential witness
using one `Nonempty β` instance. The first and third use the standalone finite-map
relation qualifier for `st` and `store`, respectively; the pointer theorem uses
the target state's `fpRegs`/`store` qualifier. All use the positive-word
qualifier. The source checker pins each complete theorem telescope, the elaborated
audit checks that β occurs only in its instance and unused witness,
and the manifest records the exact qualifier. These checks do not prove HOL
correspondence: independently compare each complete typed source statement.

**Qualify the rendering of HOL's choice operator.** HOL's `@` is total because
every HOL type is inhabited, whereas Lean's `Classical.epsilon` carries an
implicit `[Nonempty α]`. Use `(hol_choice_inhabitants := [α, ...])` when a
declaration's only added hypothesis is such an instance, feeding
`Classical.epsilon` as the rendering of `@`. Every listed name must be a type
binder with exactly one `Nonempty`/`Inhabited` instance, every such instance in
the signature must be listed, and the declaration's own source must use
`Classical.epsilon` or name a reviewed producer that does: the theorem
`holCompFfiSimps` inherits the instance through the tagged `holCompFfi`. The
qualifier is restricted to declarations in the PanItree modules
(`CompFfi.lean`, `Ltree.lean`, `Trace.lean`, `Equiv.lean`) whose own signature
names a reviewed choice rendering (`Classical.epsilon` or `holCompFfi`); it may
combine only with `words_as_type_indexed_bitvec`, and then the manifest status is
`reviewed_hol_choice_inhabitants_words_as_type_indexed_bitvec`; the checker
rejects every other module, name, or companion.
Widen it only after adding checker and source-review rules for the new carrier.
It records only that rendering and authorises no other instance, hypothesis,
conclusion, or statement change; source review must confirm the instance is used
only through that rendering. Use manifest status `reviewed_hol_choice_inhabitants`;
it can never be `reviewed_exact`. `check_hol_ref_export.py` compares the
manifest field with the elaborated attribute in both directions.

**Port the executable path, too.** As HOL definitions are ported, make the
compiler that `flapjack-compile` actually runs call the reviewed `@[hol]`
definitions. A tagged proof-only duplicate beside a different production
implementation is an intermediate step, not completion of the compiler port;
track the production replacement in a dependency-linked bead and test the executed path
against the original Pancake output. Keep a different executable implementation
only for a documented, material performance reason (for example, avoiding a
whole-array copy for each element update), and state the exact relationship to
the HOL-shaped definition and the evidence for the exception. Do not use a
performance exception merely because an existing Flapjack helper has a more
convenient interface.
