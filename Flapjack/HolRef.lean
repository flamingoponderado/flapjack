module

public meta import Lean
public meta import Flapjack.HolRef.PredicateCodec
public meta import Flapjack.HolRef.SimulationBody
public meta import Flapjack.HolRef.TmcUniversalBinder
public meta import Flapjack.HolRef.TmcCallBlockDeclaration
public meta import Flapjack.HolRef.UnificationTuple
public meta import Flapjack.HolRef.GeneraliseMapAudit
public meta import Flapjack.HolRef.StateRelGcInhabitantsAudit

public meta section

/-!
# `@[hol ...]`: cross-reference to the original HOL4 declaration

Every Lean theorem or definition that ports a declaration from the CakeML/HOL4
development carries

    @[hol "cakeml/pancake/proofs/pan_to_crepProofScript.sml" "pc_compile_correct"]

naming the HOL source file (repository-relative, inside the `cakeml`
submodule) and the exact HOL declaration name (`Theorem`, `Triviality`,
`Definition`, `Datatype`, ...). When a script declares the same name twice,
append its source line, e.g. `@[hol "...Script.sml" "name" 123]`. HOL4
library declarations are cited inside the pinned upstream `HOL` submodule, e.g.
`@[hol "HOL/src/list/src/listScript.sml" "EL_def"]`; `scripts/check-hol-refs.py`
accepts such a path only when the recorded gitlink, the checkout and the cited
blob are all the pinned commit. The older per-file `hol4/` snapshots remain
accepted during migration. The
experimental `list_as_array` qualifier records HOL list fields represented by
Lean arrays, e.g. `@[hol "...Script.sml" "dec_deg_def"
(list_as_array := [degrees])]`. It does not authorize a qualified tag until a
checked same-module representation lemma and checker gate exist. The
`names_as_string` qualifier records a narrowly reviewed HOL `mlstring` name
represented by Lean `String`. Its identifiers can name parameters or other
uses, not just structure fields, e.g.
`@[hol "...Script.sml" "fresh_name_def" (names_as_string := [name])]`.
The theorem-map reviewer classifies each identifier as equality/map-key-only
or byte-observable. Byte-observable identifiers are the explicit subset
`(names_as_string_boundary := [name])` and require a same-module checked
`holMlStringWitness_<LeanDeclaration>` whose conclusion establishes
`NameRanged` for the declaration's output. The witness may require
`NameRanged` input premises; the checker verifies only its name/result shape,
while Lean checks its proof and source review checks that the executed path
supplies its premises.
The `fmap_as_finite_support` qualifier records structure fields whose HOL
`|->` finite map is represented by the reviewed canonical Lean translation
`HolFiniteMapExact` (a `lookup` function together with a `finiteSupport`
proposition). It names fields, e.g.
`@[hol "...Script.sml" "set_var_def" (fmap_as_finite_support := [locals])]`.
The checker requires each named field to be declared in a same-module
structure, to actually use the `HolFiniteMapExact` carrier (a raw
`α → Option β` map is ineligible), and requires the same-module canonical
witness `holFmapAsFiniteSupportWitness` (`toExact`/`ofExact` roundtrips).
Extensionality is proved separately by `HolFiniteMapExact.ext`. This is a
representation statement only and
does not authorize changed quantifiers, hypotheses, conclusions, `BEq` side
conditions, or word-model differences.
It does not authorize any other carrier, statement, or behavior difference.
Qualified declarations remain subject to the checker and reviewed manifest.
The `fmap_as_finite_support_parameters` qualifier records explicitly named
standalone HOL `|->` input binders represented directly as
`HolFiniteMapExact`, for declarations whose result is not a finite map. Each
listed identifier must be an actual input binder of that type and must have a
same-module checked `holFmapAsFiniteSupportParamWitness_<declaration>_<binder>`
roundtrip through lookup and finite-support evidence. This is distinct from
both field-owned carriers and the result-map qualifier; source review must
still preserve HOL binder order, hypotheses, and conclusions.
The narrow `fmap_as_finite_support_parameter_predicate_domain` qualifier
records the closure simulation's direct `code1` finite map and the first map
domain of its higher-order `rel` input. It is restricted to the two reviewed
closure-to-BVL simulation declarations and requires the dedicated source,
codec, body and elaborated signature audits. It records no other difference.
The `fmap_as_finite_support_existentials` qualifier records named existential
finite-map binders represented as `HolFiniteMapExact`. Each listed binder
must be an explicit existential at that carrier and have a same-module
`holFmapAsFiniteSupportExistentialWitness_<declaration>_<binder>` roundtrip
through lookup and finite-support evidence. It is intended for HOL relations
whose statement existentially quantifies a finite map; it does not alter the
quantifier or witness role.
The `fmap_as_finite_support_relation` qualifier is the multi-owner form for a
HOL relation whose finite maps come from several carrier structures. It lists
`Owner.field` entries, requires each field to use `HolFiniteMapExact` and each
owner to appear in the tagged statement, and requires one same-module checked
`holFmapAsFiniteSupportRelationWitness_<Owner>` per owner. Each witness must
state a real `toX`/`ofX` roundtrip with that owner's broad counterpart. The
qualifier records only the finite-map carrier translations; the relation's
quantifiers, hypotheses, conclusions, and lookup semantics need their own
source comparison.
The `words_as_type_indexed_bitvec` qualifier records the candidate standard
translation of HOL's type-indexed `'a word` (dimension `dimindex (:α)`) to
Lean's positive-width `BitVec width`, and of HOL's `'ffi ffi_state` to a
universe-0 Lean host type. It is a translation statement only: a tagged
declaration must retain `[NeZero width]` (the discharge of HOL's
`dimindex (:α) ≥ 1`), must not restate positivity as an extra hypothesis, and
must bind the FFI host type as `{σ : Type}` (or `Type 0`) without a
universe-level variable or `Sort` when it mentions `HolFfiState`. Every word
dimension in scope (not only the first) must be bound at its own `Nat` width
with its own `[NeZero <id>]` discharge; a literal `BitVec 0` and a `[NeZero 0]`
discharge are rejected as non-positive. The signature need not pronounce
`BitVec` directly when it is
stated over a reviewed width-indexed carrier (declared locally or reached
through imports) whose own header carries `[NeZero <width>]` for its width
parameter and some field of that SAME owner mentions `BitVec <width>` with that
same width identifier; the carrier is resolved from its
declaration, never accepted by name alone, and its `[NeZero <width>]` discharge
and `BitVec <width>` field must belong to the SAME owning declaration and the
same width identifier (a header with `[NeZero other]` or a field such as
`BitVec 5 × HolWordLab width` does not qualify; a name with
several owners is rejected as ambiguous unless the signature uniquely resolves
it). It changes no quantifier,
hypothesis, side condition, or
conclusion, and it requires no cross-assistant agreement theorem. When the
declaration also carries `fmap_as_finite_support`, use the combined manifest
status `reviewed_fmap_as_finite_support_words_as_type_indexed_bitvec`; when it
also carries `fmap_as_finite_support_relation`, use
`reviewed_fmap_as_finite_support_relation_words_as_type_indexed_bitvec` (both
qualifiers required together in either case). The
reference checker reads only the tagged declaration's signature (not its proof
or body) and records both qualifiers.
The separate `word_dimension_as_width := width` qualifier is only for a
word-free HOL type dimension used numerically: it records the named explicit
`Nat` width and its own `[NeZero width]` discharge. It cannot be combined with
`words_as_type_indexed_bitvec`, and, like every qualifier, it permits no change
to the HOL declaration's equation or behavior.
The attribute is inert for the kernel; it exists so that

* a reader can find the original statement without a lookup table, whatever
  the Lean name is;
* `scripts/check-hol-refs.py` can verify that the cited file and declaration
  exist, and emit the HOL-to-Lean mapping;
* `#hol_refs` can list every cross-referenced declaration in scope.

When one HOL theorem is split across several Lean declarations (for example,
one per `evaluate` case of `pc_compile_correct`), every piece carries the same
attribute.  The rules for using it are in `AGENTS.md`.
-/

namespace Flapjack

/-- Location of the original HOL4 declaration. -/
structure HolRef where
  /-- Repository-relative path of the HOL script (CakeML, or the explicitly
      allowed byte-pinned external HOL4 snapshot), e.g.
      `cakeml/pancake/proofs/pan_to_crepProofScript.sml`. -/
  path : String
  /-- Exact HOL declaration name, e.g. `pc_compile_correct`. -/
  name : String
  /-- Source line, required when the HOL script declares this name more than once. -/
  line? : Option Nat := none
  /-- HOL list fields represented by arrays in this Lean port.  An empty array
      denotes an exact port; qualified ports require a checked representation
      lemma before the tag may be applied. Each named field must be declared in
      a same-module structure and have a checked theorem named
      `holListArrayWitness_<field>` whose conclusion relates that field to a HOL
      list through `RepresentsHOLNodeList`, without assuming that relation in
      the witness premises. The reference checker validates this shape; it does
      not independently prove source-to-Lean semantic correspondence. -/
  listAsArray : Array String := #[]
  /-- Lean identifiers whose `String` carrier represents HOL `mlstring` names.
      Identifiers need not be structure fields. The manifest reviewer
      classifies each as equality/map-key-only or byte-observable. For a
      byte-observable identifier, a same-module
      `holMlStringWitness_<LeanDeclaration>` theorem must establish `NameRanged`
      for the declaration's output; input `NameRanged` premises are allowed.
      The checker checks only the witness name/result shape, not source
      correspondence or executed-path premise discharge. -/
  namesAsString : Array String := #[]
  /-- Subset of `namesAsString` identifiers classified by source review as
      byte-observable; these require a same-module checked witness. -/
  namesAsStringBoundary : Array String := #[]
  /-- Type binders whose HOL `'a word` carrier is represented in the display
      path by the reviewed `CakeDisplayWord` class, the executable production
      rendering whose reviewed instance is `BitVec width` with
      `CakeDisplayWord.toNat = BitVec.toNat`. Each listed name must be a type
      binder with exactly one `[CakeDisplayWord _]` instance in the signature,
      and the module must contain the checked witness
      `holCakeDisplayWordWitness_<declaration>` proving that the class
      projection agrees with `BitVec.toNat` at the canonical instance. This is
      a representation statement only: it authorizes no other change to the
      declaration's hypotheses, result or word model, and it may combine only
      with `names_as_string`. -/
  cakeDisplayWord : Array String := #[]
  /-- The reviewed HOL `str_tree_to_strs`/`display_to_str_tree` string rendering:
      the `mlstring` separator and string-tree payloads are rendered with Lean
      `String` through the reviewed display layer. The module must contain a
      checked witness `holStrTreeWitness_<declaration>` proving a
      `DisplayStrTreeRanged` (or `DisplayPrettyRanged`) result. This is a
      representation statement only: it authorizes no other change to the
      declaration's hypotheses, result or carriers, and it is mutually
      exclusive with the other representation qualifiers. -/
  strTreeAsStrings : Bool := false
  /-- Structure fields whose HOL `|->` finite-map carrier is represented by the
      reviewed canonical translation `HolFiniteMapExact`. Each named field must
      be a field of a same-module structure whose declared type uses
      `HolFiniteMapExact` (a raw `α → Option β` map is ineligible), and the
      module must contain the checked canonical witness
      `holFmapAsFiniteSupportWitness`. This is a representation statement only;
      it does not authorize changed hypotheses, results, `BEq` side conditions,
      or word-model differences. -/
  fmapAsFiniteSupport : Array String := #[]
  /-- A type abbreviation for a HOL function type whose argument and result
      contain canonical `HolFiniteMapExact` carriers at the named product
      positions (`argument_N` / `result_N`, one-based). The checker verifies
      the complete function/product shape, both selected carriers, and that no
      other finite-map carrier occurs in the alias. This records the pointwise
      canonical finite-map translation under the function space; source review
      must still compare the surrounding HOL function domain/codomain and all
      other type components. -/
  fmapAsFiniteSupportFunction : Array String := #[]
  /-- Canonical finite maps nested in narrowly reviewed tuple carriers. The
      checker restricts this to the value-invariant context or the shared
      unification relation domain and their checked roundtrip witnesses. -/
  fmapAsFiniteSupportTuple : Array String := #[]
  /-- A HOL function whose named argument and result product slots are both
      canonical `HolFiniteMapExact` carriers with possibly distinct map types.
      This qualifier requires a same-module
      `holFmapAsFiniteSupportHeterogeneousFunctionWitness_<decl>` theorem. The
      witness must compare the `Option.map` result projection with an
      independent raw lookup using the canonical input map's `.lookup`, over
      exactly the target operation's explicit inputs. It does not imply the
      input and result maps share a key/value type. -/
  fmapAsFiniteSupportHeterogeneousFunction : Array String := #[]
  /-- Combined map-input and tuple-result representation metadata. -/
  fmapAsFiniteSupportParameterTupleResult : Array String := #[]
  /-- Metadata for an observer of a qualified tuple-map producer. -/
  fmapAsFiniteSupportParameterTupleObservations : Array String := #[]
  /-- Independently quantified finite maps in reviewed theorem conjuncts. -/
  fmapAsFiniteSupportConjunctUniversals : Array String := #[]
  /-- Standalone declarations (definitions or theorems) whose own input or
      result carrier is the reviewed canonical `HolFiniteMapExact` translation,
      rather than a structure field. Distinct from `fmapAsFiniteSupport`, which
      names fields of an owning carrier structure. The module must contain a
      checked canonical witness of lookup-level correspondence to the HOL
      finite-map operation/result. This is a representation statement only; it
      does not authorize changed hypotheses, results, or word-model differences. -/
  fmapAsFiniteSupportResult : Bool := false
  /-- Named standalone input binders represented by HolFiniteMapExact. Each
      parameter must be explicitly bound at that carrier and have a same-module
      `holFmapAsFiniteSupportParamWitness_<declaration>_<parameter>` roundtrip
      through its lookup function and finite-support proof. This qualifier is
      for consumed map inputs whose declaration result is not a map; it is
      distinct from the map-valued result qualifier. -/
  fmapAsFiniteSupportParameters : Array String := #[]
  /-- One explicit `HolFiniteMapExact` input binder plus one `HolFiniteMapExact`
      component of a bare product result. The array holds
      `[map_parameter, result_component]`. The input needs the same parameter
      codec witness as `fmap_as_finite_support_parameters`, and the returned
      component needs a same-module `holFmapAsFiniteSupportResultWitness_<decl>`
      lookup-level witness. This records only the canonical map representation
      of both carriers; it authorizes no changed quantifiers, hypotheses,
      conclusions, `BEq` side conditions, or word-model differences. -/
  fmapAsFiniteSupportParameterProductResult : Array String := #[]
  /-- One or more explicit `HolFiniteMapExact` input binders plus a state
      carrier result whose finite-map fields use the canonical translation. The
      array holds the explicit map-parameter binders. Each input needs the
      `holFmapAsFiniteSupportParamWitness_<decl>_<binder>` codec witness, and the
      module needs the canonical carrier roundtrip witness for the result
      carrier. This records only the canonical map representation; it authorizes
      no changed quantifiers, hypotheses, conclusions, `BEq` side conditions, or
      word-model differences. -/
  fmapAsFiniteSupportParameterState : Array String := #[]
  /-- The reviewed closure simulation's direct `code1` map parameter and the
      first map domain of its higher-order `rel` parameter. This narrow
      qualifier requires the dedicated source and elaborated audits. -/
  fmapAsFiniteSupportParameterPredicateDomain : Array String := #[]
  /-- Body-bound universal maps of the reviewed TMC hypothesis and call-block
      theorem. Each site requires its exact state and existential map binders. -/
  fmapAsFiniteSupportUniversals : Array String := #[]
  /-- Explicit imported map-result producers observed by this declaration's type.
      Every producer must already carry `fmap_as_finite_support_result`, return
      `HolFiniteMapExact`, have its checked same-module result witness, and have
      a reviewed result-qualifier manifest record. The observer manifest names
      exactly the same producers with a separate source-comparison note and
      `reviewed_fmap_as_finite_support_result_observations` status. This records
      only that existing canonical map translation; it permits no changed
      evaluator, carrier, quantifiers, premises or conclusions. Other
      representation qualifiers cannot be combined with this narrow qualifier.
      The syntactic checker does not prove cross-language equivalence; source
      review must compare the complete observer, not infer it from the producer. -/
  fmapAsFiniteSupportResultObservations : Array String := #[]
  /-- A single reviewed representation for named finite-map parameters and
      imported map-result producers observed in the same declaration type. -/
  fmapAsFiniteSupportParameterObservations : Bool := false
  /-- Existentially bound standalone finite maps represented by
      HolFiniteMapExact. Each named binder must be an explicit existential at
      that carrier and have a same-module
      `holFmapAsFiniteSupportExistentialWitness_<declaration>_<binder>` lookup
      and finite-support roundtrip. This records only the map representation;
      it does not change the existential's scope or role. -/
  fmapAsFiniteSupportExistentials : Array String := #[]
  /-- Multi-carrier finite-map relation entries, each written `Carrier.field`
      or, for a standalone map parameter with no owning carrier, a bare
      parameter name. Used when a relation spans more than one carrier
      structure (for example a PanSem state and a CrepSem state), which the
      single-owner `fmapAsFiniteSupport` qualifier cannot express. Every named
      carrier must be a structure declared in the same module or reachable
      through its imports, the field must use `HolFiniteMapExact`, the tagged
      declaration must name every carrier it relates, and the module must
      contain a checked carrier-specific witness
      `holFmapAsFiniteSupportRelationWitness_<carrier>` stating a real
      `toX`/`ofX` roundtrip with its broad counterpart. A bare parameter entry
      requires the tagged declaration to bind that name at a
      `HolFiniteMapExact` type and needs no carrier witness. This does not
      relax the single-owner gate. -/
  fmapAsFiniteSupportRelation : Array (String × String) := #[]
  /-- Theorem-level finite-map equalities: the tagged declaration's conclusion
      is a conjunction of `HolFiniteMapExact` equalities, each corresponding to a
      HOL finite-map equality. The module must contain, for every conjunct, a
      checked lookup-level witness
      `holFmapAsFiniteSupportEqualityWitness_<decl>_<index>`; the witnesses must
      not mention the tagged theorem, so an ignored-proof/threaded-argument
      witness is rejected. This is a representation statement only; it does not
      authorize changed hypotheses, conclusions, side conditions, or word-model
      differences. -/
  fmapAsFiniteSupportEqualities : Bool := false
  /-- A single theorem-level finite-map equality: the tagged declaration's
      conclusion is exactly one whole `HolFiniteMapExact` equality (not a
      conjunction and not an iff). The module must contain a checked,
      unconditional lookup-level witness
      `holFmapAsFiniteSupportEqualityWitness_<decl>` whose two sides are exactly
      the tagged conclusion's two sides at one universally bound key; the
      witness must not mention the tagged theorem. This is a representation
      statement only; it does not authorize changed hypotheses, conclusions,
      side conditions, or word-model differences. -/
  fmapAsFiniteSupportEquality : Bool := false
  /-- The constant empty finite-map carrier: HOL's `FEMPTY` (a bare constant
      empty `|->` map) is rendered by the reviewed constant
      `HolFiniteMapExact.empty` in the tagged declaration's own signature. The
      qualifier covers only that constant occurrence: no `HolFiniteMapExact`
      binder may appear in the signature (those need
      `fmap_as_finite_support_parameters`), and it cannot combine with any
      other representation qualifier. A same-module checked witness
      `holFmapAsFiniteSupportEmptyWitness_<decl>` must state the unconditional
      lookup-level correspondence of the canonical empty carrier to the raw
      constant-`none` map. This is a representation statement only; it
      authorizes no changed quantifiers, hypotheses, conclusions, side
      conditions, or word-model differences. -/
  fmapAsFiniteSupportEmpty : Bool := false
  /-- The candidate standard translation of HOL's type-indexed `'a word` (with
      dimension `dimindex (:α)`) to Lean's positive-width `BitVec width` and of
      HOL's `'ffi ffi_state` to a universe-0 Lean host type. A declaration
      carrying this qualifier must still name `BitVec`, must retain `[NeZero
      width]` as the discharge of HOL's `dimindex (:α) ≥ 1`, must not restate
      word-dimension positivity as an extra hypothesis, and (when it mentions
      the FFI carrier `HolFfiState`) must bind the host type at a `Type`
      universe without a universe-level variable. The qualifier records a
      conventional data-structure translation only; it authorizes no change to
      quantifiers, hypotheses, side conditions, or conclusions, and no
      cross-assistant agreement theorem is required. -/
  wordsAsTypeIndexedBitvec : Bool := false
  /-- Word-free type-dimension translation: HOL `dimindex (:'a)` is named by
      an explicit Nat width parameter when the declaration uses the dimension
      only as a Nat value, without carrying a word. The checker requires the
      named binder to be Nat and retain its own `[NeZero width]` discharge;
      source review compares how the dimension is used in both bodies. -/
  wordDimensionAsWidth : Option String := none
  /-- Two independent word-free HOL type dimensions, retained as two distinct
      explicit Nat binders with separate NeZero instances. This records only
      numeric dimindex/dimword translation, not word or real approximation. -/
  wordDimensionsAsWidths : Array String := #[]
  /-- Canonical finite-set enumeration rendering: the HOL declaration uses
      `SET_TO_LIST` (whose order is unspecified, since HOL builds it by
      repeated `CHOICE`), and the Lean counterpart uses the reviewed canonical
      `setToList` (`Flapjack/Misc/SetToList.lean`, the `Finset.toList` order).
      The qualifier records that order-independence is claimed only up to the
      observed domain: every observed use consumes the enumeration through
      order-insensitive sparse-tree insertion, and the sets involved are
      finite (HOL's `SET_TO_LIST` diverges on infinite sets, where the Lean
      rendering returns the empty list). It authorizes no other statement,
      hypothesis, carrier or evaluator difference. -/
  setAsListCanonical : Bool := false
  /-- The tagged definition equals HOL's for well-formed substitutions only.
      HOL constrains the triangular-substitution walker, normalizer and unifier
      (`vwalk`, `walkstar`, `unify`, and the inference `t_*` forms built on them)
      only under `wfs`; elsewhere the Lean rendering makes a choice. This records
      that domain limit, not a representation. It is for definitions, never
      theorems, and authorizes no change to a clause, hypothesis or result.
      `check_hol_ref_export.py` requires it on every tagged definition whose
      elaborated closure reaches those renderings, except reviewed definitions
      that are equal to HOL's on every input. -/
  equalOnWfsSubstitutions : Bool := false
  /-- Reviewed binary64 real-rendering translation: HOL `real` values inside
      the HOL standard-library IEEE rounding specification (`binary_ieee`,
      `machine_ieee`) are represented by Lean `Rat` when the real is rational
      and by the rational cut of `sqrt r` for `fp64_sqrt`
      (`Flapjack/Misc/BinaryIeee*.lean`, `docs/SOUNDNESS.md` item 8).  It
      records only that representation; it authorizes no change to the HOL
      declaration's clauses, hypotheses or conclusions, and the agreement
      with HOL's real-number specification remains the documented external
      assumption. -/
  realsAsRationalCuts : Bool := false
  /-- The reviewed recursive-closure list relation is factored through the
      named mutually inductive auxiliary relation. This records only that
      factoring; constructor and witness checks do not prove HOL correspondence. -/
  nestedListRelAsMutual : Array String := #[]
  /-- Type binders whose single `Nonempty`/`Inhabited` instance exists only to
      render a HOL total function's unspecified value on bad input (HOL `EL`,
      `HD`, `THE`, `LAST`, `ALOOKUP`, `LINV`, `ARB`). Every listed name must be
      a type binder of the declaration with exactly one such instance, every
      `Nonempty`/`Inhabited` instance in the signature must be listed, and the
      declaration's own source must use at least one reviewed rendering
      (`holEl`, `holHd`, `holLast`, `holThe`, `holAlookup`, `holLinv`,
      `arbitrary`). The qualifier records only that rendering; it authorises no
      other instance, hypothesis, or statement change, and source review must
      confirm the instance is used only through those renderings. -/
  totalFunctionInhabitants : Array String := #[]
  /-- Independent HOL type variables used only as unused existential witness
      types. This is restricted to the reviewed garbage-collection theorem. -/
  holExistentialInhabitants : Array String := #[]
  gcLemmaExistentialInhabitants : Array String := #[]
  /-- Independent inhabited witness type of HOL `new_ref_thm`. -/
  newRefExistentialInhabitants : Array String := #[]
  /-- Independent inhabited witness type of the Word64 allocation evaluators. -/
  writeWord64ExistentialInhabitants : Array String := #[]
  /-- Independent inhabited witness types at the reviewed unused-existential sites. -/
  holUnusedExistentialInhabitants : Array String := #[]
  /-- Type binders whose single `Nonempty`/`Inhabited` instance exists only to
      render HOL's choice operator `@` as `Classical.epsilon`. HOL types are
      always inhabited, so the rendering needs the instance explicitly where
      HOL's statement has no such hypothesis. Every listed name must be a type
      binder with exactly one such instance, every instance in the signature
      must be listed, and the declaration's own source must use
      `Classical.epsilon`. The qualifier records only that rendering; it
      authorises no other instance, hypothesis, or statement change, and source
      review must confirm the instance is used only through that rendering. -/
  holChoiceInhabitants : Array String := #[]
  /-- A HOL definition that copies named `|->` fields between two reviewed
      carriers (`from`, `to`) that both declare them, e.g. the state-valued
      `ext_def`/`bst_def` conversions and `bvl_to_bvi_def`.  The array holds
      `[from, to, field, ...]`.  It records only that translation: no change to
      quantifiers, hypotheses, conclusions, `BEq` conditions or word models. -/
  fmapAsFiniteSupportCrossCarrier : Array String := #[]
  deriving Inhabited, Repr, BEq

open Lean Meta

declare_syntax_cat holQualifier
syntax "(" "list_as_array" ":=" "[" ident,+ "]" ")" : holQualifier
syntax "(" "names_as_string" ":=" "[" ident,* "]" ")" : holQualifier
syntax "(" "names_as_string_boundary" ":=" "[" ident,* "]" ")" : holQualifier
syntax "(" "cake_display_word" ":=" "[" ident,+ "]" ")" : holQualifier
syntax "(" "fmap_as_finite_support" ":=" "[" ident,+ "]" ")" : holQualifier
syntax "(" "fmap_as_finite_support_function" ":=" "[" ident,+ "]" ")" : holQualifier
syntax "(" "fmap_as_finite_support_tuple" ":=" "[" ident,+ "]" ")" : holQualifier
syntax "(" "fmap_as_finite_support_heterogeneous_function" ":=" "[" ident,+ "]" ")" : holQualifier
syntax "(" "fmap_as_finite_support_parameter_tuple_result" ":="
  "(" "map_parameter" ":=" ident ")"
  "(" "result_component" ":=" ident ")" ")" : holQualifier
syntax "(" "fmap_as_finite_support_parameter_tuple_observations" ":="
  "(" "map_parameters" ":=" "[" ident,+ "]" ")"
  "(" "map_producer" ":=" ident ")"
  "(" "result_component" ":=" ident ")" ")" : holQualifier
syntax "(" "fmap_as_finite_support_conjunct_universals" ":=" "[" ident,+ "]" ")" : holQualifier
syntax "(" "fmap_as_finite_support_result" ")" : holQualifier
syntax "(" "fmap_as_finite_support_parameters" ":=" "[" ident,+ "]" ")" : holQualifier
syntax "(" "fmap_as_finite_support_parameter_product_result" ":="
  "(" "map_parameter" ":=" ident ")"
  "(" "result_component" ":=" ident ")" ")" : holQualifier
syntax "(" "fmap_as_finite_support_parameter_state" ":=" "[" ident,+ "]" ")" : holQualifier
syntax "(" "fmap_as_finite_support_parameter_predicate_domain" ":=" "[" ident,+ "]" ")" : holQualifier
syntax "(" "fmap_as_finite_support_universals" ":=" "[" ident,+ "]" ")" : holQualifier
syntax "(" "fmap_as_finite_support_result_observations" ":=" "[" ident,+ "]" ")" : holQualifier
syntax "(" "fmap_as_finite_support_parameter_observations" ":="
  "(" "map_parameters" ":=" "[" ident,+ "]" ")"
  "(" "map_producers" ":=" "[" ident,+ "]" ")" ")" : holQualifier
syntax "(" "fmap_as_finite_support_existentials" ":=" "[" ident,+ "]" ")" : holQualifier
syntax "(" "fmap_as_finite_support_relation" ":=" "[" ident,* "]" ")" : holQualifier
syntax "(" "fmap_as_finite_support_equalities" ")" : holQualifier
syntax "(" "fmap_as_finite_support_equality" ")" : holQualifier
syntax "(" "fmap_as_finite_support_empty" ")" : holQualifier
syntax "(" "words_as_type_indexed_bitvec" ")" : holQualifier
syntax "(" "set_as_list_canonical" ")" : holQualifier
syntax "(" "equal_on_wfs_substitutions" ")" : holQualifier
syntax "(" "str_tree_as_strings" ")" : holQualifier
syntax "(" "word_dimension_as_width" ":=" ident ")" : holQualifier
syntax "(" "word_dimensions_as_widths" ":=" "[" ident,* "]" ")" : holQualifier
syntax "(" "reals_as_rational_cuts" ")" : holQualifier
syntax "(" "nested_list_rel_as_mutual" ":=" "[" ident,+ "]" ")" : holQualifier
syntax "(" "total_function_inhabitants" ":=" "[" ident,+ "]" ")" : holQualifier
syntax "(" "hol_existential_inhabitants" ":=" "[" ident,+ "]" ")" : holQualifier
syntax "(" "gc_lemma_existential_inhabitants" ":=" "[" ident,+ "]" ")" : holQualifier
syntax "(" "new_ref_existential_inhabitants" ":=" "[" ident,+ "]" ")" : holQualifier
syntax "(" "write_word64_existential_inhabitants" ":=" "[" ident,+ "]" ")" : holQualifier
syntax "(" "hol_unused_existential_inhabitants" ":=" "[" ident,+ "]" ")" : holQualifier
syntax "(" "hol_choice_inhabitants" ":=" "[" ident,+ "]" ")" : holQualifier
syntax "(" "fmap_as_finite_support_cross_carrier" ":="
  "(" ident ":=" ident ")" "(" ident ":=" ident ")"
  "(" ident ":=" "[" ident,* "]" ")" ")" : holQualifier
syntax (name := hol) "hol " str str (num)? holQualifier* : attr

/-- Drop Lean's identifier-escape guillemets from a printed name, so that an
ambiguous leaf name written as `«BvlSem.State»` is stored as `BvlSem.State`. -/
private def stripGuillemets (s : String) : String :=
  String.ofList (s.toList.filter (fun c => c != '«' && c != '»'))

private def checkedHolRef (path name : String) (line? : Option Nat := none)
    (listAsArray namesAsString namesAsStringBoundary cakeDisplayWord
      fmapAsFiniteSupport : Array String := #[])
    (fmapAsFiniteSupportResult : Bool := false)
    (fmapAsFiniteSupportFunction : Array String := #[])
    (fmapAsFiniteSupportHeterogeneousFunction : Array String := #[])
    (fmapAsFiniteSupportParameters : Array String := #[])
    (fmapAsFiniteSupportExistentials : Array String := #[])
    (fmapAsFiniteSupportRelation : Array (String × String) := #[])
    (fmapAsFiniteSupportEqualities : Bool := false)
    (fmapAsFiniteSupportEquality : Bool := false)
    (wordsAsTypeIndexedBitvec : Bool := false)
    (wordDimensionAsWidth : Option String := none)
    (realsAsRationalCuts : Bool := false)
    (fmapAsFiniteSupportResultObservations : Array String := #[])
    (wordDimensionsAsWidths : Array String := #[])
    (fmapAsFiniteSupportTuple : Array String := #[])
    (nestedListRelAsMutual : Array String := #[])
    (fmapAsFiniteSupportParameterObservations : Bool := false)
    (fmapAsFiniteSupportParameterPredicateDomain : Array String := #[])
    (fmapAsFiniteSupportUniversals : Array String := #[])
    (totalFunctionInhabitants : Array String := #[])
    (holChoiceInhabitants : Array String := #[])
    (fmapAsFiniteSupportCrossCarrier : Array String := #[])
    (fmapAsFiniteSupportEmpty : Bool := false)
    (setAsListCanonical : Bool := false)
    (strTreeAsStrings : Bool := false)
    (fmapAsFiniteSupportParameterProductResult : Array String := #[])
    (fmapAsFiniteSupportParameterState : Array String := #[]) : CoreM HolRef := do
  unless (path.startsWith "cakeml/" && path.endsWith ".sml" ||
      -- Pinned upstream HOL submodule; `scripts/check-hol-refs.py` verifies the
      -- gitlink, checkout commit and blob of every cited `HOL/...` file.
      path.startsWith "HOL/" && path.endsWith ".sml" ||
      path == "hol4/src/finite_maps/sptreeScript.sml" ||
      path == "hol4/src/coretypes/optionScript.sml" ||
      path == "hol4/src/coalgebras/llistScript.sml" ||
      path == "hol4/src/n-bit/fcpScript.sml" ||
      path == "hol4/examples/pl-semantics/lprefix_lub/lprefix_lubScript.sml") &&
      (path.splitOn "/").all (fun part => part != "" && part != "." && part != "..") do
    throwError "@[hol]: path must be a safe `cakeml/...Script.sml` or `HOL/...Script.sml` file or a pinned HOL4 snapshot, got {path}"
  if name.isEmpty || name.any Char.isWhitespace then
    throwError "@[hol]: declaration name must be a single HOL identifier, got {repr name}"
  if listAsArray.toList.eraseDups.length != listAsArray.size then
    throwError "@[hol]: list_as_array fields must be distinct"
  if namesAsString.toList.eraseDups.length != namesAsString.size then
    throwError "@[hol]: names_as_string identifiers must be distinct"
  if namesAsStringBoundary.toList.eraseDups.length != namesAsStringBoundary.size then
    throwError "@[hol]: names_as_string_boundary identifiers must be distinct"
  unless namesAsStringBoundary.all namesAsString.contains do
    throwError "@[hol]: names_as_string_boundary identifiers must also appear in names_as_string"
  if cakeDisplayWord.toList.eraseDups.length != cakeDisplayWord.size then
    throwError "@[hol]: cake_display_word binders must be distinct"
  if !cakeDisplayWord.isEmpty &&
      (!listAsArray.isEmpty ||
       !fmapAsFiniteSupport.isEmpty || fmapAsFiniteSupportResult ||
       !fmapAsFiniteSupportFunction.isEmpty || !fmapAsFiniteSupportTuple.isEmpty ||
       !fmapAsFiniteSupportHeterogeneousFunction.isEmpty ||
       !fmapAsFiniteSupportParameters.isEmpty ||
       !fmapAsFiniteSupportExistentials.isEmpty ||
       !fmapAsFiniteSupportRelation.isEmpty || fmapAsFiniteSupportEqualities ||
       fmapAsFiniteSupportEquality || fmapAsFiniteSupportEmpty ||
       !fmapAsFiniteSupportResultObservations.isEmpty ||
       fmapAsFiniteSupportParameterObservations ||
       !fmapAsFiniteSupportParameterPredicateDomain.isEmpty ||
       !fmapAsFiniteSupportUniversals.isEmpty || wordsAsTypeIndexedBitvec ||
       wordDimensionAsWidth.isSome || !wordDimensionsAsWidths.isEmpty ||
       realsAsRationalCuts || !nestedListRelAsMutual.isEmpty ||
       !totalFunctionInhabitants.isEmpty || !holChoiceInhabitants.isEmpty ||
       !fmapAsFiniteSupportCrossCarrier.isEmpty || setAsListCanonical) then
    throwError "@[hol]: cake_display_word may combine only with names_as_string"
  if strTreeAsStrings &&
      (!listAsArray.isEmpty || !namesAsString.isEmpty ||
       !namesAsStringBoundary.isEmpty || !cakeDisplayWord.isEmpty ||
       !fmapAsFiniteSupport.isEmpty || fmapAsFiniteSupportResult ||
       !fmapAsFiniteSupportFunction.isEmpty || !fmapAsFiniteSupportTuple.isEmpty ||
       !fmapAsFiniteSupportHeterogeneousFunction.isEmpty ||
       !fmapAsFiniteSupportParameters.isEmpty ||
       !fmapAsFiniteSupportExistentials.isEmpty ||
       !fmapAsFiniteSupportRelation.isEmpty || fmapAsFiniteSupportEqualities ||
       fmapAsFiniteSupportEquality || fmapAsFiniteSupportEmpty ||
       !fmapAsFiniteSupportResultObservations.isEmpty ||
       fmapAsFiniteSupportParameterObservations ||
       !fmapAsFiniteSupportParameterPredicateDomain.isEmpty ||
       !fmapAsFiniteSupportUniversals.isEmpty || wordsAsTypeIndexedBitvec ||
       wordDimensionAsWidth.isSome || !wordDimensionsAsWidths.isEmpty ||
       realsAsRationalCuts || !nestedListRelAsMutual.isEmpty ||
       !totalFunctionInhabitants.isEmpty || !holChoiceInhabitants.isEmpty ||
       !fmapAsFiniteSupportCrossCarrier.isEmpty || setAsListCanonical) then
    throwError ("@[hol]: str_tree_as_strings is mutually exclusive with other " ++
      "representation qualifiers")
  if fmapAsFiniteSupport.toList.eraseDups.length != fmapAsFiniteSupport.size then
    throwError "@[hol]: fmap_as_finite_support fields must be distinct"
  if fmapAsFiniteSupportFunction.toList.eraseDups.length != fmapAsFiniteSupportFunction.size then
    throwError "@[hol]: fmap_as_finite_support_function positions must be distinct"
  if fmapAsFiniteSupportHeterogeneousFunction.toList.eraseDups.length !=
      fmapAsFiniteSupportHeterogeneousFunction.size then
    throwError "@[hol]: fmap_as_finite_support_heterogeneous_function positions must be distinct"
  if fmapAsFiniteSupportParameters.toList.eraseDups.length != fmapAsFiniteSupportParameters.size then
    throwError "@[hol]: fmap_as_finite_support_parameters binders must be distinct"
  if !fmapAsFiniteSupportParameterProductResult.isEmpty then
    let parts := (fmapAsFiniteSupportParameterProductResult.getD 1 "").splitOn "_"
    unless fmapAsFiniteSupportParameterProductResult.size == 2 && parts.length == 2 &&
        parts.head! == "component" && !(parts.getLast!).isEmpty &&
        (parts.getLast!).all Char.isDigit &&
        !(fmapAsFiniteSupportParameterProductResult[0]!).isEmpty do
      throwError "@[hol]: fmap_as_finite_support_parameter_product_result requires \
        (map_parameter := <binder>) (result_component := component_N)"
    if !listAsArray.isEmpty || !namesAsString.isEmpty || !namesAsStringBoundary.isEmpty ||
        !cakeDisplayWord.isEmpty || !fmapAsFiniteSupport.isEmpty || fmapAsFiniteSupportResult ||
        !fmapAsFiniteSupportFunction.isEmpty || !fmapAsFiniteSupportTuple.isEmpty ||
        !fmapAsFiniteSupportHeterogeneousFunction.isEmpty ||
        !fmapAsFiniteSupportParameters.isEmpty || !fmapAsFiniteSupportExistentials.isEmpty ||
        !fmapAsFiniteSupportRelation.isEmpty || fmapAsFiniteSupportEqualities ||
        fmapAsFiniteSupportEquality || fmapAsFiniteSupportEmpty ||
        !fmapAsFiniteSupportResultObservations.isEmpty ||
        fmapAsFiniteSupportParameterObservations ||
        !fmapAsFiniteSupportParameterPredicateDomain.isEmpty ||
        !fmapAsFiniteSupportUniversals.isEmpty || wordsAsTypeIndexedBitvec ||
        wordDimensionAsWidth.isSome || !wordDimensionsAsWidths.isEmpty ||
        realsAsRationalCuts || !nestedListRelAsMutual.isEmpty || setAsListCanonical ||
        strTreeAsStrings then
      throwError "@[hol]: fmap_as_finite_support_parameter_product_result is mutually \
        exclusive with other representation qualifiers"
  if !fmapAsFiniteSupportParameterState.isEmpty then
    if fmapAsFiniteSupportParameterState.toList.eraseDups.length !=
        fmapAsFiniteSupportParameterState.size ||
        fmapAsFiniteSupportParameterState.any (fun name => name.isEmpty) then
      throwError "@[hol]: fmap_as_finite_support_parameter_state binders must be distinct"
    if !listAsArray.isEmpty || !namesAsString.isEmpty || !namesAsStringBoundary.isEmpty ||
        !cakeDisplayWord.isEmpty || !fmapAsFiniteSupport.isEmpty || fmapAsFiniteSupportResult ||
        !fmapAsFiniteSupportFunction.isEmpty || !fmapAsFiniteSupportTuple.isEmpty ||
        !fmapAsFiniteSupportHeterogeneousFunction.isEmpty ||
        !fmapAsFiniteSupportParameters.isEmpty ||
        !fmapAsFiniteSupportParameterProductResult.isEmpty ||
        !fmapAsFiniteSupportExistentials.isEmpty ||
        !fmapAsFiniteSupportRelation.isEmpty || fmapAsFiniteSupportEqualities ||
        fmapAsFiniteSupportEquality || fmapAsFiniteSupportEmpty ||
        !fmapAsFiniteSupportResultObservations.isEmpty ||
        fmapAsFiniteSupportParameterObservations ||
        !fmapAsFiniteSupportParameterPredicateDomain.isEmpty ||
        !fmapAsFiniteSupportUniversals.isEmpty || wordsAsTypeIndexedBitvec ||
        wordDimensionAsWidth.isSome || !wordDimensionsAsWidths.isEmpty ||
        realsAsRationalCuts || !nestedListRelAsMutual.isEmpty || setAsListCanonical ||
        strTreeAsStrings then
      throwError "@[hol]: fmap_as_finite_support_parameter_state is mutually \
        exclusive with other representation qualifiers"
  if fmapAsFiniteSupportExistentials.toList.eraseDups.length != fmapAsFiniteSupportExistentials.size then
    throwError "@[hol]: fmap_as_finite_support_existentials binders must be distinct"
  if fmapAsFiniteSupportRelation.toList.eraseDups.length != fmapAsFiniteSupportRelation.size then
    throwError "@[hol]: fmap_as_finite_support_relation entries must be distinct"
  if !fmapAsFiniteSupportUniversals.isEmpty then
    let hypothesis := name == "hypothesis_def" && fmapAsFiniteSupportUniversals == #["f"] &&
      fmapAsFiniteSupportRelation == #[("BviState", "refs")] &&
      fmapAsFiniteSupportExistentials == #["nextMap", "wrapMap", "workMap"]
    let callBlock := name == "evaluate_cb" && fmapAsFiniteSupportUniversals == #["refs"] &&
      fmapAsFiniteSupportRelation == #[("BviState", "refs"), ("", "f")] &&
      fmapAsFiniteSupportExistentials == #["ordinaryMap", "wrapMap", "auxMap", "workMap"]
    unless path == "cakeml/compiler/backend/proofs/bvi_tmcProofScript.sml" &&
        line?.isNone && (hypothesis || callBlock) do
      throwError "@[hol]: universal maps require a reviewed TMC declaration and its exact map binders"
    if !listAsArray.isEmpty || !namesAsString.isEmpty || !namesAsStringBoundary.isEmpty ||
        !fmapAsFiniteSupport.isEmpty || fmapAsFiniteSupportResult ||
        !fmapAsFiniteSupportFunction.isEmpty || !fmapAsFiniteSupportTuple.isEmpty ||
        !fmapAsFiniteSupportHeterogeneousFunction.isEmpty || !fmapAsFiniteSupportParameters.isEmpty ||
        !fmapAsFiniteSupportParameterPredicateDomain.isEmpty || fmapAsFiniteSupportEqualities ||
        fmapAsFiniteSupportEquality || !fmapAsFiniteSupportResultObservations.isEmpty ||
        fmapAsFiniteSupportParameterObservations || wordsAsTypeIndexedBitvec ||
        wordDimensionAsWidth.isSome || !wordDimensionsAsWidths.isEmpty || realsAsRationalCuts ||
        !nestedListRelAsMutual.isEmpty then
      throwError "@[hol]: TMC universal maps cannot combine with other representation qualifiers"
  if !fmapAsFiniteSupportParameterPredicateDomain.isEmpty then
    unless fmapAsFiniteSupportParameterPredicateDomain == #["code1", "rel"] &&
        path == "cakeml/compiler/backend/proofs/clos_to_bvlProofScript.sml" &&
        (name == "eval_sim_def" || name == "IMP_semantics_eq") do
      throwError "@[hol]: predicate-domain maps are restricted to the reviewed simulation references and binders"
    if !listAsArray.isEmpty || !namesAsString.isEmpty || !namesAsStringBoundary.isEmpty ||
        !fmapAsFiniteSupport.isEmpty || fmapAsFiniteSupportResult ||
        !fmapAsFiniteSupportFunction.isEmpty || !fmapAsFiniteSupportTuple.isEmpty ||
        !fmapAsFiniteSupportHeterogeneousFunction.isEmpty || !fmapAsFiniteSupportParameters.isEmpty ||
        !fmapAsFiniteSupportExistentials.isEmpty || !fmapAsFiniteSupportRelation.isEmpty ||
        fmapAsFiniteSupportEqualities || fmapAsFiniteSupportEquality ||
        !fmapAsFiniteSupportResultObservations.isEmpty || fmapAsFiniteSupportParameterObservations ||
        wordsAsTypeIndexedBitvec || wordDimensionAsWidth.isSome || !wordDimensionsAsWidths.isEmpty ||
        realsAsRationalCuts || !nestedListRelAsMutual.isEmpty then
      throwError "@[hol]: predicate-domain maps cannot combine with other representation qualifiers"
  if !fmapAsFiniteSupportTuple.isEmpty then
    let valueContext := fmapAsFiniteSupportTuple == #["component_2", "component_3"] &&
      path == "cakeml/compiler/backend/proofs/data_to_word_memoryProofScript.sml" &&
      name == "v_inv_ck" && wordsAsTypeIndexedBitvec
    let unification := fmapAsFiniteSupportTuple == #["component_1"] &&
      path == "HOL/examples/algorithms/unification/triangular/first-order/unifDefScript.sml" &&
      name == "WF_uR" && !wordsAsTypeIndexedBitvec && line?.isNone
    unless valueContext || unification do
      throwError "@[hol]: fmap_as_finite_support_tuple requires the reviewed value context or unification relation"
    if !listAsArray.isEmpty || !namesAsString.isEmpty || !namesAsStringBoundary.isEmpty ||
        !fmapAsFiniteSupport.isEmpty || fmapAsFiniteSupportResult ||
        !fmapAsFiniteSupportFunction.isEmpty || !fmapAsFiniteSupportHeterogeneousFunction.isEmpty ||
        !fmapAsFiniteSupportParameters.isEmpty || !fmapAsFiniteSupportExistentials.isEmpty ||
        !fmapAsFiniteSupportRelation.isEmpty || fmapAsFiniteSupportEqualities ||
        fmapAsFiniteSupportEquality || !fmapAsFiniteSupportResultObservations.isEmpty ||
        fmapAsFiniteSupportParameterObservations || !fmapAsFiniteSupportParameterPredicateDomain.isEmpty ||
        !fmapAsFiniteSupportUniversals.isEmpty || !nestedListRelAsMutual.isEmpty ||
        wordDimensionAsWidth.isSome || !wordDimensionsAsWidths.isEmpty || realsAsRationalCuts then
      throwError "@[hol]: fmap_as_finite_support_tuple has incompatible representation qualifiers"
  if !wordDimensionsAsWidths.isEmpty then
    unless wordDimensionsAsWidths.size == 2 &&
        wordDimensionsAsWidths.toList.eraseDups.length == 2 do
      throwError "@[hol]: word_dimensions_as_widths requires exactly two distinct dimensions"
    if wordDimensionAsWidth.isSome || wordsAsTypeIndexedBitvec ||
        !listAsArray.isEmpty || !namesAsString.isEmpty || !namesAsStringBoundary.isEmpty ||
        !fmapAsFiniteSupport.isEmpty || fmapAsFiniteSupportResult ||
        !fmapAsFiniteSupportFunction.isEmpty || !fmapAsFiniteSupportHeterogeneousFunction.isEmpty ||
        !fmapAsFiniteSupportParameters.isEmpty || !fmapAsFiniteSupportExistentials.isEmpty ||
        !fmapAsFiniteSupportRelation.isEmpty || fmapAsFiniteSupportEqualities ||
        fmapAsFiniteSupportEquality || !fmapAsFiniteSupportResultObservations.isEmpty then
      throwError "@[hol]: word_dimensions_as_widths conflicts with other representation qualifiers except reals_as_rational_cuts"
  if wordDimensionAsWidth.isSome && wordsAsTypeIndexedBitvec then
    throwError "@[hol]: word_dimension_as_width is mutually exclusive with words_as_type_indexed_bitvec"
  if fmapAsFiniteSupportEquality &&
      (fmapAsFiniteSupport.size > 0 || fmapAsFiniteSupportResult ||
       fmapAsFiniteSupportFunction.size > 0 ||
       fmapAsFiniteSupportHeterogeneousFunction.size > 0 ||
       fmapAsFiniteSupportParameters.size > 0 ||
       fmapAsFiniteSupportExistentials.size > 0 ||
       fmapAsFiniteSupportRelation.size > 0 ||
       fmapAsFiniteSupportEqualities) then
    throwError "@[hol]: fmap_as_finite_support_equality is mutually exclusive with other finite-map qualifiers"
  if fmapAsFiniteSupportResultObservations.toList.eraseDups.length != fmapAsFiniteSupportResultObservations.size then
    throwError "@[hol]: fmap_as_finite_support_result_observations producers must be distinct"
  if fmapAsFiniteSupportParameterObservations &&
      (fmapAsFiniteSupportParameters.isEmpty || fmapAsFiniteSupportResultObservations.isEmpty) then
    throwError "@[hol]: parameter observations require parameters and producers"
  if fmapAsFiniteSupportParameterObservations then
    let chainAllowed := path == "cakeml/compiler/backend/proofs/clos_to_bvlProofScript.sml" &&
      (name == "chain_exps_semantics" || name == "chain_exps_semantics_call")
    let unionAllowed := path == "cakeml/compiler/backend/proofs/clos_callProofScript.sml" &&
      name == "FUNION_FEMPTY_FUPDATE_LIST" && fmapAsFiniteSupportParameters == #["code"] &&
      fmapAsFiniteSupportResultObservations == #["Flapjack.HolFiniteMapExact.union",
        "Flapjack.HolFiniteMapExact.holEmpty", "Flapjack.HolFiniteMapExact.holUpdateList"]
    let callAllowed := path == "cakeml/compiler/backend/proofs/clos_to_bvlProofScript.sml" &&
      name == "semantics_cond_call_compile_inc" && fmapAsFiniteSupportParameters == #["code"] &&
      fmapAsFiniteSupportResultObservations == #["Flapjack.HolFiniteMapExact.holEmpty",
        "Flapjack.HolFiniteMapExact.alistToFmap"]
    unless chainAllowed || unionAllowed || callAllowed do
      throwError "@[hol]: parameter observations are restricted to reviewed declarations and their map lists"
    unless fmapAsFiniteSupportResultObservations.all (fun p => p.startsWith "Flapjack.") do
      throwError "@[hol]: parameter observation producers must use fully qualified Flapjack names"
    if fmapAsFiniteSupportResultObservations.any (fun p =>
        fmapAsFiniteSupportParameters.contains ((p.splitOn ".").getLast!)) then
      throwError "@[hol]: parameter names must not shadow observed producers"
  if !fmapAsFiniteSupportResultObservations.isEmpty &&
      (!listAsArray.isEmpty || !namesAsString.isEmpty || wordsAsTypeIndexedBitvec ||
       wordDimensionAsWidth.isSome || realsAsRationalCuts || !fmapAsFiniteSupport.isEmpty || fmapAsFiniteSupportResult ||
       !fmapAsFiniteSupportFunction.isEmpty || !fmapAsFiniteSupportHeterogeneousFunction.isEmpty ||
       (!fmapAsFiniteSupportParameters.isEmpty && !fmapAsFiniteSupportParameterObservations) || !fmapAsFiniteSupportExistentials.isEmpty ||
       !fmapAsFiniteSupportRelation.isEmpty || fmapAsFiniteSupportEqualities || fmapAsFiniteSupportEquality) then
    throwError "@[hol]: fmap_as_finite_support_result_observations is mutually exclusive with other finite-map qualifiers"
  if !nestedListRelAsMutual.isEmpty then
    unless nestedListRelAsMutual == #["FunctionsRel"] do
      throwError "@[hol]: nested_list_rel_as_mutual is restricted to the reviewed closure relation"
    let annotateThunkMaps :=
      path == "cakeml/compiler/backend/proofs/clos_annotateProofScript.sml" &&
      name == "rel_update_thunk" &&
      fmapAsFiniteSupportRelation == #[("State", "refs"), ("State", "code"), ("", "sourceRefs")] &&
      fmapAsFiniteSupportExistentials == #["targetRefs"] && fmapAsFiniteSupport.isEmpty
    if !listAsArray.isEmpty || !namesAsString.isEmpty || !namesAsStringBoundary.isEmpty ||
        (!fmapAsFiniteSupport.isEmpty && fmapAsFiniteSupport != #["refs", "code"]) || fmapAsFiniteSupportResult ||
        !fmapAsFiniteSupportFunction.isEmpty || !fmapAsFiniteSupportTuple.isEmpty ||
        !fmapAsFiniteSupportHeterogeneousFunction.isEmpty || !fmapAsFiniteSupportParameters.isEmpty ||
        (!fmapAsFiniteSupportExistentials.isEmpty && !annotateThunkMaps) ||
        (!fmapAsFiniteSupportRelation.isEmpty && !annotateThunkMaps) ||
        fmapAsFiniteSupportEqualities || fmapAsFiniteSupportEquality ||
        !fmapAsFiniteSupportResultObservations.isEmpty || wordsAsTypeIndexedBitvec ||
        wordDimensionAsWidth.isSome || !wordDimensionsAsWidths.isEmpty || realsAsRationalCuts then
      throwError "@[hol]: nested_list_rel_as_mutual cannot combine with other qualifiers"
  if fmapAsFiniteSupportEmpty &&
      (!listAsArray.isEmpty || !namesAsString.isEmpty || !namesAsStringBoundary.isEmpty ||
       !fmapAsFiniteSupport.isEmpty || fmapAsFiniteSupportResult ||
       !fmapAsFiniteSupportFunction.isEmpty || !fmapAsFiniteSupportTuple.isEmpty ||
       !fmapAsFiniteSupportHeterogeneousFunction.isEmpty ||
       !fmapAsFiniteSupportParameters.isEmpty ||
       !fmapAsFiniteSupportExistentials.isEmpty || !fmapAsFiniteSupportRelation.isEmpty ||
       fmapAsFiniteSupportEqualities || fmapAsFiniteSupportEquality ||
       !fmapAsFiniteSupportResultObservations.isEmpty ||
       fmapAsFiniteSupportParameterObservations ||
       !fmapAsFiniteSupportParameterPredicateDomain.isEmpty ||
       !fmapAsFiniteSupportUniversals.isEmpty || !nestedListRelAsMutual.isEmpty ||
       wordsAsTypeIndexedBitvec || wordDimensionAsWidth.isSome ||
       !wordDimensionsAsWidths.isEmpty || realsAsRationalCuts ||
       !holChoiceInhabitants.isEmpty) then
    throwError "@[hol]: fmap_as_finite_support_empty is mutually exclusive with \
      other representation qualifiers"
  if totalFunctionInhabitants.toList.eraseDups.length != totalFunctionInhabitants.size then
    throwError "@[hol]: total_function_inhabitants binders must be distinct"
  if holChoiceInhabitants.toList.eraseDups.length != holChoiceInhabitants.size then
    throwError "@[hol]: hol_choice_inhabitants binders must be distinct"
  if !fmapAsFiniteSupportCrossCarrier.isEmpty &&
      (fmapAsFiniteSupportCrossCarrier.size < 3 ||
       fmapAsFiniteSupportCrossCarrier[0]! == fmapAsFiniteSupportCrossCarrier[1]!) then
    throwError "@[hol]: cross-carrier qualifier requires two distinct carriers and a field"
  pure {
    nestedListRelAsMutual := nestedListRelAsMutual,
    fmapAsFiniteSupportTuple := fmapAsFiniteSupportTuple,
    fmapAsFiniteSupportResultObservations := fmapAsFiniteSupportResultObservations,
    fmapAsFiniteSupportParameterObservations :=
      fmapAsFiniteSupportParameterObservations,
    fmapAsFiniteSupportParameterPredicateDomain :=
      fmapAsFiniteSupportParameterPredicateDomain,
    fmapAsFiniteSupportUniversals := fmapAsFiniteSupportUniversals,
    totalFunctionInhabitants := totalFunctionInhabitants,
    holChoiceInhabitants := holChoiceInhabitants,
    fmapAsFiniteSupportCrossCarrier := fmapAsFiniteSupportCrossCarrier,
    fmapAsFiniteSupportEmpty := fmapAsFiniteSupportEmpty,
    setAsListCanonical := setAsListCanonical,
    strTreeAsStrings := strTreeAsStrings,
    cakeDisplayWord := cakeDisplayWord,
    path, name, line?, listAsArray, namesAsString, namesAsStringBoundary,
    fmapAsFiniteSupport, fmapAsFiniteSupportResult, fmapAsFiniteSupportFunction,
    fmapAsFiniteSupportHeterogeneousFunction, fmapAsFiniteSupportParameters,
    fmapAsFiniteSupportParameterProductResult, fmapAsFiniteSupportParameterState,
    fmapAsFiniteSupportExistentials, fmapAsFiniteSupportRelation,
    fmapAsFiniteSupportEqualities, fmapAsFiniteSupportEquality,
    wordsAsTypeIndexedBitvec, wordDimensionAsWidth, wordDimensionsAsWidths,
    realsAsRationalCuts }

private def parseHolQualifier (stx : Syntax) : CoreM (String × Array String × Bool × Array (String × String)) := do
  match stx with
  | `(holQualifier| (list_as_array := [$fields:ident,*])) =>
      pure ("list_as_array", fields.getElems.map (fun field => field.getId.eraseMacroScopes.toString), false, #[])
  | `(holQualifier| (names_as_string := [$names:ident,*])) =>
      pure ("names_as_string", names.getElems.map (fun name => name.getId.eraseMacroScopes.toString), false, #[])
  | `(holQualifier| (names_as_string_boundary := [$names:ident,*])) =>
      pure ("names_as_string_boundary", names.getElems.map (fun name => name.getId.eraseMacroScopes.toString), false, #[])
  | `(holQualifier| (cake_display_word := [$binders:ident,*])) =>
      pure ("cake_display_word", binders.getElems.map
        (fun binder => binder.getId.eraseMacroScopes.toString), false, #[])
  | `(holQualifier| (fmap_as_finite_support := [$fields:ident,*])) =>
      pure ("fmap_as_finite_support", fields.getElems.map (fun field => field.getId.eraseMacroScopes.toString), false, #[])
  | `(holQualifier| (fmap_as_finite_support_function := [$positions:ident,*])) =>
      pure ("fmap_as_finite_support_function", positions.getElems.map (fun position => position.getId.eraseMacroScopes.toString), false, #[])
  | `(holQualifier| (fmap_as_finite_support_tuple := [$positions:ident,*])) =>
      pure ("fmap_as_finite_support_tuple", positions.getElems.map (fun position => position.getId.eraseMacroScopes.toString), false, #[])
  | `(holQualifier| (fmap_as_finite_support_heterogeneous_function := [$positions:ident,*])) =>
      pure ("fmap_as_finite_support_heterogeneous_function", positions.getElems.map (fun position => position.getId.eraseMacroScopes.toString), false, #[])
  | `(holQualifier| (fmap_as_finite_support_parameter_tuple_result :=
        (map_parameter := $parameter:ident) (result_component := $component:ident))) =>
      pure ("fmap_as_finite_support_parameter_tuple_result",
        #[parameter.getId.eraseMacroScopes.toString, component.getId.eraseMacroScopes.toString], false, #[])
  | `(holQualifier| (fmap_as_finite_support_parameter_tuple_observations :=
        (map_parameters := [$parameters:ident,*]) (map_producer := $producer:ident)
        (result_component := $component:ident))) =>
      pure ("fmap_as_finite_support_parameter_tuple_observations",
        parameters.getElems.map (fun parameter => parameter.getId.eraseMacroScopes.toString) ++
          #[producer.getId.eraseMacroScopes.toString, component.getId.eraseMacroScopes.toString], false, #[])
  | `(holQualifier| (fmap_as_finite_support_conjunct_universals := [$fields:ident,*])) =>
      pure ("fmap_as_finite_support_conjunct_universals",
        fields.getElems.map (fun field => field.getId.eraseMacroScopes.toString), false, #[])
  | `(holQualifier| (fmap_as_finite_support_result)) =>
      pure ("fmap_as_finite_support_result", #[], true, #[])
  | `(holQualifier| (fmap_as_finite_support_parameters := [$parameters:ident,*])) =>
      pure ("fmap_as_finite_support_parameters", parameters.getElems.map
        (fun parameter => parameter.getId.eraseMacroScopes.toString), false, #[])
  | `(holQualifier| (fmap_as_finite_support_parameter_product_result :=
        (map_parameter := $parameter:ident) (result_component := $component:ident))) =>
      pure ("fmap_as_finite_support_parameter_product_result",
        #[parameter.getId.eraseMacroScopes.toString,
          component.getId.eraseMacroScopes.toString], false, #[])
  | `(holQualifier| (fmap_as_finite_support_parameter_state := [$parameters:ident,*])) =>
      pure ("fmap_as_finite_support_parameter_state", parameters.getElems.map
        (fun parameter => parameter.getId.eraseMacroScopes.toString), false, #[])
  | `(holQualifier| (fmap_as_finite_support_parameter_predicate_domain := [$parameters:ident,*])) =>
      pure ("fmap_as_finite_support_parameter_predicate_domain", parameters.getElems.map
        (fun parameter => parameter.getId.eraseMacroScopes.toString), false, #[])
  | `(holQualifier| (fmap_as_finite_support_universals := [$binders:ident,*])) =>
      pure ("fmap_as_finite_support_universals", binders.getElems.map
        (fun binder => binder.getId.eraseMacroScopes.toString), false, #[])
  | `(holQualifier| (fmap_as_finite_support_result_observations := [$producers:ident,*])) =>
      pure ("fmap_as_finite_support_result_observations", producers.getElems.map
        (fun producer => producer.getId.eraseMacroScopes.toString), false, #[])
  | `(holQualifier| (fmap_as_finite_support_parameter_observations :=
        (map_parameters := [$parameters:ident,*]) (map_producers := [$producers:ident,*]))) =>
      pure ("fmap_as_finite_support_parameter_observations", parameters.getElems.map
        (fun parameter => parameter.getId.eraseMacroScopes.toString), false,
        producers.getElems.map (fun producer => (producer.getId.eraseMacroScopes.toString, "")))
  | `(holQualifier| (fmap_as_finite_support_existentials := [$binders:ident,*])) =>
      pure ("fmap_as_finite_support_existentials", binders.getElems.map
        (fun binder => binder.getId.eraseMacroScopes.toString), false, #[])
  | `(holQualifier| (fmap_as_finite_support_relation := [$entries:ident,*])) =>
      let pairs : Array (String × String) := entries.getElems.map fun entry =>
        let text := entry.getId.eraseMacroScopes.toString
        match text.splitOn "." with
        | [] => (text, "")
        | parts =>
            let field := parts.getLast!
            let carrier := ".".intercalate parts.dropLast
            (carrier, field)
      pure ("fmap_as_finite_support_relation", #[], false, pairs)
  | `(holQualifier| (fmap_as_finite_support_equalities)) =>
      pure ("fmap_as_finite_support_equalities", #[], true, #[])
  | `(holQualifier| (fmap_as_finite_support_equality)) =>
      pure ("fmap_as_finite_support_equality", #[], true, #[])
  | `(holQualifier| (fmap_as_finite_support_empty)) =>
      pure ("fmap_as_finite_support_empty", #[], true, #[])
  | `(holQualifier| (words_as_type_indexed_bitvec)) =>
      pure ("words_as_type_indexed_bitvec", #[], true, #[])
  | `(holQualifier| (set_as_list_canonical)) =>
      pure ("set_as_list_canonical", #[], true, #[])
  | `(holQualifier| (equal_on_wfs_substitutions)) =>
      pure ("equal_on_wfs_substitutions", #[], true, #[])
  | `(holQualifier| (str_tree_as_strings)) =>
      pure ("str_tree_as_strings", #[], true, #[])
  | `(holQualifier| (word_dimension_as_width := $width:ident)) =>
      pure ("word_dimension_as_width", #[width.getId.eraseMacroScopes.toString], false, #[])
  | `(holQualifier| (word_dimensions_as_widths := [$widths:ident,*])) =>
      pure ("word_dimensions_as_widths", widths.getElems.map
        (fun width => width.getId.eraseMacroScopes.toString), false, #[])
  | `(holQualifier| (reals_as_rational_cuts)) =>
      pure ("reals_as_rational_cuts", #[], true, #[])
  | `(holQualifier| (nested_list_rel_as_mutual := [$names:ident,*])) =>
      pure ("nested_list_rel_as_mutual", names.getElems.map (fun name => name.getId.eraseMacroScopes.toString), false, #[])
  | `(holQualifier| (total_function_inhabitants := [$binders:ident,*])) =>
      pure ("total_function_inhabitants", binders.getElems.map
        (fun binder => binder.getId.eraseMacroScopes.toString), false, #[])
  | `(holQualifier| (hol_existential_inhabitants := [$binders:ident,*])) =>
      pure ("hol_existential_inhabitants", binders.getElems.map
        (fun binder => binder.getId.eraseMacroScopes.toString), false, #[])
  | `(holQualifier| (gc_lemma_existential_inhabitants := [$binders:ident,*])) =>
      pure ("gc_lemma_existential_inhabitants", binders.getElems.map
        (fun binder => binder.getId.eraseMacroScopes.toString), false, #[])
  | `(holQualifier| (new_ref_existential_inhabitants := [$binders:ident,*])) =>
      pure ("new_ref_existential_inhabitants", binders.getElems.map
        (fun binder => binder.getId.eraseMacroScopes.toString), false, #[])
  | `(holQualifier| (write_word64_existential_inhabitants := [$binders:ident,*])) =>
      pure ("write_word64_existential_inhabitants", binders.getElems.map
        (fun binder => binder.getId.eraseMacroScopes.toString), false, #[])
  | `(holQualifier| (hol_unused_existential_inhabitants := [$binders:ident,*])) =>
      pure ("hol_unused_existential_inhabitants", binders.getElems.map
        (fun binder => binder.getId.eraseMacroScopes.toString), false, #[])
  | `(holQualifier| (hol_choice_inhabitants := [$binders:ident,*])) =>
      pure ("hol_choice_inhabitants", binders.getElems.map
        (fun binder => binder.getId.eraseMacroScopes.toString), false, #[])
  | `(holQualifier| (fmap_as_finite_support_cross_carrier :=
        ($k1:ident := $v1:ident) ($k2:ident := $v2:ident)
        ($k3:ident := [$fs:ident,*]))) =>
      if k1.getId.eraseMacroScopes.toString != "src" ||
          k2.getId.eraseMacroScopes.toString != "dst" ||
          k3.getId.eraseMacroScopes.toString != "fields" then
        throwError "@[hol]: cross-carrier qualifier requires src/dst/fields keys"
      pure ("fmap_as_finite_support_cross_carrier",
        #[stripGuillemets v1.getId.eraseMacroScopes.toString,
          stripGuillemets v2.getId.eraseMacroScopes.toString] ++
          fs.getElems.map (fun field => field.getId.eraseMacroScopes.toString), false, #[])
  | _ => throwError "@[hol]: malformed qualifier"

private def parseHolRefAttribute (stx : Syntax) : CoreM HolRef := do
  let parse path name line? qualifiers := do
    let mut listAsArray : Array String := #[]
    let mut namesAsString : Array String := #[]
    let mut namesAsStringBoundary : Array String := #[]
    let mut cakeDisplayWord : Array String := #[]
    let mut fmapAsFiniteSupport : Array String := #[]
    let mut fmapAsFiniteSupportFunction : Array String := #[]
    let mut fmapAsFiniteSupportTuple : Array String := #[]
    let mut fmapAsFiniteSupportHeterogeneousFunction : Array String := #[]
    let mut generaliseMapQualifier : Array String := #[]
    let mut seenGeneraliseMapQualifier := false
    let mut generaliseLengthQualifier : Array String := #[]
    let mut seenGeneraliseLengthQualifier := false
    let mut conjunctUniversals : Array String := #[]
    let mut seenConjunctUniversals := false
    let mut fmapAsFiniteSupportResult : Bool := false
    let mut fmapAsFiniteSupportParameters : Array String := #[]
    let mut parameterProductResult : Array String := #[]
    let mut seenParameterProductResult := false
    let mut parameterState : Array String := #[]
    let mut seenParameterState := false
    let mut predicateDomain : Array String := #[]
    let mut seenPredicateDomain := false
    let mut universalMaps : Array String := #[]
    let mut seenUniversalMaps := false
    let mut fmapAsFiniteSupportExistentials : Array String := #[]
    let mut fmapAsFiniteSupportRelation : Array (String × String) := #[]
    let mut fmapAsFiniteSupportEqualities : Bool := false
    let mut fmapAsFiniteSupportEquality : Bool := false
    let mut fmapAsFiniteSupportEmpty : Bool := false
    let mut wordsAsTypeIndexedBitvec : Bool := false
    let mut setAsListCanonical : Bool := false
    let mut equalOnWfsSubstitutions : Bool := false
    let mut strTreeAsStrings : Bool := false
    let mut wordDimensionAsWidth : Option String := none
    let mut wordDimensionsAsWidths : Array String := #[]
    let mut seenWordDimensionsAsWidths := false
    let mut fmapAsFiniteSupportResultObservations : Array String := #[]
    let mut parameterObservations := false
    let mut realsAsRationalCuts : Bool := false
    let mut nestedListRelAsMutual : Array String := #[]
    let mut totalFunctionInhabitants : Array String := #[]
    let mut holExistentialInhabitants : Array String := #[]
    let mut gcLemmaExistentialInhabitants : Array String := #[]
    let mut newRefExistentialInhabitants : Array String := #[]
    let mut writeWord64ExistentialInhabitants : Array String := #[]
    let mut holUnusedExistentialInhabitants : Array String := #[]
    let mut holChoiceInhabitants : Array String := #[]
    let mut crossCarrier : Array String := #[]
    for qualifier in qualifiers do
      let (kind, fields, isResult, pairs) ← parseHolQualifier qualifier
      if kind == "list_as_array" then listAsArray := listAsArray ++ fields
      else if kind == "names_as_string" then namesAsString := namesAsString ++ fields
      else if kind == "names_as_string_boundary" then namesAsStringBoundary := namesAsStringBoundary ++ fields
      else if kind == "cake_display_word" then cakeDisplayWord := cakeDisplayWord ++ fields
      else if kind == "fmap_as_finite_support_result" then fmapAsFiniteSupportResult := isResult
      else if kind == "fmap_as_finite_support_function" then fmapAsFiniteSupportFunction := fmapAsFiniteSupportFunction ++ fields
      else if kind == "fmap_as_finite_support_tuple" then fmapAsFiniteSupportTuple := fmapAsFiniteSupportTuple ++ fields
      else if kind == "fmap_as_finite_support_heterogeneous_function" then fmapAsFiniteSupportHeterogeneousFunction := fmapAsFiniteSupportHeterogeneousFunction ++ fields
      else if kind == "fmap_as_finite_support_parameter_tuple_result" then
        if seenGeneraliseMapQualifier then
          throwError "@[hol]: generalization map qualifier may appear only once"
        seenGeneraliseMapQualifier := true
        generaliseMapQualifier := fields
      else if kind == "fmap_as_finite_support_parameter_tuple_observations" then
        if seenGeneraliseLengthQualifier then
          throwError "@[hol]: generalization length qualifier may appear only once"
        seenGeneraliseLengthQualifier := true
        generaliseLengthQualifier := fields
      else if kind == "fmap_as_finite_support_conjunct_universals" then
        if seenConjunctUniversals then
          throwError "@[hol]: conjunct-universal qualifier may appear only once"
        seenConjunctUniversals := true
        conjunctUniversals := fields
      else if kind == "fmap_as_finite_support_parameters" then
        if parameterObservations then
          throwError "@[hol]: parameter observations cannot combine with map parameters"
        fmapAsFiniteSupportParameters := fmapAsFiniteSupportParameters ++ fields
      else if kind == "fmap_as_finite_support_parameter_product_result" then
        if seenParameterProductResult then
          throwError "@[hol]: parameter product-result qualifier may appear only once"
        seenParameterProductResult := true
        parameterProductResult := fields
      else if kind == "fmap_as_finite_support_parameter_state" then
        if seenParameterState then
          throwError "@[hol]: parameter state qualifier may appear only once"
        seenParameterState := true
        parameterState := fields
      else if kind == "fmap_as_finite_support_parameter_predicate_domain" then
        if seenPredicateDomain then
          throwError "@[hol]: predicate-domain qualifier may appear only once"
        seenPredicateDomain := true
        predicateDomain := fields
      else if kind == "fmap_as_finite_support_universals" then
        if seenUniversalMaps then
          throwError "@[hol]: universal map qualifier may appear only once"
        seenUniversalMaps := true
        universalMaps := fields
      else if kind == "fmap_as_finite_support_result_observations" then
        if parameterObservations then
          throwError "@[hol]: parameter observations cannot combine with map observations"
        fmapAsFiniteSupportResultObservations := fmapAsFiniteSupportResultObservations ++ fields
      else if kind == "fmap_as_finite_support_parameter_observations" then
        if parameterObservations || !fmapAsFiniteSupportParameters.isEmpty ||
            !fmapAsFiniteSupportResultObservations.isEmpty then
          throwError "@[hol]: parameter observations cannot combine with other map parameter or observation qualifiers"
        parameterObservations := true
        fmapAsFiniteSupportParameters := fields
        fmapAsFiniteSupportResultObservations := pairs.map Prod.fst
      else if kind == "fmap_as_finite_support_existentials" then fmapAsFiniteSupportExistentials := fmapAsFiniteSupportExistentials ++ fields
      else if kind == "fmap_as_finite_support_relation" then fmapAsFiniteSupportRelation := fmapAsFiniteSupportRelation ++ pairs
      else if kind == "fmap_as_finite_support_equalities" then fmapAsFiniteSupportEqualities := isResult
      else if kind == "fmap_as_finite_support_equality" then
        if fmapAsFiniteSupportEquality then
          throwError "@[hol]: fmap_as_finite_support_equality may appear only once"
        fmapAsFiniteSupportEquality := true
      else if kind == "fmap_as_finite_support_empty" then
        if fmapAsFiniteSupportEmpty then
          throwError "@[hol]: fmap_as_finite_support_empty may appear only once"
        fmapAsFiniteSupportEmpty := true
      else if kind == "words_as_type_indexed_bitvec" then wordsAsTypeIndexedBitvec := isResult
      else if kind == "set_as_list_canonical" then setAsListCanonical := isResult
      else if kind == "equal_on_wfs_substitutions" then
        if equalOnWfsSubstitutions then
          throwError "@[hol]: equal_on_wfs_substitutions may appear only once"
        equalOnWfsSubstitutions := true
      else if kind == "str_tree_as_strings" then strTreeAsStrings := isResult
      else if kind == "word_dimension_as_width" then
        if wordDimensionAsWidth.isSome then
          throwError "@[hol]: word_dimension_as_width may appear only once"
        wordDimensionAsWidth := fields[0]!
      else if kind == "word_dimensions_as_widths" then
        if seenWordDimensionsAsWidths then
          throwError "@[hol]: word_dimensions_as_widths may appear only once"
        seenWordDimensionsAsWidths := true
        unless fields.size == 2 && fields.toList.eraseDups.length == 2 do
          throwError "@[hol]: word_dimensions_as_widths requires exactly two distinct dimensions"
        wordDimensionsAsWidths := fields
      else if kind == "reals_as_rational_cuts" then
        if realsAsRationalCuts then
          throwError "@[hol]: reals_as_rational_cuts may appear only once"
        realsAsRationalCuts := true
      else if kind == "nested_list_rel_as_mutual" then
        nestedListRelAsMutual := nestedListRelAsMutual ++ fields
      else if kind == "total_function_inhabitants" then
        totalFunctionInhabitants := totalFunctionInhabitants ++ fields
      else if kind == "hol_existential_inhabitants" then
        if !holExistentialInhabitants.isEmpty then
          throwError "@[hol]: hol_existential_inhabitants may appear only once"
        holExistentialInhabitants := fields
      else if kind == "gc_lemma_existential_inhabitants" then
        if !gcLemmaExistentialInhabitants.isEmpty then
          throwError "@[hol]: gc_lemma_existential_inhabitants may appear only once"
        gcLemmaExistentialInhabitants := fields
      else if kind == "new_ref_existential_inhabitants" then
        if !newRefExistentialInhabitants.isEmpty then
          throwError "@[hol]: new_ref_existential_inhabitants may appear only once"
        newRefExistentialInhabitants := fields
      else if kind == "write_word64_existential_inhabitants" then
        if !writeWord64ExistentialInhabitants.isEmpty then
          throwError "@[hol]: write_word64_existential_inhabitants may appear only once"
        writeWord64ExistentialInhabitants := fields
      else if kind == "hol_unused_existential_inhabitants" then
        if !holUnusedExistentialInhabitants.isEmpty then
          throwError "@[hol]: hol_unused_existential_inhabitants may appear only once"
        holUnusedExistentialInhabitants := fields
      else if kind == "hol_choice_inhabitants" then
        if !holChoiceInhabitants.isEmpty then
          throwError "@[hol]: hol_choice_inhabitants may appear only once"
        holChoiceInhabitants := fields
      else if kind == "fmap_as_finite_support_cross_carrier" then
        if !crossCarrier.isEmpty then
          throwError "@[hol]: fmap_as_finite_support_cross_carrier may appear only once"
        crossCarrier := fields
      else fmapAsFiniteSupport := fmapAsFiniteSupport ++ fields
    if seenGeneraliseMapQualifier then
      unless qualifiers.size == 1 && generaliseMapQualifier == #["subst", "component_2"] &&
          path == "cakeml/compiler/inference/inferScript.sml" && name == "generalise_def" && line?.isNone do
        throwError "@[hol]: generalization map qualifier requires its unique HOL reference and exact fields, without other qualifiers"
    if seenGeneraliseLengthQualifier then
      unless qualifiers.size == 1 && generaliseLengthQualifier == #["subst", "out",
          "Flapjack.Compiler.Inference.Infer.Generalise.generaliseListMap", "component_2"] &&
          path == "cakeml/compiler/inference/inferPropsScript.sml" && name == "generalise_list_length" && line?.isNone do
        throwError "@[hol]: generalization length qualifier requires its unique HOL reference and exact fields, without other qualifiers"
    if seenConjunctUniversals then
      let submap := name == "infer_subst_submap" &&
        conjunctUniversals == #["type_s1", "type_s2", "list_s1", "list_s2"]
      let walkstar := name == "subst_infer_subst_swap" && conjunctUniversals == #["type_s", "list_s"]
      unless qualifiers.size == 1 && path == "cakeml/compiler/inference/inferPropsScript.sml" &&
          (submap || walkstar) && line?.isNone do
        throwError "@[hol]: conjunct-universal qualifier requires its reviewed HOL reference and ordered occurrences"
    if setAsListCanonical &&
        (!listAsArray.isEmpty || !namesAsString.isEmpty || !namesAsStringBoundary.isEmpty ||
         fmapAsFiniteSupportResult ||
         !fmapAsFiniteSupportHeterogeneousFunction.isEmpty ||
         !fmapAsFiniteSupportExistentials.isEmpty ||
         fmapAsFiniteSupportEqualities ||
         fmapAsFiniteSupportEquality || !fmapAsFiniteSupportResultObservations.isEmpty ||
         parameterObservations || wordDimensionAsWidth.isSome ||
         !wordDimensionsAsWidths.isEmpty || realsAsRationalCuts ||
         !nestedListRelAsMutual.isEmpty || fmapAsFiniteSupportEmpty) then
      throwError ("@[hol]: set_as_list_canonical cannot combine with other representation " ++
        "qualifiers except words_as_type_indexed_bitvec and the finite-map qualifiers " ++
        "fmap_as_finite_support, fmap_as_finite_support_parameters, " ++
        "fmap_as_finite_support_relation and fmap_as_finite_support_function")
    let ref ← checkedHolRef path name line? listAsArray namesAsString namesAsStringBoundary
      cakeDisplayWord fmapAsFiniteSupport fmapAsFiniteSupportResult fmapAsFiniteSupportFunction
      fmapAsFiniteSupportHeterogeneousFunction fmapAsFiniteSupportParameters
      fmapAsFiniteSupportExistentials fmapAsFiniteSupportRelation
      fmapAsFiniteSupportEqualities fmapAsFiniteSupportEquality
      wordsAsTypeIndexedBitvec wordDimensionAsWidth realsAsRationalCuts
      fmapAsFiniteSupportResultObservations wordDimensionsAsWidths
      fmapAsFiniteSupportTuple nestedListRelAsMutual parameterObservations
      predicateDomain universalMaps totalFunctionInhabitants holChoiceInhabitants
      crossCarrier fmapAsFiniteSupportEmpty setAsListCanonical strTreeAsStrings
      parameterProductResult parameterState
    if equalOnWfsSubstitutions then
      -- The substitution is always the canonical finite map, so exactly one of
      -- the two finite-map forms accompanies the domain qualifier.
      unless qualifiers.size == 2 &&
          (!fmapAsFiniteSupport.isEmpty || !fmapAsFiniteSupportParameters.isEmpty) do
        throwError ("@[hol]: equal_on_wfs_substitutions requires exactly one of " ++
          "fmap_as_finite_support and fmap_as_finite_support_parameters, and no other qualifier")
    let ref := { ref with equalOnWfsSubstitutions := equalOnWfsSubstitutions }
    let ref := { ref with fmapAsFiniteSupportParameterTupleResult := generaliseMapQualifier }
    let ref := { ref with fmapAsFiniteSupportParameterTupleObservations := generaliseLengthQualifier }
    let ref := { ref with fmapAsFiniteSupportConjunctUniversals := conjunctUniversals }
    if !holExistentialInhabitants.isEmpty then
      unless path == "cakeml/compiler/backend/proofs/data_to_word_gcProofScript.sml" &&
          name == "state_rel_gc_gen" && line?.isNone && qualifiers.size == 3 &&
          holExistentialInhabitants == #["T2._t2", "W1._w1", "W2._w2"] &&
          ref.fmapAsFiniteSupportRelation == #[("", "st"),
            ("WordSemStateFiniteExact", "fpRegs"), ("WordSemStateFiniteExact", "store")] &&
          ref.wordsAsTypeIndexedBitvec do
        throwError "@[hol]: existential inhabitance qualifier requires its reviewed reference and exact qualifiers"
    if !gcLemmaExistentialInhabitants.isEmpty then
      unless path == "cakeml/compiler/backend/proofs/data_to_word_gcProofScript.sml" &&
          name == "gc_lemma_gen" && line?.isNone && qualifiers.size == 3 &&
          gcLemmaExistentialInhabitants == #["W1._w1", "W2._w2"] &&
          ref.fmapAsFiniteSupportRelation == #[("", "st"),
            ("WordSemStateFiniteExact", "fpRegs"), ("WordSemStateFiniteExact", "store")] &&
          ref.wordsAsTypeIndexedBitvec do
        throwError "@[hol]: GC lemma inhabitance qualifier requires its reviewed reference and exact qualifiers"
    if !newRefExistentialInhabitants.isEmpty then
      unless path == "cakeml/compiler/backend/proofs/data_to_word_memoryProofScript.sml" &&
          name == "new_ref_thm" && line?.isNone && qualifiers.size == 2 &&
          newRefExistentialInhabitants == #["β._p"] && ref.wordsAsTypeIndexedBitvec do
        throwError "@[hol]: fresh reference inhabitance qualifier requires its reviewed reference and exact qualifiers"
    if !writeWord64ExistentialInhabitants.isEmpty then
      unless path == "cakeml/compiler/backend/proofs/data_to_word_assignProofScript.sml" &&
          (name == "evaluate_WriteWord64" || name == "evaluate_WriteWord64_on_32") &&
          line?.isNone && qualifiers.size == 3 &&
          writeWord64ExistentialInhabitants == #["β._unused"] &&
          ref.fmapAsFiniteSupport == #["fpRegs", "store"] && ref.wordsAsTypeIndexedBitvec do
        throwError "@[hol]: Word64 witness qualifier requires its reviewed reference and exact qualifiers"
    if !holUnusedExistentialInhabitants.isEmpty then
      let consAlt := path == "cakeml/compiler/backend/proofs/data_to_word_memoryProofScript.sml" &&
        name == "memory_rel_Cons_alt" && ref.fmapAsFiniteSupportRelation == #[("", "st")]
      let makePtr := path == "cakeml/compiler/backend/proofs/data_to_word_assignProofScript.sml" &&
        name == "Make_ptr_bits_thm" && ref.fmapAsFiniteSupport == #["fpRegs", "store"]
      let byteArray := path == "cakeml/compiler/backend/proofs/data_to_word_memoryProofScript.sml" &&
        name == "memory_rel_ByteArray_IMP" && ref.fmapAsFiniteSupportRelation == #[("", "store")]
      unless (consAlt || makePtr || byteArray) && line?.isNone && qualifiers.size == 3 &&
          holUnusedExistentialInhabitants == #["β._unused"] && ref.wordsAsTypeIndexedBitvec do
        throwError "@[hol]: unused witness qualifier requires a reviewed reference and its exact qualifiers"
    if !holChoiceInhabitants.isEmpty then
      let choiceSites :=
        (path == "cakeml/pancake/semantics/pan_itreeSemScript.sml" ||
          path == "cakeml/pancake/semantics/pan_itreePropsScript.sml") &&
        line?.isNone && (qualifiers.size == 1 ||
          (qualifiers.size == 2 && ref.wordsAsTypeIndexedBitvec)) &&
        holChoiceInhabitants == #["σ"]
      unless choiceSites do
        throwError "@[hol]: choice-inhabitant qualifier requires its reviewed reference"
    if !crossCarrier.isEmpty then
      let crossPaths := path == "cakeml/pancake/semantics/pan_itreeSemScript.sml" ||
        path == "cakeml/compiler/backend/semantics/bviSemScript.sml"
      unless crossPaths && line?.isNone && crossCarrier.size >= 3 do
        throwError "@[hol]: cross-carrier qualifier requires a reviewed reference"
    let ref := { ref with fmapAsFiniteSupportCrossCarrier := crossCarrier }
    let ref := { ref with holExistentialInhabitants := holExistentialInhabitants }
    let ref := { ref with gcLemmaExistentialInhabitants := gcLemmaExistentialInhabitants }
    let ref := { ref with newRefExistentialInhabitants := newRefExistentialInhabitants }
    let ref := { ref with writeWord64ExistentialInhabitants := writeWord64ExistentialInhabitants }
    let ref := { ref with holUnusedExistentialInhabitants := holUnusedExistentialInhabitants }
    let ref := { ref with holChoiceInhabitants := holChoiceInhabitants }
    pure ref
  match stx with
  | `(attr| hol $path:str $name:str $line:num $qualifiers:holQualifier*) =>
      parse path.getString name.getString (some line.getNat) qualifiers
  | `(attr| hol $path:str $name:str $qualifiers:holQualifier*) =>
      parse path.getString name.getString none qualifiers
  | _ => throwError "@[hol]: expected `hol \"<cakeml path>\" \"<HOL declaration name>\" [line] [(list_as_array := [fields])] [(names_as_string := [fields])]`"

/-! Elaborated-type width validation for `(words_as_type_indexed_bitvec)`.
Runs in the attribute handler on the elaborated declaration type (no textual
parsing): every `BitVec` dimension must be a nonzero literal or a `Nat` binder
discharged by a `NeZero` binder of its own. This discharges the policy that the
qualifier only records the standard positive-width translation of HOL's
type-indexed `'a word`. -/

private partial def natValue? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | _ =>
    match e.getAppFn with
    | .const ``OfNat.ofNat _ =>
        match e.getAppArgs[1]? with
        | some inner => natValue? inner
        | none => none
    | _ => none

private def neZeroArg? (e : Expr) : Option Expr :=
  match e.getAppFn with
  | .const ``NeZero _ => e.getAppArgs.back?
  | _ => none

private def stripMdata : Expr → Expr
  | .mdata _ b => stripMdata b
  | e => e

private def isNatBinder (e : Expr) : Bool :=
  stripMdata e == (.const ``Nat [])

/-- Every `NeZero` instance must discharge a local width variable; a literal or
    a compound expression is not a valid positivity discharge. -/
private def neZeroProblem (arg : Expr) : Option String :=
  match stripMdata arg with
  | .bvar _ => none
  | _ =>
      some "NeZero must discharge a local width variable, not a literal or \
        compound dimension"

/-- Problems with one word dimension. `ctx` is the current local binder context,
    innermost last, so a `.bvar k` refers to `ctx[ctx.size - 1 - k]`. A `NeZero`
    binder at `ctx[i]` with argument `.bvar j` refers to `ctx[i - 1 - j]`; the
    width binder and its discharge are matched in that same de Bruijn context. -/
private def dimensionProblem (dim : Expr) (ctx : Array Expr) :
    MetaM (Option String) := do
  let dim ← if dim.hasLooseBVars then pure dim
    else withTransparency .reducible (whnf dim)
  match natValue? dim with
  | some 0 => return some "word dimension is the literal 0"
  | some _ => return none
  | none =>
    match dim with
    | .bvar k =>
        if k < ctx.size then
          let idx := ctx.size - 1 - k
          if isNatBinder ctx[idx]! then
            let hasNeZero := (List.range ctx.size).any (fun i =>
              match neZeroArg? ctx[i]! with
              | some (.bvar j) => j < i && i - 1 - j == idx
              | _ => false)
            if hasNeZero then return none
            else return some s!"word dimension bvar {k} has no NeZero binder"
          else
            return some s!"word dimension bvar {k} is not bound at Nat"
        else
          return some s!"word dimension bvar {k} is out of range"
    | _ =>
        return some "word dimension is neither a nonzero literal nor a local \
          width identifier"

private partial def widthProblemsGo (e : Expr) (ctx : Array Expr)
    (acc : Array String) : MetaM (Array String) := do
  match e with
  | .mdata _ b => widthProblemsGo b ctx acc
  | .forallE _ dom body _ =>
      let acc ← widthProblemsGo dom ctx acc
      widthProblemsGo body (ctx.push dom) acc
  | .lam _ dom body _ =>
      let acc ← widthProblemsGo dom ctx acc
      widthProblemsGo body (ctx.push dom) acc
  | .letE _ ty val body _ =>
      let acc ← widthProblemsGo ty ctx acc
      let acc ← widthProblemsGo val ctx acc
      widthProblemsGo body (ctx.push ty) acc
  | .proj _ _ structType => widthProblemsGo structType ctx acc
  | .app _ _ =>
      match e.getAppFn with
      | .const ``BitVec _ =>
          let dim := e.getAppArgs.back!
          let acc := match ← dimensionProblem dim ctx with
            | some msg => acc.push msg
            | none => acc
          let mut acc := acc
          for arg in e.getAppArgs do acc ← widthProblemsGo arg ctx acc
          return acc
      | .const ``NeZero _ =>
          let acc := match neZeroProblem e.getAppArgs.back! with
            | some msg => acc.push msg
            | none => acc
          let mut acc := acc
          for arg in e.getAppArgs do acc ← widthProblemsGo arg ctx acc
          return acc
      | _ =>
          if e.hasLooseBVars then
            let mut acc := acc
            for arg in e.getAppArgs do acc ← widthProblemsGo arg ctx acc
            return acc
          else
            let unfolded ← withTransparency .reducible (whnf e)
            if unfolded != e then
              widthProblemsGo unfolded ctx acc
            else
              let mut acc := acc
              for arg in e.getAppArgs do acc ← widthProblemsGo arg ctx acc
              return acc
  | _ =>
      if e.hasLooseBVars then
        return acc
      else
        -- A nullary reducible abbreviation used as a type is a bare `.const`,
        -- not an application: unfold it like the `.app` default so that
        -- `abbrev ZeroWord := BitVec 0` cannot hide a zero-width word.
        let unfolded ← withTransparency .reducible (whnf e)
        if unfolded != e then
          widthProblemsGo unfolded ctx acc
        else
          return acc

/-- Problems with the width dimensions of an elaborated declaration type. -/
private def widthProblems (type : Expr) : MetaM (Array String) :=
  widthProblemsGo type #[] #[]

/-- Require a producer constant in the actual elaborated type after eliminating
    inert lets and beta redexes. Textual mentions and proof-body uses do not count. -/
private def resultObservationProblems (type : Expr) (producers : Array String) :
    MetaM (Array String) := do
  let reduced ← zetaReduce type
  let used := reduced.getUsedConstants
  return producers.filterMap fun producer =>
    let producerMatches := used.filter fun name =>
      name.toString == producer || name.toString.endsWith ("." ++ producer)
    if producerMatches.size == 1 then none else
      some s!"producer {producer} must resolve to exactly one constant in the elaborated observer type"

/-- Check the elaborated top-level map binders as well as their written names.
    In particular, a reducible type alias must not hide an additional map. -/
private def parameterObservationProblems (type : Expr) (parameters : Array String) :
    MetaM (Array String) := do
  forallTelescope type fun args _ => do
    let mut seen : Array String := #[]
    for arg in args do
      let localDecl ← arg.fvarId!.getDecl
      let binderType ← whnf localDecl.type
      if let .const name _ := binderType.getAppFn then
        if name.toString == "Flapjack.HolFiniteMapExact" then
          seen := seen.push localDecl.userName.toString
    let missing := parameters.filter (fun name => !seen.contains name)
    let extra := seen.filter (fun name => !parameters.contains name)
    if missing.isEmpty && extra.isEmpty then
      return #[]
    return #[s!"elaborated map binders {seen} do not match named parameters {parameters}"]

/-- Check the elaborated signature of the two closure-to-BVL simulation
declarations. This is a prospective qualifier guard: it does not check the
declaration body, witness, module ownership, or correspondence with HOL, and
is not yet connected to the attribute or export paths. -/
def predicateDomainSignatureProblems (type : Expr) (isTheorem : Bool) :
    MetaM (Array String) := do
  forallTelescope type fun args result => do
    let expectedCount := if isTheorem then 16 else 14
    if args.size != expectedCount then
      return #[s!"expected {expectedCount} binders, got {args.size}"]
    let names := #["C₁", "C₂", "F", "ffi", "maxApp", "code1", "co1", "cc1",
      "es1", "code2", "co2", "cc2", "start", "rel", "h", "relation"]
    let mut problems : Array String := #[]
    let mut types : Array Expr := #[]
    for i in [:args.size] do
      let d ← args[i]!.fvarId!.getDecl
      types := types.push d.type
      if d.userName.toString != names[i]! then
        problems := problems.push s!"binder {i} has unexpected name {d.userName}"
      let expectedInfo := if i < 3 then BinderInfo.implicit else BinderInfo.default
      if d.binderInfo != expectedInfo then
        problems := problems.push s!"binder {i} has unexpected binder information"
    let c₁ := args[0]!
    let c₂ := args[1]!
    let f := args[2]!
    let nat := mkConst `Nat
    let toName (s : String) := (s.splitOn ".").foldl Name.str Name.anonymous
    let constName (s : String) := mkConst (toName s)
    let closExp := constName "Flapjack.Compiler.Backend.ClosLang.Exp"
    let bvlExp := constName "Flapjack.Compiler.Backend.Bvl.Exp"
    let pair (a b : Expr) := mkApp2 (mkConst `Prod [Level.zero, Level.zero]) a b
    let sourceCode := mkApp2 (constName "Flapjack.HolFiniteMapExact") nat (pair nat closExp)
    let sourceOracle := mkApp (constName "Flapjack.Compiler.Backend.ClosSem.CompileOracle") c₁
    let sourceCompiler := mkApp (constName "Flapjack.Compiler.Backend.ClosSem.Compiler") c₁
    let expressions := mkApp (mkConst `List [Level.zero]) closExp
    let targetCode := mkApp (constName "Flapjack.Spt") (pair nat bvlExp)
    let targetOracle := mkApp (constName "Flapjack.Compiler.Backend.BvlSem.CompileOracle") c₂
    let targetCompiler := mkApp (constName "Flapjack.Compiler.Backend.BvlSem.Compiler") c₂
    let relDomains := #[sourceCode, sourceOracle, sourceCompiler, expressions, targetCode,
      targetOracle, targetCompiler, nat]
    let relType := relDomains.foldr
      (fun domain tail => mkForall Name.anonymous BinderInfo.default domain tail) (mkSort Level.zero)
    let expectedTypes := #[mkSort (Level.succ Level.zero), mkSort (Level.succ Level.zero),
      mkSort (Level.succ Level.zero), mkApp (mkConst (toName "Flapjack.HolFfiState") [Level.zero]) f,
      nat, sourceCode, sourceOracle, sourceCompiler, expressions, targetCode, targetOracle,
      targetCompiler, nat, relType]
    for i in [:expectedTypes.size] do
      unless ← isDefEq types[i]! expectedTypes[i]! do
        problems := problems.push s!"binder {names[i]!} has the wrong elaborated type"
    let relationProblems ← forallTelescope types[13]! fun domains conclusion => do
      if domains.size != relDomains.size then
        return #[s!"relation has {domains.size} domains instead of {relDomains.size}"]
      let mut errors : Array String := #[]
      for i in [:domains.size] do
        let d ← domains[i]!.fvarId!.getDecl
        if d.binderInfo != BinderInfo.default then
          errors := errors.push s!"relation domain {i} is not explicit"
        unless ← isDefEq d.type relDomains[i]! do
          errors := errors.push s!"relation domain {i} has the wrong elaborated type"
      unless ← isDefEq conclusion (mkSort Level.zero) do
        errors := errors.push "relation result is not Prop"
      return errors
    problems := problems ++ relationProblems
    if isTheorem then
      let ffi := args[3]!
      let sourceSem := mkAppN (constName "Flapjack.Compiler.Backend.ClosSem.semantics")
        #[c₁, f, ffi, args[4]!, args[5]!, args[6]!, args[7]!, args[8]!]
      let targetSem := mkAppN (constName "Flapjack.Compiler.Backend.BvlSem.semantics")
        #[c₂, f, ffi, args[9]!, args[10]!, args[11]!, args[12]!]
      let behavior := constName "Flapjack.HolBehaviour"
      let nonfailure := mkApp3 (mkConst `Ne [Level.succ Level.zero]) behavior sourceSem
        (constName "Flapjack.HolBehaviour.fail")
      let sim := mkAppN (constName "Flapjack.Compiler.Backend.ClosToBvl.evalSim") (args.extract 0 14)
      let expectedPremise := mkApp2 (mkConst `And) sim nonfailure
      let expectedRelation := mkAppN args[13]!
        #[args[5]!, args[6]!, args[7]!, args[8]!, args[9]!, args[10]!, args[11]!, args[12]!]
      let expectedResult := mkApp3 (mkConst `Eq [Level.succ Level.zero]) behavior targetSem sourceSem
      -- Compare application spines without delta reduction: unfolding a
      -- weakened simulation or semantics definition could erase its inputs.
      if types[14]! != expectedPremise then
        problems := problems.push "simulation/nonfailure premise has the wrong elaborated type"
      if types[15]! != expectedRelation then
        problems := problems.push "relation premise has the wrong elaborated type"
      if result != expectedResult then
        problems := problems.push "semantics conclusion has the wrong elaborated type"
    else
      unless ← isDefEq result (mkSort Level.zero) do
        problems := problems.push "simulation result is not Prop"
    return problems

/-- Permit only Lean's standard foundational axioms in checked simulation
declarations. Codec witnesses have a separate, stricter axiom-free check. -/
def predicateDomainAxiomProblems (names : Array Name) : CoreM (Array String) := do
  let mut problems := #[]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains axiomName do
        problems := problems.push s!"{name} depends on unapproved axiom {axiomName}"
  return problems

/-- Recheck the complete elaborated closure-simulation representation at the
fixed declarations. This establishes Lean-side shape only; HOL correspondence
still requires the source and typed-oracle review. -/
def predicateDomainDeclarationProblems (decl : Name) (isTheorem : Bool) : MetaM (Array String) := do
  let owner := `Flapjack.Compiler.Backend.ClosToBvl.Proofs.EvalSim
  let definition := `Flapjack.Compiler.Backend.ClosToBvl.evalSim
  let theoremName := `Flapjack.Compiler.Backend.ClosToBvl.impSemanticsEq
  unless decl == (if isTheorem then theoremName else definition) do
    return #["predicate-domain qualifier is restricted to the two reviewed declarations"]
  let env ← getEnv
  unless predicateCodecDefiningModule env decl == owner do
    return #["simulation declaration has the wrong defining module"]
  let target ← match env.checked.get.find? decl, isTheorem with
    | some (.defnInfo info), false =>
      if info.safety != .safe || !info.levelParams.isEmpty then
        return #["simulation definition must be safe and monomorphic"]
      pure info.type
    | some (.thmInfo info), true =>
      if !info.levelParams.isEmpty then return #["simulation theorem must be monomorphic"]
      pure info.type
    | _, _ => return #["simulation declaration has the wrong checked kind or is unavailable"]
  let signature ← predicateDomainSignatureProblems target isTheorem
  unless signature.isEmpty do return signature
  unless predicateCodecDefiningModule env definition == owner do
    return #["simulation definition has the wrong defining module"]
  let some (.defnInfo simulation) := env.checked.get.find? definition
    | return #["simulation definition is not a checked definition"]
  unless simulation.safety == .safe && simulation.levelParams.isEmpty do
    return #["simulation definition must be safe and monomorphic"]
  let definitionSignature ← predicateDomainSignatureProblems simulation.type false
  unless definitionSignature.isEmpty do return definitionSignature
  let body ← predicateDomainSimulationBodyProblems simulation.type simulation.value
  unless body.isEmpty do return body
  let axioms ← predicateDomainAxiomProblems #[definition, decl]
  unless axioms.isEmpty do return axioms
  predicateCodecElaboratedProblems

/-- Inspect the public closure-relation dependency without descending through
its reviewed mutual implementation. Definition bodies, but not theorem proofs,
participate in the closure. -/
def nestedListRelationDependenciesCached (env : Environment) (root : ConstantInfo)
    (cache : Std.HashMap Name (Bool × Bool)) : (Bool × Bool) × Std.HashMap Name (Bool × Bool) := Id.run do
  unless env.contains `Flapjack.Compiler.Backend.ClosAnnotate.ValueRel ||
      env.contains `Flapjack.Compiler.Backend.ClosAnnotate.EnvOk ||
      env.contains `Flapjack.Compiler.Backend.ClosAnnotate.FunctionsRel do
    return ((false, false), cache)
  let edges (info : ConstantInfo) : Array Name :=
    let fromType := info.type.getUsedConstants
    match info with
    | .defnInfo value => fromType ++ value.value.getUsedConstants
    | .opaqueInfo value => fromType ++ value.value.getUsedConstants
    | .inductInfo value => fromType ++ value.ctors.toArray
    | _ => fromType
  let mut pending := edges root
  let mut seen : NameSet := {}
  let mut observes := false
  let mut exposes := false
  while !pending.isEmpty do
    let current := pending.back!
    pending := pending.pop
    if seen.contains current then continue
    seen := seen.insert current
    if current == `Flapjack.Compiler.Backend.ClosAnnotate.ValueRel ||
        current == `Flapjack.Compiler.Backend.ClosAnnotate.EnvOk then
      observes := true
      continue
    if current == `Flapjack.Compiler.Backend.ClosAnnotate.FunctionsRel then
      exposes := true
      continue
    if let some (knownObserves, knownExposes) := cache.get? current then
      observes := observes || knownObserves
      exposes := exposes || knownExposes
      continue
    match env.getModuleIdxFor? current with
    | some idx =>
      if env.header.moduleNames[idx.toNat]!.getRoot != `Flapjack then continue
    | none => pure ()
    match env.find? current with
    | some info => pending := pending ++ edges info
    | none => pure ()
  let result := (observes, exposes)
  let mut cache := cache.insert root.name result
  -- If the whole traversal found neither boundary, every visited node also
  -- has an empty closure. Do not cache individual nodes after a positive
  -- traversal: cycles make their individual results potentially different.
  if !observes && !exposes then
    for name in seen.toList do
      cache := cache.insert name (false, false)
  return (result, cache)

def nestedListRelationDependencies (env : Environment) (root : ConstantInfo) : Bool × Bool :=
  (nestedListRelationDependenciesCached env root {}).1

/-- The call-block port relies on this exact imported hypothesis reference. -/
def tmcHypothesisReferenceValid (ref : Option HolRef) : Bool :=
  let expected : HolRef := {
    path := "cakeml/compiler/backend/proofs/bvi_tmcProofScript.sml",
    name := "hypothesis_def",
    fmapAsFiniteSupportRelation := #[("BviState", "refs")],
    fmapAsFiniteSupportExistentials := #["nextMap", "wrapMap", "workMap"],
    fmapAsFiniteSupportUniversals := #["f"] }
  ref == some expected

initialize holRefAttributeCell : IO.Ref (Option (ParametricAttribute HolRef)) ← IO.mkRef none

/-- Fail closed if the attribute registry or its imported hypothesis entry is missing. -/
def tmcHypothesisMetadataProblems (registered : Option (ParametricAttribute HolRef))
    (env : Environment) : Array String :=
  match registered with
  | none => #["HOL attribute unavailable for TMC hypothesis metadata check"]
  | some attr =>
    if tmcHypothesisReferenceValid
        (attr.getParam? env `Flapjack.Compiler.Backend.BviTmc.Induction.hypothesis) then #[]
    else #["imported TMC hypothesis reference changed or missing"]

/-- The tuple well-foundedness audit depends on the separately reviewed full
unification-relation equation and its two canonical map parameters. -/
def unificationRelationReferenceValid (ref : Option HolRef) : Bool :=
  let expected : HolRef := {
    path := "HOL/examples/algorithms/unification/triangular/first-order/unifDefScript.sml",
    name := "uR_def", fmapAsFiniteSupportParameters := #["sx", "s"] }
  ref == some expected

/-- Fail closed if the imported relation equation is missing or requalified. -/
def unificationRelationMetadataProblems (registered : Option (ParametricAttribute HolRef))
    (env : Environment) : Array String :=
  match registered with
  | none => #["HOL attribute unavailable for unification relation metadata check"]
  | some attr =>
    if unificationRelationReferenceValid
        (attr.getParam? env `Flapjack.HOL.Unification.uREq) then #[]
    else #["imported unification relation reference changed or missing"]

initialize holRefAttribute : ParametricAttribute HolRef ← do
  let attr ← registerParametricAttribute {
    name := `hol
    descr := "original HOL4 declaration (file path and declaration name) ported by this Lean declaration"
    getParam := fun _ stx => parseHolRefAttribute stx
    afterSet := fun decl ref => do
      if ref.equalOnWfsSubstitutions then
        if let some (.thmInfo _) := (← getEnv).find? decl then
          logError m!"{decl}: equal_on_wfs_substitutions is for definitions, not theorems"
      let gcPath := "cakeml/compiler/backend/proofs/data_to_word_gcProofScript.sml"
      let gcTarget := `Flapjack.Compiler.Backend.DataToWord.Proofs.Gc.stateRel_gcGen
      let gcLemmaTarget := `Flapjack.Compiler.Backend.DataToWord.Proofs.Gc.gcLemma_gen
      if decl == gcTarget && (ref.path != gcPath || ref.name != "state_rel_gc_gen" ||
          ref.holExistentialInhabitants != #["T2._t2", "W1._w1", "W2._w2"]) then
        logError m!"{decl}: this theorem requires its exact HOL reference and existential qualifier"
      if ref.path == gcPath && ref.name == "state_rel_gc_gen" &&
          ref.holExistentialInhabitants.isEmpty then
        logError m!"{decl}: state_rel_gc_gen requires its existential inhabitance qualifier"
      if decl == gcLemmaTarget && (ref.path != gcPath || ref.name != "gc_lemma_gen" ||
          ref.gcLemmaExistentialInhabitants != #["W1._w1", "W2._w2"]) then
        logError m!"{decl}: this theorem requires its exact HOL reference and existential qualifier"
      if ref.path == gcPath && ref.name == "gc_lemma_gen" &&
          ref.gcLemmaExistentialInhabitants.isEmpty then
        logError m!"{decl}: gc_lemma_gen requires its existential inhabitance qualifier"
      if !ref.holExistentialInhabitants.isEmpty then
        unless decl == gcTarget do
          logError m!"{decl}: existential inhabitance qualifier has the wrong declaration"
        match (← getEnv).find? decl with
        | some info =>
          let problems ← (stateRelGcTelescopeProblems info.type).run'
          for problem in problems do
            logError m!"{decl}: (hol_existential_inhabitants) {problem}"
        | none => logError m!"{decl}: missing existential inhabitance declaration"
      if !ref.gcLemmaExistentialInhabitants.isEmpty then
        unless decl == gcLemmaTarget do
          logError m!"{decl}: GC lemma inhabitance qualifier has the wrong declaration"
        match (← getEnv).find? decl with
        | some info =>
          let problems ← (gcLemmaGenTelescopeProblems info.type).run'
          for problem in problems do
            logError m!"{decl}: (gc_lemma_existential_inhabitants) {problem}"
        | none => logError m!"{decl}: missing GC lemma inhabitance declaration"
      let newRefTarget := `Flapjack.Compiler.Backend.DataToWord.Proofs.Memory.newRef
      let memoryPath := "cakeml/compiler/backend/proofs/data_to_word_memoryProofScript.sml"
      if decl == newRefTarget && (ref.path != memoryPath || ref.name != "new_ref_thm" ||
          ref.newRefExistentialInhabitants != #["β._p"]) then
        logError m!"{decl}: this theorem requires its exact HOL reference and fresh-reference existential qualifier"
      if ref.path == memoryPath && ref.name == "new_ref_thm" && ref.newRefExistentialInhabitants.isEmpty then
        logError m!"{decl}: new_ref_thm requires its existential inhabitance qualifier"
      if !ref.newRefExistentialInhabitants.isEmpty then
        unless decl == newRefTarget do
          logError m!"{decl}: fresh-reference inhabitance qualifier has the wrong declaration"
        match (← getEnv).find? decl with
        | some info =>
          let problems ← (unusedExistentialInhabitantProblems info.type #[(`β, `_p)]).run'
          for problem in problems do
            logError m!"{decl}: (new_ref_existential_inhabitants) {problem}"
        | none => logError m!"{decl}: missing fresh-reference inhabitance declaration"
      let word64Path := "cakeml/compiler/backend/proofs/data_to_word_assignProofScript.sml"
      let word64Target := `Flapjack.Compiler.Backend.DataToWord.Proofs.Assign.evaluateWriteWord64
      let word64On32Target := `Flapjack.Compiler.Backend.DataToWord.Proofs.Assign.evaluateWriteWord64On32
      let word64Ref := ref.path == word64Path && ref.name == "evaluate_WriteWord64"
      let word64On32Ref := ref.path == word64Path && ref.name == "evaluate_WriteWord64_on_32"
      if (decl == word64Target && !word64Ref) || (decl == word64On32Target && !word64On32Ref) then
        logError m!"{decl}: Word64 evaluator requires its exact HOL reference"
      if (word64Ref || word64On32Ref) && ref.writeWord64ExistentialInhabitants != #["β._unused"] then
        logError m!"{decl}: Word64 evaluator requires its existential inhabitance qualifier"
      if !ref.writeWord64ExistentialInhabitants.isEmpty then
        unless (decl == word64Target && word64Ref) || (decl == word64On32Target && word64On32Ref) do
          logError m!"{decl}: Word64 witness qualifier has the wrong declaration"
        match (← getEnv).find? decl with
        | some info =>
          let problems ← (unusedExistentialInhabitantProblems info.type #[(`β, `_unused)]).run'
          for problem in problems do
            logError m!"{decl}: (write_word64_existential_inhabitants) {problem}"
        | none => logError m!"{decl}: missing Word64 witness declaration"
      let consAltTarget := `Flapjack.Compiler.Backend.DataToWord.Proofs.Memory.memoryRel_consAlt
      let consAltRef := ref.path == memoryPath && ref.name == "memory_rel_Cons_alt"
      let makePtrTarget := `Flapjack.Compiler.Backend.DataToWord.Proofs.Assign.makePtrBits_correct
      let makePtrRef := ref.path == word64Path && ref.name == "Make_ptr_bits_thm"
      let byteArrayTarget := `Flapjack.Compiler.Backend.DataToWord.Proofs.Memory.memoryRel_byteArrayImp
      let byteArrayRef := ref.path == memoryPath && ref.name == "memory_rel_ByteArray_IMP"
      if (decl == consAltTarget && !consAltRef) || (decl == makePtrTarget && !makePtrRef) ||
          (decl == byteArrayTarget && !byteArrayRef) ||
          ((consAltRef || makePtrRef || byteArrayRef) && ref.holUnusedExistentialInhabitants != #["β._unused"]) then
        logError m!"{decl}: theorem requires its exact HOL reference and unused-witness qualifier"
      if !ref.holUnusedExistentialInhabitants.isEmpty then
        unless (decl == consAltTarget && consAltRef) || (decl == makePtrTarget && makePtrRef) ||
            (decl == byteArrayTarget && byteArrayRef) do
          logError m!"{decl}: unused-witness qualifier has the wrong declaration"
        match (← getEnv).find? decl with
        | some info =>
          let problems ← (unusedExistentialInhabitantProblems info.type #[(`β, `_unused)]).run'
          for problem in problems do
            logError m!"{decl}: (hol_unused_existential_inhabitants) {problem}"
        | none => logError m!"{decl}: missing unused-witness declaration"
      let submap : HolRef := {
        path := "cakeml/compiler/inference/inferPropsScript.sml", name := "infer_subst_submap",
        fmapAsFiniteSupportConjunctUniversals := #["type_s1", "type_s2", "list_s1", "list_s2"] }
      let walkstar : HolRef := {
        path := "cakeml/compiler/inference/inferPropsScript.sml", name := "subst_infer_subst_swap",
        fmapAsFiniteSupportConjunctUniversals := #["type_s", "list_s"] }
      if (decl == `Flapjack.Compiler.Inference.InferProps.Substitution.inferSubstSubmap && ref != submap) ||
          (decl == `Flapjack.Compiler.Inference.InferProps.TypeSubstWalkstar.substInferSubstSwap && ref != walkstar) then
        logError m!"{decl}: this theorem requires its exact reviewed HOL reference and qualifier"
      if ref.path == "cakeml/compiler/inference/inferPropsScript.sml" &&
          (ref.name == "infer_subst_submap" || ref.name == "subst_infer_subst_swap") &&
          ref.fmapAsFiniteSupportConjunctUniversals.isEmpty then
        logError m!"{decl}: this theorem requires its conjunct-universal qualifier"
      if !ref.fmapAsFiniteSupportConjunctUniversals.isEmpty then
        unless (ref == submap && decl == `Flapjack.Compiler.Inference.InferProps.Substitution.inferSubstSubmap) ||
            (ref == walkstar && decl == `Flapjack.Compiler.Inference.InferProps.TypeSubstWalkstar.substInferSubstSwap) do
          logError m!"{decl}: conjunct-universal qualifier has unexpected metadata or declaration"
      if ref.path == "cakeml/compiler/inference/inferPropsScript.sml" && ref.name == "generalise_list_length" &&
          ref.fmapAsFiniteSupportParameterTupleObservations.isEmpty then
        logError m!"{decl}: generalise_list_length requires its combined tuple-observer qualifier"
      if !ref.fmapAsFiniteSupportParameterTupleObservations.isEmpty then
        let expected : HolRef := {
          path := "cakeml/compiler/inference/inferPropsScript.sml", name := "generalise_list_length",
          fmapAsFiniteSupportParameterTupleObservations := #["subst", "out",
            "Flapjack.Compiler.Inference.Infer.Generalise.generaliseListMap", "component_2"] }
        unless ref == expected && decl == `Flapjack.Compiler.Inference.InferProps.Generalise.generaliseListLength do
          logError m!"{decl}: generalization length qualifier has unexpected metadata or declaration"
      if ref.path == "cakeml/compiler/inference/inferScript.sml" && ref.name == "generalise_def" &&
          ref.fmapAsFiniteSupportParameterTupleResult.isEmpty then
        logError m!"{decl}: generalise_def requires its combined map qualifier"
      if !ref.fmapAsFiniteSupportParameterTupleResult.isEmpty then
        let expected : HolRef := {
          path := "cakeml/compiler/inference/inferScript.sml", name := "generalise_def",
          fmapAsFiniteSupportParameterTupleResult := #["subst", "component_2"] }
        unless ref == expected do
          logError m!"{decl}: generalization map qualifier has unexpected metadata"
        let single := `Flapjack.Compiler.Inference.Infer.Generalise.generaliseMap
        let list := `Flapjack.Compiler.Inference.Infer.Generalise.generaliseListMap
        unless decl == single || decl == list do
          logError m!"{decl}: generalization map qualifier has the wrong declaration"
        let env ← getEnv
        match env.find? decl with
        | some info =>
          let problems ← (generaliseMapSignatureProblems info.type (decl == list)).run'
          for problem in problems do logError m!"{decl}: (generalization map qualifier) {problem}"
        | none => logError m!"{decl}: missing declaration for generalization map qualifier"
      if ref.path == "HOL/examples/algorithms/unification/triangular/first-order/unifDefScript.sml" &&
          ref.name == "WF_uR" && ref.fmapAsFiniteSupportTuple != #["component_1"] then
        logError m!"{decl}: WF_uR requires its unification tuple-map qualifier"
      if ref.fmapAsFiniteSupportTuple == #["component_1"] then
        unless decl == `Flapjack.HOL.Unification.uRWellFounded do
          logError m!"{decl}: unification tuple qualifier has the wrong declaration"
        let metadata := unificationRelationMetadataProblems (← holRefAttributeCell.get) (← getEnv)
        for problem in metadata do logError m!"{decl}: {problem}"
        let problems ← unificationTupleElaboratedProblems.run'
        for problem in problems do logError m!"{decl}: (fmap_as_finite_support_tuple) {problem}"
      if ref.path == "cakeml/compiler/backend/proofs/bvi_tmcProofScript.sml" &&
          (ref.name == "hypothesis_def" || ref.name == "evaluate_cb") &&
          ref.fmapAsFiniteSupportUniversals.isEmpty then
        logError m!"{decl}: TMC declaration requires its universal map qualifier"
      if !ref.fmapAsFiniteSupportUniversals.isEmpty then
        if ref.name == "evaluate_cb" then
          let metadataProblems := tmcHypothesisMetadataProblems (← holRefAttributeCell.get) (← getEnv)
          for problem in metadataProblems do logError m!"{decl}: {problem}"
        let problems ← (if ref.name == "hypothesis_def" then
          tmcHypothesisDeclarationProblems decl else tmcCallBlockDeclarationProblems decl).run'
        for problem in problems do
          logError m!"{decl}: (fmap_as_finite_support_universals) {problem}"
      if !ref.nestedListRelAsMutual.isEmpty &&
          (!ref.fmapAsFiniteSupportRelation.isEmpty || !ref.fmapAsFiniteSupportExistentials.isEmpty) then
        unless decl == `Flapjack.Compiler.Backend.ClosAnnotate.relUpdateThunkSource do
          logError m!"{decl}: nested relation and finite-map witnesses are restricted to the reviewed thunk update"
      if !ref.fmapAsFiniteSupportParameterPredicateDomain.isEmpty then
        let expectedRef := if ref.name == "eval_sim_def" then
          decl == `Flapjack.Compiler.Backend.ClosToBvl.evalSim
        else decl == `Flapjack.Compiler.Backend.ClosToBvl.impSemanticsEq
        unless expectedRef do
          logError m!"{decl}: predicate-domain qualifier has the wrong declaration"
        let problems ← (predicateDomainDeclarationProblems decl (ref.name == "IMP_semantics_eq")).run'
        for problem in problems do
          logError m!"{decl}: (fmap_as_finite_support_parameter_predicate_domain) {problem}"
      let isRelation := ref.path == "cakeml/compiler/backend/proofs/clos_annotateProofScript.sml" &&
        ref.name == "v_rel" &&
        (decl == `Flapjack.Compiler.Backend.ClosAnnotate.ValueRel ||
         decl == `Flapjack.Compiler.Backend.ClosAnnotate.EnvOk)
      if ref.path == "cakeml/compiler/backend/proofs/clos_annotateProofScript.sml" &&
          ref.name == "v_rel" && !isRelation then
        logError m!"{decl}: v_rel qualifier is restricted to the reviewed relation members"
      if isRelation && !ref.fmapAsFiniteSupport.isEmpty then
        logError m!"{decl}: nested-list relation producers cannot combine finite-map qualifiers"
      let env ← getEnv
      match env.find? decl with
      | some info =>
        let (observes, exposes) := nestedListRelationDependencies env info
        if !ref.nestedListRelAsMutual.isEmpty then
          let observerScope := decl.toString.startsWith "Flapjack.Compiler.Backend.ClosAnnotate." &&
            (ref.path == "cakeml/compiler/backend/proofs/clos_annotateProofScript.sml" ||
             ref.path == "cakeml/compiler/backend/clos_annotateScript.sml")
          unless isRelation || (observerScope && observes && !exposes) do
            logError m!"{decl}: nested-list observer must use ValueRel or EnvOk without exposing FunctionsRel"
        else if isRelation || observes || exposes then
          logError m!"{decl}: tagged nested-list observer requires nested_list_rel_as_mutual"
      | none => logError m!"{decl}: missing tagged declaration"
      if !ref.fmapAsFiniteSupportResultObservations.isEmpty then
        let env ← getEnv
        match env.find? decl with
        | some info =>
            let problems ← (resultObservationProblems info.type
              ref.fmapAsFiniteSupportResultObservations).run'
            for problem in problems do
              logError m!"{decl}: (fmap_as_finite_support_result_observations) {problem}"
        | none => logError m!"{decl}: missing elaborated observer declaration"
      if ref.fmapAsFiniteSupportParameterObservations then
        let env ← getEnv
        match env.find? decl with
        | some info =>
            let problems ← (parameterObservationProblems info.type
              ref.fmapAsFiniteSupportParameters).run'
            for problem in problems do
              logError m!"{decl}: (fmap_as_finite_support_parameter_observations) {problem}"
        | none => logError m!"{decl}: missing elaborated observer declaration"
      if ref.wordsAsTypeIndexedBitvec then
        let env ← getEnv
        match env.find? decl with
        | some info =>
            let problems ← (widthProblems info.type).run'
            for problem in problems do
              logError m!"{decl}: (words_as_type_indexed_bitvec) {problem}"
        | none => pure ()
  }
  holRefAttributeCell.set (some attr)
  return attr

private def HolRef.qualifierSuffix (ref : HolRef) : String :=
  let listAsArray := if ref.listAsArray.isEmpty then "" else
    s!" (list_as_array := [{String.intercalate ", " ref.listAsArray.toList}])"
  let namesAsString := if ref.namesAsString.isEmpty then "" else
    s!" (names_as_string := [{String.intercalate ", " ref.namesAsString.toList}])"
  let namesAsStringBoundary := if ref.namesAsStringBoundary.isEmpty then "" else
    s!" (names_as_string_boundary := [{String.intercalate ", " ref.namesAsStringBoundary.toList}])"
  let cakeDisplayWord := if ref.cakeDisplayWord.isEmpty then "" else
    s!" (cake_display_word := [{String.intercalate ", " ref.cakeDisplayWord.toList}])"
  let strTreeAsStrings := if ref.strTreeAsStrings then " (str_tree_as_strings)" else ""
  let fmapAsFiniteSupport := if ref.fmapAsFiniteSupport.isEmpty then "" else
    s!" (fmap_as_finite_support := [{String.intercalate ", " ref.fmapAsFiniteSupport.toList}])"
  let fmapAsFiniteSupportResult := if ref.fmapAsFiniteSupportResult then
    " (fmap_as_finite_support_result)" else ""
  let fmapAsFiniteSupportFunction := if ref.fmapAsFiniteSupportFunction.isEmpty then "" else
    s!" (fmap_as_finite_support_function := [{String.intercalate ", " ref.fmapAsFiniteSupportFunction.toList}])"
  let fmapAsFiniteSupportTuple := if ref.fmapAsFiniteSupportTuple.isEmpty then "" else
    s!" (fmap_as_finite_support_tuple := [{String.intercalate ", " ref.fmapAsFiniteSupportTuple.toList}])"
  let fmapAsFiniteSupportHeterogeneousFunction := if ref.fmapAsFiniteSupportHeterogeneousFunction.isEmpty then "" else
    s!" (fmap_as_finite_support_heterogeneous_function := [{String.intercalate ", " ref.fmapAsFiniteSupportHeterogeneousFunction.toList}])"
  let generaliseMapQualifier := if ref.fmapAsFiniteSupportParameterTupleResult.isEmpty then "" else
    s!" (fmap_as_finite_support_parameter_tuple_result := (map_parameter := {ref.fmapAsFiniteSupportParameterTupleResult[0]!}) (result_component := {ref.fmapAsFiniteSupportParameterTupleResult[1]!}))"
  let generaliseLengthQualifier := if ref.fmapAsFiniteSupportParameterTupleObservations.isEmpty then "" else
    s!" (fmap_as_finite_support_parameter_tuple_observations := (map_parameters := [subst, out]) (map_producer := {ref.fmapAsFiniteSupportParameterTupleObservations[2]!}) (result_component := {ref.fmapAsFiniteSupportParameterTupleObservations[3]!}))"
  let conjunctUniversals := if ref.fmapAsFiniteSupportConjunctUniversals.isEmpty then "" else
    s!" (fmap_as_finite_support_conjunct_universals := [{String.intercalate ", " ref.fmapAsFiniteSupportConjunctUniversals.toList}])"
  let fmapAsFiniteSupportParameters := if ref.fmapAsFiniteSupportParameters.isEmpty || ref.fmapAsFiniteSupportParameterObservations then "" else
    s!" (fmap_as_finite_support_parameters := [{String.intercalate ", " ref.fmapAsFiniteSupportParameters.toList}])"
  let fmapAsFiniteSupportParameterProductResult :=
    if ref.fmapAsFiniteSupportParameterProductResult.isEmpty then "" else
      let parameter := ref.fmapAsFiniteSupportParameterProductResult[0]!
      let component := ref.fmapAsFiniteSupportParameterProductResult[1]!
      s!" (fmap_as_finite_support_parameter_product_result := " ++
        s!"(map_parameter := {parameter}) (result_component := {component}))"
  let fmapAsFiniteSupportParameterState :=
    if ref.fmapAsFiniteSupportParameterState.isEmpty then "" else
      s!" (fmap_as_finite_support_parameter_state := " ++
        s!"[{String.intercalate ", " ref.fmapAsFiniteSupportParameterState.toList}])"
  let predicateDomain := if ref.fmapAsFiniteSupportParameterPredicateDomain.isEmpty then "" else
    s!" (fmap_as_finite_support_parameter_predicate_domain := [{String.intercalate ", " ref.fmapAsFiniteSupportParameterPredicateDomain.toList}])"
  let universalMaps := if ref.fmapAsFiniteSupportUniversals.isEmpty then "" else
    s!" (fmap_as_finite_support_universals := [{String.intercalate ", " ref.fmapAsFiniteSupportUniversals.toList}])"
  let fmapAsFiniteSupportExistentials := if ref.fmapAsFiniteSupportExistentials.isEmpty then "" else
    s!" (fmap_as_finite_support_existentials := [{String.intercalate ", " ref.fmapAsFiniteSupportExistentials.toList}])"
  let fmapAsFiniteSupportRelation := if ref.fmapAsFiniteSupportRelation.isEmpty then "" else
    s!" (fmap_as_finite_support_relation := [{String.intercalate ", " (ref.fmapAsFiniteSupportRelation.toList.map (fun entry => if entry.1.isEmpty then entry.2 else s!"{entry.1}.{entry.2}"))}])"
  let fmapAsFiniteSupportEqualities := if ref.fmapAsFiniteSupportEqualities then
    " (fmap_as_finite_support_equalities)" else ""
  let fmapAsFiniteSupportEquality := if ref.fmapAsFiniteSupportEquality then
    " (fmap_as_finite_support_equality)" else ""
  let fmapAsFiniteSupportEmpty := if ref.fmapAsFiniteSupportEmpty then
    " (fmap_as_finite_support_empty)" else ""
  let wordsAsTypeIndexedBitvec := if ref.wordsAsTypeIndexedBitvec then
    " (words_as_type_indexed_bitvec)" else ""
  let wordDimensionAsWidth := ref.wordDimensionAsWidth.map
    (fun width => s!" (word_dimension_as_width := {width})") |>.getD ""
  let wordDimensionsAsWidths := if ref.wordDimensionsAsWidths.isEmpty then "" else
    s!" (word_dimensions_as_widths := [{String.intercalate ", " ref.wordDimensionsAsWidths.toList}])"
  let realsAsRationalCuts := if ref.realsAsRationalCuts then
    " (reals_as_rational_cuts)" else ""
  let equalOnWfsSubstitutions := if ref.equalOnWfsSubstitutions then
    " (equal_on_wfs_substitutions)" else ""
  let observations := if ref.fmapAsFiniteSupportParameterObservations then
    s!" (fmap_as_finite_support_parameter_observations := (map_parameters := [{String.intercalate ", " ref.fmapAsFiniteSupportParameters.toList}]) (map_producers := [{String.intercalate ", " ref.fmapAsFiniteSupportResultObservations.toList}]))"
    else if ref.fmapAsFiniteSupportResultObservations.isEmpty then "" else
    s!" (fmap_as_finite_support_result_observations := [{String.intercalate ", " ref.fmapAsFiniteSupportResultObservations.toList}])"
  let nested := if ref.nestedListRelAsMutual.isEmpty then "" else
    s!" (nested_list_rel_as_mutual := [{String.intercalate ", " ref.nestedListRelAsMutual.toList}])"
  let inhabitantList := String.intercalate ", " ref.totalFunctionInhabitants.toList
  let totalFunctionInhabitants := if ref.totalFunctionInhabitants.isEmpty then "" else
    s!" (total_function_inhabitants := [{inhabitantList}])"
  let existentialInhabitants := if ref.holExistentialInhabitants.isEmpty then "" else
    s!" (hol_existential_inhabitants := [{String.intercalate ", " ref.holExistentialInhabitants.toList}])"
  let gcLemmaInhabitants := if ref.gcLemmaExistentialInhabitants.isEmpty then "" else
    s!" (gc_lemma_existential_inhabitants := [{String.intercalate ", " ref.gcLemmaExistentialInhabitants.toList}])"
  let unusedInhabitants := if ref.holUnusedExistentialInhabitants.isEmpty then "" else
    s!" (hol_unused_existential_inhabitants := [{String.intercalate ", " ref.holUnusedExistentialInhabitants.toList}])"
  let choiceInhabitants := if ref.holChoiceInhabitants.isEmpty then "" else
    s!" (hol_choice_inhabitants := [{String.intercalate ", " ref.holChoiceInhabitants.toList}])"
  let crossCarrier := if ref.fmapAsFiniteSupportCrossCarrier.isEmpty then "" else
    s!" (fmap_as_finite_support_cross_carrier := (src := " ++
      s!"{ref.fmapAsFiniteSupportCrossCarrier[0]!}) (dst := " ++
      s!"{ref.fmapAsFiniteSupportCrossCarrier[1]!}) (fields := " ++
      s!"[{String.intercalate ", " (ref.fmapAsFiniteSupportCrossCarrier.toList.drop 2)}]))"
  let newRefInhabitants := if ref.newRefExistentialInhabitants.isEmpty then "" else
    s!" (new_ref_existential_inhabitants := [{String.intercalate ", " ref.newRefExistentialInhabitants.toList}])"
  let word64Inhabitants := if ref.writeWord64ExistentialInhabitants.isEmpty then "" else
    s!" (write_word64_existential_inhabitants := [{String.intercalate ", " ref.writeWord64ExistentialInhabitants.toList}])"
  observations ++ listAsArray ++ namesAsString ++ namesAsStringBoundary ++ cakeDisplayWord ++
    strTreeAsStrings ++
    fmapAsFiniteSupport ++ fmapAsFiniteSupportResult ++ fmapAsFiniteSupportFunction ++
    fmapAsFiniteSupportTuple ++ fmapAsFiniteSupportHeterogeneousFunction ++
    generaliseMapQualifier ++ generaliseLengthQualifier ++ conjunctUniversals ++
    fmapAsFiniteSupportParameters ++ fmapAsFiniteSupportParameterProductResult ++
    fmapAsFiniteSupportParameterState ++ predicateDomain ++ universalMaps ++
    fmapAsFiniteSupportExistentials ++ fmapAsFiniteSupportRelation ++
    fmapAsFiniteSupportEqualities ++ fmapAsFiniteSupportEquality ++
    fmapAsFiniteSupportEmpty ++
    wordsAsTypeIndexedBitvec ++ wordDimensionAsWidth ++ wordDimensionsAsWidths ++
    realsAsRationalCuts ++ totalFunctionInhabitants ++ nested ++ existentialInhabitants ++
    gcLemmaInhabitants ++ newRefInhabitants ++ word64Inhabitants ++ unusedInhabitants ++
    choiceInhabitants ++ crossCarrier ++ equalOnWfsSubstitutions

/-! Parser regressions for the original syntax, each qualifier alone, and both
qualifiers together. These elaborate temporary syntax values only; they do not
add test declarations to the HOL-reference inventory. -/
run_cmd do
  let consAltSyntax ← `(attr| hol "cakeml/compiler/backend/proofs/data_to_word_memoryProofScript.sml" "memory_rel_Cons_alt"
    (fmap_as_finite_support_relation := [st]) (words_as_type_indexed_bitvec)
    (hol_unused_existential_inhabitants := [β._unused]))
  let consAltRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute consAltSyntax)
  unless consAltRef.holUnusedExistentialInhabitants == #["β._unused"] &&
      consAltRef.qualifierSuffix.endsWith " (hol_unused_existential_inhabitants := [β._unused])" do
    throwError "@[hol] constructor-memory existential inhabitance syntax regression"
  let badConsAltSyntax ← `(attr| hol "cakeml/compiler/backend/proofs/data_to_word_memoryProofScript.sml" "memory_rel_Cons_alt"
    (fmap_as_finite_support_relation := [st]) (words_as_type_indexed_bitvec)
    (hol_unused_existential_inhabitants := [β.other]))
  let badConsAltRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute badConsAltSyntax
      pure false
    catch _ => pure true
  unless badConsAltRejected do throwError "@[hol] accepted altered constructor-memory witness"
  let makePtrSyntax ← `(attr| hol "cakeml/compiler/backend/proofs/data_to_word_assignProofScript.sml" "Make_ptr_bits_thm"
    (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)
    (hol_unused_existential_inhabitants := [β._unused]))
  let makePtrRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute makePtrSyntax)
  unless makePtrRef.holUnusedExistentialInhabitants == #["β._unused"] do
    throwError "@[hol] pointer-code existential inhabitance syntax regression"
  let byteArraySyntax ← `(attr| hol "cakeml/compiler/backend/proofs/data_to_word_memoryProofScript.sml" "memory_rel_ByteArray_IMP"
    (fmap_as_finite_support_relation := [store]) (words_as_type_indexed_bitvec)
    (hol_unused_existential_inhabitants := [β._unused]))
  let byteArrayRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute byteArraySyntax)
  unless byteArrayRef.holUnusedExistentialInhabitants == #["β._unused"] do
    throwError "@[hol] byte-array existential inhabitance syntax regression"
  let badByteArraySyntax ← `(attr| hol "cakeml/compiler/backend/proofs/data_to_word_memoryProofScript.sml" "memory_rel_ByteArray_IMP"
    (fmap_as_finite_support_relation := [store]) (words_as_type_indexed_bitvec)
    (hol_unused_existential_inhabitants := [β.other]))
  let badByteArrayRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute badByteArraySyntax
      pure false
    catch _ => pure true
  unless badByteArrayRejected do throwError "@[hol] accepted altered byte-array witness"

set_option maxRecDepth 4000 in
run_cmd do
  let gcSyntax ← `(attr| hol "cakeml/compiler/backend/proofs/data_to_word_gcProofScript.sml" "state_rel_gc_gen"
    (fmap_as_finite_support_relation := [st, WordSemStateFiniteExact.fpRegs, WordSemStateFiniteExact.store])
    (words_as_type_indexed_bitvec)
    (hol_existential_inhabitants := [T2._t2, W1._w1, W2._w2]))
  let gcRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute gcSyntax)
  unless gcRef.holExistentialInhabitants == #["T2._t2", "W1._w1", "W2._w2"] &&
      gcRef.qualifierSuffix.endsWith
        " (hol_existential_inhabitants := [T2._t2, W1._w1, W2._w2])" do
    throwError "@[hol] existential inhabitance syntax regression"
  let gcLemmaSyntax ← `(attr| hol "cakeml/compiler/backend/proofs/data_to_word_gcProofScript.sml" "gc_lemma_gen"
    (fmap_as_finite_support_relation := [st, WordSemStateFiniteExact.fpRegs, WordSemStateFiniteExact.store])
    (words_as_type_indexed_bitvec)
    (gc_lemma_existential_inhabitants := [W1._w1, W2._w2]))
  let gcLemmaRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute gcLemmaSyntax)
  unless gcLemmaRef.gcLemmaExistentialInhabitants == #["W1._w1", "W2._w2"] do
    throwError "@[hol] GC lemma existential inhabitance syntax regression"
  let badGcLemmaSyntax ← `(attr| hol "cakeml/compiler/backend/proofs/data_to_word_gcProofScript.sml" "gc_lemma_gen"
    (fmap_as_finite_support_relation := [st, WordSemStateFiniteExact.fpRegs, WordSemStateFiniteExact.store])
    (words_as_type_indexed_bitvec)
    (gc_lemma_existential_inhabitants := [W1._w1, W1._w2]))
  let badGcLemmaRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute badGcLemmaSyntax
      pure false
    catch _ => pure true
  unless badGcLemmaRejected do throwError "@[hol] accepted duplicate GC lemma witness carriers"
  let badGcSyntax ← `(attr| hol "cakeml/compiler/backend/proofs/data_to_word_gcProofScript.sml" "state_rel_gc_gen"
    (fmap_as_finite_support_relation := [st, WordSemStateFiniteExact.fpRegs, WordSemStateFiniteExact.store])
    (words_as_type_indexed_bitvec)
    (hol_existential_inhabitants := [T2._t2, W1._w1, W1._w2]))
  let badGcRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute badGcSyntax
      pure false
    catch _ => pure true
  unless badGcRejected do throwError "@[hol] existential inhabitance accepted altered types"
  let predicateSyntax ← `(attr| hol "cakeml/compiler/backend/proofs/clos_to_bvlProofScript.sml" "eval_sim_def"
    (fmap_as_finite_support_parameter_predicate_domain := [code1, rel]))
  let predicateRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute predicateSyntax)
  unless predicateRef.fmapAsFiniteSupportParameterPredicateDomain == #["code1", "rel"] &&
      predicateRef.qualifierSuffix == " (fmap_as_finite_support_parameter_predicate_domain := [code1, rel])" do
    throwError "@[hol] predicate-domain syntax regression"
  let wrongPredicateSyntax ← `(attr| hol "cakeml/compiler/backend/proofs/clos_to_bvlProofScript.sml" "eval_sim_def"
    (fmap_as_finite_support_parameter_predicate_domain := [rel, code1]))
  let duplicatePredicateSyntax ← `(attr| hol "cakeml/compiler/backend/proofs/clos_to_bvlProofScript.sml" "eval_sim_def"
    (fmap_as_finite_support_parameter_predicate_domain := [code1, rel])
    (fmap_as_finite_support_parameter_predicate_domain := [code1, rel]))
  let conflictPredicateSyntax ← `(attr| hol "cakeml/compiler/backend/proofs/clos_to_bvlProofScript.sml" "eval_sim_def"
    (fmap_as_finite_support_parameter_predicate_domain := [code1, rel]) (fmap_as_finite_support_parameters := [code1]))
  let wrongPredicatePath ← `(attr| hol "cakeml/compiler/backend/proofs/clos_callProofScript.sml" "eval_sim_def"
    (fmap_as_finite_support_parameter_predicate_domain := [code1, rel]))
  for testSyntax in #[wrongPredicateSyntax, duplicatePredicateSyntax, conflictPredicateSyntax, wrongPredicatePath] do
    let rejected ← Lean.Elab.Command.liftCoreM do
      try
        let _ ← parseHolRefAttribute testSyntax
        pure false
      catch _ => pure true
    unless rejected do throwError "@[hol] predicate-domain qualifier accepted an invalid form"
  let nestedSyntax ← `(attr| hol "cakeml/compiler/backend/proofs/clos_annotateProofScript.sml" "v_rel"
    (nested_list_rel_as_mutual := [FunctionsRel]))
  let nestedRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute nestedSyntax)
  unless nestedRef.nestedListRelAsMutual == #["FunctionsRel"] &&
      nestedRef.qualifierSuffix == " (nested_list_rel_as_mutual := [FunctionsRel])" do
    throwError "@[hol] nested-list relation qualifier syntax regression"
  let badNestedSyntax ← `(attr| hol "cakeml/compiler/backend/proofs/clos_annotateProofScript.sml" "v_rel"
    (nested_list_rel_as_mutual := [FunctionsRel]) (list_as_array := [fields]))
  let badNestedRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute badNestedSyntax
      pure false
    catch _ => pure true
  unless badNestedRejected do
    throwError "@[hol] nested-list relation qualifier must reject combinations"
  let plainSyntax ← `(attr| hol "cakeml/pancake/panLangScript.sml" "varname" 7)
  let plain ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute plainSyntax)
  unless plain.line? == some 7 && plain.listAsArray.isEmpty && plain.namesAsString.isEmpty &&
      plain.namesAsStringBoundary.isEmpty do
    throwError "@[hol] unqualified syntax regression"
  let listSyntax ← `(attr| hol "cakeml/pancake/panLangScript.sml" "varname" (list_as_array := [fields]))
  let listRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute listSyntax)
  unless listRef.listAsArray == #["fields"] && listRef.namesAsString.isEmpty &&
      listRef.namesAsStringBoundary.isEmpty do
    throwError "@[hol] list_as_array syntax regression"
  let namesSyntax ← `(attr| hol "cakeml/pancake/panLangScript.sml" "varname" (names_as_string := [name]))
  let namesRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute namesSyntax)
  unless namesRef.listAsArray.isEmpty && namesRef.namesAsString == #["name"] &&
      namesRef.namesAsStringBoundary.isEmpty do
    throwError "@[hol] names_as_string syntax regression"
  let bothSyntax ← `(attr| hol "cakeml/pancake/panLangScript.sml" "varname"
    9 (list_as_array := [fields]) (names_as_string := [name, fieldName]))
  let both ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute bothSyntax)
  unless both.line? == some 9 && both.listAsArray == #["fields"] &&
      both.namesAsString == #["name", "fieldName"] && both.namesAsStringBoundary.isEmpty do
    throwError "@[hol] combined qualifier syntax regression"
  unless HolRef.qualifierSuffix both ==
      " (list_as_array := [fields]) (names_as_string := [name, fieldName])" do
    throwError "@[hol] #hol_refs qualifier-output regression"
  let inhabitantsSyntax ← `(attr| hol "hol4/src/coretypes/optionScript.sml" "THE_DEF"
    (total_function_inhabitants := [α]))
  let inhabitantsRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute inhabitantsSyntax)
  unless inhabitantsRef.totalFunctionInhabitants == #["α"] &&
      HolRef.qualifierSuffix inhabitantsRef == " (total_function_inhabitants := [α])" do
    throwError "@[hol] total_function_inhabitants display regression"
  let inhabitantsCombinedSyntax ← `(attr| hol "hol4/src/coretypes/optionScript.sml" "THE_DEF"
    (words_as_type_indexed_bitvec) (total_function_inhabitants := [α]))
  let inhabitantsCombined ← Lean.Elab.Command.liftCoreM
    (parseHolRefAttribute inhabitantsCombinedSyntax)
  unless inhabitantsCombined.totalFunctionInhabitants == #["α"] &&
      HolRef.qualifierSuffix inhabitantsCombined ==
        " (words_as_type_indexed_bitvec) (total_function_inhabitants := [α])" do
    throwError "@[hol] total_function_inhabitants combined display regression"
  let dimensionSyntax ← `(attr| hol "cakeml/compiler/backend/semantics/wordSemScript.sml" "MustTerminate_limit_def"
    (word_dimension_as_width := width))
  let dimensionRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute dimensionSyntax)
  unless dimensionRef.wordDimensionAsWidth == some "width" &&
      HolRef.qualifierSuffix dimensionRef == " (word_dimension_as_width := width)" do
    throwError "@[hol] word_dimension_as_width syntax regression"
  let duplicateDimensionSyntax ← `(attr| hol "cakeml/compiler/backend/semantics/wordSemScript.sml" "MustTerminate_limit_def"
    (word_dimension_as_width := width) (word_dimension_as_width := width))
  let duplicateDimensionRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute duplicateDimensionSyntax
      pure false
    catch _ => pure true
  unless duplicateDimensionRejected do
    throwError "@[hol] duplicate word_dimension_as_width qualifiers must be rejected"
  let conflictingDimensionSyntax ← `(attr| hol "cakeml/compiler/backend/semantics/wordSemScript.sml" "MustTerminate_limit_def"
    (word_dimension_as_width := width) (words_as_type_indexed_bitvec))
  let conflictingDimensionRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute conflictingDimensionSyntax
      pure false
    catch _ => pure true
  unless conflictingDimensionRejected do
    throwError "@[hol] word_dimension_as_width and words_as_type_indexed_bitvec must be mutually exclusive"
  let dimensionsSyntax ← `(attr| hol "HOL/src/floating-point/binary_ieeeScript.sml" "largest_def"
    (word_dimensions_as_widths := [t, w]) (reals_as_rational_cuts))
  let dimensionsRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute dimensionsSyntax)
  unless dimensionsRef.wordDimensionsAsWidths == #["t", "w"] &&
      dimensionsRef.wordDimensionAsWidth.isNone && dimensionsRef.realsAsRationalCuts &&
      HolRef.qualifierSuffix dimensionsRef ==
        " (word_dimensions_as_widths := [t, w]) (reals_as_rational_cuts)" do
    throwError "@[hol] word_dimensions_as_widths syntax/output regression"
  let badDimensionsSyntax0 ← `(attr| hol "HOL/src/floating-point/binary_ieeeScript.sml" "largest_def"
    (word_dimensions_as_widths := []))
  let badDimensionsRejected0 ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute badDimensionsSyntax0
      pure false
    catch _ => pure true
  unless badDimensionsRejected0 do
    throwError "@[hol] invalid two-dimension qualifier 0 must be rejected"
  let badDimensionsSyntax1 ← `(attr| hol "HOL/src/floating-point/binary_ieeeScript.sml" "largest_def"
    (word_dimensions_as_widths := [t]))
  let badDimensionsRejected1 ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute badDimensionsSyntax1
      pure false
    catch _ => pure true
  unless badDimensionsRejected1 do
    throwError "@[hol] invalid two-dimension qualifier 1 must be rejected"
  let badDimensionsSyntax2 ← `(attr| hol "HOL/src/floating-point/binary_ieeeScript.sml" "largest_def"
    (word_dimensions_as_widths := [t, t]))
  let badDimensionsRejected2 ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute badDimensionsSyntax2
      pure false
    catch _ => pure true
  unless badDimensionsRejected2 do
    throwError "@[hol] invalid two-dimension qualifier 2 must be rejected"
  let badDimensionsSyntax3 ← `(attr| hol "HOL/src/floating-point/binary_ieeeScript.sml" "largest_def"
    (word_dimensions_as_widths := [t, w, x]))
  let badDimensionsRejected3 ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute badDimensionsSyntax3
      pure false
    catch _ => pure true
  unless badDimensionsRejected3 do
    throwError "@[hol] invalid two-dimension qualifier 3 must be rejected"
  let badDimensionsSyntax4 ← `(attr| hol "HOL/src/floating-point/binary_ieeeScript.sml" "largest_def"
    (word_dimensions_as_widths := [t, w]) (word_dimensions_as_widths := [t, w]))
  let badDimensionsRejected4 ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute badDimensionsSyntax4
      pure false
    catch _ => pure true
  unless badDimensionsRejected4 do
    throwError "@[hol] invalid two-dimension qualifier 4 must be rejected"
  let badDimensionsSyntax5 ← `(attr| hol "HOL/src/floating-point/binary_ieeeScript.sml" "largest_def"
    (word_dimensions_as_widths := [t, w]) (word_dimension_as_width := t))
  let badDimensionsRejected5 ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute badDimensionsSyntax5
      pure false
    catch _ => pure true
  unless badDimensionsRejected5 do
    throwError "@[hol] invalid two-dimension qualifier 5 must be rejected"
  let badDimensionsSyntax6 ← `(attr| hol "HOL/src/floating-point/binary_ieeeScript.sml" "largest_def"
    (word_dimensions_as_widths := [t, w]) (words_as_type_indexed_bitvec))
  let badDimensionsRejected6 ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute badDimensionsSyntax6
      pure false
    catch _ => pure true
  unless badDimensionsRejected6 do
    throwError "@[hol] invalid two-dimension qualifier 6 must be rejected"
  let badDimensionsSyntax7 ← `(attr| hol "HOL/src/floating-point/binary_ieeeScript.sml" "largest_def"
    (word_dimensions_as_widths := [t, w]) (names_as_string := [name]))
  let badDimensionsRejected7 ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute badDimensionsSyntax7
      pure false
    catch _ => pure true
  unless badDimensionsRejected7 do
    throwError "@[hol] invalid two-dimension qualifier 7 must be rejected"
  let realsSyntax ← `(attr| hol "cakeml/semantics/fpSemScript.sml" "fp_uop_comp_def"
    (reals_as_rational_cuts))
  let realsRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute realsSyntax)
  unless realsRef.realsAsRationalCuts &&
      HolRef.qualifierSuffix realsRef == " (reals_as_rational_cuts)" do
    throwError "@[hol] reals_as_rational_cuts syntax regression"
  let realsCombinedSyntax ← `(attr| hol "cakeml/compiler/backend/semantics/wordSemScript.sml" "inst_def"
    (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)
    (reals_as_rational_cuts))
  let realsCombinedRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute realsCombinedSyntax)
  unless realsCombinedRef.realsAsRationalCuts && realsCombinedRef.wordsAsTypeIndexedBitvec &&
      HolRef.qualifierSuffix realsCombinedRef ==
        " (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec) (reals_as_rational_cuts)" do
    throwError "@[hol] combined reals_as_rational_cuts syntax regression"
  let duplicateRealsSyntax ← `(attr| hol "cakeml/semantics/fpSemScript.sml" "fp_uop_comp_def"
    (reals_as_rational_cuts) (reals_as_rational_cuts))
  let duplicateRealsRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute duplicateRealsSyntax
      pure false
    catch _ => pure true
  unless duplicateRealsRejected do
    throwError "@[hol] duplicate reals_as_rational_cuts qualifiers must be rejected"
  let wfsFieldSyntax ← `(attr| hol "cakeml/compiler/inference/inferScript.sml" "add_constraint_def"
    (fmap_as_finite_support := [subst]) (equal_on_wfs_substitutions))
  let wfsFieldRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute wfsFieldSyntax)
  unless wfsFieldRef.equalOnWfsSubstitutions && wfsFieldRef.fmapAsFiniteSupport == #["subst"] &&
      HolRef.qualifierSuffix wfsFieldRef ==
        " (fmap_as_finite_support := [subst]) (equal_on_wfs_substitutions)" do
    throwError "@[hol] equal_on_wfs_substitutions field syntax regression"
  let wfsParameterSyntax ← `(attr| hol
    "cakeml/compiler/inference/inferScript.sml" "sub_completion_def"
    (fmap_as_finite_support_parameters := [s1, s2]) (equal_on_wfs_substitutions))
  let wfsParameterRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute wfsParameterSyntax)
  unless wfsParameterRef.equalOnWfsSubstitutions &&
      wfsParameterRef.fmapAsFiniteSupportParameters == #["s1", "s2"] do
    throwError "@[hol] equal_on_wfs_substitutions parameter syntax regression"
  let badWfsSyntaxes := #[
    ← `(attr| hol "cakeml/compiler/inference/inferScript.sml" "add_constraint_def"
      (equal_on_wfs_substitutions)),
    ← `(attr| hol "cakeml/compiler/inference/inferScript.sml" "add_constraint_def"
      (fmap_as_finite_support := [subst])
      (equal_on_wfs_substitutions) (equal_on_wfs_substitutions)),
    ← `(attr| hol "cakeml/compiler/inference/inferScript.sml" "add_constraint_def"
      (fmap_as_finite_support_result) (equal_on_wfs_substitutions)),
    ← `(attr| hol "cakeml/compiler/inference/inferScript.sml" "add_constraint_def"
      (fmap_as_finite_support := [subst])
      (words_as_type_indexed_bitvec) (equal_on_wfs_substitutions))]
  for badWfsSyntax in badWfsSyntaxes do
    let rejected ← Lean.Elab.Command.liftCoreM do
      try
        let _ ← parseHolRefAttribute badWfsSyntax
        pure false
      catch _ => pure true
    unless rejected do
      throwError "@[hol] invalid equal_on_wfs_substitutions combination must be rejected"
  let equalitySyntax ← `(attr| hol "cakeml/pancake/proofs/pan_globalsProofScript.sml" "res_var_FEMPTY"
    (fmap_as_finite_support_equality))
  let equalityRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute equalitySyntax)
  unless equalityRef.fmapAsFiniteSupportEquality &&
      HolRef.qualifierSuffix equalityRef == " (fmap_as_finite_support_equality)" do
    throwError "@[hol] fmap_as_finite_support_equality syntax regression"
  let duplicateEqualitySyntax ← `(attr| hol "cakeml/pancake/proofs/pan_globalsProofScript.sml" "res_var_FEMPTY"
    (fmap_as_finite_support_equality) (fmap_as_finite_support_equality))
  let duplicateEqualityRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute duplicateEqualitySyntax
      pure false
    catch _ => pure true
  unless duplicateEqualityRejected do
    throwError "@[hol] duplicate fmap_as_finite_support_equality qualifiers must be rejected"
  let conflictingEqualitySyntax ← `(attr| hol "cakeml/pancake/proofs/pan_globalsProofScript.sml" "res_var_FEMPTY"
    (fmap_as_finite_support_equality) (fmap_as_finite_support_equalities))
  let conflictingEqualityRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute conflictingEqualitySyntax
      pure false
    catch _ => pure true
  unless conflictingEqualityRejected do
    throwError "@[hol] fmap_as_finite_support_equality and fmap_as_finite_support_equalities must be mutually exclusive"
  let boundarySyntax ← `(attr| hol "cakeml/pancake/panLangScript.sml" "varname"
    (names_as_string := [name, generated]) (names_as_string_boundary := [generated]))
  let boundaryRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute boundarySyntax)
  unless boundaryRef.namesAsString == #["name", "generated"] &&
      boundaryRef.namesAsStringBoundary == #["generated"] &&
      HolRef.qualifierSuffix boundaryRef ==
        " (names_as_string := [name, generated]) (names_as_string_boundary := [generated])" do
    throwError "@[hol] names_as_string_boundary syntax regression"
  let duplicateSyntax ← `(attr| hol "cakeml/pancake/panLangScript.sml" "varname"
    (names_as_string := [name, name]))
  let duplicateRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute duplicateSyntax
      pure false
    catch _ => pure true
  unless duplicateRejected do
    throwError "@[hol] duplicate names_as_string identifiers must be rejected"
  let boundaryOutsideSyntax ← `(attr| hol "cakeml/pancake/panLangScript.sml" "varname"
    (names_as_string := [name]) (names_as_string_boundary := [generated]))
  let boundaryOutsideRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute boundaryOutsideSyntax
      pure false
    catch _ => pure true
  unless boundaryOutsideRejected do
    throwError "@[hol] boundary identifiers outside names_as_string must be rejected"
  let fmapSyntax ← `(attr| hol "cakeml/pancake/semantics/panSemScript.sml" "set_var_def"
    (fmap_as_finite_support := [locals, globals]))
  let fmapRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute fmapSyntax)
  unless fmapRef.fmapAsFiniteSupport == #["locals", "globals"] &&
      HolRef.qualifierSuffix fmapRef ==
        " (fmap_as_finite_support := [locals, globals])" do
    throwError "@[hol] fmap_as_finite_support syntax regression"
  let fmapFunctionSyntax ← `(attr| hol "cakeml/compiler/backend/semantics/wordSemScript.sml" "gc_fun_type"
    (fmap_as_finite_support_function := [argument_4, result_3]))
  let fmapFunctionRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute fmapFunctionSyntax)
  unless fmapFunctionRef.fmapAsFiniteSupportFunction == #["argument_4", "result_3"] &&
      HolRef.qualifierSuffix fmapFunctionRef ==
        " (fmap_as_finite_support_function := [argument_4, result_3])" do
    throwError "@[hol] fmap_as_finite_support_function syntax regression"
  let generaliseSyntax ← `(attr| hol "cakeml/compiler/inference/inferScript.sml" "generalise_def"
    (fmap_as_finite_support_parameter_tuple_result :=
      (map_parameter := subst) (result_component := component_2)))
  let generaliseRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute generaliseSyntax)
  unless generaliseRef.fmapAsFiniteSupportParameterTupleResult == #["subst", "component_2"] &&
      HolRef.qualifierSuffix generaliseRef ==
        " (fmap_as_finite_support_parameter_tuple_result := (map_parameter := subst) (result_component := component_2))" do
    throwError "@[hol] generalization map qualifier syntax regression"
  let lengthSyntax ← `(attr| hol "cakeml/compiler/inference/inferPropsScript.sml" "generalise_list_length"
    (fmap_as_finite_support_parameter_tuple_observations :=
      (map_parameters := [subst, out])
      (map_producer := Flapjack.Compiler.Inference.Infer.Generalise.generaliseListMap)
      (result_component := component_2)))
  let lengthRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute lengthSyntax)
  unless lengthRef.fmapAsFiniteSupportParameterTupleObservations == #["subst", "out",
      "Flapjack.Compiler.Inference.Infer.Generalise.generaliseListMap", "component_2"] &&
      HolRef.qualifierSuffix lengthRef ==
        " (fmap_as_finite_support_parameter_tuple_observations := (map_parameters := [subst, out]) (map_producer := Flapjack.Compiler.Inference.Infer.Generalise.generaliseListMap) (result_component := component_2))" do
    throwError "@[hol] generalization length qualifier syntax regression"
  let wrongLength ← `(attr| hol "cakeml/compiler/inference/inferPropsScript.sml" "generalise_list_length"
    (fmap_as_finite_support_parameter_tuple_observations :=
      (map_parameters := [out, subst])
      (map_producer := Flapjack.Compiler.Inference.Infer.Generalise.generaliseListMap)
      (result_component := component_2)))
  let wrongLengthRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute wrongLength
      pure false
    catch _ => pure true
  unless wrongLengthRejected do
    throwError "@[hol] wrong generalization length metadata must be rejected"
  let combinedLength ← `(attr| hol "cakeml/compiler/inference/inferPropsScript.sml" "generalise_list_length"
    (fmap_as_finite_support_parameter_tuple_observations :=
      (map_parameters := [subst, out])
      (map_producer := Flapjack.Compiler.Inference.Infer.Generalise.generaliseListMap)
      (result_component := component_2)) (words_as_type_indexed_bitvec))
  let combinedLengthRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute combinedLength
      pure false
    catch _ => pure true
  unless combinedLengthRejected do
    throwError "@[hol] generalization length qualifier cannot combine with other qualifiers"
  let submapSyntax ← `(attr| hol "cakeml/compiler/inference/inferPropsScript.sml" "infer_subst_submap"
    (fmap_as_finite_support_conjunct_universals := [type_s1, type_s2, list_s1, list_s2]))
  let submapRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute submapSyntax)
  unless submapRef.fmapAsFiniteSupportConjunctUniversals == #["type_s1", "type_s2", "list_s1", "list_s2"] &&
      HolRef.qualifierSuffix submapRef ==
        " (fmap_as_finite_support_conjunct_universals := [type_s1, type_s2, list_s1, list_s2])" do
    throwError "@[hol] conjunct-universal qualifier syntax regression"
  let wrongSubmap ← `(attr| hol "cakeml/compiler/inference/inferPropsScript.sml" "infer_subst_submap"
    (fmap_as_finite_support_conjunct_universals := [type_s1, type_s2, type_s1, type_s2]))
  let wrongSubmapRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute wrongSubmap
      pure false
    catch _ => pure true
  unless wrongSubmapRejected do
    throwError "@[hol] conjunct-universal qualifier must preserve four independent positions"
  let combinedSubmap ← `(attr| hol "cakeml/compiler/inference/inferPropsScript.sml" "infer_subst_submap"
    (fmap_as_finite_support_conjunct_universals := [type_s1, type_s2, list_s1, list_s2])
    (words_as_type_indexed_bitvec))
  let combinedSubmapRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute combinedSubmap
      pure false
    catch _ => pure true
  unless combinedSubmapRejected do
    throwError "@[hol] conjunct-universal qualifier cannot combine with another qualifier"
  let walkstarSyntax ← `(attr| hol "cakeml/compiler/inference/inferPropsScript.sml" "subst_infer_subst_swap"
    (fmap_as_finite_support_conjunct_universals := [type_s, list_s]))
  let walkstarRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute walkstarSyntax)
  unless walkstarRef.fmapAsFiniteSupportConjunctUniversals == #["type_s", "list_s"] &&
      HolRef.qualifierSuffix walkstarRef ==
        " (fmap_as_finite_support_conjunct_universals := [type_s, list_s])" do
    throwError "@[hol] walkstar conjunct-universal syntax regression"
  let wrongWalkstar ← `(attr| hol "cakeml/compiler/inference/inferPropsScript.sml" "subst_infer_subst_swap"
    (fmap_as_finite_support_conjunct_universals := [type_s, type_s]))
  let wrongWalkstarRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute wrongWalkstar
      pure false
    catch _ => pure true
  unless wrongWalkstarRejected do
    throwError "@[hol] walkstar qualifier must preserve independent map positions"
  let wrongGeneralise ← `(attr| hol "cakeml/compiler/inference/inferScript.sml" "generalise_def"
    (fmap_as_finite_support_parameter_tuple_result :=
      (map_parameter := subst) (result_component := component_1)))
  let combinedGeneralise ← `(attr| hol "cakeml/compiler/inference/inferScript.sml" "generalise_def"
    (fmap_as_finite_support_parameter_tuple_result :=
      (map_parameter := subst) (result_component := component_2)) (reals_as_rational_cuts))
  let duplicateGeneralise ← `(attr| hol "cakeml/compiler/inference/inferScript.sml" "generalise_def"
    (fmap_as_finite_support_parameter_tuple_result :=
      (map_parameter := subst) (result_component := component_2))
    (fmap_as_finite_support_parameter_tuple_result :=
      (map_parameter := subst) (result_component := component_2)))
  let wrongGeneraliseRef ← `(attr| hol "cakeml/compiler/inference/inferScript.sml" "infer_type_subst_def"
    (fmap_as_finite_support_parameter_tuple_result :=
      (map_parameter := subst) (result_component := component_2)))
  let numberedGeneralise ← `(attr| hol "cakeml/compiler/inference/inferScript.sml" "generalise_def" 151
    (fmap_as_finite_support_parameter_tuple_result :=
      (map_parameter := subst) (result_component := component_2)))
  for bad in #[wrongGeneralise, combinedGeneralise, duplicateGeneralise, wrongGeneraliseRef,
      numberedGeneralise] do
    let rejected ← Lean.Elab.Command.liftCoreM do
      try
        let _ ← parseHolRefAttribute bad
        pure false
      catch _ => pure true
    unless rejected do throwError "@[hol] generalization map qualifier must reject invalid metadata"
  let tupleSyntax ← `(attr| hol "cakeml/compiler/backend/proofs/data_to_word_memoryProofScript.sml" "v_inv_ck"
    (fmap_as_finite_support_tuple := [component_2, component_3]) (words_as_type_indexed_bitvec))
  let tupleRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute tupleSyntax)
  unless tupleRef.fmapAsFiniteSupportTuple == #["component_2", "component_3"] &&
      HolRef.qualifierSuffix tupleRef ==
        " (fmap_as_finite_support_tuple := [component_2, component_3]) (words_as_type_indexed_bitvec)" do
    throwError "@[hol] fmap_as_finite_support_tuple syntax regression"
  let unificationTupleSyntax ← `(attr| hol
    "HOL/examples/algorithms/unification/triangular/first-order/unifDefScript.sml" "WF_uR"
    (fmap_as_finite_support_tuple := [component_1]))
  let unificationTupleRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute unificationTupleSyntax)
  unless unificationTupleRef.fmapAsFiniteSupportTuple == #["component_1"] &&
      !unificationTupleRef.wordsAsTypeIndexedBitvec do
    throwError "@[hol] unification tuple syntax regression"
  let wrongUnificationTuple ← `(attr| hol
    "HOL/examples/algorithms/unification/triangular/first-order/unifDefScript.sml" "WF_uR"
    (fmap_as_finite_support_tuple := [component_2, component_3]) (words_as_type_indexed_bitvec))
  let wrongUnificationRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute wrongUnificationTuple
      pure false
    catch _ => pure true
  unless wrongUnificationRejected do
    throwError "@[hol] unification tuple must reject the value-context qualifier"
  let unificationTupleWords ← `(attr| hol
    "HOL/examples/algorithms/unification/triangular/first-order/unifDefScript.sml" "WF_uR"
    (fmap_as_finite_support_tuple := [component_1]) (words_as_type_indexed_bitvec))
  let unificationTupleWordsRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute unificationTupleWords
      pure false
    catch _ => pure true
  unless unificationTupleWordsRejected do
    throwError "@[hol] unification tuple must reject the word qualifier"
  let badTupleSyntax ← `(attr| hol "cakeml/compiler/backend/proofs/data_to_word_memoryProofScript.sml" "v_inv_ck"
    (fmap_as_finite_support_tuple := [component_2, component_2]) (words_as_type_indexed_bitvec))
  let badTupleRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute badTupleSyntax
      pure false
    catch _ => pure true
  unless badTupleRejected do
    throwError "@[hol] duplicate tuple map positions must be rejected"
  let conflictTupleSyntax ← `(attr| hol "cakeml/compiler/backend/proofs/data_to_word_memoryProofScript.sml" "v_inv_ck"
    (fmap_as_finite_support_tuple := [component_2, component_3])
    (fmap_as_finite_support_relation := [f]) (words_as_type_indexed_bitvec))
  let conflictTupleRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute conflictTupleSyntax
      pure false
    catch _ => pure true
  unless conflictTupleRejected do
    throwError "@[hol] tuple map and other map qualifiers must be mutually exclusive"
  let fmapHeterogeneousFunctionSyntax ← `(attr| hol "cakeml/pancake/semantics/panSemScript.sml" "lookup_code_def"
    (fmap_as_finite_support_heterogeneous_function := [argument_1, result_2]))
  let fmapHeterogeneousFunctionRef ← Lean.Elab.Command.liftCoreM
    (parseHolRefAttribute fmapHeterogeneousFunctionSyntax)
  unless fmapHeterogeneousFunctionRef.fmapAsFiniteSupportHeterogeneousFunction ==
      #["argument_1", "result_2"] &&
      HolRef.qualifierSuffix fmapHeterogeneousFunctionRef ==
        " (fmap_as_finite_support_heterogeneous_function := [argument_1, result_2])" do
    throwError "@[hol] fmap_as_finite_support_heterogeneous_function syntax regression"
  let fmapFunctionDuplicateSyntax ← `(attr| hol "cakeml/compiler/backend/semantics/wordSemScript.sml" "gc_fun_type"
    (fmap_as_finite_support_function := [argument_4, argument_4]))
  let fmapFunctionDuplicateRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute fmapFunctionDuplicateSyntax
      pure false
    catch _ => pure true
  unless fmapFunctionDuplicateRejected do
    throwError "@[hol] duplicate fmap_as_finite_support_function positions must be rejected"
  let fmapParametersSyntax ← `(attr| hol "cakeml/pancake/semantics/panSemScript.sml" "set_var_def"
    (fmap_as_finite_support_parameters := [fm, fm2]))
  let fmapParametersRef ← Lean.Elab.Command.liftCoreM
    (parseHolRefAttribute fmapParametersSyntax)
  unless fmapParametersRef.fmapAsFiniteSupportParameters == #["fm", "fm2"] &&
      HolRef.qualifierSuffix fmapParametersRef ==
        " (fmap_as_finite_support_parameters := [fm, fm2])" do
    throwError "@[hol] fmap_as_finite_support_parameters syntax regression"
  let parameterProductSyntax ← `(attr| hol
    "cakeml/compiler/backend/semantics/bvlSemScript.sml" "do_part_def"
    (fmap_as_finite_support_parameter_product_result :=
      (map_parameter := refs) (result_component := component_2)))
  let parameterProductRef ← Lean.Elab.Command.liftCoreM
    (parseHolRefAttribute parameterProductSyntax)
  unless parameterProductRef.fmapAsFiniteSupportParameterProductResult ==
      #["refs", "component_2"] &&
      HolRef.qualifierSuffix parameterProductRef ==
        (" (fmap_as_finite_support_parameter_product_result := " ++
          "(map_parameter := refs) (result_component := component_2))") do
    throwError "@[hol] fmap_as_finite_support_parameter_product_result syntax regression"
  let parameterStateSyntax ← `(attr| hol
    "cakeml/compiler/backend/semantics/closSemScript.sml" "initial_state_def"
    (fmap_as_finite_support_parameter_state := [code]))
  let parameterStateRef ← Lean.Elab.Command.liftCoreM
    (parseHolRefAttribute parameterStateSyntax)
  unless parameterStateRef.fmapAsFiniteSupportParameterState == #["code"] &&
      HolRef.qualifierSuffix parameterStateRef ==
        " (fmap_as_finite_support_parameter_state := [code])" do
    throwError "@[hol] fmap_as_finite_support_parameter_state syntax regression"
  let unusedLet := Expr.letE `ignored (.const ``Nat []) (.lit (.natVal 0))
    (.const ``True []) false
  let ignoredProblems ← Lean.Elab.Command.liftCoreM
    ((resultObservationProblems unusedLet #["Nat"]).run')
  unless ignoredProblems.size == 1 do
    throwError "@[hol] discarded let must not establish result producer dependency"
  let usedProblems ← Lean.Elab.Command.liftCoreM
    ((resultObservationProblems (.const ``True []) #["True"]).run')
  unless usedProblems.isEmpty do
    throwError "@[hol] actual elaborated result producer dependency must be retained"
  let observationSyntax ← `(attr| hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "to_fmap_key_set"
    (fmap_as_finite_support_result_observations := [BalancedMap.toFmap]))
  let observationRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute observationSyntax)
  unless observationRef.fmapAsFiniteSupportResultObservations == #["BalancedMap.toFmap"] &&
      HolRef.qualifierSuffix observationRef ==
        " (fmap_as_finite_support_result_observations := [BalancedMap.toFmap])" do
    throwError "@[hol] result observation syntax regression"
  let combinedSyntax ← `(attr| hol "cakeml/compiler/backend/proofs/clos_to_bvlProofScript.sml" "chain_exps_semantics"
    (fmap_as_finite_support_parameter_observations :=
      (map_parameters := [code]) (map_producers := [Flapjack.HolFiniteMapExact.alistToFmap])))
  let combinedRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute combinedSyntax)
  unless combinedRef.fmapAsFiniteSupportParameterObservations &&
      combinedRef.fmapAsFiniteSupportParameters == #["code"] &&
      combinedRef.fmapAsFiniteSupportResultObservations == #["Flapjack.HolFiniteMapExact.alistToFmap"] &&
      HolRef.qualifierSuffix combinedRef ==
        " (fmap_as_finite_support_parameter_observations := (map_parameters := [code]) (map_producers := [Flapjack.HolFiniteMapExact.alistToFmap]))" do
    throwError "@[hol] combined parameter observation syntax regression"
  let unionSyntax ← `(attr| hol "cakeml/compiler/backend/proofs/clos_callProofScript.sml" "FUNION_FEMPTY_FUPDATE_LIST"
    (fmap_as_finite_support_parameter_observations :=
      (map_parameters := [code]) (map_producers := [Flapjack.HolFiniteMapExact.union,
        Flapjack.HolFiniteMapExact.holEmpty, Flapjack.HolFiniteMapExact.holUpdateList])))
  let unionRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute unionSyntax)
  unless unionRef.fmapAsFiniteSupportParameterObservations &&
      unionRef.fmapAsFiniteSupportParameters == #["code"] &&
      unionRef.fmapAsFiniteSupportResultObservations.size == 3 do
    throwError "@[hol] union parameter observation syntax regression"
  let incompleteUnionSyntax ← `(attr| hol "cakeml/compiler/backend/proofs/clos_callProofScript.sml" "FUNION_FEMPTY_FUPDATE_LIST"
    (fmap_as_finite_support_parameter_observations :=
      (map_parameters := [code]) (map_producers := [Flapjack.HolFiniteMapExact.union,
        Flapjack.HolFiniteMapExact.holEmpty])))
  let incompleteUnionRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute incompleteUnionSyntax
      pure false
    catch _ => pure true
  unless incompleteUnionRejected do
    throwError "@[hol] union observations must name every reviewed producer"
  let callSyntax ← `(attr| hol "cakeml/compiler/backend/proofs/clos_to_bvlProofScript.sml" "semantics_cond_call_compile_inc"
    (fmap_as_finite_support_parameter_observations :=
      (map_parameters := [code]) (map_producers := [Flapjack.HolFiniteMapExact.holEmpty,
        Flapjack.HolFiniteMapExact.alistToFmap])))
  let callRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute callSyntax)
  unless callRef.fmapAsFiniteSupportParameterObservations &&
      callRef.fmapAsFiniteSupportParameters == #["code"] &&
      callRef.fmapAsFiniteSupportResultObservations.size == 2 do
    throwError "@[hol] conditional call parameter observation syntax regression"
  let incompleteCallSyntax ← `(attr| hol "cakeml/compiler/backend/proofs/clos_to_bvlProofScript.sml" "semantics_cond_call_compile_inc"
    (fmap_as_finite_support_parameter_observations :=
      (map_parameters := [code]) (map_producers := [Flapjack.HolFiniteMapExact.holEmpty])))
  let incompleteCallRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute incompleteCallSyntax
      pure false
    catch _ => pure true
  unless incompleteCallRejected do
    throwError "@[hol] conditional call observations must name both reviewed producers"
  let combinedConflictSyntax ← `(attr| hol "cakeml/compiler/backend/proofs/clos_to_bvlProofScript.sml" "chain_exps_semantics"
    (fmap_as_finite_support_parameter_observations :=
      (map_parameters := [code]) (map_producers := [Flapjack.HolFiniteMapExact.alistToFmap]))
    (fmap_as_finite_support_parameters := [extra]))
  let combinedConflictRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute combinedConflictSyntax
      pure false
    catch _ => pure true
  unless combinedConflictRejected do
    throwError "@[hol] combined parameter observations must reject other map qualifiers"
  let combinedWrongSourceSyntax ← `(attr| hol "cakeml/pancake/semantics/panSemScript.sml" "set_var_def"
    (fmap_as_finite_support_parameter_observations :=
      (map_parameters := [code]) (map_producers := [Flapjack.HolFiniteMapExact.alistToFmap])))
  let combinedWrongSourceRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute combinedWrongSourceSyntax
      pure false
    catch _ => pure true
  unless combinedWrongSourceRejected do
    throwError "@[hol] combined parameter observations must reject unreviewed source declarations"
  let duplicateObservationSyntax ← `(attr| hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "to_fmap_key_set"
    (fmap_as_finite_support_result_observations := [toFmap, toFmap]))
  let duplicateObservationRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute duplicateObservationSyntax
      pure false
    catch _ => pure true
  unless duplicateObservationRejected do
    throwError "@[hol] duplicate result observation producers must be rejected"
  let fmapExistentialsSyntax ← `(attr| hol "cakeml/pancake/proofs/crep_inlineProofScript.sml" "code_inl_rel_def"
    (fmap_as_finite_support_existentials := [inl_bag]))
  let fmapExistentialsRef ← Lean.Elab.Command.liftCoreM
    (parseHolRefAttribute fmapExistentialsSyntax)
  unless fmapExistentialsRef.fmapAsFiniteSupportExistentials == #["inl_bag"] &&
      HolRef.qualifierSuffix fmapExistentialsRef ==
        " (fmap_as_finite_support_existentials := [inl_bag])" do
    throwError "@[hol] fmap_as_finite_support_existentials syntax regression"
  let fmapDuplicateSyntax ← `(attr| hol "cakeml/pancake/semantics/panSemScript.sml" "set_var_def"
    (fmap_as_finite_support := [locals, locals]))
  let fmapDuplicateRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute fmapDuplicateSyntax
      pure false
    catch _ => pure true
  unless fmapDuplicateRejected do
    throwError "@[hol] duplicate fmap_as_finite_support fields must be rejected"
  let fmapResultSyntax ← `(attr| hol "cakeml/pancake/pan_to_crepScript.sml" "get_eids_from_decls_def"
    (fmap_as_finite_support_result))
  let fmapResultRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute fmapResultSyntax)
  unless fmapResultRef.fmapAsFiniteSupportResult && fmapResultRef.fmapAsFiniteSupport.isEmpty &&
      HolRef.qualifierSuffix fmapResultRef == " (fmap_as_finite_support_result)" do
    throwError "@[hol] fmap_as_finite_support_result syntax regression"
  let fmapRelationSyntax ← `(attr| hol "cakeml/pancake/proofs/pan_to_crepProofScript.sml" "state_rel_def"
    (fmap_as_finite_support_relation := [PanSemStateFiniteExact.globals, CrepSemHOLState.locals]))
  let fmapRelationRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute fmapRelationSyntax)
  unless fmapRelationRef.fmapAsFiniteSupportRelation.toList ==
      [("PanSemStateFiniteExact", "globals"), ("CrepSemHOLState", "locals")] &&
      HolRef.qualifierSuffix fmapRelationRef ==
        " (fmap_as_finite_support_relation := [PanSemStateFiniteExact.globals, CrepSemHOLState.locals])" do
    throwError "@[hol] fmap_as_finite_support_relation syntax regression"
  let fmapRelationDuplicateSyntax ← `(attr| hol "cakeml/pancake/proofs/pan_to_crepProofScript.sml" "state_rel_def"
    (fmap_as_finite_support_relation := [PanSemStateFiniteExact.globals, PanSemStateFiniteExact.globals]))
  let fmapRelationDuplicateRejected ← Lean.Elab.Command.liftCoreM do
    try
      let _ ← parseHolRefAttribute fmapRelationDuplicateSyntax
      pure false
    catch _ => pure true
  unless fmapRelationDuplicateRejected do
    throwError "@[hol] duplicate fmap_as_finite_support_relation entries must be rejected"
  let fmapRelationParameterSyntax ← `(attr| hol "cakeml/pancake/proofs/pan_to_crepProofScript.sml" "locals_rel_def"
    (fmap_as_finite_support_relation := [PanToCrepContextExact.vars, sourceLocals, targetLocals]))
  let fmapRelationParameterRef ← Lean.Elab.Command.liftCoreM (parseHolRefAttribute fmapRelationParameterSyntax)
  unless fmapRelationParameterRef.fmapAsFiniteSupportRelation.toList ==
      [("PanToCrepContextExact", "vars"), ("", "sourceLocals"), ("", "targetLocals")] &&
      HolRef.qualifierSuffix fmapRelationParameterRef ==
        " (fmap_as_finite_support_relation := [PanToCrepContextExact.vars, sourceLocals, targetLocals])" do
    throwError "@[hol] fmap_as_finite_support_relation bare-parameter syntax regression"
  let widthProblemsOf (stx : Syntax) : Lean.Elab.Command.CommandElabM (Array String) := do
    let type ← Lean.Elab.Command.liftTermElabM (Lean.Elab.Term.elabType stx)
    Lean.Elab.Command.liftCoreM (widthProblems type).run'
  let hasNeZero (message : String) : Bool := (message.splitOn "NeZero").length > 1
  let validWidth ← widthProblemsOf (← `(∀ {w : Nat} [NeZero w], BitVec w → True))
  unless validWidth.isEmpty do
    throwError "valid width binder was rejected: {validWidth}"
  let nestedWidth ← widthProblemsOf (← `((∀ {w : Nat} [NeZero w], BitVec w) → True))
  unless nestedWidth.isEmpty do
    throwError "nested width binder was rejected: {nestedWidth}"
  let literalWidth ← widthProblemsOf (← `(∀ [NeZero 5], BitVec 5 → True))
  unless literalWidth.any hasNeZero do
    throwError "literal NeZero argument was accepted: {literalWidth}"
  let compoundWidth ← widthProblemsOf (← `(∀ {w : Nat} [NeZero (w - w)], BitVec w → True))
  unless compoundWidth.any hasNeZero do
    throwError "compound NeZero argument was accepted: {compoundWidth}"
  let missingWidth ← widthProblemsOf (← `((u : Unit) → (m : Nat) → BitVec m → True))
  unless missingWidth.any hasNeZero do
    throwError "undischarged nested width was accepted: {missingWidth}"

/-- The HOL cross-reference attached to `declName`, if any. -/
def HolRef.get? (env : Environment) (declName : Name) : Option HolRef :=
  holRefAttribute.getParam? env declName

/-- Every declaration carrying `@[hol ...]` in the current environment, from the
    current module and from imported modules. -/
def HolRef.all (env : Environment) : Array (Name × HolRef) := Id.run do
  let mut result : Array (Name × HolRef) := #[]
  let (_, current) := holRefAttribute.ext.getState env
  result := current.foldl (fun acc declName ref => acc.push (declName, ref)) result
  for module in holRefAttribute.ext.toEnvExtension.getState env |>.importedEntries do
    for entry in module do
      result := result.push entry
  return result.qsort (fun left right => Name.lt left.1 right.1)

/-- `#hol_refs` prints every `@[hol]`-tagged declaration visible here as
    `<lean name>  <hol path>  <hol name> [:line]`. -/
syntax (name := holRefsCmd) "#hol_refs" : command

open Elab Command in
@[command_elab holRefsCmd] def elabHolRefs : CommandElab := fun _ => do
  let env ← getEnv
  for (declName, ref) in HolRef.all env do
    logInfo m!"{declName}  {ref.path}  {ref.name}{ref.line?.map (fun line => s!" :{line}") |>.getD ""}{HolRef.qualifierSuffix ref}"

end Flapjack
