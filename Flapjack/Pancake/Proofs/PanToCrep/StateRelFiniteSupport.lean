module

public import Flapjack.FiniteMap
public import Flapjack.Pancake.Semantics.CrepSem.HOLState
public import Flapjack.Pancake.PanToCrep.ContextExact
public import Flapjack.Pancake.Semantics.PanProps
public import Flapjack.Pancake.Semantics.PanProps.EvaluateResultInvariant
public import Flapjack.Pancake.Semantics.PanSem.StateExactFiniteMap
public import Flapjack.Pancake.Semantics.PanCommonProps.FiniteMapExact
public import Flapjack.Pancake.Semantics.ShMemBytesBridge

@[expose] public section

/-!
Finite-support Pan-to-Crep relation infrastructure for the shape-invariant
proof path. The field types follow HOL `state_rel_def` and `locals_rel_def`:
`MlS`, `ValueHOL`, `ShapeHOL`, finite-support maps, and `CrepSemHOLState`.

These declarations are untagged relation support. Their conjunctions were
compared with HOL `state_rel_def` and `locals_rel_def` at
`pan_to_crepProofScript.sml:45-82`; the finite-map fields are now named through
their separate owning carriers, with same-module roundtrip witnesses for the
multi-carrier qualifier. The final theorem
`panToCrepFiniteEvaluateShapeInvariantRetInst` below now carries the reviewed
HOL tag. Its faithful `evaluate_is_wf_shape_invariant` prerequisite is tagged
in `PanProps/EvaluateResultInvariant.lean`; bead `flapjack-4ac.5.83` tracks
coordinator review of this completed theorem path.
-/

namespace Flapjack

open Flapjack.PanSemStateFiniteExact

open Flapjack.Pancake.PanLang
  (MlS ShapeHOL ExpHOL ProgHOL StructContextExact isWfShapeExactHOL)

/-- Flapjack-specific exact-map bound predicate for relation support. It
    has the same quantifiers and bounds as HOL `ctxt_max_def`
    (`pan_commonPropsScript.sml:11-15`): `0 ≤ n` and every slot from each
    lookup is at most `n`. `Nat` renders HOL `num`, and its map is the exact
    `PanToCrepContextExact.vars` field. -/
def ctxtMaxFiniteExact {κ β : Type}
    (n : Nat) (map : HolFiniteMapExact κ (β × List Nat)) : Prop :=
  0 ≤ n ∧ ∀ key shape slots, map.lookup key = some (shape, slots) →
    ∀ slot ∈ slots, slot ≤ n

/-- Flapjack-specific exact-map overlap predicate for relation support. It
    renders HOL `no_overlap_def` (`pan_commonPropsScript.sml:18-24`): each slot
    list is Nodup and no slot occurs in two distinct key lists. The existential
    shared-slot formulation is equivalent to HOL's negated `DISJOINT` on the
    two list sets. The map is `PanToCrepContextExact.vars`. -/
def noOverlapFiniteExact {κ β : Type}
    (map : HolFiniteMapExact κ (β × List Nat)) : Prop :=
  (∀ key shape slots, map.lookup key = some (shape, slots) → slots.Nodup) ∧
    ∀ key key' shape shape' slots slots',
      map.lookup key = some (shape, slots) →
      map.lookup key' = some (shape', slots') →
      (∃ slot, slot ∈ slots ∧ slot ∈ slots') → key = key'

/-- Exact port of HOL `no_overlap_wrap_rt_some_all_distinct`
    (`cakeml/pancake/proofs/pan_to_crepProofScript.sml:2461-2467`):
    `no_overlap fm /\ wrap_rt (FLOOKUP fm r) = SOME (vsh,ns) ==> ALL_DISTINCT ns`.
    HOL `no_overlap` becomes the exact-map renderer `noOverlapFiniteExact`,
    `FLOOKUP fm r` becomes `fm.lookup r`, `wrap_rt` becomes the tagged
    `wrapRtHOL`, and `ALL_DISTINCT ns` becomes `ns.Nodup`. The key type is HOL's
    polymorphic `'a` and the payload is the exact `ShapeHOL × List Nat`. The
    qualifier records the single bare finite-map parameter `fm`, whose reviewed
    canonical carrier is `HolFiniteMapExact`; the only representation difference
    is that finite-map carrier. The theorem is a symbolic normalization lemma
    (`wrap_rt` only drops the `(One,[])` slot), so no direct HOL-EVAL oracle row
    exists; the existing `wrap_rt` probe rows in
    `scripts/hol-probes/wrap_rt_probe.out` cover the definition only. -/
@[hol "cakeml/pancake/proofs/pan_to_crepProofScript.sml" "no_overlap_wrap_rt_some_all_distinct"
  (fmap_as_finite_support_relation := [fm])]
theorem noOverlapWrapRtSomeAllDistinctFiniteExact {κ : Type}
    (fm : HolFiniteMapExact κ (ShapeHOL × List Nat)) (r : κ)
    (vsh : ShapeHOL) (ns : List Nat)
    (hno : noOverlapFiniteExact fm)
    (hwrap : wrapRtHOL (fm.lookup r) = some (vsh, ns)) :
    ns.Nodup := by
  cases hlookup : fm.lookup r with
  | none => simp [wrapRtHOL, hlookup] at hwrap
  | some entry =>
      rcases entry with ⟨entryShape, entrySlots⟩
      have hnodup : entrySlots.Nodup := hno.1 r entryShape entrySlots hlookup
      cases entryShape <;> cases entrySlots <;>
        simp [wrapRtHOL, hlookup] at hwrap <;>
        rcases hwrap with ⟨_, hslots⟩ <;> simpa [← hslots] using hnodup

/-- Same-module canonical relation witness for the multi-carrier
    `fmap_as_finite_support_relation` qualifier. It forwards the canonical
    finite-support roundtrip of `PanSemStateFiniteExact`, the carrier owning the
    single finite-map field traversed by HOL `state_rel_def` (`globals`). -/
theorem holFmapAsFiniteSupportRelationWitness_PanSemStateFiniteExact
    {width : Nat} {σ : Type} [NeZero width] :
    (∀ (state : PanSemStateExact width σ) (h : state.FiniteSupport),
        (PanSemStateFiniteExact.ofExact state h).toExact = state) ∧
    (∀ state : PanSemStateFiniteExact width σ,
        PanSemStateFiniteExact.ofExact state.toExact state.toExact_finiteSupport = state) :=
  PanSemStateFiniteExact.holFmapAsFiniteSupportWitness

/-- Same-module canonical relation witness for the multi-carrier
    `fmap_as_finite_support_relation` qualifier. It forwards the canonical
    finite-support roundtrip of `PanToCrepContextExact`, the carrier owning the
    finite-map field traversed by HOL `locals_rel_def` (`vars`). -/
theorem holFmapAsFiniteSupportRelationWitness_PanToCrepContextExact
    {width : Nat} [NeZero width] (context : PanToCrepContextExact width) :
    PanToCrepContextExact.ofBroad (PanToCrepContextExact.toBroad context) = context :=
  PanToCrepContextExact.holFmapAsFiniteSupportWitness context

namespace PanToCrepStateRelFiniteSupport

/-- Local same-module witness for the canonical finite-support
`PanSemStateFiniteExact` carrier used by the `fmap_as_finite_support` qualified
port below (an imported witness may be re-exported as a local one). -/
theorem holFmapAsFiniteSupportWitness {width : Nat} {σ : Type} [NeZero width] :
    (∀ (state : PanSemStateExact width σ) (h : state.FiniteSupport),
        (PanSemStateFiniteExact.ofExact state h).toExact = state) ∧
    (∀ state : PanSemStateFiniteExact width σ,
        PanSemStateFiniteExact.ofExact state.toExact state.toExact_finiteSupport = state) :=
  PanSemStateFiniteExact.holFmapAsFiniteSupportWitness

end PanToCrepStateRelFiniteSupport

/-- Exact port of HOL `locals_id_update` (`pan_to_crepProofScript.sml:4054`).
The typed capture `locals_id_update_typed` gives
`∀(t :(α, β) panSem$state). t with locals := t.locals = t`; the record
identity holds on the finite-support state carrier with HOL's `locals`
finite map, and the only word use is the reviewed type-indexed `'a word`. -/
@[hol "cakeml/pancake/proofs/pan_to_crepProofScript.sml" "locals_id_update"
  (fmap_as_finite_support := [locals, globals, code, eshapes])
  (words_as_type_indexed_bitvec)]
theorem panToCrepLocalsUpdateId {width : Nat} {σ : Type} [NeZero width]
    (t : PanSemStateFiniteExact width σ) :
    { t with locals := t.locals } = t := rfl

/-- Exact port of HOL `state_rel_def`
    (`cakeml/pancake/proofs/pan_to_crepProofScript.sml:45-58`). `source.globals`
    is the only finite-map field of an exact state carrier that the relation
    traverses, and HOL asserts it is `FEMPTY`; the qualifier records exactly
    that field. The Crep target contributes no traversed finite-map field.
    Source/target words use `BitVec width` with `[NeZero width]`, and the FFI
    host is `σ : Type`; `words_as_type_indexed_bitvec` records only that
    carrier translation. -/
@[hol "cakeml/pancake/proofs/pan_to_crepProofScript.sml" "state_rel_def"
  (fmap_as_finite_support_relation := [PanSemStateFiniteExact.globals])
  (words_as_type_indexed_bitvec)]
def panToCrepStateRelFiniteExact {width : Nat} {σ : Type} [NeZero width]
    (source : PanSemStateFiniteExact width σ)
    (target : CrepSemHOLState width σ) : Prop :=
  source.memory = target.memory ∧
    source.memaddrs = target.memaddrs ∧
    source.shMemaddrs = target.shMemaddrs ∧
    source.structs = [] ∧
    source.globals.lookup = (fun _ => none) ∧
    source.clock = target.clock ∧
    source.be = target.be ∧
    source.ffi = target.ffi ∧
    source.baseAddr = target.baseAddr ∧
    source.topAddr = target.topAddr

/-- Flapjack-specific congruence support for the returned-byte ExtCall case of
    `pc_compile_correct`: `state_rel_def` gives equality of the source and
    target memory domains, so `write_bytearray_def` should produce equal memory
    functions after the same address/bytes/endian update. The two evaluators
    may carry separately synthesized `DecidablePred` instances for those
    equal domains. This lemma makes that proof-irrelevant decision argument
    explicit and proves that it cannot change the write result. It has no
    standalone HOL declaration; it is support for the `ExtCall` constructor
    proof, not a separately tagged port. -/
theorem panWriteBytearrayWord8HOL_domainCongr
    {width : Nat} [NeZero width]
    (address : RiscV.Word width) (bytes : List (BitVec 8))
    (memory : RiscV.Word width → HolWordLab width)
    (domainSource domainTarget : RiscV.Word width → Prop)
    (domainSourceDecidable : DecidablePred domainSource)
    (domainTargetDecidable : DecidablePred domainTarget)
    (bigEndian : Bool)
    (hdomain : domainSource = domainTarget) :
    @panWriteBytearrayWord8HOL width _ address bytes memory domainSource
        domainSourceDecidable bigEndian =
      @panWriteBytearrayWord8HOL width _ address bytes memory domainTarget
        domainTargetDecidable bigEndian := by
  subst domainTarget
  have hdec : domainSourceDecidable = domainTargetDecidable := by
    funext current
    exact Subsingleton.elim _ _
  subst domainTargetDecidable
  rfl

/-- Flapjack-specific preservation of the `state_rel_def` projection used by
    the ExtCall returned-byte proof. HOL `write_bytearray_def` updates the same
    memory in both states, while the Pan and Crep carriers may carry distinct
    decision procedures for equal memory domains. The domain-congruence lemma
    above aligns those writes; all other `state_rel_def` fields are unchanged,
    except that both FFI fields become `newFfi`. This is a proof helper for the
    ExtCall constructor case and has no standalone HOL declaration. -/
theorem panToCrepStateRelFiniteExact_writeBytearray
    {width : Nat} {σ : Type} [NeZero width]
    (source : PanSemStateFiniteExact width σ)
    (target : CrepSemHOLState width σ)
    (address : RiscV.Word width) (bytes : List (BitVec 8))
    (sourceDecidable : DecidablePred source.memaddrs)
    (targetDecidable : DecidablePred target.memaddrs)
    (newFfi : HolFfiState σ)
    (hstate : panToCrepStateRelFiniteExact source target) :
    panToCrepStateRelFiniteExact
      (PanSemStateFiniteExact.ofExact
        {source.toExact with
          memory := @panWriteBytearrayWord8HOL width _ address bytes source.memory
            source.memaddrs sourceDecidable source.be
          ffi := newFfi}
        (by simpa [PanSemStateExact.FiniteSupport] using source.toExact_finiteSupport))
      {target with
        memory := @panWriteBytearrayWord8HOL width _ address bytes target.memory
          target.memaddrs targetDecidable target.be
        ffi := newFfi} := by
  rcases hstate with ⟨hmemory, hmemaddrs, hshMemaddrs, hstructs, hglobals,
    hclock, hbe, _hffi, hbaseAddr, htopAddr⟩
  have hwriteDomain :
      @panWriteBytearrayWord8HOL width _ address bytes target.memory source.memaddrs
        sourceDecidable target.be =
      @panWriteBytearrayWord8HOL width _ address bytes target.memory target.memaddrs
        targetDecidable target.be :=
    panWriteBytearrayWord8HOL_domainCongr address bytes target.memory
      source.memaddrs target.memaddrs sourceDecidable targetDecidable target.be hmemaddrs
  simp [panToCrepStateRelFiniteExact, PanSemStateFiniteExact.ofExact,
    hwriteDomain, hmemory, hmemaddrs, hshMemaddrs, hstructs, hglobals,
    hclock, hbe, hbaseAddr, htopAddr]

/-- The `state_rel` conjunct of HOL `call_preserve_state_code_locals_rel`
    (`cakeml/pancake/proofs/pan_to_crepProofScript.sml:2355`) is preserved by
    the call-entry clock decrement and arbitrary replacement of the source
    and target locals. The source theorem's `state_rel_def` (`:45-58`) does not
    mention locals; its only clock condition is equality. Both HOL
    `dec_clock_def` declarations decrement equal clocks identically. This is
    only that one projected conjunct: the code, exception, and locals relation
    conjuncts are not established here, and this helper deliberately has no
    `@[hol]` tag for the full Call theorem. -/
theorem panToCrepCallStateRelFiniteExactLocalUpdate
    {width : Nat} {σ : Type} [NeZero width]
    (source : PanSemStateFiniteExact width σ)
    (target : CrepSemHOLState width σ)
    (sourceLocals : HolFiniteMapExact MlS (ValueHOL width))
    (targetLocals : HolFiniteMapExact Nat (HolWordLab width))
    (hstate : panToCrepStateRelFiniteExact source target) :
    panToCrepStateRelFiniteExact
      ({source.decClockHOLFinite with locals := sourceLocals})
      ({decClockCrepSemHOL target with locals := targetLocals}) := by
  rcases hstate with
    ⟨hmemory, hmemaddrs, hshmemaddrs, hstructs, hglobals, hclock,
      hbe, hffi, hbaseAddr, htopAddr⟩
  simp [panToCrepStateRelFiniteExact,
    PanSemStateFiniteExact.decClockHOLFinite, decClockCrepSemHOL,
    hmemory, hmemaddrs, hshmemaddrs, hstructs, hglobals, hclock,
    hbe, hffi, hbaseAddr, htopAddr]

/-- Exact port of HOL `locals_rel_def`
    (`cakeml/pancake/proofs/pan_to_crepProofScript.sml:71-78`). The relation
    traverses exactly three finite-map values: `context.vars` (the owning
    `PanToCrepContextExact` field) and the two standalone exact-map parameters
    `sourceLocals`/`targetLocals`, which the qualifier records as bare entries.
    The remaining HOL side conditions (`no_overlap`, `ctxt_max`, `shape_of`,
    `OPT_MMAP`, `flatten`, `is_wf_shape_nil`) are rendered clause-for-clause.
    `ValueHOL width` and `HolWordLab width` use the positive `BitVec width`
    model of HOL's type-indexed words, recorded by the word qualifier.
    The typed capture `locals_rel_def_typed`
    (`pan_to_crep_proof_typed_probe.out`) types the context at `β context` and
    both locals maps at `α`, so the context's word dimension is independent of
    the locals' word dimension (PR #1395 review finding 2). The relation binds
    them separately: `{ctxtWidth}` for the context's `eids` words and
    `{width}` for the source/target local values. -/
@[hol "cakeml/pancake/proofs/pan_to_crepProofScript.sml" "locals_rel_def"
  (fmap_as_finite_support_relation :=
    [PanToCrepContextExact.vars, sourceLocals, targetLocals])
  (words_as_type_indexed_bitvec)]
def panToCrepLocalsRelFiniteExact {width ctxtWidth : Nat} [NeZero width]
    [NeZero ctxtWidth]
    (context : PanToCrepContextExact ctxtWidth)
    (sourceLocals : HolFiniteMapExact MlS (ValueHOL width))
    (targetLocals : HolFiniteMapExact Nat (HolWordLab width)) : Prop :=
  noOverlapFiniteExact context.vars ∧
    ctxtMaxFiniteExact context.vmax context.vars ∧
    ∀ name value, sourceLocals.lookup name = some value →
      ∃ slots words,
        context.vars.lookup name = some (shapeOfHOLExact value, slots) ∧
        slots.mapM targetLocals.lookup = some words ∧
        flattenHOL value = words ∧
        isWfShapeExactHOL ([] : StructContextExact) (shapeOfHOLExact value) = true

/-- Flapjack-specific relation support for the exact shared-memory load/store
    write path (HOL `pc_compile_correct` ShMemLoad/ShMemStore use
    `locals_rel_lookup_ctxt` and `FLOOKUP_UPDATE`). Writing a word to a source
    local (`set_kvar Local` = `locals |+ (name, Val w)`) and to the matching
    single target Crep slot (`set_var` = `updateEq (crepName, w)`) preserves
    `panToCrepLocalsRelFiniteExact`, given that the context maps the Pan
    variable to exactly the singleton slot list `[crepName]`. It is a
    specialization of `panToCrepLocalsRelFiniteExact_setVar`
    (`PcCompileCorrect/Call.lean`) to the `One`-shaped word value written by
    the shared-memory primitives; it has no standalone HOL declaration because
    HOL proves this conjunction inline in the two cases. -/
theorem panToCrepLocalsRelFiniteExact_setVarWord {width : Nat} [NeZero width]
    (context : PanToCrepContextExact width)
    (sourceLocals : HolFiniteMapExact MlS (ValueHOL width))
    (targetLocals : HolFiniteMapExact Nat (HolWordLab width))
    (name : MlS) (crepName : Nat) (word : HolWordLab width)
    (hrel : panToCrepLocalsRelFiniteExact context sourceLocals targetLocals)
    (hvar : context.vars.lookup name = some (ShapeHOL.one, [crepName])) :
    panToCrepLocalsRelFiniteExact context (sourceLocals.update (name, .val word))
      (targetLocals.updateEq (crepName, word)) := by
  obtain ⟨hno, hmax, hlk⟩ := hrel
  refine ⟨hno, hmax, ?_⟩
  intro k w hk
  by_cases hkn : k = name
  · subst hkn
    have hwk : w = .val word := by
      have hsome : some (.val word) = some w := by
        simpa only [HolFiniteMapExact.lookup_update, FUPDATE,
          beq_self_eq_true, ite_true] using hk
      exact (Option.some.inj hsome).symm
    subst hwk
    refine ⟨[crepName], [word], ?_, ?_, ?_, ?_⟩
    · simpa only [shapeOfHOLExact] using hvar
    · simp only [List.mapM_cons, List.mapM_nil]
      have hkey : FUPDATE_HOL targetLocals.lookup (crepName, word) crepName = some word := by
        rw [show FUPDATE_HOL targetLocals.lookup (crepName, word) crepName =
            FLOOKUP (FUPDATE_HOL targetLocals.lookup (crepName, word)) crepName from rfl,
          FLOOKUP_FUPDATE_HOL, ite_eq_left rfl]
      rw [HolFiniteMapExact.lookup_updateEq, hkey]
      rfl
    · simp only [flattenHOL]
    · simpa only [shapeOfHOLExact] using
        Flapjack.Pancake.PanLang.isWfShapeExactHOL_one ([] : StructContextExact)
  · have hk' : sourceLocals.lookup k = some w := by
      have hne : (name == k) = false := by
        rw [beq_eq_false_iff_ne]
        exact fun h => hkn h.symm
      simpa only [HolFiniteMapExact.lookup_update, FUPDATE, hne, Bool.false_eq_true,
        ite_false] using hk
    obtain ⟨slots, words, hvk, hmm, hfl, hwfk⟩ := hlk k w hk'
    refine ⟨slots, words, hvk, ?_, hfl, hwfk⟩
    have hdisj : ∀ s ∈ slots, s ≠ crepName := by
      intro s hs hscrep
      exact hkn (hno.2 k name (shapeOfHOLExact w) ShapeHOL.one slots [crepName] hvk hvar
        ⟨s, hs, by simp [hscrep]⟩)
    have hmap : slots.mapM (targetLocals.updateEq (crepName, word)).lookup =
        slots.mapM targetLocals.lookup := by
      apply Flapjack.list_mapM_congr
      intro s hs
      rw [HolFiniteMapExact.lookup_updateEq]
      rw [show FUPDATE_HOL targetLocals.lookup (crepName, word) s =
        FLOOKUP (FUPDATE_HOL targetLocals.lookup (crepName, word)) s from rfl]
      rw [FLOOKUP_FUPDATE_HOL, ite_eq_right (hdisj s hs)]
      rfl
    rw [hmap]
    exact hmm

/-- Flapjack-specific bridge used by the `pc_compile_correct` `ShMemLoad`
    case: the exact Pan and Crep shared-memory load returns keep the Pan/Crep
    state and locals relations. Untagged relation support with no standalone
    HOL declaration (the HOL proof reasons inline). -/
theorem shMemLoadHOLFiniteExact_ret_corresponds {width : Nat} [NeZero width] {σ : Type}
    (source : PanSemStateFiniteExact width σ) [hsrc : DecidablePred source.shMemaddrs]
    (target : CrepSemHOLState width σ) [htgt : DecidablePred target.shMemaddrs]
    (ctxt : PanToCrepContextExact width) (destination : Nat) (name : MlS)
    (address : RiscV.Word width) (nb : Nat)
    (hstate : panToCrepStateRelFiniteExact source target)
    (hlocals : panToCrepLocalsRelFiniteExact ctxt source.locals target.locals)
    (hvar : ctxt.vars.lookup name = some (ShapeHOL.one, [destination]))
    {sourcePost : PanSemStateFiniteExact width σ} {targetPost : CrepSemHOLState width σ}
    (hsource : shMemLoadHOLFiniteExact (resultWidth := width) .local name address nb
      source = (none, sourcePost))
    (htarget : crepShMemLoadExactHOL destination address nb target = (none, targetPost)) :
    panToCrepStateRelFiniteExact sourcePost targetPost ∧
      panToCrepLocalsRelFiniteExact ctxt sourcePost.locals targetPost.locals := by
  obtain ⟨hmem, hmema, hshmema, hstructs, hglob, hclock, hbe, hffi, hbase, htop⟩ := hstate
  unfold shMemLoadHOLFiniteExact at hsource
  unfold crepShMemLoadExactHOL at htarget
  have finish : ∀ (newFfi : HolFfiState σ) (newBytes : List (BitVec 8)),
      sourcePost = setKvarFfiHOLFinite VarKind.local name
        (.val (.word (panWordOfBytesHOL false 0 newBytes))) source newFfi →
      targetPost = { CrepSemHOLState.setVar destination
          (.word (crepClockWordOfBytes (newBytes.map UInt8.ofBitVec))) target with
          ffi := newFfi } →
      panToCrepStateRelFiniteExact sourcePost targetPost ∧
        panToCrepLocalsRelFiniteExact ctxt sourcePost.locals targetPost.locals := by
    intro newFfi newBytes hs1 ht1
    have hdec := panWordOfBytesHOL_eq_crepClockWordOfBytes (width := width) newBytes
    refine ⟨?_, ?_⟩
    · rw [hs1, ht1]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [setKvarFfiHOLFinite, setKvarHOLFinite, setVarHOLFinite, CrepSemHOLState.setVar] using hmem
      · simpa only [setKvarFfiHOLFinite, setKvarHOLFinite, setVarHOLFinite, CrepSemHOLState.setVar] using hmema
      · simpa only [setKvarFfiHOLFinite, setKvarHOLFinite, setVarHOLFinite, CrepSemHOLState.setVar] using hshmema
      · simpa only [setKvarFfiHOLFinite, setKvarHOLFinite, setVarHOLFinite, CrepSemHOLState.setVar] using hstructs
      · simpa only [setKvarFfiHOLFinite, setKvarHOLFinite, setVarHOLFinite, CrepSemHOLState.setVar] using hglob
      · simpa only [setKvarFfiHOLFinite, setKvarHOLFinite, setVarHOLFinite,
          CrepSemHOLState.setVar] using hclock
      · simpa only [setKvarFfiHOLFinite, setKvarHOLFinite, setVarHOLFinite,
          CrepSemHOLState.setVar] using hbe
      · rfl
      · simpa only [setKvarFfiHOLFinite, setKvarHOLFinite, setVarHOLFinite,
          CrepSemHOLState.setVar] using hbase
      · simpa only [setKvarFfiHOLFinite, setKvarHOLFinite, setVarHOLFinite,
          CrepSemHOLState.setVar] using htop
    · rw [hs1, ht1]
      simp only [setKvarFfiHOLFinite, setKvarHOLFinite, setVarHOLFinite,
        CrepSemHOLState.setVar]
      rw [← hdec]
      exact panToCrepLocalsRelFiniteExact_setVarWord ctxt source.locals target.locals
        name destination (.word (panWordOfBytesHOL false 0 newBytes)) hlocals hvar
  by_cases hnb : nb = 0
  · rw [ite_eq_left hnb] at hsource
    by_cases hdom : source.shMemaddrs address
    · rw [ite_eq_left hdom] at hsource
      have hdomT : target.shMemaddrs address := by
        rw [← congrFun hshmema address]; exact hdom
      rw [ite_eq_left hnb, ite_eq_left hdomT] at htarget
      cases hcallS : callFFIHOL source.ffi (.sharedMem .mappedRead) [BitVec.ofNat 8 nb]
          (panWordToBytesHOL address false) with
      | final event => simp [hcallS] at hsource
      | ret newFfi newBytes =>
          simp only [hcallS] at hsource
          rw [show callFFIHOL target.ffi (.sharedMem .mappedRead) [BitVec.ofNat 8 nb]
              ((crepClockWordToBytes address).map UInt8.toBitVec) = .ret newFfi newBytes from by
            rw [← hffi, ← panWordToBytesHOL_eq_map_crepClockWordToBytes address]
            exact hcallS] at htarget
          simp only [] at htarget
          exact finish newFfi newBytes (Prod.mk.inj hsource).2.symm (Prod.mk.inj htarget).2.symm
    · rw [ite_eq_right hdom] at hsource; simp at hsource
  · rw [ite_eq_right hnb] at hsource
    by_cases hdom : source.shMemaddrs (panByteAlignHOL address)
    · rw [ite_eq_left hdom] at hsource
      have hdomT : target.shMemaddrs (panByteAlignHOL address) := by
        rw [← congrFun hshmema (panByteAlignHOL address)]; exact hdom
      rw [ite_eq_right hnb, ite_eq_left hdomT] at htarget
      cases hcallS : callFFIHOL source.ffi (.sharedMem .mappedRead) [BitVec.ofNat 8 nb]
          (panWordToBytesHOL address false) with
      | final event => simp [hcallS] at hsource
      | ret newFfi newBytes =>
          simp only [hcallS] at hsource
          rw [show callFFIHOL target.ffi (.sharedMem .mappedRead) [BitVec.ofNat 8 nb]
              ((crepClockWordToBytes address).map UInt8.toBitVec) = .ret newFfi newBytes from by
            rw [← hffi, ← panWordToBytesHOL_eq_map_crepClockWordToBytes address]
            exact hcallS] at htarget
          simp only [] at htarget
          exact finish newFfi newBytes (Prod.mk.inj hsource).2.symm (Prod.mk.inj htarget).2.symm
    · rw [ite_eq_right hdom] at hsource; simp at hsource

/-- Exact port of HOL `excp_rel_def`
    (`cakeml/pancake/proofs/pan_to_crepProofScript.sml:16-23`). Both maps are
    standalone exact finite-map parameters, so the qualifier records them as
    bare entries. The typed capture `excp_rel_def_typed`
    (`pan_to_crep_proof_typed_probe.out`) gives
    `ceids : α |-> β` and `seids : α |-> γ`: the key type and both value types
    are independent, so the Lean relation binds them generically (in use
    `α = MlS`, `β = BitVec width`, `γ = ShapeHOL`). HOL
    `FDOM seids = FDOM ceids` is rendered pointwise on the canonical
    `HolFiniteMapExact` lookup (equality of definedness), and `FLOOKUP` becomes
    `.lookup`. The source map's values are not related to the compiler's; only
    the domains and the injectivity of the compiler codes are asserted. -/
@[hol "cakeml/pancake/proofs/pan_to_crepProofScript.sml" "excp_rel_def"
  (fmap_as_finite_support_relation := [compilerCodes, sourceShapes])]
def panToCrepExcpRelFiniteExact {α β γ : Type}
    (compilerCodes : HolFiniteMapExact α β)
    (sourceShapes : HolFiniteMapExact α γ) : Prop :=
  (∀ key, (sourceShapes.lookup key).isSome =
    (compilerCodes.lookup key).isSome) ∧
    ∀ exception exception' code code',
      compilerCodes.lookup exception = some code →
      compilerCodes.lookup exception' = some code' →
      code = code' → exception = exception'

/-- The exact finite-support locals relation immediately supplies the literal
    `is_wf_shape_nil (shape_of v)` fact for every present source local. -/
theorem panToCrepLocalsRelFiniteExact_shapeProjection {width ctxtWidth : Nat}
    [NeZero width] [NeZero ctxtWidth]
    (context : PanToCrepContextExact ctxtWidth)
    (sourceLocals : HolFiniteMapExact MlS (ValueHOL width))
    (targetLocals : HolFiniteMapExact Nat (HolWordLab width))
    (name : MlS) (value : ValueHOL width)
    (hrel : panToCrepLocalsRelFiniteExact context sourceLocals targetLocals)
    (hlookup : sourceLocals.lookup name = some value) :
    isWfShapeExactHOL ([] : StructContextExact) (shapeOfHOLExact value) = true := by
  obtain ⟨slots, words, _hcontext, _hmapped, _hflatten, hwf⟩ :=
    hrel.2.2 name value hlookup
  exact hwf

/-- The value-level well-formedness fact is a separate bridge from the literal
    HOL `locals_rel` conjunct `is_wf_shape_nil (shape_of v)`. -/
theorem panToCrepLocalsRelFiniteExact_valueShapeProjection {width ctxtWidth : Nat}
    [NeZero width] [NeZero ctxtWidth]
    (context : PanToCrepContextExact ctxtWidth)
    (sourceLocals : HolFiniteMapExact MlS (ValueHOL width))
    (targetLocals : HolFiniteMapExact Nat (HolWordLab width))
    (name : MlS) (value : ValueHOL width)
    (hrel : panToCrepLocalsRelFiniteExact context sourceLocals targetLocals)
    (hlookup : sourceLocals.lookup name = some value) :
    isWfShapeValueHOLExact ([] : StructContextExact) value = true := by
  have hshape := panToCrepLocalsRelFiniteExact_shapeProjection
    context sourceLocals targetLocals name value hrel hlookup
  have hbridge := isWfShapeExactHOL_shapeOfHOLExact_eq_isWfShapeValueHOLExact_nil
    ([] : StructContextExact) rfl value
  rw [hbridge] at hshape
  exact hshape

/-- Exact port of HOL `locals_rel_wf_shape` at
    `pan_to_crepProofScript.sml:2345`: the single conjunctive premise
    `locals_rel ctxt lcl lcl' /\ FLOOKUP lcl nm = SOME v` implies
    `is_wf_shape_v_nil` for that value (capture `locals_rel_wf_shape_typed`,
    `pan_to_crep_proof_typed_probe.out:43`). The result is the exact
    value-level predicate; its finite-map translations are the three named
    carriers, and its word values use positive `BitVec width` as recorded by
    the word qualifier. HOL's context word dimension `α` is independent of the
    locals' `β`, so the statement binds `{ctxtWidth}` and `{width}` separately
    (PR #1395 review findings 2 and 3). -/
@[hol "cakeml/pancake/proofs/pan_to_crepProofScript.sml" "locals_rel_wf_shape" 2345
  (fmap_as_finite_support_relation :=
    [PanToCrepContextExact.vars, sourceLocals, targetLocals])
  (words_as_type_indexed_bitvec)]
theorem panToCrepLocalsRelWfShapeFiniteExact {width ctxtWidth : Nat} [NeZero width]
    [NeZero ctxtWidth]
    (context : PanToCrepContextExact ctxtWidth)
    (sourceLocals : HolFiniteMapExact MlS (ValueHOL width))
    (targetLocals : HolFiniteMapExact Nat (HolWordLab width))
    (name : MlS) (value : ValueHOL width)
    (h : panToCrepLocalsRelFiniteExact context sourceLocals targetLocals ∧
      sourceLocals.lookup name = some value) :
    isWfShapeValueHOLExact ([] : StructContextExact) value = true := by
  obtain ⟨hrel, hlookup⟩ := h
  exact panToCrepLocalsRelFiniteExact_valueShapeProjection
    context sourceLocals targetLocals name value hrel hlookup

/-- Untagged curried wrapper for callers that already hold the two premises
    separately. -/
theorem panToCrepLocalsRelWfShapeFiniteExact_curried {width ctxtWidth : Nat}
    [NeZero width] [NeZero ctxtWidth]
    (context : PanToCrepContextExact ctxtWidth)
    (sourceLocals : HolFiniteMapExact MlS (ValueHOL width))
    (targetLocals : HolFiniteMapExact Nat (HolWordLab width))
    (name : MlS) (value : ValueHOL width)
    (hrel : panToCrepLocalsRelFiniteExact context sourceLocals targetLocals)
    (hlookup : sourceLocals.lookup name = some value) :
    isWfShapeValueHOLExact ([] : StructContextExact) value = true :=
  panToCrepLocalsRelWfShapeFiniteExact context sourceLocals targetLocals
    name value ⟨hrel, hlookup⟩

/-- Exact port of HOL `locals_rel_lookup_ctxt`
    (`cakeml/pancake/proofs/pan_to_crepProofScript.sml:527-534`):
    `locals_rel ctxt lcl lcl' /\ FLOOKUP lcl vr = SOME v ==>
      ?ns. FLOOKUP ctxt.vars vr = SOME (shape_of v,ns) /\
        LENGTH ns = LENGTH (flatten v) /\
        OPT_MMAP (FLOOKUP lcl') ns = SOME (flatten v) /\
        is_wf_shape_nil (shape_of v)`.

    The relation traverses exactly the three finite-map values named by the
    qualifier: the owning `PanToCrepContextExact.vars` field and the two
    standalone exact-map parameters `sourceLocals`/`targetLocals` (bare
    entries). HOL `FLOOKUP` becomes `.lookup`, `OPT_MMAP` becomes
    `List.mapM`, `shape_of`/`flatten`/`is_wf_shape_nil` become
    `shapeOfHOLExact`/`flattenHOL`/`isWfShapeExactHOL []`, and `LENGTH` is
    `List.length`. The slot-length clause follows from the tagged HOL
    `opt_mmap_length_eq` applied to the relation's successful map.
    The typed capture `locals_rel_lookup_ctxt_typed`
    (`pan_to_crep_proof_typed_probe.out:42`) types the context at `α context`
    and the locals at `β`, and the premise is the single conjunction
    `locals_rel ctxt lcl lcl' /\ FLOOKUP lcl vr = SOME v`, so the statement
    binds `{ctxtWidth}` and `{width}` separately and takes that one premise
    (PR #1395 review findings 2 and 3). -/
@[hol "cakeml/pancake/proofs/pan_to_crepProofScript.sml" "locals_rel_lookup_ctxt"
  (fmap_as_finite_support_relation :=
    [PanToCrepContextExact.vars, sourceLocals, targetLocals])]
theorem panToCrepLocalsRelLookupCtxtFiniteExact {width ctxtWidth : Nat}
    [NeZero width] [NeZero ctxtWidth]
    (context : PanToCrepContextExact ctxtWidth)
    (sourceLocals : HolFiniteMapExact MlS (ValueHOL width))
    (targetLocals : HolFiniteMapExact Nat (HolWordLab width))
    (name : MlS) (value : ValueHOL width)
    (h : panToCrepLocalsRelFiniteExact context sourceLocals targetLocals ∧
      sourceLocals.lookup name = some value) :
    ∃ slots,
      context.vars.lookup name = some (shapeOfHOLExact value, slots) ∧
      slots.length = (flattenHOL value).length ∧
      slots.mapM targetLocals.lookup = some (flattenHOL value) ∧
      isWfShapeExactHOL ([] : StructContextExact) (shapeOfHOLExact value) = true := by
  obtain ⟨hrel, hlookup⟩ := h
  obtain ⟨slots, words, hcontext, hmap, hflatten, hwf⟩ :=
    hrel.2.2 name value hlookup
  refine ⟨slots, hcontext, ?_, ?_, hwf⟩
  · calc slots.length = words.length :=
        opt_mmap_length_eq slots targetLocals.lookup words hmap
      _ = (flattenHOL value).length := by rw [← hflatten]
  · rw [hmap, ← hflatten]

/-- Untagged curried wrapper for callers that already hold the two premises
    separately. -/
theorem panToCrepLocalsRelLookupCtxtFiniteExact_curried {width ctxtWidth : Nat}
    [NeZero width] [NeZero ctxtWidth]
    (context : PanToCrepContextExact ctxtWidth)
    (sourceLocals : HolFiniteMapExact MlS (ValueHOL width))
    (targetLocals : HolFiniteMapExact Nat (HolWordLab width))
    (name : MlS) (value : ValueHOL width)
    (hrel : panToCrepLocalsRelFiniteExact context sourceLocals targetLocals)
    (hlookup : sourceLocals.lookup name = some value) :
    ∃ slots,
      context.vars.lookup name = some (shapeOfHOLExact value, slots) ∧
      slots.length = (flattenHOL value).length ∧
      slots.mapM targetLocals.lookup = some (flattenHOL value) ∧
      isWfShapeExactHOL ([] : StructContextExact) (shapeOfHOLExact value) = true :=
  panToCrepLocalsRelLookupCtxtFiniteExact context sourceLocals targetLocals
    name value ⟨hrel, hlookup⟩

/-- Exact port of HOL `local_rel_gt_vmax_preserved`
    (`cakeml/pancake/proofs/pan_to_crepProofScript.sml:2245-2261`):
    `locals_rel ct l l' /\ ct.vmax < n ==> locals_rel ct l (l' |+ (n,v))`.
    The relation traverses exactly the same three finite-map values as the
    tagged `locals_rel_def` port: the owning `PanToCrepContextExact.vars` field
    and the standalone `sourceLocals`/`targetLocals` parameters. HOL `l' |+ (n,v)`
    is the equality-based `HolFiniteMapExact.updateEq`, and HOL's side-condition
    free conclusion is preserved: `ctxtMaxFiniteExact` bounds every source slot
    by `context.vmax`, so the strictly larger new slot `n` cannot occur in any
    source slot list and the target `List.mapM`/`OPT_MMAP` clause is unchanged
    pointwise. The typed capture `local_rel_gt_vmax_preserved_typed`
    (`pan_to_crep_proof_typed_probe.out:40`) types the context at `α context`
    and the locals at `β`, so the statement binds `{ctxtWidth}` and `{width}`
    separately and takes HOL's single conjunctive premise
    `locals_rel ct l l' /\ ct.vmax < n` (task 152 item 1). No hypotheses,
    quantifiers, side conditions, or conclusions are changed. -/
@[hol "cakeml/pancake/proofs/pan_to_crepProofScript.sml" "local_rel_gt_vmax_preserved"
  (fmap_as_finite_support_relation :=
    [PanToCrepContextExact.vars, sourceLocals, targetLocals])]
theorem panToCrepLocalRelGtVmaxPreservedFiniteExact {width ctxtWidth : Nat}
    [NeZero width] [NeZero ctxtWidth]
    (context : PanToCrepContextExact ctxtWidth)
    (sourceLocals : HolFiniteMapExact MlS (ValueHOL width))
    (targetLocals : HolFiniteMapExact Nat (HolWordLab width))
    (slot : Nat) (newValue : HolWordLab width)
    (h : panToCrepLocalsRelFiniteExact context sourceLocals targetLocals ∧
      context.vmax < slot) :
    panToCrepLocalsRelFiniteExact context sourceLocals
      (targetLocals.updateEq (slot, newValue)) := by
  obtain ⟨hrel, habove⟩ := h
  refine ⟨hrel.1, hrel.2.1, ?_⟩
  intro name value hlookup
  obtain ⟨slots, words, hcontext, hmap, hflatten, hwf⟩ :=
    hrel.2.2 name value hlookup
  refine ⟨slots, words, hcontext, ?_, hflatten, hwf⟩
  rw [← hmap]
  apply list_mapM_congr
  intro key hkey
  have hle : key ≤ context.vmax :=
    hrel.2.1.2 name (shapeOfHOLExact value) slots hcontext key hkey
  have hne : key ≠ slot := by
    intro he
    subst he
    exact Nat.not_lt_of_ge hle habove
  simp [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL, hne]

namespace CtxtMaxElLeqExact

/-- Canonical finite-map field witness for the imported exact context carrier
    `PanToCrepContextExact`, required by the `fmap_as_finite_support` qualifier
    on `ctxtMaxElLeqFiniteExact`. A fresh local namespace is used so the
    declaration name does not clash with the imported
    `PanToCrepContextExact.holFmapAsFiniteSupportWitness`; it forwards that
    roundtrip. Flapjack-only representation infrastructure; it is not a port of
    a HOL declaration. -/
theorem holFmapAsFiniteSupportWitness {width : Nat} [NeZero width]
    (context : PanToCrepContextExact width) :
    PanToCrepContextExact.ofBroad (PanToCrepContextExact.toBroad context) = context :=
  PanToCrepContextExact.holFmapAsFiniteSupportWitness context

end CtxtMaxElLeqExact

/-- Exact port of HOL `locals_rel_extend_new_var`
    (`cakeml/pancake/proofs/pan_to_crepProofScript.sml:4179-4225`):
    `!ct s t v x ns. locals_rel ct s t /\ is_wf_shape_nil (shape_of v) /\
      ALL_DISTINCT ns /\ (!x. MEM x ns ==> ct.vmax < x /\
        x <= ct.vmax + size_of_shape (shape_of v)) /\
      LENGTH ns = size_of_shape (shape_of v) ==>
      locals_rel (ct with <|vars := ct.vars |+ (x,(shape_of v,ns));
                            vmax := ct.vmax + size_of_shape (shape_of v)|>)
        (s |+ (x,v)) (t |++ ZIP (ns, flatten v))`.
    `|+` on the context and source maps is `update`, the `FUPDATE` port used by
    the exact compiler's DecCall context and by the Pan evaluator's `set_var`.
    `|++ ZIP` on the target is `updateListEq`, as in the Crep evaluator. The other
    helpers are the tagged exact ports. The relation qualifier names the context
    `vars` field and the standalone source/target locals. The typed capture
    `locals_rel_extend_new_var_typed` (`pan_to_crep_proof_typed_probe.out:36`)
    types the context at `α context` and the locals at `β`, so the statement
    binds `{ctxtWidth}` and `{width}` separately (task 152 item 1). -/
@[hol "cakeml/pancake/proofs/pan_to_crepProofScript.sml" "locals_rel_extend_new_var"
  (fmap_as_finite_support_relation := [PanToCrepContextExact.vars, s, t])
  (words_as_type_indexed_bitvec)]
theorem localsRelExtendNewVarHOL {width ctxtWidth : Nat} [NeZero width]
    [NeZero ctxtWidth] :
    ∀ (ct : PanToCrepContextExact ctxtWidth) (s : HolFiniteMapExact MlS (ValueHOL width))
      (t : HolFiniteMapExact Nat (HolWordLab width)) (v : ValueHOL width) (x : MlS)
      (ns : List Nat),
      panToCrepLocalsRelFiniteExact ct s t ∧
        isWfShapeExactHOL ([] : StructContextExact) (shapeOfHOLExact v) = true ∧
        ns.Nodup ∧
        (∀ y, y ∈ ns → ct.vmax < y ∧ y ≤ ct.vmax + Flapjack.Pancake.PanLang.sizeOfShapeHOL (shapeOfHOLExact v)) ∧
        ns.length = Flapjack.Pancake.PanLang.sizeOfShapeHOL (shapeOfHOLExact v) →
      panToCrepLocalsRelFiniteExact
        { ct with vars := ct.vars.update (x, (shapeOfHOLExact v, ns)),
                  vmax := ct.vmax + Flapjack.Pancake.PanLang.sizeOfShapeHOL (shapeOfHOLExact v) }
        (s.update (x, v)) (t.updateListEq (ns.zip (flattenHOL v))) := by
  intro ct s t v x ns ⟨hrel, hwf, hnd, hrange, hlen⟩
  obtain ⟨hno, hmax, hlk⟩ := hrel
  have hflen := flattenHOL_length_eq_sizeOfShapeHOL v hwf
  have hfun : (t.updateListEq (ns.zip (flattenHOL v))).lookup =
      fun key => FLOOKUP (FUPDATE_LIST t.lookup (ns.zip (flattenHOL v))) key := by
    funext key
    simp only [HolFiniteMapExact.lookup_updateListEq, FUPDATE_LIST_HOL_eq_FUPDATE_LIST, FLOOKUP]
  have hvars : ∀ k, (ct.vars.update (x, (shapeOfHOLExact v, ns))).lookup k =
      if k = x then some (shapeOfHOLExact v, ns) else ct.vars.lookup k := by
    intro k
    by_cases hk : k = x
    · simp [HolFiniteMapExact.lookup_update, FUPDATE, hk]
    · have hk2 : ¬ x = k := fun h => hk h.symm
      simp [HolFiniteMapExact.lookup_update, FUPDATE, hk, hk2]
  have hsrc : ∀ k, (s.update (x, v)).lookup k = if k = x then some v else s.lookup k := by
    intro k
    by_cases hk : k = x
    · simp [HolFiniteMapExact.lookup_update, FUPDATE, hk]
    · have hk2 : ¬ x = k := fun h => hk h.symm
      simp [HolFiniteMapExact.lookup_update, FUPDATE, hk, hk2]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro key shape slots h
      rw [hvars] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hnd
      · exact hno.1 key shape slots h
    · intro key key' shape shape' slots slots' h h' ⟨slot, hs, hs'⟩
      rw [hvars] at h h'
      by_cases hk : key = x <;> by_cases hk' : key' = x
      · rw [hk, hk']
      · rw [ite_eq_left hk] at h; rw [ite_eq_right hk'] at h'
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2] at hs
        have := hmax.2 key' shape' slots' h' slot hs'
        have := (hrange slot hs).1
        omega
      · rw [ite_eq_right hk] at h; rw [ite_eq_left hk'] at h'
        simp only [Option.some.injEq, Prod.mk.injEq] at h'
        rw [← h'.2] at hs'
        have := hmax.2 key shape slots h slot hs
        have := (hrange slot hs').1
        omega
      · rw [ite_eq_right hk] at h; rw [ite_eq_right hk'] at h'
        exact hno.2 key key' shape shape' slots slots' h h' ⟨slot, hs, hs'⟩
  · refine ⟨Nat.zero_le _, ?_⟩
    intro key shape slots h slot hslot
    simp only at h ⊢
    rw [hvars] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2] at hslot
      exact (hrange slot hslot).2
    · have := hmax.2 key shape slots h slot hslot
      omega
  · intro name value hl
    simp only
    rw [hsrc] at hl
    by_cases hk : name = x
    · rw [ite_eq_left hk] at hl
      simp only [Option.some.injEq] at hl
      subst hl; subst hk
      refine ⟨ns, flattenHOL v, by rw [hvars, ite_eq_left rfl], ?_, rfl, hwf⟩
      rw [hfun]
      exact opt_mmap_some_eq_zip_flookup ns t.lookup (flattenHOL v) hnd (by rw [hlen, hflen])
    · rw [ite_eq_right hk] at hl
      obtain ⟨slots, words, hv, hmm, hfl, hwfk⟩ := hlk name value hl
      refine ⟨slots, words, by rw [hvars, ite_eq_right hk]; exact hv, ?_, hfl, hwfk⟩
      have hdisj : ListDisjoint ns slots := by
        intro y hy hy'
        have := hmax.2 name _ slots hv y hy'
        have := (hrange y hy).1
        omega
      rw [hfun, opt_mmap_disj_zip_flookup ns t.lookup slots (flattenHOL v) hdisj
        (by rw [hlen, hflen])]
      simpa [FLOOKUP] using hmm

/-- Exact port of HOL `local_rel_le_zip_update_preserved`
    (`pan_to_crepProofScript.sml:2263-2285`): with ONE conjunctive premise
    `locals_rel ct l l' ∧ FLOOKUP l x = SOME v ∧
     FLOOKUP ct.vars x = SOME (sh,ns) ∧ shape_of v = shape_of v' ∧
     ALL_DISTINCT ns`, replacing the source local `x` by `v'` and updating the
    target slots `ns` with `flatten v'` preserves `locals_rel`. The typed
    capture `local_rel_le_zip_update_preserved_typed` leaves `ct`, `l`, `l'`,
    `x`, `v`, `sh`, `ns`, `v'` free in that order, so the statement binds them
    in HOL's order with the conjunction as one hypothesis. `|+` on the source
    is `update` (the FUPDATE port used by the neighbouring
    `locals_rel_extend_new_var`), `|++ ZIP` is `updateListEq (zip)`,
    `FLOOKUP` is `.lookup`, `shape_of`/`flatten` are `shapeOfHOLExact`/
    `flattenHOL` and `ALL_DISTINCT` is `Nodup`. The relation qualifier names the
    context `vars` field and the two standalone locals maps. -/
@[hol "cakeml/pancake/proofs/pan_to_crepProofScript.sml" "local_rel_le_zip_update_preserved"
  (fmap_as_finite_support_relation :=
    [PanToCrepContextExact.vars, sourceLocals, targetLocals])
  (words_as_type_indexed_bitvec)]
theorem panToCrepLocalRelLeZipUpdatePreservedFiniteExact {width ctxtWidth : Nat}
    [NeZero width] [NeZero ctxtWidth]
    (ct : PanToCrepContextExact ctxtWidth)
    (sourceLocals : HolFiniteMapExact MlS (ValueHOL width))
    (targetLocals : HolFiniteMapExact Nat (HolWordLab width))
    (x : MlS) (v : ValueHOL width) (sh : ShapeHOL) (ns : List Nat) (v' : ValueHOL width)
    (h : panToCrepLocalsRelFiniteExact ct sourceLocals targetLocals ∧
      sourceLocals.lookup x = some v ∧
      ct.vars.lookup x = some (sh, ns) ∧
      shapeOfHOLExact v = shapeOfHOLExact v' ∧
      ns.Nodup) :
    panToCrepLocalsRelFiniteExact ct (sourceLocals.update (x, v'))
      (targetLocals.updateListEq (ns.zip (flattenHOL v'))) := by
  obtain ⟨hrel, hlx, hvars, hshape, hnodup⟩ := h
  obtain ⟨hno, hmax, hlk⟩ := hrel
  obtain ⟨slotsX, wordsX, hvX, hmmX, hflX, hwfX⟩ := hlk x v hlx
  have hpairX : (shapeOfHOLExact v, slotsX) = (sh, ns) :=
    Option.some.inj (hvX.symm.trans hvars)
  have hshX : shapeOfHOLExact v = sh := (Prod.ext_iff.mp hpairX).1
  have hnsX : ns = slotsX := (Prod.ext_iff.mp hpairX).2.symm
  subst hnsX
  have hlenV : ns.length = (flattenHOL v).length := by
    rw [hflX]
    exact list_mapM_length targetLocals.lookup ns wordsX hmmX
  have hflenV := flattenHOL_length_eq_sizeOfShapeHOL v hwfX
  have hlenV' : ns.length = (flattenHOL v').length := by
    have hw := flattenHOL_length_eq_sizeOfShapeHOL v' (by
      rw [← hshape]
      exact hwfX)
    have hs : Flapjack.Pancake.PanLang.sizeOfShapeHOL (shapeOfHOLExact v') =
        Flapjack.Pancake.PanLang.sizeOfShapeHOL (shapeOfHOLExact v) := by
      rw [← hshape]
    omega
  have hsrc : ∀ k, (sourceLocals.update (x, v')).lookup k =
      if k = x then some v' else sourceLocals.lookup k := by
    intro k
    by_cases hk : k = x
    · simp [HolFiniteMapExact.lookup_update, FUPDATE, hk]
    · have hk2 : ¬ x = k := fun hh => hk hh.symm
      simp [HolFiniteMapExact.lookup_update, FUPDATE, hk, hk2]
  refine ⟨hno, hmax, ?_⟩
  intro name value hlook
  rw [hsrc] at hlook
  by_cases hk : name = x
  · rw [ite_eq_left hk] at hlook
    simp only [Option.some.injEq] at hlook
    subst hlook
    subst hk
    refine ⟨ns, flattenHOL v', ?_, ?_, rfl, ?_⟩
    · rw [hvars, ← hshX, hshape]
    · exact optMmapSomeEqZipFlookupExactHOL ns targetLocals (flattenHOL v')
        ⟨hnodup, hlenV'⟩
    · rw [← hshape]
      exact hwfX
  · rw [ite_eq_right hk] at hlook
    obtain ⟨slots, words, hv, hmm, hfl, hwfk⟩ := hlk name value hlook
    refine ⟨slots, words, hv, ?_, hfl, hwfk⟩
    have hdisj : ListDisjoint ns slots := by
      intro y hy hy'
      exact hk (hno.2 name x (shapeOfHOLExact value) sh slots ns hv hvars
        ⟨y, hy', hy⟩)
    rw [optMmapDisjZipFlookupExactHOL ns targetLocals slots (flattenHOL v')
      ⟨(distinctListsHol_eq_true_iff_listDisjoint ns slots).mpr hdisj, hlenV'⟩]
    exact hmm

/-- Exact port of HOL `ctxt_max_el_leq`
    (`cakeml/pancake/proofs/pan_to_crepProofScript.sml:1493-1503`):
    `ctxt_max ctxt.vmax ctxt.vars /\
      FLOOKUP ctxt.vars v = SOME (sh,ns) /\
      n < LENGTH ns ==> EL n ns <= ctxt.vmax`.

    The implicit HOL context `ctxt` is the Pan-to-Crep `context` record, whose
    `vars` field is the exact `PanToCrepContextExact.vars` field named by the
    `fmap_as_finite_support` qualifier (same-module witness
    `CtxtMaxElLeqExact.holFmapAsFiniteSupportWitness`); `vmax` is `Nat` (HOL
    `num`) and is not a finite-map field. HOL `ctxt_max` becomes the exact-carrier
    rendering `ctxtMaxFiniteExact` (the same predicate already used by the
    tagged `locals_rel_def`), HOL `FLOOKUP` becomes `.lookup`, `EL n ns` becomes
    the bounded `getElem` `slots[n]`, and `LENGTH`/`<=` become
    `List.length`/`≤`. The quantifiers, hypotheses, and conclusion keep HOL's
    shape. The imported width-indexed carrier `PanToCrepContextExact width` has
    `[NeZero width]` and `BitVec width` exception codes, so HOL's type-indexed
    `'a word` translation is recorded by the `(words_as_type_indexed_bitvec)`
    qualifier alongside the finite-support field qualifier. The proof is HOL's
    `rw [ctxt_max_def]` followed by instantiating the bound at `EL n ns` and
    using `EL_MEM`. No direct HOL-EVAL oracle row exists for this
    symbolic-index lemma (the bound proof is needed to select the element), so
    the kernel-checked instance in
    `Flapjack/Test/PanToCrepStateRelCarrierParity.lean` replays it concretely. -/
@[hol "cakeml/pancake/proofs/pan_to_crepProofScript.sml" "ctxt_max_el_leq" 1493
  (fmap_as_finite_support := [vars])
  (words_as_type_indexed_bitvec)]
theorem ctxtMaxElLeqFiniteExact {width : Nat} [NeZero width]
    (context : PanToCrepContextExact width) (v : MlS) (shape : ShapeHOL)
    (slots : List Nat) (n : Nat)
    (h : ctxtMaxFiniteExact context.vmax context.vars ∧
      context.vars.lookup v = some (shape, slots) ∧
      n < slots.length) :
    slots[n] ≤ context.vmax := by
  obtain ⟨hmax, hlookup, hindex⟩ := h
  exact hmax.2 v shape slots hlookup slots[n] (List.getElem_mem hindex)

/-- Exact port of HOL `state_rel_structs[local]`
    (`cakeml/pancake/proofs/pan_to_crepProofScript.sml:59-63`), the
    structural-context projection of `state_rel_def`. The relation qualifier
    records the same `PanSemStateFiniteExact.globals` translation as the parent
    relation (this projection does not read that field, but the tagged
    declaration is stated over the reviewed exact relation). The related source
    and target state carriers use positive `BitVec width` with `[NeZero width]`.
-/
@[hol "cakeml/pancake/proofs/pan_to_crepProofScript.sml" "state_rel_structs"
  (fmap_as_finite_support_relation := [PanSemStateFiniteExact.globals])
  (words_as_type_indexed_bitvec)]
theorem panToCrepStateRelFiniteExact_structs {width : Nat} {σ : Type}
    [NeZero width] (source : PanSemStateFiniteExact width σ)
    (target : CrepSemHOLState width σ)
    (hrel : panToCrepStateRelFiniteExact source target) :
    source.structs = [] := hrel.2.2.2.1

/-- Exact port of HOL `state_rel_globals[local]`
    (`cakeml/pancake/proofs/pan_to_crepProofScript.sml:65-69`), the globals
    projection of `state_rel_def`. HOL concludes `s.globals = FEMPTY`; the
    canonical `HolFiniteMapExact` translation renders `FEMPTY` pointwise as
    `lookup = fun _ => none`, exactly as in the tagged parent relation. The
    relation qualifier records the traversed `PanSemStateFiniteExact.globals`
    field. Its source and target state carriers use positive `BitVec width`
    with `[NeZero width]`. -/
@[hol "cakeml/pancake/proofs/pan_to_crepProofScript.sml" "state_rel_globals"
  (fmap_as_finite_support_relation := [PanSemStateFiniteExact.globals])
  (words_as_type_indexed_bitvec)]
theorem panToCrepStateRelFiniteExact_globals {width : Nat} {σ : Type}
    [NeZero width] (source : PanSemStateFiniteExact width σ)
    (target : CrepSemHOLState width σ)
    (hrel : panToCrepStateRelFiniteExact source target) :
    source.globals.lookup = (fun _ => none) := hrel.2.2.2.2.1

/-- The exact Pan-to-Crep relations provide the initial locals/globals shape
    hypotheses used by the PanSem evaluator invariant. -/
theorem panToCrepExactInitialShapeInvariant {width ctxtWidth : Nat} {σ : Type}
    [NeZero width] [NeZero ctxtWidth] (source : PanSemStateFiniteExact width σ)
    (target : CrepSemHOLState width σ)
    (targetLocals : HolFiniteMapExact Nat (HolWordLab width))
    (context : PanToCrepContextExact ctxtWidth)
    (hstate : panToCrepStateRelFiniteExact source target)
    (hlocals : panToCrepLocalsRelFiniteExact context source.locals targetLocals) :
    (∀ name value, source.locals.lookup name = some value →
      isWfShapeValueHOLExact source.structs value = true) ∧
    (∀ name value, source.globals.lookup name = some value →
      isWfShapeValueHOLExact source.structs value = true) := by
  constructor
  · intro name value hlookup
    have hshape := panToCrepLocalsRelWfShapeFiniteExact_curried
      context source.locals targetLocals name value hlocals hlookup
    have hstruct := panToCrepStateRelFiniteExact_structs source target hstate
    simpa [hstruct] using hshape
  · intro name value hlookup
    have hglobals : source.globals.lookup = (fun _ => none) := hstate.2.2.2.2.1
    rw [hglobals] at hlookup
    simp at hlookup

/-- Flapjack-specific call-entry invariant for HOL
    `evaluate_shape_invariant_ret_inst2` (`pan_to_crepProofScript.sml:3031-3044`).
    The successful exact `evalListHOLFinite` premise is HOL's
    `OPT_MMAP (eval s) argexps = SOME args`, and `hlookup` is the exact
    `lookup_code` result over the same finite-support code carrier. Existing
    `lookupCodeHOLExact_calleeLocalsWf` proves that the successful lookup binds
    only shape-valid locals; `panToCrepExactInitialShapeInvariant` supplies the
    source locals/globals facts from the exact `state_rel`/`locals_rel`
    premises. The conclusion is precisely the locals/globals invariant for
    `dec_clock s with locals := newlocals` used by the body evaluator. Lean's
    implicit decidability dictionary for `s.memaddrs` is implementation
    plumbing for `eval`; callers supply it classically, so it adds no
    proposition to the HOL premises. This is proof infrastructure rather than
    a standalone HOL declaration, so it has no `@[hol]` tag and does not assume
    any body-evaluation result. -/
theorem panToCrepCallEntryShapeInvariantFiniteExact {width : Nat} {ctxtWidth : Nat}
    {σ : Type} [NeZero width] [NeZero ctxtWidth]
    (source : PanSemStateFiniteExact width σ)
    [DecidablePred source.memaddrs]
    (target : CrepSemHOLState width σ)
    (targetLocals : HolFiniteMapExact Nat (HolWordLab width))
    (relationContext : PanToCrepContextExact ctxtWidth)
    (arguments : List (ExpHOL width)) (values : List (ValueHOL width))
    (fname : MlS) (body : ProgHOL width)
    (newlocals : HolFiniteMapExact MlS (ValueHOL width))
    (returnShape : ShapeHOL)
    (hstate : panToCrepStateRelFiniteExact source target)
    (hlocals : panToCrepLocalsRelFiniteExact relationContext
      source.locals targetLocals)
    (hargs : source.evalListHOLFinite arguments = some values)
    (hlookup : Flapjack.lookupCodeHOLExact source.code.lookup fname values =
      some (body, newlocals.lookup, returnShape)) :
    (∀ name value, newlocals.lookup name = some value →
      isWfShapeValueHOLExact source.structs value = true) ∧
    (∀ name value, source.globals.lookup name = some value →
      isWfShapeValueHOLExact source.structs value = true) := by
  have hinitial := panToCrepExactInitialShapeInvariant source target
    targetLocals relationContext hstate hlocals
  have hcallee := lookupCodeHOLExact_calleeLocalsWf source arguments values
    fname body newlocals.lookup returnShape hargs hlookup hinitial.1 hinitial.2
  exact ⟨hcallee, hinitial.2⟩

/-- Classical view of the exact finite `OPT_MMAP (eval s)` expression step.
    HOL has no decidability argument for address-set membership; classical
    choice supplies the Lean decision procedure internally so the use-site
    theorem does not gain a typeclass premise. This wrapper has no independent
    HOL declaration. -/
noncomputable def evalListHOLFiniteClassical {width : Nat} {σ : Type}
    [NeZero width] (source : PanSemStateFiniteExact width σ)
    (arguments : List (ExpHOL width)) : Option (List (ValueHOL width)) := by
  classical
  exact source.evalListHOLFinite arguments

/-- Exact port of HOL `opt_mmap_eval_is_wf_shape_v`
    (`cakeml/pancake/proofs/pan_to_crepProofScript.sml:2328-2343`):
    `OPT_MMAP (eval s) es = SOME vs /\ state_rel s t /\
      locals_rel ctxt s.locals t_locs ==> EVERY is_wf_shape_v_nil vs`.
    `OPT_MMAP (eval s)` is the exact list evaluator with the classical
    address-set decision (`evalListHOLFiniteClassical`), `EVERY` is list
    membership, and `is_wf_shape_v_nil` is `isWfShapeValueHOLExact ([] : StructContextExact)`. HOL's
    free variables `es vs s t ctxt t_locs` are the explicit binders, and the
    three premises keep HOL's conjunction order. The relation qualifier records
    the finite maps that `state_rel`/`locals_rel` traverse: the source
    `globals`, the context `vars`, the source locals, and the standalone target
    locals `tLocs`. HOL's `'a word`/`'ffi` are the positive-width `BitVec width`
    and `σ : Type` carriers (`words_as_type_indexed_bitvec`). The typed capture
    `opt_mmap_eval_is_wf_shape_v_typed` (`pan_to_crep_proof_typed_probe.out:38`)
    types the context at `γ context`, independent of the state's `α`, so the
    statement binds `{ctxtWidth}` separately (task 152 item 1). -/
@[hol "cakeml/pancake/proofs/pan_to_crepProofScript.sml" "opt_mmap_eval_is_wf_shape_v"
  (fmap_as_finite_support_relation := [PanSemStateFiniteExact.globals,
    PanSemStateFiniteExact.locals, PanToCrepContextExact.vars, tLocs])
  (words_as_type_indexed_bitvec)]
theorem optMmapEvalIsWfShapeVHOL {width ctxtWidth : Nat} {σ : Type} [NeZero width]
    [NeZero ctxtWidth]
    (es : List (ExpHOL width)) (vs : List (ValueHOL width))
    (s : PanSemStateFiniteExact width σ) (t : CrepSemHOLState width σ)
    (ctxt : PanToCrepContextExact ctxtWidth)
    (tLocs : HolFiniteMapExact Nat (HolWordLab width))
    (h : evalListHOLFiniteClassical s es = some vs ∧
      panToCrepStateRelFiniteExact s t ∧
      panToCrepLocalsRelFiniteExact ctxt s.locals tLocs) :
    ∀ v, v ∈ vs → isWfShapeValueHOLExact ([] : StructContextExact) v = true := by
  classical
  obtain ⟨heval, hstate, hlocals⟩ := h
  obtain ⟨hl, hg⟩ := panToCrepExactInitialShapeInvariant s t tLocs ctxt hstate hlocals
  have hstructs := panToCrepStateRelFiniteExact_structs s t hstate
  have hExact := evalHOLExact_isWfShapeValueHOLExact s.toExact
    (by simpa [PanSemStateFiniteExact.toExact] using hl)
    (by simpa [PanSemStateFiniteExact.toExact] using hg)
  have hlist : ∀ (es : List (ExpHOL width)) (vs : List (ValueHOL width)),
      evalListHOLExact s.toExact es = some vs →
      ∀ v, v ∈ vs → isWfShapeValueHOLExact s.structs v = true := by
    intro es
    induction es with
    | nil =>
        intro vs hvs v hv
        simp [evalListHOLExact] at hvs
        subst vs
        simp at hv
    | cons e rest ih =>
        intro vs hvs v hv
        cases hhead : evalHOLExact s.toExact e with
        | none => simp [evalListHOLExact, hhead] at hvs
        | some head =>
            cases htail : evalListHOLExact s.toExact rest with
            | none => simp [evalListHOLExact, hhead, htail] at hvs
            | some tail =>
                have hvs' : vs = head :: tail := by
                  simpa [evalListHOLExact, hhead, htail] using hvs.symm
                subst vs
                rcases List.mem_cons.mp hv with rfl | hmem
                · simpa [PanSemStateFiniteExact.toExact] using hExact e v hhead
                · exact ih tail htail v hmem
  intro v hv
  have := hlist es vs (by simpa [evalListHOLFiniteClassical,
    PanSemStateFiniteExact.evalListHOLFinite] using heval) v hv
  simpa [hstructs] using this

/-- FLAPJACK-SPECIFIC helper: HOL's `case v of Return retv => … | Exception eid exn
    => … | _ => T` conclusion of `evaluate_shape_invariant_ret_inst{,_2}` as a
    function of the result alone. Untagged curried wrappers state it through this
    definition so Lean does not generalise their premise hypotheses over the
    scrutinee; it is definitionally the tagged theorems' `match` and has no HOL
    declaration of its own. -/
def panSemResultShapeInvariantHOL {width : Nat} [NeZero width]
    (result : PanSemResultExact width) : Prop :=
  match result with
  | .returned value => isWfShapeValueHOLExact ([] : StructContextExact) value = true
  | .exception _ value => isWfShapeValueHOLExact ([] : StructContextExact) value = true
  | _ => True

/-- Exact-carrier assembly of HOL `evaluate_shape_invariant_ret_inst2`
    (`cakeml/pancake/proofs/pan_to_crepProofScript.sml:3031-3044`). The binders
    preserve HOL's argument evaluation, successful `lookup_code`, body
    evaluation from `dec_clock s` with `newlocals`, `state_rel`, and the
    pre-call `locals_rel`. In particular, the looked-up program `lookupBody`
    and the independently quantified evaluated `program` retain HOL's distinct
    binders. The call-entry helper derives the body-entry local/global shape
    facts from the lookup and input relations; the tagged finite
    `evaluate_is_wf_shape_invariant` theorem supplies the Return/Exception
    result conclusion. `MlS`, `ValueHOL`, `ShapeHOL`, `ProgHOL`, and the exact
    finite-support PanSem/context maps were compared with the HOL carriers.
    The classical expression-evaluation wrapper hides only Lean's membership
    decider plumbing. HOL's type-indexed words and FFI host use the positive
    `BitVec width` and universe-0 `σ : Type` carriers, recorded solely by
    `words_as_type_indexed_bitvec`; the typed capture
    `evaluate_shape_invariant_ret_inst2_typed`
    (`pan_to_crep_local_typed_probe.out:6`) types the context at `γ context`,
    independent of the state's `α`, so `{ctxtWidth}` is bound separately. The
    binders follow the capture's `s, argexps, args, fname, p, p2, newlocals,
    rsh, v, s', t, ctxt, t_locs` order, and the five premises are HOL's single
    conjunction in HOL's order (argument evaluation ∧ code lookup ∧ body
    evaluation ∧ state relation ∧ locals relation). The curried
    `panToCrepFiniteEvaluateShapeInvariantRetInst2_curried` is untagged
    convenience API for callers, not a HOL declaration. -/
@[hol "cakeml/pancake/proofs/pan_to_crepProofScript.sml" "evaluate_shape_invariant_ret_inst2"
  (fmap_as_finite_support_relation := [PanSemStateFiniteExact.locals,
    PanSemStateFiniteExact.globals, PanSemStateFiniteExact.code,
    PanSemStateFiniteExact.eshapes, PanToCrepContextExact.vars,
    targetLocals, newlocals])
  (words_as_type_indexed_bitvec)]
theorem panToCrepFiniteEvaluateShapeInvariantRetInst2 {width : Nat} {ctxtWidth : Nat}
    {σ : Type} [NeZero width] [NeZero ctxtWidth]
    (source : PanSemStateFiniteExact width σ)
    (arguments : List (ExpHOL width))
    (values : List (ValueHOL width))
    (fname : MlS) (program : ProgHOL width) (lookupBody : ProgHOL width)
    (newlocals : HolFiniteMapExact MlS (ValueHOL width))
    (returnShape : ShapeHOL)
    (result : PanSemResultExact width)
    (postState : PanSemStateFiniteExact width σ)
    (target : CrepSemHOLState width σ)
    (relationContext : PanToCrepContextExact ctxtWidth)
    (targetLocals : HolFiniteMapExact Nat (HolWordLab width)) :
    evalListHOLFiniteClassical source arguments = some values ∧
      Flapjack.lookupCodeHOLExact source.code.lookup fname values =
        some (lookupBody, newlocals.lookup, returnShape) ∧
      PanSemStateFiniteExact.evaluateHOLFiniteState
        ({source.decClockHOLFinite with locals := newlocals}) program =
          (some result, postState) ∧
      panToCrepStateRelFiniteExact source target ∧
      panToCrepLocalsRelFiniteExact relationContext source.locals targetLocals →
    match result with
    | .returned value => isWfShapeValueHOLExact ([] : StructContextExact) value = true
    | .exception _ value => isWfShapeValueHOLExact ([] : StructContextExact) value = true
    | _ => True := by
  classical
  intro ⟨hargs, hlookup, hbody, hstate, hlocals⟩
  have hargsFinite : source.evalListHOLFinite arguments = some values := by
    simpa [evalListHOLFiniteClassical] using hargs
  have hentry := panToCrepCallEntryShapeInvariantFiniteExact source target
    targetLocals relationContext arguments values fname lookupBody newlocals
    returnShape hstate hlocals hargsFinite hlookup
  let bodyEntry : PanSemStateFiniteExact width σ :=
    {source.decClockHOLFinite with locals := newlocals}
  let resultSource := PanPropsEvalStateFiniteExact.ofPanSemFinite bodyEntry
  let resultPost := PanPropsEvalStateFiniteExact.ofPanSemFinite postState
  have hsourceLocals : ∀ name value, resultSource.locals.lookup name = some value →
      isWfShapeValueHOLExact resultSource.structs value = true := by
    simpa [resultSource, bodyEntry, PanPropsEvalStateFiniteExact.ofPanSemFinite,
      PanPropsEvalStateFiniteExact.ofExact, PanSemStateFiniteExact.toExact,
      PanSemStateFiniteExact.decClockHOLFinite] using hentry.1
  have hsourceGlobals : ∀ name value, resultSource.globals.lookup name = some value →
      isWfShapeValueHOLExact resultSource.structs value = true := by
    simpa [resultSource, bodyEntry, PanPropsEvalStateFiniteExact.ofPanSemFinite,
      PanPropsEvalStateFiniteExact.ofExact, PanSemStateFiniteExact.toExact,
      PanSemStateFiniteExact.decClockHOLFinite] using hentry.2
  have hevalInvariant :
      PanPropsEvalStateFiniteExact.evaluateHOLFinitePair resultSource program =
        (some result, resultPost) := by
    simpa [PanPropsEvalStateFiniteExact.evaluateHOLFinitePair, resultSource, resultPost,
      bodyEntry] using congrArg
        (fun output : Option (PanSemResultExact width) × PanSemStateFiniteExact width σ =>
          (output.1, PanPropsEvalStateFiniteExact.ofPanSemFinite output.2)) hbody
  have hinvariant := evaluateIsWfShapeInvariantFiniteExact program resultSource
    (some result) resultPost hevalInvariant hsourceLocals hsourceGlobals
  have hresultWf : Flapjack.panSemResultHOLWf resultSource.structs (some result) := by
    simpa [resultSource, PanPropsEvalStateFiniteExact.ofPanSemFinite,
      PanPropsEvalStateFiniteExact.ofExact, PanSemStateFiniteExact.toExact] using hinvariant.2.2
  have hsourceStructs : resultSource.structs = [] := by
    simpa [resultSource, bodyEntry, PanPropsEvalStateFiniteExact.ofPanSemFinite,
      PanPropsEvalStateFiniteExact.ofExact, PanSemStateFiniteExact.toExact,
      PanSemStateFiniteExact.decClockHOLFinite] using
      panToCrepStateRelFiniteExact_structs source target hstate
  cases result with
  | returned value => simpa [Flapjack.panSemResultHOLWf, hsourceStructs] using hresultWf
  | exception _ value => simpa [Flapjack.panSemResultHOLWf, hsourceStructs] using hresultWf
  | _ => trivial

/-- Untagged curried API for the tagged
    `panToCrepFiniteEvaluateShapeInvariantRetInst2`. Production callers pass
    the five HOL premises separately; this convenience wrapper adds no HOL
    declaration, and the tagged statement keeps HOL's single conjunction
    premise and binder order. -/
theorem panToCrepFiniteEvaluateShapeInvariantRetInst2_curried {width : Nat}
    {ctxtWidth : Nat} {σ : Type} [NeZero width] [NeZero ctxtWidth]
    (arguments : List (ExpHOL width))
    (source : PanSemStateFiniteExact width σ)
    (fname : MlS) (values : List (ValueHOL width))
    (lookupBody : ProgHOL width)
    (newlocals : HolFiniteMapExact MlS (ValueHOL width))
    (returnShape : ShapeHOL) (program : ProgHOL width)
    (result : PanSemResultExact width)
    (postState : PanSemStateFiniteExact width σ)
    (target : CrepSemHOLState width σ)
    (relationContext : PanToCrepContextExact ctxtWidth)
    (targetLocals : HolFiniteMapExact Nat (HolWordLab width))
    (hargs : evalListHOLFiniteClassical source arguments = some values)
    (hlookup : Flapjack.lookupCodeHOLExact source.code.lookup fname values =
      some (lookupBody, newlocals.lookup, returnShape))
    (hbody : PanSemStateFiniteExact.evaluateHOLFiniteState
      ({source.decClockHOLFinite with locals := newlocals}) program =
        (some result, postState))
    (hstate : panToCrepStateRelFiniteExact source target)
    (hlocals : panToCrepLocalsRelFiniteExact relationContext
      source.locals targetLocals) :
    panSemResultShapeInvariantHOL result :=
  panToCrepFiniteEvaluateShapeInvariantRetInst2 source arguments values fname
    program lookupBody newlocals returnShape result postState target
    relationContext targetLocals ⟨hargs, hlookup, hbody, hstate, hlocals⟩

/-- Exact port of HOL `tlc_def`
    (`cakeml/pancake/proofs/pan_to_crepProofScript.sml:2317-2319`):
    `tlc ns args = FEMPTY |++ ZIP (ns, FLAT (MAP flatten args))`. The typed
    capture `tlc_def_typed` (`pan_to_crep_proof_typed_probe.out`) gives
    `ns : α list` and the result `α |-> β word_lab`, so the slot key type is
    independent of the word dimension; the Lean definition binds it generically
    (in use `α = Nat`) and values are `'a word_lab` (`HolWordLab width`), so the
    result carrier is the canonical finite-support
    `HolFiniteMapExact α (HolWordLab width)`; `|++` is the reviewed
    `HolFiniteMapExact.updateListEq` rendering of HOL `FUPDATE_LIST` (HOL `=`),
    and HOL `flatten` is the tagged `flattenHOL`. The standalone
    `fmap_as_finite_support_result` qualifier records only that finite-support
    representation; the same-module witness below states the unconditional
    lookup-level correspondence to the raw `FUPDATE_LIST_HOL` operation. -/
@[hol "cakeml/pancake/proofs/pan_to_crepProofScript.sml" "tlc_def"
  (fmap_as_finite_support_result)]
def tlcHOL {α : Type} [DecidableEq α] {width : Nat} [NeZero width] (slots : List α)
    (arguments : List (ValueHOL width)) : HolFiniteMapExact α (HolWordLab width) :=
  HolFiniteMapExact.updateListEq HolFiniteMapExact.empty
    (slots.zip ((arguments.map flattenHOL).flatten))

/-- Canonical standalone finite-map witness for `tlcHOL`: its `lookup` is
    exactly the HOL-shaped raw `FUPDATE_LIST_HOL` operation applied to the
    everywhere-undefined function, with no premises. -/
theorem holFmapAsFiniteSupportResultWitness_tlcHOL {α : Type} [DecidableEq α]
    {width : Nat} [NeZero width]
    (slots : List α) (arguments : List (ValueHOL width)) (key : α) :
    ((tlcHOL slots arguments : HolFiniteMapExact α (HolWordLab width))).lookup key =
      FUPDATE_LIST_HOL (fun _ => none)
        (slots.zip ((arguments.map flattenHOL).flatten)) key := rfl
/-- Finite-support view of the independent HOL `t_locs` map parameter. -/
abbrev PanToCrepTargetLocalsBroad (width : Nat) [NeZero width] :=
  Nat → Option (HolWordLab width)

/-- Forget the finite-support proof on HOL `t_locs` while retaining lookups. -/
def panToCrepTargetLocalsToBroad {width : Nat} [NeZero width]
    (locals : HolFiniteMapExact Nat (HolWordLab width)) :
    PanToCrepTargetLocalsBroad width := locals.lookup

/-- Rebuild HOL `t_locs` from its lookup function and finite-domain witness. -/
def panToCrepTargetLocalsOfBroad {width : Nat} [NeZero width]
    (locals : PanToCrepTargetLocalsBroad width)
    (finiteSupport : ∃ keys : List Nat, ∀ key, locals key ≠ none → key ∈ keys) :
    HolFiniteMapExact Nat (HolWordLab width) :=
  ⟨locals, finiteSupport⟩

/-- FLAPJACK-SPECIFIC carrier witness (not a HOL declaration): the theorem's
    independent finite-map parameter roundtrips through its lookup function
    and finite-domain witness. It is checked separately from the three state
    owners. -/
theorem holFmapParameterAsFiniteSupportWitness_panToCrepFiniteEvaluateShapeInvariantRetInst
    {width : Nat} [NeZero width]
    (locals : HolFiniteMapExact Nat (HolWordLab width)) :
    panToCrepTargetLocalsOfBroad (panToCrepTargetLocalsToBroad locals)
      locals.finiteSupport = locals := by
  cases locals
  rfl

/-- Owner structure for the independent finite-map parameter `t_locs`. -/
structure PanToCrepTargetLocalsExact (width : Nat) [NeZero width] where
  targetLocals : HolFiniteMapExact Nat (HolWordLab width)

/-- Project the independent `t_locs` carrier to its broad map representation. -/
def PanToCrepTargetLocalsExact.toBroad {width : Nat} [NeZero width]
    (locals : PanToCrepTargetLocalsExact width) : PanToCrepTargetLocalsBroad width :=
  panToCrepTargetLocalsToBroad locals.targetLocals

/-- Rebuild the canonical owner carrier from the broad map and support witness. -/
def PanToCrepTargetLocalsExact.ofBroad {width : Nat} [NeZero width]
    (locals : PanToCrepTargetLocalsBroad width)
    (finiteSupport : ∃ keys : List Nat, ∀ key, locals key ≠ none → key ∈ keys) :
    PanToCrepTargetLocalsExact width :=
  ⟨panToCrepTargetLocalsOfBroad locals finiteSupport⟩

/-- The independent map owner roundtrips through its broad counterpart. -/
theorem PanToCrepTargetLocalsExact.ofBroad_toBroad {width : Nat} [NeZero width]
    (locals : PanToCrepTargetLocalsExact width) :
    PanToCrepTargetLocalsExact.ofBroad locals.toBroad
      locals.targetLocals.finiteSupport = locals := by
  cases locals
  rfl

/-- Same-module multi-carrier witness for the exact `t_locs` finite-map field. -/
theorem holFmapAsFiniteSupportRelationWitness_PanToCrepTargetLocalsExact
    {width : Nat} [NeZero width] (locals : PanToCrepTargetLocalsExact width) :
    PanToCrepTargetLocalsExact.ofBroad locals.toBroad
      locals.targetLocals.finiteSupport = locals :=
  PanToCrepTargetLocalsExact.ofBroad_toBroad locals

/-- Same-module multi-carrier witness for CrepSem's finite-map fields. -/
theorem holFmapAsFiniteSupportRelationWitness_CrepSemHOLState
    {width : Nat} [NeZero width] {σ : Type} (state : CrepSemHOLState width σ) :
    CrepSemBroadState.ofBroad state.toBroad state.toBroad_finiteSupport = state :=
  CrepSemBroadState.ofBroad_toBroad state

/-- Source-reviewed port of HOL `evaluate_shape_invariant_ret_inst`
    (`pan_to_crepProofScript.sml:3016-3028`). The binders follow HOL's
    `p, s, v, s', t, ctxt, t_locs` order (`program`, `source`, `result`,
    `postState`, `target`, `relationContext`, `targetLocals`), and HOL's single
    conjunction premise is preserved in HOL's order: the successful `evaluate`
    result ∧ `state_rel` ∧ `locals_rel` (capture
    `evaluate_shape_invariant_ret_inst_typed`, `pan_to_crep_local_typed_probe.out:5`).
    The Return/Exception cases conclude the value-level rendering of
    `is_wf_shape_v_nil`. The curried `panToCrepFiniteEvaluateShapeInvariantRetInst_curried`
    is untagged convenience API for callers, not a HOL declaration.
    `state_rel_def` and `locals_rel_def` were compared at
    `pan_to_crepProofScript.sml:45-82`; `ctxt_max_def` and `no_overlap_def` at
    `pan_commonPropsScript.sml:11-24`. PanSem maps, context `vars`, and the
    independent HOL `t_locs` map use the named finite-support owners and their
    same-module roundtrip witnesses. `ValueHOL`, `PanSemResultExact`,
    `ProgHOL`, `ShapeHOL`, and `MlS` have exact constructor/field carriers, and
    `[NeZero width]` matches HOL's positive word dimension. The typed capture
    `evaluate_shape_invariant_ret_inst_typed` (`pan_to_crep_local_typed_probe.out:5`)
    types the context at `γ context`, independent of the state's `α`, so the
    statement binds `{ctxtWidth}` (with its own positivity) separately.

    The premise is semantically the successful-result clause of HOL
    `evaluate`, not merely a pair-shaped assumption. The wrapper is
    noncomputable only because classical choice supplies decidable membership
    procedures for `memaddrs` and `shMemaddrs`; these are implementation
    witnesses, not extra theorem premises. Its `getD (none, state)` fallback
    is unreachable by `evalPanSemRecursiveCallFiniteContext_total` and
    `evaluateHOLFinite_ne_none`. `evaluateHOLFiniteResult_eq_iff` proves that
    equality of this pair view is equivalent to a successful output of the
    assembly-marked evaluator. The 66-case
    `evalPanSemRecursiveCallFiniteContext_projection`, exposed through
    `evaluateHOLFinite_toExact`, then identifies that output and post-state
    with `evalPanSemRecursiveCallContextHOLExact` on the canonical `toExact`
    state. Its 21 recursive clauses were reviewed against HOL
    `evaluate_def` (`panSemScript.sml:556-761`); each nonrecursive clause calls
    the corresponding reviewed exact clause helper and reconstructs the
    finite-support post-state. The theorem tag therefore rests on the reviewed
    successful-evaluation semantics and the explicit finite-map translations;
    it does not tag the evaluator definition itself. Its word/FFI carrier
    translation uses `BitVec width` with `[NeZero width]` and `σ : Type`. -/
@[hol "cakeml/pancake/proofs/pan_to_crepProofScript.sml" "evaluate_shape_invariant_ret_inst"
  (fmap_as_finite_support_relation := [PanSemStateFiniteExact.locals,
    PanSemStateFiniteExact.globals, PanSemStateFiniteExact.code,
    PanSemStateFiniteExact.eshapes, PanToCrepContextExact.vars,
    PanToCrepTargetLocalsExact.targetLocals])
  (words_as_type_indexed_bitvec)]
theorem panToCrepFiniteEvaluateShapeInvariantRetInst {width : Nat} {ctxtWidth : Nat}
    {σ : Type} [NeZero width] [NeZero ctxtWidth]
    (program : ProgHOL width)
    (source : PanSemStateFiniteExact width σ)
    (result : PanSemResultExact width)
    (postState : PanSemStateFiniteExact width σ)
    (target : CrepSemHOLState width σ)
    (relationContext : PanToCrepContextExact ctxtWidth)
    (targetLocals : PanToCrepTargetLocalsExact width) :
    PanSemStateFiniteExact.evaluateHOLFiniteState source program =
        (some result, postState) ∧
      panToCrepStateRelFiniteExact source target ∧
      panToCrepLocalsRelFiniteExact relationContext source.locals
        targetLocals.targetLocals →
    match result with
    | .returned value =>
        isWfShapeValueHOLExact ([] : StructContextExact) value = true
    | .exception _ value =>
        isWfShapeValueHOLExact ([] : StructContextExact) value = true
    | _ => True := by
  classical
  intro ⟨heval, hstate, hlocals⟩
  let resultSource := PanPropsEvalStateFiniteExact.ofPanSemFinite source
  let resultPost := PanPropsEvalStateFiniteExact.ofPanSemFinite postState
  have hinitial := panToCrepExactInitialShapeInvariant
    source target targetLocals.targetLocals relationContext hstate hlocals
  have hsourceLocals := hinitial.1
  have hsourceGlobals := hinitial.2
  have hevalInvariant :
      PanPropsEvalStateFiniteExact.evaluateHOLFinitePair resultSource program =
        (some result, resultPost) := by
    have hmap := congrArg
      (fun output : Option (PanSemResultExact width) × PanSemStateFiniteExact width σ =>
        (output.1, PanPropsEvalStateFiniteExact.ofPanSemFinite output.2)) heval
    simpa [PanPropsEvalStateFiniteExact.evaluateHOLFinitePair, resultSource,
      resultPost] using hmap
  have hinvariant := evaluateIsWfShapeInvariantFiniteExact program resultSource
    (some result) resultPost hevalInvariant hsourceLocals hsourceGlobals
  have hstructs := panToCrepStateRelFiniteExact_structs
    source target hstate
  cases result with
  | returned value | exception _ value =>
      have hvalue : isWfShapeValueHOLExact source.structs value = true := by
        simpa [Flapjack.panSemResultHOLWf, resultSource,
          PanPropsEvalStateFiniteExact.ofPanSemFinite,
          PanPropsEvalStateFiniteExact.ofExact, PanSemStateFiniteExact.toExact] using
          hinvariant.2.2
      simpa [hstructs] using hvalue
  | _ => trivial

/-- Untagged curried API for the tagged
    `panToCrepFiniteEvaluateShapeInvariantRetInst`. It keeps the previous
    argument order for callers and adds no HOL declaration; the tagged
    statement follows HOL's `p, s, v, s', t, ctxt, t_locs` binder order and
    single conjunction premise. -/
theorem panToCrepFiniteEvaluateShapeInvariantRetInst_curried {width : Nat}
    {ctxtWidth : Nat} {σ : Type} [NeZero width] [NeZero ctxtWidth]
    (program : ProgHOL width)
    (source : PanSemStateFiniteExact width σ)
    (target : CrepSemHOLState width σ)
    (targetLocals : PanToCrepTargetLocalsExact width)
    (relationContext : PanToCrepContextExact ctxtWidth)
    (result : PanSemResultExact width)
    (postState : PanSemStateFiniteExact width σ)
    (hstate : panToCrepStateRelFiniteExact source target)
    (hlocals : panToCrepLocalsRelFiniteExact relationContext
      source.locals targetLocals.targetLocals)
    (heval : PanSemStateFiniteExact.evaluateHOLFiniteState source program =
      (some result, postState)) :
    panSemResultShapeInvariantHOL result :=
  panToCrepFiniteEvaluateShapeInvariantRetInst program source result postState
    target relationContext targetLocals ⟨heval, hstate, hlocals⟩

/-- Exact port of HOL `slc_def` (`cakeml/pancake/proofs/pan_to_crepProofScript.sml:2313-2315`):
    `slc vshs args = FEMPTY |++ ZIP (MAP FST vshs, args)`. The typed capture
    `slc_def_typed` (`pan_to_crep_proof_typed_probe.out`) gives
    `vshs :(α # γ) list`, `args :β list` and result `α |-> β`: the key type, the
    (phantom) shape type and the value type are independent, so the Lean
    definition binds them generically (in use the keys are the `varname`
    components `MlS` of the `(varname # shape)` pairs, `γ = ShapeHOL`, and the
    values are the `panSem$v` arguments `ValueHOL width`). The result is the
    canonical finite-support map over exact carriers. The
    `fmap_as_finite_support_result` qualifier records only that finite-support
    representation; the same-module witness below states the unconditional
    lookup-level correspondence to the raw `FUPDATE_LIST_HOL` operation. -/
@[hol "cakeml/pancake/proofs/pan_to_crepProofScript.sml" "slc_def"
  (fmap_as_finite_support_result)]
def slcHOL {α γ β : Type} [DecidableEq α] (variables : List (α × γ))
    (arguments : List β) : HolFiniteMapExact α β :=
  HolFiniteMapExact.updateListEq HolFiniteMapExact.empty
    ((variables.map Prod.fst).zip arguments)

/-- Canonical standalone finite-map witness for `slcHOL`: its `lookup` is
    exactly the HOL-shaped raw `FUPDATE_LIST_HOL` operation applied to the
    everywhere-undefined function, with no premises. -/
theorem holFmapAsFiniteSupportResultWitness_slcHOL {α γ β : Type} [DecidableEq α]
    (variables : List (α × γ)) (arguments : List β)
    (key : α) :
    ((slcHOL variables arguments : HolFiniteMapExact α β)).lookup key =
      FUPDATE_LIST_HOL (fun _ => none)
        ((variables.map Prod.fst).zip arguments) key := rfl

/-- Qualified exact port of HOL `slc_tlc_rw`
    (`cakeml/pancake/proofs/pan_to_crepProofScript.sml:2321-2326`):
    `FEMPTY |++ ZIP (MAP FST vsh,args) = slc vsh args ∧
     FEMPTY |++ ZIP (ns,FLAT (MAP flatten args)) = tlc ns args`.
    Both conjuncts state that the raw finite-map update on `FEMPTY` is
    definitionally the named `slc`/`tlc` constructor, matching
    `slcHOL`/`tlcHOL` clause-for-clause; the HOL finite maps are represented by
    the reviewed `HolFiniteMapExact` carrier. The typed capture
    `slc_tlc_rw_typed` (`pan_to_crep_proof_typed_probe.out`) gives four
    independent type variables (`α` key, `γ` shape, `β` word dimension, `δ`
    second key), so the Lean theorem binds the key and shape types generically
    (in use `α = MlS`, `γ = ShapeHOL`, `δ = Nat`, `β = width`).

    This is a theorem-level finite-map equality: its conclusion is a conjunction
    of two `HolFiniteMapExact` map equalities, so it carries the dedicated
    `(fmap_as_finite_support_equalities)` qualifier. Each conjunct is witnessed
    at the lookup level by a same-module checked theorem below
    (`holFmapAsFiniteSupportEqualityWitness_slcTlcRwHOL_1`/`_2`); neither witness
    mentions this theorem, so the qualification is genuine rather than an
    ignored-proof threading. -/
@[hol "cakeml/pancake/proofs/pan_to_crepProofScript.sml" "slc_tlc_rw"
  (fmap_as_finite_support_equalities)]
theorem slcTlcRwHOL {α γ δ : Type} [DecidableEq α] [DecidableEq δ]
    {width : Nat} [NeZero width]
    (variables : List (α × γ)) (slots : List δ)
    (arguments : List (ValueHOL width)) :
    (HolFiniteMapExact.updateListEq HolFiniteMapExact.empty
        ((variables.map Prod.fst).zip arguments) = slcHOL variables arguments) ∧
    (HolFiniteMapExact.updateListEq HolFiniteMapExact.empty
        (slots.zip ((arguments.map flattenHOL).flatten)) = tlcHOL slots arguments) := by
  constructor <;> rfl

/-- Lookup-level witness for the first `slc_tlc_rw` conjunct (the `slc` side). -/
theorem holFmapAsFiniteSupportEqualityWitness_slcTlcRwHOL_1 {α γ : Type} [DecidableEq α]
    {width : Nat} [NeZero width]
    (variables : List (α × γ)) (arguments : List (ValueHOL width)) (key : α) :
    (HolFiniteMapExact.updateListEq HolFiniteMapExact.empty
        ((variables.map Prod.fst).zip arguments)).lookup key =
      (slcHOL variables arguments).lookup key := rfl

/-- Lookup-level witness for the second `slc_tlc_rw` conjunct (the `tlc` side). -/
theorem holFmapAsFiniteSupportEqualityWitness_slcTlcRwHOL_2 {δ : Type} [DecidableEq δ]
    {width : Nat} [NeZero width]
    (slots : List δ) (arguments : List (ValueHOL width)) (key : δ) :
    (HolFiniteMapExact.updateListEq HolFiniteMapExact.empty
        (slots.zip ((arguments.map flattenHOL).flatten))).lookup key =
      (tlcHOL slots arguments).lookup key := rfl

end Flapjack
