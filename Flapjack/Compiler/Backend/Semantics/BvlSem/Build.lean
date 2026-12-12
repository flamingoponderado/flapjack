module

public import Flapjack.Compiler.Backend.Semantics.BvlSem.State
public import Flapjack.Compiler.Backend.Semantics.NatListBounded
public import Flapjack.FiniteMap.BroadCodec
public import Mathlib.Data.Nat.Find

@[expose] public section

/-! BVL constant construction with the original least-fresh allocation rule. -/
namespace Flapjack.Compiler.Backend.BvlSem
open Flapjack.Basis.Pure.MlString

/-- A finite-support BVL reference map has an unallocated natural index. -/
theorem unusedRef_exists (refs : HolFiniteMapExact Nat (Ref Value)) :
    ∃ index, refs.lookup index = none :=
  holFiniteMapExact_exists_unused refs

/-- Least unallocated reference, matching HOL's LEAST over the map domain. -/
noncomputable def leastUnusedRef (refs : HolFiniteMapExact Nat (Ref Value)) : Nat := by
  classical
  exact Nat.find (unusedRef_exists refs)

/-- The chosen reference is unused. -/
theorem leastUnusedRef_unused (refs : HolFiniteMapExact Nat (Ref Value)) :
    refs.lookup (leastUnusedRef refs) = none := by
  classical
  exact Nat.find_spec (unusedRef_exists refs)

/-- Every smaller index is already allocated. -/
theorem leastUnusedRef_minimal (refs : HolFiniteMapExact Nat (Ref Value)) (index : Nat)
    (smaller : index < leastUnusedRef refs) : refs.lookup index ≠ none := by
  classical
  exact Nat.find_min (unusedRef_exists refs) smaller

/-- A free zero slot is the least unused reference. -/
theorem leastUnusedRef_eq_zero (refs : HolFiniteMapExact Nat (Ref Value))
    (free : refs.lookup 0 = none) : leastUnusedRef refs = 0 := by
  classical
  exact Nat.eq_zero_of_le_zero (Nat.find_min' (unusedRef_exists refs) free)

/-- A free index with every smaller index occupied is the chosen reference. -/
theorem leastUnusedRef_eq (refs : HolFiniteMapExact Nat (Ref Value)) (index : Nat)
    (free : refs.lookup index = none) (prior : ∀ n, n < index → refs.lookup n ≠ none) :
    leastUnusedRef refs = index := by
  classical
  have upper : leastUnusedRef refs ≤ index := Nat.find_min' (unusedRef_exists refs) free
  have lower : index ≤ leastUnusedRef refs := by
    by_contra h
    have occupied := prior (leastUnusedRef refs) (by omega)
    exact occupied (leastUnusedRef_unused refs)
  exact Nat.le_antisymm upper lower

/-- Canonical-map codec witness for the `do_part_def` reference parameter. -/
theorem holFmapAsFiniteSupportParamWitness_doPart_refs
    (refs : HolFiniteMapExact Nat (Ref Value)) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad refs)).lookup key = refs.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad refs)).finiteSupport = refs.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad refs) = refs := by
  cases refs
  exact ⟨rfl, rfl, rfl⟩

/-- The reference entries `do_build` allocates, in allocation order: one byte
array per string part, at the least unused index of the map built so far. The
value function never affects the returned map, so this raw lookup-level twin
of the source's `|+` chain depends only on the parts. -/
noncomputable def allocEntries :
    List ClosLang.ConstPart → HolFiniteMapExact Nat (Ref Value) → List (Nat × Ref Value)
  | [], _ => []
  | part :: rest, refs =>
    match part with
    | .str text =>
      let index := leastUnusedRef refs
      let value : Ref Value := .byteArray true text.explode
      (index, value) :: allocEntries rest (refs.updateEq (index, value))
    | _ => allocEntries rest refs

/-- Source-shaped `do_part`: strings allocate an immutable byte array at the
least unused reference. The reference input is the canonical finite-map
carrier and the product's second component is that same carrier, recorded by
`fmap_as_finite_support_parameter_product_result`. -/
@[hol "cakeml/compiler/backend/semantics/bvlSemScript.sml" "do_part_def"
  (fmap_as_finite_support_parameter_product_result :=
    (map_parameter := refs) (result_component := component_2))]
noncomputable def doPart (m : Nat → Value) (part : ClosLang.ConstPart)
    (refs : HolFiniteMapExact Nat (Ref Value)) : Value × HolFiniteMapExact Nat (Ref Value) :=
  match part with
  | .int i => (.number i, refs)
  | .w64 w => (.word64 w, refs)
  | .con tag indices => (.block tag (indices.map m), refs)
  | .str text =>
    let index := leastUnusedRef refs
    (.refPtr true index, refs.updateEq (index, .byteArray true text.explode))

/-- Canonical-map lookup witness for the returned `do_part` reference map. -/
theorem holFmapAsFiniteSupportResultWitness_doPart (m : Nat → Value)
    (part : ClosLang.ConstPart) (refs : HolFiniteMapExact Nat (Ref Value)) (key : Nat) :
    (doPart m part refs).2.lookup key
      = FUPDATE_LIST_HOL refs.lookup (allocEntries [part] refs) key := by
  cases part with
  | str text =>
    simp [doPart, allocEntries, HolFiniteMapExact.updateEq, FUPDATE_LIST_HOL]
  | int n => simp [doPart, allocEntries]
  | w64 w => simp [doPart, allocEntries]
  | con tag indices => simp [doPart, allocEntries]

/-- Source-shaped `do_build`: sequentially bind each constructed component. The
reference input and the product's second component are both the canonical
finite-map carrier, recorded by
`fmap_as_finite_support_parameter_product_result`. -/
@[hol "cakeml/compiler/backend/semantics/bvlSemScript.sml" "do_build_def"
  (fmap_as_finite_support_parameter_product_result :=
    (map_parameter := refs) (result_component := component_2))]
noncomputable def doBuild (m : Nat → Value) (i : Nat) (parts : List ClosLang.ConstPart)
    (refs : HolFiniteMapExact Nat (Ref Value)) :
    Value × HolFiniteMapExact Nat (Ref Value) :=
  match parts with
  | [] => (m (i - 1), refs)
  | part :: rest =>
    let (value, nextRefs) := doPart m part refs
    doBuild (fun key => if key = i then value else m key) (i + 1) rest nextRefs

/-- The built reference map is the input map with the allocated byte arrays
inserted, i.e. the source's `FOLDL (|+)` chain as a raw `FUPDATE_LIST`. -/
theorem doBuild_lookup_entries (m : Nat → Value) (i : Nat)
    (parts : List ClosLang.ConstPart) (refs : HolFiniteMapExact Nat (Ref Value))
    (key : Nat) :
    (doBuild m i parts refs).2.lookup key
      = FUPDATE_LIST_HOL refs.lookup (allocEntries parts refs) key := by
  induction parts generalizing m i refs key with
  | nil => simp [doBuild, allocEntries, FUPDATE_LIST_HOL]
  | cons part rest ih =>
    cases part with
    | str text =>
      simp [doBuild, doPart, allocEntries, HolFiniteMapExact.updateEq,
        FUPDATE_LIST_HOL_cons, ih]
    | int n => simp [doBuild, doPart, allocEntries, ih]
    | w64 w => simp [doBuild, doPart, allocEntries, ih]
    | con tag indices => simp [doBuild, doPart, allocEntries, ih]

/-- Canonical-map codec witness for the `do_build_def` reference parameter. -/
theorem holFmapAsFiniteSupportParamWitness_doBuild_refs
    (refs : HolFiniteMapExact Nat (Ref Value)) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad refs)).lookup key = refs.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad refs)).finiteSupport = refs.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad refs) = refs := by
  cases refs
  exact ⟨rfl, rfl, rfl⟩

/-- Canonical-map lookup witness for the returned `do_build` reference map. -/
theorem holFmapAsFiniteSupportResultWitness_doBuild (m : Nat → Value) (i : Nat)
    (parts : List ClosLang.ConstPart) (refs : HolFiniteMapExact Nat (Ref Value))
    (key : Nat) :
    (doBuild m i parts refs).2.lookup key
      = FUPDATE_LIST_HOL refs.lookup (allocEntries parts refs) key :=
  doBuild_lookup_entries m i parts refs key

/-- Source-shaped constant construction with the original zero-valued initial
map. The reference input and the product's second component are both the
canonical finite-map carrier. -/
@[hol "cakeml/compiler/backend/semantics/bvlSemScript.sml" "do_build_const_def"
  (fmap_as_finite_support_parameter_product_result :=
    (map_parameter := refs) (result_component := component_2))]
noncomputable def doBuildConst (parts : List ClosLang.ConstPart)
    (refs : HolFiniteMapExact Nat (Ref Value)) : Value × HolFiniteMapExact Nat (Ref Value) :=
  doBuild (fun _ => .number 0) 0 parts refs

/-- Canonical-map codec witness for the `do_build_const_def` reference parameter. -/
theorem holFmapAsFiniteSupportParamWitness_doBuildConst_refs
    (refs : HolFiniteMapExact Nat (Ref Value)) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad refs)).lookup key = refs.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad refs)).finiteSupport = refs.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad refs) = refs := by
  cases refs
  exact ⟨rfl, rfl, rfl⟩

/-- Canonical-map lookup witness for the returned `do_build_const` map. -/
theorem holFmapAsFiniteSupportResultWitness_doBuildConst
    (parts : List ClosLang.ConstPart) (refs : HolFiniteMapExact Nat (Ref Value)) (key : Nat) :
    (doBuildConst parts refs).2.lookup key
      = FUPDATE_LIST_HOL refs.lookup (allocEntries parts refs) key :=
  doBuild_lookup_entries (fun _ => .number 0) 0 parts refs key

end Flapjack.Compiler.Backend.BvlSem
