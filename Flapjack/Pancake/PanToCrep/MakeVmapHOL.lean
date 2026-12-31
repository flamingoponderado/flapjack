module

public import Flapjack.Pancake.PanLang.Shape
public import Flapjack.Pancake.Semantics.CrepSem.HOLState

@[expose] public section

/-!
The exact finite-map port of `pan_to_crep$make_vmap`.

HOL (`cakeml/pancake/pan_to_crepScript.sml:327-334`) is

```
make_vmap params =
  let pvars = MAP FST params;
      shs   = MAP SND params;
      ns    = GENLIST I (size_of_shape (Comb shs));
      cvars = ZIP (shs, with_shape shs ns) in
   FEMPTY |++ ZIP (pvars, cvars)
```

so it returns a HOL finite map `varname |-> (shape # num list)` directly. Its
exact Lean counterpart therefore uses the reviewed canonical finite-map carrier
`HolFiniteMapExact MlS (ShapeHOL × List Nat)`, over the faithful `MlS` and
`ShapeHOL` carriers, with `GENLIST I` = `List.range`, `with_shape` =
`withShapeHOL`, `size_of_shape` = `sizeOfShapeHOL`, and `|++` =
`HolFiniteMapExact.updateList` (matching raw `FUPDATE_LIST`). Because the result
is a finite map directly (not a field of an owning structure), the declaration
carries the standalone `fmap_as_finite_support_result` qualifier, justified by
the same-module lookup witness `holFmapAsFiniteSupportResultWitness_panToCrepMakeVmapHOLExact`
against the raw function-backed counterpart `panToCrepMakeVmapRaw`.

The executed pan-to-crep boundary builds its map with this exact definition:
`panToWordCompileProgHOL` → `compileProgDeclsHOLW` →
`compileToCrepExactHOLW` → `compFuncExactHOLW`. The `String`/`Shape`-keyed
`panToCrepMakeVmapHOL` in `Flapjack/Pancake/PanToCrep/Compile.lean` remains
only for the legacy compatibility definitions.
-/

namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL withShapeHOL sizeOfShapeHOL)

/-- Broad raw-function counterpart of `panToCrepMakeVmapHOLExact`: the same HOL `FEMPTY |++`
    construction as a raw `MlS → Option (ShapeHOL × List Nat)` lookup, with no
    finite-support guarantee. Flapjack-only infrastructure used as the broad
    side of the finite-support result witness. -/
def panToCrepMakeVmapRaw (params : List (MlS × ShapeHOL)) :
    MlS → Option (ShapeHOL × List Nat) :=
  let pvars := params.map Prod.fst
  let shs := params.map Prod.snd
  let ns := List.range (sizeOfShapeHOL (.comb shs))
  let cvars := shs.zip (withShapeHOL shs ns)
  FUPDATE_LIST (fun _ => none) (pvars.zip cvars)

/-- HOL `pan_to_crep$make_vmap_def`
    (`cakeml/pancake/pan_to_crepScript.sml:327-334`). `MAP FST`/`MAP SND` are
    `List.map Prod.fst`/`Prod.snd`, `GENLIST I n` is `List.range n`,
    `size_of_shape (Comb shs)` is `sizeOfShapeHOL (.comb shs)`, `with_shape` is
    the tagged `withShapeHOL`, and `FEMPTY |++` is `HolFiniteMapExact.updateList`
    over `HolFiniteMapExact.empty` (the `FUPDATE_LIST` fold, later duplicates
    winning).

    Tag withdrawn (task 149): the typed capture `make_vmap_def_typed`
    (`pan_to_crep_typed_probe.out`) gives `params :(α # shape) list` and result
    `α |-> shape # num list`, so HOL's variable-name type `α` is generic, while
    the Lean definition fixes it to `MlS`. Generalising the key would need
    `[BEq α] [LawfulBEq α]` for `HolFiniteMapExact.updateList`, whereas the
    accepted rendering of HOL equality on a generic key type is
    `[DecidableEq α]`, so this is the `α = MlS` instance, not an exact port. -/
def panToCrepMakeVmapHOLExact (params : List (MlS × ShapeHOL)) :
    HolFiniteMapExact MlS (ShapeHOL × List Nat) :=
  let pvars := params.map Prod.fst
  let shs := params.map Prod.snd
  let ns := List.range (sizeOfShapeHOL (.comb shs))
  let cvars := shs.zip (withShapeHOL shs ns)
  HolFiniteMapExact.updateList HolFiniteMapExact.empty (pvars.zip cvars)

/-- Standalone finite-map result witness for `panToCrepMakeVmapHOLExact`: its `lookup` is
    exactly the raw `FUPDATE_LIST`-backed HOL `make_vmap` lookup
    `panToCrepMakeVmapRaw`. Kernel-checked; the `fmap_as_finite_support_result` checker
    requires this declaration beside `panToCrepMakeVmapHOLExact`. -/
theorem holFmapAsFiniteSupportResultWitness_panToCrepMakeVmapHOLExact
    (params : List (MlS × ShapeHOL)) (key : MlS) :
    (panToCrepMakeVmapHOLExact params).lookup key = panToCrepMakeVmapRaw params key := by
  simp only [panToCrepMakeVmapHOLExact, panToCrepMakeVmapRaw, HolFiniteMapExact.lookup_updateList,
    HolFiniteMapExact.empty]

/-- Raw-function counterpart of the key-generic `pan_to_crep$make_vmap_def` port.
    It uses the `DecidableEq` equality fold over the same ordered entries. -/
def panToCrepMakeVmapRawGeneric {α : Type} [DecidableEq α]
    (params : List (α × ShapeHOL)) : α → Option (ShapeHOL × List Nat) :=
  let pvars := params.map Prod.fst
  let shs := params.map Prod.snd
  let ns := List.range (sizeOfShapeHOL (.comb shs))
  let cvars := shs.zip (withShapeHOL shs ns)
  FUPDATE_LIST_HOL (fun _ => none) (pvars.zip cvars)

/-- HOL `pan_to_crep$make_vmap_def` with HOL's generic key type `α`:
    `make_vmap params = FEMPTY |++ ZIP (MAP FST params, cvars)` on the canonical
    finite-support carrier, using `DecidableEq α` for HOL equality. This is the
    faithful generic port; the `MlS`-specialised `panToCrepMakeVmapHOLExact`
    remains for existing callers. Length note: HOL is 9 lines (327-335); Lean is
    the 8-line definition plus the 7-line raw helper and 6-line witness (21
    lines total, about 2.3x, disclosed over 2x). -/
@[hol "cakeml/pancake/pan_to_crepScript.sml" "make_vmap_def"
  (fmap_as_finite_support_result)]
def panToCrepMakeVmapExactHOL {α : Type} [DecidableEq α]
    (params : List (α × ShapeHOL)) :
    HolFiniteMapExact α (ShapeHOL × List Nat) :=
  let pvars := params.map Prod.fst
  let shs := params.map Prod.snd
  let ns := List.range (sizeOfShapeHOL (.comb shs))
  let cvars := shs.zip (withShapeHOL shs ns)
  HolFiniteMapExact.updateListEq HolFiniteMapExact.empty (pvars.zip cvars)

/-- Standalone finite-map result witness for the generic `make_vmap_def` port. -/
theorem holFmapAsFiniteSupportResultWitness_panToCrepMakeVmapExactHOL
    {α : Type} [DecidableEq α] (params : List (α × ShapeHOL)) (key : α) :
    (panToCrepMakeVmapExactHOL params).lookup key =
      panToCrepMakeVmapRawGeneric params key := by
  simp only [panToCrepMakeVmapExactHOL, panToCrepMakeVmapRawGeneric,
    HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty]

end Flapjack
