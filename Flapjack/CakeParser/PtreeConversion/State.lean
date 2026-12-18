module

public import Flapjack.FiniteMap.Exact
public import Flapjack.NamespaceHOL
public import Flapjack.Basis.Pure.MlString

@[expose] public section

/-!
# Parse-context state for the CakeML parse-tree conversion

The `PCstate0` scope record and the small scope and fixity helpers of
`cakeml/semantics/cmlPtreeConversionScript.sml`.  These are the state that the
`ptree_*` converters thread through their `M` monad; the converters themselves
are ported separately.
-/

namespace Flapjack.CakeParser.PtreeConversion

open Flapjack.Basis.Pure.MlString Flapjack.NamespaceHOL

/-- Original `PCstate0`: one parse-context scope, holding the current fixities
and the constructor arities seen so far. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "PCstate0"
  (fmap_as_finite_support := [fixities, ctr_arities])]
structure PCstate0 where
  fixities : HolFiniteMapExact MlString (Option Nat)
  ctr_arities : HolFiniteMapExact (Ident MlString MlString) Nat

/-- Flapjack lookup-and-support view of a scope's two finite maps. -/
structure PCstate0Broad where
  fixitiesLookup : MlString → Option (Option Nat)
  fixitiesFiniteSupport :
    ∃ keys : List MlString, ∀ key, fixitiesLookup key ≠ none → key ∈ keys
  ctrAritiesLookup : Ident MlString MlString → Option Nat
  ctrAritiesFiniteSupport :
    ∃ keys : List (Ident MlString MlString),
      ∀ key, ctrAritiesLookup key ≠ none → key ∈ keys

namespace PCstate0Broad

/-- Forget the canonical wrappers while retaining their support certificates. -/
def toBroad (pc : PCstate0) : PCstate0Broad where
  fixitiesLookup := pc.fixities.lookup
  fixitiesFiniteSupport := pc.fixities.finiteSupport
  ctrAritiesLookup := pc.ctr_arities.lookup
  ctrAritiesFiniteSupport := pc.ctr_arities.finiteSupport

/-- Reconstruct the canonical scope from its lookup-and-support view. -/
def ofBroad (pc : PCstate0Broad) : PCstate0 where
  fixities := ⟨pc.fixitiesLookup, pc.fixitiesFiniteSupport⟩
  ctr_arities := ⟨pc.ctrAritiesLookup, pc.ctrAritiesFiniteSupport⟩

end PCstate0Broad

/-- The scope record's canonical finite-map representation has a two-way
lookup-and-support roundtrip with its broad view. -/
theorem holFmapAsFiniteSupportWitness :
    (∀ pc : PCstate0Broad, PCstate0Broad.toBroad (PCstate0Broad.ofBroad pc) = pc) ∧
    (∀ pc : PCstate0, PCstate0Broad.ofBroad (PCstate0Broad.toBroad pc) = pc) := by
  constructor
  · intro pc
    cases pc
    rfl
  · intro pc
    cases pc
    rfl

/-- HOL `M`: the scope stack to an optional result and the remaining stack. -/
abbrev PCStateM (α : Type) : Type := List PCstate0 → Option (α × List PCstate0)

/-- Original `empty_PCstate0_def`: a scope with no fixities and no arities. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "empty_PCstate0_def"
  (fmap_as_finite_support := [fixities, ctr_arities])]
def emptyPCstate0 : PCstate0 :=
  ⟨HolFiniteMapExact.empty, HolFiniteMapExact.empty⟩

/-- Original `mpushPC_scope_def`: push a fresh empty scope. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "mpushPC_scope_def"
  (fmap_as_finite_support := [fixities, ctr_arities])]
def mpushPCscope : List PCstate0 → Option (Unit × List PCstate0) :=
  fun pcs => some ((), emptyPCstate0 :: pcs)

/-- Original `fixity_lookup_def`: the innermost scope that records a fixity for
the name decides it; an explicit nonfix (`some none`) stops the search. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "fixity_lookup_def"
  (fmap_as_finite_support := [fixities])]
def fixityLookup (nm : MlString) : List PCstate0 → Option Nat
  | [] => none
  | pc :: rest =>
    match pc.fixities.lookup nm with
    | none => fixityLookup nm rest
    | some none => none
    | some r => r

/-- Original `mfixity_lookup_def`: the fixity lookup as a monadic action. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "mfixity_lookup_def"
  (fmap_as_finite_support := [fixities])]
def mfixityLookup (nm : MlString) : List PCstate0 → Option (Nat × List PCstate0) :=
  fun pcs => (fixityLookup nm pcs).map fun r => (r, pcs)

/-- Original `mFUPD_HD_def`: replace the head of a list. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "mFUPD_HD_def"]
def mFUPDHD {α : Type} (f : α → α) : List α → Option (Unit × List α)
  | [] => none
  | h :: t => some ((), f h :: t)

/-- Original `msetfix_def`: record a fixity in the head scope. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "msetfix_def"
  (fmap_as_finite_support := [fixities])]
def msetfix (nm : MlString) (fix : Option Nat) :
    List PCstate0 → Option (Unit × List PCstate0) :=
  mFUPDHD fun s0 : PCstate0 => { s0 with fixities := s0.fixities.update (nm, fix) }

/-- Original `mpop_anonscope_def`: drop the head scope. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "mpop_anonscope_def"]
def mpopAnonscope : PCStateM Unit
  | [] => none
  | _ :: t => some ((), t)

/-- Original `mpop_namedscope_def`: drop the head scope when another scope
remains. -/
@[hol "cakeml/semantics/cmlPtreeConversionScript.sml" "mpop_namedscope_def"]
def mpopNamedscope (_s : MlString) : PCStateM Unit
  | [] => none
  | [_] => none
  | _ :: next :: rest => some ((), next :: rest)

end Flapjack.CakeParser.PtreeConversion
