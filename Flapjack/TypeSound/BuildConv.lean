module

public import Flapjack.TypeSound.Basic
public import Flapjack.TypeSysProps.TenvValExp
public import Flapjack.TypeSystemHOL.TypeNames
public import Flapjack.SemanticPrimitivesProps.Declarations

@[expose] public section

/-! Constructor application preserves typing. This is the counterpart of
`build_conv_type_sound` from `typeSoundScript.sml`; it needs the constructor
environment correspondence `type_env_conv_thm` and the arity check lemma
`do_con_check_build_conv`, so it lives in its own module. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.TypeSystemHOL Flapjack.Basis.Pure.MlString Flapjack.HolFiniteMapExact
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.TypeSoundInvariants
  Flapjack.TypeSysProps Flapjack.AstHOL Flapjack.SemanticPrimitivesProps

/-- Original `build_conv_type_sound` (`typeSoundScript.sml:1080`): building a
constructor value from type-checked arguments yields a value typed at the
instantiated constructor type. HOL's seven-conjunct premise is kept as one
hypothesis and its Bool-valued `EVERY` as a bounded universal. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "build_conv_type_sound"
  (fmap_as_finite_support_parameters := [ctMap, tenvS])]
theorem buildConv_type_sound
    (envC : Namespace ModN ConN (Nat × Stamp))
    (cn : Ident ModN ConN) (vs : List Value) (tvs : Nat) (ts : List SemanticT)
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (ts' : List SemanticT) (tn : TypeIdent)
    (tenvC : Namespace ModN ConN (List MlString × List SemanticT × TypeIdent))
    (tvs' : List MlString) (tenvE : TenvValExp) (l : Nat)
    (h : nsAll2 (typeCtor ctMap) envC tenvC ∧ doConCheck envC (some cn) l = true ∧
      numTvs tenvE = 0 ∧
      (∀ t ∈ ts', checkFreevars (numTvs (bindTvar tvs tenvE)) [] t = true) ∧
      tvs'.length = ts'.length ∧
      List.Forall₂ (TypeV tvs ctMap tenvS) vs
        (ts.map (typeSubst (typeSubstMap (tvs'.zip ts')))).reverse ∧
      nsLookup tenvC cn = some (tvs', ts, tn)) :
    ∃ v, buildConv envC (some cn) vs.reverse = some v ∧
      TypeV tvs ctMap tenvS v (.app ts' tn) := by
  obtain ⟨hall, hcheck, hnum, hfree, hlen, hvs, hlookup⟩ := h
  obtain ⟨stamp, henvLookup, hctorLookup⟩ :=
    (typeEnvConv_thm ctMap envC tenvC cn tvs' ts tn tn hall).1 hlookup
  obtain ⟨v, hbuild⟩ := doConCheck_buildConv envC (some cn) vs.reverse l hcheck
  have hvshape : v = .conv (some stamp) vs.reverse := by
    have hbuild' : buildConv envC (some cn) vs.reverse =
        some (.conv (some stamp) vs.reverse) := by
      simp [buildConv, henvLookup]
    rw [hbuild'] at hbuild
    exact (Option.some.inj hbuild).symm
  subst hvshape
  refine ⟨.conv (some stamp) vs.reverse, hbuild, ?_⟩
  have hb : numTvs (bindTvar tvs tenvE) = tvs := by
    rw [bindTvar_rewrites.2.1, hnum, Nat.add_zero]
  refine TypeV.constructor tvs ctMap tenvS vs.reverse tvs' stamp ts' ts tn ?_ ?_ ?_ hctorLookup
  · rw [List.all_eq_true]
    intro t ht
    simpa [hb] using hfree t ht
  · exact hlen
  · have hrev : List.Forall₂ (TypeV tvs ctMap tenvS) vs.reverse
        (ts.map (typeSubst (typeSubstMap (tvs'.zip ts')))) := by
      refine (List.forall₂_reverse_iff (R := TypeV tvs ctMap tenvS)
        (l₁ := vs.reverse) (l₂ := ts.map (typeSubst (typeSubstMap (tvs'.zip ts'))))).mp ?_
      simpa using hvs
    exact (typeVList_iff tvs ctMap tenvS vs.reverse
      (ts.map (typeSubst (typeSubstMap (tvs'.zip ts'))))).mpr hrev

/-- Canonical-map codec witness for `build_conv_type_sound`'s constructor map. -/
theorem holFmapAsFiniteSupportParamWitness_buildConv_type_sound_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport =
      ctMap := by
  cases ctMap
  rfl

/-- Canonical-map codec witness for `build_conv_type_sound`'s store typing. -/
theorem holFmapAsFiniteSupportParamWitness_buildConv_type_sound_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport =
      tenvS := by
  cases tenvS
  rfl

end Flapjack.TypeSound
