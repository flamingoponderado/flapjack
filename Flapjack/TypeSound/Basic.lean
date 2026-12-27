module

public import Flapjack.SemanticPrimitivesHOL.Operations
public import Flapjack.SemanticPrimitivesHOL.Control
public import Flapjack.TypeSystemHOL.Environments
public import Flapjack.AstHOL
public import Flapjack.TypeSoundInvariants.ValueTyping
public import Flapjack.TypeSysProps.TypingLists
public import Flapjack.TypeSysProps.Environment
public import Flapjack.TypeSysProps.ValueTypingSubst
public import Flapjack.NamespaceProps.AppendStandard
public import Flapjack.NamespaceProps.Sub
public import Flapjack.Pancake.Semantics.PanCommonProps.FiniteMapExact
public import Flapjack.FiniteMap.UnionExact
public import Flapjack.FiniteMap.SubmapExact
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Forall2
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order

@[expose] public section

/-! Basic lemmas of `cakeml/semantics/proofs/typeSoundScript.sml`. -/
namespace Flapjack.TypeSound

open Flapjack Flapjack.SemanticPrimitivesHOL Flapjack.TypeSystemHOL Flapjack.AstHOL
  Flapjack.Basis.Pure.MlString Flapjack.TypeSoundInvariants Flapjack.HolFiniteMapExact
  Flapjack.TypeSysProps

/-- Flapjack infrastructure: `LIST_REL` (Lean `List.Forall₂`) is closed under
    list append. HOL's `EVERY2_APPEND_suff` is not ported separately. -/
private theorem forall₂_append {α β : Type} {R : α → β → Prop} {l1 m1 : List α}
    {l2 m2 : List β} (h1 : List.Forall₂ R l1 l2) (h2 : List.Forall₂ R m1 m2) :
    List.Forall₂ R (l1 ++ m1) (l2 ++ m2) := by
  induction h1 with
  | nil => simpa using h2
  | cons hc _ ih => exact List.Forall₂.cons hc ih

/-- Original `list_rel_flat` (`typeSoundScript.sml:34`): a relation holds
    pointwise between two lists of lists exactly when it holds between their
    flattened lists. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "list_rel_flat"]
theorem listRelFlat {α β : Type} (R : α → β → Prop) :
    ∀ (l1 : List (List α)) (l2 : List (List β)),
      List.Forall₂ (List.Forall₂ R) l1 l2 →
      List.Forall₂ R l1.flatten l2.flatten := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 h
    cases h
    simp
  | cons x xs ih =>
    intro l2 h
    cases h with
    | cons hx hxs =>
      simp only [List.flatten_cons]
      exact forall₂_append hx (ih _ hxs)

/-- Original `disjoint_image` (`typeSoundScript.sml:52`): images under the same
    function being disjoint implies the sources are disjoint. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "disjoint_image"]
theorem disjointImage {α β : Type} (s1 s2 : Set α) (f : α → β) :
    Disjoint (f '' s1) (f '' s2) → Disjoint s1 s2 := by
  intro h
  rw [Set.disjoint_left] at h ⊢
  intro x hx1 hx2
  exact h ⟨x, hx1, rfl⟩ ⟨x, hx2, rfl⟩

/-- Original `sing_list` (`typeSoundScript.sml:59`, `[local]`): a list has length
    one exactly when it is a singleton. The source is `[local]`, so the evidence is
    the literal typed replay `sing_list_typed` in
    `scripts/hol-probes/type_sound_typed_probe.out`. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "sing_list"]
theorem singList {α : Type} (l : List α) : l.length = 1 ↔ ∃ x, l = [x] :=
  List.length_eq_one_iff

set_option linter.unusedVariables false in
/-- Original `fst_triple` (`typeSoundScript.sml:44`, `[local]`): destructuring a
    triple to select its first component is first projection. The evidence is the
    literal typed replay `fst_triple_typed`. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "fst_triple"]
theorem fstTriple {α β γ : Type} :
    (fun ((x : α), (y : β), (z : γ)) => x) =
      (Prod.fst : (α × β × γ) → α) := rfl

/-- Original `remove_lambda_prod` (`typeSoundScript.sml:431`, `[local]`): the
tuple-destructuring lambda and its projection form are the same function. The
left side is written with the pattern lambda `fun ((x : α), (y : β)) => P x y`
as in HOL, and the three independent HOL type variables `'a`, `'b`, `'c` of `P`
become Lean `{α β γ : Type}`. Both sides are definitionally equal, so the proof
is `rfl`. The evidence is the literal typed replay
`remove_lambda_prod_type_sound_typed`. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "remove_lambda_prod"]
theorem removeLambdaProdTypeSound {α β γ : Type} (P : α → β → γ) :
    (fun ((x : α), (y : β)) => P x y) =
      fun xy => P (Prod.fst xy) (Prod.snd xy) := rfl

/-- Original `same_type_refl` (`typeSoundScript.sml:232`, `[local]`): the stamp type
    relation is reflexive. HOL cases the stamp; Lean does the same on the Lean
    `Stamp` constructors. The evidence is the literal typed replay
    `same_type_refl_typed`. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "same_type_refl"]
theorem sameType_refl (t : Stamp) : sameType t t = true := by
  cases t with
  | typeStamp cn n => simp [sameType]
  | exnStamp ex => simp [sameType]

/-- Canonical-map witness for the `type_env_conv_thm` constructor map. -/
theorem holFmapAsFiniteSupportParamWitness_typeEnvConv_thm_ctMap {α β γ δ : Type}
    (ctMap : HolFiniteMapExact α (β × List γ × δ)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Original `type_env_conv_thm` (`typeSoundScript.sml:314`, `[local]`): a two-way
    related constructor namespace and constructor type environment agree on every
    looked-up constructor, and agree on which identifiers are absent. The source is
    polymorphic in eight type variables; Lean keeps seven of them generically
    (`α` the stamp type, `β` the type-variable list, `γ` the semantic type, `δ` the
    type identifier, `ε`/`ζ` the module and constructor names, `η` the unused type
    name) and omits the eighth, the type of the existential `cn'`, together with that
    binder: `cn'` does not occur in the body, so the existential over it is vacuous.
    The unused `tn` binder is kept as `_tn`. The `DecidableEq` instances are the
    same rendering of HOL's type equality that the tagged `nsAll2_nsLookup2` and
    `nsAll2_nsLookup_none` carry, and the `typeCtor` rendering supplies both the map
    entry and the arity/`LENGTH ts` agreement. The evidence is the literal typed
    replay `type_env_conv_thm_typed` in `scripts/hol-probes/type_sound_typed_probe.out`. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "type_env_conv_thm"
  (fmap_as_finite_support_parameters := [ctMap])]
theorem typeEnvConv_thm {α β γ δ ε ζ η : Type} [DecidableEq ε] [DecidableEq ζ]
    (ctMap : HolFiniteMapExact α (β × List γ × δ))
    (envC : NamespaceHOL.Namespace ε ζ (Nat × α))
    (tenvC : NamespaceHOL.Namespace ε ζ (β × List γ × δ))
    (cn : NamespaceHOL.Ident ε ζ) (tvs : β) (ts : List γ) (_tn : η) (ti : δ)
    (hall : NamespaceHOL.nsAll2 (typeCtor ctMap) envC tenvC) :
    (NamespaceHOL.nsLookup tenvC cn = some (tvs, ts, ti) →
      ∃ stamp, NamespaceHOL.nsLookup envC cn = some (ts.length, stamp) ∧
        ctMap.lookup stamp = some (tvs, ts, ti)) ∧
    (NamespaceHOL.nsLookup tenvC cn = none → NamespaceHOL.nsLookup envC cn = none) := by
  refine ⟨?_, ?_⟩
  · intro hlookup
    obtain ⟨runtime, hruntime, hctor⟩ :=
      NamespaceHOL.nsAll2_nsLookup2 (typeCtor ctMap) envC tenvC cn (tvs, ts, ti)
        ⟨hlookup, hall⟩
    simp only [typeCtor] at hctor
    obtain ⟨hmap, harity⟩ := hctor
    have hsome : NamespaceHOL.nsLookup envC cn = some (ts.length, runtime.2) := by
      rw [harity]
      exact hruntime
    exact ⟨runtime.2, hsome, hmap⟩
  · intro hnone
    exact (NamespaceHOL.nsAll2_nsLookup_none (typeCtor ctMap) envC tenvC cn hall).mpr hnone

/-- Original `type_funs_fst` (`typeSoundScript.sml:332`, `[local]`): a typed
    function list carries the same function names as its binding list. HOL inducts
    on `funs` and inverts the `type_e_cases` of the head body; Lean inducts on the
    list and inverts the mutual `TypeFuns` derivation (Lean's `induction` cannot
    target the mutually inductive relation, so the derivation is inverted by
    `cases` in the step). HOL's `MAP FST` on triples is `Prod.fst`. The evidence is
    the literal typed replay `type_funs_fst_typed`. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "type_funs_fst"]
theorem typeFuns_fst (tenv : TypeEnv) (tenvE : TenvValExp)
    (funs : List (MlString × MlString × AstHOL.Exp)) (tenv' : List (MlString × SemanticT))
    (h : TypeFuns tenv tenvE funs tenv') : funs.map Prod.fst = tenv'.map Prod.fst := by
  induction funs generalizing tenv' with
  | nil =>
    cases h
    rfl
  | cons f fs ih =>
    cases h with
    | cons _ name arg body funs bindings t1 t2 free typed tail unique =>
      simp [ih bindings tail]

/-! Flapjack proof infrastructure for `type_recfun_env_help`: a list lookup implies
    membership of the key in the list's `FST` projection. Not a HOL declaration. -/
private theorem lookup_mem_fst {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List (α × β)) (k : α) (v : β), List.lookup k l = some v → k ∈ l.map Prod.fst := by
  intro l
  induction l with
  | nil =>
    intro k v h
    simp [List.lookup] at h
  | cons p ps ih =>
    intro k v h
    obtain ⟨k', v'⟩ := p
    rw [List.lookup_cons] at h
    split at h
    · rename_i hbeq
      simp only [Option.some.injEq] at h
      have hkk : k = k' := by simpa using hbeq
      subst hkk
      subst h
      simp
    · exact List.mem_cons_of_mem _ (ih k v h)

/-- Canonical-map witness for the `type_recfun_env_help` constructor map. -/
theorem holFmapAsFiniteSupportParamWitness_typeRecfunEnv_help_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map witness for the `type_recfun_env_help` store typing. -/
theorem holFmapAsFiniteSupportParamWitness_typeRecfunEnv_help_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport = tenvS := by
  cases tenvS
  rfl

/-- Original `type_recfun_env_help` (`typeSoundScript.sml:346`, `[local]`): for a
    binding list whose entries are all present in a distinct function list, every
    recursive closure built from that function list is typed at its binding type.
    HOL's vacuous `fn` binder is polymorphic (`fn :α` in the typed replay
    `type_recfun_env_help_typed`), so Lean binds `{α : Type}` and keeps it as `_fn`.
    HOL states the eight premises as one right-nested conjunction, kept as one
    Lean hypothesis; the lookup premise's inner `fn` binder becomes the
    bound `name` of the hypothesis. HOL inducts on `funs` and inverts the head
    `type_e_cases`; Lean inducts on the list with the lookup property inside the
    induction motive (so the tail gets the property restricted by the head's
    `lookup = none`), and inverts the mutual `TypeFuns` derivation with `cases`. The
    recursive closure typing is built with the `TypeV` `recclosure` rule, taking the
    namespace premise from `type_all_env` through the untagged `typeVEnv_iff`, and the
    `member` premise from the tail-`FST` equality of the tagged `typeFuns_fst` plus
    the untagged `lookup_mem_fst` helper. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "type_recfun_env_help"
  (fmap_as_finite_support_parameters := [ctMap, tenvS])]
theorem typeRecfunEnv_help {α : Type} (_fn : α)
    (funs funs' : List (MlString × MlString × AstHOL.Exp))
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenv : TypeEnv) (bindings : List (MlString × SemanticT))
    (tenvE : TenvValExp) (env : SemEnv Value) (tenvS : HolFiniteMapExact Nat StoreT)
    (tvs : Nat) (bindings' : List (MlString × SemanticT))
    (h : (funs'.map Prod.fst).Nodup ∧ tenvOk tenv ∧
      typeAllEnv ctMap tenvS env { tenv with v := addTenvE tenvE tenv.v } ∧
      tenvValExpOk tenvE ∧ numTvs tenvE = 0 ∧
      (∀ (name : MlString) (t : SemanticT), bindings.lookup name = some t →
        bindings'.lookup name = some t) ∧
      TypeFuns tenv (bindVarList 0 bindings' (bindTvar tvs tenvE)) funs' bindings' ∧
      TypeFuns tenv (bindVarList 0 bindings' (bindTvar tvs tenvE)) funs bindings) :
    List.Forall₂ (fun (p : MlString × Value) (q : MlString × Nat × SemanticT) =>
        p.1 = q.1 ∧ TypeV q.2.1 ctMap tenvS p.2 q.2.2)
      (funs.map fun (fn, _n, _e) => (fn, .recclosure env funs' fn))
      (bindings.map fun (x, t) => (x, tvs, t)) := by
  obtain ⟨hdistinct, hok, hall, hvalOk, hnum, hlookup, hfuns', hfuns⟩ := h
  have main : ∀ (funs : List (MlString × MlString × AstHOL.Exp))
      (bindings : List (MlString × SemanticT)),
      TypeFuns tenv (bindVarList 0 bindings' (bindTvar tvs tenvE)) funs bindings →
      (∀ (name : MlString) (t : SemanticT), bindings.lookup name = some t →
        bindings'.lookup name = some t) →
      List.Forall₂ (fun (p : MlString × Value) (q : MlString × Nat × SemanticT) =>
          p.1 = q.1 ∧ TypeV q.2.1 ctMap tenvS p.2 q.2.2)
        (funs.map fun (fn, _n, _e) => (fn, .recclosure env funs' fn))
        (bindings.map fun (x, t) => (x, tvs, t)) := by
    intro funs
    induction funs with
    | nil =>
      intro bindings hf hlk
      cases hf
      exact List.Forall₂.nil
    | cons f fs ih =>
      intro bindings hf hlk
      obtain ⟨name, arg, body⟩ := f
      cases hf with
      | cons _ _ _ _ _ bindingsTail t1 t2 free typed tail unique =>
        have hbind : List.lookup name ((name, .app [t1, t2] 4) :: bindingsTail)
            = some (.app [t1, t2] 4) := by
          rw [List.lookup_cons]
          simp
        have hbind' : bindings'.lookup name = some (.app [t1, t2] 4) := hlk name _ hbind
        have hmem : name ∈ bindings'.map Prod.fst :=
          lookup_mem_fst bindings' name (.app [t1, t2] 4) hbind'
        have hfst := typeFuns_fst tenv (bindVarList 0 bindings' (bindTvar tvs tenvE))
          funs' bindings' hfuns'
        rw [← hfst] at hmem
        have hlkTail : ∀ (name' : MlString) (t : SemanticT),
            bindingsTail.lookup name' = some t → bindings'.lookup name' = some t := by
          intro name' t h
          apply hlk name' t
          rw [List.lookup_cons]
          split
          · rename_i hbeq
            have hsame : name' = name := by simpa using hbeq
            subst hsame
            rw [unique] at h
            cases h
          · exact h
        refine List.Forall₂.cons ?_ (ih bindingsTail tail hlkTail)
        refine ⟨rfl, ?_⟩
        exact TypeV.recclosure tvs ctMap tenvS env funs' name (.app [t1, t2] 4) tenv tenvE
          bindings' hok hvalOk hnum hall.1
          ((typeVEnv_iff ctMap tenvS env.v (addTenvE tenvE tenv.v)).mpr hall.2)
          hfuns' hbind' hdistinct hmem
  exact main funs bindings hfuns hlookup

/-- Canonical-map witness for the `type_recfun_env` constructor map. -/
theorem holFmapAsFiniteSupportParamWitness_typeRecfunEnv_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map witness for the `type_recfun_env` store typing. -/
theorem holFmapAsFiniteSupportParamWitness_typeRecfunEnv_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport = tenvS := by
  cases tenvS
  rfl

/-- Original `type_recfun_env` (`typeSoundScript.sml:395`, `[local]`): every
    recursive closure built from a distinct typed function list is typed at its
    binding type, without the extra `bindings'` list. HOL proves it by instantiating
    `type_recfun_env_help` at `bindings' := bindings` (the lookup property is then
    reflexive) with an arbitrary `fn`; Lean does the same, supplying the vacuous
    polymorphic `_fn` at `MlString`. The evidence is the literal typed replay
    `type_recfun_env_typed`. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "type_recfun_env"
  (fmap_as_finite_support_parameters := [ctMap, tenvS])]
theorem typeRecfunEnv
    (funs : List (MlString × MlString × AstHOL.Exp))
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (tvs : Nat) (tenv : TypeEnv)
    (tenvE : TenvValExp) (env : SemEnv Value) (bindings : List (MlString × SemanticT))
    (h : tenvOk tenv ∧
      typeAllEnv ctMap tenvS env { tenv with v := addTenvE tenvE tenv.v } ∧
      tenvValExpOk tenvE ∧ numTvs tenvE = 0 ∧
      TypeFuns tenv (bindVarList 0 bindings (bindTvar tvs tenvE)) funs bindings ∧
      (funs.map Prod.fst).Nodup) :
    List.Forall₂ (fun (p : MlString × Value) (q : MlString × Nat × SemanticT) =>
        p.1 = q.1 ∧ TypeV q.2.1 ctMap tenvS p.2 q.2.2)
      (funs.map fun (fn, _n, _e) => (fn, .recclosure env funs fn))
      (bindings.map fun (x, t) => (x, tvs, t)) := by
  obtain ⟨hok, hall, hvalOk, hnum, hfuns, hdistinct⟩ := h
  exact typeRecfunEnv_help (ofString "") funs funs ctMap tenv bindings tenvE env tenvS tvs
    bindings ⟨hdistinct, hok, hall, hvalOk, hnum, fun _ _ h => h, hfuns, hfuns⟩

/-- Canonical-map witness for the `type_v_Boolv` constructor-map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_typeV_boolValue_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map witness for the `type_v_Boolv` store-typing parameter. -/
theorem holFmapAsFiniteSupportParamWitness_typeV_boolValue_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport = tenvS := by
  cases tenvS
  rfl

/-- Original `type_v_Boolv` (`typeSoundScript.sml:422`, `[local]`): a boolean value
    is typed at `Tbool` whenever the constructor map carries the boolean
    constructors. HOL builds the constructor rule with the empty argument list and
    discharges the length premise with `LENGTH_NIL`; Lean uses the same `TypeV`
    constructor instance with the empty value list. The source is `[local]`, so the
    evidence is the literal typed replay `type_v_Boolv_typed`, whose free variables
    appear in the order `ctMap tvs tenvS b`; Lean keeps that order. `Boolv b` is the
    tagged `boolValue`. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "type_v_Boolv"
  (fmap_as_finite_support_parameters := [ctMap, tenvS])]
theorem typeV_boolValue
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tvs : Nat) (tenvS : HolFiniteMapExact Nat StoreT) (b : Bool)
    (hbools : ctMapHasBools ctMap) : TypeV tvs ctMap tenvS (boolValue b) Tbool := by
  cases b with
  | true =>
    exact TypeV.constructor tvs ctMap tenvS [] [] (.typeStamp (ofString "True") boolTypeNum)
      [] [] TboolNum rfl rfl (TypeVList.nil tvs ctMap tenvS) hbools.1
  | false =>
    exact TypeV.constructor tvs ctMap tenvS [] [] (.typeStamp (ofString "False") boolTypeNum)
      [] [] TboolNum rfl rfl (TypeVList.nil tvs ctMap tenvS) hbools.2.1

/-- Original `type_v_exn` (`typeSoundScript.sml:411`): the four primitive
    exception constructors are typed at `Texn` whenever `ctMap_has_exns` holds.
    HOL's `SIMP_RULE (srw_ss()) []` replay of the `Q.prove` expression is the
    typed capture `type_v_exn_typed`; the four conjuncts are kept in HOL's order
    chr, subscript, bind, div, while `ctMap_has_exns` orders bind, chr, div,
    subscript. Proof length: HOL's proof is 4 lines; this port is 9 lines (about
    2.3x). -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "type_v_exn"
  (fmap_as_finite_support_parameters := [cenv, senv])]
theorem typeV_exn (tvs : Nat)
    (cenv : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (senv : HolFiniteMapExact Nat StoreT) (h : ctMapHasExns cenv) :
    TypeV tvs cenv senv (.conv (some chrStamp) []) Texn ∧
    TypeV tvs cenv senv (.conv (some subscriptStamp) []) Texn ∧
    TypeV tvs cenv senv (.conv (some bindStamp) []) Texn ∧
    TypeV tvs cenv senv (.conv (some divStamp) []) Texn := by
  obtain ⟨hbind, hchr, hdiv, hsub⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact TypeV.constructor tvs cenv senv [] [] chrStamp [] [] TexnNum rfl rfl
      (TypeVList.nil tvs cenv senv) hchr
  · exact TypeV.constructor tvs cenv senv [] [] subscriptStamp [] [] TexnNum rfl rfl
      (TypeVList.nil tvs cenv senv) hsub
  · exact TypeV.constructor tvs cenv senv [] [] bindStamp [] [] TexnNum rfl rfl
      (TypeVList.nil tvs cenv senv) hbind
  · exact TypeV.constructor tvs cenv senv [] [] divStamp [] [] TexnNum rfl rfl
      (TypeVList.nil tvs cenv senv) hdiv

/-- Canonical-map witness for the `type_v_exn` constructor map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_typeV_exn_cenv
    (cenv : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup cenv) cenv.finiteSupport = cenv := by
  cases cenv
  rfl

/-- Canonical-map witness for the `type_v_exn` store-typing parameter. -/
theorem holFmapAsFiniteSupportParamWitness_typeV_exn_senv
    (senv : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup senv) senv.finiteSupport = senv := by
  cases senv
  rfl

/-- Canonical-map witness for the `store_assign_type_sound` constructor map. -/
theorem holFmapAsFiniteSupportParamWitness_storeAssign_type_sound_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map witness for the `store_assign_type_sound` store typing. -/
theorem holFmapAsFiniteSupportParamWitness_storeAssign_type_sound_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport = tenvS := by
  cases tenvS
  rfl

/-- Original `store_assign_type_sound` (`typeSoundScript.sml:545`): assigning a
    store value of the type recorded for that location keeps the store well typed.
    HOL states the three premises as one conjunction, kept as one Lean hypothesis;
    the explicit quantifier order ctMap tenvS store sv st l is
    preserved. `store_assign` is the tagged `storeAssign` (the `do`-block over
    `store[n]?`), `type_s`/`type_sv` the tagged `typeS`/`typeSv`, and HOL's
    `store_v_same_type_def` case split is discharged by cases over the `StoreT`
    constructor and the two store values. The new store is `store.set l sv`, whose
    lookups agree with the old store off `l` and return `sv` at `l`. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "store_assign_type_sound"
  (fmap_as_finite_support_parameters := [ctMap, tenvS])]
theorem storeAssign_type_sound
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (store : Store Value)
    (sv : StoreValue Value) (st : StoreT) (l : Nat)
    (h : typeS ctMap store tenvS ∧ tenvS.lookup l = some st ∧
      typeSv ctMap tenvS sv st) :
    ∃ store', storeAssign l sv store = some store' ∧ typeS ctMap store' tenvS := by
  obtain ⟨hts, hlookup, htsv⟩ := h
  obtain ⟨old, hold⟩ := (hts l).1.mp ⟨st, hlookup⟩
  simp only [storeLookup] at hold
  have holdTyped : typeSv ctMap tenvS old st := (hts l).2 st old ⟨hlookup, hold⟩
  have hbound : l < store.length := (List.getElem?_eq_some_iff.mp hold).1
  have hsame : storeValueSameType old sv = true := by
    cases st with
    | refT t =>
      cases old
      all_goals cases sv
      all_goals simp [typeSv, storeValueSameType] at holdTyped htsv ⊢
    | w8arrayT =>
      cases old
      all_goals cases sv
      all_goals simp [typeSv, storeValueSameType] at holdTyped htsv ⊢
    | varrayT t =>
      cases old
      all_goals cases sv
      all_goals simp [typeSv, storeValueSameType] at holdTyped htsv ⊢
  have hassign : storeAssign l sv store = some (store.set l sv) := by
    simp only [storeAssign]
    rw [hold]
    simp [hsame]
  refine ⟨store.set l sv, hassign, ?_⟩
  intro loc
  refine ⟨?_, ?_⟩
  · by_cases h : loc = l
    · subst h
      simp only [storeLookup, List.getElem?_set_self hbound]
      exact ⟨fun _ => ⟨sv, rfl⟩, fun _ => ⟨st, hlookup⟩⟩
    · have hset : (store.set l sv)[loc]? = store[loc]? := List.getElem?_set_ne (Ne.symm h)
      rw [storeLookup, hset]
      simpa only [storeLookup] using (hts loc).1
  · intro t v hpair
    obtain ⟨hlk, hsv⟩ := hpair
    by_cases h : loc = l
    · subst h
      simp only [storeLookup, List.getElem?_set_self hbound, Option.some.injEq] at hsv
      subst hsv
      have htst : t = st := by
        rw [hlookup] at hlk
        exact (Option.some.inj hlk).symm
      subst htst
      exact htsv
    · have hset : (store.set l sv)[loc]? = store[loc]? := List.getElem?_set_ne (Ne.symm h)
      rw [storeLookup, hset] at hsv
      exact (hts loc).2 t v ⟨hlk, by simpa only [storeLookup] using hsv⟩

/-- Original `v_unchanged` (`typeSoundScript.sml:75`): updating the value
    environment to itself leaves the declarative environment unchanged. HOL's
    unused `!x` binder is kept as `_x`. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "v_unchanged"]
theorem v_unchanged {α : Type} (tenv : TypeEnv) (_x : α) :
    { tenv with v := tenv.v } = tenv := rfl

/-- Original `check_dup_ctors_thm` (`typeSoundScript.sml:81`): a type definition
    passes the duplicate-constructor check exactly when its constructor names
    are distinct. HOL's `ALL_DISTINCT` is Bool-valued, so Lean writes
    `decide (…).Nodup`. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "check_dup_ctors_thm"]
theorem checkDupCtors_thm (tvs : List MlString) (tn : MlString)
    (condefs : List (MlString × List AstT)) :
    checkDupCtors (tvs, tn, condefs) = decide (condefs.map Prod.fst).Nodup := rfl

/-- Original `do_eq_Boolv` (`typeSoundScript.sml:673`): comparing two boolean
    values yields their equality. HOL's `Eq_val (b = b')` has a Bool-valued
    `=`, rendered as `decide (b = b')`. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "do_eq_Boolv"]
theorem doEq_Boolv (b b' : Bool) :
    doEq (boolValue b) (boolValue b') = .val (decide (b = b')) := by
  cases b with
  | true =>
    cases b' with
    | true => simp [doEq, doEqList, boolValue]
    | false =>
      simp [doEq, boolValue, ofString]
      decide
  | false =>
    cases b' with
    | true =>
      simp [doEq, boolValue, ofString]
      decide
    | false => simp [doEq, doEqList, boolValue]

/-- Canonical-map witness for the `EVERY_REPLICATE` constructor map. -/
theorem holFmapAsFiniteSupportParamWitness_everyReplicate_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map witness for the `EVERY_REPLICATE` store-type map. -/
theorem holFmapAsFiniteSupportParamWitness_everyReplicate_tenv
    (tenv : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenv) tenv.finiteSupport = tenv := by
  cases tenv
  rfl

/-- Original `EVERY_REPLICATE` (`typeSoundScript.sml:1309`): the typed capture
    `EVERY_REPLICATE_typed` states the Bool-valued `EVERY ... ⇔ EVERY ...`
    equation over `ZIP (vs, REPLICATE (LENGTH vs) t')`. Lean's `TypeV` is a
    `Prop`, so the faithful rendering of the Bool equation is the propositional
    equivalence of the two `List.Forall`s (Q26, applied: HOL's `=` on `bool` is
    the same as `⇔`, and `EVERY f l` is `List.Forall f l` on the Prop form);
    `ZIP`/`REPLICATE` are `List.zip`/`List.replicate`. The two map parameters
    are the canonical `HolFiniteMapExact` carriers, with their witnesses above. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "EVERY_REPLICATE"
  (fmap_as_finite_support_parameters := [ctMap, tenv])]
theorem everyReplicate (tvs : Nat)
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenv : HolFiniteMapExact Nat StoreT)
    (t' : SemanticT) (vs : List Value) :
    List.Forall (fun x => TypeV tvs ctMap tenv x t') vs ↔
      List.Forall (fun p => TypeV tvs ctMap tenv p.1 p.2)
        (List.zip vs (List.replicate vs.length t')) := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.length_cons]
    rw [List.replicate_succ, List.zip_cons_cons]
    simp [ih]

/-- Canonical-map witness for the `EVERY_LIST_REL` constructor map. -/
theorem holFmapAsFiniteSupportParamWitness_everyListRel_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map witness for the `EVERY_LIST_REL` store-type map. -/
theorem holFmapAsFiniteSupportParamWitness_everyListRel_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport = tenvS := by
  cases tenvS
  rfl

/-- Original `EVERY_LIST_REL` (`typeSoundScript.sml:1316`, `[local]`): the
    literal typed replay `EVERY_LIST_REL_typed` states the Bool-valued
    `EVERY ... ⇔ LIST_REL ...` equation over `REPLICATE (LENGTH vs) t`. Lean
    renders it as the propositional equivalence between the `List.Forall` of the
    one-place `TypeV` and the `List.Forall₂` of the two-place one, because
    `TypeV` is a `Prop` (Q26 applied; this matches the existing
    `TypeVList ↔ List.Forall₂ (TypeV …)`). The two map parameters are the
    canonical `HolFiniteMapExact` carriers, with their witnesses above. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "EVERY_LIST_REL" 1316
  (fmap_as_finite_support_parameters := [ctMap, tenvS])]
theorem everyListRel (n : Nat)
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT)
    (t : SemanticT) (vs : List Value) :
    List.Forall (fun v => TypeV n ctMap tenvS v t) vs ↔
      List.Forall₂ (TypeV n ctMap tenvS) vs (List.replicate vs.length t) := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.length_cons]
    rw [List.replicate_succ]
    simp [ih]

/-- Original `same_ctor_and_same_tid` (`typeSoundScript.sml:1112`): two stamps with
    the same constructor and the same type are equal. HOL states the two premises
    as one conjunction, kept as one Lean hypothesis. `same_ctor` is
    `stamp1 = stamp2` in HOL, so the `same_type` conjunct is vacuous: it stays
    in the hypothesis conjunction and is documented rather than dropped. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "same_ctor_and_same_tid"]
theorem sameCtor_and_sameTid (stamp1 stamp2 : Stamp)
    (h : sameCtor stamp1 stamp2 = true ∧ sameType stamp1 stamp2 = true) :
    stamp1 = stamp2 := by
  exact of_decide_eq_true h.1

/-- Flapjack proof infrastructure for `type_v_list_to_v`: a value that decodes to
    the list `xs` is exactly the re-encoding of `xs`. Not a separate HOL
    declaration. -/
private theorem eq_listToValue_of_valueToList (x : Value) (xs : List Value)
    (h : valueToList x = some xs) : x = listToValue xs := by
  induction xs generalizing x with
  | nil =>
    rw [valueToList.eq_def] at h
    split at h
    · split at h
      · rename_i hst
        rw [hst]
        rfl
      · cases h
    · rename_i stamp head tail
      split at h
      · rename_i hst
        cases hz : valueToList tail with
        | none =>
          simp only [hz] at h
          simp at h
        | some zs =>
          simp only [hz, Option.map_some] at h
          simp at h
      · cases h
    · cases h
  | cons y ys ih =>
    rw [valueToList.eq_def] at h
    split at h
    · split at h
      · rename_i hst
        simp at h
      · cases h
    · rename_i stamp head tail
      split at h
      · rename_i hst
        cases hz : valueToList tail with
        | none =>
          simp only [hz] at h
          simp at h
        | some zs =>
          simp only [hz, Option.map_some, Option.some.injEq, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [hst, ih tail hz]
          rfl
      · cases h
    · cases h

/-- Canonical-map witness for the `type_v_list_to_v` constructor-map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_typeV_listToValue_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map witness for the `type_v_list_to_v` store-typing parameter. -/
theorem holFmapAsFiniteSupportParamWitness_typeV_listToValue_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport = tenvS := by
  cases tenvS
  rfl

/-- Original `type_v_list_to_v` (`typeSoundScript.sml:634`): a value typed at `t`
    that decodes to the list `xs` makes the re-encoded list typed at `t`. HOL
    states the two premises as one conjunction, kept as one Lean hypothesis. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "type_v_list_to_v"
  (fmap_as_finite_support_parameters := [ctMap, tenvS])]
theorem typeV_listToValue (x : Value) (xs : List Value) (t : SemanticT)
    (n : Nat)
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT)
    (h : TypeV n ctMap tenvS x t ∧ valueToList x = some xs) :
    TypeV n ctMap tenvS (listToValue xs) t := by
  obtain ⟨h1, h2⟩ := h
  rw [← eq_listToValue_of_valueToList x xs h2]
  exact h1

/-! Flapjack proof infrastructure for `type_v_list_to_v_APPEND`: substituting the
    single type variable `'a` by `t` in the list-constructor argument types. These
    are not separate HOL declarations. -/

private theorem typeSubst_var_singleton (name : MlString) (t : SemanticT) :
    typeSubst (typeSubstMap [(name, t)]) (.var name) = t := by
  simp only [typeSubst.eq_def, List.lookup, lookupTypeSubstMap]
  simp

private theorem typeSubstList_one (s : HolFiniteMapExact MlString SemanticT) (u : SemanticT) :
    typeSubstList s [u] = [typeSubst s u] := by
  rw [typeSubstList.eq_def]
  simp only []
  rw [typeSubstList.eq_def]

private theorem typeSubst_app_one (s : HolFiniteMapExact MlString SemanticT) (u : SemanticT)
    (id : TypeIdent) : typeSubst s (.app [u] id) = .app [typeSubst s u] id := by
  rw [typeSubst.eq_def]
  simp only []
  rw [typeSubstList_one]

private theorem typeSubstMap_singleton_list (name : MlString) (t : SemanticT) :
    typeSubst (typeSubstMap [(name, t)]) (Tlist (.var name)) = Tlist t := by
  show typeSubst (typeSubstMap [(name, t)]) (.app [.var name] TlistNum) = .app [t] TlistNum
  rw [typeSubst_app_one, typeSubst_var_singleton]

/-- Canonical-map witness for the `type_v_list_to_v_APPEND` constructor-map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_typeV_listToValue_append_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map witness for the `type_v_list_to_v_APPEND` store-typing parameter. -/
theorem holFmapAsFiniteSupportParamWitness_typeV_listToValue_append_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport = tenvS := by
  cases tenvS
  rfl

/-- Original `type_v_list_to_v_APPEND` (`typeSoundScript.sml:641`): appending two
    lists whose encodings are both typed at the same element type yields an
    encoding typed at that element type. HOL states the three premises as one
    conjunction, kept as one Lean hypothesis. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "type_v_list_to_v_APPEND"
  (fmap_as_finite_support_parameters := [ctMap, tenvS])]
theorem typeV_listToValue_append
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) :
    ∀ (xs ys : List Value) (t : SemanticT),
      (ctMapHasLists ctMap ∧
        TypeV 0 ctMap tenvS (listToValue xs) (Tlist t) ∧
        TypeV 0 ctMap tenvS (listToValue ys) (Tlist t)) →
      TypeV 0 ctMap tenvS (listToValue (xs ++ ys)) (Tlist t) := by
  intro xs
  induction xs with
  | nil =>
    intro ys t hprem
    simpa [listToValue] using hprem.2.2
  | cons x xs ih =>
    intro ys t hprem
    obtain ⟨hcl, hx, hy⟩ := hprem
    obtain ⟨hcl1, hcl2, hcl3⟩ := hcl
    simp only [listToValue, List.cons_append] at hx ⊢
    cases hx with
    | constructor _ _ _ _ params _ _ types _ free arity values lookup =>
      rw [hcl2] at lookup
      simp only [Option.some.injEq, Prod.mk.injEq] at lookup
      obtain ⟨hp, ht, _⟩ := lookup
      rw [← hp, ← ht] at values
      rw [← hp] at arity
      have hmap : List.map (typeSubst (typeSubstMap ([ofString "'a"].zip [t])))
          [.var (ofString "'a"), Tlist (.var (ofString "'a"))] = [t, Tlist t] := by
        simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil]
        rw [typeSubst_var_singleton, typeSubstMap_singleton_list]
      rw [hmap] at values
      cases values
      rename_i hxt htail
      cases htail
      rename_i hxs' _hnil
      have hxs'' := ih ys t ⟨⟨hcl1, hcl2, hcl3⟩, hxs', hy⟩
      have hvals : TypeVList 0 ctMap tenvS [x, listToValue (xs ++ ys)]
          (List.map (typeSubst (typeSubstMap ([ofString "'a"].zip [t])))
            [.var (ofString "'a"), Tlist (.var (ofString "'a"))]) := by
        rw [hmap]
        exact TypeVList.cons 0 ctMap tenvS x t [listToValue (xs ++ ys)] [Tlist t]
          hxt (TypeVList.cons 0 ctMap tenvS (listToValue (xs ++ ys)) (Tlist t) [] []
            hxs'' (TypeVList.nil 0 ctMap tenvS))
      exact TypeV.constructor 0 ctMap tenvS [x, listToValue (xs ++ ys)] [ofString "'a"]
        (.typeStamp (ofString "::") listTypeNum) [t]
        [.var (ofString "'a"), Tlist (.var (ofString "'a"))] TlistNum
        free arity hvals hcl2

/-- Flapjack infrastructure for `prim_canonical_values_thm`: a typed value list has
    the same length as its type list. Not a separate HOL declaration. -/
private theorem typeVList_length {vs : List Value} {ts : List SemanticT}
    (h : TypeVList tvs ctMap tenvS vs ts) : vs.length = ts.length :=
  List.Forall₂.length_eq ((typeVList_iff tvs ctMap tenvS vs ts).mp h)

/-- Canonical-map witness for the `prim_canonical_values_thm` constructor map. -/
theorem holFmapAsFiniteSupportParamWitness_primCanonicalValues_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map witness for the `prim_canonical_values_thm` store typing. -/
theorem holFmapAsFiniteSupportParamWitness_primCanonicalValues_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport = tenvS := by
  cases tenvS
  rfl

/-- Flapjack infrastructure for `prim_canonical_values_thm`: a value's stamp cannot map
    to a primitive type number, because `ctMapOk` forbids type stamps at primitive
    numbers and exception stamps map only to `TexnNum`. Not a HOL declaration. -/
private theorem notPrimConstructor
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    (hok : ctMapOk ctMap) (stamp : Stamp) (params : List MlString) (types : List SemanticT)
    (ti : TypeIdent) (hin : ti ∈ primTypeNums) (hne : ti ≠ TexnNum)
    (lookup : ctMap.lookup stamp = some (params, types, ti)) : False := by
  rw [ctMapOk] at hok
  obtain ⟨_, hok2, hok3, _⟩ := hok
  cases stamp with
  | typeStamp cn id => exact absurd (hok3 cn id params types ti lookup) (by simp [hin])
  | exnStamp ex => exact hne (hok2 ex params types ti lookup).2

/-- Flapjack infrastructure for `prim_canonical_values_thm`: every binding type of a
    typed function list is a function type, so a recursive closure cannot carry any
    other type. Not a HOL declaration. -/
private theorem notRecclosureType {tvs : Nat} {tenv : TypeEnv} {localEnv : TenvValExp}
    {funs : List (MlString × MlString × AstHOL.Exp)} {bindings : List (MlString × SemanticT)}
    {name : MlString} {ty : SemanticT}
    (typed : TypeFuns tenv (bindVarList 0 bindings (bindTvar tvs localEnv)) funs bindings)
    (lookup : bindings.lookup name = some ty) (hshape : ∀ a b, ty ≠ .app [a, b] 4) : False := by
  obtain ⟨t₁, t₂, ht, _⟩ :=
    typeFunsTfn tenv (bindVarList 0 bindings (bindTvar tvs localEnv)) funs bindings ty name
      ⟨typed, lookup⟩
  exact hshape t₁ t₂ ht

/-- Original `prim_canonical_values_thm` (`typeSoundScript.sml:98`): a value of each
    primitive type has the corresponding canonical shape. HOL states twelve
    right-nested conjunctions of implications; Lean keeps one hypothesis per
    conjunct premise. HOL's Bool-valued `EVERY` is rendered as `∀ x ∈ vs, …`. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "prim_canonical_values_thm"
  (fmap_as_finite_support_parameters := [ctMap, tenvS])]
theorem primCanonicalValues
    (tvs : Nat)
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT)
    (v : Value) (ts : List SemanticT) (t1 t2 : SemanticT) (envS : Store Value)
    (t : SemanticT) :
    (TypeV tvs ctMap tenvS v Tint → ctMapOk ctMap → ∃ n, v = .litv (.intLit n)) ∧
    (TypeV tvs ctMap tenvS v Tchar → ctMapOk ctMap → ∃ c, v = .litv (.char c)) ∧
    (TypeV tvs ctMap tenvS v Tstring → ctMapOk ctMap → ∃ s, v = .litv (.strLit s)) ∧
    (TypeV tvs ctMap tenvS v Tword8 → ctMapOk ctMap → ∃ n, v = .litv (.word8 n)) ∧
    (TypeV tvs ctMap tenvS v Tword64 → ctMapOk ctMap → ∃ n, v = .litv (.word64 n)) ∧
    (TypeV tvs ctMap tenvS v Tdouble → ctMapOk ctMap → ∃ n, v = .litv (.float64 n)) ∧
    (TypeV tvs ctMap tenvS v (Ttup ts) → ctMapOk ctMap →
      ∃ vs, v = .conv none vs ∧ ts.length = vs.length) ∧
    (TypeV tvs ctMap tenvS v (Tfn t1 t2) → ctMapOk ctMap →
      (∃ env n e, v = .closure env n e) ∨ (∃ env funs n, v = .recclosure env funs n)) ∧
    (TypeV tvs ctMap tenvS v (Tref t1) → ctMapOk ctMap → typeS ctMap envS tenvS →
      ∃ n v2, v = .loc true n ∧ storeLookup n envS = some (.refv v2) ∧
        TypeV 0 ctMap tenvS v2 t1) ∧
    (TypeV tvs ctMap tenvS v Tword8array → ctMapOk ctMap → typeS ctMap envS tenvS →
      ∃ n ws, v = .loc true n ∧ storeLookup n envS = some (.w8array ws) ∧
        tenvS.lookup n = some .w8arrayT) ∧
    (TypeV tvs ctMap tenvS v (Tarray t) → ctMapOk ctMap → typeS ctMap envS tenvS →
      ∃ n vs, v = .loc true n ∧ storeLookup n envS = some (.varray vs) ∧
        (∀ x ∈ vs, TypeV 0 ctMap tenvS x t) ∧ tenvS.lookup n = some (.varrayT t)) ∧
    (TypeV tvs ctMap tenvS v (Tvector t) → ctMapOk ctMap →
      ∃ vs, v = .vectorv vs ∧ ∀ x ∈ vs, TypeV tvs ctMap tenvS x t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hv hok
    cases hv with
    | intLit => exact ⟨_, rfl⟩
    | constructor _ _ _ vs params stamp _ types _ free arity values lookup =>
      exact (notPrimConstructor hok stamp params types TintNum (by simp [primTypeNums])
        (by simp [TintNum, TexnNum]) lookup).elim
    | recclosure _ _ _ env funs name _ tenv localEnv bindings tenvOk localOk closed constructors
        values typed lookup distinct member =>
      exact (notRecclosureType typed lookup (by simp [Tint, TintNum])).elim
  · intro hv hok
    cases hv with
    | charLit => exact ⟨_, rfl⟩
    | constructor _ _ _ vs params stamp _ types _ free arity values lookup =>
      exact (notPrimConstructor hok stamp params types TcharNum (by simp [primTypeNums])
        (by simp [TcharNum, TexnNum]) lookup).elim
    | recclosure _ _ _ env funs name _ tenv localEnv bindings tenvOk localOk closed constructors
        values typed lookup distinct member =>
      exact (notRecclosureType typed lookup (by simp [Tchar, TcharNum])).elim
  · intro hv hok
    cases hv with
    | stringLit => exact ⟨_, rfl⟩
    | constructor _ _ _ vs params stamp _ types _ free arity values lookup =>
      exact (notPrimConstructor hok stamp params types TstringNum (by simp [primTypeNums])
        (by simp [TstringNum, TexnNum]) lookup).elim
    | recclosure _ _ _ env funs name _ tenv localEnv bindings tenvOk localOk closed constructors
        values typed lookup distinct member =>
      exact (notRecclosureType typed lookup (by simp [Tstring, TstringNum])).elim
  · intro hv hok
    cases hv with
    | word8Lit => exact ⟨_, rfl⟩
    | constructor _ _ _ vs params stamp _ types _ free arity values lookup =>
      exact (notPrimConstructor hok stamp params types Tword8Num (by simp [primTypeNums])
        (by simp [Tword8Num, TexnNum]) lookup).elim
    | recclosure _ _ _ env funs name _ tenv localEnv bindings tenvOk localOk closed constructors
        values typed lookup distinct member =>
      exact (notRecclosureType typed lookup (by simp [Tword8, Tword8Num])).elim
  · intro hv hok
    cases hv with
    | word64Lit => exact ⟨_, rfl⟩
    | constructor _ _ _ vs params stamp _ types _ free arity values lookup =>
      exact (notPrimConstructor hok stamp params types Tword64Num (by simp [primTypeNums])
        (by simp [Tword64Num, TexnNum]) lookup).elim
    | recclosure _ _ _ env funs name _ tenv localEnv bindings tenvOk localOk closed constructors
        values typed lookup distinct member =>
      exact (notRecclosureType typed lookup (by simp [Tword64, Tword64Num])).elim
  · intro hv hok
    cases hv with
    | float64Lit => exact ⟨_, rfl⟩
    | constructor _ _ _ vs params stamp _ types _ free arity values lookup =>
      exact (notPrimConstructor hok stamp params types TdoubleNum (by simp [primTypeNums])
        (by simp [TdoubleNum, TexnNum]) lookup).elim
    | recclosure _ _ _ env funs name _ tenv localEnv bindings tenvOk localOk closed constructors
        values typed lookup distinct member =>
      exact (notRecclosureType typed lookup (by simp [Tdouble, TdoubleNum])).elim
  · intro hv hok
    cases hv with
    | tuple => exact ⟨_, rfl, (typeVList_length (by assumption)).symm⟩
    | constructor _ _ _ vs params stamp _ types _ free arity values lookup =>
      exact (notPrimConstructor hok stamp params types TtupNum (by simp [primTypeNums])
        (by simp [TtupNum, TexnNum]) lookup).elim
    | recclosure _ _ _ env funs name _ tenv localEnv bindings tenvOk localOk closed constructors
        values typed lookup distinct member =>
      exact (notRecclosureType typed lookup (by simp [Ttup, TtupNum])).elim
  · intro hv hok
    cases hv with
    | closure => exact Or.inl ⟨_, _, _, rfl⟩
    | recclosure => exact Or.inr ⟨_, _, _, rfl⟩
    | constructor _ _ _ vs params stamp _ types _ free arity values lookup =>
      exact (notPrimConstructor hok stamp params types TfnNum (by simp [primTypeNums])
        (by simp [TfnNum, TexnNum]) lookup).elim
  · intro hv hok hts
    cases hv with
    | reference _ _ _ n _ free lookup =>
      have hs := hts n
      obtain ⟨v2, hv2⟩ := hs.1.mp ⟨.refT t1, lookup⟩
      have hsv := hs.2 (.refT t1) v2 ⟨lookup, hv2⟩
      cases v2 with
      | refv value => exact ⟨n, value, rfl, hv2, by simpa [typeSv] using hsv⟩
      | w8array ws => simp [typeSv] at hsv
      | varray vs => simp [typeSv] at hsv
      | thunk mode value => simp [typeSv] at hsv
    | constructor _ _ _ vs params stamp _ types _ free arity values lookup =>
      exact (notPrimConstructor hok stamp params types TrefNum (by simp [primTypeNums])
        (by simp [TrefNum, TexnNum]) lookup).elim
    | recclosure _ _ _ env funs name _ tenv localEnv bindings tenvOk localOk closed constructors
        values typed lookup distinct member =>
      exact (notRecclosureType typed lookup (by simp [Tref, TrefNum])).elim
  · intro hv hok hts
    cases hv with
    | byteArray _ _ _ n lookup =>
      have hs := hts n
      obtain ⟨v2, hv2⟩ := hs.1.mp ⟨.w8arrayT, lookup⟩
      have hsv := hs.2 .w8arrayT v2 ⟨lookup, hv2⟩
      cases v2 with
      | refv value => simp [typeSv] at hsv
      | w8array ws => exact ⟨n, ws, rfl, hv2, lookup⟩
      | varray vs => simp [typeSv] at hsv
      | thunk mode value => simp [typeSv] at hsv
    | constructor _ _ _ vs params stamp _ types _ free arity values lookup =>
      exact (notPrimConstructor hok stamp params types Tword8arrayNum (by simp [primTypeNums])
        (by simp [Tword8arrayNum, TexnNum]) lookup).elim
    | recclosure _ _ _ env funs name _ tenv localEnv bindings tenvOk localOk closed constructors
        values typed lookup distinct member =>
      exact (notRecclosureType typed lookup (by simp [Tword8array, Tword8arrayNum])).elim
  · intro hv hok hts
    cases hv with
    | array _ _ _ n _ free lookup =>
      have hs := hts n
      obtain ⟨v2, hv2⟩ := hs.1.mp ⟨.varrayT t, lookup⟩
      have hsv := hs.2 (.varrayT t) v2 ⟨lookup, hv2⟩
      cases v2 with
      | refv value => simp [typeSv] at hsv
      | w8array ws => simp [typeSv] at hsv
      | varray vs => exact ⟨n, vs, rfl, hv2, by simpa [typeSv] using hsv, lookup⟩
      | thunk mode value => simp [typeSv] at hsv
    | constructor _ _ _ vs params stamp _ types _ free arity values lookup =>
      exact (notPrimConstructor hok stamp params types TarrayNum (by simp [primTypeNums])
        (by simp [TarrayNum, TexnNum]) lookup).elim
    | recclosure _ _ _ env funs name _ tenv localEnv bindings tenvOk localOk closed constructors
        values typed lookup distinct member =>
      exact (notRecclosureType typed lookup (by simp [Tarray, TarrayNum])).elim
  · intro hv hok
    cases hv with
    | vector => exact ⟨_, rfl, by assumption⟩
    | constructor _ _ _ vs params stamp _ types _ free arity values lookup =>
      exact (notPrimConstructor hok stamp params types TvectorNum (by simp [primTypeNums])
        (by simp [TvectorNum, TexnNum]) lookup).elim
    | recclosure _ _ _ env funs name _ tenv localEnv bindings tenvOk localOk closed constructors
        values typed lookup distinct member =>
      exact (notRecclosureType typed lookup (by simp [Tvector, TvectorNum])).elim

/-! Flapjack proof infrastructure for `has_lists_v_to_list`: the stamp analysis of
    a constructor-map entry at the list type number, and the resulting shape of
    the decoded value list. These are not separate HOL declarations. -/

/-- Flapjack infrastructure for `has_lists_v_to_list`: a constructor-map entry at
    the list type number is either the empty-list or the cons-list stamp. `ctMapOk`
    forces the stamp's type identity to `list_type_num` (its `same_type` conjunct
    against the `::` entry of `ctMapHasLists`), and `ctMapHasLists` forbids every
    other constructor name at that stamp. Not a HOL declaration. -/
private theorem listStampShape
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    (hok : ctMapOk ctMap) (hlists : ctMapHasLists ctMap)
    (stamp : Stamp) (params : List MlString) (types : List SemanticT)
    (lookup : ctMap.lookup stamp = some (params, types, TlistNum)) :
    (stamp = .typeStamp (ofString "[]") listTypeNum ∧ params = [ofString "'a"] ∧ types = []) ∨
    (stamp = .typeStamp (ofString "::") listTypeNum ∧ params = [ofString "'a"] ∧
      types = [.var (ofString "'a"), Tlist (.var (ofString "'a"))]) := by
  obtain ⟨hcl1, hcl2, hcl3⟩ := hlists
  rw [ctMapOk] at hok
  obtain ⟨_, hok2, _, hok4⟩ := hok
  cases stamp with
  | exnStamp ex =>
    exact absurd (hok2 ex params types TlistNum lookup).2 (by simp [TlistNum, TexnNum])
  | typeStamp cn id =>
    have hid : id = listTypeNum := by
      have hs := hok4 (.typeStamp cn id) params types TlistNum
        (.typeStamp (ofString "::") listTypeNum) [ofString "'a"]
        [.var (ofString "'a"), Tlist (.var (ofString "'a"))] ⟨lookup, hcl2⟩
      simp [sameType] at hs
      exact hs
    rw [hid] at lookup ⊢
    have hcn : cn = ofString "::" ∨ cn = ofString "[]" := by
      by_cases h1 : cn = ofString "::"
      · exact Or.inl h1
      · by_cases h2 : cn = ofString "[]"
        · exact Or.inr h2
        · rw [hcl3 cn ⟨h1, h2⟩] at lookup
          simp at lookup
    rcases hcn with h | h
    · subst h
      rw [hcl2] at lookup
      simp only [Option.some.injEq, Prod.mk.injEq] at lookup
      obtain ⟨hp, ht, _⟩ := lookup
      exact Or.inr ⟨rfl, hp.symm, ht.symm⟩
    · subst h
      rw [hcl1] at lookup
      simp only [Option.some.injEq, Prod.mk.injEq] at lookup
      obtain ⟨hp, ht, _⟩ := lookup
      exact Or.inl ⟨rfl, hp.symm, ht.symm⟩

/-- Flapjack infrastructure for `has_lists_v_to_list`: substituting `'a` by the
    element type in the list-constructor argument types turns the typed value list
    into an empty or a two-element list. Not a HOL declaration. -/
private theorem listValueShape
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    {tvs : Nat} {tenvS : HolFiniteMapExact Nat StoreT} {t3 : SemanticT}
    {vs : List Value} {params : List MlString} {types : List SemanticT} {stamp : Stamp}
    (hok : ctMapOk ctMap) (hlists : ctMapHasLists ctMap)
    (lookup : ctMap.lookup stamp = some (params, types, TlistNum))
    (values : TypeVList tvs ctMap tenvS vs
      (types.map (typeSubst (typeSubstMap (params.zip [t3]))))) :
    (stamp = .typeStamp (ofString "[]") listTypeNum ∧ vs = []) ∨
    (stamp = .typeStamp (ofString "::") listTypeNum ∧
      ∃ head tail, vs = [head, tail] ∧ TypeV tvs ctMap tenvS head t3 ∧
        TypeV tvs ctMap tenvS tail (Tlist t3)) := by
  rcases listStampShape hok hlists stamp params types lookup with
    ⟨hstamp, hparams, htypes⟩ | ⟨hstamp, hparams, htypes⟩
  · subst htypes
    simp only [List.map_nil] at values
    cases values
    exact Or.inl ⟨hstamp, rfl⟩
  · subst htypes
    subst hparams
    have hmap : List.map (typeSubst (typeSubstMap ([ofString "'a"].zip [t3])))
        [.var (ofString "'a"), Tlist (.var (ofString "'a"))] = [t3, Tlist t3] := by
      simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil]
      rw [typeSubst_var_singleton, typeSubstMap_singleton_list]
    rw [hmap] at values
    cases values
    rename_i hhead htail
    cases htail
    rename_i htailv hnil
    cases hnil
    exact Or.inr ⟨hstamp, _, _, rfl, hhead, htailv⟩

/-- Flapjack infrastructure for `has_lists_v_to_list`: the char conjunct of
    `prim_canonical_values_thm` at a fixed dummy environment. Not a HOL declaration. -/
private theorem canonicalCharShape {tvs : Nat}
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    {tenvS : HolFiniteMapExact Nat StoreT} {v : Value}
    (hv : TypeV tvs ctMap tenvS v Tchar) (hok : ctMapOk ctMap) :
    ∃ c, v = .litv (.char c) := by
  obtain ⟨-, hchar, -, -⟩ := primCanonicalValues tvs ctMap tenvS v [] Tint Tint [] Tint
  exact hchar hv hok

/-- Flapjack infrastructure for `has_lists_v_to_list`: the string conjunct of
    `prim_canonical_values_thm` at a fixed dummy environment. Not a HOL declaration. -/
private theorem canonicalStringShape {tvs : Nat}
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    {tenvS : HolFiniteMapExact Nat StoreT} {v : Value}
    (hv : TypeV tvs ctMap tenvS v Tstring) (hok : ctMapOk ctMap) :
    ∃ s, v = .litv (.strLit s) := by
  obtain ⟨-, -, hstring, -⟩ := primCanonicalValues tvs ctMap tenvS v [] Tint Tint [] Tint
  exact hstring hv hok

/-- Canonical-map witness for the `has_lists_v_to_list` constructor-map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_hasListsValueToList_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map witness for the `has_lists_v_to_list` store-typing parameter. -/
theorem holFmapAsFiniteSupportParamWitness_hasListsValueToList_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport = tenvS := by
  cases tenvS
  rfl

/-- Original `has_lists_v_to_list` (`typeSoundScript.sml:138`, `[local]`): a value
    typed at a list type decodes to a value list whose members are typed at the
    element type, and the char and string decoders succeed when the element type
    is `Tchar` or `Tstring`. HOL states the three premises as one conjunction,
    kept as one Lean hypothesis. The source is `[local]`, so the
    evidence is the literal typed replay `has_lists_v_to_list_typed` in
    `scripts/hol-probes/type_sound_typed_probe.out`, which records `v :v` free
    after the explicit `ctMap tvs tenvS t3` quantifiers. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "has_lists_v_to_list"
  (fmap_as_finite_support_parameters := [ctMap, tenvS])]
theorem hasListsValueToList
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tvs : Nat) (tenvS : HolFiniteMapExact Nat StoreT) (t3 : SemanticT) (v : Value)
    (h : ctMapOk ctMap ∧ ctMapHasLists ctMap ∧ TypeV tvs ctMap tenvS v (Tlist t3)) :
    ∃ vs, valueToList v = some vs ∧
      List.Forall (fun x => TypeV tvs ctMap tenvS x t3) vs ∧
      (t3 = Tchar → ∃ vs, valueToCharList v = some vs) ∧
      (t3 = Tstring → ∃ str, valuesToString vs = some str) := by
  obtain ⟨hok, hlists, hv⟩ := h
  induction v using valueToList.induct with
  | case1 =>
    exact ⟨[], by simp [valueToList], by simp,
      fun _ => ⟨[], by simp [valueToCharList]⟩, fun _ => ⟨ofString "", rfl⟩⟩
  | case2 stamp hne =>
    cases hv with
    | constructor _ _ _ _ params _ _ types _ free arity values lookup =>
      rcases listValueShape hok hlists lookup values with ⟨hstamp, _⟩ | ⟨_, head, tail, hvs, _, _⟩
      · exact absurd hstamp hne
      · simp at hvs
  | case3 head tail ih =>
    cases hv with
    | constructor _ _ _ _ params _ _ types _ free arity values lookup =>
      rcases listValueShape hok hlists lookup values with
        ⟨hstamp, hvs⟩ | ⟨_, head', tail', hvs, hhead, htail⟩
      · exact absurd hstamp (by decide)
      · simp at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        obtain ⟨vs, hvl, hfa, hch, hst⟩ := ih htail
        refine ⟨head :: vs, ?_, (List.forall_cons _ _ _).mpr ⟨hhead, hfa⟩, ?_, ?_⟩
        · rw [valueToList.eq_def]
          simp only []
          rw [hvl]
          rfl
        · intro ht3
          subst ht3
          obtain ⟨c, hc⟩ := canonicalCharShape hhead hok
          obtain ⟨cs, hcs⟩ := hch rfl
          refine ⟨c :: cs, ?_⟩
          rw [hc, valueToCharList.eq_def]
          simp only []
          rw [hcs]
          rfl
        · intro ht3
          subst ht3
          obtain ⟨s, hs⟩ := canonicalStringShape hhead hok
          obtain ⟨str, hstr⟩ := hst rfl
          refine ⟨MlString.concat [s, str], ?_⟩
          rw [hs, valuesToString.eq_def]
          simp only []
          rw [hstr]
          rfl
  | case4 stamp head tail hne =>
    cases hv with
    | constructor _ _ _ _ params _ _ types _ free arity values lookup =>
      rcases listValueShape hok hlists lookup values with ⟨_, hvs⟩ | ⟨hstamp, _, _, _, _, _⟩
      · simp at hvs
      · exact absurd hstamp hne
  | case5 x hnil hcons =>
    cases hv with
    | constructor _ _ _ _ params stamp _ types _ free arity values lookup =>
      rcases listValueShape hok hlists lookup values with ⟨_, hvs⟩ | ⟨_, head, tail, hvs, _, _⟩
      · exact (hnil stamp (by simp [hvs])).elim
      · exact (hcons stamp head tail (by simp [hvs])).elim
    | recclosure _ _ _ env funs name _ tenv localEnv bindings tenvOk localOk closed constructors
        values typed lookup distinct member =>
      exact (notRecclosureType typed lookup (by simp [Tlist, TlistNum])).elim

/-- Flapjack infrastructure for `ctor_canonical_values_thm`: a constructor-map entry
    at the boolean type number is the `True` or the `False` stamp. `ctMapOk` forces
    the stamp's type identity to `bool_type_num` (its `same_type` conjunct against
    the `True` entry of `ctMapHasBools`), and `ctMapHasBools` forbids every other
    constructor name at that stamp. Not a HOL declaration. -/
private theorem boolStampShape
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    (hok : ctMapOk ctMap) (hbools : ctMapHasBools ctMap)
    (stamp : Stamp) (params : List MlString) (types : List SemanticT)
    (lookup : ctMap.lookup stamp = some (params, types, TboolNum)) :
    (stamp = .typeStamp (ofString "True") boolTypeNum ∧ params = [] ∧ types = []) ∨
    (stamp = .typeStamp (ofString "False") boolTypeNum ∧ params = [] ∧ types = []) := by
  obtain ⟨hbt, hbf, hbother⟩ := hbools
  rw [ctMapOk] at hok
  obtain ⟨_, hok2, _, hok4⟩ := hok
  cases stamp with
  | exnStamp ex =>
    exact absurd (hok2 ex params types TboolNum lookup).2 (by simp [TboolNum, TexnNum])
  | typeStamp cn id =>
    have hid : id = boolTypeNum := by
      have hs := hok4 (.typeStamp cn id) params types TboolNum
        (.typeStamp (ofString "True") boolTypeNum) [] [] ⟨lookup, hbt⟩
      simp [sameType] at hs
      exact hs
    rw [hid] at lookup ⊢
    have hcn : cn = ofString "True" ∨ cn = ofString "False" := by
      by_cases h1 : cn = ofString "True"
      · exact Or.inl h1
      · by_cases h2 : cn = ofString "False"
        · exact Or.inr h2
        · rw [hbother cn ⟨h1, h2⟩] at lookup
          simp at lookup
    rcases hcn with h | h
    · subst h
      rw [hbt] at lookup
      simp only [Option.some.injEq, Prod.mk.injEq] at lookup
      obtain ⟨hp, ht, _⟩ := lookup
      exact Or.inl ⟨rfl, hp.symm, ht.symm⟩
    · subst h
      rw [hbf] at lookup
      simp only [Option.some.injEq, Prod.mk.injEq] at lookup
      obtain ⟨hp, ht, _⟩ := lookup
      exact Or.inr ⟨rfl, hp.symm, ht.symm⟩

/-- Canonical-map witness for the `ctor_canonical_values_thm` constructor map. -/
theorem holFmapAsFiniteSupportParamWitness_ctorCanonicalValues_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map witness for the `ctor_canonical_values_thm` store typing. -/
theorem holFmapAsFiniteSupportParamWitness_ctorCanonicalValues_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport = tenvS := by
  cases tenvS
  rfl

/-- Original `ctor_canonical_values_thm` (`typeSoundScript.sml:184`): a value typed
    at `Tbool` is a boolean value; a value typed at a list type decodes to a value
    list whose members are typed at the element type (this conjunct is
    `has_lists_v_to_list`); and a value typed at `Tapp ts ti` whose stamp is looked
    up at the same type identity carries a stamp of the same type as that stamp.
    HOL states each conjunct's premises as one conjunction; Lean keeps one
    hypothesis per conjunct. The source has no explicit quantifiers, and its free
    variables appear in the order `tvs ctMap tenvS v t ts ti stamp tvs' ts'`, which
    Lean keeps, as recorded by the typed capture `ctor_canonical_values_thm_typed`. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "ctor_canonical_values_thm"
  (fmap_as_finite_support_parameters := [ctMap, tenvS])]
theorem ctorCanonicalValues
    (tvs : Nat)
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT)
    (v : Value) (t : SemanticT) (ts : List SemanticT) (ti : TypeIdent)
    (stamp : Stamp) (tvs' : List MlString) (ts' : List SemanticT) :
    (TypeV tvs ctMap tenvS v Tbool → ctMapOk ctMap → ctMapHasBools ctMap →
      ∃ b, v = boolValue b) ∧
    (TypeV tvs ctMap tenvS v (Tlist t) → ctMapOk ctMap → ctMapHasLists ctMap →
      ∃ vs, valueToList v = some vs ∧ List.Forall (fun x => TypeV tvs ctMap tenvS x t) vs ∧
        (t = Tchar → ∃ vs, valueToCharList v = some vs) ∧
        (t = Tstring → ∃ str, valuesToString vs = some str)) ∧
    (TypeV tvs ctMap tenvS v (.app ts ti) → ctMapOk ctMap →
      ctMap.lookup stamp = some (tvs', ts', ti) →
      (∃ cn n vs, sameType stamp (.typeStamp cn n) = true ∧
        v = .conv (some (.typeStamp cn n)) vs) ∨
      (∃ n vs, sameType stamp (.exnStamp n) = true ∧
        v = .conv (some (.exnStamp n)) vs)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hv hok hbools
    cases hv with
    | constructor _ _ _ _ params stamp0 _ types _ free arity values lookup =>
      rcases boolStampShape hok hbools stamp0 params types lookup with
        ⟨hstamp, hparams, htypes⟩ | ⟨hstamp, hparams, htypes⟩
      · subst hstamp
        subst hparams
        subst htypes
        simp only [List.map_nil] at values
        cases values
        exact ⟨true, rfl⟩
      · subst hstamp
        subst hparams
        subst htypes
        simp only [List.map_nil] at values
        cases values
        exact ⟨false, rfl⟩
    | recclosure _ _ _ env funs name _ tenv localEnv bindings tenvOk localOk closed constructors
        values typed lookup distinct member =>
      exact (notRecclosureType typed lookup (by simp [Tbool, TboolNum])).elim
  · intro hv hok hlists
    exact hasListsValueToList ctMap tvs tenvS t v ⟨hok, hlists, hv⟩
  · intro hv hok hlookup
    have hok4 := hok.2.2.2
    cases hv with
    | intLit | charLit | stringLit | word8Lit | word64Lit | float64Lit | tuple | reference
    | byteArray | array | vector | closure =>
      exact (notPrimConstructor hok stamp tvs' ts' _ (by decide) (by decide) hlookup).elim
    | recclosure _ _ _ env funs name _ tenv localEnv bindings tenvOk localOk closed constructors
        values typed lookup distinct member =>
      obtain ⟨a, b, ht, _⟩ := typeFunsTfn tenv (bindVarList 0 bindings (bindTvar tvs localEnv))
        funs bindings (.app ts ti) name ⟨typed, lookup⟩
      simp only [SemanticT.app.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact (notPrimConstructor hok stamp tvs' ts' TfnNum (by simp [primTypeNums])
        (by simp [TexnNum]) hlookup).elim
    | constructor _ _ _ _ params stamp0 _ types _ free arity values lookup0 =>
      have hsame := hok4 stamp0 params types ti stamp tvs' ts' ⟨lookup0, hlookup⟩
      cases stamp with
      | typeStamp cn n =>
        cases stamp0 with
        | typeStamp cn0 n0 =>
          have hs := hsame
          simp [sameType] at hs
          refine Or.inl ⟨cn0, n0, _, ?_, rfl⟩
          simp [sameType, hs]
        | exnStamp ex => simp [sameType] at hsame
      | exnStamp n =>
        cases stamp0 with
        | typeStamp cn0 n0 => simp [sameType] at hsame
        | exnStamp ex => exact Or.inr ⟨ex, _, by simp [sameType], rfl⟩

/-- Canonical-map witness for the `prim_canonical_Boolv_thm` constructor map. -/
theorem holFmapAsFiniteSupportParamWitness_primCanonicalBoolValue_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map witness for the `prim_canonical_Boolv_thm` store typing. -/
theorem holFmapAsFiniteSupportParamWitness_primCanonicalBoolValue_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport = tenvS := by
  cases tenvS
  rfl

/-- Original `prim_canonical_Boolv_thm` (`typeSoundScript.sml:678`): a value typed at
    `Tbool` is a boolean value. It is the first conjunct of
    `ctor_canonical_values_thm`, which is how HOL proves it. HOL states the three
    premises as one conjunction, kept as one Lean hypothesis, and the source's
    free variables appear in the order `tvs ctMap tenvS v`. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "prim_canonical_Boolv_thm"
  (fmap_as_finite_support_parameters := [ctMap, tenvS])]
theorem primCanonicalBoolValue
    (tvs : Nat)
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (v : Value)
    (h : TypeV tvs ctMap tenvS v Tbool ∧ ctMapOk ctMap ∧ ctMapHasBools ctMap) :
    ∃ b, v = boolValue b := by
  obtain ⟨hv, hok, hbools⟩ := h
  exact (ctorCanonicalValues tvs ctMap tenvS v Tint [] TintNum
    (.typeStamp (ofString "") 0) [] []).1 hv hok hbools

/-- Canonical-map witness for the `prim_canonical_Boolv_cases` constructor map. -/
theorem holFmapAsFiniteSupportParamWitness_primCanonicalBoolValue_cases_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map witness for the `prim_canonical_Boolv_cases` store typing. -/
theorem holFmapAsFiniteSupportParamWitness_primCanonicalBoolValue_cases_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport = tenvS := by
  cases tenvS
  rfl

/-- Original `prim_canonical_Boolv_cases` (`typeSoundScript.sml:681`, `[local]`): a
    value typed at `Tapp [] Tbool_num` is one of the two boolean values. HOL rewrites
    `Tbool` back to `Tapp [] Tbool_num`, applies `prim_canonical_Boolv_thm` and cases
    the boolean; Lean states it at the tagged `Tbool` abbrev and keeps HOL's
    conjunction premise as one hypothesis. The source is `[local]`, so the evidence is the literal
    typed replay `prim_canonical_Boolv_cases_typed` in
    `scripts/hol-probes/type_sound_typed_probe.out`, which records `Tapp [] Tbool_num`
    and `Boolv T ∨ Boolv F` with the free variables `tvs ctMap tenvS v`. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "prim_canonical_Boolv_cases"
  (fmap_as_finite_support_parameters := [ctMap, tenvS])]
theorem primCanonicalBoolValue_cases
    (tvs : Nat)
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (v : Value)
    (h : TypeV tvs ctMap tenvS v Tbool ∧ ctMapOk ctMap ∧ ctMapHasBools ctMap) :
    v = boolValue true ∨ v = boolValue false := by
  obtain ⟨b, hb⟩ := primCanonicalBoolValue tvs ctMap tenvS v h
  cases b with
  | false => exact Or.inr hb
  | true => exact Or.inl hb

/-- Canonical-map witness for the `type_all_env_extend` constructor-map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_typeAllEnv_extend_ctors
    (ctors : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctors) ctors.finiteSupport = ctors := by
  cases ctors
  rfl

/-- Canonical-map witness for the `type_all_env_extend` store-typing parameter. -/
theorem holFmapAsFiniteSupportParamWitness_typeAllEnv_extend_store
    (store : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup store) store.finiteSupport = store := by
  cases store
  rfl

/-- Original `type_all_env_extend` (`typeSoundScript.sml:2059`): extending both
    the semantic and the declarative environment preserves the constructor and
    value namespace agreement. HOL states the two premises as one conjunction,
    kept as one Lean hypothesis. `nsAll2NsAppendStd` is the copy of
    `nsAll2_nsAppend` carrying the standard `DecidableEq` instances that
    `typeAllEnv` was elaborated with. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "type_all_env_extend"
  (fmap_as_finite_support_parameters := [ctors, store])]
theorem typeAllEnv_extend
    (ctors : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (store : HolFiniteMapExact Nat StoreT)
    (env1 : SemEnv Value) (tenv1 : TypeEnv) (env2 : SemEnv Value) (tenv2 : TypeEnv)
    (h : typeAllEnv ctors store env1 tenv1 ∧ typeAllEnv ctors store env2 tenv2) :
    typeAllEnv ctors store (extendDecEnv env1 env2) (extendDecTenv tenv1 tenv2) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hc1, hv1⟩ := h1
  obtain ⟨hc2, hv2⟩ := h2
  refine ⟨?_, ?_⟩
  · exact NamespaceHOL.nsAll2NsAppendStd (typeCtor ctors)
      env1.c env2.c tenv1.c tenv2.c ⟨hc1, hc2⟩
  · exact NamespaceHOL.nsAll2NsAppendStd
      (fun x v entry => TypeV entry.1 ctors store v entry.2)
      env1.v env2.v tenv1.v tenv2.v ⟨hv1, hv2⟩

/-- Original `check_ctor_tenv_dups` (`typeSoundScript.sml:2052`, `[local]`): a list
    of type definitions accepted by the constructor-environment check has its
    duplicate-constructor check set for every entry. HOL inducts on the recursive
    `check_ctor_tenv` relation (`check_ctor_tenv_ind`) and unfolds the definition;
    Lean inducts on the definition list and unfolds `checkCtorTenv` the same way.
    HOL's Bool-valued `EVERY check_dup_ctors tds` is rendered as
    `∀ d ∈ tds, checkDupCtors d = true`, the same propositional rendering used for
    the other `EVERY` premises. The evidence is the literal typed replay
    `check_ctor_tenv_dups_typed` in `scripts/hol-probes/type_sound_typed_probe.out`. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "check_ctor_tenv_dups"]
theorem checkCtorTenvDups (env : TenvAbbrev) (tds : TypeDef) :
    checkCtorTenv env tds → ∀ d ∈ tds, checkDupCtors d = true := by
  induction tds with
  | nil =>
    intro _ d hd
    simp at hd
  | cons td rest ih =>
    intro h d hd
    obtain ⟨tvs, name, ctors⟩ := td
    simp only [checkCtorTenv] at h
    obtain ⟨hdup, -, -, -, htail⟩ := h
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hmem
    · exact hdup
    · exact ih htail d hmem

/-- Canonical-map witness for the `type_sound_invariant_union` constructor map. -/
theorem holFmapAsFiniteSupportParamWitness_typeSoundInvariant_union_ctors
    (ctors : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctors) ctors.finiteSupport = ctors := by
  cases ctors
  rfl

/-- Canonical-map witness for the `type_sound_invariant_union` store typing. -/
theorem holFmapAsFiniteSupportParamWitness_typeSoundInvariant_union_store
    (store : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup store) store.finiteSupport = store := by
  cases store
  rfl

/-- Original `type_sound_invariant_union` (`typeSoundScript.sml:2043`, `[local]`):
    the invariant holds for the first identifier set whenever it holds for the union
    of two identifier sets. HOL's `∪` on `num set` is rendered by the Flapjack helper
    `unionTypeIds`, definitionally `fun id => tids1 id ∨ tids2 id`; only
    `consistentCtMap` inspects the identifier set, so the proof weakens its first
    conjunct. The evidence is the literal typed replay
    `type_sound_invariant_union_typed`. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "type_sound_invariant_union"
  (fmap_as_finite_support_parameters := [ctors, store])]
theorem typeSoundInvariant_union {σ : Type} (st : State σ) (env : SemEnv Value)
    (ctors : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (store : HolFiniteMapExact Nat StoreT) (tids1 tids2 : TypeIds) (tenv : TypeEnv)
    (h : typeSoundInvariant st env ctors store (unionTypeIds tids1 tids2) tenv) :
    typeSoundInvariant st env ctors store tids1 tenv := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, ⟨?_, h3.2⟩, h4, h5⟩
  intro id hid
  exact h3.1 id (Or.inl hid)

/-- Canonical-map witness for the `store_type_extension_def` first map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_storeTypeExtension_tenvS1 {α β : Type}
    (tenvS1 : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS1) tenvS1.finiteSupport = tenvS1 := by
  cases tenvS1
  rfl

/-- Canonical-map witness for the `store_type_extension_def` second map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_storeTypeExtension_tenvS2 {α β : Type}
    (tenvS2 : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS2) tenvS2.finiteSupport = tenvS2 := by
  cases tenvS2
  rfl

/-- Canonical-map witness for the `store_type_extension_def` existential map.
HOL's existential binder `tenvS'` is renamed `tenvSImpl` because the qualifier
witness-name check cannot match a prime-suffixed binder; the renaming is
alpha-equivalent. -/
theorem holFmapAsFiniteSupportExistentialWitness_storeTypeExtension_tenvSImpl
    {α β : Type} (tenvSImpl : HolFiniteMapExact α β) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad tenvSImpl)).lookup = tenvSImpl.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad tenvSImpl)).finiteSupport =
        tenvSImpl.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad tenvSImpl) = tenvSImpl := by
  cases tenvSImpl
  exact ⟨rfl, rfl, rfl⟩

/-- Original `store_type_extension_def` (`typeSoundScript.sml:505`): the store typing
    `tenvS2` extends `tenvS1` when it is a left-biased union with a map whose defined
    keys are disjoint from `tenvS1`'s. HOL's `⊌` is the tagged `union` and `FLOOKUP`
    is the carrier's `lookup`. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "store_type_extension_def"
  (fmap_as_finite_support_parameters := [tenvS1, tenvS2])
  (fmap_as_finite_support_existentials := [tenvSImpl])]
def storeTypeExtension {α β : Type} (tenvS1 : HolFiniteMapExact α β)
    (tenvS2 : HolFiniteMapExact α β) : Prop :=
  ∃ tenvSImpl : HolFiniteMapExact α β,
    tenvS2 = union tenvSImpl tenvS1 ∧
    ∀ l : α, tenvSImpl.lookup l = (none : Option β) ∨ tenvS1.lookup l = (none : Option β)

/-- Canonical-map witness for the `store_type_extension_refl` map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_storeTypeExtension_refl_tenvS {α β : Type}
    (tenvS : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport = tenvS := by
  cases tenvS
  rfl

/-- Original `store_type_extension_refl` (`typeSoundScript.sml:520`): every store
    typing extends itself, witnessed by the empty map. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "store_type_extension_refl"
  (fmap_as_finite_support_parameters := [tenvS])]
theorem storeTypeExtension_refl {α β : Type} (tenvS : HolFiniteMapExact α β) :
    storeTypeExtension tenvS tenvS := by
  refine ⟨empty, ?_, ?_⟩
  · have hident : union empty tenvS = tenvS := by
      cases tenvS
      rfl
    exact hident.symm
  · intro l
    exact Or.inl rfl

/-- Original `weakS_def` (`weakeningScript.sml:19`): the store typing `tenvS` weakens
    to `tenvS'` exactly when `tenvS'` is a submap of `tenvS`. HOL's `\u2291` is the
    tagged `submap`. -/
@[hol "cakeml/semantics/proofs/weakeningScript.sml" "weakS_def"
  (fmap_as_finite_support_relation := [tenvS, tenvS'])]
def weakS {α β : Type} (tenvS : HolFiniteMapExact α β)
    (tenvS' : HolFiniteMapExact α β) : Prop :=
  submap tenvS' tenvS

/-- Canonical-map witness for the `weakS_refl` map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_weakS_refl_tenvS {α β : Type}
    (tenvS : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport = tenvS := by
  cases tenvS
  rfl

/-- Original `weakS_refl` (`weakeningScript.sml:62`): the store-typing weakening is
    reflexive. HOL unfolds `weakS` and uses `SUBMAP_refl`; Lean uses the tagged
    `submap_refl`. The source is polymorphic in the map key and value types, which
    Lean keeps. -/
@[hol "cakeml/semantics/proofs/weakeningScript.sml" "weakS_refl"
  (fmap_as_finite_support_parameters := [tenvS])]
theorem weakS_refl {α β : Type} (tenvS : HolFiniteMapExact α β) : weakS tenvS tenvS :=
  submap_refl tenvS

/-- Canonical-map witness for the `weakS_bind` map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_weakS_bind_tenvS {α β : Type}
    (tenvS : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport = tenvS := by
  cases tenvS
  rfl

/-- Original `weakS_bind` (`weakeningScript.sml:68`): updating a store typing at an
    undefined location weakens to the original. HOL's `tenvS |+ (l,t)` is the tagged
    `update`; `FLOOKUP tenvS l = NONE` is `tenvS.lookup l = none`. The `BEq`/`LawfulBEq`
    instances are the same rendering of HOL's type equality that the tagged `update`
    carries, and the source's polymorphic key and value types are kept. -/
@[hol "cakeml/semantics/proofs/weakeningScript.sml" "weakS_bind"
  (fmap_as_finite_support_parameters := [tenvS])]
theorem weakS_bind {α β : Type} [BEq α] [LawfulBEq α] (l : α) (t : β)
    (tenvS : HolFiniteMapExact α β) (h : tenvS.lookup l = none) :
    weakS (tenvS.update (l, t)) tenvS := by
  intro key value found
  by_cases hk : l == key
  · have hkey : l = key := beq_iff_eq.mp hk
    rw [← hkey, h] at found
    cases found
  · simpa [HolFiniteMapExact.update, FUPDATE, hk] using found

/-- Canonical-map witness for the `store_type_extension_weakS` first map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_storeTypeExtension_weakS_tenvS1 {α β : Type}
    (tenvS1 : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS1) tenvS1.finiteSupport = tenvS1 := by
  cases tenvS1
  rfl

/-- Canonical-map witness for the `store_type_extension_weakS` second map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_storeTypeExtension_weakS_tenvS2 {α β : Type}
    (tenvS2 : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS2) tenvS2.finiteSupport = tenvS2 := by
  cases tenvS2
  rfl

/-- Original `store_type_extension_weakS` (`typeSoundScript.sml:511`): a store-type
    extension is a weakening. HOL proves it by unfolding both definitions; Lean
    uses the tagged `lookup_union` and the disjointness side condition. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "store_type_extension_weakS"
  (fmap_as_finite_support_parameters := [tenvS1, tenvS2])]
theorem storeTypeExtension_weakS {α β : Type} (tenvS1 : HolFiniteMapExact α β)
    (tenvS2 : HolFiniteMapExact α β) (h : storeTypeExtension tenvS1 tenvS2) :
    weakS tenvS2 tenvS1 := by
  obtain ⟨tenvS', hEq, hdisj⟩ := h
  intro key value hlookup
  rw [hEq, lookup_union]
  cases h' : tenvS'.lookup key with
  | none => exact hlookup
  | some w =>
    have hnone : tenvS1.lookup key = none := by
      rcases hdisj key with h1 | h2
      · exact absurd h1 (by
          rw [h']
          simp)
      · exact h2
    rw [hnone] at hlookup
    cases hlookup

/-- Flapjack infrastructure for `store_type_extension_trans`: left-biased union is
    associative on the canonical carrier. HOL's `FUNION_ASSOC` is not ported as a
    separate declaration. -/
theorem union_assoc {α β : Type} (a b c : HolFiniteMapExact α β) :
    union (union a b) c = union a (union b c) := by
  cases a with
  | mk la fa =>
    cases b with
    | mk lb fb =>
      cases c with
      | mk lc fc =>
        simp only [union]
        congr 1
        funext key
        cases hla : la key with
        | none =>
          cases hlb : lb key with
          | none => rfl
          | some v => rfl
        | some v => rfl

/-- Canonical-map witness for the `store_type_extension_trans` first map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_storeTypeExtension_trans_s1 {α β : Type}
    (s1 : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup s1) s1.finiteSupport = s1 := by
  cases s1
  rfl

/-- Canonical-map witness for the `store_type_extension_trans` second map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_storeTypeExtension_trans_s2 {α β : Type}
    (s2 : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup s2) s2.finiteSupport = s2 := by
  cases s2
  rfl

/-- Canonical-map witness for the `store_type_extension_trans` third map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_storeTypeExtension_trans_s3 {α β : Type}
    (s3 : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup s3) s3.finiteSupport = s3 := by
  cases s3
  rfl

/-- Original `store_type_extension_trans` (`typeSoundScript.sml:528`): store-type
    extension is transitive. HOL states the two premises as one conjunction, kept
    as one Lean hypothesis, and uses the associativity of `union` in
    place of HOL's `FUNION_ASSOC`. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "store_type_extension_trans"
  (fmap_as_finite_support_parameters := [s1, s2, s3])]
theorem storeTypeExtension_trans {α β : Type} (s1 : HolFiniteMapExact α β)
    (s2 : HolFiniteMapExact α β) (s3 : HolFiniteMapExact α β)
    (h : storeTypeExtension s1 s2 ∧ storeTypeExtension s2 s3) :
    storeTypeExtension s1 s3 := by
  obtain ⟨h12, h23⟩ := h
  obtain ⟨s2', hEq12, hdisj12⟩ := h12
  obtain ⟨s3', hEq23, hdisj23⟩ := h23
  refine ⟨union s3' s2', ?_, ?_⟩
  · rw [hEq23, hEq12, union_assoc]
  · intro l
    cases h1 : s1.lookup l with
    | none => exact Or.inr rfl
    | some v =>
      have hs2' : s2'.lookup l = none := by
        rcases hdisj12 l with h | h
        · exact h
        · rw [h1] at h
          cases h
      have hs3' : s3'.lookup l = none := by
        rcases hdisj23 l with h | h
        · exact h
        · rw [hEq12, lookup_union, hs2'] at h
          rw [h1] at h
          cases h
      rw [lookup_union, hs3', hs2']
      exact Or.inl rfl

private theorem forall_of_forall_mem {α : Type} {p : α → Prop} {xs : List α}
    (h : ∀ x ∈ xs, p x) : List.Forall p xs :=
  List.forall_iff_forall_mem.mpr h

private theorem typeV_litSameType {tvs : Nat} {ctors : CtorTypes} {store : StoreTypes}
    {a b : Lit} {t : SemanticT}
    (h1 : TypeV tvs ctors store (.litv a) t)
    (h2 : TypeV tvs ctors store (.litv b) t) :
    litSameType a b = true := by
  cases h1
  all_goals cases h2
  all_goals simp [litSameType]

private theorem typeV_loc_flag {tvs : Nat} {ctors : CtorTypes} {store : StoreTypes}
    {flag : Bool} {n : Nat} {t : SemanticT}
    (h : TypeV tvs ctors store (.loc flag n) t) : flag = true := by
  cases h
  all_goals rfl

private def valueTag : Value → Nat
  | .litv _ => 0
  | .loc _ _ => 1
  | .conv _ _ => 2
  | .vectorv _ => 3
  | .closure _ _ _ => 4
  | .recclosure _ _ _ => 4
  | .env _ _ => 5

private def categoryOfType : SemanticT → Nat
  | .app _ id =>
      if id = TintNum ∨ id = TcharNum ∨ id = TstringNum ∨ id = Tword8Num ∨
          id = Tword64Num ∨ id = TdoubleNum then 0
      else if id = TrefNum ∨ id = Tword8arrayNum ∨ id = TarrayNum then 1
      else if id = TtupNum then 2
      else if id = TvectorNum then 3
      else if id = TfnNum then 4
      else 2
  | _ => 5

set_option linter.unusedSimpArgs false in
private theorem typeV_valueTag {tvs : Nat} {ctors : CtorTypes} {store : StoreTypes}
    {v : Value} {t : SemanticT} (hok : ctMapOk ctors)
    (h : TypeV tvs ctors store v t) : valueTag v = categoryOfType t := by
  cases h with
  | intLit =>
    simp [valueTag, categoryOfType, Tint, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TvectorNum,
      TfnNum]
  | charLit =>
    simp [valueTag, categoryOfType, Tchar, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TvectorNum,
      TfnNum]
  | stringLit =>
    simp [valueTag, categoryOfType, Tstring, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TvectorNum,
      TfnNum]
  | word8Lit =>
    simp [valueTag, categoryOfType, Tword8, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TvectorNum,
      TfnNum]
  | word64Lit =>
    simp [valueTag, categoryOfType, Tword64, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TvectorNum,
      TfnNum]
  | float64Lit =>
    simp [valueTag, categoryOfType, Tdouble, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TvectorNum,
      TfnNum]
  | constructor _ _ _ _ _ stamp _ types id _ _ _ lookup =>
    cases stamp with
    | typeStamp cn n =>
      have hnot : id ∉ primTypeNums := hok.2.2.1 cn n _ types id lookup
      simp only [primTypeNums] at hnot
      simp only [valueTag, categoryOfType]
      have h1 : ¬(id = TintNum ∨ id = TcharNum ∨ id = TstringNum ∨ id = Tword8Num ∨
          id = Tword64Num ∨ id = TdoubleNum) := by
        rintro (h' | h' | h' | h' | h' | h')
        · exact hnot (by simp [h', TintNum])
        · exact hnot (by simp [h', TcharNum])
        · exact hnot (by simp [h', TstringNum])
        · exact hnot (by simp [h', Tword8Num])
        · exact hnot (by simp [h', Tword64Num])
        · exact hnot (by simp [h', TdoubleNum])
      have h2 : ¬(id = TrefNum ∨ id = Tword8arrayNum ∨ id = TarrayNum) := by
        rintro (h' | h' | h')
        · exact hnot (by simp [h', TrefNum])
        · exact hnot (by simp [h', Tword8arrayNum])
        · exact hnot (by simp [h', TarrayNum])
      have h3 : id ≠ TtupNum := fun h' => hnot (by simp [h', TtupNum])
      have h4 : id ≠ TvectorNum := fun h' => hnot (by simp [h', TvectorNum])
      have h5 : id ≠ TfnNum := fun h' => hnot (by simp [h', TfnNum])
      simp [h1, h2, h3, h4, h5]
    | exnStamp ex =>
      have hentry := hok.2.1 ex _ types id lookup
      have hid : id = TexnNum := hentry.2
      subst hid
      simp [valueTag, categoryOfType, TexnNum, TintNum, TcharNum, TstringNum,
        Tword8Num, Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum,
        TvectorNum, TfnNum]
  | tuple =>
    simp [valueTag, categoryOfType, Ttup, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TvectorNum,
      TfnNum]
  | closure =>
    simp [valueTag, categoryOfType, Tfn, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TvectorNum,
      TfnNum]
  | recclosure _ _ _ env funs name _ _ _ bindings _ _ _ _ _ typed lookup _ _ =>
    obtain ⟨t1, t2, hty, _⟩ := typeFunsTfn _ _ funs bindings _ name ⟨typed, lookup⟩
    subst hty
    simp [valueTag, categoryOfType, Tfn, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TvectorNum,
      TfnNum]
  | reference =>
    simp [valueTag, categoryOfType, Tref, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TvectorNum,
      TfnNum]
  | byteArray =>
    simp [valueTag, categoryOfType, Tword8array, TintNum, TcharNum, TstringNum,
      Tword8Num, Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum,
      TvectorNum, TfnNum]
  | array =>
    simp [valueTag, categoryOfType, Tarray, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TvectorNum,
      TfnNum]
  | vector =>
    simp [valueTag, categoryOfType, Tvector, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TvectorNum,
      TfnNum]

private theorem typeV_sameTag {tvs : Nat} {ctors : CtorTypes} {store : StoreTypes}
    {v1 v2 : Value} {t : SemanticT} (hok : ctMapOk ctors)
    (h1 : TypeV tvs ctors store v1 t) (h2 : TypeV tvs ctors store v2 t) :
    valueTag v1 = valueTag v2 := by
  rw [typeV_valueTag hok h1, typeV_valueTag hok h2]

private theorem typeV_conv_lists {tvs : Nat} {ctors : CtorTypes} {store : StoreTypes}
    {a : Option Stamp} {xs ys : List Value} {t : SemanticT}
    (h1 : TypeV tvs ctors store (.conv a xs) t)
    (h2 : TypeV tvs ctors store (.conv a ys) t) :
    ∃ ts, List.Forall₂ (TypeV tvs ctors store) xs ts ∧
      List.Forall₂ (TypeV tvs ctors store) ys ts := by
  cases a with
  | none =>
    cases h1 with
    | tuple _ _ _ vs types values =>
      cases h2 with
      | tuple _ _ _ vs2 types2 values2 =>
        exact ⟨types, (typeVList_iff tvs ctors store xs types).mp values,
          (typeVList_iff tvs ctors store ys types).mp values2⟩
  | some stamp =>
    cases h1 with
    | constructor _ _ _ vs params _ args types id _ _ values lookup =>
      cases h2 with
      | constructor _ _ _ vs2 params2 _ _ types2 _ _ _ values2 lookup2 =>
        have hEq : (params, types, id) = (params2, types2, id) := by
          rw [lookup] at lookup2
          exact Option.some.inj lookup2
        simp only [Prod.mk.injEq] at hEq
        obtain ⟨rfl, rfl, _⟩ := hEq
        exact ⟨types.map (typeSubst (typeSubstMap (params.zip args))),
          (typeVList_iff tvs ctors store xs _).mp values,
          (typeVList_iff tvs ctors store ys _).mp values2⟩

private theorem typeV_conv_ctorSameType {tvs : Nat} {ctors : CtorTypes}
    {store : StoreTypes} {a b : Option Stamp} {xs ys : List Value}
    {t : SemanticT} (hok : ctMapOk ctors)
    (h1 : TypeV tvs ctors store (.conv a xs) t)
    (h2 : TypeV tvs ctors store (.conv b ys) t) :
    ctorSameType a b = true := by
  cases a with
  | none =>
    cases b with
    | none => simp [ctorSameType]
    | some stamp =>
      cases h1 with
      | tuple _ _ _ vs types values =>
        cases h2 with
        | constructor _ _ _ vs2 params _ _ types2 _ _ _ values2 lookup =>
          exact (notPrimConstructor hok stamp params types2 TtupNum
            (by simp [primTypeNums]) (by simp [TtupNum, TexnNum]) lookup).elim
  | some stamp1 =>
    cases b with
    | none =>
      cases h1 with
      | constructor _ _ _ vs params _ _ types id _ _ values lookup =>
        cases h2 with
        | tuple _ _ _ vs2 types2 values2 =>
          exact (notPrimConstructor hok stamp1 params types TtupNum
            (by simp [primTypeNums]) (by simp [TtupNum, TexnNum]) lookup).elim
    | some stamp2 =>
      cases h1 with
      | constructor _ _ _ vs params1 _ _ types1 id1 _ _ values lookup1 =>
        cases h2 with
        | constructor _ _ _ vs2 params2 _ _ types2 _ _ _ values2 lookup2 =>
          have hsame := hok.2.2.2 stamp1 params1 types1 id1 stamp2
            params2 types2 ⟨lookup1, lookup2⟩
          simpa [ctorSameType] using hsame

/-- Canonical-map witness for `eq_same_type`'s constructor map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_eqSameType_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map witness for `eq_same_type`'s store-typing parameter. -/
theorem holFmapAsFiniteSupportParamWitness_eqSameType_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport = tenvS := by
  cases tenvS
  rfl

set_option linter.unusedVariables false in
/-- Original `eq_same_type` (`typeSoundScript.sml:239`, `[local]`): comparing two
    values typed at the same type never produces `Eq_type_error`. HOL keeps the
    unused `cns` at two independent type variables; Lean binds those as `{α β : Type}`
    and keeps the per-conjunct binder order. The shared induction follows HOL's
    `do_eq_ind` over the mutually recursive comparison, with case lemmas along
    HOL's value pairs. Proof length: HOL's proof is 59 lines; this port is 313
    lines (166 own plus 147 private-helper lines counted by proof-length.py,
    about 5.3x); the excess is explicit TypeV shape classification and case
    analysis that HOL's `type_v_cases` and `ctMap_ok_def` automation collapses. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "eq_same_type"
  (fmap_as_finite_support_parameters := [ctMap, tenvS])]
theorem eqSameType {α β : Type} :
    (∀ (v1 v2 : Value) (tvs : Nat)
      (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
      (cns : α) (tenvS : HolFiniteMapExact Nat StoreT) (t : SemanticT),
      ctMapOk ctMap ∧ TypeV tvs ctMap tenvS v1 t ∧
        TypeV tvs ctMap tenvS v2 t → doEq v1 v2 ≠ .typeError) ∧
    (∀ (vs1 vs2 : List Value) (tvs : Nat)
      (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
      (cns : β) (tenvS : HolFiniteMapExact Nat StoreT) (ts : List SemanticT),
      ctMapOk ctMap ∧ List.Forall₂ (TypeV tvs ctMap tenvS) vs1 ts ∧
        List.Forall₂ (TypeV tvs ctMap tenvS) vs2 ts →
      doEqList vs1 vs2 ≠ .typeError) := by
  let P : Value → Value → Prop := fun v1 v2 =>
    ∀ (tvs : Nat)
      (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
      (tenvS : HolFiniteMapExact Nat StoreT) (t : SemanticT),
      ctMapOk ctMap ∧ TypeV tvs ctMap tenvS v1 t ∧
        TypeV tvs ctMap tenvS v2 t → doEq v1 v2 ≠ .typeError
  let Q : List Value → List Value → Prop := fun vs1 vs2 =>
    ∀ (tvs : Nat)
      (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
      (tenvS : HolFiniteMapExact Nat StoreT) (ts : List SemanticT),
      ctMapOk ctMap ∧ List.Forall₂ (TypeV tvs ctMap tenvS) vs1 ts ∧
        List.Forall₂ (TypeV tvs ctMap tenvS) vs2 ts →
      doEqList vs1 vs2 ≠ .typeError
  have hmain : (∀ a b, P a b) ∧ (∀ xs ys, Q xs ys) := by
    refine doEq.mutual_induct P Q ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_
    · intro a b hlit tvs ctors store t h
      simp [doEq, hlit]
    · intro a b hlit tvs ctors store t h
      obtain ⟨hok, h1, h2⟩ := h
      exact (hlit (typeV_litSameType h1 h2)).elim
    · intro a x b y hflag tvs ctors store t h
      simp [doEq, hflag]
    · intro a x b y hflag tvs ctors store t h
      obtain ⟨hok, h1, h2⟩ := h
      have ha := typeV_loc_flag h1
      have hb := typeV_loc_flag h2
      subst ha
      subst hb
      exact (hflag rfl).elim
    · intro a xs b ys hcond ih tvs ctors store t h
      obtain ⟨hok, h1, h2⟩ := h
      obtain ⟨rfl, hlen⟩ := hcond
      obtain ⟨ts, hxs, hys⟩ := typeV_conv_lists h1 h2
      have hne := ih tvs ctors store ts ⟨hok, hxs, hys⟩
      simpa [doEq, hlen] using hne
    · intro a xs b ys hcond hct tvs ctors store t h
      simp [doEq, hcond, hct]
    · intro a xs b ys hcond hct tvs ctors store t h
      obtain ⟨hok, h1, h2⟩ := h
      exact (hct (typeV_conv_ctorSameType hok h1 h2)).elim
    · intro xs ys hlen ih tvs ctors store t h
      obtain ⟨hok, h1, h2⟩ := h
      cases h1 with
      | vector _ _ _ vs t1 _ values =>
        cases h2 with
        | vector _ _ _ vs2 _ _ values2 =>
          have hforall1 := forall_of_forall_mem values
          have hxs := (everyListRel tvs ctors store t1 xs).mp hforall1
          have hforall2 := forall_of_forall_mem values2
          have hys0 := (everyListRel tvs ctors store t1 ys).mp hforall2
          have hys : List.Forall₂ (TypeV tvs ctors store) ys
              (List.replicate xs.length t1) := by
            simpa [hlen] using hys0
          have hne := ih tvs ctors store (List.replicate xs.length t1)
            ⟨hok, hxs, hys⟩
          simpa [doEq, hlen] using hne
    · intro xs ys hlen tvs ctors store t h
      simp [doEq, hlen]
    · intro a a1 a2 a3 a4 a5 tvs ctors store t h
      simp [doEq]
    · intro a a1 a2 a3 a4 a5 tvs ctors store t h
      simp [doEq]
    · intro a a1 a2 a3 a4 a5 tvs ctors store t h
      simp [doEq]
    · intro a a1 a2 a3 a4 a5 tvs ctors store t h
      simp [doEq]
    · intro a gen1 id1 b gen2 id2 tvs ctors store t h
      simp [doEq]
    · intro first second hlit hloc hconv hvec hcc hcr hrc hrr henv tvs ctors store t h
      obtain ⟨hok, h1, h2⟩ := h
      have htag := typeV_sameTag hok h1 h2
      cases first with
      | litv a =>
        cases second with
        | litv b => exact (hlit a b rfl rfl).elim
        | loc b y => simp [valueTag] at htag
        | conv b ys => simp [valueTag] at htag
        | vectorv ys => simp [valueTag] at htag
        | closure env n e => simp [valueTag] at htag
        | recclosure env funs n => simp [valueTag] at htag
        | env env p => cases h2
      | loc a x =>
        cases second with
        | litv b => simp [valueTag] at htag
        | loc b y => exact (hloc a x b y rfl rfl).elim
        | conv b ys => simp [valueTag] at htag
        | vectorv ys => simp [valueTag] at htag
        | closure env n e => simp [valueTag] at htag
        | recclosure env funs n => simp [valueTag] at htag
        | env env p => cases h2
      | conv a xs =>
        cases second with
        | litv b => simp [valueTag] at htag
        | loc b y => simp [valueTag] at htag
        | conv b ys => exact (hconv a xs b ys rfl rfl).elim
        | vectorv ys => simp [valueTag] at htag
        | closure env n e => simp [valueTag] at htag
        | recclosure env funs n => simp [valueTag] at htag
        | env env p => cases h2
      | vectorv xs =>
        cases second with
        | litv b => simp [valueTag] at htag
        | loc b y => simp [valueTag] at htag
        | conv b ys => simp [valueTag] at htag
        | vectorv ys => exact (hvec xs ys rfl rfl).elim
        | closure env n e => simp [valueTag] at htag
        | recclosure env funs n => simp [valueTag] at htag
        | env env p => cases h2
      | closure env n e =>
        cases second with
        | litv b => simp [valueTag] at htag
        | loc b y => simp [valueTag] at htag
        | conv b ys => simp [valueTag] at htag
        | vectorv ys => simp [valueTag] at htag
        | closure env2 n2 e2 => exact (hcc env n e env2 n2 e2 rfl rfl).elim
        | recclosure env2 funs2 n2 =>
          exact (hcr env n e env2 funs2 n2 rfl rfl).elim
        | env env2 p => cases h2
      | recclosure env funs n =>
        cases second with
        | litv b => simp [valueTag] at htag
        | loc b y => simp [valueTag] at htag
        | conv b ys => simp [valueTag] at htag
        | vectorv ys => simp [valueTag] at htag
        | closure env2 n2 e2 => exact (hrc env funs n env2 n2 e2 rfl rfl).elim
        | recclosure env2 funs2 n2 =>
          exact (hrr env funs n env2 funs2 n2 rfl rfl).elim
        | env env2 p => cases h2
      | env env p => cases h1
    · intro tvs ctors store ts h
      simp [doEqList]
    · intro x xs y ys hfalse ih tvs ctors store ts h
      simp [doEqList, hfalse]
    · intro x xs y ys htrue ihP ihQ tvs ctors store ts h
      obtain ⟨hok, h1, h2⟩ := h
      cases ts with
      | nil => cases h1
      | cons t ts' =>
        obtain ⟨hx, htailx⟩ := List.forall₂_cons.mp h1
        obtain ⟨hy, htailey⟩ := List.forall₂_cons.mp h2
        have htail := ihQ tvs ctors store ts' ⟨hok, htailx, htailey⟩
        simpa [doEqList, htrue] using htail
    · intro x xs y ys htyperr ih tvs ctors store ts h
      obtain ⟨hok, h1, h2⟩ := h
      cases ts with
      | nil => cases h1
      | cons t ts' =>
        obtain ⟨hx, _⟩ := List.forall₂_cons.mp h1
        obtain ⟨hy, _⟩ := List.forall₂_cons.mp h2
        exact (ih tvs ctors store t ⟨hok, hx, hy⟩ htyperr).elim
    · intro first second hnil hcons tvs ctors store ts h
      cases first with
      | nil =>
        cases second with
        | nil => exact (hnil rfl rfl).elim
        | cons y ys => simp [doEqList]
      | cons x xs =>
        cases second with
        | nil => simp [doEqList]
        | cons y ys => exact (hcons x xs y ys rfl rfl).elim
  constructor
  · intro v1 v2 tvs ctMap cns tenvS t h
    exact hmain.1 v1 v2 tvs ctMap tenvS t h
  · intro vs1 vs2 tvs ctMap cns tenvS ts h
    exact hmain.2 vs1 vs2 tvs ctMap tenvS ts h

/-- Canonical-map witness for `type_e_con_check`'s constructor map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_typeE_conCheck_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Original `type_e_con_check` (`typeSoundScript.sml:2069`): well-typed
    expressions have every constructor application checked against the runtime
    constructor namespace. HOL states the three conjuncts with free `ctMap` and
    `envc`; Lean binds those two first and renders `EVERY` by `List.all = true`.
    The proof follows the mutual `TypeE`/`TypeEs`/`TypeFuns`/`TypeBranches`
    induction, with `type_env_conv_thm` and `type_es_length` discharging the
    constructor arity check. Proof length: HOL's proof is 18 lines; this port is
    125 lines (about 6.9x); the excess is explicit mutual-induction cases and
    every-expression traversal lemmas where HOL's `rw[] >> fs[]` automation
    closes most rules. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "type_e_con_check"
  (fmap_as_finite_support_parameters := [ctMap])]
theorem typeE_conCheck
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (envc : Flapjack.NamespaceHOL.Namespace MlString MlString (Nat × Stamp)) :
    (∀ (tenv : TypeEnv) (tenvE : TenvValExp) (e : AstHOL.Exp) (t : SemanticT),
      TypeE tenv tenvE e t →
      Flapjack.NamespaceHOL.nsAll2 (typeCtor ctMap) envc tenv.c →
      everyExp (oneConCheck envc) e = true) ∧
    (∀ (tenv : TypeEnv) (tenvE : TenvValExp) (es : List AstHOL.Exp)
      (ts : List SemanticT),
      TypeEs tenv tenvE es ts →
      Flapjack.NamespaceHOL.nsAll2 (typeCtor ctMap) envc tenv.c →
      es.all (fun e => everyExp (oneConCheck envc) e) = true) ∧
    (∀ (tenv : TypeEnv) (tenvE : TenvValExp)
      (funs : List (MlString × MlString × AstHOL.Exp))
      (env : List (MlString × SemanticT)),
      TypeFuns tenv tenvE funs env →
      Flapjack.NamespaceHOL.nsAll2 (typeCtor ctMap) envc tenv.c →
      funs.all (fun entry => everyExp (oneConCheck envc) entry.2.2) = true) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro tenv tenvE eOrEsOrFuns tOrTsOrEnv typed
    let P := fun (tenvE : TenvValExp) (e : AstHOL.Exp) (t : SemanticT)
      (_ : TypeE tenv tenvE e t) =>
      Flapjack.NamespaceHOL.nsAll2 (typeCtor ctMap) envc tenv.c →
        everyExp (oneConCheck envc) e = true
    let Ps := fun (tenvE : TenvValExp) (es : List AstHOL.Exp) (ts : List SemanticT)
      (_ : TypeEs tenv tenvE es ts) =>
      Flapjack.NamespaceHOL.nsAll2 (typeCtor ctMap) envc tenv.c →
        es.all (fun e => everyExp (oneConCheck envc) e) = true
    let Pf := fun (tenvE : TenvValExp) (funs : List (MlString × MlString × AstHOL.Exp))
      (bindings : List (MlString × SemanticT)) (_ : TypeFuns tenv tenvE funs bindings) =>
      Flapjack.NamespaceHOL.nsAll2 (typeCtor ctMap) envc tenv.c →
        funs.all (fun entry => everyExp (oneConCheck envc) entry.2.2) = true
    let Pb := fun (tenvE : TenvValExp) (input output : SemanticT)
      (clauses : List (AstHOL.Pat × AstHOL.Exp))
      (_ : TypeBranches tenv tenvE input output clauses) =>
      Flapjack.NamespaceHOL.nsAll2 (typeCtor ctMap) envc tenv.c →
        clauses.all (fun clause => everyExp (oneConCheck envc) clause.2) = true
    first
    | refine TypeE.rec (motive_1 := P) (motive_2 := Ps) (motive_3 := Pf)
        (motive_4 := Pb) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ typed
    | refine TypeEs.rec (motive_1 := P) (motive_2 := Ps) (motive_3 := Pf)
        (motive_4 := Pb) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ typed
    | refine TypeFuns.rec (motive_1 := P) (motive_2 := Ps) (motive_3 := Pf)
        (motive_4 := Pb) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ typed
    all_goals dsimp only [P, Ps, Pf, Pb] at *
    case refine_1 =>
      intro localEnv n hcons
      simp [everyExp, oneConCheck]
    case refine_2 =>
      intro localEnv c hcons
      simp [everyExp, oneConCheck]
    case refine_3 =>
      intro localEnv s hcons
      simp [everyExp, oneConCheck]
    case refine_4 =>
      intro localEnv w hcons
      simp [everyExp, oneConCheck]
    case refine_5 =>
      intro localEnv w hcons
      simp [everyExp, oneConCheck]
    case refine_6 =>
      intro localEnv w hcons
      simp [everyExp, oneConCheck]
    case refine_7 =>
      intro localEnv e t free h ih hcons
      simp [everyExp, oneConCheck, ih hcons]
    case refine_8 =>
      intro localEnv e clauses t h nonempty hb ih ihb hcons
      have hbody := ih hcons
      have hclauses := ihb hcons
      simp [everyExp, oneConCheck, everyExpClauses_eq_all, hbody, hclauses]
    case refine_9 =>
      intro localEnv name es params id args types free arity h lookup ih hcons
      have htyped := ih hcons
      have hlook := (typeEnvConv_thm ctMap envc tenv.c name params types () id hcons).1
        lookup
      obtain ⟨stamp, hsome, hmap⟩ := hlook
      have hlen : es.length = types.length := by
        have hlen' := typeEsLength tenv localEnv es (types.map (fun t =>
          typeSubst (typeSubstMap (params.zip args)) t)) h
        simpa using hlen'
      have hdo : doConCheck envc (some name) es.length = true := by
        simp [doConCheck, hsome, hlen]
      simp [everyExp, oneConCheck, everyExpList_eq_all, hdo, htyped]
    case refine_10 =>
      intro localEnv es types h ih hcons
      have htyped := ih hcons
      simp [everyExp, oneConCheck, doConCheck, everyExpList_eq_all, htyped]
    case refine_11 =>
      intro localEnv name t args tvs arity free lookup hcons
      simp [everyExp, oneConCheck]
    case refine_12 =>
      intro localEnv name body t1 t2 free h ih hcons
      simp [everyExp, oneConCheck, ih hcons]
    case refine_13 =>
      intro localEnv op es ts t h operator free ih hcons
      have htyped := ih hcons
      simp [everyExp, oneConCheck, everyExpList_eq_all, htyped]
    case refine_14 =>
      intro localEnv op e1 e2 h1 h2 ih1 ih2 hcons
      simp [everyExp, oneConCheck, ih1 hcons, ih2 hcons]
    case refine_15 =>
      intro localEnv guard yes no t h1 h2 h3 ih1 ih2 ih3 hcons
      simp [everyExp, oneConCheck, ih1 hcons, ih2 hcons, ih3 hcons]
    case refine_16 =>
      intro localEnv e clauses t1 t2 h nonempty hb ih ihb hcons
      have hbody := ih hcons
      have hclauses := ihb hcons
      simp [everyExp, oneConCheck, everyExpClauses_eq_all, hbody, hclauses]
    case refine_17 =>
      intro localEnv name e1 e2 t1 t2 hv hb ihv ihb hcons
      simp [everyExp, oneConCheck, ihv hcons, ihb hcons]
    case refine_18 =>
      intro localEnv funs e t bindings hf hb ihf ihb hcons
      simp [everyExp, oneConCheck, everyExpFuns_eq_all, ihb hcons, ihf hcons]
    case refine_19 =>
      intro localEnv e t free names h ih hcons
      simp [everyExp, oneConCheck, ih hcons]
    case refine_20 =>
      intro localEnv e loc t h ih hcons
      simp [everyExp, oneConCheck, ih hcons]
    case refine_21 =>
      intro localEnv hcons
      simp
    case refine_22 =>
      intro localEnv e es t ts hh ht ihh iht hcons
      simp [List.all_cons, ihh hcons, iht hcons]
    case refine_23 =>
      intro localEnv hcons
      simp
    case refine_24 =>
      intro localEnv name arg body funs bs t1 t2 free h ht unique ih iht hcons
      simp [List.all_cons, ih hcons, iht hcons]
    case refine_25 =>
      intro localEnv input output hcons
      simp
    case refine_26 =>
      intro localEnv input output p body rest bs nd pattern h ht ih iht hcons
      simp [List.all_cons, ih hcons, iht hcons]

/-- Canonical-map witness for `lookup_var_sound`'s constructor map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_lookupVar_sound_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map witness for `lookup_var_sound`'s store-typing parameter. -/
theorem holFmapAsFiniteSupportParamWitness_lookupVar_sound_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport = tenvS := by
  cases tenvS
  rfl

/-- Original `lookup_var_sound` (`typeSoundScript.sml:1274`): a variable
    looked up in a well-formed local environment has a runtime binding in the
    semantic value environment whose type instantiates the looked-up scheme.
    HOL's six-conjunct premise is kept as one hypothesis; the lookup in the
    extended environment is discharged by `nsLookup_add_tenvE1/2/3`. Proof
    length: HOL's proof is 21 lines; this port is 46 lines (about 2.2x),
    because the lookup cases and bound checks are written out explicitly. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "lookup_var_sound"
  (fmap_as_finite_support_parameters := [ctMap, tenvS])]
theorem lookupVar_sound (n : NamespaceHOL.Ident MlString MlString)
    (tvs : Nat) (tenvE : TenvValExp) (targs : List SemanticT) (t : SemanticT)
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (env : SemEnv Value) (tenv : TypeEnv)
    (h : lookupVar n (bindTvar tvs tenvE) tenv = some (targs.length, t) ∧
      ctMapOk ctMap ∧ tenvValExpOk tenvE ∧ numTvs tenvE = 0 ∧
      targs.all (checkFreevars tvs []) = true ∧
      typeAllEnv ctMap tenvS env { tenv with v := addTenvE tenvE tenv.v }) :
    ∃ v, NamespaceHOL.nsLookup env.v n = some v ∧
      TypeV tvs ctMap tenvS v (deBruijnSubst 0 targs t) := by
  obtain ⟨hlookup, hok, hokE, hntvs, hfree, hall⟩ := h
  simp only [lookupVar] at hlookup
  have hadd : NamespaceHOL.nsLookup (addTenvE tenvE tenv.v) n =
      some (targs.length, t) := by
    cases hloc : lookupVarE n (bindTvar tvs tenvE) with
    | some value =>
      rw [hloc] at hlookup
      have hval := Option.some.inj hlookup
      rw [hval] at hloc
      cases n with
      | short x =>
        simp only [lookupVarE] at hloc
        have hrebind := bindTvar_rewrites.2.2.2.2.2.1 x 0 tvs tenvE
        rw [hrebind] at hloc
        simp only [Nat.zero_add] at hloc
        have hfreeT := tveLookup_freevars x tvs tenvE targs.length t
          ⟨hokE, hntvs, hloc⟩
        exact nsLookup_addTenvE1 tenvE tenv.v x tvs t targs.length ⟨hfreeT, hloc⟩
      | long mn rest =>
        simp [lookupVarE] at hloc
    | none =>
      rw [hloc] at hlookup
      cases n with
      | short x =>
        simp only [lookupVarE] at hloc
        have hrebind := bindTvar_rewrites.2.2.2.2.2.1 x 0 tvs tenvE
        rw [hrebind] at hloc
        simp only [Nat.zero_add] at hloc
        exact nsLookup_addTenvE2 tenvE tenv.v x tvs t targs.length ⟨hloc, hlookup⟩
      | long mn rest =>
        exact nsLookup_addTenvE3 tenvE tenv.v rest t targs.length mn hlookup
  have hAllV : NamespaceHOL.nsAll2 (fun (_ : NamespaceHOL.Ident MlString MlString)
      (v : Value) (entry : Nat × SemanticT) => TypeV entry.1 ctMap tenvS v entry.2)
      env.v (addTenvE tenvE tenv.v) := by
    have htype := hall
    simp only [typeAllEnv] at htype
    simpa using htype.2
  obtain ⟨v, hvlook, hvtyped⟩ := NamespaceHOL.nsAll2_nsLookup2
    (fun (_ : NamespaceHOL.Ident MlString MlString)
      (v : Value) (entry : Nat × SemanticT) => TypeV entry.1 ctMap tenvS v entry.2)
    env.v (addTenvE tenvE tenv.v) n (targs.length, t) ⟨hadd, hAllV⟩
  refine ⟨v, hvlook, ?_⟩
  have hfreeT : checkFreevars targs.length [] t = true :=
    typeVFreevars targs.length ctMap tenvS v t hvtyped
  exact typeSubst targs.length ctMap tenvS v t targs tvs hvtyped
    ⟨rfl, hok, hfree, hfreeT⟩

end Flapjack.TypeSound
