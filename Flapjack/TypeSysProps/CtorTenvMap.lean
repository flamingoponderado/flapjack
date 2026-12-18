module

public import Flapjack.TypeSystemHOL.Declarations
public import Flapjack.NamespaceProps.MapLookup

@[expose] public section

/-!
# Mapping the constructor namespace built from type definitions

Counterpart of `typeSysPropsScript.sml`'s `nsMap_build_ctor_tenv`: mapping the
values of `build_ctor_tenv` commutes with applying the type-variable,
constructor-list and type-id transformations to the inputs.
-/

namespace Flapjack.TypeSysProps
open Flapjack Flapjack.TypeSystemHOL Flapjack.Basis.Pure.MlString Flapjack.NamespaceHOL
open Flapjack.AstHOL

/-- Original `nsMap_build_ctor_tenv`. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "nsMap_build_ctor_tenv"]
theorem nsMap_buildCtorTenv {Mod TV TN CN ID ID2 : Type}
    (ga : List AstT → List AstT) (g : List SemanticT → List SemanticT)
    (h : ID → ID2) (tenvT : TenvAbbrev)
    (tds : List (TV × TN × List (CN × List AstT))) (ids : List ID) :
    tds.length = ids.length ∧
      (∀ x, x ∈ (tds.map (fun p => p.2.2)).flatten.map Prod.snd →
        (ga x).map (typeNameSubst tenvT) = g (x.map (typeNameSubst tenvT))) →
    nsMap (fun p : TV × List SemanticT × ID => (p.1, g p.2.1, h p.2.2))
      (buildCtorTenv (α := Mod) (β := CN) (γ := TV) (δ := ID) (ε := TN) tenvT tds ids) =
    buildCtorTenv (α := Mod) (β := CN) (γ := TV) (δ := ID2) (ε := TN) tenvT
      (tds.map (fun p => (p.1, p.2.1, p.2.2.map (fun q => (q.1, ga q.2))))) (ids.map h) := by
  refine buildCtorTenv.induct (δ := ID)
    (motive := fun tds ids =>
      tds.length = ids.length ∧
        (∀ x, x ∈ (tds.map (fun p => p.2.2)).flatten.map Prod.snd →
          (ga x).map (typeNameSubst tenvT) = g (x.map (typeNameSubst tenvT))) →
      nsMap (fun p : TV × List SemanticT × ID => (p.1, g p.2.1, h p.2.2))
        (buildCtorTenv (α := Mod) (β := CN) (γ := TV) (δ := ID) (ε := TN) tenvT tds ids) =
      buildCtorTenv (α := Mod) (β := CN) (γ := TV) (δ := ID2) (ε := TN) tenvT
        (tds.map (fun p => (p.1, p.2.1, p.2.2.map (fun q => (q.1, ga q.2))))) (ids.map h))
    ?_ ?_ ?_ tds ids
  · intro _
    simp only [buildCtorTenv, List.map_nil, nsMap_alistToNs]
  · intro tvs fst ctors rest id ids ih hcond
    obtain ⟨hlen, hpre⟩ := hcond
    simp only [buildCtorTenv, List.map_cons, List.length_cons, Nat.succ.injEq] at hlen ⊢
    have hpreRest : ∀ x, x ∈ (rest.map (fun p => p.2.2)).flatten.map Prod.snd →
        (ga x).map (typeNameSubst tenvT) = g (x.map (typeNameSubst tenvT)) := by
      intro x hx
      apply hpre
      rw [List.map_cons, List.flatten_cons, List.map_append]
      exact List.mem_append_right _ hx
    rw [nsMap_nsAppend, nsMap_alistToNs, ih ⟨hlen, hpreRest⟩]
    congr 1
    congr 1
    rw [List.map_reverse, List.map_map, List.map_map]
    rw [List.reverse_inj, List.map_inj_left]
    intro q hq
    obtain ⟨name, ts⟩ := q
    have hts : (ga ts).map (typeNameSubst tenvT) = g (ts.map (typeNameSubst tenvT)) :=
      hpre ts (by
        rw [List.map_cons, List.flatten_cons, List.map_append]
        exact List.mem_append_left _ (List.mem_map_of_mem (f := Prod.snd) hq))
    simp only [Function.comp_apply]
    rw [hts.symm]
  · intro t x h1 h2
    cases t with
    | nil =>
      cases x with
      | nil => exact (h1 rfl rfl).elim
      | cons b x' => simp [buildCtorTenv, nsMap_alistToNs]
    | cons a t' =>
      cases x with
      | nil => simp [buildCtorTenv, nsMap_alistToNs]
      | cons b x' => exact (h2 a.1 a.2.1 a.2.2 t' b x' rfl rfl).elim

end Flapjack.TypeSysProps
