module

public import Flapjack.Compiler.Inference.Infer.TypeDefinitions
public import Flapjack.Compiler.Inference.InferProps.TypeNameCheckState

@[expose] public section

/-! Success laws for the source type-definition checks. -/
namespace Flapjack.Compiler.Inference.InferProps
open Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.Misc.Location
  Flapjack.Basis.Pure.MlString Flapjack.Translator.Monadic.MonadBase Flapjack.NamespaceHOL
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.TypeNameCheck
  Flapjack.Compiler.Inference.Infer.TypeDefinitions

/-- Original `check_ctor_types_success` (`inferPropsScript.sml:617`): checking
    the constructor argument types succeeds exactly when the state is unchanged
    and every constructor's argument list passes both source checks.

    Q27: this proof is about 4x HOL's 10-line script, which uses
    `every_case_tac` and the type-name success law directly; here the list
    induction and the `ignoreBind` decomposition are explicit. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "check_ctor_types_success"]
theorem checkCtorTypesSuccess {σ : Type} (l : LocErrInfo) (env : TenvAbbrev) (tvs : List MlString)
    (ts : List (MlString × List AstT)) (s s' : σ) :
    checkCtorTypes l env tvs ts s = ((.success () : Exc Unit (Option Locs × MlString)), s') ↔
      s = s' ∧ ∀ ctor ∈ ts,
        checkFreevarsAstList tvs ctor.2 = true ∧ checkTypeNamesList env ctor.2 = true := by
  induction ts generalizing l env tvs s s' with
  | nil =>
    simp [checkCtorTypes, retSuccess]
  | cons ctor ctors ih =>
    obtain ⟨name, argts⟩ := ctor
    simp only [checkCtorTypes, ignoreBindSuccess]
    constructor
    · rintro ⟨v', st'', hlist, hrest⟩
      obtain ⟨h1, h2, h3, h4⟩ :=
        (typeNameCheckSubstSuccess.2 argts l
          (fun tv => MlString.concat [ofString "Unbound type variable ", tv,
            ofString " in type definition with constructor ", name]) env tvs v' s st'').mp hlist
      obtain ⟨h5, h6⟩ := (ih l env tvs st'' s').mp hrest
      refine ⟨h1.trans h5, ?_⟩
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ⟨h3, h4⟩
      · exact h6 c hc
    · rintro ⟨hs, hall⟩
      have hhead := hall (name, argts) (by simp)
      have htail : ∀ c ∈ ctors,
          checkFreevarsAstList tvs c.2 = true ∧ checkTypeNamesList env c.2 = true :=
        fun c hc => hall c (by simp [hc])
      exact ⟨argts.map (typeNameSubst env), s,
        (typeNameCheckSubstSuccess.2 argts l _ env tvs _ s s).mpr ⟨rfl, rfl, hhead.1, hhead.2⟩,
        (ih l env tvs s s').mpr ⟨hs, htail⟩⟩

end Flapjack.Compiler.Inference.InferProps
