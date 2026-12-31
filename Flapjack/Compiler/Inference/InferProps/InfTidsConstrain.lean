module

public import Flapjack.Compiler.Inference.InferProps.InfTidsYields
public import Flapjack.Compiler.Inference.InferProps.ConstrainOpSuccess

@[expose] public section

/-! Identifier-set preservation for primitive-operator constraints. -/

namespace Flapjack.Compiler.Inference.InferProps
open Flapjack.AstHOL Flapjack.Misc.Location Flapjack.Basis.Pure.MlString
  Flapjack.NamespaceHOL Flapjack.TypeSystemHOL
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.Constraint
  Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.Infer.Primitive
  Flapjack.Compiler.Inference.Infer.Core
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.InferProps.Success
  Flapjack.Compiler.Inference.InferProps.ConstrainOpSuccess
  Flapjack.Compiler.Inference.Unify
  Flapjack.HOL.Unification
  Flapjack.Translator.Monadic.MonadBase

/-- The canonical state codec roundtrip, re-exported from the carrier module. -/
theorem holFmapAsFiniteSupportWitness :
    (∀ s : InferState, ofBroad (toBroad s) = s) ∧
    (∀ s : InferStateBroad, toBroad (ofBroad s) = s) :=
  Flapjack.Compiler.Inference.Infer.HOLState.holFmapAsFiniteSupportWitness

private theorem primTids_true_iff {tids : Nat → Prop} :
    primTids true tids ↔ ∀ id ∈ TlistNum :: TboolNum :: primTypeNums, tids id := by
  unfold primTids
  simp

private theorem tidsOfPrimMem {tids : Nat → Prop} (h : primTids true tids) {n : Nat}
    (hn : n ∈ TlistNum :: TboolNum :: primTypeNums) : tids n :=
  (primTids_true_iff.mp h) n hn

private theorem tidsOfTNumOf {tids : Nat → Prop} (h : primTids true tids)
    (p : PrimType) : tids (Core.tNumOf p) := by
  cases p with
  | boolT => simpa [Core.tNumOf] using tidsOfPrimMem h (n := 1) (by decide)
  | intT => simpa [Core.tNumOf] using tidsOfPrimMem h (n := 5) (by decide)
  | charT => simpa [Core.tNumOf] using tidsOfPrimMem h (n := 2) (by decide)
  | strT => simpa [Core.tNumOf] using tidsOfPrimMem h (n := 8) (by decide)
  | wordT w => cases w with
    | w8 => simpa [Core.tNumOf] using tidsOfPrimMem h (n := 12) (by decide)
    | w64 => simpa [Core.tNumOf] using tidsOfPrimMem h (n := 11) (by decide)
  | float64T => simpa [Core.tNumOf] using tidsOfPrimMem h (n := 14) (by decide)

private theorem tidsOfWordTc {tids : Nat → Prop} (h : primTids true tids)
    (w : WordSize) : tids (Core.wordTc w) := by
  cases w with
  | w8 => simpa [Core.wordTc] using tidsOfPrimMem h (n := 12) (by decide)
  | w64 => simpa [Core.wordTc] using tidsOfPrimMem h (n := 11) (by decide)

private theorem tidsSubstMapStep {tids : Nat → Prop}
    {s m : HolFiniteMapExact Nat InferT} {a b : InferT}
    (huni : tUnifyModel s a b = some m)
    (hsub : infSetTidsSubst tids s) (hw : tWfs s)
    (ha : infSetTidsSubset tids a) (hb : infSetTidsSubset tids b) :
    infSetTidsSubst tids m :=
  (tUnifySetTids tids).1 s a b hw m ⟨hsub, ha, hb, huni⟩

private theorem tidsWfsMapStep {s m : HolFiniteMapExact Nat InferT} {a b : InferT}
    (huni : tUnifyModel s a b = some m) (hw : tWfs s) : tWfs m :=
  tUnifyWfs s a b m ⟨hw, huni⟩

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private theorem constrainOpGoodT (l : LocErrInfo) (op : Op) (ts : List InferT)
    (t : InferT) (st st' : InferState) (tids : Nat → Prop)
    (h : constrainOpModel l op ts st = (.success t, st') ∧
      tWfs st.subst ∧ (∀ x ∈ ts, infSetTidsSubset tids x) ∧
      infSetTidsSubst tids st.subst ∧ primTids true tids) :
    infSetTidsSubset tids t ∧ TidsInv tids st' := by
  rcases h with ⟨hrun, hw, hts, hsub, hprim⟩
  have hinv : TidsInv tids st := ⟨hsub, hw⟩
  rw [constrainOpSuccess l op ts st t st'] at hrun
  rcases hrun with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rcases h with ⟨a, p, hop, heq⟩
    cases hsupp : TypeSystemHOL.supportedArith a p with
    | none => simp [hsupp, failwith] at heq
    | some arity =>
      by_cases hlen : ts.length = arity
      · simp [hsupp, hlen] at heq
        rw [bindSuccess] at heq
        rcases heq with ⟨u, st1, hadd, hret⟩
        have hargs : ∀ x ∈ List.replicate arity (.app [] (Core.tNumOf p)),
            infSetTidsSubset tids x := by
          intro x hx
          rw [List.mem_replicate] at hx
          rcases hx with ⟨_, rfl⟩
          rw [infSetTidsSubsetApp]
          exact ⟨tidsOfTNumOf hprim p, by simp⟩
        have hy := yieldsTAddConstraintsModel (tids := tids)
            (Pre := (∀ x ∈ ts, infSetTidsSubset tids x) ∧ primTids true tids)
            (Post := fun _ => True) l ts
            (List.replicate arity (.app [] (Core.tNumOf p)))
            (fun hp => hp.1) (fun _ x hx => hargs x hx) (fun _ => trivial)
            st u st1 hadd ⟨hts, hprim⟩ ⟨hsub, hw⟩
        rcases hy with ⟨_, hinv1⟩
        rcases (retSuccess (state := InferState)
            (exception := Option Locs × MlString)
            (.app [] (Core.tNumOf p)) st1 t st').1 hret with ⟨ht_eq, hst_eq⟩
        subst t
        subst st'
        refine ⟨?_, hinv1⟩
        rw [infSetTidsSubsetApp]
        exact ⟨tidsOfTNumOf hprim p, by simp⟩
      · simp [hsupp, hlen, failwith] at heq
  all_goals
    repeat (rcases h with ⟨w, h⟩)
    simp_all only [freshUvarSuccess, infSetTidsSubsetApp]
    try subst t
    try subst st'
    try simp_all only [freshUvarSuccess, infSetTidsSubsetApp]
    try dsimp only at *
    have baseSub : infSetTidsSubst tids st.subst := hinv.1
    have baseWfs : tWfs st.subst := hinv.2
    constructor
    all_goals
      (first
        | assumption
        | trivial
        | rfl
        | (rw [infSetTidsSubsetApp]
           constructor)
        | exact infSetTidsSubsetUvar tids _
        | exact infSetTidsSubsetVarDb tids _
        | (exact tidsOfPrimMem hprim (by decide))
        | (exact tidsOfTNumOf hprim _)
        | (exact tidsOfWordTc hprim _)
        | (apply hts
           simp)
        | exact baseSub
        | exact baseWfs
        | apply tidsSubstMapStep
        | apply tidsWfsMapStep
        | (intro t ht
           contradiction)
        | (simp only [List.forall_mem_cons, List.forall_mem_nil,
           List.not_mem_nil])
        | apply And.intro
        | skip)
    all_goals
      (first
        | assumption
        | trivial
        | rfl
        | (rw [infSetTidsSubsetApp]
           constructor)
        | exact infSetTidsSubsetUvar tids _
        | exact infSetTidsSubsetVarDb tids _
        | (exact tidsOfPrimMem hprim (by decide))
        | (exact tidsOfTNumOf hprim _)
        | (exact tidsOfWordTc hprim _)
        | (apply hts
           simp)
        | exact baseSub
        | exact baseWfs
        | apply tidsSubstMapStep
        | apply tidsWfsMapStep
        | (intro t ht
           contradiction)
        | (simp only [List.forall_mem_cons, List.forall_mem_nil,
           List.not_mem_nil])
        | apply And.intro
        | skip)
    all_goals
      (first
        | assumption
        | trivial
        | rfl
        | (rw [infSetTidsSubsetApp]
           constructor)
        | exact infSetTidsSubsetUvar tids _
        | exact infSetTidsSubsetVarDb tids _
        | (exact tidsOfPrimMem hprim (by decide))
        | (exact tidsOfTNumOf hprim _)
        | (exact tidsOfWordTc hprim _)
        | (apply hts
           simp)
        | exact baseSub
        | exact baseWfs
        | apply tidsSubstMapStep
        | apply tidsWfsMapStep
        | (intro t ht
           contradiction)
        | (simp only [List.forall_mem_cons, List.forall_mem_nil,
           List.not_mem_nil])
        | apply And.intro
        | skip)
    all_goals
      (first
        | assumption
        | trivial
        | rfl
        | (rw [infSetTidsSubsetApp]
           constructor)
        | exact infSetTidsSubsetUvar tids _
        | exact infSetTidsSubsetVarDb tids _
        | (exact tidsOfPrimMem hprim (by decide))
        | (exact tidsOfTNumOf hprim _)
        | (exact tidsOfWordTc hprim _)
        | (apply hts
           simp)
        | exact baseSub
        | exact baseWfs
        | apply tidsSubstMapStep
        | apply tidsWfsMapStep
        | (intro t ht
           contradiction)
        | (simp only [List.forall_mem_cons, List.forall_mem_nil,
           List.not_mem_nil])
        | apply And.intro
        | skip)
    all_goals
      (first
        | assumption
        | trivial
        | rfl
        | (rw [infSetTidsSubsetApp]
           constructor)
        | exact infSetTidsSubsetUvar tids _
        | exact infSetTidsSubsetVarDb tids _
        | (exact tidsOfPrimMem hprim (by decide))
        | (exact tidsOfTNumOf hprim _)
        | (exact tidsOfWordTc hprim _)
        | (apply hts
           simp)
        | exact baseSub
        | exact baseWfs
        | apply tidsSubstMapStep
        | apply tidsWfsMapStep
        | (intro t ht
           contradiction)
        | (simp only [List.forall_mem_cons, List.forall_mem_nil,
           List.not_mem_nil])
        | apply And.intro
        | skip)
    all_goals
      (first
        | assumption
        | trivial
        | rfl
        | (rw [infSetTidsSubsetApp]
           constructor)
        | exact infSetTidsSubsetUvar tids _
        | exact infSetTidsSubsetVarDb tids _
        | (exact tidsOfPrimMem hprim (by decide))
        | (exact tidsOfTNumOf hprim _)
        | (exact tidsOfWordTc hprim _)
        | (apply hts
           simp)
        | exact baseSub
        | exact baseWfs
        | apply tidsSubstMapStep
        | apply tidsWfsMapStep
        | (intro t ht
           contradiction)
        | (simp only [List.forall_mem_cons, List.forall_mem_nil,
           List.not_mem_nil])
        | apply And.intro
        | skip)
    all_goals
      (first
        | assumption
        | trivial
        | rfl
        | (rw [infSetTidsSubsetApp]
           constructor)
        | exact infSetTidsSubsetUvar tids _
        | exact infSetTidsSubsetVarDb tids _
        | (exact tidsOfPrimMem hprim (by decide))
        | (exact tidsOfTNumOf hprim _)
        | (exact tidsOfWordTc hprim _)
        | (apply hts
           simp)
        | exact baseSub
        | exact baseWfs
        | apply tidsSubstMapStep
        | apply tidsWfsMapStep
        | (intro t ht
           contradiction)
        | (simp only [List.forall_mem_cons, List.forall_mem_nil,
           List.not_mem_nil])
        | apply And.intro
        | skip)
    all_goals
      (first
        | assumption
        | trivial
        | rfl
        | (rw [infSetTidsSubsetApp]
           constructor)
        | exact infSetTidsSubsetUvar tids _
        | exact infSetTidsSubsetVarDb tids _
        | (exact tidsOfPrimMem hprim (by decide))
        | (exact tidsOfTNumOf hprim _)
        | (exact tidsOfWordTc hprim _)
        | (apply hts
           simp)
        | exact baseSub
        | exact baseWfs
        | apply tidsSubstMapStep
        | apply tidsWfsMapStep
        | (intro t ht
           contradiction)
        | (simp only [List.forall_mem_cons, List.forall_mem_nil,
           List.not_mem_nil])
        | apply And.intro
        | skip)

/-- Original `constrain_op_set_tids`: successful primitive-operator constraint
inference returns a type inside the identifier set and keeps the substitution
inside it. The constraint model uses tUnifyModel, equal to HOL's definitions for
well-formed substitutions only. Outside t_wfs HOL leaves t_unify unspecified and
Lean makes a choice.
Length note: HOL is 39 lines from the Theorem line through QED (3712-3750).
The Lean files InfTidsYields and InfTidsConstrain total 764 lines including the
shared helpers, the finite-disjunct tactic walk and witnesses (about 19.6x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "constrain_op_set_tids"
  (fmap_as_finite_support := [subst])]
theorem constrainOpSetTids (l : LocErrInfo) (op : Op) (ts : List InferT)
    (st : InferState) (t : InferT) (st' : InferState) (tids : Nat → Prop)
    (h : constrainOpModel l op ts st = (.success t, st') ∧
      (∀ x ∈ ts, infSetTidsSubset tids x) ∧ infSetTidsSubst tids st.subst ∧
      tWfs st.subst ∧ primTids true tids) :
    infSetTidsSubset tids t ∧ infSetTidsSubst tids st'.subst := by
  rcases h with ⟨hrun, hts, hsub, hw, hprim⟩
  rcases constrainOpGoodT l op ts t st st' tids ⟨hrun, hw, hts, hsub, hprim⟩
    with ⟨ht, hinv⟩
  exact ⟨ht, hinv.1⟩

end Flapjack.Compiler.Inference.InferProps
