module

public import Flapjack.Compiler.Backend.ClosMti
public import Flapjack.Compiler.Backend.ClosLang.Proofs.Budget
import Flapjack.Misc.ProofTactics.Cases

@[expose] public section

/-! A generic preservation step for the fuel-bounded multi-argument
introduction traversal.

The traversal recurses over `ClosLang.Exp` and every consumer predicate is
preserved by the same case skeleton: descend into each sub-expression, keep the
induction hypotheses, and rebuild the constructor. This module proves that
skeleton once, parameterised by the relation `R` the caller wants to preserve,
so the per-predicate proofs only supply the constructor rules. It is Flapjack
infrastructure with no HOL original; the HOL script proves each invariant
separately by its own induction. -/
namespace Flapjack.Compiler.Backend.ClosMti
open ClosLang

/-- The per-entry traversal applied to recursive function bundles; this is the
`collected` map used by the `letrec` clause of `introMultiFuel`. Flapjack
infrastructure. -/
def collectEntry (maxApp fuel : Nat) (entry : Nat × Exp) : Option (Nat × Exp) := do
  let (arity, rest) := collectArgs maxApp entry.1 entry.2
  pure (arity, ← introMultiFuel fuel maxApp rest)

/-- One step of `introMultiFuel` preserves a relation `R` that is stable under
each constructor, with `RList`/`RFuns` its list and recursive-bundle forms.
Flapjack infrastructure: the HOL development repeats this induction for every
invariant separately. -/
theorem introMultiFuel_step (fuel maxApp : Nat)
    {R : Exp → Exp → Prop} {RList : List Exp → List Exp → Prop}
    {RFuns : List (Nat × Exp) → List (Nat × Exp) → Prop}
    (hVar : ∀ t n, R (.var t n) (.var t n))
    (hIf : ∀ t c c' y y' z z', R c c' → R y y' → R z z' →
      R (.ifThenElse t c y z) (.ifThenElse t c' y' z'))
    (hLet : ∀ t xs xs' b b', RList xs xs' → R b b' → R (.let t xs b) (.let t xs' b'))
    (hRaise : ∀ t b b', R b b' → R (.raise t b) (.raise t b'))
    (hHandle : ∀ t b b' h h', R b b' → R h h' → R (.handle t b h) (.handle t b' h'))
    (hTick : ∀ t b b', R b b' → R (.tick t b) (.tick t b'))
    (hCall : ∀ t k l xs xs', RList xs xs' → R (.call t k l xs) (.call t k l xs'))
    (hAppSome : ∀ t l b b' xs xs', R b b' → RList xs xs' →
      R (.app t (some l) b xs) (.app t (some l) b' xs'))
    (hAppNone : ∀ t args head argsC headC head' args',
      collectApps maxApp args head = (argsC, headC) → args'.length = argsC.length →
      R headC head' → RList argsC args' → R (.app t none head args) (.app t none head' args'))
    (hFnSomeLoc : ∀ t l v a b b', R b b' → R (.fn t (some l) v a b) (.fn t (some l) v a b'))
    (hFnSomeVars : ∀ t v a b b', R b b' → R (.fn t none (some v) a b) (.fn t none (some v) a b'))
    (hFnNone : ∀ t a b c rest b', collectArgs maxApp a b = (c, rest) → R rest b' →
      R (.fn t none none a b) (.fn t none none c b'))
    (hLetrecNone : ∀ t fs fs' b b', RFuns fs fs' → R b b' →
      R (.letrec t none none fs b) (.letrec t none none fs' b'))
    (hLetrecSomeLoc : ∀ t l v fs b b', R b b' →
      R (.letrec t (some l) v fs b) (.letrec t (some l) v fs b'))
    (hLetrecSomeVars : ∀ t v fs b b', R b b' →
      R (.letrec t none (some v) fs b) (.letrec t none (some v) fs b'))
    (hOp : ∀ t o xs xs', RList xs xs' → R (.op t o xs) (.op t o xs'))
    (hList : ∀ xs ys, xs.mapM (introMultiFuel fuel maxApp) = some ys → RList xs ys)
    (hFuns : ∀ xs ys, xs.mapM (collectEntry maxApp fuel) = some ys → RFuns xs ys)
    (ih : ∀ e r, introMultiFuel fuel maxApp e = some r → R e r)
    (run : introMultiFuel (fuel + 1) maxApp e = some r) : R e r := by
  cases e with
  | var trace index =>
    simp [introMultiFuel] at run
    subst r
    exact hVar trace index
  | raise trace body =>
    simp only [introMultiFuel, bind, Option.bind, pure] at run
    case_eqs at run
    exact hRaise trace body _ (ih body _ (by assumption))
  | tick trace body =>
    simp only [introMultiFuel, bind, Option.bind, pure] at run
    case_eqs at run
    exact hTick trace body _ (ih body _ (by assumption))
  | ifThenElse trace condition yes no =>
    simp only [introMultiFuel, bind, Option.bind, pure] at run
    case_eqs at run
    dsimp only at run
    case_eqs at run
    dsimp only at run
    case_eqs at run
    exact hIf trace condition _ yes _ no _
      (ih condition _ (by assumption)) (ih yes _ (by assumption))
      (ih no _ (by assumption))
  | handle trace body handler =>
    simp only [introMultiFuel, bind, Option.bind, pure] at run
    case_eqs at run
    dsimp only at run
    case_eqs at run
    exact hHandle trace body _ handler _
      (ih body _ (by assumption)) (ih handler _ (by assumption))
  | «let» trace bindings body =>
    simp only [introMultiFuel, bind, Option.bind, pure] at run
    case_eqs at run
    dsimp only at run
    case_eqs at run
    exact hLet trace bindings _ body _
      (hList bindings _ (by assumption)) (ih body _ (by assumption))
  | call trace ticks location args =>
    simp only [introMultiFuel, bind, Option.bind, pure] at run
    case_eqs at run
    exact hCall trace ticks location args _ (hList args _ (by assumption))
  | op trace op args =>
    simp only [introMultiFuel, bind, Option.bind, pure] at run
    case_eqs at run
    exact hOp trace op args _ (hList args _ (by assumption))
  | app trace location head args =>
    cases location with
    | some location =>
      simp only [introMultiFuel, bind, Option.bind, pure] at run
      case_eqs at run
      dsimp only at run
      case_eqs at run
      exact hAppSome trace location head _ args _
        (ih head _ (by assumption)) (hList args _ (by assumption))
    | none =>
      cases collected : collectApps maxApp args head with
      | mk collectedArgs collectedHead =>
        simp only [introMultiFuel, collected, bind, Option.bind] at run
        case_eqs at run
        dsimp only at run
        case_eqs at run
        simp only [pure] at run
        case_eqs at run
        exact hAppNone trace args head collectedArgs collectedHead _ _
          collected (mapM_length collectedArgs _ _ (by assumption))
          (ih collectedHead _ (by assumption))
          (hList collectedArgs _ (by assumption))
  | fn name location vars arity body =>
    cases location with
    | some location =>
      simp only [introMultiFuel, bind, Option.bind, pure] at run
      case_eqs at run
      exact hFnSomeLoc name location vars arity body _
        (ih body _ (by assumption))
    | none =>
      cases vars with
      | some vars =>
        simp only [introMultiFuel, bind, Option.bind, pure] at run
        case_eqs at run
        exact hFnSomeVars name vars arity body _ (ih body _ (by assumption))
      | none =>
        cases collected : collectArgs maxApp arity body with
        | mk count remaining =>
          simp only [introMultiFuel, collected, bind, Option.bind] at run
          case_eqs at run
          simp only [pure] at run
          case_eqs at run
          exact hFnNone name arity body count remaining _
            collected (ih remaining _ (by assumption))
  | letrec names location vars functions body =>
    cases location with
    | some location =>
      simp only [introMultiFuel, bind, Option.bind, pure] at run
      case_eqs at run
      exact hLetrecSomeLoc names location vars functions body _
        (ih body _ (by assumption))
    | none =>
      cases vars with
      | some vars =>
        simp only [introMultiFuel, bind, Option.bind, pure] at run
        case_eqs at run
        exact hLetrecSomeVars names vars functions body _
          (ih body _ (by assumption))
      | none =>
        simp only [introMultiFuel, bind, Option.bind, pure] at run
        case_eqs at run
        all_goals try dsimp only at run
        all_goals try case_eqs at run
        all_goals try dsimp only at run
        all_goals try case_eqs at run
        all_goals try simp only [pure, Option.some.injEq] at run
        all_goals try case_eqs at run
        exact hLetrecNone names functions _ body _
          (hFuns functions _ (by simpa [collectEntry] using (by assumption)))
          (ih body _ (by assumption))

end Flapjack.Compiler.Backend.ClosMti
