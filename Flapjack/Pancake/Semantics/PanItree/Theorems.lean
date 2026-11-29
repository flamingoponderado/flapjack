module

public import Flapjack.Pancake.Semantics.PanItree.Handlers

@[expose] public section

/-!
# `pan_itreeSem`: the `FUNPOW Tau` observations

HOL `pan_itreeSemScript.sml:849-955` proves the `FUNPOW Tau` bookkeeping used
by the `mrec` theorems: when a `Tau`-iterated tree is observed to be a `Ret`
or a `Vis`, the iteration counts compare and the source tree is the
corresponding iteration of that observation.

Lean renders HOL's `FUNPOW Tau n t` as the iterate `(tau^[n]) t` and HOL's
library facts `FUNPOW_min_cancel`/`FUNPOW_eq_elim`/`FUNPOW_SUC`/`FUNPOW_ADD`
as `Function.iterate_add_apply` plus `Nat.sub_add_cancel`/`omega`.  The
observations are the reviewed path-function carrier's `itree_11`/`itree_distinct`
injectivity and disjointness lemmas.
-/

namespace Flapjack

/-- HOL `FUNPOW_Ret_simp2` (`pan_itreeSemScript.sml:897-902`): a `Tau`
    iteration equals a `Ret` exactly when the count is zero.  As in the typed
    capture the two conjuncts carry independent answer/event types (only the
    result type `γ` is shared). -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "FUNPOW_Ret_simp2" 897]
theorem holFunpowRetEq {α β γ δ ε : Type} (x r : γ) (n : Nat) :
    ((tau^[n]) (ret x : HolItree α β γ) = (ret r : HolItree α β γ) ↔ n = 0 ∧ x = r) ∧
    ((ret r : HolItree δ ε γ) = (tau^[n]) (ret x : HolItree δ ε γ) ↔ n = 0 ∧ r = x) := by
  constructor
  · cases n with
    | zero => simp [itree_11.1]
    | succ k =>
        rw [Function.iterate_succ_apply']
        constructor
        · intro h
          exact absurd h.symm (itree_distinct.1 r ((tau^[k]) (ret x)))
        · intro h
          exact absurd h.1 (Nat.succ_ne_zero k)
  · cases n with
    | zero => simp [itree_11.1]
    | succ k =>
        rw [Function.iterate_succ_apply']
        constructor
        · intro h
          exact absurd h (itree_distinct.1 r ((tau^[k]) (ret x)))
        · intro h
          exact absurd h.1 (Nat.succ_ne_zero k)

end Flapjack
