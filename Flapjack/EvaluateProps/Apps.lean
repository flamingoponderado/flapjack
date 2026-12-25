module

public import Flapjack.EvaluateProps.Append
public import Flapjack.EvaluateProps.Length
public import Flapjack.Misc.List
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Induction

@[expose] public section

/-! `evaluatePropsScript.sml`: the left-nested `Apps`/`Funs` applications of
`evaluate_Apps_Funs`, `evaluate_Apps_Funs_timeout` and `evaluate_Apps`. -/
namespace Flapjack.EvaluateProps
open Flapjack
open Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.AstHOL Flapjack.EvaluateHOL

/-- Flapjack infrastructure: every HOL type is inhabited, so the reviewed total
`holLast` rendering needs a concrete witness for the source value carrier. -/
instance : Nonempty Value := ⟨.conv none []⟩

/-- Original `evaluate_Apps_Funs`: evaluating the argument list and the
function expression, whose value is a nested `Funs` closure, is the same as
evaluating the closure body under the extended environment. HOL proves it by
`SNOC_INDUCT` on the argument list; the Lean induction is the same
append-singleton recursion. -/
@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "evaluate_Apps_Funs"]
theorem evaluate_Apps_Funs {σ : Type} (l : List AstHOL.Exp) (x : AstHOL.Exp) (ns : List VarN)
    (vs : List Value) (st : State σ) (s1 s2 : State σ) (env env1 : SemEnv Value) (e : AstHOL.Exp) :
    (evaluate st env l = (s1, .val vs) ∧
      evaluate s1 env [x] = (s2, .val [.closure env1 (holHd ns) (holFuns ns.tail e)]) ∧
      l.length = ns.length ∧ ns ≠ [] ∧ ns.length ≤ s2.clock) →
    evaluate st env [holApps x l.reverse] =
      evaluate { s2 with clock := s2.clock - ns.length }
        { env1 with v := nsAppend (alistToNs (List.zip ns.reverse vs)) env1.v } [e] := by
  revert x ns vs st s1 s2 env env1 e
  induction l using List.reverseRecOn with
  | nil =>
    intro x ns vs st s1 s2 env env1 e
    rintro ⟨h, -, hlen, hne, -⟩
    simp only [evaluate, Prod.mk.injEq, Result.val.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact absurd (List.eq_nil_of_length_eq_zero hlen.symm) hne
  | append_singleton l1 a ih =>
    intro x ns vs st s1 s2 env env1 e
    rintro ⟨h, hx, hlen, hne, hclk⟩
    rw [evaluate_append] at h
    cases h1 : evaluate st env l1 with
    | mk mid r1 =>
      simp only [h1] at h
      cases r1 with
      | err err => simp at h
      | val v1 =>
        cases h2 : evaluate mid env [a] with
        | mk s1' r2 =>
          simp only [h2] at h
          cases r2 with
          | err err => simp at h
          | val v2 =>
            simp only [Prod.mk.injEq, Result.val.injEq] at h
            obtain ⟨rfl, hvs⟩ := h
            subst hvs
            obtain ⟨va, hv2⟩ := evaluateSingFull mid env a s1' v2 h2
            subst hv2
            cases ns with
            | nil => exact absurd rfl hne
            | cons n1 as =>
              simp only [List.length_append, List.length_cons, List.length_nil] at hlen hclk
              have hlen2 : l1.length = as.length := by omega
              have hx' : evaluate s1' env [x] = (s2, .val [.closure env1 n1 (holFuns as e)]) := by
                simpa [holHd] using hx
              have hargs : evaluate mid env [a, x] =
                  (s2, .val ([va] ++ [.closure env1 n1 (holFuns as e)])) := by
                simp only [evaluate_cons, h2, hx']
              have happ : evaluate mid env [.app .opapp [x, a]] =
                  evaluate (decClock s2) { env1 with v := nsBind n1 va env1.v } [holFuns as e] := by
                have hclock : s2.clock ≠ 0 := by omega
                have hargsrev : ([x, a] : List AstHOL.Exp).reverse = [a, x] := by simp
                conv_lhs =>
                  rw [evaluate]
                  rw [hargsrev]
                rw [(fixClockEvaluate mid env [a, x] []).1]
                simp only [hargs]
                have hrev2 : ([va] ++ [Value.closure env1 n1 (holFuns as e)]).reverse =
                    [Value.closure env1 n1 (holFuns as e), va] := by simp
                rw [hrev2]
                simp only [doOpApp, getOpClass, hclock, ite_false]
              have hrev : (l1 ++ [a]).reverse = a :: l1.reverse := by simp
              have happs : holApps x (a :: l1.reverse) =
                  holApps (.app .opapp [x, a]) l1.reverse := by
                rw [← List.singleton_append, holApps_append]
                simp only [holApps]
              rw [hrev, happs]
              cases l1 with
              | nil =>
                simp only [evaluate, Prod.mk.injEq, Result.val.injEq] at h1
                obtain ⟨rfl, rfl⟩ := h1
                simp only [List.length_nil] at hlen2
                have has : as = [] := List.eq_nil_of_length_eq_zero hlen2.symm
                subst has
                simp only [List.reverse_nil, holApps]
                rw [happ]
                have hstate : ({ s2 with clock := s2.clock - [n1].length } : State σ) =
                    decClock s2 := by
                  simp [decClock]
                rw [hstate]
                have henv : ({ env1 with
                    v := nsAppend (alistToNs (List.zip [n1].reverse ([] ++ [va]))) env1.v } :
                    SemEnv Value) = { env1 with v := nsBind n1 va env1.v } := by
                  cases env1 with
                  | mk v c =>
                    cases v with
                    | bind vl m =>
                      simp [nsAppend, nsBind, alistToNs]
                rw [henv]
                simp only [holFuns]
              | cons b l2 =>
                have hasne : as ≠ [] := by
                  intro hnil
                  rw [hnil] at hlen2
                  simp at hlen2
                cases as with
                | nil => exact absurd rfl hasne
                | cons n2 as2 =>
                  simp only [List.length_cons] at hlen2 hclk
                  have hm2 : evaluate mid env [.app .opapp [x, a]] =
                      (decClock s2, .val [.closure { env1 with v := nsBind n1 va env1.v }
                        n2 (holFuns as2 e)]) := by
                    rw [happ]
                    simp only [evaluate, holFuns]
                  have hvl : v1.length = (n2 :: as2).length := by
                    have := evaluateLengthFull st mid env (b :: l2) v1 h1
                    omega
                  have hclk2 : (n2 :: as2).length ≤ (decClock s2).clock := by
                    have hd : (decClock s2).clock = s2.clock - 1 := rfl
                    rw [hd]
                    simp only [List.length_cons]
                    omega
                  have ihapp := ih (.app .opapp [x, a]) (n2 :: as2) v1 st mid (decClock s2) env
                    { env1 with v := nsBind n1 va env1.v } e
                    ⟨h1, hm2, by omega, by simp, hclk2⟩
                  rw [ihapp]
                  have hzip : List.zip (as2.reverse ++ [n2, n1]) (v1 ++ [va]) =
                      List.zip (as2.reverse ++ [n2]) v1 ++ [(n1, va)] := by
                    have hsplit : as2.reverse ++ [n2, n1] = (as2.reverse ++ [n2]) ++ [n1] :=
                      by simp
                    have hl : (as2.reverse ++ [n2]).length = v1.length := by
                      rw [List.length_append, List.length_reverse, List.length_singleton, hvl,
                        List.length_cons]
                    calc List.zip (as2.reverse ++ [n2, n1]) (v1 ++ [va])
                        = List.zip ((as2.reverse ++ [n2]) ++ [n1]) (v1 ++ [va]) := by rw [hsplit]
                      _ = List.zip (as2.reverse ++ [n2]) v1 ++ List.zip [n1] [va] :=
                          List.zip_append hl
                      _ = List.zip (as2.reverse ++ [n2]) v1 ++ [(n1, va)] := by simp
                  have hstate : ({ decClock s2 with clock := (decClock s2).clock -
                      (n2 :: as2).length } : State σ) =
                      { s2 with clock := s2.clock - (n2 :: as2).length - 1 } := by
                    have hd : (decClock s2).clock = s2.clock - 1 := rfl
                    simp only [hd]
                    congr 1
                    omega
                  rw [hstate]
                  have henv : ({ { env1 with v := nsBind n1 va env1.v } with
                      v := nsAppend (alistToNs (List.zip (n2 :: as2).reverse v1))
                        (nsBind n1 va env1.v) } : SemEnv Value) =
                      { env1 with v := nsAppend (alistToNs
                        (List.zip (n1 :: n2 :: as2).reverse (v1 ++ [va]))) env1.v } := by
                    cases env1 with
                    | mk v c =>
                      cases v with
                      | bind vl m =>
                        simp [nsAppend, nsBind, alistToNs, List.append_assoc, hzip]
                  rw [henv]
                  have hclk3 : s2.clock - (n2 :: as2).length - 1 =
                      s2.clock - (n1 :: n2 :: as2).length := by
                    simp only [List.length_cons]
                    omega
                  rw [hclk3]

/-- Original `evaluate_Apps_Funs_timeout`: when the remaining clock is shorter
than the parameter list, the left-nested application times out. HOL proves it
by the same `SNOC_INDUCT`; the `s2.clock = 0` branch feeds
`evaluate_Apps_f_err` and the successor branch uses the induction
hypothesis at `dec_clock s2`. -/
@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "evaluate_Apps_Funs_timeout"]
theorem evaluate_Apps_Funs_timeout {σ : Type} (l : List AstHOL.Exp) (x : AstHOL.Exp)
    (ns : List VarN) (vs : List Value) (st : State σ) (s1 s2 : State σ) (env env1 : SemEnv Value)
    (e : AstHOL.Exp) :
    (evaluate st env l = (s1, .val vs) ∧
      evaluate s1 env [x] = (s2, .val [.closure env1 (holHd ns) (holFuns ns.tail e)]) ∧
      l.length = ns.length ∧ ns ≠ [] ∧ s2.clock < ns.length) →
    evaluate st env [holApps x l.reverse] =
      ({ s2 with clock := 0 }, .err (.abort .timeoutError)) := by
  revert x ns vs st s1 s2 env env1 e
  induction l using List.reverseRecOn with
  | nil =>
    intro x ns vs st s1 s2 env env1 e
    rintro ⟨h, -, hlen, hne, -⟩
    simp only [evaluate, Prod.mk.injEq, Result.val.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact absurd (List.eq_nil_of_length_eq_zero hlen.symm) hne
  | append_singleton l1 a ih =>
    intro x ns vs st s1 s2 env env1 e
    rintro ⟨h, hx, hlen, hne, hclk⟩
    rw [evaluate_append] at h
    cases h1 : evaluate st env l1 with
    | mk mid r1 =>
      simp only [h1] at h
      cases r1 with
      | err err => simp at h
      | val v1 =>
        cases h2 : evaluate mid env [a] with
        | mk s1' r2 =>
          simp only [h2] at h
          cases r2 with
          | err err => simp at h
          | val v2 =>
            simp only [Prod.mk.injEq, Result.val.injEq] at h
            obtain ⟨rfl, hvs⟩ := h
            subst hvs
            obtain ⟨va, hv2⟩ := evaluateSingFull mid env a s1' v2 h2
            subst hv2
            cases ns with
            | nil => exact absurd rfl hne
            | cons n1 as =>
              simp only [List.length_append, List.length_cons, List.length_nil] at hlen hclk
              have hlen2 : l1.length = as.length := by omega
              have hx' : evaluate s1' env [x] = (s2, .val [.closure env1 n1 (holFuns as e)]) := by
                simpa [holHd] using hx
              have hargs : evaluate mid env [a, x] =
                  (s2, .val ([va] ++ [.closure env1 n1 (holFuns as e)])) := by
                simp only [evaluate_cons, h2, hx']
              have hrev : (l1 ++ [a]).reverse = a :: l1.reverse := by simp
              have happs : holApps x (a :: l1.reverse) =
                  holApps (.app .opapp [x, a]) l1.reverse := by
                rw [← List.singleton_append, holApps_append]
                simp only [holApps]
              rw [hrev, happs]
              have hargsrev : ([x, a] : List AstHOL.Exp).reverse = [a, x] := by simp
              have hrev2 : ([va] ++ [Value.closure env1 n1 (holFuns as e)]).reverse =
                  [Value.closure env1 n1 (holFuns as e), va] := by simp
              cases hclock0 : s2.clock with
              | zero =>
                have htimeout : evaluate mid env [.app .opapp [x, a]] =
                    (s2, .err (.abort .timeoutError)) := by
                  conv_lhs =>
                    rw [evaluate]
                    rw [hargsrev]
                  rw [(fixClockEvaluate mid env [a, x] []).1]
                  simp only [hargs]
                  rw [hrev2]
                  simp only [doOpApp, getOpClass, hclock0, timeoutError, ite_true]
                cases l1 with
                | nil =>
                  simp only [evaluate, Prod.mk.injEq, Result.val.injEq] at h1
                  obtain ⟨rfl, rfl⟩ := h1
                  simp only [List.length_nil] at hlen2
                  have has : as = [] := List.eq_nil_of_length_eq_zero hlen2.symm
                  subst has
                  simp only [List.reverse_nil, holApps]
                  rw [← hclock0]
                  exact htimeout
                | cons b l2 =>
                  have hres := evaluate_Apps_f_err (b :: l2) v1 st (.app .opapp [x, a]) mid s2 env
                    (.abort .timeoutError) ⟨h1, htimeout⟩
                  rw [hres]
                  rw [← hclock0]
              | succ n =>
                have hclk2 : (as.length) > (decClock s2).clock := by
                  have hd : (decClock s2).clock = s2.clock - 1 := rfl
                  rw [hd]
                  omega
                have happ : evaluate mid env [.app .opapp [x, a]] =
                    evaluate (decClock s2) { env1 with v := nsBind n1 va env1.v }
                      [holFuns as e] := by
                  conv_lhs =>
                    rw [evaluate]
                    rw [hargsrev]
                  rw [(fixClockEvaluate mid env [a, x] []).1]
                  simp only [hargs]
                  rw [hrev2]
                  simp only [doOpApp, getOpClass, hclock0, Nat.succ_ne_zero, ite_false]
                cases as with
                | nil =>
                  simp only [List.length_nil] at hclk
                  omega
                | cons n2 as2 =>
                  simp only [List.length_cons] at hlen2
                  have hm2 : evaluate mid env [.app .opapp [x, a]] =
                      (decClock s2, .val [.closure { env1 with v := nsBind n1 va env1.v }
                        n2 (holFuns as2 e)]) := by
                    rw [happ]
                    simp only [evaluate, holFuns]
                  have ihres := ih (.app .opapp [x, a]) (n2 :: as2) v1 st mid (decClock s2) env
                    { env1 with v := nsBind n1 va env1.v } e
                    ⟨h1, hm2, by omega, by simp, by simpa using hclk2⟩
                  rw [ihres]
                  rfl
/-- Flapjack infrastructure: `LAST` of a list with a final element. -/
private theorem holLast_append_singleton {α : Type} [Nonempty α] (l : List α) (x : α) :
    holLast (l ++ [x]) = x := by
  induction l with
  | nil => simp [holLast]
  | cons y ys ih =>
    cases ys with
    | nil => simp [holLast]
    | cons z zs => simpa [List.cons_append, holLast] using ih

/-- Original `evaluate_Apps`: evaluating the argument list of `Apps (Var n) xs`
and applying the closure found in `n` to the last value is the same as
evaluating the body under the extended environment, or timing out when the
clock is shorter than the argument list. HOL splits `xs` with `SNOC_CASES`;
the Lean proof reads the same append-singleton form and dispatches the two
clock branches through `evaluate_Apps_Funs` and `evaluate_Apps_Funs_timeout`. HOL
binds a vacuous `s2 :'ffi state` that the statement never uses; it is omitted
here. -/
@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "evaluate_Apps"]
theorem evaluate_Apps {σ : Type} (xs : List AstHOL.Exp) (st : State σ) (env : SemEnv Value)
    (s1 : State σ) (vs : List Value) (ns : List VarN) (n : Ident ModN VarN)
    (clos_v : Value) (env1 : SemEnv Value) (e : AstHOL.Exp) :
    (evaluate st env xs = (s1, .val vs) ∧
      xs.length = ns.length + 1 ∧
      nsLookup env.v n = some clos_v ∧
      doOpApp [clos_v, holLast vs] = some (env1, holFuns ns e)) →
    evaluate st env [holApps (.var n) xs.reverse] =
      if s1.clock < xs.length then
        ({ s1 with clock := 0 }, .err (.abort .timeoutError))
      else
        evaluate { s1 with clock := s1.clock - xs.length }
          { env1 with v := nsAppend (alistToNs (List.zip ns.reverse (holFront vs))) env1.v }
          [e] := by
  rintro ⟨h, hlen, hlookup, hdo⟩
  rcases List.eq_nil_or_concat xs with rfl | ⟨l, a, rfl⟩
  · simp only [evaluate, Prod.mk.injEq, Result.val.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.length_nil] at hlen
    omega
  · have hcat : l.concat a = l ++ [a] := List.concat_eq_append
    rw [hcat] at h hlen ⊢
    rw [evaluate_append] at h
    cases h1 : evaluate st env l with
    | mk mid r1 =>
      simp only [h1] at h
      cases r1 with
      | err err => simp at h
      | val v1 =>
        cases h2 : evaluate mid env [a] with
        | mk s1' r2 =>
          simp only [h2] at h
          cases r2 with
          | err err => simp at h
          | val v2 =>
            simp only [Prod.mk.injEq, Result.val.injEq] at h
            obtain ⟨rfl, hvs⟩ := h
            subst hvs
            obtain ⟨va, hv2⟩ := evaluateSingFull mid env a s1' v2 h2
            subst hv2
            simp only [List.length_append, List.length_cons, List.length_nil] at hlen
            have hlen2 : l.length = ns.length := by omega
            have hfront : holFront (v1 ++ [va]) = v1 := by
              rw [holFront_append]
              simp [holFront]
            have hlast : holLast (v1 ++ [va]) = va := holLast_append_singleton v1 va
            rw [hlast] at hdo
            have hrev : (l ++ [a]).reverse = a :: l.reverse := by simp
            have happs : holApps (.var n) (a :: l.reverse) =
                holApps (.app .opapp [.var n, a]) l.reverse := by
              rw [← List.singleton_append, holApps_append]
              simp only [holApps]
            rw [hrev, happs]
            have hargsrev : ([.var n, a] : List AstHOL.Exp).reverse = [a, .var n] := by simp
            have hvar : evaluate s1' env [.var n] = (s1', .val [clos_v]) := by
              simp only [evaluate, hlookup]
            have hargs : evaluate mid env [a, .var n] = (s1', .val ([va] ++ [clos_v])) := by
              rw [evaluate_cons mid env a [.var n]]
              simp only [h2, hvar]
            have happ : evaluate mid env [.app .opapp [.var n, a]] =
                if s1'.clock = 0 then timeoutError s1'
                else evaluate (decClock s1') env1 [holFuns ns e] := by
              conv_lhs =>
                rw [evaluate]
                rw [hargsrev]
              rw [(fixClockEvaluate mid env [a, .var n] []).1]
              simp only [hargs]
              have hrev2 : ([va] ++ [clos_v]).reverse = [clos_v, va] := by simp
              rw [hrev2]
              simp only [hdo, getOpClass]
            cases ns with
            | nil =>
              simp only [List.length_nil] at hlen2
              have hl : l = [] := List.eq_nil_of_length_eq_zero hlen2
              subst hl
              simp only [evaluate, Prod.mk.injEq, Result.val.injEq] at h1
              obtain ⟨rfl, rfl⟩ := h1
              simp only [List.reverse_nil, holApps, List.nil_append, holFuns] at happ ⊢
              cases hs : s1'.clock with
              | zero =>
                rw [happ]
                simp [hs, timeoutError]
                rw [← hs]
              | succ k =>
                rw [happ]
                split
                · omega
                · simp only [List.length_cons, List.length_nil]
                  cases env1 with
                | mk v c =>
                  cases v with
                  | bind vl m =>
                    simp [decClock, nsAppend, alistToNs, holFront, hs]
            | cons n2 as =>
              simp only [List.length_cons] at hlen2
              have hne : n2 :: as ≠ [] := by simp
              have hm2 : s1'.clock ≠ 0 → evaluate mid env [.app .opapp [.var n, a]] =
                  (decClock s1', .val [.closure env1 n2 (holFuns as e)]) := by
                intro hc
                rw [happ]
                simp only [hc, ite_false, evaluate, holFuns]
              have hlen3 : (l ++ [a]).length = (n2 :: as).length + 1 := by
                simp only [List.length_append, List.length_cons, List.length_nil] at ⊢
                omega
              rw [hlen3] at ⊢
              by_cases hlt : s1'.clock < (n2 :: as).length + 1
              · rw [ite_eq_left hlt]
                by_cases hc : s1'.clock = 0
                · have htimeout : evaluate mid env [.app .opapp [.var n, a]] =
                      (s1', .err (.abort .timeoutError)) := by
                    rw [happ]
                    simp only [hc, ite_true, timeoutError]
                  have hres := evaluate_Apps_f_err l v1 st (.app .opapp [.var n, a]) mid s1' env
                    (.abort .timeoutError) ⟨h1, htimeout⟩
                  rw [hres]
                  rw [← hc]
                · have hclock : (decClock s1').clock < (n2 :: as).length := by
                    have hd : (decClock s1').clock = s1'.clock - 1 := rfl
                    rw [hd]
                    omega
                  have ihres := evaluate_Apps_Funs_timeout l (.app .opapp [.var n, a])
                    (n2 :: as) v1 st mid (decClock s1') env env1 e
                    ⟨h1, hm2 hc, hlen2, hne, hclock⟩
                  rw [ihres]
                  rfl
              · rw [ite_eq_right hlt]
                have hc : s1'.clock ≠ 0 := by omega
                have hclock : (n2 :: as).length ≤ (decClock s1').clock := by
                  have hd : (decClock s1').clock = s1'.clock - 1 := rfl
                  rw [hd]
                  omega
                have ihres := evaluate_Apps_Funs l (.app .opapp [.var n, a]) (n2 :: as) v1 st mid
                  (decClock s1') env env1 e ⟨h1, hm2 hc, hlen2, hne, hclock⟩
                rw [ihres]
                have hclk3 : (decClock s1').clock - (n2 :: as).length =
                    s1'.clock - ((n2 :: as).length + 1) := by
                  have hd : (decClock s1').clock = s1'.clock - 1 := rfl
                  rw [hd]
                  omega
                rw [hclk3, hfront]
                rfl

end Flapjack.EvaluateProps
