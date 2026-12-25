module

public import Flapjack.CakeParser.PegExec
public import Flapjack.Misc.PegLaws

@[expose] public section

/-!
# Correctness of the generic PEG machine (`pegexecScript.sml`)

HOL's local `exec_correct0` (`pegexecScript.sml:281`) relates the machine
(`peg_exec`, `applykont`) to the `peg_eval` relation for every derivation,
carrying the result shape explicitly.  Renderings as in `PegExec`: `OME` is
`optmax maxErr`, `EOF` is `eof`, `n ∈ FDOM G.rules` with `G.rules ' n` is the
lookup match, `MAP SOME vs ⧺ NONE::stk` is `vs.map some ++ (none :: stk)`,
`REVERSE` is `List.reverse`, `MAXerr` is `maxErr`, and HOL's `o`/`INL`/`INR`
are lambdas/`.inl`/`.inr`.
-/

namespace Flapjack.CakeParser

open Flapjack.Misc.Location
open Flapjack.Misc.Peg

attribute [local instance] Classical.propDecidable

/-- Flapjack helper: popping `vs.map some ++ none :: stk` off the value stack
    leaves `vs.reverse` and the untouched tail (HOL's `poplist_aux` fact in
    `exec_correct0`). -/
theorem holPoplistAux_append {γ : Type} (vs : List γ) (acc : List γ)
    (stk : List (Option γ)) :
    holPoplistAux acc (vs.map some ++ (none :: stk)) = (vs.reverse ++ acc, stk) := by
  induction vs generalizing acc with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, List.cons_append, holPoplistAux]
    rw [ih]
    simp

/-- Flapjack helper: the popped value stack is `some (f vs.reverse) :: stk`
    (HOL's `poplistval` fact in `exec_correct0`). -/
theorem holPoplistval_mapSome {γ : Type} (f : List γ → γ) (vs : List γ)
    (stk : List (Option γ)) :
    holPoplistval f (vs.map some ++ (none :: stk)) = some (f vs.reverse) :: stk := by
  unfold holPoplistval
  rw [holPoplistAux_append]
  simp

/-- Flapjack helper: HOL's local `exec_correct0` (`pegexecScript.sml:281`): for
    every `peg_eval`/`peg_eval_list` derivation the machine agrees with the
    continuation calculus, with the result shape carried explicitly. -/
theorem pegExecCorrect0 {α β γ ε : Type} (G : Peg α β γ ε) :
    (∀ (i : List (α × Locs)) (e : PegSym α β γ ε)
        (r : PegResult (List (α × Locs)) γ ε), PegEval G (i, e) r →
      (∀ (j : List (α × Locs)) (v : γ) (eo eo0 : Option (Locs × ε))
          (k fk : HolKont α β γ ε) (stk : List (Option γ)) (errs : List (Locs × ε)),
        r = .success j v eo →
        pegExec G e i stk eo0 errs k fk =
          applykont G k j (some v :: stk) (optmax maxErr eo0 eo) errs) ∧
      (∀ (k fk : HolKont α β γ ε) (stk : List (Option γ)) (eo : Option (Locs × ε))
          (errs : List (Locs × ε)) (l : Locs) (err : ε),
        r = .failure l err →
        pegExec G e i stk eo errs k fk =
          applykont G fk i stk (optmax maxErr eo (some (l, err))) ((l, err) :: errs))) ∧
    (∀ (i : List (α × Locs)) (e : PegSym α β γ ε) (j : List (α × Locs))
        (vlist : List γ) (err : Locs × ε), PegEvalList G (i, e) (j, vlist, err) →
      ∀ (f : List γ → γ) (k : HolKont α β γ ε) (stk : List (Option γ))
        (eo : Option (Locs × ε)) (errs : List (Locs × ε)) (vs : List γ),
        pegExec G e i (vs.map some ++ (none :: stk)) eo errs
            (.restoreEO eo (.listsym e f k)) (.poplist f k) =
          applykont G k j (some (f (vs.reverse ++ vlist)) :: stk)
            (optmax maxErr eo (some err)) errs) := by
  let m1 : (a : List (α × Locs) × PegSym α β γ ε) →
      (r : PegResult (List (α × Locs)) γ ε) → PegEval G a r → Prop :=
    fun ⟨i, e⟩ r _ =>
      (∀ (j : List (α × Locs)) (v : γ) (eo eo0 : Option (Locs × ε))
          (k fk : HolKont α β γ ε) (stk : List (Option γ)) (errs : List (Locs × ε)),
        r = .success j v eo →
        pegExec G e i stk eo0 errs k fk =
          applykont G k j (some v :: stk) (optmax maxErr eo0 eo) errs) ∧
      (∀ (k fk : HolKont α β γ ε) (stk : List (Option γ)) (eo : Option (Locs × ε))
          (errs : List (Locs × ε)) (l : Locs) (err : ε),
        r = .failure l err →
        pegExec G e i stk eo errs k fk =
          applykont G fk i stk (optmax maxErr eo (some (l, err))) ((l, err) :: errs))
  let m2 : (a : List (α × Locs) × PegSym α β γ ε) →
      (b : List (α × Locs) × List γ × (Locs × ε)) → PegEvalList G a b → Prop :=
    fun ⟨i, e⟩ ⟨j, vlist, err⟩ _ =>
      ∀ (f : List γ → γ) (k : HolKont α β γ ε) (stk : List (Option γ))
        (eo : Option (Locs × ε)) (errs : List (Locs × ε)) (vs : List γ),
        pegExec G e i (vs.map some ++ (none :: stk)) eo errs
            (.restoreEO eo (.listsym e f k)) (.poplist f k) =
          applykont G k j (some (f (vs.reverse ++ vlist)) :: stk)
            (optmax maxErr eo (some err)) errs
  have hOptNone : ∀ (eo : Option (Locs × ε)), optmax maxErr eo none = eo :=
    fun eo => (optmaxMaxErr_none eo).2
  have hPgEmpty : ∀ (v : γ) (i : List (α × Locs)) (r : List (Option γ))
      (eo : Option (Locs × ε)) (errs : List (Locs × ε)) (k fk : HolKont α β γ ε),
      pegExec G (.empty v) i r eo errs k fk = applykont G k i (some v :: r) eo errs :=
    fun v i r eo errs k fk => (pegExec_thm G i r eo errs k fk).1 v
  have hPgTokNil : ∀ (P : α → Bool) (f : α × Locs → γ) (r : List (Option γ))
      (eo : Option (Locs × ε)) (errs : List (Locs × ε)) (k fk : HolKont α β γ ε),
      pegExec G (.tok P f) [] r eo errs k fk =
        applykont G fk [] r (optmax maxErr eo (some (eof, G.tokEof))) ((eof, G.tokEof) :: errs) :=
    fun P f r eo errs k fk => (pegExec_thm G [] r eo errs k fk).2.1 P f
  have hPgTokCons : ∀ (P : α → Bool) (f : α × Locs → γ) (x : α × Locs)
      (xs : List (α × Locs)) (r : List (Option γ)) (eo : Option (Locs × ε))
      (errs : List (Locs × ε)) (k fk : HolKont α β γ ε),
      pegExec G (.tok P f) (x :: xs) r eo errs k fk =
        if P x.1 = true then applykont G k xs (some (f x) :: r) eo errs
        else applykont G fk (x :: xs) r (optmax maxErr eo (some (sloc (x :: xs), G.tokFalse)))
          ((sloc (x :: xs), G.tokFalse) :: errs) :=
    fun P f x xs r eo errs k fk => (pegExec_thm G (x :: xs) r eo errs k fk).2.2.1 P f x xs
  have hPgAnyNil : ∀ (f : α × Locs → γ) (r : List (Option γ)) (eo : Option (Locs × ε))
      (errs : List (Locs × ε)) (k fk : HolKont α β γ ε),
      pegExec G (.any f) [] r eo errs k fk =
        applykont G fk [] r (optmax maxErr eo (some (eof, G.anyEof))) ((eof, G.anyEof) :: errs) :=
    fun f r eo errs k fk => (pegExec_thm G [] r eo errs k fk).2.2.2.1 f
  have hPgAnyCons : ∀ (f : α × Locs → γ) (x : α × Locs) (xs : List (α × Locs))
      (r : List (Option γ)) (eo : Option (Locs × ε)) (errs : List (Locs × ε))
      (k fk : HolKont α β γ ε),
      pegExec G (.any f) (x :: xs) r eo errs k fk = applykont G k xs (some (f x) :: r) eo errs :=
    fun f x xs r eo errs k fk => (pegExec_thm G (x :: xs) r eo errs k fk).2.2.2.2.1 f x xs
  have hPgSeq : ∀ (e1 e2 : PegSym α β γ ε) (sf : γ → γ → γ) (i : List (α × Locs))
      (r : List (Option γ)) (eo : Option (Locs × ε)) (errs : List (Locs × ε))
      (k fk : HolKont α β γ ε),
      pegExec G (.seq e1 e2 sf) i r eo errs k fk =
        pegExec G e1 i r eo errs
          (.restoreEO eo (.ksym e2 (.appf2 sf k) (.cmpEO eo (.returnTo i r fk)))) fk :=
    fun e1 e2 sf i r eo errs k fk => (pegExec_thm G i r eo errs k fk).2.2.2.2.2.1 e1 e2 sf
  have hPgChoice : ∀ (e1 e2 : PegSym α β γ ε) (cf : Sum γ γ → γ) (i : List (α × Locs))
      (r : List (Option γ)) (eo : Option (Locs × ε)) (errs : List (Locs × ε))
      (k fk : HolKont α β γ ε),
      pegExec G (.choice e1 e2 cf) i r eo errs k fk =
        pegExec G e1 i r eo errs (.appf1 (fun x => cf (.inl x)) k)
          (.returnTo i r (.ksym e2 (.dropErr (.appf1 (fun x => cf (.inr x)) k)) (.cmpErrs fk))) :=
    fun e1 e2 cf i r eo errs k fk => (pegExec_thm G i r eo errs k fk).2.2.2.2.2.2.1 e1 e2 cf
  have hPgNot : ∀ (e : PegSym α β γ ε) (v : γ) (i : List (α × Locs))
      (r : List (Option γ)) (eo : Option (Locs × ε)) (errs : List (Locs × ε))
      (k fk : HolKont α β γ ε),
      pegExec G (.not e v) i r eo errs k fk =
        pegExec G e i r eo errs
          (.restoreEO eo (.returnTo i r (.addErr (sloc i) G.notFail fk)))
          (.restoreEO eo (.returnTo i (some v :: r) (.dropErr k))) :=
    fun e v i r eo errs k fk => (pegExec_thm G i r eo errs k fk).2.2.2.2.2.2.2.1 e v
  have hPgRpt : ∀ (e : PegSym α β γ ε) (lf : List γ → γ) (i : List (α × Locs))
      (r : List (Option γ)) (eo : Option (Locs × ε)) (errs : List (Locs × ε))
      (k fk : HolKont α β γ ε),
      pegExec G (.rpt e lf) i r eo errs k fk =
        pegExec G e i (none :: r) eo errs (.restoreEO eo (.listsym e lf k)) (.poplist lf k) :=
    fun e lf i r eo errs k fk => (pegExec_thm G i r eo errs k fk).2.2.2.2.2.2.2.2.1 e lf
  have hPgError : ∀ (err : ε) (i : List (α × Locs)) (r : List (Option γ))
      (eo : Option (Locs × ε)) (errs : List (Locs × ε)) (k fk : HolKont α β γ ε),
      pegExec G (.error err) i r eo errs k fk =
        applykont G fk i r (optmax maxErr eo (some (sloc i, err))) ((sloc i, err) :: errs) :=
    fun err i r eo errs k fk => (pegExec_thm G i r eo errs k fk).2.2.2.2.2.2.2.2.2 err
  have hAkKs : ∀ (e : PegSym α β γ ε) (k fk : HolKont α β γ ε) (i : List (α × Locs))
      (r : List (Option γ)) (eo : Option (Locs × ε)) (errs : List (Locs × ε)),
      applykont G (.ksym e k fk) i r eo errs = pegExec G e i r eo errs k fk :=
    fun e k fk i r eo errs => (applykont_thm G i r eo errs).1 e k fk
  have hAkF1 : ∀ (f : γ → γ) (k : HolKont α β γ ε) (v : γ) (i : List (α × Locs))
      (r : List (Option γ)) (eo : Option (Locs × ε)) (errs : List (Locs × ε)),
      applykont G (.appf1 f k) i (some v :: r) eo errs =
        applykont G k i (some (f v) :: r) eo errs :=
    fun f k v i r eo errs => (applykont_thm G i r eo errs).2.1 f k v
  have hAkF2 : ∀ (f : γ → γ → γ) (k : HolKont α β γ ε) (v1 v2 : γ) (i : List (α × Locs))
      (r : List (Option γ)) (eo : Option (Locs × ε)) (errs : List (Locs × ε)),
      applykont G (.appf2 f k) i (some v1 :: some v2 :: r) eo errs =
        applykont G k i (some (f v2 v1) :: r) eo errs :=
    fun f k v1 v2 i r eo errs => (applykont_thm G i r eo errs).2.2.1 f k v1 v2
  have hAkRet : ∀ (i' : List (α × Locs)) (r' : List (Option γ)) (k : HolKont α β γ ε)
      (i : List (α × Locs)) (r : List (Option γ)) (eo : Option (Locs × ε))
      (errs : List (Locs × ε)),
      applykont G (.returnTo i' r' k) i r eo errs = applykont G k i' r' eo errs :=
    fun i' r' k i r eo errs => (applykont_thm G i r eo errs).2.2.2.1 i' r' k
  have hAkAdd : ∀ (l : Locs) (e : ε) (k : HolKont α β γ ε) (i : List (α × Locs))
      (r : List (Option γ)) (eo : Option (Locs × ε)) (errs : List (Locs × ε)),
      applykont G (.addErr l e k) i r eo errs =
        applykont G k i r (optmax maxErr eo (some (l, e))) ((l, e) :: errs) :=
    fun l e k i r eo errs => (applykont_thm G i r eo errs).2.2.2.2.1 l e k
  have hAkDropCons : ∀ (k : HolKont α β γ ε) (e : Locs × ε) (errs : List (Locs × ε))
      (i : List (α × Locs)) (r : List (Option γ)) (eo : Option (Locs × ε)),
      applykont G (.dropErr k) i r eo (e :: errs) = applykont G k i r eo errs :=
    fun k e errs i r eo => (applykont_thm G i r eo (e :: errs)).2.2.2.2.2.2.1 k e errs
  have hAkCmpErrs : ∀ (k : HolKont α β γ ε) (l1 : Locs) (er1 : ε) (l2 : Locs) (er2 : ε)
      (errs : List (Locs × ε)) (i : List (α × Locs)) (r : List (Option γ))
      (eo : Option (Locs × ε)),
      applykont G (.cmpErrs k) i r eo ((l1, er1) :: (l2, er2) :: errs) =
        applykont G k i r eo
          ((if locsLe l2 l1 then (l1, er1) else (l2, er2)) :: errs) :=
    fun k l1 er1 l2 er2 errs i r eo =>
      (applykont_thm G i r eo ((l1, er1) :: (l2, er2) :: errs)).2.2.2.2.2.2.2.1 k l1 er1 l2 er2 errs
  have hAkPopCons : ∀ (f : List γ → γ) (k : HolKont α β γ ε) (le : Locs × ε)
      (errs : List (Locs × ε)) (i : List (α × Locs)) (r : List (Option γ))
      (eo : Option (Locs × ε)),
      applykont G (.poplist f k) i r eo (le :: errs) =
        applykont G k i (holPoplistval f r) eo errs :=
    fun f k le errs i r eo =>
      (applykont_thm G i r eo (le :: errs)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 f k le errs
  have hAkList : ∀ (e : PegSym α β γ ε) (f : List γ → γ) (k : HolKont α β γ ε)
      (i : List (α × Locs)) (r : List (Option γ)) (eo : Option (Locs × ε))
      (errs : List (Locs × ε)),
      applykont G (.listsym e f k) i r eo errs =
        pegExec G e i r eo errs (.restoreEO eo (.listsym e f k)) (.poplist f k) :=
    fun e f k i r eo errs =>
      (applykont_thm G i r eo errs).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e f k
  have hAkRestore : ∀ (eo0 : Option (Locs × ε)) (k : HolKont α β γ ε)
      (i : List (α × Locs)) (r : List (Option γ)) (eo : Option (Locs × ε))
      (errs : List (Locs × ε)),
      applykont G (.restoreEO eo0 k) i r eo errs = applykont G k i r eo0 errs :=
    fun eo0 k i r eo errs =>
      (applykont_thm G i r eo errs).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 eo0 k
  have hAkCmpEO : ∀ (eo0 : Option (Locs × ε)) (k : HolKont α β γ ε) (l : Locs) (err : ε)
      (errs : List (Locs × ε)) (i : List (α × Locs)) (r : List (Option γ))
      (eo : Option (Locs × ε)),
      applykont G (.cmpEO eo0 k) i r eo ((l, err) :: errs) =
        applykont G k i r (optmax maxErr eo0 (some (l, err))) ((l, err) :: errs) :=
    fun eo0 k l err errs i r eo =>
      (applykont_thm G i r eo ((l, err) :: errs)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 eo0 k l err errs
  have listNilCase : ∀ (e : PegSym α β γ ε) (s : List (α × Locs)) (fl : Locs) (fe : ε)
      (a : PegEval G (s, e) (.failure fl fe)),
      m1 (s, e) (.failure fl fe) a →
        m2 (s, e) (s, [], (fl, fe)) (PegEvalList.listNil e s fl fe a) := by
    intro e s fl fe a hf f k stk eo errs vs
    have hf1 : pegExec G e s (vs.map some ++ (none :: stk)) eo errs
        (.restoreEO eo (.listsym e f k)) (.poplist f k) =
        applykont G (.poplist f k) s (vs.map some ++ (none :: stk))
          (optmax maxErr eo (some (fl, fe))) ((fl, fe) :: errs) :=
      hf.2 (.restoreEO eo (.listsym e f k)) (.poplist f k)
        (vs.map some ++ (none :: stk)) eo errs fl fe rfl
    rw [hf1]
    rw [hAkPopCons]
    rw [holPoplistval_mapSome]
    simp only [List.append_nil]
  have listConsCase : ∀ (e : PegSym α β γ ε) (eo0 : Option (Locs × ε)) (eo : Locs × ε)
      (s0 s1 s2 : List (α × Locs)) (c : γ) (cs : List γ)
      (a : PegEval G (s0, e) (.success s1 c eo0))
      (a_1 : PegEvalList G (s1, e) (s2, cs, eo)),
      m1 (s0, e) (.success s1 c eo0) a →
        m2 (s1, e) (s2, cs, eo) a_1 →
          m2 (s0, e) (s2, c :: cs, eo) (PegEvalList.listCons e eo0 eo s0 s1 s2 c cs a a_1) := by
    intro e eo0 eo s0 s1 s2 c cs a a_1 hs hl f k stk eo' errs vs
    have hs1 : pegExec G e s0 (vs.map some ++ (none :: stk)) eo' errs
        (.restoreEO eo' (.listsym e f k)) (.poplist f k) =
        applykont G (.restoreEO eo' (.listsym e f k)) s1
          (some c :: vs.map some ++ (none :: stk)) (optmax maxErr eo' eo0) errs :=
      hs.1 s1 c eo0 eo' (.restoreEO eo' (.listsym e f k)) (.poplist f k)
        (vs.map some ++ (none :: stk)) errs rfl
    rw [hs1]
    rw [hAkRestore]
    rw [hAkList]
    have hstep : pegExec G e s1 ((c :: vs).map some ++ (none :: stk)) eo' errs
        (.restoreEO eo' (.listsym e f k)) (.poplist f k) =
        applykont G k s2 (some (f ((c :: vs).reverse ++ cs)) :: stk)
          (optmax maxErr eo' (some eo)) errs :=
      hl f k stk eo' errs (c :: vs)
    rw [show (c :: vs).map some ++ (none :: stk) = some c :: vs.map some ++ (none :: stk)
      from rfl] at hstep
    rw [hstep]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
  have h1' : ∀ {a : List (α × Locs) × PegSym α β γ ε}
      {r : PegResult (List (α × Locs)) γ ε} (h : PegEval G a r), m1 a r h := by
    refine PegEval.rec (motive_1 := m1) (motive_2 := m2)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ listNilCase listConsCase
    · intro s c
      refine ⟨?_, ?_⟩
      · intro j v eo eo0 k fk stk errs hr
        cases hr
        rw [hPgEmpty]
        rw [hOptNone]
      · intro k fk stk eo errs l err hr
        cases hr
    · intro n s f rule res hlook a ih
      refine ⟨?_, ?_⟩
      · intro j v eo eo0 k fk stk errs hr
        cases res with
        | success j0 v0 eo0' =>
          simp only [resultmap, PegResult.success.injEq] at hr
          obtain ⟨rfl, rfl, rfl⟩ := hr
          simp only [pegNtThm, hlook]
          rw [ih.1 j0 v0 eo0' eo0 (.appf1 f k) fk stk errs rfl]
          rw [hAkF1]
        | failure l0 e0 => cases hr
      · intro k fk stk eo errs l err hr
        cases res with
        | success j0 v0 eo0' => cases hr
        | failure l0 e0 =>
          simp only [resultmap, PegResult.failure.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          simp only [pegNtThm, hlook]
          rw [ih.2 (.appf1 f k) fk stk eo errs l0 e0 rfl]
    · intro h t f
      refine ⟨?_, ?_⟩
      · intro j v eo eo0 k fk stk errs hr
        cases hr
        rw [hPgAnyCons]
        rw [hOptNone]
      · intro k fk stk eo errs l err hr
        cases hr
    · intro f
      refine ⟨?_, ?_⟩
      · intro j v eo eo0 k fk stk errs hr
        cases hr
      · intro k fk stk eo errs l err hr
        cases hr
        rw [hPgAnyNil]
    · intro e t P f hp
      refine ⟨?_, ?_⟩
      · intro j v eo eo0 k fk stk errs hr
        cases hr
        rw [hPgTokCons]
        rw [ite_eq_left hp]
        rw [hOptNone]
      · intro k fk stk eo errs l err hr
        cases hr
    · intro h t P f hp
      refine ⟨?_, ?_⟩
      · intro j v eo eo0 k fk stk errs hr
        cases hr
      · intro k fk stk eo errs l err hr
        cases hr
        rw [hPgTokCons, hp, show sloc (h :: t) = h.2 from rfl]
        simp
    · intro P f
      refine ⟨?_, ?_⟩
      · intro j v eo eo0 k fk stk errs hr
        cases hr
      · intro k fk stk eo errs l err hr
        cases hr
        rw [hPgTokNil]
    · intro e s c fr hpeval hf ih
      refine ⟨?_, ?_⟩
      · intro j v eo eo0 k fk stk errs hr
        cases hr
        cases fr with
        | success j0 v0 eo0' => simp [isFailure] at hf
        | failure l err =>
          rw [hPgNot]
          rw [ih.2 (.restoreEO eo0 (.returnTo s stk (.addErr (sloc s) G.notFail fk)))
            (.restoreEO eo0 (.returnTo s (some c :: stk) (.dropErr k))) stk eo0
            errs l err rfl]
          rw [hAkRestore]
          rw [hAkRet]
          rw [hAkDropCons]
          rw [hOptNone]
      · intro k fk stk eo errs l err hr
        cases hr
    · intro e s r0 c hpeval hs ih
      refine ⟨?_, ?_⟩
      · intro j v eo eo0 k fk stk errs hr
        cases hr
      · intro k fk stk eo errs l err hr
        cases hr
        cases r0 with
        | success j0 v0 eo0' =>
          rw [hPgNot]
          rw [ih.1 j0 v0 eo0' eo
            (.restoreEO eo (.returnTo s stk (.addErr (sloc s) G.notFail fk)))
            (.restoreEO eo (.returnTo s (some c :: stk) (.dropErr k))) stk errs rfl]
          rw [hAkRestore]
          rw [hAkRet]
          rw [hAkAdd]
        | failure l0 e0 => simp [isSuccess] at hs
    · intro e1 e2 s f fl fe hpeval ih
      refine ⟨?_, ?_⟩
      · intro j v eo eo0 k fk stk errs hr
        cases hr
      · intro k fk stk eo errs l err hr
        cases hr
        rw [hPgSeq]
        rw [ih.2 (.restoreEO eo (.ksym e2 (.appf2 f k) (.cmpEO eo (.returnTo s stk fk))))
          fk stk eo errs fl fe rfl]
    · intro e1 e2 f s0 eo s1 c1 fl fe hpeval1 hpeval2 ih1 ih2
      refine ⟨?_, ?_⟩
      · intro j v eo' eo0 k fk stk errs hr
        cases hr
      · intro k fk stk eo0 errs l err hr
        cases hr
        rw [hPgSeq]
        rw [ih1.1 s1 c1 eo eo0
          (.restoreEO eo0 (.ksym e2 (.appf2 f k) (.cmpEO eo0 (.returnTo s0 stk fk))))
          fk stk errs rfl]
        rw [hAkRestore]
        rw [hAkKs]
        rw [ih2.2 (.appf2 f k) (.cmpEO eo0 (.returnTo s0 stk fk)) (some c1 :: stk) eo0
          errs fl fe rfl]
        rw [hAkCmpEO]
        rw [hAkRet]
    · intro e1 e2 s0 s1 s2 c1 c2 f eo1 eo2 hpeval1 hpeval2 ih1 ih2
      refine ⟨?_, ?_⟩
      · intro j v eo eo0 k fk stk errs hr
        cases hr
        rw [hPgSeq]
        rw [ih1.1 s1 c1 eo1 eo0
          (.restoreEO eo0 (.ksym e2 (.appf2 f k) (.cmpEO eo0 (.returnTo s0 stk fk))))
          fk stk errs rfl]
        rw [hAkRestore]
        rw [hAkKs]
        rw [ih2.1 s2 c2 eo2 eo0 (.appf2 f k) (.cmpEO eo0 (.returnTo s0 stk fk))
          (some c1 :: stk) errs rfl]
        rw [hAkF2]
      · intro k fk stk eo errs l err hr
        cases hr
    · intro e1 e2 s f fl1 fe1 fl2 fe2 hpeval1 hpeval2 ih1 ih2
      refine ⟨?_, ?_⟩
      · intro j v eo eo0 k fk stk errs hr
        cases hr
      · intro k fk stk eo0 errs l err hr
        cases hr
        rw [hPgChoice]
        rw [ih1.2 (.appf1 (fun x => f (.inl x)) k)
          (.returnTo s stk
            (.ksym e2 (.dropErr (.appf1 (fun x => f (.inr x)) k)) (.cmpErrs fk)))
          stk eo0 errs fl1 fe1 rfl]
        rw [hAkRet]
        rw [hAkKs]
        rw [ih2.2 (.dropErr (.appf1 (fun x => f (.inr x)) k)) (.cmpErrs fk) stk
          (optmax maxErr eo0 (some (fl1, fe1))) ((fl1, fe1) :: errs) fl2 fe2 rfl]
        rw [hAkCmpErrs]
        rw [← optmaxMaxErr_assoc]
        rfl
    · intro e1 e2 s0 f s r eo hpeval ih
      refine ⟨?_, ?_⟩
      · intro j v eo' eo0 k fk stk errs hr
        cases hr
        rw [hPgChoice]
        rw [ih.1 s r eo eo0 (.appf1 (fun x => f (.inl x)) k)
          (.returnTo s0 stk
            (.ksym e2 (.dropErr (.appf1 (fun x => f (.inr x)) k)) (.cmpErrs fk)))
          stk errs rfl]
        rw [hAkF1]
      · intro k fk stk eo errs l err hr
        cases hr
    · intro e1 e2 s0 s r eo f fl fe hpeval1 hpeval2 ih1 ih2
      refine ⟨?_, ?_⟩
      · intro j v eo' eo0 k fk stk errs hr
        cases hr
        rw [hPgChoice]
        rw [ih1.2 (.appf1 (fun x => f (.inl x)) k)
          (.returnTo s0 stk
            (.ksym e2 (.dropErr (.appf1 (fun x => f (.inr x)) k)) (.cmpErrs fk)))
          stk eo0 errs fl fe rfl]
        rw [hAkRet]
        rw [hAkKs]
        rw [ih2.1 s r eo (optmax maxErr eo0 (some (fl, fe)))
          (.dropErr (.appf1 (fun x => f (.inr x)) k)) (.cmpErrs fk)
          stk ((fl, fe) :: errs) rfl]
        rw [hAkDropCons]
        rw [hAkF1]
        rw [← optmaxMaxErr_assoc]
      · intro k fk stk eo errs l err hr
        cases hr
    · intro e s
      refine ⟨?_, ?_⟩
      · intro j v eo eo0 k fk stk errs hr
        cases hr
      · intro k fk stk eo errs l err hr
        cases hr
        rw [hPgError]
    · intro e f s s1 list err hpeval ih
      refine ⟨?_, ?_⟩
      · intro j v eo eo0 k fk stk errs hr
        cases hr
        rw [hPgRpt]
        have hstep := ih f k stk eo0 errs []
        rw [show [].map some ++ (none :: stk) = (none :: stk) from rfl] at hstep
        rw [hstep]
        simp only [List.reverse_nil, List.nil_append]
      · intro k fk stk eo errs l err hr
        cases hr
  have h1 : ∀ (a : List (α × Locs) × PegSym α β γ ε)
      (r : PegResult (List (α × Locs)) γ ε) (h : PegEval G a r), m1 a r h :=
    fun a r h => h1' h
  have listNilCase2 : ∀ (e : PegSym α β γ ε) (s : List (α × Locs)) (fl : Locs) (fe : ε)
      (a : PegEval G (s, e) (.failure fl fe)),
      True → m2 (s, e) (s, [], (fl, fe)) (PegEvalList.listNil e s fl fe a) := by
    intro e s fl fe a _ f k stk eo errs vs
    have hf := h1 (s, e) (.failure fl fe) a
    rw [hf.2 (.restoreEO eo (.listsym e f k)) (.poplist f k)
      (vs.map some ++ (none :: stk)) eo errs fl fe rfl]
    rw [hAkPopCons]
    rw [holPoplistval_mapSome]
    simp only [List.append_nil]
  have listConsCase2 : ∀ (e : PegSym α β γ ε) (eo0 : Option (Locs × ε)) (eo : Locs × ε)
      (s0 s1 s2 : List (α × Locs)) (c : γ) (cs : List γ)
      (a : PegEval G (s0, e) (.success s1 c eo0))
      (a_1 : PegEvalList G (s1, e) (s2, cs, eo)),
      True → m2 (s1, e) (s2, cs, eo) a_1 →
        m2 (s0, e) (s2, c :: cs, eo) (PegEvalList.listCons e eo0 eo s0 s1 s2 c cs a a_1) := by
    intro e eo0 eo s0 s1 s2 c cs a a_1 _ hl f k stk eo' errs vs
    have hs1 : pegExec G e s0 (vs.map some ++ (none :: stk)) eo' errs
        (.restoreEO eo' (.listsym e f k)) (.poplist f k) =
        applykont G (.restoreEO eo' (.listsym e f k)) s1
          (some c :: vs.map some ++ (none :: stk)) (optmax maxErr eo' eo0) errs :=
      (h1 (s0, e) (.success s1 c eo0) a).1 s1 c eo0 eo'
        (.restoreEO eo' (.listsym e f k)) (.poplist f k)
        (vs.map some ++ (none :: stk)) errs rfl
    rw [hs1]
    rw [hAkRestore]
    rw [hAkList]
    have hstep : pegExec G e s1 ((c :: vs).map some ++ (none :: stk)) eo' errs
        (.restoreEO eo' (.listsym e f k)) (.poplist f k) =
        applykont G k s2 (some (f ((c :: vs).reverse ++ cs)) :: stk)
          (optmax maxErr eo' (some eo)) errs :=
      hl f k stk eo' errs (c :: vs)
    rw [show (c :: vs).map some ++ (none :: stk) = some c :: vs.map some ++ (none :: stk)
      from rfl] at hstep
    rw [hstep]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
  have h2 : ∀ {a : List (α × Locs) × PegSym α β γ ε}
      {b : List (α × Locs) × List γ × (Locs × ε)} (h : PegEvalList G a b), m2 a b h := by
    refine PegEvalList.rec (motive_1 := fun _ _ _ => True) (motive_2 := m2)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ listNilCase2 listConsCase2
    · intros
      trivial
    · intros
      trivial
    · intros
      trivial
    · intros
      trivial
    · intros
      trivial
    · intros
      trivial
    · intros
      trivial
    · intros
      trivial
    · intros
      trivial
    · intros
      trivial
    · intros
      trivial
    · intros
      trivial
    · intros
      trivial
    · intros
      trivial
    · intros
      trivial
    · intros
      trivial
    · intros
      trivial
  exact ⟨fun i e r h => h1 (i, e) r h, fun i e j vlist err h => h2 h⟩

/-- Flapjack helper: the `done` continuation returns a present value. -/
theorem applykont_done_some {α β γ ε : Type} (G : Peg α β γ ε) (i : List (α × Locs))
    (rv : γ) (rs : List (Option γ)) (eo : Option (Locs × ε)) (errs : List (Locs × ε)) :
    applykont G .done i (some rv :: rs) eo errs = .result (.success i rv eo) :=
  (applykont_thm G i (some rv :: rs) eo errs).2.2.2.2.2.2.2.2.2.2.1 rv rs

/-- Flapjack helper: the `failed` continuation reports a present error. -/
theorem applykont_failed_cons {α β γ ε : Type} (G : Peg α β γ ε) (i : List (α × Locs))
    (r : List (Option γ)) (eo : Option (Locs × ε)) (l : Locs) (e : ε)
    (errs : List (Locs × ε)) :
    applykont G .failed i r eo ((l, e) :: errs) = .result (.failure l e) :=
  (applykont_thm G i r eo ((l, e) :: errs)).2.2.2.2.2.2.2.2.2.2.2.2.1 l e errs

/-- Flapjack helper: `optmax maxErr none eo = eo`. -/
theorem optmaxMaxErr_none_left {ε : Type} (eo : Option (Locs × ε)) :
    optmax maxErr none eo = eo :=
  (optmaxMaxErr_none eo).1

/-- Original `exec_correct` (`pegexecScript.sml:337`): HOL's `exec_correct0` with
    the result shape substituted in (HOL's `SIMP_RULE ... DNF_ss []`). -/
@[hol "HOL/examples/formal-languages/context-free/pegexecScript.sml" "exec_correct"]
theorem execCorrect {α β γ ε : Type} (G : Peg α β γ ε) :
    (∀ (i : List (α × Locs)) (e : PegSym α β γ ε) (j : List (α × Locs)) (v : γ)
        (eo eo0 : Option (Locs × ε)) (k fk : HolKont α β γ ε)
        (stk : List (Option γ)) (errs : List (Locs × ε)),
        PegEval G (i, e) (.success j v eo) →
        pegExec G e i stk eo0 errs k fk =
          applykont G k j (some v :: stk) (optmax maxErr eo0 eo) errs) ∧
      (∀ (i : List (α × Locs)) (e : PegSym α β γ ε) (k fk : HolKont α β γ ε)
        (stk : List (Option γ)) (eo : Option (Locs × ε)) (errs : List (Locs × ε))
        (l : Locs) (err : ε),
        PegEval G (i, e) (.failure l err) →
        pegExec G e i stk eo errs k fk =
          applykont G fk i stk (optmax maxErr eo (some (l, err))) ((l, err) :: errs)) ∧
      (∀ (i : List (α × Locs)) (e : PegSym α β γ ε) (j : List (α × Locs))
        (vlist : List γ) (err : Locs × ε) (f : List γ → γ) (k : HolKont α β γ ε)
        (stk : List (Option γ)) (eo : Option (Locs × ε)) (errs : List (Locs × ε))
        (vs : List γ),
        PegEvalList G (i, e) (j, vlist, err) →
        pegExec G e i (vs.map some ++ (none :: stk)) eo errs
            (.restoreEO eo (.listsym e f k)) (.poplist f k) =
          applykont G k j (some (f (vs.reverse ++ vlist)) :: stk)
            (optmax maxErr eo (some err)) errs) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i e j v eo eo0 k fk stk errs h
    exact ((pegExecCorrect0 G).1 i e (.success j v eo) h).1 j v eo eo0 k fk stk errs rfl
  · intro i e k fk stk eo errs l err h
    exact ((pegExecCorrect0 G).1 i e (.failure l err) h).2 k fk stk eo errs l err rfl
  · intro i e j vlist err f k stk eo errs vs h
    exact (pegExecCorrect0 G).2 i e j vlist err h f k stk eo errs vs

/-- Original `pegexec_succeeds` (`pegexecScript.sml:340`): a successful parse is
    reported by the machine with `done`/`failed` continuations. -/
@[hol "HOL/examples/formal-languages/context-free/pegexecScript.sml" "pegexec_succeeds"]
theorem pegexecSucceeds {α β γ ε : Type} (G : Peg α β γ ε) (i : List (α × Locs))
    (e : PegSym α β γ ε) (j : List (α × Locs)) (v : γ) (eo eo0 : Option (Locs × ε)) :
    PegEval G (i, e) (.success j v eo) →
      pegExec G e i [] eo0 [] .done .failed =
        .result (.success j v (optmax maxErr eo0 eo)) := by
  intro h
  rw [(execCorrect G).1 i e j v eo eo0 .done .failed [] [] h]
  rw [applykont_done_some]

/-- Original `pegexec_fails` (`pegexecScript.sml:347`): a failed parse is
    reported by the machine with `done`/`failed` continuations. -/
@[hol "HOL/examples/formal-languages/context-free/pegexecScript.sml" "pegexec_fails"]
theorem pegexecFails {α β γ ε : Type} (G : Peg α β γ ε) (i : List (α × Locs))
    (e : PegSym α β γ ε) (l : Locs) (err : ε) (eo0 : Option (Locs × ε)) :
    PegEval G (i, e) (.failure l err) →
      pegExec G e i [] eo0 [] .done .failed = .result (.failure l err) := by
  intro h
  rw [(execCorrect G).2.1 i e .done .failed [] eo0 [] l err h]
  rw [applykont_failed_cons]

/-- Original `pegexec` (`pegexecScript.sml:357`): every parse is reported as the
    machine's result. -/
@[hol "HOL/examples/formal-languages/context-free/pegexecScript.sml" "pegexec"]
theorem pegexec {α β γ ε : Type} (G : Peg α β γ ε) (s : List (α × Locs))
    (e : PegSym α β γ ε) (r : PegResult (List (α × Locs)) γ ε) :
    PegEval G (s, e) r →
      pegExec G e s [] none [] .done .failed = .result r := by
  intro h
  cases r with
  | success j v eo =>
    rw [pegexecSucceeds G s e j v eo none h]
    rw [optmaxMaxErr_none_left]
  | failure l err =>
    rw [pegexecFails G s e l err none h]

/-- Original `peg_eval_executed` (`pegexecScript.sml:365`): in a well-formed
    grammar the parse relation and the machine agree exactly. -/
@[hol "HOL/examples/formal-languages/context-free/pegexecScript.sml" "peg_eval_executed"
  (total_function_inhabitants := [γ])]
theorem pegEvalExecuted {α β γ ε : Type} [Nonempty γ] (G : Peg α β γ ε)
    (e : PegSym α β γ ε) (s : List (α × Locs)) (r : PegResult (List (α × Locs)) γ ε) :
    wfG G ∧ e ∈ Gexprs G →
      (PegEval G (s, e) r ↔
        pegExec G e s [] none [] .done .failed = .result r) := by
  rintro ⟨hwf, he⟩
  constructor
  · exact fun h => pegexec G s e r h
  · intro h
    obtain ⟨r', hr'⟩ := peg_eval_total G hwf s e he
    have h2 := pegexec G s e r' hr'
    rw [h2] at h
    cases h
    exact hr'

/-- Original `pegparse_eq_SOME` (`pegexecScript.sml:388`): the driver succeeds
    exactly on successful parses of a well-formed grammar. -/
@[hol "HOL/examples/formal-languages/context-free/pegexecScript.sml" "pegparse_eq_SOME"
  (total_function_inhabitants := [γ, ε])]
theorem pegparseEqSome {α β γ ε : Type} [Nonempty γ] [Nonempty ε] (G : Peg α β γ ε)
    (s s' : List (α × Locs)) (v : γ) (eo : Option (Locs × ε)) :
    pegparse G s = some (s', v, eo) ↔
      wfG G ∧ PegEval G (s, G.start) (.success s' v eo) := by
  by_cases hwf : wfG G
  · obtain ⟨r, hr⟩ := peg_eval_total G hwf s G.start (start_in_Gexprs G)
    have hdet := (peg_deterministic G).1 s G.start r hr
    have hexec := pegexec G s G.start r hr
    have hd : destResult (pegExec G G.start s [] none [] .done .failed) = r := by
      rw [hexec]
      rfl
    rw [pegparse, ite_eq_left hwf, hd]
    cases r with
    | success j v' eo' =>
      constructor
      · intro h
        obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj h
        exact ⟨hwf, hr⟩
      · intro h
        obtain ⟨_, hpe⟩ := h
        have h2 := (hdet (.success s' v eo)).1 hpe
        cases h2
        rfl
    | failure l err =>
      constructor
      · intro h
        exact absurd h (by simp)
      · rintro ⟨_, hpe⟩
        exact absurd ((hdet (.success s' v eo)).1 hpe) (by simp)
  · constructor
    · intro h
      rw [pegparse, ite_eq_right hwf] at h
      exact absurd h (by simp)
    · rintro ⟨h, _⟩
      exact absurd h hwf

/-- Original `pegparse_eq_NONE` (`pegexecScript.sml:402`): the driver fails
    exactly when the grammar is ill-formed or the parse fails. -/
@[hol "HOL/examples/formal-languages/context-free/pegexecScript.sml" "pegparse_eq_NONE"
  (total_function_inhabitants := [γ, ε])]
theorem pegparseEqNone {α β γ ε : Type} [Nonempty γ] [Nonempty ε] (G : Peg α β γ ε)
    (s : List (α × Locs)) :
    pegparse G s = (none : Option (List (α × Locs) × γ × Option (Locs × ε))) ↔
      ¬ wfG G ∨ ∃ (l : Locs) (e : ε), PegEval G (s, G.start) (.failure l e) := by
  by_cases hwf : wfG G
  · obtain ⟨r, hr⟩ := peg_eval_total G hwf s G.start (start_in_Gexprs G)
    have hdet := (peg_deterministic G).1 s G.start r hr
    have hexec := pegexec G s G.start r hr
    have hd : destResult (pegExec G G.start s [] none [] .done .failed) = r := by
      rw [hexec]
      rfl
    rw [pegparse, ite_eq_left hwf, hd]
    cases r with
    | success j v' eo' =>
      constructor
      · intro h
        exact absurd h (by simp)
      · rintro (h | ⟨l, e, hev⟩)
        · exact absurd hwf h
        · exact absurd ((hdet (.failure l e)).1 hev) (by simp)
    | failure l err =>
      constructor
      · intro _
        exact Or.inr ⟨l, err, hr⟩
      · intro _
        rfl
  · constructor
    · intro _
      exact Or.inl hwf
    · intro _
      rw [pegparse, ite_eq_right hwf]

/-- Original `peg_exec_total` (`pegexecScript.sml:414`): the machine terminates
    on the start expression of a well-formed grammar. -/
@[hol "HOL/examples/formal-languages/context-free/pegexecScript.sml" "peg_exec_total"
  (total_function_inhabitants := [γ])]
theorem pegExecTotal {α β γ ε : Type} [Nonempty γ] (G : Peg α β γ ε)
    (i : List (α × Locs)) :
    wfG G → ∃ r, pegExec G G.start i [] none [] .done .failed = .result r := by
  intro hwf
  obtain ⟨pr, hpr⟩ := peg_eval_total G hwf i G.start (start_in_Gexprs G)
  exact ⟨pr, pegexec G i G.start pr hpr⟩

/-- Original `coreloop_total` (`pegexecScript.sml:427`): the machine loop
    terminates on the start expression of a well-formed grammar. -/
@[hol "HOL/examples/formal-languages/context-free/pegexecScript.sml" "coreloop_total"
  (total_function_inhabitants := [γ])]
theorem coreloopTotal {α β γ ε : Type} [Nonempty γ] (G : Peg α β γ ε)
    (i : List (α × Locs)) :
    wfG G → ∃ r, coreloop G (.ev G.start i [] none [] .done .failed) = some (.result r) := by
  intro hwf
  obtain ⟨r, hr⟩ := pegExecTotal G i hwf
  refine ⟨r, ?_⟩
  have hr2 : (match coreloop G (.ev G.start i [] none [] .done .failed) with
      | some res => res
      | none => .looped) = .result r := hr
  cases hc : coreloop G (.ev G.start i [] none [] .done .failed) with
  | none =>
    rw [hc] at hr2
    simp only [] at hr2
    cases hr2
  | some res =>
    rw [hc] at hr2
    simp only [] at hr2
    rw [hr2]

end Flapjack.CakeParser
