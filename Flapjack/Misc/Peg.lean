module

public import Flapjack.Misc.Grammar
public import Flapjack.Misc.Location

@[expose] public section

/-! `pegScript.sml`: the generic PEG grammar carriers and result helpers of the
TRX-style parser (Koprowski and Binsztok).  The grammar's `'b inf` type is
HOL's `'b + num` abbreviation, rendered as `Sum β Nat`, exactly as in
`Flapjack.Misc.Grammar`. -/
namespace Flapjack.Misc.Peg

open Flapjack.Misc.Location

attribute [local instance] Classical.propDecidable

/-- Original `pegsym` (`pegScript.sml:13-24`): the PEG expression datatype, with
    independent terminal `α`, nonterminal `β`, semantic-value `γ` and error `ε`
    carriers.  Constructor order and payloads follow HOL. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "pegsym"]
inductive PegSym (α β γ ε : Type) where
  | empty (c : γ) : PegSym α β γ ε
  | any (f : α × Locs → γ) : PegSym α β γ ε
  | tok (pred : α → Bool) (f : α × Locs → γ) : PegSym α β γ ε
  | nt (n : Sum β Nat) (f : γ → γ) : PegSym α β γ ε
  | seq (e1 e2 : PegSym α β γ ε) (f : γ → γ → γ) : PegSym α β γ ε
  | choice (e1 e2 : PegSym α β γ ε) (f : Sum γ γ → γ) : PegSym α β γ ε
  | rpt (e : PegSym α β γ ε) (f : List γ → γ) : PegSym α β γ ε
  | not (e : PegSym α β γ ε) (c : γ) : PegSym α β γ ε
  | error (e : ε) : PegSym α β γ ε

/-- `PegSym` is inhabited whenever its semantic-value carrier is: HOL types are
    always inhabited, and the `empty` constructor carries exactly one value.
    This is the instance that `holFrange` needs when the range of a grammar's
    rules map is taken. -/
noncomputable instance instNonemptyPegSym {α β γ ε : Type} [Nonempty γ] :
    Nonempty (PegSym α β γ ε) :=
  ⟨.empty (Classical.choice ‹Nonempty γ›)⟩

/-- Original `peg` (`pegScript.sml:26-32`): the grammar record, with the rules
    map keyed by `'b inf` (i.e. `Sum β Nat`) and carrying the PEG expressions.
    HOL's record fields are kept in order. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "peg"
  (fmap_as_finite_support := [rules])]
structure Peg (α β γ ε : Type) where
  start : PegSym α β γ ε
  anyEof : ε
  tokFalse : ε
  tokEof : ε
  notFail : ε
  rules : HolFiniteMapExact (Sum β Nat) (PegSym α β γ ε)

/-- Flapjack lookup-and-support view of the PEG grammar's rules map. -/
structure PegBroad (α β γ ε : Type) where
  start : PegSym α β γ ε
  anyEof : ε
  tokFalse : ε
  tokEof : ε
  notFail : ε
  lookup : Sum β Nat → Option (PegSym α β γ ε)
  finiteSupport : ∃ keys : List (Sum β Nat), ∀ key, lookup key ≠ none → key ∈ keys

namespace PegBroad

/-- Forget the canonical wrapper while retaining its support certificate. -/
def toBroad {α β γ ε : Type} (g : Peg α β γ ε) : PegBroad α β γ ε :=
  ⟨g.start, g.anyEof, g.tokFalse, g.tokEof, g.notFail, g.rules.lookup, g.rules.finiteSupport⟩

/-- Reconstruct the canonical PEG grammar from its lookup and support view. -/
def ofBroad {α β γ ε : Type} (g : PegBroad α β γ ε) : Peg α β γ ε :=
  ⟨g.start, g.anyEof, g.tokFalse, g.tokEof, g.notFail, ⟨g.lookup, g.finiteSupport⟩⟩

end PegBroad

/-- The PEG grammar's canonical finite-map representation has a two-way
    lookup-and-support roundtrip with its broad view. -/
theorem holFmapAsFiniteSupportWitness {α β γ ε : Type} :
    (∀ g : PegBroad α β γ ε, PegBroad.toBroad (PegBroad.ofBroad g) = g) ∧
    (∀ g : Peg α β γ ε, PegBroad.ofBroad (PegBroad.toBroad g) = g) := by
  constructor
  · intro g
    cases g
    rfl
  · intro g
    cases g
    rfl

/-- Original `pegresult` (`pegScript.sml:34-36`): a successful parse keeps the
    unconsumed input, the semantic value and the optional farthest-error
    position; a failure keeps the position and the error. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "pegresult"]
inductive PegResult (α γ ε : Type) where
  | success (s : α) (c : γ) (eo : Option (Locs × ε)) : PegResult α γ ε
  | failure (fl : Locs) (fe : ε) : PegResult α γ ε

/-- Original `isSuccess_def` (`pegScript.sml:38`). -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "isSuccess_def"]
def isSuccess {α γ ε : Type} : PegResult α γ ε → Bool
  | .success _ _ _ => true
  | .failure _ _ => false

/-- Original `isFailure_def` (`pegScript.sml:42`). -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "isFailure_def"]
def isFailure {α γ ε : Type} : PegResult α γ ε → Bool
  | .success _ _ _ => false
  | .failure _ _ => true

/-- Original `resultmap_def` (`pegScript.sml:47`): map the semantic value of a
    successful parse, leaving failures untouched. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "resultmap_def"]
def resultmap {α γ δ ε : Type} (f : γ → δ) : PegResult α γ ε → PegResult α δ ε
  | .success a c eo => .success a (f c) eo
  | .failure fl fe => .failure fl fe

/-- Original `MAXerr_def` (`pegScript.sml:70`): keep the farther of two error
    positions, using the reviewed `locsle` order. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "MAXerr_def"]
noncomputable def maxErr {ε : Type} (a b : Locs × ε) : Locs × ε :=
  if locsLe a.1 b.1 then b else a

/-- Original `optmax_def` (`pegScript.sml:75`): combine two optional error
    positions, preferring the present one and combining two present ones. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "optmax_def"]
def optmax {β : Type} (f : β → β → β) : Option β → Option β → Option β
  | none, none => none
  | none, some x => some x
  | some x, none => some x
  | some x, some y => some (f x y)

/-- HOL's local `EOF` overload (`pegScript.sml:89`): the end-of-file span. -/
def eof : Locs := .locs .eofPt .eofPt

/-- Original `sloc_def` (`pegScript.sml:90`): the position of the next input
    element, or `EOF` at the end of the input. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "sloc_def"]
def sloc {α : Type} : List (α × Locs) → Locs
  | [] => eof
  | (_, l) :: _ => l

/-- Original `resultmap_EQ_Success` (`pegScript.sml:56`). -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "resultmap_EQ_Success"]
theorem resultmap_eq_success {α γ δ ε : Type} (f : γ → δ) (r : PegResult α γ ε)
    (a : α) (x : δ) (eo : Option (Locs × ε)) :
    resultmap f r = .success a x eo ↔ ∃ x0, r = .success a x0 eo ∧ x = f x0 := by
  cases r with
  | success s c e =>
    simp only [resultmap, PegResult.success.injEq]
    constructor
    · rintro ⟨hs, hx, he⟩
      refine ⟨c, ?_, hx.symm⟩
      simp [hs, he]
    · rintro ⟨x0, h, hx⟩
      obtain ⟨hs, hc, he⟩ := h
      exact ⟨hs, by rw [hc, ← hx], he⟩
  | failure fl fe =>
    simp only [resultmap]
    constructor
    · intro h
      cases h
    · rintro ⟨x0, h, -⟩
      cases h

/-- Original `resultmap_EQ_Failure` (`pegScript.sml:61`): both orientations of
    the failure equation. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "resultmap_EQ_Failure"]
theorem resultmap_eq_failure {α γ δ ε : Type} (f : γ → δ) (r : PegResult α γ ε)
    (fl : Locs) (fe : ε) :
    (resultmap f r = .failure fl fe ↔ r = .failure fl fe) ∧
      (.failure fl fe = resultmap f r ↔ r = .failure fl fe) := by
  cases r with
  | success s c e =>
    simp only [resultmap]
    simp
  | failure fl' fe' =>
    simp only [resultmap]
    constructor
    · constructor
      · intro h
        cases h
        rfl
      · intro h
        cases h
        rfl
    · constructor
      · intro h
        cases h
        rfl
      · intro h
        cases h
        rfl

/-- Original `resultmap_I` (`pegScript.sml:67`). -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "resultmap_I"]
theorem resultmap_id {α γ ε : Type} (r : PegResult α γ ε) : resultmap id r = r := by
  cases r with
  | success s c e => rfl
  | failure fl fe => rfl

/-- Original `sloc_thm` (`pegScript.sml:96`). -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "sloc_thm"]
theorem sloc_thm {α : Type} :
    sloc ([] : List (α × Locs)) = eof ∧
      ∀ (c : α) (l : Locs) (t : List (α × Locs)), sloc ((c, l) :: t) = l := by
  constructor
  · rfl
  · intro c l t
    rfl

/-- Original `UNCURRY_Failure_EQ_Success[simp]` (`pegScript.sml:189`): the
    pair-destructured failure never equals a success. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "UNCURRY_Failure_EQ_Success"]
theorem uncurry_failure_ne_success {α β γ : Type} (fle : Locs × γ) (s : α) (r : β)
    (eo : Option (Locs × γ)) :
    PegResult.failure fle.1 fle.2 ≠ PegResult.success s r eo := by
  intro h
  cases h

/-- Original `FORALL_result` (`pegScript.sml:337`): quantifying over all parse
    results is quantifying over both constructors. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "FORALL_result"]
theorem forall_result {α β γ : Type} (P : PegResult α β γ → Prop) :
    (∀ r, P r) ↔ (∀ a c eo, P (.success a c eo)) ∧ (∀ fl fe, P (.failure fl fe)) := by
  constructor
  · intro h
    exact ⟨fun a c eo => h _, fun fl fe => h _⟩
  · rintro ⟨h1, h2⟩ r
    cases r with
    | success a c eo => exact h1 a c eo
    | failure fl fe => exact h2 fl fe

/-- Original `EXISTS_result` (`pegScript.sml:343`): an existential over parse
    results splits into the two constructors. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "EXISTS_result"]
theorem exists_result {α β γ : Type} (P : PegResult α β γ → Prop) :
    (∃ r, P r) ↔ (∃ a c eo, P (.success a c eo)) ∨ (∃ fl fe, P (.failure fl fe)) := by
  constructor
  · rintro ⟨r, hr⟩
    cases r with
    | success a c eo => exact Or.inl ⟨a, c, eo, hr⟩
    | failure fl fe => exact Or.inr ⟨fl, fe, hr⟩
  · rintro (⟨a, c, eo, h⟩ | ⟨fl, fe, h⟩)
    · exact ⟨.success a c eo, h⟩
    · exact ⟨.failure fl fe, h⟩

/-! `peg_eval` and `peg_eval_list` (`pegScript.sml:99-160`): the PEG evaluation
relation, mutually defined with its repetition-list relation.  HOL's
`n ∈ FDOM G.rules ∧ peg_eval G (s, G.rules ' n) res` premise is the reviewed
`G.rules.lookup n = some rule` form, `EOF` is the documented `eof` span,
`UNCURRY Failure` is the pair-destructing failure, and `MAXerr`/`optmax` are the
reviewed helpers. -/
mutual
/-- Original `peg_eval` (`pegScript.sml:99-153`): one PEG evaluation step. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "peg_eval"]
inductive PegEval {α β γ ε : Type} (G : Peg α β γ ε) :
    List (α × Locs) × PegSym α β γ ε → PegResult (List (α × Locs)) γ ε → Prop where
  | empty (s : List (α × Locs)) (c : γ) :
      PegEval G (s, .empty c) (.success s c none)
  | nt (n : Sum β Nat) (s : List (α × Locs)) (f : γ → γ) (rule : PegSym α β γ ε)
      (res : PegResult (List (α × Locs)) γ ε) :
      G.rules.lookup n = some rule →
      PegEval G (s, rule) res →
      PegEval G (s, .nt n f) (resultmap f res)
  | anySuccess (h : α × Locs) (t : List (α × Locs)) (f : α × Locs → γ) :
      PegEval G (h :: t, .any f) (.success t (f h) none)
  | anyFailure (f : α × Locs → γ) :
      PegEval G ([], .any f) (.failure eof G.anyEof)
  | tokSuccess (e : α × Locs) (t : List (α × Locs)) (P : α → Bool) (f : α × Locs → γ) :
      P e.1 = true →
      PegEval G (e :: t, .tok P f) (.success t (f e) none)
  | tokFailureF (h : α × Locs) (t : List (α × Locs)) (P : α → Bool)
      (f : α × Locs → γ) :
      P h.1 = false →
      PegEval G (h :: t, .tok P f) (.failure h.2 G.tokFalse)
  | tokFailureEof (P : α → Bool) (f : α × Locs → γ) :
      PegEval G ([], .tok P f) (.failure eof G.tokEof)
  | notSuccess (e : PegSym α β γ ε) (s : List (α × Locs)) (c : γ)
      (fr : PegResult (List (α × Locs)) γ ε) :
      PegEval G (s, e) fr →
      isFailure fr = true →
      PegEval G (s, .not e c) (.success s c none)
  | notFailure (e : PegSym α β γ ε) (s : List (α × Locs))
      (r : PegResult (List (α × Locs)) γ ε) (c : γ) :
      PegEval G (s, e) r →
      isSuccess r = true →
      PegEval G (s, .not e c) (.failure (sloc s) G.notFail)
  | seqFail1 (e1 e2 : PegSym α β γ ε) (s : List (α × Locs)) (f : γ → γ → γ)
      (fl : Locs) (fe : ε) :
      PegEval G (s, e1) (.failure fl fe) →
      PegEval G (s, .seq e1 e2 f) (.failure fl fe)
  | seqFail2 (e1 e2 : PegSym α β γ ε) (f : γ → γ → γ) (s0 : List (α × Locs))
      (eo : Option (Locs × ε)) (s1 : List (α × Locs)) (c1 : γ) (fl : Locs) (fe : ε) :
      PegEval G (s0, e1) (.success s1 c1 eo) →
      PegEval G (s1, e2) (.failure fl fe) →
      PegEval G (s0, .seq e1 e2 f) (.failure fl fe)
  | seqSuccess (e1 e2 : PegSym α β γ ε) (s0 s1 s2 : List (α × Locs))
      (c1 c2 : γ) (f : γ → γ → γ) (eo1 eo2 : Option (Locs × ε)) :
      PegEval G (s0, e1) (.success s1 c1 eo1) →
      PegEval G (s1, e2) (.success s2 c2 eo2) →
      PegEval G (s0, .seq e1 e2 f) (.success s2 (f c1 c2) eo2)
  | choiceFail (e1 e2 : PegSym α β γ ε) (s : List (α × Locs)) (f : Sum γ γ → γ)
      (fl1 : Locs) (fe1 : ε) (fl2 : Locs) (fe2 : ε) :
      PegEval G (s, e1) (.failure fl1 fe1) →
      PegEval G (s, e2) (.failure fl2 fe2) →
      PegEval G (s, .choice e1 e2 f)
        (.failure (maxErr (fl1, fe1) (fl2, fe2)).1 (maxErr (fl1, fe1) (fl2, fe2)).2)
  | choiceSuccess1 (e1 e2 : PegSym α β γ ε) (s0 : List (α × Locs)) (f : Sum γ γ → γ)
      (s : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)) :
      PegEval G (s0, e1) (.success s r eo) →
      PegEval G (s0, .choice e1 e2 f) (.success s (f (.inl r)) eo)
  | choiceSuccess2 (e1 e2 : PegSym α β γ ε) (s0 : List (α × Locs))
      (s : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)) (f : Sum γ γ → γ)
      (fl : Locs) (fe : ε) :
      PegEval G (s0, e1) (.failure fl fe) →
      PegEval G (s0, e2) (.success s r eo) →
      PegEval G (s0, .choice e1 e2 f)
        (.success s (f (.inr r)) (optmax maxErr (some (fl, fe)) eo))
  | error (e : ε) (s : List (α × Locs)) :
      PegEval G (s, .error e) (.failure (sloc s) e)
  | rpt (e : PegSym α β γ ε) (f : List γ → γ) (s : List (α × Locs))
      (s1 : List (α × Locs)) (list : List γ) (err : Locs × ε) :
      PegEvalList G (s, e) (s1, list, err) →
      PegEval G (s, .rpt e f) (.success s1 (f list) (some err))

/-- Original `peg_eval_list` (`pegScript.sml:155-160`): the repetition-list
    relation, mutual with `peg_eval`. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "peg_eval_list"]
inductive PegEvalList {α β γ ε : Type} (G : Peg α β γ ε) :
    List (α × Locs) × PegSym α β γ ε → List (α × Locs) × List γ × (Locs × ε) → Prop where
  | listNil (e : PegSym α β γ ε) (s : List (α × Locs)) (fl : Locs) (fe : ε) :
      PegEval G (s, e) (.failure fl fe) →
      PegEvalList G (s, e) (s, [], (fl, fe))
  | listCons (e : PegSym α β γ ε) (eo0 : Option (Locs × ε)) (eo : Locs × ε)
      (s0 s1 s2 : List (α × Locs)) (c : γ) (cs : List γ) :
      PegEval G (s0, e) (.success s1 c eo0) →
      PegEvalList G (s1, e) (s2, cs, eo) →
      PegEvalList G (s0, e) (s2, c :: cs, eo)
end

/-! The `peg_eval` characterisation theorems (`pegScript.sml:546-600`): each
    constructor of the evaluation relation inverted into an explicit
    existential form.  HOL's `Success`/`Failure` are `.success`/`.failure`, its
    `FDOM`/`FAPPLY` pair is the reviewed `lookup = some rule` form, `UNCURRY
    Failure` is the pair-destructured `.failure`, and HOL's `¬P`/`P` on a `bool`
    predicate are `P … = false`/`P … = true`. -/

/-- Original `peg_eval_seq_SOME` (`pegScript.sml:546`). -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "peg_eval_seq_SOME"]
theorem peg_eval_seq_SOME {α β γ ε : Type} (G : Peg α β γ ε) (i0 : List (α × Locs))
    (s1 s2 : PegSym α β γ ε) (f : γ → γ → γ) (i : List (α × Locs)) (r : γ)
    (eo : Option (Locs × ε)) :
    PegEval G (i0, .seq s1 s2 f) (.success i r eo) ↔
      ∃ i1 r1 r2 eo1, PegEval G (i0, s1) (.success i1 r1 eo1) ∧
        PegEval G (i1, s2) (.success i r2 eo) ∧ r = f r1 r2 := by
  constructor
  · intro h
    cases h with
    | seqSuccess e1 e2 s0 s1 s2 c1 c2 f eo1 eo2 h1 h2 =>
      exact ⟨s1, c1, c2, eo1, h1, h2, rfl⟩
  · rintro ⟨i1, r1, r2, eo1, h1, h2, rfl⟩
    apply PegEval.seqSuccess
    · exact h1
    · exact h2

/-- Original `peg_eval_seq_NONE` (`pegScript.sml:554`). -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "peg_eval_seq_NONE"]
theorem peg_eval_seq_NONE {α β γ ε : Type} (G : Peg α β γ ε) (i0 : List (α × Locs))
    (s1 s2 : PegSym α β γ ε) (f : γ → γ → γ) (fl : Locs) (fe : ε) :
    PegEval G (i0, .seq s1 s2 f) (.failure fl fe) ↔
      PegEval G (i0, s1) (.failure fl fe) ∨
        ∃ i r eo, PegEval G (i0, s1) (.success i r eo) ∧
          PegEval G (i, s2) (.failure fl fe) := by
  constructor
  · intro h
    cases h with
    | seqFail1 e1 e2 s f fl fe h1 => exact Or.inl h1
    | seqFail2 e1 e2 f s0 eo s1 c1 fl fe h1 h2 => exact Or.inr ⟨s1, c1, eo, h1, h2⟩
  · intro h
    rcases h with h1 | ⟨i, r, eo, h1, h2⟩
    · apply PegEval.seqFail1
      exact h1
    · apply PegEval.seqFail2
      · exact h1
      · exact h2

/-- Original `peg_eval_tok_NONE` (`pegScript.sml:563`), HOL's `SIMP_CONV`
    result: a token failure either rejects a present symbol or hits the end of
    the input. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "peg_eval_tok_NONE"]
theorem peg_eval_tok_NONE {α β γ ε : Type} (G : Peg α β γ ε) (i : List (α × Locs))
    (P : α → Bool) (f : α × Locs → γ) (fl : Locs) (fe : ε) :
    PegEval G (i, .tok P f) (.failure fl fe) ↔
      (∃ h t, i = h :: t ∧ fl = h.2 ∧ fe = G.tokFalse ∧ P h.1 = false) ∨
        (i = [] ∧ fl = eof ∧ fe = G.tokEof) := by
  constructor
  · intro h
    cases h with
    | tokFailureF h' t P f hP => exact Or.inl ⟨h', t, rfl, rfl, rfl, hP⟩
    | tokFailureEof P f => exact Or.inr ⟨rfl, rfl, rfl⟩
  · intro h
    rcases h with ⟨h', t, hi, hfl, hfe, hP⟩ | ⟨hi, hfl, hfe⟩
    · subst hi
      subst hfl
      subst hfe
      apply PegEval.tokFailureF
      exact hP
    · subst hi
      subst hfl
      subst hfe
      apply PegEval.tokFailureEof

/-- Original `peg_eval_tok_SOME` (`pegScript.sml:567`). -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "peg_eval_tok_SOME"]
theorem peg_eval_tok_SOME {α β γ ε : Type} (G : Peg α β γ ε) (i0 : List (α × Locs))
    (P : α → Bool) (f : α × Locs → γ) (i : List (α × Locs)) (r : γ)
    (eo : Option (Locs × ε)) :
    PegEval G (i0, .tok P f) (.success i r eo) ↔
      ∃ h l, P h = true ∧ i0 = (h, l) :: i ∧ r = f (h, l) ∧ eo = none := by
  constructor
  · intro h
    cases h with
    | tokSuccess e t P f hP => exact ⟨e.1, e.2, hP, rfl, rfl, rfl⟩
  · rintro ⟨h, l, hP, rfl, rfl, rfl⟩
    apply PegEval.tokSuccess
    exact hP

/-- Original `peg_eval_empty[simp]` (`pegScript.sml:573`). -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "peg_eval_empty"]
theorem peg_eval_empty {α β γ ε : Type} (G : Peg α β γ ε) (i : List (α × Locs)) (r : γ)
    (x : PegResult (List (α × Locs)) γ ε) :
    PegEval G (i, .empty r) x ↔ x = .success i r none := by
  constructor
  · intro h
    cases h with
    | empty s c => rfl
  · intro h
    cases h
    apply PegEval.empty

/-- Original `peg_eval_NT_SOME` (`pegScript.sml:578`): HOL's `N ∈ FDOM G.rules`
    and `G.rules ' N` are the reviewed `lookup N = some rule` form used by the
    `nt` constructor. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "peg_eval_NT_SOME"]
theorem peg_eval_NT_SOME {α β γ ε : Type} (G : Peg α β γ ε) (i0 : List (α × Locs))
    (N : Sum β Nat) (f : γ → γ) (i : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)) :
    PegEval G (i0, .nt N f) (.success i r eo) ↔
      ∃ r0 rule, r = f r0 ∧ G.rules.lookup N = some rule ∧
        PegEval G (i0, rule) (.success i r0 eo) := by
  constructor
  · intro h
    generalize hres : (PegResult.success i r eo : PegResult (List (α × Locs)) γ ε) = res at h
    cases h with
    | nt n s f rule res0 hlook hpe =>
      cases res0 with
      | success a c eo0 =>
        simp only [resultmap, PegResult.success.injEq] at hres
        obtain ⟨rfl, rfl, rfl⟩ := hres
        exact ⟨c, rule, rfl, hlook, hpe⟩
      | failure fl fe =>
        simp only [resultmap] at hres
        cases hres
  · rintro ⟨r0, rule, rfl, hlook, hpe⟩
    exact PegEval.nt N i0 f rule (.success i r0 eo) hlook hpe

/-- Original `peg_eval_choice` (`pegScript.sml:585`): the three choice outcomes,
    with HOL's `f ∘ INL` as `fun y => f (.inl y)`, `f $ INR r` as `f (.inr r)`,
    and `UNCURRY Failure (MAXerr …)` as the pair-destructured `.failure`. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "peg_eval_choice"]
theorem peg_eval_choice {α β γ ε : Type} (G : Peg α β γ ε) (i0 : List (α × Locs))
    (s1 s2 : PegSym α β γ ε) (f : Sum γ γ → γ) :
    ∀ x : PegResult (List (α × Locs)) γ ε,
      PegEval G (i0, .choice s1 s2 f) x ↔
        (∃ sr, PegEval G (i0, s1) sr ∧ isSuccess sr = true ∧
          x = resultmap (fun y => f (.inl y)) sr) ∨
        (∃ i r eo fl fe, PegEval G (i0, s1) (.failure fl fe) ∧
          PegEval G (i0, s2) (.success i r eo) ∧
          x = .success i (f (.inr r)) (optmax maxErr (some (fl, fe)) eo)) ∨
        ∃ fl1 fe1 fl2 fe2, PegEval G (i0, s1) (.failure fl1 fe1) ∧
          PegEval G (i0, s2) (.failure fl2 fe2) ∧
          x = .failure (maxErr (fl1, fe1) (fl2, fe2)).1 (maxErr (fl1, fe1) (fl2, fe2)).2 := by
  intro x
  constructor
  · intro h
    cases h with
    | choiceFail e1 e2 s f fl1 fe1 fl2 fe2 h1 h2 =>
      exact Or.inr (Or.inr ⟨fl1, fe1, fl2, fe2, h1, h2, rfl⟩)
    | choiceSuccess1 e1 e2 s0 f s r eo h1 =>
      exact Or.inl ⟨.success s r eo, h1, rfl, rfl⟩
    | choiceSuccess2 e1 e2 s0 s r eo f fl fe h1 h2 =>
      exact Or.inr (Or.inl ⟨s, r, eo, fl, fe, h1, h2, rfl⟩)
  · intro h
    rcases h with ⟨sr, h1, hsucc, hx⟩ | ⟨i, r, eo, fl, fe, h1, h2, hx⟩ |
      ⟨fl1, fe1, fl2, fe2, h1, h2, hx⟩
    · cases sr with
      | success s r eo =>
        subst hx
        apply PegEval.choiceSuccess1
        exact h1
      | failure fl fe =>
        simp [isSuccess] at hsucc
    · subst hx
      apply PegEval.choiceSuccess2
      · exact h1
      · exact h2
    · subst hx
      apply PegEval.choiceFail
      · exact h1
      · exact h2

/-! `peg0`, `peggt0` and `pegfail` (`pegScript.sml:255-306`): the mutual
zero-, positive- and failing-consumption predicates.  HOL states each rule's
premise as a disjunction of cases; Lean's inductives require constructor
arguments, so every disjunct is a separate constructor (`choice1`/`choice2`,
`seq1`/`seq2`/`seq3`, `not1`/`not2`), which is the same least fixpoint: each
constructor is exactly one HOL disjunct, and no rule is added or dropped. -/
mutual
/-- Original `peg0` (`pegScript.sml:255-306`): the expression consumes no
    input when it succeeds.  HOL declares `peg0`, `peggt0` and `pegfail` in one
    inductive block, ported here as the mutual `Peg0`, `PegGt0` and `PegFail`
    (the block is one HOL declaration, so one manifest row covers all three). -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "peg0"]
inductive Peg0 {α β γ ε : Type} (G : Peg α β γ ε) : PegSym α β γ ε → Prop where
  | empty (c : γ) : Peg0 G (.empty c)
  | rpt (e : PegSym α β γ ε) (f : List γ → γ) : PegFail G e → Peg0 G (.rpt e f)
  | nt (n : Sum β Nat) (f : γ → γ) (rule : PegSym α β γ ε) :
      G.rules.lookup n = some rule → Peg0 G rule → Peg0 G (.nt n f)
  | seq (e1 e2 : PegSym α β γ ε) (f : γ → γ → γ) :
      Peg0 G e1 → Peg0 G e2 → Peg0 G (.seq e1 e2 f)
  | choice1 (e1 e2 : PegSym α β γ ε) (f : Sum γ γ → γ) :
      Peg0 G e1 → Peg0 G (.choice e1 e2 f)
  | choice2 (e1 e2 : PegSym α β γ ε) (f : Sum γ γ → γ) :
      PegFail G e1 → Peg0 G e2 → Peg0 G (.choice e1 e2 f)
  | not (e : PegSym α β γ ε) (c : γ) : PegFail G e → Peg0 G (.not e c)

/-- Original `peggt0` (`pegScript.sml:255-306`), part of the same HOL
    `peg0` inductive block: the expression consumes at least one input symbol
    whenever it succeeds.  The block is one HOL declaration, so the manifest
    row for `peg0` covers this predicate too. -/
inductive PegGt0 {α β γ ε : Type} (G : Peg α β γ ε) : PegSym α β γ ε → Prop where
  | any (f : α × Locs → γ) : PegGt0 G (.any f)
  | tok (t : α → Bool) (f : α × Locs → γ) : PegGt0 G (.tok t f)
  | rpt (e : PegSym α β γ ε) (f : List γ → γ) : PegGt0 G e → PegGt0 G (.rpt e f)
  | nt (n : Sum β Nat) (f : γ → γ) (rule : PegSym α β γ ε) :
      G.rules.lookup n = some rule → PegGt0 G rule → PegGt0 G (.nt n f)
  | seq1 (e1 e2 : PegSym α β γ ε) (f : γ → γ → γ) :
      PegGt0 G e1 → Peg0 G e2 → PegGt0 G (.seq e1 e2 f)
  | seq2 (e1 e2 : PegSym α β γ ε) (f : γ → γ → γ) :
      PegGt0 G e1 → PegGt0 G e2 → PegGt0 G (.seq e1 e2 f)
  | seq3 (e1 e2 : PegSym α β γ ε) (f : γ → γ → γ) :
      Peg0 G e1 → PegGt0 G e2 → PegGt0 G (.seq e1 e2 f)
  | choice1 (e1 e2 : PegSym α β γ ε) (f : Sum γ γ → γ) :
      PegGt0 G e1 → PegGt0 G (.choice e1 e2 f)
  | choice2 (e1 e2 : PegSym α β γ ε) (f : Sum γ γ → γ) :
      PegFail G e1 → PegGt0 G e2 → PegGt0 G (.choice e1 e2 f)

/-- Original `pegfail` (`pegScript.sml:255-306`), part of the same HOL `peg0`
    inductive block: the expression always fails.  The manifest row for `peg0`
    covers this predicate too. -/
inductive PegFail {α β γ ε : Type} (G : Peg α β γ ε) : PegSym α β γ ε → Prop where
  | any (f : α × Locs → γ) : PegFail G (.any f)
  | tok (t : α → Bool) (f : α × Locs → γ) : PegFail G (.tok t f)
  | nt (n : Sum β Nat) (f : γ → γ) (rule : PegSym α β γ ε) :
      G.rules.lookup n = some rule → PegFail G rule → PegFail G (.nt n f)
  | seq1 (e1 e2 : PegSym α β γ ε) (f : γ → γ → γ) :
      PegFail G e1 → PegFail G (.seq e1 e2 f)
  | seq2 (e1 e2 : PegSym α β γ ε) (f : γ → γ → γ) :
      Peg0 G e1 → PegFail G e2 → PegFail G (.seq e1 e2 f)
  | seq3 (e1 e2 : PegSym α β γ ε) (f : γ → γ → γ) :
      PegGt0 G e1 → PegFail G e2 → PegFail G (.seq e1 e2 f)
  | choice (e1 e2 : PegSym α β γ ε) (f : Sum γ γ → γ) :
      PegFail G e1 → PegFail G e2 → PegFail G (.choice e1 e2 f)
  | not1 (e : PegSym α β γ ε) (c : γ) : Peg0 G e → PegFail G (.not e c)
  | not2 (e : PegSym α β γ ε) (c : γ) : PegGt0 G e → PegFail G (.not e c)
  | error (e : ε) : PegFail G (.error e)
end

/-- Original `wfpeg` (`pegScript.sml:379-395`): every reachable expression is
    well formed, with HOL's rule-recursion, `seq`-guarded and `rpt`-non-empty
    conditions. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "wfpeg"]
inductive WfPeg {α β γ ε : Type} (G : Peg α β γ ε) : PegSym α β γ ε → Prop where
  | nt (n : Sum β Nat) (f : γ → γ) (rule : PegSym α β γ ε) :
      G.rules.lookup n = some rule → WfPeg G rule → WfPeg G (.nt n f)
  | empty (c : γ) : WfPeg G (.empty c)
  | any (f : α × Locs → γ) : WfPeg G (.any f)
  | tok (t : α → Bool) (f : α × Locs → γ) : WfPeg G (.tok t f)
  | error (e : ε) : WfPeg G (.error e)
  | not (e : PegSym α β γ ε) (c : γ) : WfPeg G e → WfPeg G (.not e c)
  | seq (e1 e2 : PegSym α β γ ε) (f : γ → γ → γ) :
      WfPeg G e1 → (Peg0 G e1 → WfPeg G e2) → WfPeg G (.seq e1 e2 f)
  | choice (e1 e2 : PegSym α β γ ε) (f : Sum γ γ → γ) :
      WfPeg G e1 → WfPeg G e2 → WfPeg G (.choice e1 e2 f)
  | rpt (e : PegSym α β γ ε) (f : List γ → γ) :
      WfPeg G e → (Peg0 G e → False) → WfPeg G (.rpt e f)

/-- Original `pegf_def` (`pegScript.sml:522`): a sequence whose second element
    is the trivial `empty` expression, so the callback sees only the first
    value.  HOL's `ARB` for the discarded value is the reviewed `holArb`. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "pegf_def"
  (total_function_inhabitants := [γ])]
noncomputable def pegf {α β γ ε : Type} [Nonempty γ] (sym : PegSym α β γ ε) (f : γ → γ) :
    PegSym α β γ ε :=
  .seq sym (.empty (holArb γ)) (fun l1 _ => f l1)

/-- Original `ignoreL_def` (`pegScript.sml:525`): sequence keeping the right
    value (HOL's infix `~>`). -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "ignoreL_def"]
def ignoreL {α β γ ε : Type} (s1 s2 : PegSym α β γ ε) : PegSym α β γ ε :=
  .seq s1 s2 (fun _ b => b)

/-- Original `ignoreR_def` (`pegScript.sml:531`): sequence keeping the left
    value (HOL's infix `<~`). -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "ignoreR_def"]
def ignoreR {α β γ ε : Type} (s1 s2 : PegSym α β γ ε) : PegSym α β γ ε :=
  .seq s1 s2 (fun a _ => a)

/-- Original `choicel_def` (`pegScript.sml:537`): an ordered choice over a list,
    with the empty list failing through `not (empty ARB)`; HOL's `ARB` values are
    the reviewed `holArb`, and `sum_CASE s I I` is `Sum.casesOn s id id`. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "choicel_def"
  (total_function_inhabitants := [γ])]
noncomputable def choicel {α β γ ε : Type} [Nonempty γ] :
    List (PegSym α β γ ε) → PegSym α β γ ε
  | [] => .not (.empty (holArb γ)) (holArb γ)
  | h :: t => .choice h (choicel t) (fun s => Sum.casesOn s id id)

/-- Original `checkAhead_def` (`pegScript.sml:542`): a zero-width look-ahead
    check followed by the expression, written with HOL's `~>` as `ignoreL` and
    its `ARB` values as the reviewed `holArb`. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "checkAhead_def"
  (total_function_inhabitants := [γ])]
noncomputable def checkAhead {α β γ ε : Type} [Nonempty γ] (P : α → Bool)
    (s : PegSym α β γ ε) : PegSym α β γ ε :=
  ignoreL (.not (.not (.tok P (holArb (α × Locs → γ))) (holArb γ)) (holArb γ)) s

/-! The `choicel`/`rpt` evaluation laws (`pegScript.sml:603-632`).  HOL's
    `case … of Success … => … | Failure … => …` is the Lean `match`, and the
    two `ARB` values inside `choicel []` are the reviewed `holArb γ`. -/

/-- Original `peg_eval_choicel_NIL[simp]` (`pegScript.sml:603`).  The `[Nonempty
    γ]` instance is inherited from `choicel`, whose empty list is `not (empty
    (ARB)) (ARB)`. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "peg_eval_choicel_NIL"
  (total_function_inhabitants := [γ])]
theorem peg_eval_choicel_NIL {α β γ ε : Type} [Nonempty γ] (G : Peg α β γ ε)
    (i0 : List (α × Locs)) (x : PegResult (List (α × Locs)) γ ε) :
    PegEval G (i0, choicel ([] : List (PegSym α β γ ε))) x ↔
      x = .failure (sloc i0) G.notFail := by
  constructor
  · intro h
    cases h
    · simp_all [peg_eval_empty, isFailure]
    · rfl
  · intro hx
    subst hx
    apply PegEval.notFailure
    · exact PegEval.empty i0 (holArb γ)
    · rfl

/-- Original `peg_eval_choicel_CONS` (`pegScript.sml:609`).  The `[Nonempty γ]`
    instance is inherited from `choicel`. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "peg_eval_choicel_CONS"
  (total_function_inhabitants := [γ])]
theorem peg_eval_choicel_CONS {α β γ ε : Type} [Nonempty γ] (G : Peg α β γ ε)
    (i0 : List (α × Locs)) (h : PegSym α β γ ε) (t : List (PegSym α β γ ε)) :
    ∀ x : PegResult (List (α × Locs)) γ ε,
      PegEval G (i0, choicel (h :: t)) x ↔
        ∃ y, PegEval G (i0, h) y ∧
          (match y with
            | .success i r eo => x = .success i r eo
            | .failure fl1 fe1 =>
                ∃ z, PegEval G (i0, choicel t) z ∧
                  (match z with
                    | .success i r eo =>
                        x = .success i r (optmax maxErr (some (fl1, fe1)) eo)
                    | .failure fl2 fe2 =>
                        x = .failure (maxErr (fl1, fe1) (fl2, fe2)).1
                          (maxErr (fl1, fe1) (fl2, fe2)).2)) := by
  intro x
  constructor
  · intro hx
    cases hx with
    | choiceFail e1 e2 s f fl1 fe1 fl2 fe2 h1 h2 =>
      exact ⟨.failure fl1 fe1, h1, .failure fl2 fe2, h2, rfl⟩
    | choiceSuccess1 e1 e2 s0 f s r eo h1 =>
      exact ⟨.success s r eo, h1, rfl⟩
    | choiceSuccess2 e1 e2 s0 s r eo f fl fe h1 h2 =>
      exact ⟨.failure fl fe, h1, .success s r eo, h2, rfl⟩
  · rintro ⟨y, hy, hxy⟩
    cases y with
    | success s r eo =>
      subst hxy
      apply PegEval.choiceSuccess1
      exact hy
    | failure fl1 fe1 =>
      obtain ⟨z, hz, hxz⟩ := hxy
      cases z with
      | success s r eo =>
        subst hxz
        apply PegEval.choiceSuccess2
        · exact hy
        · exact hz
      | failure fl2 fe2 =>
        subst hxz
        apply PegEval.choiceFail
        · exact hy
        · exact hz

/-- Original `peg_eval_rpt[allow_rebind]` (`pegScript.sml:628`). -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "peg_eval_rpt"]
theorem peg_eval_rpt {α β γ ε : Type} (G : Peg α β γ ε) (i0 : List (α × Locs))
    (s : PegSym α β γ ε) (f : List γ → γ) (x : PegResult (List (α × Locs)) γ ε) :
    PegEval G (i0, .rpt s f) x ↔
      ∃ i l err, PegEvalList G (i0, s) (i, l, err) ∧
        x = .success i (f l) (some err) := by
  constructor
  · intro h
    cases h with
    | rpt e f s s1 list err hpe => exact ⟨s1, list, err, hpe, rfl⟩
  · rintro ⟨i, l, err, hpe, rfl⟩
    apply PegEval.rpt
    exact hpe

/-- Original `peg_eval_list` (`pegScript.sml:634`): the repetition-list relation
    inverted into its two cases.  Untagged: HOL has both an inductive and a
    theorem named `peg_eval_list`, so the manifest row for `(pegScript.sml,
    peg_eval_list)` already belongs to the inductive ported above; the theorem
    is kept here as a proof helper for the determinism and totality laws. -/
theorem peg_eval_list_iff {α β γ ε : Type} (G : Peg α β γ ε) (i0 : List (α × Locs))
    (e : PegSym α β γ ε) (i : List (α × Locs)) (r : List γ) (err : Locs × ε) :
    PegEvalList G (i0, e) (i, r, err) ↔
      (∃ fl fe, PegEval G (i0, e) (.failure fl fe) ∧ i = i0 ∧ r = [] ∧ err = (fl, fe)) ∨
        (∃ i1 rh rt eo0, PegEval G (i0, e) (.success i1 rh eo0) ∧
          PegEvalList G (i1, e) (i, rt, err) ∧ r = rh :: rt) := by
  constructor
  · intro h
    cases h with
    | listNil e s fl fe hpe => exact Or.inl ⟨fl, fe, hpe, rfl, rfl, rfl⟩
    | listCons e eo0 eo s0 s1 s2 c cs hpe hpel =>
      exact Or.inr ⟨s1, c, cs, eo0, hpe, hpel, rfl⟩
  · intro h
    rcases h with ⟨fl, fe, hpe, rfl, rfl, rfl⟩ | ⟨i1, rh, rt, eo0, hpe, hpel, rfl⟩
    · apply PegEvalList.listNil
      exact hpe
    · apply PegEvalList.listCons
      · exact hpe
      · exact hpel

/-! The `peg0`/`pegfail` inversion laws (`pegScript.sml:302,649-689`).  HOL's
    boolean equalities `… = F`/`… = T` are Lean's negation and the bare
    proposition, and `choicel`/`pegf` carry the reviewed `holArb γ`. -/

/-- Original `pegfail_empty[simp]` (`pegScript.sml:649`): HOL's `= F`. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "pegfail_empty"]
theorem pegfail_empty {α β γ ε : Type} (G : Peg α β γ ε) (r : γ) :
    ¬ PegFail G (.empty r) := by
  intro h
  cases h

/-- Original `peg0_empty[simp]` (`pegScript.sml:653`): HOL's `= T`. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "peg0_empty"]
theorem peg0_empty {α β γ ε : Type} (G : Peg α β γ ε) (r : γ) : Peg0 G (.empty r) := by
  apply Peg0.empty

/-- Original `peg0_not[simp]` (`pegScript.sml:657`). -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "peg0_not"]
theorem peg0_not {α β γ ε : Type} (G : Peg α β γ ε) (s : PegSym α β γ ε) (r : γ) :
    Peg0 G (.not s r) ↔ PegFail G s := by
  constructor
  · intro h
    cases h with
    | not e c hf => exact hf
  · intro hf
    apply Peg0.not
    exact hf

/-- Original `peg0_choice[simp]` (`pegScript.sml:661`). -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "peg0_choice"]
theorem peg0_choice {α β γ ε : Type} (G : Peg α β γ ε) (s1 s2 : PegSym α β γ ε)
    (f : Sum γ γ → γ) :
    Peg0 G (.choice s1 s2 f) ↔ Peg0 G s1 ∨ PegFail G s1 ∧ Peg0 G s2 := by
  constructor
  · intro h
    cases h with
    | choice1 e1 e2 f h1 => exact Or.inl h1
    | choice2 e1 e2 f h1 h2 => exact Or.inr ⟨h1, h2⟩
  · intro h
    rcases h with h1 | ⟨h1, h2⟩
    · apply Peg0.choice1
      exact h1
    · apply Peg0.choice2
      · exact h1
      · exact h2

/-- Original `peg0_choicel[simp]` (`pegScript.sml:666`): both halves, with HOL's
    `= F` as negation.  The `[Nonempty γ]` instance is inherited from
    `choicel`. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "peg0_choicel"
  (total_function_inhabitants := [γ])]
theorem peg0_choicel {α β γ ε : Type} [Nonempty γ] (G : Peg α β γ ε)
    (h : PegSym α β γ ε) (t : List (PegSym α β γ ε)) :
    ¬ Peg0 G (choicel ([] : List (PegSym α β γ ε))) ∧
      (Peg0 G (choicel (h :: t)) ↔ Peg0 G h ∨ PegFail G h ∧ Peg0 G (choicel t)) := by
  constructor
  · intro hp
    cases hp with
    | not e c hf => cases hf
  · constructor
    · intro hp
      cases hp with
      | choice1 e1 e2 f h1 => exact Or.inl h1
      | choice2 e1 e2 f h1 h2 => exact Or.inr ⟨h1, h2⟩
    · intro hp
      rcases hp with h1 | ⟨h1, h2⟩
      · apply Peg0.choice1
        exact h1
      · apply Peg0.choice2
        · exact h1
        · exact h2

/-- Original `peg0_seq[simp]` (`pegScript.sml:673`). -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "peg0_seq"]
theorem peg0_seq {α β γ ε : Type} (G : Peg α β γ ε) (s1 s2 : PegSym α β γ ε)
    (f : γ → γ → γ) : Peg0 G (.seq s1 s2 f) ↔ Peg0 G s1 ∧ Peg0 G s2 := by
  constructor
  · intro h
    cases h with
    | seq e1 e2 f h1 h2 => exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    apply Peg0.seq
    · exact h1
    · exact h2

/-- Original `peg0_tok[simp]` (`pegScript.sml:677`): HOL's `= F`. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "peg0_tok"]
theorem peg0_tok {α β γ ε : Type} (G : Peg α β γ ε) (P : α → Bool)
    (f : α × Locs → γ) : ¬ Peg0 G (.tok P f) := by
  intro h
  cases h

/-- Original `peg0_pegf[simp]` (`pegScript.sml:681`): `pegf s f` is the `seq`
    whose second element is `empty (ARB)`, so it consumes nothing exactly when
    `s` does.  The `[Nonempty γ]` instance is inherited from `pegf`. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "peg0_pegf"
  (total_function_inhabitants := [γ])]
theorem peg0_pegf {α β γ ε : Type} [Nonempty γ] (G : Peg α β γ ε)
    (s : PegSym α β γ ε) (f : γ → γ) : Peg0 G (pegf s f) ↔ Peg0 G s := by
  constructor
  · intro h
    rw [pegf] at h
    cases h with
    | seq e1 e2 f h1 h2 => exact h1
  · intro h
    rw [pegf]
    apply Peg0.seq
    · exact h
    · apply Peg0.empty

/-- Original `peg0_error[simp]` (`pegScript.sml:302`). -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "peg0_error"]
theorem peg0_error {α β γ ε : Type} (G : Peg α β γ ε) (e : ε) : ¬ Peg0 G (.error e) := by
  intro h
  cases h

/-- Original `peg_eval_NT` (`pegCompleteScript.sml:727`): a nonterminal call
    reads its rule out of the grammar and maps the result.  HOL's
    `N ∈ FDOM G.rules ∧ peg_eval G (i0, G.rules ' N) r0` is the reviewed
    lookup form. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "peg_eval_NT"]
theorem peg_eval_NT {α β γ ε : Type} (G : Peg α β γ ε) (i0 : List (α × Locs))
    (N : Sum β Nat) (f : γ → γ) (r : PegResult (List (α × Locs)) γ ε) :
    PegEval G (i0, .nt N f) r ↔
      ∃ r0, r = resultmap f r0 ∧ ∃ rule, G.rules.lookup N = some rule ∧
        PegEval G (i0, rule) r0 := by
  constructor
  · intro h
    cases h with
    | nt n s f' rule res hlook hpe => exact ⟨res, rfl, rule, hlook, hpe⟩
  · rintro ⟨r0, rfl, rule, hlook, hpe⟩
    exact PegEval.nt N i0 f rule r0 hlook hpe

/-- Original `peg_eval_seqempty` (`pegCompleteScript.sml:718`): sequencing with
    the empty expression keeps `e1`'s failure or applies `f` to `e1`'s value and
    `[]`. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "peg_eval_seqempty"]
theorem peg_eval_seqempty {α β δ ε : Type} (G : Peg α β (List δ) ε) (i0 : List (α × Locs))
    (e1 : PegSym α β (List δ) ε) (f : List δ → List δ → List δ)
    (r : PegResult (List (α × Locs)) (List δ) ε) :
    PegEval G (i0, .seq e1 (.empty []) f) r ↔
      ∃ r0, PegEval G (i0, e1) r0 ∧
        ((∃ fl fe, r0 = .failure fl fe ∧ r = r0) ∨
          ∃ i r00 eo, r0 = .success i r00 eo ∧ r = .success i (f r00 []) none) := by
  constructor
  · intro h
    cases h with
    | seqFail1 e1' e2' s0 g fl fe h1 =>
      exact ⟨.failure fl fe, h1, Or.inl ⟨fl, fe, rfl, rfl⟩⟩
    | seqFail2 e1' e2' g s0 eo s1 c1 fl fe h1 h2 =>
      rw [peg_eval_empty] at h2
      cases h2
    | seqSuccess e1' e2' s0 s1 s2 c1 c2 g eo1 eo2 h1 h2 =>
      rw [peg_eval_empty] at h2
      cases h2
      exact ⟨.success s1 c1 eo1, h1, Or.inr ⟨s1, c1, eo1, rfl, rfl⟩⟩
  · rintro ⟨r0, h0, (⟨fl, fe, rfl, rfl⟩ | ⟨i, r00, eo, rfl, rfl⟩)⟩
    · exact PegEval.seqFail1 _ _ i0 _ fl fe h0
    · exact PegEval.seqSuccess _ _ i0 i i r00 [] f eo none h0 (PegEval.empty i [])

end Flapjack.Misc.Peg
