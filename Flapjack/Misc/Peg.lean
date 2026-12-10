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

end Flapjack.Misc.Peg
