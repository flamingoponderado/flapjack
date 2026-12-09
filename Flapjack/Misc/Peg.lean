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

end Flapjack.Misc.Peg
