import Flapjack.Misc.ProofTactics.Cases

/-! Tests for the case tactics of `Flapjack/Misc/ProofTactics/Cases.lean`:
`close_cases`, `close_cases?` and `case_eqs`. Each test is a small proof that
must elaborate, or a `#guard_msgs` check of an error message. -/

namespace Flapjack.Test.ProofTactics

/-! ## `close_cases` -/

/-- The closer closes every case. -/
example (xs : List Nat) : xs ++ [] = xs := by
  cases xs
  close_cases => simp

/-- The docstring example: the named case is left for the text that follows. -/
theorem length_double (xs : List Nat) : (xs ++ xs).length = 2 * xs.length := by
  induction xs
  close_cases leaving cons => rfl
  case cons head tail ih =>
    simp only [List.length_append, List.length_cons]
    omega

inductive Color where
  | red | green | blue | black

def Color.next : Color → Color
  | .red => .green
  | .green => .blue
  | .blue => .red
  | .black => .black

/-- A left case is not touched by the closer, even one the closer would
close, and left cases keep their original order. -/
example (c : Color) : c.next.next.next = c := by
  cases c
  close_cases leaving green black => rfl
  case green => rfl
  case black => rfl

/-- A closer of several tactics, and goals other than induction cases. -/
example (a b : Nat) (h : a = b) : a + 0 = b ∧ b = a := by
  refine ⟨?forward, ?backward⟩
  close_cases =>
    subst h
    simp

/-- A failing closer changes nothing in the case it could not close. -/
example (c : Color) : c.next.next.next = c := by
  cases c
  close_cases leaving black =>
    show Color.next _ = _
    rfl
  case black =>
    show Color.black.next.next.next = Color.black
    rfl

-- The error names every case that stays open and shows why.
/--
error: close_cases: 2 of 4 goals stay open. Name them after `leaving` or strengthen the closer.

case `green`:
  not routine
  case green
  h : Color.green ≠ Color.red
  ⊢ Color.green.next = Color.green

case `blue`:
  not routine
  case blue
  h : Color.blue ≠ Color.red
  ⊢ Color.blue.next = Color.blue
-/
#guard_msgs in
example (c : Color) (h : c ≠ .red) : c.next = c := by
  cases c
  close_cases leaving red =>
    first
    | rfl
    | fail "not routine"
  case red => exact absurd rfl h

-- A closer that makes progress without closing the goal is a failure, and
-- the goals it left are shown.
/--
error: close_cases: 1 of 2 goals stay open. Name them after `leaving` or strengthen the closer.

case `cons`:
  the closer left
    case cons.right
    head✝ : Nat
    tail✝ : List Nat
    ⊢ (head✝ :: tail✝).length = (head✝ :: tail✝).length + 0
-/
#guard_msgs in
example (xs : List Nat) : True ∧ xs.length = xs.length + 0 := by
  cases xs
  close_cases leaving nil =>
    constructor
    trivial
  case nil => exact ⟨trivial, rfl⟩

-- A name after `leaving` must select an open case.
/--
error: close_cases: there is no open case `purple` to leave
-/
#guard_msgs in
example (c : Color) : c.next.next.next = c := by
  cases c
  close_cases leaving purple => rfl

-- `close_cases?` keeps what the closer cannot close and suggests the call
-- that records it.
/--
info: Try this:
  [apply] close_cases leaving cons => rfl
-/
#guard_msgs in
example (xs : List Nat) : (xs ++ xs).length = 2 * xs.length := by
  induction xs
  close_cases? => rfl
  case cons head tail ih =>
    simp only [List.length_append, List.length_cons]
    omega

-- When nothing stays open the suggestion has no `leaving`.
/--
info: Try this:
  [apply] close_cases => rfl
-/
#guard_msgs in
example (c : Color) : c.next.next.next = c := by
  cases c
  close_cases? => rfl

/-! ## `case_eqs` -/

/-- The docstring example. -/
example (f : Nat → Option Nat) (x y : Nat)
    (h : (match f x with | some v => some (v, x) | none => none) = some (y, 3)) :
    f x = some y := by
  case_eqs at h
  assumption

/-- Nested matches and an `if`; the error branches are closed and the result
variables are substituted. -/
example (f g : Nat → Option Nat) (x : Nat) (result : Option Nat) (state : Nat)
    (h : (match f x with
          | none => (none, x)
          | some v =>
            match g v with
            | none => (none, x)
            | some w => if w = 0 then (none, x) else (some w, x + 1)) = (result, state)) :
    result = none ∨ state = x + 1 := by
  case_eqs at h
  close_cases => simp

/-- Conjunctions and existentials in the hypothesis are destructed; the
variable equation is substituted and the rest keeps the name `h`. -/
example (p : Nat → Prop) (a b : Nat) (h : ∃ c, a = c ∧ p c ∧ b = c) : p b := by
  case_eqs at h
  exact h

/-- A hypothesis that equates different constructors closes the goal. -/
example (x : Nat) (h : (if x = 0 then some x else none) = none) : x ≠ 0 := by
  case_eqs at h
  assumption

/-- Only the main goal is analysed. -/
example (o : Option Nat) (h : (match o with | some v => v | none => 0) = 5) :
    (o = some 5 ∨ o = none) ∧ True := by
  constructor
  case_eqs at h
  case h_1 => exact Or.inl rfl
  case right => trivial

/-- Nothing to do is not an error. -/
example (a b : Nat) (f : Nat → Nat) (h : f a = f b) : f b = f a := by
  case_eqs at h
  exact h.symm

-- An unknown hypothesis is an error at its name.
/--
error: case_eqs: there is no hypothesis `missing` in the main goal
-/
#guard_msgs in
example (a : Nat) (h : a = 1) : a = 1 := by
  case_eqs at missing

/-! ## `case_eqs` follows `Option` binds -/

/-- Three nested binds, unfolded to matches as conversions do. Each split
leaves a continuation `(fun v => …) v`; `case_eqs` reduces it and splits the
next bind without help. -/
example (f g k : Nat → Option Nat) (x y : Nat)
    (h : (do
      let a ← f x
      let b ← g a
      let c ← k b
      pure (a + b + c)) = some y) :
    ∃ a b c, f x = some a ∧ g a = some b ∧ k b = some c ∧ y = a + b + c := by
  simp only [bind, Option.bind] at h
  case_eqs at h
  exact ⟨_, _, _, by assumption, by assumption, by assumption, rfl⟩

/-- A `match` behind a bind is found after the continuation is reduced. -/
example (f : Nat → Option (Nat × Bool)) (x y : Nat)
    (h : (do
      let pair ← f x
      match pair with
      | (n, true) => pure (n + 1)
      | (_, false) => none) = some y) :
    ∃ n, f x = some (n, true) ∧ y = n + 1 := by
  simp only [bind, Option.bind] at h
  case_eqs at h
  exact ⟨_, by assumption, rfl⟩

/-- `pure` and a bind on `some` or `none` are computed without unfolding the
bind first. -/
example (g : Nat → Option Nat) (x y : Nat)
    (h : (do
      let a ← pure (x + 1)
      let b ← if a = 0 then none else some a
      g b) = some y) :
    g (x + 1) = some y := by
  case_eqs at h
  exact h

/-- A bind on a term that is not `some` or `none` is not unfolded, and a
hypothesis that cannot be reduced is left as it is. -/
example (f g : Nat → Option Nat) (x y : Nat) (h : (f x >>= g) = some y) :
    (f x >>= g) = some y := by
  case_eqs at h
  exact h

/-- Other definitions stay folded: `twice` is not unfolded although unfolding
it would show a `match`. -/
def twice (o : Option Nat) : Option Nat :=
  match o with
  | some v => some (2 * v)
  | none => none

example (o : Option Nat) (y : Nat) (h : twice o = some y) : twice o = some y := by
  case_eqs at h
  exact h

/-! ## `case_eqs` checks each branch against its context -/

-- A hypothesis outside `h` closes the branch it contradicts: here `hne` closes
-- the `none` branch, as `res ≠ some .error` does in a simulation proof.
example (f : Nat → Option Nat) (x : Nat) (r : Option Nat)
    (h : (match f x with | some v => some (v + 1) | none => none) = r) (hne : r ≠ none) :
    ∃ v, f x = some v := by
  case_eqs at h
  exact ⟨_, ‹_›⟩

-- A discriminant equation between constructor applications is taken apart, so
-- the pattern variables `a` and `b` are replaced by `x` and `y`.
example (p : Nat → Nat → Prop) (x y : Nat)
    (h : match (x, y) with | (a, b) => p a b) : p x y := by
  case_eqs at h
  exact h

-- Two equations about the same term are combined: `f x = some v` from `h₁`
-- and `f x = some w` from `h₂` identify `v` and `w`, and `f x = none` from
-- one of them closes the branch.
example (f : Nat → Option Nat) (x a b : Nat)
    (h₁ : (match f x with | some v => some v | none => some 0) = some a)
    (h₂ : (match f x with | some w => some w | none => none) = some b) : a = b := by
  case_eqs at h₁ h₂
  rfl

-- `case_eqs at ⊢` splits the conclusion. The branch that disagrees with the
-- hypothesis `hf` is closed.
example (f : Nat → Option Nat) (x v : Nat) (hf : f x = some v) :
    (match f x with | some w => w | none => 0) = v := by
  case_eqs at ⊢
  rfl

-- A second run is followed in step with the first one: after `h`, only the
-- branch of the conclusion with the same choices stays open.
example (f g : Nat → Option Nat) (x y : Nat) (hg : ∀ v, g v = some v)
    (h : (match f x with | some v => (if v = 0 then none else some v) | none => none) = some y) :
    (match f x with | some v => (if v = 0 then none else g v) | none => none) = some y := by
  case_eqs at h ⊢
  exact hg _

-- The catch-all branch of a `match` in the conclusion is closed when an
-- equation of the context gives the scrutinee one of the earlier patterns.
example (f : Nat → Option (Nat × Nat)) (x a : Nat) (hf : f x = some (a, 0)) :
    (match f x with | some (v, 0) => v | _ => 7) = a := by
  case_eqs at ⊢
  rfl

-- The catch-all branch of a `match` on two scrutinees is closed in the same way.
example (f g : Nat → Option Nat) (x a b : Nat) (hf : f x = some a) (hg : g x = some b) :
    (match f x, g x with | some v, some w => v + w | _, _ => 0) = a + b := by
  case_eqs at ⊢
  rfl

-- Two equations are combined also when the second one cannot be dropped
-- because `hp` depends on it. (This looped before.)
set_option maxHeartbeats 2000 in
example (f : Nat → Option Nat) (x a b : Nat) (P : f x = some b → Prop)
    (h : f x = some a) (hb : f x = some b) (hp : P hb) : P hb ∧ a = b := by
  case_eqs at h
  exact ⟨hp, rfl⟩

-- The same when something depends on the first equation.
example (f : Nat → Option Nat) (x a b : Nat) (P : f x = some a → Prop)
    (h : f x = some a) (_hp : P h) (hb : f x = some b) : a = b := by
  case_eqs at hb
  rfl

-- Three equations about one term are all combined.
example (f : Nat → Option Nat) (x a b c : Nat)
    (_h₁ : f x = some a) (_h₂ : f x = some b) (_h₃ : f x = some c) (h : True ∧ True) :
    a = b ∧ b = c := by
  case_eqs at h
  exact ⟨rfl, rfl⟩

-- A hypothesis with an accessible name is used but not removed: `hr` is
-- still there, although it repeats `hq`.
example (f : Nat → Option Nat) (x a b : Nat) (_hq : f x = some a) (hr : f x = some b)
    (h : True ∧ True) : f x = some a := by
  case_eqs at h
  exact hr

-- What is left of a combined pair is kept and can clash again: `h₁` and `h₂`
-- (named, so it stays) give `g y = some 1`, which contradicts `h₃`.
example (f : Nat → Option (Option Nat)) (g : Nat → Option Nat) (x y : Nat)
    (_h₁ : f x = some (g y)) (_h₂ : f x = some (some 1)) (_h₃ : g y = none)
    (h : True ∧ True) : False := by
  case_eqs at h

-- The same with the first two equations swapped: what is left is
-- `some 1 = g y`, which is turned around before it is kept.
example (f : Nat → Option (Option Nat)) (g : Nat → Option Nat) (x y : Nat)
    (_h₂ : f x = some (some 1)) (_h₁ : f x = some (g y)) (_h₃ : g y = none)
    (h : True ∧ True) : False := by
  case_eqs at h

-- Without a clash the turned equation stays as an anonymous hypothesis.
example (f : Nat → Option (Option Nat)) (g : Nat → Option Nat) (x y : Nat)
    (_h₂ : f x = some (some 1)) (_h₁ : f x = some (g y)) (h : True ∧ True) :
    g y = some 1 := by
  case_eqs at h
  assumption

/-- error: case_eqs: name a hypothesis or `⊢` after `at` -/
#guard_msgs in
example : True := by
  case_eqs at
  trivial

/-! ## `case_eqs` on literals -/

/-- Equal large `Nat` literals are dropped, not peeled one successor at a time. -/
example (x y : Nat) (h : (x + 1, 100000) = (y + 1, 100000)) : x = y := by
  case_eqs at h
  rfl

/-- Unequal large `Nat` literals close the branch. -/
example (x y : Nat) (h : (x, 100000) = (y, 100001)) : False := by
  case_eqs at h

/-- Equal `Nat` offsets are cancelled at once. -/
example (n m : Nat) (h : n + 5000 = m + 5000) : n = m := by
  case_eqs at h
  rfl

/-- Different `Nat` offsets leave the difference. -/
example (n m : Nat) (h : n + 5000 = m + 5003) : n = m + 3 := by
  case_eqs at h
  rfl

/-- An offset that exceeds a literal closes the branch. -/
example (n : Nat) (h : n + 5000 = 4999) : False := by
  case_eqs at h

/-- Unequal `Char` literals close the branch. -/
example (x y : Nat) (h : (x, 'a') = (y, 'b')) : False := by
  case_eqs at h

/-- Unequal `String` literals close the branch. -/
example (x y : Nat) (h : (x, "ab") = (y, "ac")) : False := by
  case_eqs at h

/-- Unequal `BitVec` literals close the branch. -/
example (x y : Nat) (h : (x, 5#64) = (y, 6#64)) : False := by
  case_eqs at h

/-- Equal `String` and `BitVec` literals are dropped. -/
example (x y : Nat) (h : (x, "ab", 5#64) = (y, "ab", 5#64)) : x = y := by
  case_eqs at h
  rfl

/-- A trivial equation `t = t` does not stay in the context. -/
example (f : Nat → Nat) (a x y : Nat) (h : (x, f a) = (y, f a)) : x = y := by
  case_eqs at h
  fail_if_success exact h
  rfl

/-! ## Resource limits and reserved words -/

/-- `leaving` is not a reserved word. -/
def leaving : Nat := 3

syntax "deep_closer" : tactic

macro_rules
  | `(tactic| deep_closer) => `(tactic| (deep_closer))

-- Running out of recursion depth in the closer is not caught by `first`: the
-- fallback does not run, and the error names the case.
/--
error: close_cases: the closer ran out of resources on case `left`.
Name that case after `leaving` and prove it separately.
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
set_option maxRecDepth 100 in
example : True ∧ True := by
  constructor
  first
  | close_cases => deep_closer
  | trivial

-- The same holds for the heartbeat limit.
/--
error: close_cases: the closer ran out of resources on case `left`.
Name that case after `leaving` and prove it separately.
(deterministic) timeout at `whnf`, maximum number of heartbeats (50) has been reached
-/
#guard_msgs (substring := true) in
set_option maxHeartbeats 50 in
example : True ∧ True := by
  constructor
  first
  | close_cases => exact (by decide : (List.range 3000).length = 3000) ▸ trivial
  | trivial

-- A closer that logs an error does not count as closing the case, so
-- `close_cases?` lists that case.
/--
info: Try this:
  [apply] close_cases leaving right =>
    first
    | trivial
    | exact (by · skip)
-/
#guard_msgs in
example (p : Prop) (hp : p ∨ p) : True ∧ p := by
  constructor
  close_cases? => first | trivial | exact (by · skip)
  case right => exact hp.elim id id

end Flapjack.Test.ProofTactics
