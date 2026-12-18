module

public import Flapjack.HolRef
public import Flapjack.HolArb

@[expose] public section

/-!
# HOL `location` source positions

Counterpart of the pinned `HOL/examples/formal-languages/context-free/locationScript.sml`
carriers used by CakeML's abstract syntax (`ast$dec` and `ast$exp` store `locs`):
the position carrier `locn`, the span carrier `locs`, and the constants
`default_loc`, `start_locs` and `unknown_loc`.
-/

namespace Flapjack.Misc.Location

/-- Complete original `locn = UNKNOWNpt | EOFpt | POSN num num`; constructor order
and payloads retained. -/
@[hol "HOL/examples/formal-languages/context-free/locationScript.sml" "locn"]
inductive Locn where
  | unknownPt
  | eofPt
  | posn : Nat → Nat → Locn
  deriving DecidableEq, Repr

/-- Complete original `locs = Locs locn locn`. -/
@[hol "HOL/examples/formal-languages/context-free/locationScript.sml" "locs"]
inductive Locs where
  | locs : Locn → Locn → Locs
  deriving DecidableEq, Repr

/-- Exact HOL `default_loc_def`: `default_loc = POSN 0 0`. -/
@[hol "HOL/examples/formal-languages/context-free/locationScript.sml" "default_loc_def"]
def defaultLoc : Locn := .posn 0 0

/-- Exact HOL `start_locs_def`: `start_locs = Locs default_loc default_loc`. -/
@[hol "HOL/examples/formal-languages/context-free/locationScript.sml" "start_locs_def"]
def startLocs : Locs := .locs defaultLoc defaultLoc

/-- Exact HOL `unknown_loc_def`: `unknown_loc = Locs UNKNOWNpt UNKNOWNpt`
(HOL's local overload `unknown_locn` is `UNKNOWNpt`). -/
@[hol "HOL/examples/formal-languages/context-free/locationScript.sml" "unknown_loc_def"]
def unknownLoc : Locs := .locs .unknownPt .unknownPt

/-- Original `locnrow` (`locationScript.sml:7`): the row of a `POSN`, and HOL's
    unspecified `ARB` on the other constructors, rendered by `holArb`. -/
@[hol "HOL/examples/formal-languages/context-free/locationScript.sml" "locnrow_def"]
noncomputable def locnRow : Locn → Nat
  | .posn r _ => r
  | _ => holArb Nat

/-- Original `locncol` (`locationScript.sml:15`): the column of a `POSN`, and
    HOL's unspecified `ARB` on the other constructors, rendered by `holArb`. -/
@[hol "HOL/examples/formal-languages/context-free/locationScript.sml" "locncol_def"]
noncomputable def locnCol : Locn → Nat
  | .posn _ c => c
  | _ => holArb Nat

/-- Original `locnle_def` (`locationScript.sml:40`): `UNKNOWNpt` is minimal,
    `EOFpt` maximal, and positions compare row-major.  The `row`/`col`
    accessors are only reached when both arguments are `POSN`, so their
    unspecified `ARB` values never affect the relation. -/
@[hol "HOL/examples/formal-languages/context-free/locationScript.sml" "locnle_def"]
noncomputable def locnLe (l1 l2 : Locn) : Prop :=
  l1 = l2 ∨ l1 = .unknownPt ∨ l2 = .eofPt ∨
    (l2 ≠ .unknownPt ∧ l1 ≠ .eofPt ∧
      (locnRow l1 < locnRow l2 ∨ locnRow l1 = locnRow l2 ∧ locnCol l1 < locnCol l2))

/-- Original `locsle_def` (`locationScript.sml:94`): spans compare by their
    start positions only. -/
@[hol "HOL/examples/formal-languages/context-free/locationScript.sml" "locsle_def"]
def locsLe (a b : Locs) : Prop :=
  match a, b with
  | .locs l1 _, .locs l2 _ => locnLe l1 l2

/-- Original `locnle_REFL` (`locationScript.sml:48`). -/
@[hol "HOL/examples/formal-languages/context-free/locationScript.sml" "locnle_REFL"]
theorem locnLe_refl (l : Locn) : locnLe l l := by
  cases l with
  | unknownPt => simp [locnLe]
  | eofPt => simp [locnLe]
  | posn r c => simp [locnLe]

/-- Original `locnle_total` (`locationScript.sml:53`): the position order is
    total, with `UNKNOWNpt` below and `EOFpt` above every other position. -/
@[hol "HOL/examples/formal-languages/context-free/locationScript.sml" "locnle_total"]
theorem locnLe_total (l1 l2 : Locn) : locnLe l1 l2 ∨ locnLe l2 l1 := by
  cases l1 with
  | unknownPt => exact Or.inl (by simp [locnLe])
  | eofPt =>
    cases l2 with
    | unknownPt => exact Or.inr (by simp [locnLe])
    | eofPt => exact Or.inl (by simp [locnLe])
    | posn r c => exact Or.inr (by simp [locnLe])
  | posn r1 c1 =>
    cases l2 with
    | unknownPt => exact Or.inr (by simp [locnLe])
    | eofPt => exact Or.inl (by simp [locnLe])
    | posn r2 c2 =>
      simp only [locnLe, locnRow, locnCol]
      simp
      omega

/-- Original `locnle_ANTISYM` (`locationScript.sml:61`). -/
@[hol "HOL/examples/formal-languages/context-free/locationScript.sml" "locnle_ANTISYM"]
theorem locnLe_antisym (l1 l2 : Locn) (h : locnLe l1 l2 ∧ locnLe l2 l1) : l1 = l2 := by
  obtain ⟨h1, h2⟩ := h
  cases l1 with
  | unknownPt =>
    cases l2 with
    | unknownPt => rfl
    | eofPt => simp [locnLe] at h2
    | posn r c => simp [locnLe] at h2
  | eofPt =>
    cases l2 with
    | unknownPt => simp [locnLe] at h1
    | eofPt => rfl
    | posn r c => simp [locnLe] at h1
  | posn r1 c1 =>
    cases l2 with
    | unknownPt => simp [locnLe] at h1
    | eofPt => simp [locnLe] at h2
    | posn r2 c2 =>
      simp only [locnLe, locnRow, locnCol] at h1 h2
      simp at h1 h2
      have hr : r1 = r2 := by omega
      have hc : c1 = c2 := by omega
      rw [hr, hc]

/-- Original `locnle_TRANS` (`locationScript.sml:71`). -/
@[hol "HOL/examples/formal-languages/context-free/locationScript.sml" "locnle_TRANS"]
theorem locnLe_trans (l1 l2 l3 : Locn) (h : locnLe l1 l2 ∧ locnLe l2 l3) : locnLe l1 l3 := by
  obtain ⟨h1, h2⟩ := h
  cases l1 with
  | unknownPt => simp [locnLe]
  | eofPt =>
    cases l2 with
    | unknownPt => simp [locnLe] at h1
    | eofPt =>
      cases l3 with
      | unknownPt => simp [locnLe] at h2
      | eofPt => simp [locnLe]
      | posn r c => simp [locnLe] at h2
    | posn r c => simp [locnLe] at h1
  | posn r1 c1 =>
    cases l2 with
    | unknownPt => simp [locnLe] at h1
    | eofPt =>
      cases l3 with
      | unknownPt => simp [locnLe] at h2
      | eofPt => simp [locnLe]
      | posn r c => simp [locnLe] at h2
    | posn r2 c2 =>
      cases l3 with
      | unknownPt => simp [locnLe] at h2
      | eofPt => simp [locnLe]
      | posn r3 c3 =>
        simp only [locnLe, locnRow, locnCol] at h1 h2 ⊢
        simp at h1 h2 ⊢
        omega

/-- Original `locnle_end` (`locationScript.sml:87`): `EOFpt` is maximal. -/
@[hol "HOL/examples/formal-languages/context-free/locationScript.sml" "locnle_end"]
theorem locnLe_eof (l : Locn) : locnLe .eofPt l ↔ l = .eofPt := by
  cases l with
  | unknownPt => simp [locnLe]
  | eofPt => simp [locnLe]
  | posn r c => simp [locnLe]

/-- Original `locnle_unknown` (`locationScript.sml:92`): `UNKNOWNpt` is
    minimal. -/
@[hol "HOL/examples/formal-languages/context-free/locationScript.sml" "locnle_unknown"]
theorem locnLe_unknown (l : Locn) : locnLe l .unknownPt ↔ l = .unknownPt := by
  cases l with
  | unknownPt => simp [locnLe]
  | eofPt => simp [locnLe]
  | posn r c => simp [locnLe]

/-- Original `locsle_REFL` (`locationScript.sml:98`). -/
@[hol "HOL/examples/formal-languages/context-free/locationScript.sml" "locsle_REFL"]
theorem locsLe_refl (l : Locs) : locsLe l l := by
  obtain ⟨l1, l2⟩ := l
  exact locnLe_refl l1

/-- Original `locsle_total` (`locationScript.sml:104`). -/
@[hol "HOL/examples/formal-languages/context-free/locationScript.sml" "locsle_total"]
theorem locsLe_total (a b : Locs) : locsLe a b ∨ locsLe b a := by
  obtain ⟨l1, l2⟩ := a
  obtain ⟨l3, l4⟩ := b
  exact locnLe_total l1 l3

/-- Original `locsle_TRANS` (`locationScript.sml:111`). -/
@[hol "HOL/examples/formal-languages/context-free/locationScript.sml" "locsle_TRANS"]
theorem locsLe_trans (a b c : Locs) (h : locsLe a b ∧ locsLe b c) : locsLe a c := by
  obtain ⟨l1, l2⟩ := a
  obtain ⟨l3, l4⟩ := b
  obtain ⟨l5, l6⟩ := c
  exact locnLe_trans l1 l3 l5 h

end Flapjack.Misc.Location
