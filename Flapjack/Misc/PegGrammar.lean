module

public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order
public import Flapjack.Misc.FiniteMapRange
public import Flapjack.Misc.Peg

@[expose] public section

/-! `subexprs`, `Gexprs` and `wfG` (`pegScript.sml:396-423`): the sub-expression
set of one PEG expression, the set of every expression reachable from a grammar,
and the grammar well-formedness predicate over that set.  HOL's
`INSERT`/`UNION`/`BIGUNION`/`IMAGE` are the Lean `insert`/`∪`/`⋃₀`/`''`, and
`FRANGE` is the reviewed `holFrange`.  The declarations live in a separate
module from the carriers because importing `Mathlib.Data.Set.Lattice` and the
`holFrange` module activates Mathlib's `dupNamespace` linter, which flags the
already reviewed `Flapjack.Misc.Peg.Peg` carrier; keeping the carriers in
`Flapjack.Misc.Peg` leaves that reviewed name untouched without silencing the
linter. -/
namespace Flapjack.Misc.Peg

open Flapjack

/-- Original `subexprs_def` (`pegScript.sml:396`): the expression together with
    every sub-expression it contains, clause for clause as HOL states them. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "subexprs_def"]
def subexprs {α β γ ε : Type} : PegSym α β γ ε → Set (PegSym α β γ ε)
  | .any f => {.any f}
  | .empty c => {.empty c}
  | .tok t f => {.tok t f}
  | .error e => {.error e}
  | .nt s f => {.nt s f}
  | .not e c => insert (.not e c) (subexprs e)
  | .seq e1 e2 f => insert (.seq e1 e2 f) (subexprs e1 ∪ subexprs e2)
  | .choice e1 e2 f => insert (.choice e1 e2 f) (subexprs e1 ∪ subexprs e2)
  | .rpt e f => insert (.rpt e f) (subexprs e)

/-- Original `Gexprs_def` (`pegScript.sml:413`): the union of the sub-expression
    sets of the start expression and of the rules' range.  The `[Nonempty γ]`
    instance renders the total `FAPPLY` that the reviewed `holFrange` applies to
    each domain key, exactly as HOL's `FRANGE` does. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "Gexprs_def"
  (total_function_inhabitants := [γ])]
noncomputable def Gexprs {α β γ ε : Type} [Nonempty γ] (G : Peg α β γ ε) :
    Set (PegSym α β γ ε) :=
  ⋃₀ (subexprs '' insert G.start (holFrange G.rules))

/-- Original `wfG_def` (`pegScript.sml:418`): a grammar is well formed when every
    reachable expression is.  The `[Nonempty γ]` instance is inherited from
    `Gexprs`, whose `holFrange` applies the total `FAPPLY`. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "wfG_def"
  (total_function_inhabitants := [γ])]
noncomputable def wfG {α β γ ε : Type} [Nonempty γ] (G : Peg α β γ ε) : Prop :=
  ∀ e, e ∈ Gexprs G → WfPeg G e

/-- Original `subexprs_included[simp]` (`pegScript.sml:409`): every expression is
    a member of its own sub-expression set. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "subexprs_included"]
theorem subexprs_included {α β γ ε : Type} (e : PegSym α β γ ε) : e ∈ subexprs e := by
  induction e
  all_goals simp [subexprs]

/-- Original `start_IN_Gexprs[simp]` (`pegScript.sml:415`): the start expression
    is reachable.  The `[Nonempty γ]` instance is inherited from `Gexprs`. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "start_IN_Gexprs"
  (total_function_inhabitants := [γ])]
theorem start_in_Gexprs {α β γ ε : Type} [Nonempty γ] (G : Peg α β γ ε) :
    G.start ∈ Gexprs G := by
  simp [Gexprs, subexprs_included]

/-- Original `IN_subexprs_TRANS` (`pegScript.sml:420`): the sub-expression
    relation is transitive. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "IN_subexprs_TRANS"]
theorem in_subexprs_trans {α β γ ε : Type} :
    ∀ (a b c : PegSym α β γ ε), a ∈ subexprs b ∧ b ∈ subexprs c → a ∈ subexprs c := by
  intro a b c
  induction c with
  | any f =>
    rintro ⟨h1, h2⟩
    simp only [subexprs, Set.mem_singleton_iff] at h2
    subst h2
    exact h1
  | empty d =>
    rintro ⟨h1, h2⟩
    simp only [subexprs, Set.mem_singleton_iff] at h2
    subst h2
    exact h1
  | tok t f =>
    rintro ⟨h1, h2⟩
    simp only [subexprs, Set.mem_singleton_iff] at h2
    subst h2
    exact h1
  | error e =>
    rintro ⟨h1, h2⟩
    simp only [subexprs, Set.mem_singleton_iff] at h2
    subst h2
    exact h1
  | nt s f =>
    rintro ⟨h1, h2⟩
    simp only [subexprs, Set.mem_singleton_iff] at h2
    subst h2
    exact h1
  | not e d ih =>
    rintro ⟨h1, h2⟩
    simp only [subexprs, Set.mem_insert_iff] at h2
    rcases h2 with rfl | h2
    · exact h1
    · exact Set.mem_insert_of_mem _ (ih ⟨h1, h2⟩)
  | seq e1 e2 f ih1 ih2 =>
    rintro ⟨h1, h2⟩
    simp only [subexprs, Set.mem_insert_iff, Set.mem_union] at h2
    rcases h2 with rfl | h2 | h2
    · exact h1
    · exact Set.mem_insert_of_mem _ (Set.mem_union_left _ (ih1 ⟨h1, h2⟩))
    · exact Set.mem_insert_of_mem _ (Set.mem_union_right _ (ih2 ⟨h1, h2⟩))
  | choice e1 e2 f ih1 ih2 =>
    rintro ⟨h1, h2⟩
    simp only [subexprs, Set.mem_insert_iff, Set.mem_union] at h2
    rcases h2 with rfl | h2 | h2
    · exact h1
    · exact Set.mem_insert_of_mem _ (Set.mem_union_left _ (ih1 ⟨h1, h2⟩))
    · exact Set.mem_insert_of_mem _ (Set.mem_union_right _ (ih2 ⟨h1, h2⟩))
  | rpt e f ih =>
    rintro ⟨h1, h2⟩
    simp only [subexprs, Set.mem_insert_iff] at h2
    rcases h2 with rfl | h2
    · exact h1
    · exact Set.mem_insert_of_mem _ (ih ⟨h1, h2⟩)

/-- Original `IS_PREFIX_MEM` (`pegScript.sml:194`): membership is preserved by
    prefix extension.  HOL's `l1 ≼ l2` is the `isPREFIX` overload (l1 is a
    prefix of l2), rendered as `l1 <+: l2`. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "IS_PREFIX_MEM"]
theorem isPrefix_mem {α : Type} (l1 l2 : List α) (e : α) :
    l1 <+: l2 ∧ e ∈ l1 → e ∈ l2 := by
  rintro ⟨h, he⟩
  obtain ⟨t, ht⟩ := h
  rw [← ht]
  exact List.mem_append_left t he

/-- Original `Gexprs_subexprs` (`pegScript.sml:432`): every sub-expression of a
    reachable expression is reachable.  The `[Nonempty γ]` instance is inherited
    from `Gexprs`. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "Gexprs_subexprs"
  (total_function_inhabitants := [γ])]
theorem Gexprs_subexprs {α β γ ε : Type} [Nonempty γ] (e : PegSym α β γ ε)
    (G : Peg α β γ ε) : e ∈ Gexprs G → subexprs e ⊆ Gexprs G := by
  intro hmem a ha
  obtain ⟨s, hs, hes⟩ := Set.mem_sUnion.1 hmem
  obtain ⟨c, hc, hcs⟩ := (Set.mem_image subexprs (insert G.start (holFrange G.rules)) s).1 hs
  rw [← hcs] at hes
  rw [Gexprs]
  exact Set.mem_sUnion.2
    ⟨subexprs c, Set.mem_image_of_mem subexprs hc, in_subexprs_trans a e c ⟨ha, hes⟩⟩

/-- Original `IN_Gexprs_E` (`pegScript.sml:439`): reachability of a compound
    expression implies reachability of its parts.  The `[Nonempty γ]` instance
    is inherited from `Gexprs`. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "IN_Gexprs_E"
  (total_function_inhabitants := [γ])]
theorem IN_Gexprs_E {α β γ ε : Type} [Nonempty γ] (e : PegSym α β γ ε) (c : γ)
    (G : Peg α β γ ε) (e1 e2 : PegSym α β γ ε) (f : γ → γ → γ) (f2 : Sum γ γ → γ)
    (f3 : List γ → γ) :
    (.not e c ∈ Gexprs G → e ∈ Gexprs G) ∧
      (.seq e1 e2 f ∈ Gexprs G → e1 ∈ Gexprs G ∧ e2 ∈ Gexprs G) ∧
      (.choice e1 e2 f2 ∈ Gexprs G → e1 ∈ Gexprs G ∧ e2 ∈ Gexprs G) ∧
      (.rpt e f3 ∈ Gexprs G → e ∈ Gexprs G) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    exact Gexprs_subexprs (.not e c) G h (by simp [subexprs, subexprs_included])
  · intro h
    have hsub := Gexprs_subexprs (.seq e1 e2 f) G h
    exact ⟨hsub (by simp [subexprs, subexprs_included]),
      hsub (by simp [subexprs, subexprs_included])⟩
  · intro h
    have hsub := Gexprs_subexprs (.choice e1 e2 f2) G h
    exact ⟨hsub (by simp [subexprs, subexprs_included]),
      hsub (by simp [subexprs, subexprs_included])⟩
  · intro h
    exact Gexprs_subexprs (.rpt e f3) G h (by simp [subexprs, subexprs_included])

end Flapjack.Misc.Peg
