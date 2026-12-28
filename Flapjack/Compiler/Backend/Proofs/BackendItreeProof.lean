module

public import Flapjack.AltSemantics.ItreeSemantics
public import Flapjack.AltSemantics.ItreeSemanticsProps
public import Flapjack.AltSemantics.ItreeSemanticsEquiv
public import Flapjack.Compiler.Backend.Semantics.TargetItreeSem
public import Flapjack.Compiler.Backend.Semantics.TargetItreeProps
public import Flapjack.Compiler.Backend.Semantics.TargetItreeEquiv
public import Flapjack.Compiler.Backend.Semantics.TargetSem.MachineSem
public import Flapjack.SemanticsHOL
public import Flapjack.SemanticsProps.Implements
public import Flapjack.SemanticsProps.ImplementsFacts
public import Flapjack.FfiHOL
public import Flapjack.Misc.LList
public import Flapjack.Misc.LprefixLub
public import Mathlib.Order.FixedPoints

@[expose] public section

/-!
# `backend_itreeProofScript`: compiler correctness for the itree CakeML semantics

Counterpart of `cakeml/compiler/backend/proofs/backend_itreeProofScript.sml`.
-/

namespace Flapjack.Compiler.Backend.Proofs

open Flapjack Flapjack.AltSemantics
open Flapjack.SemanticsHOL Flapjack.SemanticsPropsHOL
open Flapjack.AstHOL Flapjack.SemanticPrimitivesHOL

/-- The monotone functional whose greatest fixed point is HOL's coinductive
    `prune` relation. -/
def holPruneFunctional {α ε : Type} (P : α → Bool) (exact : Bool) :
    Set (HolDivItree α ε ItreeResult × HolDivItree α ε TargetItreeResult) →o
      Set (HolDivItree α ε ItreeResult × HolDivItree α ε TargetItreeResult) where
  toFun S :=
    {p |
      (p.1 = holDivDiv ∧ p.2 = holDivDiv) ∨
      (p.1 = holDivTreeRet .termination ∧ p.2 = holDivTreeRet .termination) ∨
      (p.1 = holDivTreeRet .error ∧ p.2 = holDivTreeRet .error) ∨
      (exact = false ∧ p.2 = holDivTreeRet .outOfMemory) ∨
      (∃ (e : AltSemantics.FfiEvent) (r : HolFfiOutcome),
        p.1 = holDivTreeRet (.finalFFI e r) ∧
        p.2 = holDivTreeRet (.finalFFI e r)) ∨
      ∃ (d : ε) (f : α → HolDivItree α ε ItreeResult)
          (g : α → HolDivItree α ε TargetItreeResult),
        p.1 = holDivVis d f ∧ p.2 = holDivVis d g ∧
          ∀ x, P x = true → (f x, g x) ∈ S}
  monotone' R S hRS := by
    intro p hp
    rcases hp with hp | hp | hp | hp | hp | hp
    · exact Or.inl hp
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr (Or.inl hp))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))
    · rcases hp with ⟨d, f, g, h1, h2, hrec⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨d, f, g, h1, h2, fun x hx => hRS (hrec x hx)⟩))))

/-- HOL `CoInductive prune` (`backend_itreeProofScript.sml:15-22`). -/
@[hol "cakeml/compiler/backend/proofs/backend_itreeProofScript.sml" "prune" 15]
def holPrune {α ε : Type} (P : α → Bool) (exact : Bool)
    (a : HolDivItree α ε ItreeResult)
    (b : HolDivItree α ε TargetItreeResult) : Prop :=
  (a, b) ∈ (holPruneFunctional P exact).gfp

private theorem holPrune_cases {α ε : Type} {P : α → Bool} {exact : Bool}
    (a : HolDivItree α ε ItreeResult)
    (b : HolDivItree α ε TargetItreeResult) :
    holPrune P exact a b ↔
      (a = holDivDiv ∧ b = holDivDiv) ∨
      (a = holDivTreeRet .termination ∧ b = holDivTreeRet .termination) ∨
      (a = holDivTreeRet .error ∧ b = holDivTreeRet .error) ∨
      (exact = false ∧ b = holDivTreeRet .outOfMemory) ∨
      (∃ (e : AltSemantics.FfiEvent) (r : HolFfiOutcome),
        a = holDivTreeRet (.finalFFI e r) ∧
        b = holDivTreeRet (.finalFFI e r)) ∨
      ∃ (d : ε) (f : α → HolDivItree α ε ItreeResult)
          (g : α → HolDivItree α ε TargetItreeResult),
        a = holDivVis d f ∧ b = holDivVis d g ∧
          ∀ x, P x = true → holPrune P exact (f x) (g x) := by
  unfold holPrune
  constructor
  · intro h
    rw [← OrderHom.map_gfp] at h
    rcases h with h | h | h | h | ⟨e, r, h1, h2⟩ | ⟨d, f, g, h1, h2, hrec⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, r, h1, h2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨d, f, g, h1, h2, hrec⟩))))
  · intro h
    rw [← OrderHom.map_gfp]
    rcases h with h | h | h | h | ⟨e, r, h1, h2⟩ | ⟨d, f, g, h1, h2, hrec⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, r, h1, h2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨d, f, g, h1, h2, hrec⟩))))

private theorem holPrune_coind {α ε : Type} {P : α → Bool} {exact : Bool}
    (R : HolDivItree α ε ItreeResult →
      HolDivItree α ε TargetItreeResult → Prop)
    (h : ∀ a b, R a b →
      (a = holDivDiv ∧ b = holDivDiv) ∨
      (a = holDivTreeRet .termination ∧ b = holDivTreeRet .termination) ∨
      (a = holDivTreeRet .error ∧ b = holDivTreeRet .error) ∨
      (exact = false ∧ b = holDivTreeRet .outOfMemory) ∨
      (∃ (e : AltSemantics.FfiEvent) (r : HolFfiOutcome),
        a = holDivTreeRet (.finalFFI e r) ∧
        b = holDivTreeRet (.finalFFI e r)) ∨
      ∃ (d : ε) (f : α → HolDivItree α ε ItreeResult)
          (g : α → HolDivItree α ε TargetItreeResult),
        a = holDivVis d f ∧ b = holDivVis d g ∧
          ∀ x, P x = true → R (f x) (g x)) :
    ∀ a b, R a b → holPrune P exact a b := by
  intro a b hab
  have hsub : {p | R p.1 p.2} ≤ holPruneFunctional P exact {p | R p.1 p.2} := by
    intro p hp
    exact h p.1 p.2 hp
  exact OrderHom.le_gfp (f := holPruneFunctional P exact) hsub hab

/-- HOL `same_up_to_oom_def` (`backend_itreeProofScript.sml:24-34`). -/
@[hol "cakeml/compiler/backend/proofs/backend_itreeProofScript.sml"
  "same_up_to_oom_def" 24]
def holSameUpToOom {α ε : Type} (exact : Bool)
    (a : HolDivItree α ε ItreeResult)
    (b : HolDivItree α ε TargetItreeResult) : List α → Prop
  | [] =>
      (a = holDivDiv ∧ b = holDivDiv) ∨
      (a = holDivTreeRet .termination ∧ b = holDivTreeRet .termination) ∨
      (a = holDivTreeRet .error ∧ b = holDivTreeRet .error) ∨
      (exact = false ∧ b = holDivTreeRet .outOfMemory) ∨
      (∃ (e : AltSemantics.FfiEvent) (r : HolFfiOutcome),
        a = holDivTreeRet (.finalFFI e r) ∧
        b = holDivTreeRet (.finalFFI e r)) ∨
      ∃ (d : ε) (f : α → HolDivItree α ε ItreeResult)
          (g : α → HolDivItree α ε TargetItreeResult),
        a = holDivVis d f ∧ b = holDivVis d g ∧ True
  | x :: xs =>
      (a = holDivDiv ∧ b = holDivDiv) ∨
      (a = holDivTreeRet .termination ∧ b = holDivTreeRet .termination) ∨
      (a = holDivTreeRet .error ∧ b = holDivTreeRet .error) ∨
      (exact = false ∧ b = holDivTreeRet .outOfMemory) ∨
      (∃ (e : AltSemantics.FfiEvent) (r : HolFfiOutcome),
        a = holDivTreeRet (.finalFFI e r) ∧
        b = holDivTreeRet (.finalFFI e r)) ∨
      ∃ (d : ε) (f : α → HolDivItree α ε ItreeResult)
          (g : α → HolDivItree α ε TargetItreeResult),
        a = holDivVis d f ∧ b = holDivVis d g ∧
          holSameUpToOom exact (f x) (g x) xs

/-- HOL `bisimilar_up_to_oom_def`
    (`backend_itreeProofScript.sml:36-38`). -/
@[hol "cakeml/compiler/backend/proofs/backend_itreeProofScript.sml"
  "bisimilar_up_to_oom_def" 36]
def holBisimilarUpToOom {α ε : Type} (exact : Bool) (P : α → Bool)
    (a : HolDivItree α ε ItreeResult)
    (b : HolDivItree α ε TargetItreeResult) : Prop :=
  ∀ ys : List α, ys.all P = true → holSameUpToOom exact a b ys

/-- HOL `list_oracle_def` (`backend_itreeProofScript.sml:40-44`). -/
@[hol "cakeml/compiler/backend/proofs/backend_itreeProofScript.sml"
  "list_oracle_def" 40]
def holListOracle {α β γ : Type} (_name : α)
    (state : List (HolFfiOutcome ⊕ List (BitVec 8)))
    (_bytes1 : β) (_bytes2 : γ) :
    HolOracleResult (List (HolFfiOutcome ⊕ List (BitVec 8))) :=
  match state with
  | [] => .final .diverged
  | .inr x :: rest => .ret rest x
  | .inl l :: _rest => .final l

/-- HOL `make_ffi_def` (`backend_itreeProofScript.sml:46-52`). -/
@[hol "cakeml/compiler/backend/proofs/backend_itreeProofScript.sml"
  "make_ffi_def" 46]
def holMakeFfi (xs : List (HolFfiOutcome ⊕ List (BitVec 8))) :
    HolFfiState (List (HolFfiOutcome ⊕ List (BitVec 8))) :=
  { ioEvents := [], ffiState := xs, oracle := holListOracle }

/-- HOL `Inductive trace_rel` (`backend_itreeProofScript.sml:54-62`). -/
@[hol "cakeml/compiler/backend/proofs/backend_itreeProofScript.sml"
  "trace_rel" 54]
inductive HolTraceRel {α : Type} :
    Bool → (List α × Option ItreeResult) →
      (List α × Option TargetItreeResult) → Prop where
  | none (exact : Bool) (io : List α) :
      HolTraceRel exact (io, none) (io, none)
  | termination (exact : Bool) (io : List α) :
      HolTraceRel exact (io, some .termination) (io, some .termination)
  | finalFFI (exact : Bool) (io : List α) (e : AltSemantics.FfiEvent)
      (r : HolFfiOutcome) :
      HolTraceRel exact (io, some (.finalFFI e r)) (io, some (.finalFFI e r))
  | outOfMemory (io : List α) (res : Option ItreeResult)
      (io' : List α) (hprefix : io' <+: io) :
      HolTraceRel false (io, res) (io', some .outOfMemory)

/-- The monotone functional whose greatest fixed point is HOL's coinductive
    `ffi_invariant` relation. -/
def holFfiInvariantFunctional {A B γ δ ρ : Type} [Nonempty ρ]
    (f : (A × B × List γ) → HolFfiOutcome → ρ) :
    Set (HolDivItree (HolFfiOutcome ⊕ List δ) (A × B × List γ) ρ) →o
      Set (HolDivItree (HolFfiOutcome ⊕ List δ) (A × B × List γ) ρ) where
  toFun S :=
    {t |
      (∃ (x : ρ), t = holDivTreeRet x ∧
        ∀ (e : A × B × List γ) (input : HolFfiOutcome), x ≠ f e input) ∨
      t = holDivDiv ∨
      ∃ (e : A × B × List γ)
        (g : (HolFfiOutcome ⊕ List δ) →
          HolDivItree (HolFfiOutcome ⊕ List δ) (A × B × List γ) ρ),
        t = holDivVis e g ∧
          (∀ outcome : HolFfiOutcome,
            g (.inl outcome) = holDivTreeRet (f e outcome)) ∧
          (∀ input : List δ, input.length ≠ e.2.2.length →
            g (.inr input) = holDivTreeRet (f e .failed)) ∧
          (∀ input : List δ, input.length = e.2.2.length →
            g (.inr input) ∈ S)}
  monotone' R S hRS := by
    intro t ht
    rcases ht with h | h | ⟨e, g, ht, h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨e, g, ht, h1, h2, fun input hl => hRS (h3 input hl)⟩)

/-- HOL `CoInductive ffi_invariant`
    (`backend_itreeProofScript.sml:64-71`). -/
@[hol "cakeml/compiler/backend/proofs/backend_itreeProofScript.sml"
  "ffi_invariant" 64 (total_function_inhabitants := [ρ])]
def HolFfiInvariant {A B γ δ ρ : Type} [Nonempty ρ]
    (f : (A × B × List γ) → HolFfiOutcome → ρ)
    (t : HolDivItree (HolFfiOutcome ⊕ List δ) (A × B × List γ) ρ) : Prop :=
  t ∈ (holFfiInvariantFunctional f).gfp

private theorem HolFfiInvariant_cases {A B γ δ ρ : Type} [Nonempty ρ]
    (f : (A × B × List γ) → HolFfiOutcome → ρ)
    (t : HolDivItree (HolFfiOutcome ⊕ List δ) (A × B × List γ) ρ) :
    HolFfiInvariant f t ↔
      (∃ (x : ρ), t = holDivTreeRet x ∧
        ∀ (e : A × B × List γ) (input : HolFfiOutcome), x ≠ f e input) ∨
      t = holDivDiv ∨
      ∃ (e : A × B × List γ)
        (g : (HolFfiOutcome ⊕ List δ) →
          HolDivItree (HolFfiOutcome ⊕ List δ) (A × B × List γ) ρ),
        t = holDivVis e g ∧
          (∀ outcome : HolFfiOutcome,
            g (.inl outcome) = holDivTreeRet (f e outcome)) ∧
          (∀ input : List δ, input.length ≠ e.2.2.length →
            g (.inr input) = holDivTreeRet (f e .failed)) ∧
          (∀ input : List δ, input.length = e.2.2.length →
            HolFfiInvariant f (g (.inr input))) := by
  unfold HolFfiInvariant
  constructor
  · intro h
    rw [← OrderHom.map_gfp] at h
    rcases h with h | h | ⟨e, g, ht, h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨e, g, ht, h1, h2,
        fun input hl => h3 input hl⟩)
  · intro h
    rw [← OrderHom.map_gfp]
    rcases h with h | h | ⟨e, g, ht, h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨e, g, ht, h1, h2,
        fun input hl => h3 input hl⟩)

private theorem HolFfiInvariant_coind {A B γ δ ρ : Type} [Nonempty ρ]
    (f : (A × B × List γ) → HolFfiOutcome → ρ)
    (R : HolDivItree (HolFfiOutcome ⊕ List δ) (A × B × List γ) ρ → Prop)
    (h : ∀ t, R t →
      (∃ (x : ρ), t = holDivTreeRet x ∧
        ∀ (e : A × B × List γ) (input : HolFfiOutcome), x ≠ f e input) ∨
      t = holDivDiv ∨
      ∃ (e : A × B × List γ)
        (g : (HolFfiOutcome ⊕ List δ) →
          HolDivItree (HolFfiOutcome ⊕ List δ) (A × B × List γ) ρ),
        t = holDivVis e g ∧
          (∀ outcome : HolFfiOutcome,
            g (.inl outcome) = holDivTreeRet (f e outcome)) ∧
          (∀ input : List δ, input.length ≠ e.2.2.length →
            g (.inr input) = holDivTreeRet (f e .failed)) ∧
          (∀ input : List δ, input.length = e.2.2.length →
            R (g (.inr input)))) :
    ∀ t, R t → HolFfiInvariant f t := by
  intro t ht
  have hsub : {u | R u} ≤ holFfiInvariantFunctional f {u | R u} := by
    intro u hu
    rcases h u hu with h0 | h1 | ⟨e, g, ht0, h1, h2, h3⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨e, g, ht0, h1, h2,
        fun input hl => h3 input hl⟩)
  exact OrderHom.le_gfp (f := holFfiInvariantFunctional f) hsub ht

/-- The monotone functional whose greatest fixed point is HOL's coinductive
    `ffi_respects_convention` relation. -/
def holFfiRespectsConventionFunctional {κ μ ν σ : Type}
    (P : HolFfiOutcome ⊕ List (BitVec 8) → Bool) :
    Set ((κ → σ → μ → ν → HolOracleResult σ) × σ) →o
      Set ((κ → σ → μ → ν → HolOracleResult σ) × σ) where
  toFun S :=
    {p | ∀ (s : κ) (ws1 : μ) (ws2 : ν) (st' : σ)
          (ws : List (BitVec 8)) (final : HolFfiOutcome),
        (p.1 s p.2 ws1 ws2 = .ret st' ws →
          P (.inr ws) = true ∧ (p.1, st') ∈ S) ∧
        (p.1 s p.2 ws1 ws2 = .final final → P (.inl final) = true)}
  monotone' R S hRS := by
    intro p hp
    dsimp only at hp ⊢
    intro s ws1 ws2 st' ws final
    constructor
    · intro hret
      exact ⟨(hp s ws1 ws2 st' ws final).1 hret |>.1,
        hRS ((hp s ws1 ws2 st' ws final).1 hret |>.2)⟩
    · intro hfin
      exact (hp s ws1 ws2 st' ws final).2 hfin

/-- HOL `CoInductive ffi_respects_convention`
    (`backend_itreeProofScript.sml:73-79`). -/
@[hol "cakeml/compiler/backend/proofs/backend_itreeProofScript.sml"
  "ffi_respects_convention" 73]
def HolFfiRespectsConvention {κ μ ν σ : Type}
    (P : HolFfiOutcome ⊕ List (BitVec 8) → Bool)
    (p : (κ → σ → μ → ν → HolOracleResult σ) × σ) : Prop :=
  p ∈ (holFfiRespectsConventionFunctional P).gfp

/-- Case characterization of `HolFfiRespectsConvention`, a proof helper for the
    generated coinductive principle, not a separate HOL declaration. -/
theorem HolFfiRespectsConvention_cases {κ μ ν σ : Type}
    (P : HolFfiOutcome ⊕ List (BitVec 8) → Bool)
    (p : (κ → σ → μ → ν → HolOracleResult σ) × σ) :
    HolFfiRespectsConvention P p ↔
      ∀ (s : κ) (ws1 : μ) (ws2 : ν) (st' : σ)
        (ws : List (BitVec 8)) (final : HolFfiOutcome),
        (p.1 s p.2 ws1 ws2 = .ret st' ws →
          P (.inr ws) = true ∧ HolFfiRespectsConvention P (p.1, st')) ∧
        (p.1 s p.2 ws1 ws2 = .final final → P (.inl final) = true) := by
  unfold HolFfiRespectsConvention
  constructor
  · intro h
    rw [← OrderHom.map_gfp] at h
    intro s ws1 ws2 st' ws final
    exact (h s ws1 ws2 st' ws final)
  · intro h
    rw [← OrderHom.map_gfp]
    intro s ws1 ws2 st' ws final
    exact h s ws1 ws2 st' ws final

private theorem HolFfiRespectsConvention_coind {κ μ ν σ : Type}
    (P : HolFfiOutcome ⊕ List (BitVec 8) → Bool)
    (R : ((κ → σ → μ → ν → HolOracleResult σ) × σ) → Prop)
    (h : ∀ p, R p →
      ∀ (s : κ) (ws1 : μ) (ws2 : ν) (st' : σ)
        (ws : List (BitVec 8)) (final : HolFfiOutcome),
        (p.1 s p.2 ws1 ws2 = .ret st' ws →
          P (.inr ws) = true ∧ R (p.1, st')) ∧
        (p.1 s p.2 ws1 ws2 = .final final → P (.inl final) = true)) :
    ∀ p, R p → HolFfiRespectsConvention P p := by
  intro p hp
  have hsub : {q | R q} ≤ holFfiRespectsConventionFunctional P {q | R q} := by
    intro q hq s ws1 ws2 st' ws final
    exact h q hq s ws1 ws2 st' ws final
  exact OrderHom.le_gfp (f := holFfiRespectsConventionFunctional P) hsub hp

/-- HOL's local `Overload inr = λP. SUM_ALL (K T) P`
    (`backend_itreeProofScript.sml:308`). -/
def holInrPredicate {α β : Type} (P : β → Bool) :
    α ⊕ β → Bool
  | .inl _ => true
  | .inr x => P x


private theorem holDivVis_ne_div {α ε ρ : Type} [Nonempty ρ]
    (d : ε) (f : α → HolDivItree α ε ρ) :
    holDivVis d f ≠ holDivDiv :=
  fun h => (holDivItree_distinct (α := α) (ε := ε) (ρ := ρ)).2.2 f d h.symm

private theorem holDivVis_ne_ret {α ε ρ : Type} [Nonempty ρ]
    (d : ε) (f : α → HolDivItree α ε ρ) (r : ρ) :
    holDivVis d f ≠ holDivTreeRet r :=
  fun h => (holDivItree_distinct (α := α) (ε := ε) (ρ := ρ)).2.1 r f d h.symm

private theorem holDivRet_ne_div {α ε ρ : Type} [Nonempty ρ] (r : ρ) :
    (holDivTreeRet r : HolDivItree α ε ρ) ≠ holDivDiv :=
  fun h => (holDivItree_distinct (α := α) (ε := ε) (ρ := ρ)).1 r h

private theorem holDivRet_ne_vis {α ε ρ : Type} [Nonempty ρ] (r : ρ)
    (d : ε) (f : α → HolDivItree α ε ρ) :
    (holDivTreeRet r : HolDivItree α ε ρ) ≠ holDivVis d f :=
  fun h => (holDivItree_distinct (α := α) (ε := ε) (ρ := ρ)).2.1 r f d h

/-- `Ret` clause of `HolFfiInvariant`, a proof helper for the generated
    coinductive principle, not a separate HOL declaration. -/
theorem holFfiInvariant_ret {A B γ δ ρ : Type} [Nonempty ρ]
    (f : (A × B × List γ) → HolFfiOutcome → ρ) (x : ρ) :
    HolFfiInvariant (δ := δ) f
      (holDivTreeRet (α := HolFfiOutcome ⊕ List δ) (ε := A × B × List γ) x) ↔
      ∀ (e : A × B × List γ) (input : HolFfiOutcome), x ≠ f e input := by
  rw [HolFfiInvariant_cases]
  constructor
  · rintro (⟨y, hy, hne⟩ | hdiv | ⟨e, g, hvis, _, _, _⟩)
    · obtain rfl := (holDivRet_inj x y).mp hy
      exact hne
    · exact False.elim (holDivRet_ne_div x hdiv)
    · exact False.elim (holDivRet_ne_vis x e g hvis)
  · intro hne
    exact Or.inl ⟨x, rfl, hne⟩

private theorem holFfiInvariant_div {A B γ δ ρ : Type} [Nonempty ρ]
    (f : (A × B × List γ) → HolFfiOutcome → ρ) :
    HolFfiInvariant f
      (holDivDiv : HolDivItree (HolFfiOutcome ⊕ List δ) (A × B × List γ) ρ) := by
  rw [HolFfiInvariant_cases]
  exact Or.inr (Or.inl rfl)

/-- `Vis` clause of `HolFfiInvariant`, a proof helper for the generated
    coinductive principle, not a separate HOL declaration. -/
theorem holFfiInvariant_vis {A B γ δ ρ : Type} [Nonempty ρ]
    (f : (A × B × List γ) → HolFfiOutcome → ρ)
    (e : A × B × List γ)
    (g : (HolFfiOutcome ⊕ List δ) →
      HolDivItree (HolFfiOutcome ⊕ List δ) (A × B × List γ) ρ) :
    HolFfiInvariant f (holDivVis e g) ↔
      (∀ outcome : HolFfiOutcome,
        g (.inl outcome) = holDivTreeRet (f e outcome)) ∧
      (∀ input : List δ, input.length ≠ e.2.2.length →
        g (.inr input) = holDivTreeRet (f e .failed)) ∧
      (∀ input : List δ, input.length = e.2.2.length →
        HolFfiInvariant f (g (.inr input))) := by
  rw [HolFfiInvariant_cases]
  constructor
  · rintro (⟨x, hret, _⟩ | hdiv | ⟨e', g', hvis, h1, h2, h3⟩)
    · exact False.elim (holDivVis_ne_ret e g x hret)
    · exact False.elim (holDivVis_ne_div e g hdiv)
    · obtain ⟨rfl, rfl⟩ := (holDivVis_inj e g e' g').mp hvis
      exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact Or.inr (Or.inr ⟨e, g, rfl, h1, h2, h3⟩)

private theorem list_zip_inj_left {α β : Type} (ws ws' : List α)
    (ys : List β) (h1 : ws.length = ys.length)
    (h2 : ws'.length = ys.length) (h : ws.zip ys = ws'.zip ys) :
    ws = ws' := by
  induction ys generalizing ws ws' with
  | nil =>
      cases ws with
      | nil =>
          cases ws' with
          | nil => rfl
          | cons _ _ => simp at h2
      | cons _ _ => simp at h1
  | cons y ys ih =>
      cases ws with
      | nil => simp at h1
      | cons a as =>
          cases ws' with
          | nil => simp at h2
          | cons b bs =>
              simp only [List.zip_cons_cons, List.cons.injEq] at h
              obtain ⟨hhead, htail⟩ := h
              have hab : a = b := congrArg Prod.fst hhead
              subst hab
              have h1' : as.length = ys.length := by simpa using h1
              have h2' : bs.length = ys.length := by simpa using h2
              have htail' := ih as bs h1' h2' htail
              subst htail'
              rfl

/-- HOL `prune_eq_bisimilar_up_to_oom`
    (`backend_itreeProofScript.sml:84-100`).  HOL's proof is 13 lines; this
    port is 94 lines (65 own + 29 helpers, about 7.2x) because coinduction,
    Vis inversion, and list induction are explicit (disclosed in the manifest). -/
@[hol "cakeml/compiler/backend/proofs/backend_itreeProofScript.sml"
  "prune_eq_bisimilar_up_to_oom" 84]
theorem holPrune_eq_bisimilar_up_to_oom {α ε : Type} (exact : Bool)
    (P : α → Bool) (a : HolDivItree α ε ItreeResult)
    (b : HolDivItree α ε TargetItreeResult) :
    holBisimilarUpToOom exact P a b ↔ holPrune P exact a b := by
  constructor
  · intro hbis
    refine holPrune_coind
      (R := fun a b => holBisimilarUpToOom exact P a b) ?_ a b hbis
    intro x y hxy
    unfold holBisimilarUpToOom at hxy
    have hnil : holSameUpToOom exact x y [] := hxy [] (by simp)
    unfold holSameUpToOom at hnil
    rcases hnil with h | h | h | h | ⟨e, r, h1, h2⟩ | ⟨d, f, g, h1, h2, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, r, h1, h2⟩))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨d, f, g, h1, h2, ?_⟩))))
      intro z hz ys hys
      have hcons : (z :: ys).all P = true := by
        simp only [List.all_cons, Bool.and_eq_true]
        exact ⟨hz, hys⟩
      have hxz := hxy (z :: ys) hcons
      unfold holSameUpToOom at hxz
      rcases hxz with hbase | hbase | hbase | hbase |
          ⟨e', r', hx', hy'⟩ | ⟨d', f', g', hx', hy', hrec⟩
      · exact False.elim (holDivVis_ne_div d f (h1.symm.trans hbase.1))
      · exact False.elim (holDivVis_ne_ret d f .termination (h1.symm.trans hbase.1))
      · exact False.elim (holDivVis_ne_ret d f .error (h1.symm.trans hbase.1))
      · exact False.elim (holDivVis_ne_ret d g .outOfMemory (h2.symm.trans hbase.2))
      · exact False.elim (holDivVis_ne_ret d f (.finalFFI e' r')
          (h1.symm.trans hx'))
      · have hleft := (holDivVis_inj d f d' f').mp (h1.symm.trans hx')
        have hright := (holDivVis_inj d g d' g').mp (h2.symm.trans hy')
        rcases hleft with ⟨rfl, rfl⟩
        rcases hright with ⟨_, rfl⟩
        exact hrec
  · intro hprune ys hys
    revert a b hprune hys
    induction ys with
    | nil =>
        intro a b hprune hys
        unfold holSameUpToOom
        rcases (holPrune_cases a b).mp hprune with
            h | h | h | h | ⟨e, r, h1, h2⟩ | ⟨d, f, g, h1, h2, _⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, r, h1, h2⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨d, f, g, h1, h2, trivial⟩))))
    | cons x xs ih =>
        intro a b hprune hys
        have hxall := hys
        simp only [List.all_cons, Bool.and_eq_true] at hxall
        rcases hxall with ⟨hx, hxs⟩
        unfold holSameUpToOom
        rcases (holPrune_cases a b).mp hprune with
            h | h | h | h | ⟨e, r, h1, h2⟩ | ⟨d, f, g, h1, h2, hrec⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, r, h1, h2⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨d, f, g, h1, h2, ih (f x) (g x) (hrec x hx) hxs⟩))))

/-- HOL `make_ffi_simps` (`backend_itreeProofScript.sml:102`). -/
@[hol "cakeml/compiler/backend/proofs/backend_itreeProofScript.sml"
  "make_ffi_simps" 102]
theorem holMakeFfi_simps (l : List (HolFfiOutcome ⊕ List (BitVec 8))) :
    (holMakeFfi l).oracle = holListOracle ∧
      (holMakeFfi l).ioEvents = [] ∧
      (holMakeFfi l).ffiState = l := by
  exact ⟨rfl, rfl, rfl⟩

/-- HOL `list_oracle_apply` (`backend_itreeProofScript.sml:110`). -/
@[hol "cakeml/compiler/backend/proofs/backend_itreeProofScript.sml"
  "list_oracle_apply" 110]
theorem holListOracle_apply {α β γ : Type} (name : α)
    (l : List (HolFfiOutcome ⊕ List (BitVec 8))) (ws1 : β) (ws2 : γ) :
    holListOracle name l ws1 ws2 =
      (match l with
       | [] => .final .diverged
       | .inl outcome :: _ => .final outcome
       | .inr bytes :: rest => .ret rest bytes) := by
  cases l with
  | nil => rfl
  | cons head tail =>
      cases head with
      | inl outcome => rfl
      | inr bytes => rfl

/-- HOL `trace_rel_simps` (`backend_itreeProofScript.sml:114`): the first three
    constructors of `trace_rel` as a conjunction. -/
@[hol "cakeml/compiler/backend/proofs/backend_itreeProofScript.sml"
  "trace_rel_simps" 114]
theorem holTraceRel_simps {α : Type} :
    (∀ (exact : Bool) (io : List α),
      HolTraceRel exact (io, none) (io, none)) ∧
      (∀ (exact : Bool) (io : List α),
        HolTraceRel exact (io, some .termination) (io, some .termination)) ∧
      ∀ (e : AltSemantics.FfiEvent) (exact : Bool) (io : List α)
        (r : HolFfiOutcome),
        HolTraceRel exact (io, some (.finalFFI e r))
          (io, some (.finalFFI e r)) := by
  exact ⟨fun exact io => HolTraceRel.none exact io,
    fun exact io => HolTraceRel.termination exact io,
    fun e exact io r => HolTraceRel.finalFFI exact io e r⟩

/-- HOL `trace_rel_CONS` (`backend_itreeProofScript.sml:123-129`).  HOL's
    proof is 2 lines; this port is 23 lines (about 11.5x) because the indexed
    constructors and prefix case are inverted explicitly (disclosed in the
    manifest). -/
@[hol "cakeml/compiler/backend/proofs/backend_itreeProofScript.sml"
  "trace_rel_CONS" 123]
theorem holTraceRelCons {α : Type} (exact : Bool) (io1 : α) (ios1 : List α)
    (res1 : Option ItreeResult) (io2 : α) (ios2 : List α)
    (res2 : Option TargetItreeResult) :
    HolTraceRel exact (io1 :: ios1, res1) (io2 :: ios2, res2) ↔
      io1 = io2 ∧ HolTraceRel exact (ios1, res1) (ios2, res2) := by
  constructor
  · intro h
    cases h with
    | none =>
        exact ⟨rfl, HolTraceRel.none exact ios1⟩
    | termination =>
        exact ⟨rfl, HolTraceRel.termination exact ios1⟩
    | finalFFI _ _ e r =>
        exact ⟨rfl, HolTraceRel.finalFFI exact ios1 e r⟩
    | outOfMemory _ _ _ hprefix =>
        have hp := List.cons_prefix_cons.mp hprefix
        exact ⟨hp.1.symm, HolTraceRel.outOfMemory ios1 res1 ios2 hp.2⟩
  · rintro ⟨rfl, h⟩
    cases h with
    | none =>
        exact HolTraceRel.none exact (io1 :: ios1)
    | termination =>
        exact HolTraceRel.termination exact (io1 :: ios1)
    | finalFFI _ _ e r =>
        exact HolTraceRel.finalFFI exact (io1 :: ios1) e r
    | outOfMemory _ _ _ hprefix =>
        exact HolTraceRel.outOfMemory (io1 :: ios1) res1 (io1 :: ios2)
          (List.cons_prefix_cons.mpr ⟨rfl, hprefix⟩)

/-- HOL `ffi_invariant_simps` (`backend_itreeProofScript.sml:131`).  The HOL
    free variables `e` and `g` are named `eVis` and `gVis` to avoid shadowing
    the bound `e` in the first conjunct; the statement is alpha-equivalent.
    The three conjuncts keep HOL's independent answer type variables ε, ζ, η.
    HOL's proof is 1 line; this port is 22 lines (4 own + 18 helpers, about
    22x) because the generated coinductive cases are expanded through helpers. -/
@[hol "cakeml/compiler/backend/proofs/backend_itreeProofScript.sml"
  "ffi_invariant_simps" 131 (total_function_inhabitants := [ρ])]
theorem HolFfiInvariant_simps {A B γ ε ζ η ρ : Type} [Nonempty ρ]
    (f : (A × B × List γ) → HolFfiOutcome → ρ) (x : ρ)
    (eVis : A × B × List γ)
    (gVis : (HolFfiOutcome ⊕ List η) →
      HolDivItree (HolFfiOutcome ⊕ List η) (A × B × List γ) ρ) :
    (HolFfiInvariant (δ := ε) f (holDivTreeRet x) ↔
      ∀ (e : A × B × List γ) (input : HolFfiOutcome), x ≠ f e input) ∧
    (HolFfiInvariant (δ := ζ) f holDivDiv ↔ True) ∧
    (HolFfiInvariant (δ := η) f (holDivVis eVis gVis) ↔
      (∀ outcome : HolFfiOutcome,
        gVis (.inl outcome) = holDivTreeRet (f eVis outcome)) ∧
      (∀ input : List η, input.length ≠ eVis.2.2.length →
        gVis (.inr input) = holDivTreeRet (f eVis .failed)) ∧
      ∀ input : List η, input.length = eVis.2.2.length →
        HolFfiInvariant f (gVis (.inr input))) := by
  refine ⟨?_, ?_, ?_⟩
  · exact holFfiInvariant_ret f x
  · simp [holFfiInvariant_div (δ := ζ)]
  · exact holFfiInvariant_vis f eVis gVis

/-- HOL `extend_no_oom` (`backend_itreeProofScript.sml:173-180`).  HOL's
    proof is 2 lines; this port is 11 lines (about 5.5x) because the flag and
    disjunction cases are explicit (disclosed in the manifest). -/
@[hol "cakeml/compiler/backend/proofs/backend_itreeProofScript.sml"
  "extend_no_oom" 173]
theorem holExtendNoOom (exact : Bool) (behaviours : BehaviourSetHOL)
    (behaviour : HolBehaviour)
    (h : extendWithResourceLimitPrimeHOL exact behaviours behaviour ∧
      ∀ io : List HolIoEvent, behaviour ≠ .terminate .resourceLimitHit io) :
    behaviours behaviour := by
  rcases h with ⟨hext, hnot⟩
  unfold extendWithResourceLimitPrimeHOL at hext
  cases exact with
  | true => exact hext
  | false =>
      unfold extendWithResourceLimitHOL at hext
      rcases hext with hb | ⟨events, outcome, complete, hb, _, _⟩ |
          ⟨events, trace, hb, _, _⟩
      · exact hb
      · exact False.elim (hnot events hb)
      · exact False.elim (hnot events hb)


private theorem holEval_ret_ne_finalFFI {width : Nat} [NeZero width]
    {state projection : Type}
    (mc : MachineConfig width state projection) (ms : state)
    (p : TargetItreeEvent) (out : HolFfiOutcome) :
    holEval (mc, ms) ≠ .ret (TargetItreeResult.finalFFI p out) := by
  intro h
  rw [holEval_alt_def] at h
  cases hopt : holOptionSome (fun k : Nat =>
      ∀ (mc' : MachineConfig width state projection) (ms' : state),
        holEvalTo' k mc ms ≠ (.div, mc', ms')) with
  | none =>
      simp only [hopt] at h
      cases h
  | some k =>
      simp only [hopt] at h
      rcases hres : holEvalTo' k mc ms with ⟨tree, mc', ms'⟩
      rw [hres] at h
      simp only at h
      exact holEvalTo'_Ret_FinalFFI k mc ms p out mc' ms' (by rw [hres, h])

/-- HOL `ffi_invariant_itree_of`
    (`backend_itreeProofScript.sml:146-155`).  HOL's proof is 6 lines; this
    port is 54 lines (45 own + 9 helpers, about 9x) because the coinduction
    relation and holInterp step cases are explicit (disclosed in the manifest). -/
@[hol "cakeml/compiler/backend/proofs/backend_itreeProofScript.sml"
  "ffi_invariant_itree_of" 146]
theorem holFfiInvariant_itreeOf {σ : Type} (st : State σ) (env : SemEnv Value)
    (prog : List Dec) :
    HolFfiInvariant ItreeResult.finalFFI (holItreeOf st env prog) := by
  have hinterp : ∀ (env : SemEnv Value) (e : DstepResult),
      HolFfiInvariant ItreeResult.finalFFI (holInterp env e) := by
    intro env e
    refine HolFfiInvariant_coind (f := ItreeResult.finalFFI)
      (R := fun t => ∃ (env : SemEnv Value) (e : DstepResult),
        t = holInterp env e) ?_ _ ⟨env, e, rfl⟩
    intro t ht
    rcases ht with ⟨env, e, rfl⟩
    rw [holInterpEq]
    cases hs : holStepUntilHalt env e with
    | ret =>
        exact Or.inl ⟨.termination, rfl,
          by
            intro ev input h
            cases h⟩
    | err =>
        exact Or.inl ⟨.error, rfl,
          by
            intro ev input h
            cases h⟩
    | div =>
        exact Or.inr (Or.inl rfl)
    | act dst ev locs p dcs =>
        rcases ev with ⟨s, ws1, ws2, k, env', cs⟩
        refine Or.inr (Or.inr ⟨(s, ws1, ws2),
          (fun a =>
            match a with
            | .inl x => holDivTreeRet (.finalFFI (s, ws1, ws2) x)
            | .inr y =>
                if ws2.length = y.length then
                  holInterp env
                    (.dstep { dst with refs := dst.refs.set k (.w8array y) }
                      (.expVal env' (.val (.conv none [])) cs locs p) dcs)
                else holDivTreeRet (.finalFFI (s, ws1, ws2) .failed)),
          rfl, ?_, ?_, ?_⟩)
        · intro outcome
          rfl
        · intro input hne
          have hlen : ¬ ws2.length = input.length := fun h => hne h.symm
          simp only [hlen, ite_false]
        · intro input hlen
          simp only [hlen, ite_true]
          exact ⟨env, .dstep { dst with refs := dst.refs.set k (.w8array input) }
            (.expVal env' (.val (.conv none [])) cs locs p) dcs, rfl⟩
  exact hinterp env (.dstep (holDstateOf st) (.decl (.dlocal [] prog)) [])

/-- HOL `ffi_invariant_machine_sem_itree`
    (`backend_itreeProofScript.sml:157-171`).  HOL's proof is 11 lines; this
    port is 57 lines (34 own + 23 helpers, about 5.2x) because the coinduction
    relation, holEval helper, and step cases are explicit (disclosed in the
    manifest). -/
@[hol "cakeml/compiler/backend/proofs/backend_itreeProofScript.sml"
  "ffi_invariant_machine_sem_itree" 157 (words_as_type_indexed_bitvec)]
theorem holFfiInvariant_machineSemItree {width : Nat} [NeZero width]
    {state projection : Type}
    (mc : MachineConfig width state projection) (ms : state) :
    HolFfiInvariant TargetItreeResult.finalFFI (holMachineSemItree (mc, ms)) := by
  refine HolFfiInvariant_coind (f := TargetItreeResult.finalFFI)
    (R := fun t => ∃ (mc : MachineConfig width state projection) (ms : state),
      t = holMachineSemItree (mc, ms)) ?_ _ ⟨mc, ms, rfl⟩
  intro t ht
  rcases ht with ⟨mc, ms, rfl⟩
  rw [holMachineSemItree_expand]
  cases hEval : holEval (mc, ms) with
  | ret r =>
      refine Or.inl ⟨r, rfl, ?_⟩
      intro ev input h
      exact holEval_ret_ne_finalFFI mc ms ev input (by rw [hEval, h])
  | div =>
      exact Or.inr (Or.inl rfl)
  | vis ev f =>
      rcases ev with ⟨s, ws1, ws2⟩
      refine Or.inr (Or.inr ⟨(s, ws1, ws2),
        (fun a =>
          match a with
          | .inl x =>
              holDivTreeRet (TargetItreeResult.finalFFI (s, ws1, ws2) x)
          | .inr y =>
              if ws2.length = y.length then holMachineSemItree (f y)
              else holDivTreeRet
                (TargetItreeResult.finalFFI (s, ws1, ws2) .failed)),
        rfl, ?_, ?_, ?_⟩)
      · intro outcome
        rfl
      · intro input hne
        have hlen : ¬ ws2.length = input.length := fun h => hne h.symm
        simp only [hlen, ite_false]
      · intro input hlen
        simp only [hlen, ite_true]
        rcases hfi : f input with ⟨mc', ms'⟩
        exact ⟨mc', ms', rfl⟩

/-- Successor `tracePrefix` equation for a `Vis` tree, a proof helper, not a
    separate HOL declaration. -/
theorem tracePrefix_succ_vis_backend {σ ρ : Type} [Nonempty ρ]
    (n : Nat) (oracle : HolOracle σ) (ffiSt : σ)
    (s : HolFfiName) (conf ws : List (BitVec 8))
    (f : HolFfiOutcome ⊕ List (BitVec 8) →
      HolDivItree (HolFfiOutcome ⊕ List (BitVec 8)) AltSemantics.FfiEvent ρ) :
    tracePrefix (n + 1) (oracle, ffiSt)
      (holDivVis (s, conf, ws) f) =
      match oracle s ffiSt conf ws with
      | .ret ffiSt' ws' =>
          let p := tracePrefix n (oracle, ffiSt') (f (.inr ws'))
          if ws.length ≠ ws'.length then p
          else ({ name := s, configuration := conf,
                  bytes := ws.zip ws' } :: p.1, p.2)
      | .final outcome => tracePrefix n (oracle, ffiSt) (f (.inl outcome)) := by
  conv_lhs => unfold tracePrefix
  rfl

/-- Successor `tracePrefix` equation for a returned value, a proof helper, not a
    separate HOL declaration. -/
theorem tracePrefix_succ_ret_backend {σ ρ : Type} [Nonempty ρ]
    (n : Nat) (oracle : HolOracle σ) (ffiSt : σ) (r : ρ) :
    tracePrefix (n + 1) (oracle, ffiSt)
      (holDivTreeRet (α := HolFfiOutcome ⊕ List (BitVec 8))
        (ε := AltSemantics.FfiEvent) (ρ := ρ) r) = ([], some r) := by
  conv_lhs => unfold tracePrefix
  simp [holDivRet_rep_nil]

/-- Successor `tracePrefix` equation for divergence, a proof helper, not a
    separate HOL declaration. -/
theorem tracePrefix_succ_div_backend {σ ρ : Type} [Nonempty ρ]
    (n : Nat) (oracle : HolOracle σ) (ffiSt : σ) :
    tracePrefix (n + 1) (oracle, ffiSt)
      (holDivDiv (α := HolFfiOutcome ⊕ List (BitVec 8))
        (ε := AltSemantics.FfiEvent) (ρ := ρ)) = ([], none) := by
  conv_lhs => unfold tracePrefix
  simp [holDivDiv_rep_nil]

private theorem tracePrefix_listOracle_nil {ρ : Type} [Nonempty ρ]
    (n : Nat) (e : AltSemantics.FfiEvent)
    (f : HolFfiOutcome ⊕ List (BitVec 8) →
      HolDivItree (HolFfiOutcome ⊕ List (BitVec 8)) AltSemantics.FfiEvent ρ) :
    tracePrefix (n + 1) (holListOracle, ([] : List (HolFfiOutcome ⊕ List (BitVec 8))))
        (holDivVis e f) =
      tracePrefix n (holListOracle, []) (f (.inl .diverged)) := by
  rw [tracePrefix_succ_vis_backend]
  rfl

private theorem tracePrefix_listOracle_inl {ρ : Type} [Nonempty ρ]
    (n : Nat) (out : HolFfiOutcome)
    (xs : List (HolFfiOutcome ⊕ List (BitVec 8)))
    (e : AltSemantics.FfiEvent)
    (f : HolFfiOutcome ⊕ List (BitVec 8) →
      HolDivItree (HolFfiOutcome ⊕ List (BitVec 8)) AltSemantics.FfiEvent ρ) :
    tracePrefix (n + 1) (holListOracle, (.inl out :: xs : List (HolFfiOutcome ⊕ List (BitVec 8))))
        (holDivVis e f) =
      tracePrefix n (holListOracle, .inl out :: xs) (f (.inl out)) := by
  rw [tracePrefix_succ_vis_backend]
  rfl

private theorem tracePrefix_listOracle_inr {ρ : Type} [Nonempty ρ]
    (n : Nat) (ws1 : List (BitVec 8))
    (xs : List (HolFfiOutcome ⊕ List (BitVec 8)))
    (e : AltSemantics.FfiEvent)
    (f : HolFfiOutcome ⊕ List (BitVec 8) →
      HolDivItree (HolFfiOutcome ⊕ List (BitVec 8)) AltSemantics.FfiEvent ρ) :
    tracePrefix (n + 1) (holListOracle, (.inr ws1 :: xs : List (HolFfiOutcome ⊕ List (BitVec 8))))
        (holDivVis e f) =
      let p := tracePrefix n (holListOracle, xs) (f (.inr ws1))
      if e.2.2.length ≠ ws1.length then p
      else ({ name := e.1, configuration := e.2.1,
              bytes := e.2.2.zip ws1 } :: p.1, p.2) := by
  rw [tracePrefix_succ_vis_backend]
  rfl

private theorem tracePrefix_succ_vis_inl {ρ : Type} [Nonempty ρ]
    (n : Nat) (out : HolFfiOutcome)
    (xs : List (HolFfiOutcome ⊕ List (BitVec 8)))
    (e : AltSemantics.FfiEvent)
    (f : HolFfiOutcome ⊕ List (BitVec 8) →
      HolDivItree (HolFfiOutcome ⊕ List (BitVec 8)) AltSemantics.FfiEvent ρ) :
    tracePrefix (n + 1) (holListOracle, .inl out :: xs) (holDivVis e f) =
      tracePrefix n (holListOracle, .inl out :: xs) (f (.inl out)) := by
  rw [tracePrefix_listOracle_inl]

/-- `tracePrefix` for a list-oracle byte mismatch on `Vis`, a proof helper, not a
    separate HOL declaration. -/
theorem tracePrefix_succ_vis_inr_mismatch {ρ : Type} [Nonempty ρ]
    (n : Nat) (ws1 : List (BitVec 8))
    (xs : List (HolFfiOutcome ⊕ List (BitVec 8)))
    (e : AltSemantics.FfiEvent)
    (f : HolFfiOutcome ⊕ List (BitVec 8) →
      HolDivItree (HolFfiOutcome ⊕ List (BitVec 8)) AltSemantics.FfiEvent ρ)
    (hne : e.2.2.length ≠ ws1.length) :
    tracePrefix (n + 1) (holListOracle, .inr ws1 :: xs) (holDivVis e f) =
      tracePrefix n (holListOracle, xs) (f (.inr ws1)) := by
  rw [tracePrefix_listOracle_inr]
  simp only [ite_eq_left hne]

/-- `tracePrefix` for a list-oracle byte match on `Vis`, a proof helper, not a
    separate HOL declaration. -/
theorem tracePrefix_succ_vis_inr_match {ρ : Type} [Nonempty ρ]
    (n : Nat) (ws1 : List (BitVec 8))
    (xs : List (HolFfiOutcome ⊕ List (BitVec 8)))
    (e : AltSemantics.FfiEvent)
    (f : HolFfiOutcome ⊕ List (BitVec 8) →
      HolDivItree (HolFfiOutcome ⊕ List (BitVec 8)) AltSemantics.FfiEvent ρ)
    (hlen : e.2.2.length = ws1.length) :
    tracePrefix (n + 1) (holListOracle, .inr ws1 :: xs) (holDivVis e f) =
      (({ name := e.1, configuration := e.2.1,
          bytes := e.2.2.zip ws1 } : HolIoEvent) ::
          (tracePrefix n (holListOracle, xs) (f (.inr ws1))).1,
        (tracePrefix n (holListOracle, xs) (f (.inr ws1))).2) := by
  rw [tracePrefix_listOracle_inr]
  have hnot : ¬ e.2.2.length ≠ ws1.length := by
    simp [hlen]
  simp only [ite_eq_right hnot]

/-- One-step `tracePrefix` for a returned value, a proof helper, not a separate
    HOL declaration. -/
theorem tracePrefix_one_ret {σ ρ : Type} [Nonempty ρ]
    (oracle : HolOracle σ) (ffiSt : σ) (r : ρ) :
    tracePrefix 1 (oracle, ffiSt)
      (holDivTreeRet (α := HolFfiOutcome ⊕ List (BitVec 8))
        (ε := AltSemantics.FfiEvent) (ρ := ρ) r) = ([], some r) := by
  simpa using tracePrefix_succ_ret_backend (σ := σ) (ρ := ρ) 0 oracle ffiSt r

private theorem tracePrefix_two_ret {σ ρ : Type} [Nonempty ρ]
    (oracle : HolOracle σ) (ffiSt : σ) (r : ρ) :
    tracePrefix 2 (oracle, ffiSt)
      (holDivTreeRet (α := HolFfiOutcome ⊕ List (BitVec 8))
        (ε := AltSemantics.FfiEvent) (ρ := ρ) r) = ([], some r) := by
  simpa using tracePrefix_succ_ret_backend (σ := σ) (ρ := ρ) 1 oracle ffiSt r

private theorem tracePrefix_one_div {σ ρ : Type} [Nonempty ρ]
    (oracle : HolOracle σ) (ffiSt : σ) :
    tracePrefix 1 (oracle, ffiSt)
      (holDivDiv (α := HolFfiOutcome ⊕ List (BitVec 8))
        (ε := AltSemantics.FfiEvent) (ρ := ρ)) = ([], none) := by
  simpa using tracePrefix_succ_div_backend (σ := σ) (ρ := ρ) 0 oracle ffiSt

private theorem tracePrefix_two_div {σ ρ : Type} [Nonempty ρ]
    (oracle : HolOracle σ) (ffiSt : σ) :
    tracePrefix 2 (oracle, ffiSt)
      (holDivDiv (α := HolFfiOutcome ⊕ List (BitVec 8))
        (ε := AltSemantics.FfiEvent) (ρ := ρ)) = ([], none) := by
  simpa using tracePrefix_succ_div_backend (σ := σ) (ρ := ρ) 1 oracle ffiSt

private theorem tracePrefix_one_vis_nil {ρ : Type} [Nonempty ρ]
    (e : AltSemantics.FfiEvent)
    (f : HolFfiOutcome ⊕ List (BitVec 8) →
      HolDivItree (HolFfiOutcome ⊕ List (BitVec 8)) AltSemantics.FfiEvent ρ) :
    tracePrefix 1 (holListOracle,
        ([] : List (HolFfiOutcome ⊕ List (BitVec 8))))
      (holDivVis e f) = ([], none) := by
  rw [show (1 : Nat) = 0 + 1 from rfl]
  rw [tracePrefix_listOracle_nil]
  rfl

private theorem tracePrefix_one_vis_inl {ρ : Type} [Nonempty ρ]
    (out : HolFfiOutcome)
    (xs : List (HolFfiOutcome ⊕ List (BitVec 8)))
    (e : AltSemantics.FfiEvent)
    (f : HolFfiOutcome ⊕ List (BitVec 8) →
      HolDivItree (HolFfiOutcome ⊕ List (BitVec 8)) AltSemantics.FfiEvent ρ) :
    tracePrefix 1 (holListOracle, .inl out :: xs)
      (holDivVis e f) = ([], none) := by
  rw [show (1 : Nat) = 0 + 1 from rfl]
  rw [tracePrefix_listOracle_inl]
  rfl

private theorem tracePrefix_one_vis_inr_mismatch {ρ : Type} [Nonempty ρ]
    (ws1 : List (BitVec 8))
    (xs : List (HolFfiOutcome ⊕ List (BitVec 8)))
    (e : AltSemantics.FfiEvent)
    (f : HolFfiOutcome ⊕ List (BitVec 8) →
      HolDivItree (HolFfiOutcome ⊕ List (BitVec 8)) AltSemantics.FfiEvent ρ)
    (hne : e.2.2.length ≠ ws1.length) :
    tracePrefix 1 (holListOracle, .inr ws1 :: xs)
      (holDivVis e f) = ([], none) := by
  simpa [tracePrefix, ite_eq_left hne] using
    tracePrefix_listOracle_inr (ρ := ρ) 0 ws1 xs e f

/-- One-step `tracePrefix` for a matching list-oracle `Vis`, a proof helper, not
    a separate HOL declaration. -/
theorem tracePrefix_one_vis_inr_match {ρ : Type} [Nonempty ρ]
    (ws1 : List (BitVec 8))
    (xs : List (HolFfiOutcome ⊕ List (BitVec 8)))
    (e : AltSemantics.FfiEvent)
    (f : HolFfiOutcome ⊕ List (BitVec 8) →
      HolDivItree (HolFfiOutcome ⊕ List (BitVec 8)) AltSemantics.FfiEvent ρ)
    (hlen : e.2.2.length = ws1.length) :
    tracePrefix 1 (holListOracle, .inr ws1 :: xs)
      (holDivVis e f) =
      ([{ name := e.1, configuration := e.2.1,
          bytes := e.2.2.zip ws1 }], none) := by
   simpa [tracePrefix, hlen] using
    tracePrefix_listOracle_inr (ρ := ρ) 0 ws1 xs e f

private theorem tracePrefix_two_vis_nil {ρ : Type} [Nonempty ρ]
    (e : AltSemantics.FfiEvent)
    (f : HolFfiOutcome ⊕ List (BitVec 8) →
      HolDivItree (HolFfiOutcome ⊕ List (BitVec 8)) AltSemantics.FfiEvent ρ)
    (r : ρ) (h : f (.inl .diverged) = holDivTreeRet r) :
    tracePrefix 2 (holListOracle,
        ([] : List (HolFfiOutcome ⊕ List (BitVec 8))))
      (holDivVis e f) = ([], some r) := by
  rw [show (2 : Nat) = 1 + 1 from rfl]
  rw [tracePrefix_listOracle_nil]
  rw [h]
  rw [tracePrefix_one_ret]

private theorem tracePrefix_two_vis_inl {ρ : Type} [Nonempty ρ]
    (out : HolFfiOutcome)
    (xs : List (HolFfiOutcome ⊕ List (BitVec 8)))
    (e : AltSemantics.FfiEvent)
    (f : HolFfiOutcome ⊕ List (BitVec 8) →
      HolDivItree (HolFfiOutcome ⊕ List (BitVec 8)) AltSemantics.FfiEvent ρ)
    (r : ρ) (h : f (.inl out) = holDivTreeRet r) :
    tracePrefix 2 (holListOracle, .inl out :: xs) (holDivVis e f) =
      ([], some r) := by
  rw [show (2 : Nat) = 1 + 1 from rfl]
  rw [tracePrefix_listOracle_inl]
  rw [h]
  rw [tracePrefix_one_ret]

private theorem tracePrefix_two_vis_inr_mismatch {ρ : Type} [Nonempty ρ]
    (ws1 : List (BitVec 8))
    (xs : List (HolFfiOutcome ⊕ List (BitVec 8)))
    (e : AltSemantics.FfiEvent)
    (f : HolFfiOutcome ⊕ List (BitVec 8) →
      HolDivItree (HolFfiOutcome ⊕ List (BitVec 8)) AltSemantics.FfiEvent ρ)
    (r : ρ) (hchild : f (.inr ws1) = holDivTreeRet r)
    (hne : e.2.2.length ≠ ws1.length) :
    tracePrefix 2 (holListOracle, .inr ws1 :: xs) (holDivVis e f) =
      ([], some r) := by
  rw [show (2 : Nat) = 1 + 1 from rfl]
  rw [tracePrefix_listOracle_inr]
  rw [hchild]
  rw [tracePrefix_one_ret]
  rw [ite_eq_left hne]

/-- HOL `trace_rel_prefix` (`backend_itreeProofScript.sml:117`). -/
@[hol "cakeml/compiler/backend/proofs/backend_itreeProofScript.sml"
  "trace_rel_prefix" 117]
theorem holTraceRel_prefix {α : Type} (exact : Bool)
    (a : List α × Option ItreeResult)
    (b : List α × Option TargetItreeResult)
    (h : HolTraceRel exact a b) : b.1 <+: a.1 := by
  cases h with
  | none => exact List.prefix_refl _
  | termination => exact List.prefix_refl _
  | finalFFI => exact List.prefix_refl _
  | outOfMemory _ _ _ hprefix => exact hprefix

private theorem holTraceRel_target_none {α : Type} {exact : Bool}
    {ioL ioR : List α} {resL : Option ItreeResult}
    (h : HolTraceRel exact (ioL, resL) (ioR, none)) :
    resL = none ∧ ioL = ioR := by
  cases h with
  | none => exact ⟨rfl, rfl⟩

private theorem holTraceRel_target_termination {α : Type} {exact : Bool}
    {ioL ioR : List α} {resL : Option ItreeResult}
    (h : HolTraceRel exact (ioL, resL) (ioR, some .termination)) :
    resL = some .termination ∧ ioL = ioR := by
  cases h with
  | termination => exact ⟨rfl, rfl⟩

private theorem holTraceRel_target_finalFFI {α : Type} {exact : Bool}
    {ioL ioR : List α} {resL : Option ItreeResult}
    {e : AltSemantics.FfiEvent} {r : HolFfiOutcome}
    (h : HolTraceRel exact (ioL, resL) (ioR, some (.finalFFI e r))) :
    resL = some (.finalFFI e r) ∧ ioL = ioR := by
  cases h with
  | finalFFI => exact ⟨rfl, rfl⟩

private theorem holTraceRel_target_outOfMemory {α : Type} {exact : Bool}
    {ioL ioR : List α} {resL : Option ItreeResult}
    (h : HolTraceRel exact (ioL, resL) (ioR, some .outOfMemory)) :
    exact = false ∧ ioR <+: ioL := by
  cases h with
  | outOfMemory => exact ⟨rfl, by assumption⟩

private theorem holTraceRel_target_error {α : Type} {exact : Bool}
    {ioL ioR : List α} {resL : Option ItreeResult}
    (h : HolTraceRel exact (ioL, resL) (ioR, some .error)) : False := by
  cases h

private theorem list_singleton_eq {α : Type} {a b : α}
    (h : [a] = [b]) : a = b := by
  cases h
  rfl

private theorem prod3_eq {A B C : Type} {x y : A × B × C}
    (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) (h3 : x.2.2 = y.2.2) :
    x = y := by
  rcases x with ⟨a, b, c⟩
  rcases y with ⟨a', b', c'⟩
  rcases h1 with rfl
  rcases h2 with rfl
  rcases h3 with rfl
  rfl

private theorem tracePrefix_one_vis_state_res_none {ρ : Type} [Nonempty ρ]
    (x : HolFfiOutcome ⊕ List (BitVec 8))
    (xs : List (HolFfiOutcome ⊕ List (BitVec 8)))
    (e : AltSemantics.FfiEvent)
    (f : HolFfiOutcome ⊕ List (BitVec 8) →
      HolDivItree (HolFfiOutcome ⊕ List (BitVec 8)) AltSemantics.FfiEvent ρ) :
    ∃ io : List HolIoEvent,
      tracePrefix 1 (holListOracle, x :: xs) (holDivVis e f) = (io, none) := by
  cases x with
  | inl out =>
      exact ⟨[], tracePrefix_one_vis_inl out xs e f⟩
  | inr ws1 =>
      by_cases hlen : e.2.2.length = ws1.length
      · let ev : HolIoEvent :=
          { name := e.1, configuration := e.2.1, bytes := e.2.2.zip ws1 }
        exact ⟨[ev], tracePrefix_one_vis_inr_match ws1 xs e f hlen⟩
      · exact ⟨[], tracePrefix_one_vis_inr_mismatch ws1 xs e f hlen⟩

private theorem holSameUpToOom_finalFFI_backend {α : Type} (exact : Bool)
    (ys : List α) (e : AltSemantics.FfiEvent) (r : HolFfiOutcome) :
    holSameUpToOom exact
      (holDivTreeRet (α := α) (ε := AltSemantics.FfiEvent) (ρ := ItreeResult)
        (ItreeResult.finalFFI e r))
      (holDivTreeRet (α := α) (ε := AltSemantics.FfiEvent)
        (ρ := TargetItreeResult) (TargetItreeResult.finalFFI e r)) ys := by
  cases ys with
  | nil =>
      unfold holSameUpToOom
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, r, rfl, rfl⟩))))
  | cons y ys =>
      unfold holSameUpToOom
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, r, rfl, rfl⟩))))

/-- HOL `safe_itree_trace_prefix_Error`
    (`backend_itreeProofScript.sml:182-206`).  HOL's proof is 15 lines; this
    port is 44 lines (about 2.9x) because the induction, convention case
    splits, and oracle trace equation are explicit (disclosed in the manifest). -/
@[hol "cakeml/compiler/backend/proofs/backend_itreeProofScript.sml"
  "safe_itree_trace_prefix_Error" 182]
theorem holSafeItree_tracePrefix_Error {σ : Type} (n : Nat)
    (P : HolFfiOutcome ⊕ List (BitVec 8) → Bool)
    (ffi : HolOracle σ × σ) (io : List HolIoEvent)
    (t : HolDivItree (HolFfiOutcome ⊕ List (BitVec 8)) AltSemantics.FfiEvent
      ItreeResult)
    (h : HolFfiRespectsConvention P ffi ∧ HolSafeItree P t) :
    tracePrefix n ffi t ≠ (io, some .error) := by
  revert ffi io t
  induction n with
  | zero =>
      intro ffi io t h
      simp [tracePrefix]
  | succ n ih =>
      intro ffi io t h
      rcases h with ⟨hconv, hsafe⟩
      rcases ffi with ⟨oracle, ffiSt⟩
      have hs := (holSafeItree_cases P t).mp hsafe
      rcases hs with ht | ⟨ev, out, ht⟩ | ht | ⟨ev, rest, ht, hrest⟩
      · subst t
        simp [tracePrefix, holDivRet_rep_nil]
      · subst t
        simp [tracePrefix, holDivRet_rep_nil]
      · subst t
        simp [tracePrefix, holDivDiv_rep_nil]
      · subst t
        rcases ev with ⟨s, conf, ws⟩
        rw [tracePrefix_succ_vis_backend]
        cases hor : oracle s ffiSt conf ws with
        | ret ffiSt' ws' =>
            have hspec := (HolFfiRespectsConvention_cases P (oracle, ffiSt)).mp hconv
            have hret := (hspec s conf ws ffiSt' ws' HolFfiOutcome.failed).1 hor
            have hrestSafe : HolSafeItree P (rest (.inr ws')) :=
              hrest (.inr ws') hret.1
            intro heq
            rcases hinner : tracePrefix n (oracle, ffiSt') (rest (.inr ws')) with
              ⟨io0, res0⟩
            have hne := ih (oracle, ffiSt') io0 (rest (.inr ws'))
              ⟨hret.2, hrestSafe⟩
            simp only [hinner] at heq
            by_cases hlen : ws.length ≠ ws'.length
            · simp only [ite_eq_left hlen, Prod.mk.injEq] at heq
              exact hne (by rw [hinner, heq.2])
            · simp only [ite_eq_right hlen, Prod.mk.injEq] at heq
              exact hne (by rw [hinner, heq.2])
        | final outcome =>
            have hspec := (HolFfiRespectsConvention_cases P (oracle, ffiSt)).mp hconv
            have hfin := (hspec s conf ws ffiSt [] outcome).2 hor
            have hrestSafe : HolSafeItree P (rest (.inl outcome)) :=
              hrest (.inl outcome) hfin
            exact ih (oracle, ffiSt) io (rest (.inl outcome))
              ⟨hconv, hrestSafe⟩

/-- HOL `trace_rel_IMP_bisimilar_up_to_oom`
    (`backend_itreeProofScript.sml:208-305`).  HOL's proof is 87 lines; this
    port is 539 lines (453 own + 86 helpers, about 6.2x) because the
    trace-prefix equations for the path-function carrier and the list-oracle
    state cases are explicit (disclosed in the manifest). -/
@[hol "cakeml/compiler/backend/proofs/backend_itreeProofScript.sml"
  "trace_rel_IMP_bisimilar_up_to_oom" 208]
theorem holTraceRel_IMP_bisimilarUpToOom (exact : Bool)
    (ffiSt : List (HolFfiOutcome ⊕ List (BitVec 8)))
    (src : HolDivItree (HolFfiOutcome ⊕ List (BitVec 8))
      AltSemantics.FfiEvent ItreeResult)
    (trgt : HolDivItree (HolFfiOutcome ⊕ List (BitVec 8))
      AltSemantics.FfiEvent TargetItreeResult)
    (P : HolFfiOutcome ⊕ List (BitVec 8) → Bool)
    (h : HolFfiInvariant ItreeResult.finalFFI src ∧
      HolFfiInvariant TargetItreeResult.finalFFI trgt ∧
      ffiSt.all P = true ∧
      ∀ n : Nat, HolTraceRel exact
        (tracePrefix n (holListOracle, ffiSt) src)
        (tracePrefix n (holListOracle, ffiSt) trgt)) :
    holSameUpToOom exact src trgt ffiSt := by
  revert src trgt
  induction ffiSt with
  | nil =>
      intro src trgt h
      rcases h with ⟨hIsrc, hItrgt, _hAll, hTrace⟩
      by_cases hout : trgt = holDivTreeRet (TargetItreeResult.outOfMemory)
      · subst trgt
        have htr := hTrace 1
        rw [tracePrefix_one_ret] at htr
        have hfalse := (holTraceRel_target_outOfMemory htr).1
        unfold holSameUpToOom
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hfalse, rfl⟩)))
      · unfold holSameUpToOom
        rcases holDivItree_cases src with ⟨r, rfl⟩ | rfl | ⟨e, f, rfl⟩
        · have hSrcRet := (holFfiInvariant_ret ItreeResult.finalFFI r).mp hIsrc
          cases r with
          | termination =>
              rcases holDivItree_cases trgt with ⟨t, rfl⟩ | rfl | ⟨e', g, rfl⟩
              · have hTrgRet :=
                  (holFfiInvariant_ret TargetItreeResult.finalFFI t).mp hItrgt
                cases t with
                | termination =>
                    exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                | outOfMemory =>
                    exact False.elim (hout rfl)
                | error =>
                    have htr := hTrace 1
                    rw [tracePrefix_one_ret] at htr
                    exact False.elim (holTraceRel_target_error htr)
                | finalFFI e' o' =>
                    exact False.elim (hTrgRet e' o' rfl)
              · have htr := hTrace 1
                rw [tracePrefix_one_ret] at htr
                rw [tracePrefix_one_div] at htr
                have hcontra := (holTraceRel_target_none htr).1
                cases hcontra
              · have htr := hTrace 1
                rw [tracePrefix_one_ret] at htr
                rw [tracePrefix_one_vis_nil] at htr
                have hcontra := (holTraceRel_target_none htr).1
                cases hcontra
          | error =>
              rcases holDivItree_cases trgt with ⟨t, rfl⟩ | rfl | ⟨e', g, rfl⟩
              · have hTrgRet :=
                  (holFfiInvariant_ret TargetItreeResult.finalFFI t).mp hItrgt
                cases t with
                | termination =>
                    have htr := hTrace 1
                    rw [tracePrefix_one_ret] at htr
                    have hcontra := (holTraceRel_target_termination htr).1
                    cases hcontra
                | outOfMemory =>
                    exact False.elim (hout rfl)
                | error =>
                    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
                | finalFFI e' o' =>
                    exact False.elim (hTrgRet e' o' rfl)
              · have htr := hTrace 1
                rw [tracePrefix_one_ret] at htr
                rw [tracePrefix_one_div] at htr
                have hcontra := (holTraceRel_target_none htr).1
                cases hcontra
              · have htr := hTrace 1
                rw [tracePrefix_one_ret] at htr
                rw [tracePrefix_one_vis_nil] at htr
                have hcontra := (holTraceRel_target_none htr).1
                cases hcontra
          | finalFFI e0 o0 =>
              exact False.elim (hSrcRet e0 o0 rfl)
        · rcases holDivItree_cases trgt with ⟨t, rfl⟩ | rfl | ⟨e', g, rfl⟩
          · have hTrgRet :=
              (holFfiInvariant_ret TargetItreeResult.finalFFI t).mp hItrgt
            cases t with
            | termination =>
                have htr := hTrace 1
                rw [tracePrefix_one_div] at htr
                rw [tracePrefix_one_ret] at htr
                have hcontra := (holTraceRel_target_termination htr).1
                cases hcontra
            | outOfMemory =>
                exact False.elim (hout rfl)
            | error =>
                have htr := hTrace 1
                rw [tracePrefix_one_div] at htr
                rw [tracePrefix_one_ret] at htr
                exact False.elim (holTraceRel_target_error htr)
            | finalFFI e' o' =>
                exact False.elim (hTrgRet e' o' rfl)
          · exact Or.inl ⟨rfl, rfl⟩
          · have hTrgVis :=
              (holFfiInvariant_vis TargetItreeResult.finalFFI e' g).mp hItrgt
            have hg := hTrgVis.1 .diverged
            have ht2 := tracePrefix_two_vis_nil (ρ := TargetItreeResult)
              e' g (TargetItreeResult.finalFFI e' .diverged) hg
            have hs2 := tracePrefix_two_div
              (σ := List (HolFfiOutcome ⊕ List (BitVec 8)))
              (ρ := ItreeResult) holListOracle []
            have htr2 := hTrace 2
            rw [hs2, ht2] at htr2
            have hcontra := (holTraceRel_target_finalFFI htr2).1
            cases hcontra
        · have hSrcVis :=
            (holFfiInvariant_vis ItreeResult.finalFFI e f).mp hIsrc
          rcases holDivItree_cases trgt with ⟨t, rfl⟩ | rfl | ⟨e', g, rfl⟩
          · have hTrgRet :=
              (holFfiInvariant_ret TargetItreeResult.finalFFI t).mp hItrgt
            have hs1 := tracePrefix_one_vis_nil (ρ := ItreeResult) e f
            cases t with
            | termination =>
                have htr := hTrace 1
                rw [hs1] at htr
                rw [tracePrefix_one_ret] at htr
                have hcontra := (holTraceRel_target_termination htr).1
                cases hcontra
            | outOfMemory =>
                exact False.elim (hout rfl)
            | error =>
                have htr := hTrace 1
                rw [hs1] at htr
                rw [tracePrefix_one_ret] at htr
                exact False.elim (holTraceRel_target_error htr)
            | finalFFI e' o' =>
                exact False.elim (hTrgRet e' o' rfl)
          · have hg := hSrcVis.1 .diverged
            have hs2 := tracePrefix_two_vis_nil (ρ := ItreeResult) e f
              (ItreeResult.finalFFI e .diverged) hg
            have ht2 := tracePrefix_two_div
              (σ := List (HolFfiOutcome ⊕ List (BitVec 8)))
              (ρ := TargetItreeResult) holListOracle []
            have htr2 := hTrace 2
            rw [hs2, ht2] at htr2
            have hcontra := (holTraceRel_target_none htr2).1
            cases hcontra
          · have hTrgVis :=
              (holFfiInvariant_vis TargetItreeResult.finalFFI e' g).mp hItrgt
            have hgS := hSrcVis.1 .diverged
            have hgT := hTrgVis.1 .diverged
            have hs2 := tracePrefix_two_vis_nil (ρ := ItreeResult) e f
              (ItreeResult.finalFFI e .diverged) hgS
            have ht2 := tracePrefix_two_vis_nil (ρ := TargetItreeResult)
              e' g (TargetItreeResult.finalFFI e' .diverged) hgT
            have htr2 := hTrace 2
            rw [hs2, ht2] at htr2
            have hres := (holTraceRel_target_finalFFI htr2).1
            have heq_ev : e = e' := by
              have hpair := Option.some.inj hres
              cases hpair
              rfl
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨e, f, g, rfl, ?_, trivial⟩))))
            rw [← heq_ev]
  | cons x xs ih =>
      intro src trgt h
      rcases h with ⟨hIsrc, hItrgt, hAll, hTrace⟩
      simp only [List.all_cons, Bool.and_eq_true] at hAll
      rcases hAll with ⟨hxP, hxsP⟩
      by_cases hout : trgt = holDivTreeRet (TargetItreeResult.outOfMemory)
      · subst trgt
        have htr := hTrace 1
        rw [tracePrefix_one_ret] at htr
        have hfalse := (holTraceRel_target_outOfMemory htr).1
        unfold holSameUpToOom
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hfalse, rfl⟩)))
      · unfold holSameUpToOom
        rcases holDivItree_cases src with ⟨r, rfl⟩ | rfl | ⟨e, f, rfl⟩
        · have hSrcRet := (holFfiInvariant_ret ItreeResult.finalFFI r).mp hIsrc
          cases r with
          | termination =>
              rcases holDivItree_cases trgt with ⟨t, rfl⟩ | rfl | ⟨e', g, rfl⟩
              · have hTrgRet :=
                  (holFfiInvariant_ret TargetItreeResult.finalFFI t).mp hItrgt
                cases t with
                | termination =>
                    exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                | outOfMemory =>
                    exact False.elim (hout rfl)
                | error =>
                    have htr := hTrace 1
                    rw [tracePrefix_one_ret] at htr
                    exact False.elim (holTraceRel_target_error htr)
                | finalFFI e' o' =>
                    exact False.elim (hTrgRet e' o' rfl)
              · have htr := hTrace 1
                rw [tracePrefix_one_ret] at htr
                rw [tracePrefix_one_div] at htr
                have hcontra := (holTraceRel_target_none htr).1
                cases hcontra
              · rcases tracePrefix_one_vis_state_res_none
                  (ρ := TargetItreeResult) x xs e' g with ⟨ioR, hEq⟩
                have htr := hTrace 1
                rw [tracePrefix_one_ret] at htr
                rw [hEq] at htr
                have hcontra := (holTraceRel_target_none htr).1
                cases hcontra
          | error =>
              rcases holDivItree_cases trgt with ⟨t, rfl⟩ | rfl | ⟨e', g, rfl⟩
              · have hTrgRet :=
                  (holFfiInvariant_ret TargetItreeResult.finalFFI t).mp hItrgt
                cases t with
                | termination =>
                    have htr := hTrace 1
                    rw [tracePrefix_one_ret] at htr
                    have hcontra := (holTraceRel_target_termination htr).1
                    cases hcontra
                | outOfMemory =>
                    exact False.elim (hout rfl)
                | error =>
                    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
                | finalFFI e' o' =>
                    exact False.elim (hTrgRet e' o' rfl)
              · have htr := hTrace 1
                rw [tracePrefix_one_ret] at htr
                rw [tracePrefix_one_div] at htr
                have hcontra := (holTraceRel_target_none htr).1
                cases hcontra
              · rcases tracePrefix_one_vis_state_res_none
                  (ρ := TargetItreeResult) x xs e' g with ⟨ioR, hEq⟩
                have htr := hTrace 1
                rw [tracePrefix_one_ret] at htr
                rw [hEq] at htr
                have hcontra := (holTraceRel_target_none htr).1
                cases hcontra
          | finalFFI e0 o0 =>
              exact False.elim (hSrcRet e0 o0 rfl)
        · rcases holDivItree_cases trgt with ⟨t, rfl⟩ | rfl | ⟨e', g, rfl⟩
          · have hTrgRet :=
              (holFfiInvariant_ret TargetItreeResult.finalFFI t).mp hItrgt
            cases t with
            | termination =>
                have htr := hTrace 1
                rw [tracePrefix_one_div] at htr
                rw [tracePrefix_one_ret] at htr
                have hcontra := (holTraceRel_target_termination htr).1
                cases hcontra
            | outOfMemory =>
                exact False.elim (hout rfl)
            | error =>
                have htr := hTrace 1
                rw [tracePrefix_one_div] at htr
                rw [tracePrefix_one_ret] at htr
                exact False.elim (holTraceRel_target_error htr)
            | finalFFI e' o' =>
                exact False.elim (hTrgRet e' o' rfl)
          · exact Or.inl ⟨rfl, rfl⟩
          · have hTrgVis :=
              (holFfiInvariant_vis TargetItreeResult.finalFFI e' g).mp hItrgt
            cases x with
            | inl out =>
                have hg := hTrgVis.1 out
                have ht2 := tracePrefix_two_vis_inl (ρ := TargetItreeResult)
                  out xs e' g (TargetItreeResult.finalFFI e' out) hg
                have hs2 := tracePrefix_two_div
                  (σ := List (HolFfiOutcome ⊕ List (BitVec 8)))
                  (ρ := ItreeResult) holListOracle (.inl out :: xs)
                have htr2 := hTrace 2
                rw [hs2, ht2] at htr2
                have hcontra := (holTraceRel_target_finalFFI htr2).1
                cases hcontra
            | inr ws1 =>
                by_cases hlen : e'.2.2.length = ws1.length
                · have ht1 := tracePrefix_one_vis_inr_match ws1 xs e' g hlen
                  have hs1 := tracePrefix_one_div
                    (σ := List (HolFfiOutcome ⊕ List (BitVec 8)))
                    (ρ := ItreeResult) holListOracle (.inr ws1 :: xs)
                  have htr1 := hTrace 1
                  rw [hs1, ht1] at htr1
                  cases htr1
                · have hne : e'.2.2.length ≠ ws1.length := hlen
                  have hne' : ws1.length ≠ e'.2.2.length := Ne.symm hne
                  have hchild := hTrgVis.2.1 ws1 hne'
                  have ht2 := tracePrefix_two_vis_inr_mismatch
                    (ρ := TargetItreeResult) ws1 xs e' g
                    (TargetItreeResult.finalFFI e' .failed) hchild hne
                  have hs2 := tracePrefix_two_div
                    (σ := List (HolFfiOutcome ⊕ List (BitVec 8)))
                    (ρ := ItreeResult) holListOracle (.inr ws1 :: xs)
                  have htr2 := hTrace 2
                  rw [hs2, ht2] at htr2
                  have hcontra := (holTraceRel_target_finalFFI htr2).1
                  cases hcontra
        · have hSrcVis :=
            (holFfiInvariant_vis ItreeResult.finalFFI e f).mp hIsrc
          rcases holDivItree_cases trgt with ⟨t, rfl⟩ | rfl | ⟨e', g, rfl⟩
          · have hTrgRet :=
              (holFfiInvariant_ret TargetItreeResult.finalFFI t).mp hItrgt
            rcases tracePrefix_one_vis_state_res_none
              (ρ := ItreeResult) x xs e f with ⟨ioS, hs1⟩
            cases t with
            | termination =>
                have htr := hTrace 1
                rw [hs1] at htr
                rw [tracePrefix_one_ret] at htr
                have hcontra := (holTraceRel_target_termination htr).1
                cases hcontra
            | outOfMemory =>
                exact False.elim (hout rfl)
            | error =>
                have htr := hTrace 1
                rw [hs1] at htr
                rw [tracePrefix_one_ret] at htr
                exact False.elim (holTraceRel_target_error htr)
            | finalFFI e' o' =>
                exact False.elim (hTrgRet e' o' rfl)
          · cases x with
            | inl out =>
                have hg := hSrcVis.1 out
                have hs2 := tracePrefix_two_vis_inl (ρ := ItreeResult)
                  out xs e f (ItreeResult.finalFFI e out) hg
                have ht2 := tracePrefix_two_div
                  (σ := List (HolFfiOutcome ⊕ List (BitVec 8)))
                  (ρ := TargetItreeResult) holListOracle (.inl out :: xs)
                have htr2 := hTrace 2
                rw [hs2, ht2] at htr2
                have hcontra := (holTraceRel_target_none htr2).1
                cases hcontra
            | inr ws1 =>
                by_cases hlen : e.2.2.length = ws1.length
                · have hs1 := tracePrefix_one_vis_inr_match ws1 xs e f hlen
                  have ht1 := tracePrefix_one_div
                    (σ := List (HolFfiOutcome ⊕ List (BitVec 8)))
                    (ρ := TargetItreeResult) holListOracle (.inr ws1 :: xs)
                  have htr1 := hTrace 1
                  rw [hs1, ht1] at htr1
                  cases htr1
                · have hne : e.2.2.length ≠ ws1.length := hlen
                  have hne' : ws1.length ≠ e.2.2.length := Ne.symm hne
                  have hchild := hSrcVis.2.1 ws1 hne'
                  have hs2 := tracePrefix_two_vis_inr_mismatch
                    (ρ := ItreeResult) ws1 xs e f
                    (ItreeResult.finalFFI e .failed) hchild hne
                  have ht2 := tracePrefix_two_div
                    (σ := List (HolFfiOutcome ⊕ List (BitVec 8)))
                    (ρ := TargetItreeResult) holListOracle (.inr ws1 :: xs)
                  have htr2 := hTrace 2
                  rw [hs2, ht2] at htr2
                  have hcontra := (holTraceRel_target_none htr2).1
                  cases hcontra
          · have hTrgVis :=
              (holFfiInvariant_vis TargetItreeResult.finalFFI e' g).mp hItrgt
            cases x with
            | inl out =>
                have hgS := hSrcVis.1 out
                have hgT := hTrgVis.1 out
                have hs2 := tracePrefix_two_vis_inl (ρ := ItreeResult)
                  out xs e f (ItreeResult.finalFFI e out) hgS
                have ht2 := tracePrefix_two_vis_inl (ρ := TargetItreeResult)
                  out xs e' g (TargetItreeResult.finalFFI e' out) hgT
                have htr2 := hTrace 2
                rw [hs2, ht2] at htr2
                have hres := (holTraceRel_target_finalFFI htr2).1
                have heq_ev : e = e' := by
                  have hpair := Option.some.inj hres
                  cases hpair
                  rfl
                have hchild :
                    holSameUpToOom exact (f (.inl out)) (g (.inl out)) xs := by
                  rw [hgS, hgT, ← heq_ev]
                  exact holSameUpToOom_finalFFI_backend exact xs e out
                refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨e, f, g, rfl, ?_, hchild⟩))))
                rw [← heq_ev]
            | inr ws1 =>
                by_cases hlenS : e.2.2.length = ws1.length
                · by_cases hlenT : e'.2.2.length = ws1.length
                  · have hs1 := tracePrefix_one_vis_inr_match ws1 xs e f hlenS
                    have ht1 := tracePrefix_one_vis_inr_match ws1 xs e' g hlenT
                    have htr1 := hTrace 1
                    rw [hs1, ht1] at htr1
                    have hioeq := (holTraceRel_target_none htr1).2
                    have hevEq := list_singleton_eq hioeq
                    have hname : e.1 = e'.1 := by
                      simpa using congrArg HolIoEvent.name hevEq
                    have hconf : e.2.1 = e'.2.1 := by
                      simpa using congrArg HolIoEvent.configuration hevEq
                    have hbytes : e.2.2.zip ws1 = e'.2.2.zip ws1 := by
                      simpa using congrArg HolIoEvent.bytes hevEq
                    have hws : e.2.2 = e'.2.2 :=
                      list_zip_inj_left e.2.2 e'.2.2 ws1 hlenS hlenT hbytes
                    have heq_ev : e = e' := prod3_eq hname hconf hws
                    have hchildTrace : ∀ n : Nat, HolTraceRel exact
                        (tracePrefix n (holListOracle, xs)
                          (f (.inr ws1)))
                        (tracePrefix n (holListOracle, xs)
                          (g (.inr ws1))) := by
                      intro n
                      rcases hS : tracePrefix n (holListOracle, xs)
                          (f (.inr ws1)) with ⟨ioS, resS⟩
                      rcases hT : tracePrefix n (holListOracle, xs)
                          (g (.inr ws1)) with ⟨ioT, resT⟩
                      have htr := hTrace (n + 1)
                      rw [tracePrefix_succ_vis_inr_match n ws1 xs e f hlenS]
                        at htr
                      rw [tracePrefix_succ_vis_inr_match n ws1 xs e' g hlenT]
                        at htr
                      rw [← heq_ev] at htr
                      simp only [hS, hT] at htr
                      have hcons := (holTraceRelCons exact
                        { name := e.1, configuration := e.2.1,
                          bytes := e.2.2.zip ws1 } ioS resS
                        { name := e.1, configuration := e.2.1,
                          bytes := e.2.2.zip ws1 } ioT resT).mp htr
                      exact hcons.2
                    have hchild :
                        holSameUpToOom exact (f (.inr ws1)) (g (.inr ws1)) xs :=
                      ih (f (.inr ws1)) (g (.inr ws1))
                        ⟨hSrcVis.2.2 ws1 hlenS.symm,
                          hTrgVis.2.2 ws1 hlenT.symm, hxsP, hchildTrace⟩
                    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      ⟨e, f, g, rfl, ?_, hchild⟩))))
                    rw [← heq_ev]
                  · have hs1 := tracePrefix_one_vis_inr_match ws1 xs e f hlenS
                    have hne : e'.2.2.length ≠ ws1.length := hlenT
                    have hne' : ws1.length ≠ e'.2.2.length := Ne.symm hne
                    have hchild := hTrgVis.2.1 ws1 hne'
                    have ht1 := tracePrefix_one_vis_inr_mismatch
                      ws1 xs e' g hne
                    have htr1 := hTrace 1
                    rw [hs1, ht1] at htr1
                    have hioeq := (holTraceRel_target_none htr1).2
                    cases hioeq
                · have hneS : e.2.2.length ≠ ws1.length := hlenS
                  have hneS' : ws1.length ≠ e.2.2.length := Ne.symm hneS
                  have hchildS := hSrcVis.2.1 ws1 hneS'
                  have hs1 := tracePrefix_one_vis_inr_mismatch ws1 xs e f hneS
                  by_cases hlenT : e'.2.2.length = ws1.length
                  · have ht1 := tracePrefix_one_vis_inr_match ws1 xs e' g hlenT
                    have htr1 := hTrace 1
                    rw [hs1, ht1] at htr1
                    have hioeq := (holTraceRel_target_none htr1).2
                    cases hioeq
                  · have hneT : e'.2.2.length ≠ ws1.length := hlenT
                    have hneT' : ws1.length ≠ e'.2.2.length := Ne.symm hneT
                    have hchildT := hTrgVis.2.1 ws1 hneT'
                    have hs2 := tracePrefix_two_vis_inr_mismatch
                      (ρ := ItreeResult) ws1 xs e f
                      (ItreeResult.finalFFI e .failed) hchildS hneS
                    have ht2 := tracePrefix_two_vis_inr_mismatch
                      (ρ := TargetItreeResult) ws1 xs e' g
                      (TargetItreeResult.finalFFI e' .failed) hchildT hneT
                    have htr2 := hTrace 2
                    rw [hs2, ht2] at htr2
                    have hres := (holTraceRel_target_finalFFI htr2).1
                    have heq_ev : e = e' := by
                      have hpair := Option.some.inj hres
                      cases hpair
                      rfl
                    have hchild :
                        holSameUpToOom exact (f (.inr ws1)) (g (.inr ws1)) xs := by
                      rw [hchildS, hchildT, ← heq_ev]
                      exact holSameUpToOom_finalFFI_backend exact xs e .failed
                    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      ⟨e, f, g, rfl, ?_, hchild⟩))))
                    rw [← heq_ev]

end Flapjack.Compiler.Backend.Proofs
