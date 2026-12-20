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

private theorem HolFfiRespectsConvention_cases {κ μ ν σ : Type}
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

/-- HOL `prune_eq_bisimilar_up_to_oom`
    (`backend_itreeProofScript.sml:84-100`).  The proof is longer than 2x HOL's
    proof because coinduction, Vis inversion, and list induction are explicit
    (disclosed in the manifest). -/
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

/-- HOL `trace_rel_CONS` (`backend_itreeProofScript.sml:123-129`).  The proof
    is longer than 2x HOL's proof because the indexed constructors and prefix
    case are inverted explicitly (disclosed in the manifest). -/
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

/-- HOL `extend_no_oom` (`backend_itreeProofScript.sml:173-180`).  The proof
    is slightly longer than 2x HOL's short proof because the flag and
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
  | none => simp only [hopt] at h; cases h
  | some k =>
      simp only [hopt] at h
      rcases hres : holEvalTo' k mc ms with ⟨tree, mc', ms'⟩
      rw [hres] at h
      simp only at h
      exact holEvalTo'_Ret_FinalFFI k mc ms p out mc' ms' (by rw [hres, h])

/-- HOL `ffi_invariant_itree_of`
    (`backend_itreeProofScript.sml:146-155`).  The proof is longer than 2x
    HOL's proof because the coinduction relation and holInterp step cases are
    explicit (disclosed in the manifest). -/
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
          by intro ev input h; cases h⟩
    | err =>
        exact Or.inl ⟨.error, rfl,
          by intro ev input h; cases h⟩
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
          simp only [hlen, if_false]
        · intro input hlen
          simp only [hlen, if_true]
          exact ⟨env, .dstep { dst with refs := dst.refs.set k (.w8array input) }
            (.expVal env' (.val (.conv none [])) cs locs p) dcs, rfl⟩
  exact hinterp env (.dstep (holDstateOf st) (.decl (.dlocal [] prog)) [])

/-- HOL `ffi_invariant_machine_sem_itree`
    (`backend_itreeProofScript.sml:157-171`).  The proof is longer than 2x
    HOL's proof because the coinduction relation, holEval helper, and step
    cases are explicit (disclosed in the manifest). -/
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
        simp only [hlen, if_false]
      · intro input hlen
        simp only [hlen, if_true]
        rcases hfi : f input with ⟨mc', ms'⟩
        exact ⟨mc', ms', rfl⟩

private theorem tracePrefix_succ_vis_backend {σ : Type} (n : Nat)
    (oracle : HolOracle σ) (ffiSt : σ)
    (s : HolFfiName) (conf ws : List (BitVec 8))
    (f : HolFfiOutcome ⊕ List (BitVec 8) →
      HolDivItree (HolFfiOutcome ⊕ List (BitVec 8)) AltSemantics.FfiEvent
        ItreeResult) :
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

/-- HOL `safe_itree_trace_prefix_Error`
    (`backend_itreeProofScript.sml:182-206`).  The proof is longer than 2x
    HOL's proof because the induction, convention case splits, and oracle trace
    equation are explicit (disclosed in the manifest). -/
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
            · simp only [if_pos hlen, Prod.mk.injEq] at heq
              exact hne (by rw [hinner, heq.2])
            · simp only [if_neg hlen, Prod.mk.injEq] at heq
              exact hne (by rw [hinner, heq.2])
        | final outcome =>
            have hspec := (HolFfiRespectsConvention_cases P (oracle, ffiSt)).mp hconv
            have hfin := (hspec s conf ws ffiSt [] outcome).2 hor
            have hrestSafe : HolSafeItree P (rest (.inl outcome)) :=
              hrest (.inl outcome) hfin
            exact ih (oracle, ffiSt) io (rest (.inl outcome))
              ⟨hconv, hrestSafe⟩

end Flapjack.Compiler.Backend.Proofs
