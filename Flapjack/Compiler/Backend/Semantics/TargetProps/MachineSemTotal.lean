module

public import Flapjack.Compiler.Backend.Semantics.TargetSem.MachineSem
public import Flapjack.Compiler.Backend.Semantics.TargetProps.EvaluateAddClockIoEventsMono
public import Flapjack.Misc.LprefixLub

@[expose] public section

/-!
# `targetPropsScript`: totality of the target machine semantics

Counterpart of `cakeml/compiler/backend/semantics/targetPropsScript.sml:1138-1166`.
-/

namespace Flapjack

/-- HOL `machine_sem_total` (`targetPropsScript.sml:1138-1166`): every target
    machine run has some behaviour.  The proof is longer than 2x HOL's proof
    because the tuple cases and the prefix-chain predicate conversion are
    explicit (disclosed in the manifest). -/
@[hol "cakeml/compiler/backend/semantics/targetPropsScript.sml"
  "machine_sem_total" 1138 (words_as_type_indexed_bitvec)]
theorem machineSemTotal {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (mc : MachineConfig width state projection) (st : HolFfiState σ) (ms : state) :
    ∃ b : HolBehaviour, machineSemHOL mc st ms b := by
  by_cases hterm : ∃ (k : Nat) (t : HolOutcome),
      (evaluateTargetHOL mc st k ms).1 = .halt t
  · rcases hterm with ⟨k, t, hk⟩
    rcases hEval : evaluateTargetHOL mc st k ms with ⟨r, ms', ffi'⟩
    simp only [hEval] at hk
    refine ⟨.terminate t ffi'.ioEvents, ?_⟩
    simp only [machineSemHOL]
    exact ⟨k, ms', ffi', by rw [hEval, hk], rfl⟩
  · by_cases herr : ∃ k : Nat, (evaluateTargetHOL mc st k ms).1 = .error
    · rcases herr with ⟨k, hk⟩
      refine ⟨.fail, ?_⟩
      simp only [machineSemHOL]
      exact ⟨k, hk⟩
    · have htimeout : ∀ k : Nat,
          ∃ ms' ffi', evaluateTargetHOL mc st k ms = (.timeOut, ms', ffi') := by
        intro k
        rcases hEval : evaluateTargetHOL mc st k ms with ⟨r, ms', ffi'⟩
        cases r with
        | timeOut => exact ⟨ms', ffi', rfl⟩
        | error => exact False.elim (herr ⟨k, by rw [hEval]⟩)
        | halt t => exact False.elim (hterm ⟨k, t, by rw [hEval]⟩)
      have hchain : HolLList.lprefixChain
          (fun ll : HolLList HolIoEvent => ∃ k : Nat,
            HolLList.fromList
              (evaluateTargetHOL mc st k ms).2.2.ioEvents = ll) := by
        have hp : HolLList.prefixChain
            (fun l : List HolIoEvent => ∃ k : Nat,
              l = (evaluateTargetHOL mc st k ms).2.2.ioEvents) := by
          intro l1 l2 h
          rcases h with ⟨h1, h2⟩
          rcases h1 with ⟨k1, rfl⟩
          rcases h2 with ⟨k2, rfl⟩
          rcases Nat.le_total k1 k2 with hle | hle
          · exact Or.inl (evaluateTargetAddClockIoEventsMono mc st k1 ms k2 hle)
          · exact Or.inr (evaluateTargetAddClockIoEventsMono mc st k2 ms k1 hle)
        have hconv := HolLList.prefixChain_lprefixChain hp
        have hpred : (fun ll : HolLList HolIoEvent =>
              ∃ l : List HolIoEvent,
                (∃ k : Nat, l = (evaluateTargetHOL mc st k ms).2.2.ioEvents) ∧
                  HolLList.fromList l = ll) =
            (fun ll : HolLList HolIoEvent => ∃ k : Nat,
              HolLList.fromList
                (evaluateTargetHOL mc st k ms).2.2.ioEvents = ll) := by
          funext ll
          apply propext
          constructor
          · rintro ⟨l, ⟨k, rfl⟩, hl⟩
            exact ⟨k, hl⟩
          · rintro ⟨k, hk⟩
            exact ⟨_, ⟨k, rfl⟩, hk⟩
        rw [← hpred]
        exact hconv
      refine ⟨.diverge (HolLList.buildLprefixLub
        (fun ll : HolLList HolIoEvent => ∃ k : Nat,
          HolLList.fromList
            (evaluateTargetHOL mc st k ms).2.2.ioEvents = ll)), ?_⟩
      simp only [machineSemHOL]
      exact ⟨htimeout, HolLList.buildLprefixLub_thm hchain⟩

end Flapjack
