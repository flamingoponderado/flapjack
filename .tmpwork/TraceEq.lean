import Flapjack.Pancake.Semantics.PanItree.Trace

namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL)
open Flapjack.HolLList
open PanSemStateFiniteExact

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
theorem testTraceEq {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ) (t : HolPtree width)
    (a : Option (PanSemResultExact width) × PanBStateFiniteExact width) :
    holTracePrefix0 fs (holUnfold (fun x : HolPtree width =>
      match holFirstStep x with
      | .ret r => .ret (match r with
          | .inl _ => a
          | .inr p => p)
      | .tau u => .tau u
      | .vis e g => .vis e (fun y => g (.inl y))) t) =
      holTracePrefix fs t := by
  classical
  set f : HolPtree width → HolItreeNext (HolFfiOutcome ⊕ List (BitVec 8))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      (Option (PanSemResultExact width) × PanBStateFiniteExact width) (HolPtree width) :=
    (fun x => match holFirstStep x with
      | .ret r => .ret (match r with
          | .inl _ => a
          | .inr p => p)
      | .tau u => .tau u
      | .vis e g => .vis e (fun y => g (.inl y))) with hf
  rw [holTracePrefix, holTracePrefix0]
  apply congrArg HolLList.lflatten
  rw [lunfold_bisimulation]
  refine ⟨fun y1 y2 => y1.1 = y2.1 ∧ ∃ s : HolPtree width,
      y1.2 = holUnfold f s ∧ y2.2 = s, ⟨rfl, t, rfl, rfl⟩, ?_⟩
  rintro ⟨fs1, u1⟩ ⟨fs2, u2⟩ ⟨hfs, s, hu1, hu2⟩
  rw [hfs, hu1, hu2]
  have hfstep : f s = match holFirstStep s with
      | .ret r => .ret (match r with
          | .inl _ => a
          | .inr p => p)
      | .tau u => .tau u
      | .vis e g => .vis e (fun y => g (.inl y)) := by rw [hf]
  rw [holUnfold_eq, hfstep]
  cases hs : holFirstStep s with
  | ret r =>
      left
      refine ⟨?_, ?_⟩
      · simp [holFirstStep_ret]
      · simp [hs]
  | tau u =>
      right
      refine ⟨lnil, (fs2, holUnfold f u), (fs2, u), ?_, ?_, ?_⟩
      · simp [holFirstStep_tau]
      · simp
      · exact ⟨rfl, u, rfl, rfl⟩
  | vis e g =>
      obtain ⟨sname, conf, ws⟩ := e
      right
      rcases hres : fs.1 sname fs2 conf ws with ⟨fs', ws'⟩ | outcome
      · by_cases hlen : ws.length = ws'.length
        · refine ⟨lcons { name := sname, configuration := conf, bytes := ws.zip ws' } lnil,
            (fs', holUnfold f (g (.inl (.inr ws')))), (fs', g (.inl (.inr ws'))), ?_, ?_, ?_⟩
          · simp [holFirstStep_vis, hs, hres, hlen]
          · simp [holFirstStep_vis, hs, hres, hlen]
          · exact ⟨rfl, g (.inl (.inr ws')), rfl, rfl⟩
        · refine ⟨lnil, (fs2, holUnfold f (g (.inl (.inl HolFfiOutcome.failed)))),
            (fs2, g (.inl (.inl HolFfiOutcome.failed))), ?_, ?_, ?_⟩
          · simp [holFirstStep_vis, hs, hres, hlen]
          · simp [holFirstStep_vis, hs, hres, hlen]
          · exact ⟨rfl, g (.inl (.inl HolFfiOutcome.failed)), rfl, rfl⟩
      · refine ⟨lnil, (fs2, holUnfold f (g (.inl (.inl outcome)))),
          (fs2, g (.inl (.inl outcome))), ?_, ?_, ?_⟩
        · simp [holFirstStep_vis, hs, hres]
        · simp [holFirstStep_vis, hs, hres]
        · exact ⟨rfl, g (.inl (.inl outcome)), rfl, rfl⟩

end Flapjack
