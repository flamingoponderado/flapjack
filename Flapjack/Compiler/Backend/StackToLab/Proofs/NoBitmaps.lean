module

public import Flapjack.Compiler.Backend.StackToLab.Proofs.NoInstall
public import Flapjack.Compiler.Backend.StackProps.NoBitmaps

@[expose] public section

/-!
# `stack_rawcall` and `stack_alloc` keep programs free of the bitmaps and the buffers

Flapjack-only: CakeML has no such theorem. The first two passes of `stack_to_lab` keep
`noBitmaps stub`, provided that there is no garbage collector (`gcKind = none`): the
collectors read the bitmaps. The proofs follow those of `no_install` in `stack_to_labProof`.
They are used for `panToTargetCompileSemanticsWords`.
-/

namespace Flapjack.Compiler.Backend.StackToLab.Proofs.NoBitmaps

open Flapjack Flapjack.Compiler.Backend.StackLang Flapjack.Compiler.Backend.StackProps
open Flapjack.StackSemRegisterTransfers

variable {width : Nat} [NeZero width]

theorem stackRawCallComp_noBitmaps (stub : Nat) (info : Spt Nat) (p : HolProg width) :
    noBitmaps stub p → noBitmaps stub (StackRawCall.comp info p) := by
  induction p using StackRawCall.comp.induct with
  | case1 first second ihFirst ihSecond =>
    intro h
    simp only [noBitmaps] at h
    by_cases hs : StackRawCall.compSeq first second info
        (.seq (StackRawCall.comp info first) (StackRawCall.comp info second)) =
        .seq (StackRawCall.comp info first) (StackRawCall.comp info second)
    · simp [StackRawCall.comp, hs, noBitmaps, ihFirst h.1, ihSecond h.2]
    · obtain ⟨k, dest, rfl, rfl⟩ := StackRawCall.compSeqNeqImp first second
        (.seq (StackRawCall.comp info first) (StackRawCall.comp info second)) info hs
      simp only [StackRawCall.comp, StackRawCall.compSeq, StackRawCall.destCase]
      split <;> simp_all [noBitmaps]
      split <;> try simp_all [noBitmaps]
      split <;> simp_all [noBitmaps]
  | _ => intro h; simp_all [StackRawCall.comp, noBitmaps]

theorem stackRawCallCompTop_noBitmaps (stub : Nat) (info : Spt Nat) (p : HolProg width)
    (h : noBitmaps stub p) : noBitmaps stub (StackRawCall.compTop info p) := by
  rw [StackRawCall.compTop.eq_def]
  split
  · simp only [noBitmaps] at h ⊢
    exact ⟨stackRawCallComp_noBitmaps stub info _ h.1, stackRawCallComp_noBitmaps stub info _ h.2⟩
  · exact stackRawCallComp_noBitmaps stub info _ h

theorem stackAllocComp_noBitmaps (stub n m : Nat) (p : HolProg width) :
    m ≠ 0 → noBitmaps stub p →
      noBitmaps stub (StackAlloc.comp n m p).1 ∧ (StackAlloc.comp n m p).2 ≠ 0 := by
  set_option tactic.fun_induction.unfolding false in
  fun_induction StackAlloc.comp n m p with
  | case4 =>
    intro hm h
    rw [noBitmaps_call] at h
    simpa [StackAlloc.comp, noBitmaps, hm] using h.1
  | _ => simp_all [StackAlloc.comp, noBitmaps]

theorem le_nextLab (p : HolProg width) (n : Nat) : n ≤ StackAlloc.nextLab p n := by
  fun_induction StackAlloc.nextLab p n with
  | _ => omega

/-- The code after `stack_rawcall` and `stack_alloc` satisfies `noBitmapsCode` if the input
does, its `stub` aside, and there is no garbage collector. -/
theorem compile_noBitmapsCode (stub : Nat)
    (data : DataToWord.Config) (hgc : data.gcKind = .none) (code : List (Nat × HolProg width))
    (h : ∀ row ∈ code, row.1 ≠ stub → noBitmaps stub row.2) :
    noBitmapsCode stub
      (sptFromAList (StackAlloc.compile data (StackRawCall.compile code))) := by
  intro name program hlookup hname
  rw [sptLookup_sptFromAList] at hlookup
  have hmem := sptAListLookup_mem _ _ _ hlookup
  simp only [StackAlloc.compile, StackAlloc.stubs, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hmem
  rcases hmem with h1 | h1
  · obtain ⟨-, rfl⟩ := Prod.mk.inj h1
    simp [StackAlloc.wordGcCode, hgc, listSeqHOL, noBitmaps, StackRemove.constInst,
      storeOfSyntax, isBitmapSlot]
  · obtain ⟨⟨n1, q1⟩, h2, h3⟩ := List.mem_map.mp h1
    obtain ⟨⟨n2, q2⟩, h4, h5⟩ := List.mem_map.mp h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h5
    refine (stackAllocComp_noBitmaps stub _ _ _ ?_
      (stackRawCallCompTop_noBitmaps stub _ _ (h _ h4 hname))).1
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.two_pos (le_nextLab _ 2))

end Flapjack.Compiler.Backend.StackToLab.Proofs.NoBitmaps
