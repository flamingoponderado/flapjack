module

public import Flapjack.Compiler.Backend.WordBignum.Proofs.FuelMonotone
public import Flapjack.Compiler.Backend.WordBignum.Proofs.CodeSubset

@[expose] public section

/-! Source-shaped equations for the total executable mini compiler. These
lemmas justify the executable implementation and are Flapjack infrastructure,
not separate HOL theorem ports. -/
namespace Flapjack.Compiler.Backend.WordBignum

private theorem compileFuel_of_bound {width : Nat} [NeZero width] (fuel n l i : Nat)
    (cs : CodeAcc width) (code : Mini (BitVec width)) (bound : miniBudget code < fuel) :
    compileFuel fuel n l i cs code = some (compile n l i cs code) := by
  obtain ⟨result, h⟩ := compileFuel_succeeds fuel n l i cs code bound
  have eq := compile_eq_of_success fuel n l i cs code result h
  simpa [eq] using h

theorem compile_skip {width : Nat} [NeZero width] (n l i : Nat) (cs : CodeAcc width) :
    compile n l i cs .skip = (.skip, l, i, cs) := by
  apply compile_eq_of_success 1
  rfl

theorem compile_continue {width : Nat} [NeZero width] (n l i : Nat) (cs : CodeAcc width) :
    compile n l i cs .continue = (.call none (some n) [0] none, l, i, cs) := by
  apply compile_eq_of_success 1
  rfl

theorem compile_loopBody {width : Nat} [NeZero width] (n l i : Nat) (cs : CodeAcc width)
    (body : MiniHOL width) : compile n l i cs (.loopBody body) = compile n l i cs body := by
  apply compile_eq_of_success (miniBudget body + 2)
  have h := compileFuel_of_bound (miniBudget body + 1) n l i cs body (by omega)
  simpa [compileFuel] using h

theorem compile_seq {width : Nat} [NeZero width] (n l i : Nat) (cs : CodeAcc width)
    (a b : MiniHOL width) :
    compile n l i cs (.seq a b) =
      let (a', la, ia, ca) := compile n l i cs a
      let (b', lb, ib, cb) := compile n la ia ca b
      (.seq a' b', lb, ib, cb) := by
  let fuel := 2 + miniBudget a + miniBudget b
  generalize ha : compile n l i cs a = first
  obtain ⟨a', la, ia, ca⟩ := first
  generalize hb : compile n la ia ca b = second
  obtain ⟨b', lb, ib, cb⟩ := second
  have hfa := compileFuel_of_bound fuel n l i cs a (by dsimp [fuel]; omega)
  have hfb := compileFuel_of_bound fuel n la ia ca b (by dsimp [fuel]; omega)
  rw [ha] at hfa
  rw [hb] at hfb
  apply compile_eq_of_success (fuel + 1)
  simp [compileFuel, hfa, hfb, hb]

theorem compile_ite {width : Nat} [NeZero width] (n l i : Nat) (cs : CodeAcc width)
    (op : Cmp) (r : Nat) (arg : WordRegImm (BitVec width)) (a b : MiniHOL width) :
    compile n l i cs (.ite op r arg a b) =
      let (a', la, ia, ca) := compile n l i cs a
      let (b', lb, ib, cb) := compile n la ia ca b
      match arg with
      | .reg r2 => (seqTemp ib r (seqTemp (ib + 1) r2 (.ite op ib (.reg (ib + 1)) a' b')),
          lb, ib + 2, cb)
      | .imm w => (seqTemp ib r (.ite op ib (.imm w) a' b'), lb, ib + 1, cb) := by
  let fuel := 2 + miniBudget a + miniBudget b
  generalize ha : compile n l i cs a = first
  obtain ⟨a', la, ia, ca⟩ := first
  generalize hb : compile n la ia ca b = second
  obtain ⟨b', lb, ib, cb⟩ := second
  have hfa := compileFuel_of_bound fuel n l i cs a (by dsimp [fuel]; omega)
  have hfb := compileFuel_of_bound fuel n la ia ca b (by dsimp [fuel]; omega)
  rw [ha] at hfa
  rw [hb] at hfb
  cases arg <;> apply compile_eq_of_success (fuel + 1) <;>
    simp [compileFuel, hfa, hfb, hb]

theorem compile_loop {width : Nat} [NeZero width] (n l i : Nat) (cs : CodeAcc width)
    (recs : Bool) (live : List Nat) (body : MiniHOL width) :
    compile n l i cs (.loop recs live body) =
      match hasCompiled body cs with
      | .inl existing =>
        (.call (some ([i], (.ls (), .ln), .skip, n, l)) (some existing) [] none, l + 1, i + 1, cs)
      | .inr index =>
        let (body', _, _, cs') := compile index 2 1 (codeAccNext cs) body
        (.call (some ([i], (.ls (), .ln), .skip, n, l)) (some index) [] none,
          l + 1, i + 1, install (body, index, body') cs') := by
  cases hc : hasCompiled body cs with
  | inl existing =>
    apply compile_eq_of_success 1
    simp [compileFuel, hc]
  | inr index =>
    generalize hb : compile index 2 1 (codeAccNext cs) body = result
    obtain ⟨body', label, temp, cs'⟩ := result
    have hfb := compileFuel_of_bound (miniBudget body + 1) index 2 1 (codeAccNext cs) body (by omega)
    rw [hb] at hfb
    apply compile_eq_of_success ((miniBudget body + 1) + 1)
    rw [compileFuel]
    simp [hc, hfb, hb]

theorem compile_recurse {width : Nat} [NeZero width] (n l i : Nat) (cs : CodeAcc width)
    (save names : List Nat) :
    compile n l i cs (.recurse save names) =
      (loadRegs save (.call (some ([1], (.ls (), sptListInsert (save.map (· + 2)) .ln),
        saveRegs save, n, l)) (some n) [] none), l + 1, i, cs) := by
  apply compile_eq_of_success 1
  rfl

theorem compile_assign {width : Nat} [NeZero width] (n l i : Nat) (cs : CodeAcc width)
    (j : Nat) (e : WordLangExpHOL (BitVec width)) :
    compile n l i cs (.assign j e) =
      (.seq (.assign i (compileExp e)) (.set (.temp (BitVec.ofNat 5 j)) (.var i)), l, i + 1, cs) := by
  apply compile_eq_of_success 1
  rfl

theorem compile_delete {width : Nat} [NeZero width] (n l i : Nat) (cs : CodeAcc width)
    (registers : List Nat) : compile n l i cs (.delete registers) = (.skip, l, i, cs) := by
  apply compile_eq_of_success 1
  rfl

theorem compile_swap {width : Nat} [NeZero width] (n l i : Nat) (cs : CodeAcc width) :
    compile n l i cs .swap = (.seq (.assign i (.lookup tempIn1))
      (.seq (.set tempIn1 (.lookup tempIn2)) (.set tempIn2 (.var i))), l, i + 1, cs) := by
  apply compile_eq_of_success 1
  rfl

theorem compile_store {width : Nat} [NeZero width] (n l i : Nat) (cs : CodeAcc width) (r1 r2 : Nat) :
    compile n l i cs (.store r1 r2) =
      (seqTemp i r1 (seqIndex (i + 1) r2 .out (.store (.var (i + 1)) i)), l, i + 2, cs) := by
  apply compile_eq_of_success 1
  rfl

theorem compile_load {width : Nat} [NeZero width] (n l i : Nat) (cs : CodeAcc width)
    (r1 r2 : Nat) (arr : Address) :
    compile n l i cs (.load r1 r2 arr) =
      (seqIndex i r2 arr (.seq (.assign (i + 1) (.load (.var i)))
        (.set (.temp (BitVec.ofNat 5 r1)) (.var (i + 1)))), l, i + 2, cs) := by
  apply compile_eq_of_success 1
  rfl

theorem compile_add {width : Nat} [NeZero width] (n l i : Nat) (cs : CodeAcc width)
    (r0 r1 r2 : Nat) (r3 r4 : WordRegImm (BitVec width)) :
    compile n l i cs (.add r0 r1 r2 r3 r4) =
      (seqTempImm (i + 4) r4 (seqTempImm (i + 3) r3 (seqTemp (i + 2) r2
        (.seq (.inst (.arith (.addCarry (i + 1) (i + 2) (i + 3) (i + 4))))
          (.seq (.set (.temp (BitVec.ofNat 5 r0)) (.var (i + 1)))
            (.set (.temp (BitVec.ofNat 5 r1)) (.var (i + 4))))))), l, i + 5, cs) := by
  apply compile_eq_of_success 1
  rfl

theorem compile_sub {width : Nat} [NeZero width] (n l i : Nat) (cs : CodeAcc width)
    (r0 r1 r2 : Nat) (r3 r4 : WordRegImm (BitVec width)) :
    compile n l i cs (.sub r0 r1 r2 r3 r4) =
      (seqTempImm (i + 4) r4 (seqTempImmNot (i + 3) r3 (seqTemp (i + 2) r2
        (.seq (.inst (.arith (.addCarry (i + 1) (i + 2) (i + 3) (i + 4))))
          (.seq (.set (.temp (BitVec.ofNat 5 r0)) (.var (i + 1)))
            (.set (.temp (BitVec.ofNat 5 r1)) (.var (i + 4))))))), l, i + 5, cs) := by
  apply compile_eq_of_success 1
  rfl

theorem compile_mul {width : Nat} [NeZero width] (n l i : Nat) (cs : CodeAcc width)
    (r0 r1 r2 r3 : Nat) :
    compile n l i cs (.mul r0 r1 r2 r3) =
      (seqTemp (i + 3) r3 (seqTemp (i + 2) r2
        (.seq (.inst (.arith (.longMul i (i + 1) (i + 2) (i + 3))))
          (.seq (.set (.temp (BitVec.ofNat 5 r1)) (.var i))
            (.set (.temp (BitVec.ofNat 5 r0)) (.var (i + 1)))))), l, i + 4, cs) := by
  apply compile_eq_of_success 1
  rfl

theorem compile_div {width : Nat} [NeZero width] (n l i : Nat) (cs : CodeAcc width)
    (r0 r1 r2 r3 r4 : Nat) :
    compile n l i cs (.div r0 r1 r2 r3 r4) =
      (seqTemp (i + 4) r4 (seqTemp (i + 3) r3 (seqTemp (i + 2) r2
        (.seq (divCode n l i (i + 1) (i + 2) (i + 3) (i + 4))
          (.seq (.set (.temp (BitVec.ofNat 5 r0)) (.var i))
            (.set (.temp (BitVec.ofNat 5 r1)) (.var (i + 1))))))), l + 1, i + 5, cs) := by
  apply compile_eq_of_success 1
  rfl

theorem hasCompiled_eq_hol {α β : Type} [DecidableEq α] :
    ∀ (cs : Nat × List (α × Nat × β)) (code : α),
      hasCompiled code cs =
        match holAlookup cs.2 code with
        | some (index, _) => .inl index
        | none => .inr cs.1 := by
  intro cs code
  rcases cs with ⟨next, entries⟩
  induction entries generalizing next with
  | nil =>
      unfold hasCompiled
      simp [holAlookup]
  | cons entry tail ih =>
      rcases entry with ⟨k, index, value⟩
      unfold hasCompiled
      by_cases hk : k = code
      · subst hk
        simp [holAlookup]
      · have hck : code ≠ k := fun h => hk h.symm
        simp only [holAlookup, hk, ite_false]
        simp only [List.lookup_cons, hck, decide_false]
        simpa only [hasCompiled] using ih next

private theorem hasCompiled_inr_lookup_none {α β : Type} [DecidableEq α]
    (code : α) (cs : Nat × List (α × Nat × β)) (index : Nat)
    (h : hasCompiled code cs = .inr index) :
    holAlookup cs.2 code = none := by
  rw [hasCompiled_eq_hol] at h
  cases hl : holAlookup cs.2 code with
  | none => rfl
  | some entry =>
      rcases entry with ⟨idx, rest⟩
      rw [hl] at h
      cases h

/-- HOL `compile_IMP_code_subset` (`word_bignumProofScript.sml:380`):
successful compilation only appends to the installed-code accumulator and never
lowers the temporary counter. `CodeAcc` is the source's `num # (mini # num #
prog) list`, `compile` the total compiler, and `codeSubset` the association-list
inclusion relation.
Length note: HOL is 20 lines (380-399). Lean is 191 lines including the two
private helpers (about 9.6x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/proofs/word_bignumProofScript.sml" "compile_IMP_code_subset"
  (words_as_type_indexed_bitvec)]
theorem compile_IMP_code_subset {width : Nat} [NeZero width]
    (prog : Mini (BitVec width)) (n l i : Nat) (cs : CodeAcc width)
    (p1 : WordLangProgHOL (BitVec width)) (l1 i1 : Nat) (cs1 : CodeAcc width) :
    compile n l i cs prog = (p1, l1, i1, cs1) →
      codeSubset cs cs1 ∧ i ≤ i1 := by
  induction prog generalizing n l i cs p1 l1 i1 cs1 with
  | skip =>
      intro h
      rw [compile_skip] at h
      cases h
      exact ⟨codeSubset_refl cs, le_refl i⟩
  | «continue» =>
      intro h
      rw [compile_continue] at h
      cases h
      exact ⟨codeSubset_refl cs, le_refl i⟩
  | recurse save names =>
      intro h
      rw [compile_recurse] at h
      cases h
      exact ⟨codeSubset_refl cs, le_refl i⟩
  | assign destination value =>
      intro h
      rw [compile_assign] at h
      cases h
      exact ⟨codeSubset_refl cs, Nat.le_succ i⟩
  | delete registers =>
      intro h
      rw [compile_delete] at h
      cases h
      exact ⟨codeSubset_refl cs, le_refl i⟩
  | swap =>
      intro h
      rw [compile_swap] at h
      cases h
      exact ⟨codeSubset_refl cs, Nat.le_succ i⟩
  | load destination index address =>
      intro h
      rw [compile_load] at h
      cases h
      exact ⟨codeSubset_refl cs, by omega⟩
  | store value index =>
      intro h
      rw [compile_store] at h
      cases h
      exact ⟨codeSubset_refl cs, by omega⟩
  | add out carry left right carryIn =>
      intro h
      rw [compile_add] at h
      cases h
      exact ⟨codeSubset_refl cs, by omega⟩
  | sub out carry left right carryIn =>
      intro h
      rw [compile_sub] at h
      cases h
      exact ⟨codeSubset_refl cs, by omega⟩
  | mul out carry left right =>
      intro h
      rw [compile_mul] at h
      cases h
      exact ⟨codeSubset_refl cs, by omega⟩
  | div out carry left right divisor =>
      intro h
      rw [compile_div] at h
      cases h
      exact ⟨codeSubset_refl cs, by omega⟩
  | seq a b iha ihb =>
      intro h
      rw [compile_seq] at h
      rcases ha : compile n l i cs a with ⟨a', la, ia, ca⟩
      rw [ha] at h
      simp only at h
      rcases hb : compile n la ia ca b with ⟨b', lb, ib, cb⟩
      rw [hb] at h
      simp only at h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨_, _, hib, hcb⟩
      have h1 := iha n l i cs a' la ia ca ha
      have h2 := ihb n la ia ca b' lb ib cb hb
      refine ⟨?_, ?_⟩
      · rw [← hcb]
        exact codeSubset_trans cs ca cb ⟨h1.1, h2.1⟩
      · omega
  | ite operator left right a b iha ihb =>
      intro h
      rw [compile_ite] at h
      rcases ha : compile n l i cs a with ⟨a', la, ia, ca⟩
      rw [ha] at h
      simp only at h
      rcases hb : compile n la ia ca b with ⟨b', lb, ib, cb⟩
      rw [hb] at h
      simp only at h
      cases right with
      | reg r2 =>
          simp only at h
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨_, _, hib, hcb⟩
          have h1 := iha n l i cs a' la ia ca ha
          have h2 := ihb n la ia ca b' lb ib cb hb
          refine ⟨?_, ?_⟩
          · rw [← hcb]
            exact codeSubset_trans cs ca cb ⟨h1.1, h2.1⟩
          · omega
      | imm w =>
          simp only at h
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨_, _, hib, hcb⟩
          have h1 := iha n l i cs a' la ia ca ha
          have h2 := ihb n la ia ca b' lb ib cb hb
          refine ⟨?_, ?_⟩
          · rw [← hcb]
            exact codeSubset_trans cs ca cb ⟨h1.1, h2.1⟩
          · omega
  | loop recs live body ih =>
      intro h
      rw [compile_loop] at h
      cases hc : hasCompiled body cs with
      | inl existing =>
          rw [hc] at h
          simp only at h
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨_, _, hib, hcs⟩
          refine ⟨?_, ?_⟩
          · rw [← hcs]
            exact codeSubset_refl cs
          · omega
      | inr index =>
          rw [hc] at h
          simp only at h
          rcases hb : compile index 2 1 (codeAccNext cs) body with ⟨body', lb, ib, cb⟩
          rw [hb] at h
          simp only at h
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨_, _, hib, hcs⟩
          have hbody := ih index 2 1 (codeAccNext cs) body' lb ib cb hb
          have hnone : holAlookup cs.2 body = none :=
            hasCompiled_inr_lookup_none body cs index hc
          have hab : codeSubset cs (install (body, index, body') cb) := by
            intro key val hsrc
            have hkey : key ≠ body := by
              intro hk
              rw [hk] at hsrc
              rw [hnone] at hsrc
              cases hsrc
            have hval : holAlookup cb.2 key = some val := hbody.1 key val hsrc
            simp only [holAlookup]
            by_cases hbk : body = key
            · exact absurd hbk.symm hkey
            · simp [hbk, hval]
          refine ⟨?_, ?_⟩
          · rw [← hcs]
            exact hab
          · omega
  | loopBody body ih =>
      intro h
      rw [compile_loopBody] at h
      exact ih n l i cs p1 l1 i1 cs1 h

end Flapjack.Compiler.Backend.WordBignum
