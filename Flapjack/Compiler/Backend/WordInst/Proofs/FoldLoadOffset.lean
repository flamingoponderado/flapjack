module

public import Flapjack.Compiler.Backend.WordInst.Proofs.ThreeToTwo
public import Flapjack.Compiler.Backend.WordSimp.Proofs.ConstFp

@[expose] public section

/-!
# `foldLoadOffset`: semantics

`foldLoadOffset` (`WordInst.lean`) turns `t := e + w; t := mem[t + 0]` into
`t := e; t := mem[t + w]` for the sub-word loads. Flapjack extension, no HOL
counterpart. The two programs end in the same state: the first assignment to `t` is
overwritten by the load. `foldLoadOffset_Loop`, `foldLoadOffset_call_some` and the
congruence cases of `foldLoadOffset_correct` follow `swapOps_correct`
(`ThreeToTwo.lean`) line by line.
-/

namespace Flapjack

namespace Compiler.Backend.WordInst

open WordSemStateFiniteExact Flapjack.Compiler.Encoders.Asm

section FoldLoadOffset

variable {width : Nat} [NeZero width] {C : Type} {F : Type} (c : AsmConfigExact width)

/-- What `foldLoadPair` matches and what it returns. -/
theorem foldLoadPair_some (a b a' b' : WordLangProgHOL (BitVec width))
    (h : foldLoadPair c a b = some (a', b')) :
    ∃ t e w m, a = .assign t (.op .add [e, .const w]) ∧ b = .inst (.mem m t (.addr t 0)) ∧
      a' = .assign t e ∧ b' = .inst (.mem m t (.addr t w)) ∧
      ((m = .load32 ∧ addrOffsetOk c w = true) ∨ (m = .load8 ∧ byteOffsetOk c w = true)) := by
  fun_cases foldLoadPair c a b
  · rename_i t e w m r x off hc
    rw [foldLoadPair, ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, hm⟩ := hc
    exact ⟨_, _, _, _, rfl, rfl, h.1.symm, h.2.symm, hm⟩
  · rename_i hc
    rw [foldLoadPair, ite_eq_right_of_eq_false _ _ (eq_false hc)] at h
    cases h
  · rename_i hne
    rw [foldLoadPair.eq_def] at h
    split at h
    · exact absurd rfl (hne _ _ _ _ _ _ _ rfl)
    · simp at h

theorem foldLoadOffset_seq_seq_some (q a b a' b' : WordLangProgHOL (BitVec width))
    (hp : foldLoadPair c a b = some (a', b')) :
    foldLoadOffset c (.seq (.seq q a) b) = .seq (.seq (foldLoadOffset c q) a') b' := by
  rw [foldLoadOffset.eq_1, hp]

theorem foldLoadOffset_seq_seq_none (q a b : WordLangProgHOL (BitVec width))
    (hp : foldLoadPair c a b = none) :
    foldLoadOffset c (.seq (.seq q a) b) =
      .seq (foldLoadOffset c (.seq q a)) (foldLoadOffset c b) := by
  rw [foldLoadOffset.eq_1, hp]

theorem foldLoadOffset_seq_some (a b a' b' : WordLangProgHOL (BitVec width))
    (hs : ∀ q x, a = .seq q x → False) (hp : foldLoadPair c a b = some (a', b')) :
    foldLoadOffset c (.seq a b) = .seq a' b' := by
  rw [foldLoadOffset.eq_2 _ _ _ hs, hp]

theorem foldLoadOffset_seq_none (a b : WordLangProgHOL (BitVec width))
    (hs : ∀ q x, a = .seq q x → False) (hp : foldLoadPair c a b = none) :
    foldLoadOffset c (.seq a b) = .seq (foldLoadOffset c a) (foldLoadOffset c b) := by
  rw [foldLoadOffset.eq_2 _ _ _ hs, hp]

/-- A folded pair evaluates as the original pair. -/
theorem evaluate_foldLoadPair (a b a' b' : WordLangProgHOL (BitVec width))
    (h : foldLoadPair c a b = some (a', b'))
    (s : WordSemStateFiniteExact width C F) (res : Option (WordSemResult width))
    (s' : WordSemStateFiniteExact width C F)
    (he : evaluate (.seq a b) s = (res, s')) (herr : res ≠ some .error) :
    evaluate (.seq a' b') s = (res, s') := by
  obtain ⟨t, e, w, m, rfl, rfl, rfl, rfl, hm⟩ := foldLoadPair_some c _ _ _ _ h
  rw [evaluate_seq_eq, evaluate_assign_eq] at he ⊢
  rcases hw : wordExp s (.op .add [e, .const w]) with _ | v
  · rw [hw] at he; simp only [Prod.mk.injEq] at he; exact absurd he.1.symm herr
  obtain ⟨w1, w2, x, h1, h2, hx, rfl⟩ := wordExp_op2_some s .add _ _ _ hw
  have h2' : w2 = w := by simpa [wordExp] using h2.symm
  subst h2'
  have hx' : x = w1 + w2 := by simpa [wordOpHOL, wordOp] using hx.symm
  subst hx'
  rw [hw] at he
  simp only [h1] at he ⊢
  rw [evaluate_inst_eq] at he ⊢
  have ha : wordExp (setVar t (.word (w1 + w2)) s) (.op .add [.var t, .const 0]) =
      some (.word (w1 + w2)) := by
    rw [wordExp_op]
    simp [wordExp, getVar, setVar, sptLookup_sptInsert_same, theWords, wordOpHOL, wordOp]
  have hb : wordExp (setVar t (.word w1) s) (.op .add [.var t, .const w2]) =
      some (.word (w1 + w2)) := by
    rw [wordExp_op]
    simp [wordExp, getVar, setVar, sptLookup_sptInsert_same, theWords, wordOpHOL, wordOp]
  rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · simp only [inst, ha, hb] at he ⊢
    simp only [setVar] at he ⊢
    rcases hl : memLoad32Exact s.memory s.mdomain s.be (w1 + w2) with _ | v
    · rw [hl] at he; simp only [Prod.mk.injEq] at he; exact absurd he.1.symm herr
    · rw [hl] at he; simpa only [sptInsert_insert_shadow] using he
  · simp only [inst, ha, hb] at he ⊢
    simp only [setVar] at he ⊢
    rcases hl : memLoadByteAuxExact s.memory s.mdomain s.be (w1 + w2) with _ | v
    · rw [hl] at he; simp only [Prod.mk.injEq] at he; exact absurd he.1.symm herr
    · rw [hl] at he; simpa only [sptInsert_insert_shadow] using he

set_option linter.unusedSimpArgs false in
theorem foldLoadOffset_Loop :
    ∀ (s : WordSemStateFiniteExact width C F) (names : WordLangNumSetHOL)
      (prog : WordLangProgHOL (BitVec width)) (exit_names : WordLangNumSetHOL)
      (res : Option (WordSemResult width)) (s' : WordSemStateFiniteExact width C F),
      (∀ (v : WordSemStateFiniteExact width C F) (res : Option (WordSemResult width))
          (s' : WordSemStateFiniteExact width C F),
          evaluate prog v = (res, s') ∧ res ≠ some .error →
          evaluate (foldLoadOffset c prog) v = (res, s')) ∧
        evaluate (.loop names prog exit_names) s = (res, s') ∧ res ≠ some .error →
      evaluate (.loop names (foldLoadOffset c prog) exit_names) s = (res, s') := by
  intro s
  generalize hn : s.clock = n
  induction n using Nat.strongRecOn generalizing s with
  | _ n IH =>
  rintro names prog exitNames res s' ⟨ih, he, herr⟩
  have ht := (evaluate_def_rebound (width := width) (C := C) (F := F)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [ht] at he ⊢
  rcases hcs : cutState (names, .ln) s with _ | x
  · rw [hcs] at he; exact he
  rw [hcs] at he
  simp only at he ⊢
  rcases hb : evaluate prog x with ⟨r1, s1⟩
  rw [hb] at he
  have hr1 : r1 ≠ some .error := by
    rintro rfl
    simp [wordSemContLoop, wordSemExitLoop] at he
    exact herr he.1.symm
  rw [ih x r1 s1 ⟨hb, hr1⟩]
  simp only
  by_cases hcont : wordSemContLoop r1 = true
  · simp only [hcont, ite_true] at he ⊢
    by_cases hz : s1.clock = 0
    · simp only [hz, ite_true] at he ⊢; exact he
    · simp only [hz, ite_false] at he ⊢
      have hc1 := evaluate_clock prog x r1 s1 hb
      have hcx := cutState_clock_termdep _ _ _ hcs
      have hlt : (decClock s1).clock < n := by
        simp only [decClock]; omega
      exact IH _ hlt (decClock s1) rfl names prog exitNames res s' ⟨ih, he, herr⟩
  · simp only [hcont, Bool.false_eq_true, ite_false] at he ⊢
    exact he

set_option linter.unusedSimpArgs false in
theorem foldLoadOffset_call_some 
    (n : List Nat) (names : WordLangCutsetsHOL) (retHandler : WordLangProgHOL (BitVec width))
    (l1 l2 : Nat) (dest : Option Nat) (args : List Nat)
    (handler : Option (Nat × WordLangProgHOL (BitVec width) × Nat × Nat))
    (s : WordSemStateFiniteExact width C F) (res : Option (WordSemResult width))
    (s' : WordSemStateFiniteExact width C F)
    (he : evaluate (.call (some (n, names, retHandler, l1, l2)) dest args handler) s = (res, s'))
    (herr : res ≠ some .error)
    (ihr : ∀ (s : WordSemStateFiniteExact width C F) (res : Option (WordSemResult width))
      (s' : WordSemStateFiniteExact width C F),
      evaluate retHandler s = (res, s') ∧ res ≠ some .error → evaluate (foldLoadOffset c retHandler) s = (res, s'))
    (ihh : ∀ (n' : Nat) (hp : WordLangProgHOL (BitVec width)) (l1' l2' : Nat),
      handler = some (n', hp, l1', l2') →
      ∀ (s : WordSemStateFiniteExact width C F) (res : Option (WordSemResult width))
        (s' : WordSemStateFiniteExact width C F),
        evaluate hp s = (res, s') ∧ res ≠ some .error →
        evaluate (foldLoadOffset c hp) s = (res, s')) :
    evaluate (foldLoadOffset c (.call (some (n, names, retHandler, l1, l2)) dest args handler)) s =
      (res, s') := by
  have ht := (evaluate_def_rebound (width := width) (C := C) (F := F)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsel : foldLoadOffset c (.call (some (n, names, retHandler, l1, l2)) dest args handler) =
      .call (some (n, names, foldLoadOffset c retHandler, l1, l2)) dest args
        (handler.map (fun hv => (hv.1, foldLoadOffset c hv.2.1, hv.2.2.1, hv.2.2.2))) := by
    rcases handler with _ | ⟨_, _, _, _⟩ <;> rfl
  have hpm : ∀ (envs : Spt (WordLocW width) × Spt (WordLocW width))
      (t : WordSemStateFiniteExact width C F),
      pushEnv envs (handler.map (fun hv => (hv.1, foldLoadOffset c hv.2.1, hv.2.2.1, hv.2.2.2)))
        t = pushEnv envs handler t := by
    intro envs t
    rcases handler with _ | ⟨_, _, _, _⟩ <;> rfl
  rw [hsel]
  rw [ht] at he ⊢
  rcases hg : WordSemStateFiniteExact.getVars args s with _ | xs
  · simp only [hg, Prod.mk.injEq] at he; exact absurd he.1.symm herr
  simp only [hg] at he ⊢
  by_cases hbad : wordSemBadDestArgs dest args = true
  · simp only [hbad, ite_true, Prod.mk.injEq] at he; exact absurd he.1.symm herr
  simp only [hbad, Bool.false_eq_true, ite_false] at he ⊢
  simp only [wordSemAddRetLoc] at he ⊢
  rcases hf : wordSemFindCode dest (.loc l1 l2 :: xs) s.code s.stackSize with
    _ | ⟨args1, prog, ss⟩
  · simp only [hf, Prod.mk.injEq] at he; exact absurd he.1.symm herr
  simp only [hf] at he ⊢
  by_cases hdc : sptDomainEmpty names.fst ∨ ¬ n.Nodup
  · simp only [hdc, ite_true, Prod.mk.injEq] at he; exact absurd he.1.symm herr
  simp only [hdc, ite_false] at he ⊢
  rcases hce : wordSemCutEnvs names s.locals with _ | envs
  · simp only [hce, Prod.mk.injEq] at he; exact absurd he.1.symm herr
  simp only [hce] at he ⊢
  simp only [hpm]
  by_cases hz : s.clock = 0
  · rw [ite_eq_left hz] at he ⊢; exact he
  rw [ite_eq_right hz] at he ⊢
  rcases hcv : evaluate prog
      (WordSemStateFiniteExact.callEnv args1 ss (pushEnv envs handler (decClock s))) with
    ⟨rc, s2⟩
  rw [hcv] at he
  rcases rc with _ | ⟨x, ys⟩ | ⟨x, y⟩ | k | k | _ | _ | _ | _
  rotate_left
  · simp only at he ⊢
    by_cases hx : x ≠ WordLocW.loc l1 l2 ∨ ys.length ≠ n.length
    · simp only [hx, ite_true] at he ⊢; exact he
    simp only [hx, ite_false] at he ⊢
    rcases hp : popEnv s2 with _ | s1
    · simp only [hp] at he ⊢; exact he
    simp only [hp] at he ⊢
    by_cases hdom : sptDomainEqUnion s1.locals envs.fst envs.snd
    · simp only [hdom, ite_true] at he ⊢
      exact ihr _ res s' ⟨he, herr⟩
    · simp only [hdom, ite_false] at he ⊢; exact he
  · cases handler with
    | none => exact he
    | some hdl =>
      obtain ⟨n', hprog, l1', l2'⟩ := hdl
      simp only [Option.map_some] at he ⊢
      by_cases hx : x ≠ WordLocW.loc l1' l2'
      · rw [ite_eq_left hx] at he ⊢; exact he
      rw [ite_eq_right hx] at he ⊢
      by_cases hdom : sptDomainEqUnion s2.locals envs.fst envs.snd
      · rw [ite_eq_left hdom] at he ⊢
        exact ihh n' hprog l1' l2' rfl _ res s' ⟨he, herr⟩
      · rw [ite_eq_right hdom] at he ⊢; exact he
  all_goals exact he

set_option linter.unusedSimpArgs false in
theorem foldLoadOffset_correct :
    ∀ (prog : WordLangProgHOL (BitVec width)) (s : WordSemStateFiniteExact width C F)
      (res : Option (WordSemResult width)) (s' : WordSemStateFiniteExact width C F),
      evaluate prog s = (res, s') ∧ res ≠ some .error →
      evaluate (foldLoadOffset c prog) s = (res, s')
  | .seq p1 p2, s, res, s', ⟨he, herr⟩ => by
      have hq := (evaluate_def_rebound (width := width) (C := C) (F := F)).2.2.2.2.2.2.2.2.2.2.2.2.1
      have plain : evaluate (.seq (foldLoadOffset c p1) (foldLoadOffset c p2)) s = (res, s') := by
        rw [hq] at he ⊢
        rcases h1 : evaluate p1 s with ⟨r1, s1⟩
        rw [h1] at he
        have hr1 : r1 ≠ some .error := by
          rintro rfl; simp only [Prod.mk.injEq] at he; exact herr he.1.symm
        rw [foldLoadOffset_correct p1 s r1 s1 ⟨h1, hr1⟩]
        cases r1 with
        | none => exact foldLoadOffset_correct p2 s1 res s' ⟨he, herr⟩
        | some x => exact he
      by_cases hs : ∃ q a, p1 = .seq q a
      · obtain ⟨q, a, rfl⟩ := hs
        rcases hp : foldLoadPair c a p2 with _ | ⟨a', b'⟩
        · rw [foldLoadOffset_seq_seq_none c q a p2 hp]; exact plain
        · rw [foldLoadOffset_seq_seq_some c q a p2 a' b' hp]
          rw [evalEq_seq_assoc] at he ⊢
          rw [evaluate_seq_eq] at he ⊢
          rcases h1 : evaluate q s with ⟨r1, s1⟩
          rw [h1] at he
          have hr1 : r1 ≠ some .error := by
            rintro rfl; simp only [Prod.mk.injEq] at he; exact herr he.1.symm
          rw [foldLoadOffset_correct q s r1 s1 ⟨h1, hr1⟩]
          cases r1 with
          | none =>
            simp only at he ⊢
            exact evaluate_foldLoadPair c a p2 a' b' hp s1 res s' he herr
          | some x => exact he
      · have hs' : ∀ q x, p1 = .seq q x → False := fun q x h => hs ⟨q, x, h⟩
        rcases hp : foldLoadPair c p1 p2 with _ | ⟨a', b'⟩
        · rw [foldLoadOffset_seq_none c p1 p2 hs' hp]; exact plain
        · rw [foldLoadOffset_seq_some c p1 p2 a' b' hs' hp]
          exact evaluate_foldLoadPair c p1 p2 a' b' hp s res s' he herr
  | .mustTerminate p, s, res, s', ⟨he, herr⟩ => by
      have hm := (evaluate_def_rebound (width := width) (C := C) (F := F)).2.2.2.2.2.2.2.2.2.2.2.1
      rw [hm] at he
      show evaluate (.mustTerminate (foldLoadOffset c p)) s = _
      rw [hm]
      by_cases hz : s.termdep = 0
      · rw [ite_eq_left hz] at he ⊢; exact he
      rw [ite_eq_right hz] at he ⊢
      rcases hq : evaluate p { s with
          clock := wordSemMustTerminateLimit width
          termdep := s.termdep - 1 } with ⟨r1, s1⟩
      rw [hq] at he
      have hr1 : r1 ≠ some .error := by
        rintro rfl; simp only [Prod.mk.injEq] at he; exact herr he.1.symm
      rw [foldLoadOffset_correct p _ r1 s1 ⟨hq, hr1⟩]
      exact he
  | .ite cmp r1 ri c1 c2, s, res, s', ⟨he, herr⟩ => by
      have hi := (evaluate_def_rebound (width := width) (C := C) (F := F)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [hi] at he
      show evaluate (.ite cmp r1 ri (foldLoadOffset c c1) (foldLoadOffset c c2)) s = _
      rw [hi]
      rcases hx : getVar r1 s with _ | x
      · simp only [hx] at he ⊢; exact he
      rcases hy : WordSemStateFiniteExact.getVarImm ri s with _ | y
      · simp only [hx, hy] at he ⊢; exact he
      simp only [hx, hy] at he ⊢
      rcases hw : wordSemWordCmp cmp x y with _ | (_ | _)
      · simp only [hw] at he ⊢; exact he
      · simp only [hw] at he ⊢; exact foldLoadOffset_correct c2 s res s' ⟨he, herr⟩
      · simp only [hw] at he ⊢; exact foldLoadOffset_correct c1 s res s' ⟨he, herr⟩
  | .loop names body exitNames, s, res, s', ⟨he, herr⟩ => by
      exact foldLoadOffset_Loop c s names body exitNames res s'
        ⟨fun v r s'' ⟨h1, h2⟩ => foldLoadOffset_correct body v r s'' ⟨h1, h2⟩, he, herr⟩
  | .call none dest args handler, s, res, s', ⟨he, herr⟩ => by
      have ht := (evaluate_def_rebound (width := width) (C := C) (F := F)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      rcases handler with _ | hv
      · exact he
      · exfalso
        rw [ht] at he
        rcases hg : WordSemStateFiniteExact.getVars args s with _ | xs <;> simp only [hg] at he
        · simp only [Prod.mk.injEq] at he; exact herr he.1.symm
        by_cases hbad : wordSemBadDestArgs dest args = true
        · simp only [hbad, ite_true, Prod.mk.injEq] at he; exact herr he.1.symm
        simp only [hbad, Bool.false_eq_true, ite_false] at he
        rcases hf : wordSemFindCode dest (wordSemAddRetLoc (none : Option (List Nat × WordLangCutsetsHOL × WordLangProgHOL (BitVec width) × Nat × Nat)) xs) s.code s.stackSize with
          _ | ⟨a1, pr, ss⟩ <;> simp only [hf, Prod.mk.injEq] at he <;> exact herr he.1.symm
  | .call (some (n, names, retHandler, l1, l2)) dest args handler, s, res, s', ⟨he, herr⟩ =>
      foldLoadOffset_call_some c n names retHandler l1 l2 dest args handler s res s' he herr
        (fun s r s'' h => foldLoadOffset_correct retHandler s r s'' h)
        (fun n' hp l1' l2' _ s r s'' h => foldLoadOffset_correct hp s r s'' h)
  | .inst a, _, _, _, ⟨he, _⟩ => he
  | .opCurrHeap a b d, _, _, _, ⟨he, _⟩ => he
  | .skip, _, _, _, ⟨he, _⟩ => he
  | .move a b, _, _, _, ⟨he, _⟩ => he
  | .assign a b, _, _, _, ⟨he, _⟩ => he
  | .get a b, _, _, _, ⟨he, _⟩ => he
  | .set a b, _, _, _, ⟨he, _⟩ => he
  | .store a b, _, _, _, ⟨he, _⟩ => he
  | .alloc a b, _, _, _, ⟨he, _⟩ => he
  | .storeConsts a b d e f, _, _, _, ⟨he, _⟩ => he
  | .raise a, _, _, _, ⟨he, _⟩ => he
  | WordLangProgHOL.return a b, _, _, _, ⟨he, _⟩ => he
  | WordLangProgHOL.break a, _, _, _, ⟨he, _⟩ => he
  | WordLangProgHOL.continue a, _, _, _, ⟨he, _⟩ => he
  | .tick, _, _, _, ⟨he, _⟩ => he
  | .locValue a b, _, _, _, ⟨he, _⟩ => he
  | .install a b d e f, _, _, _, ⟨he, _⟩ => he
  | .codeBufferWrite a b, _, _, _, ⟨he, _⟩ => he
  | .dataBufferWrite a b, _, _, _, ⟨he, _⟩ => he
  | .ffi a b d e f g, _, _, _, ⟨he, _⟩ => he
  | .shareInst a b d, _, _, _, ⟨he, _⟩ => he
termination_by p => sizeOf p
decreasing_by
  all_goals simp_wf
  all_goals (try subst_vars)
  all_goals (try simp only [Option.some.sizeOf_spec, Prod.mk.sizeOf_spec,
    WordLangProgHOL.seq.sizeOf_spec])
  all_goals omega

end FoldLoadOffset

end Compiler.Backend.WordInst

end Flapjack
