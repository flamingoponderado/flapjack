module

public import Flapjack.Compiler.Backend.WordBignum.Proofs.EvaluateRegs
public import Flapjack.Compiler.Backend.WordBignum.Proofs.Syntax
public import Flapjack.Compiler.Backend.WordBignum.Proofs.CompileEquations

@[expose] public section

/-! Correctness of the total executable mini-language compiler against the
source evaluator. The source theorem is `word_bignumProofScript.sml:compile_thm`;
`CompilePost` packages its postcondition so the inductive case lemmas can be
stated and checked separately. -/
namespace Flapjack.Compiler.Backend.WordBignum

open Flapjack

/-- The postcondition of HOL `compile_thm` for one source evaluation. This is
Flapjack-only packaging of the theorem's conclusion, not a separate HOL
declaration; the tagged theorem keeps the source shape. -/
def CompilePost {width : Nat} [NeZero width] {β C F : Type}
    (rec : Option (Mini (BitVec width))) (s1 : MiniState width)
    (prog : Mini (BitVec width)) (s2 : Sum (MiniState width) (MiniState width)) : Prop :=
  ∀ (n l i : Nat) (cs : CodeAcc width) (p1 : WordLangProgHOL (BitVec width))
    (l1 i1 : Nat) (cs1 : CodeAcc width)
    (cs2 : β × List (CodeEntry width))
    (t1 : WordSemStateFiniteExact width C F) (retVal : WordLocW width)
    (p9 : WordLangProgHOL (BitVec width))
    (t0 : WordSemStateFiniteExact width C F)
    (frame : ((BitVec width × WordLocW width) → Prop) → Prop),
    (compile n l i cs prog = (p1, l1, i1, cs1) ∧
     stateRel s1 t1 cs2 t0 frame ∧ 0 < i ∧ syntaxOk prog ∧
     codeSubset cs1 cs2 ∧
     (∀ body : Mini (BitVec width), rec = some body →
        ∃ (l i : Nat) (cs : CodeAcc width) (p1 : WordLangProgHOL (BitVec width))
          (l1 i1 : Nat) (cs1 : CodeAcc width),
          compile n l i cs body = (p1, l1, i1, cs1) ∧
            0 < i ∧ syntaxOkAux body ∧ codeSubset cs1 cs2 ∧
            sptLookup n t1.code = some (1, .seq p1 (.return 0 [0]))) ∧
     (∀ body : Mini (BitVec width), prog = .loopBody body →
        p9 = .return 0 [0] ∧
          sptLookup n t1.code = some (1, .seq p1 (.return 0 [0]))) ∧
     WordSemStateFiniteExact.getVar 0 t1 = some retVal ∧
     goodDimindex width) →
    ∃ (t2 : WordSemStateFiniteExact width C F)
      (res : Option (WordSemResult width) × WordSemStateFiniteExact width C F),
      WordSemStateFiniteExact.evaluate (.seq p1 p9) t1 = res ∧
      match s2 with
      | .inr s =>
          res = WordSemStateFiniteExact.evaluate p9 t2 ∧
            0 < i1 ∧ t2.stack = t1.stack ∧
            WordSemStateFiniteExact.getVar 0 t2 = some retVal ∧
            stateRel s t2 cs2 t0 frame ∧ t2.code = t1.code
      | .inl s =>
          res = WordSemStateFiniteExact.evaluate (.call none (some n) [0] none) t2 ∧
            0 < i1 ∧ t2.stack = t1.stack ∧
            WordSemStateFiniteExact.getVar 0 t2 = some retVal ∧
            stateRel s t2 cs2 t0 frame ∧ t2.code = t1.code

private theorem evaluate_seq_rebound {width : Nat} [NeZero width] {C F : Type}
    (c1 c2 : WordLangProgHOL (BitVec width)) (s : WordSemStateFiniteExact width C F) :
    WordSemStateFiniteExact.evaluate (.seq c1 c2) s =
      match WordSemStateFiniteExact.evaluate c1 s with
      | (res, s1) =>
          match res with
          | none => WordSemStateFiniteExact.evaluate c2 s1
          | _ => (res, s1) :=
  (WordSemStateFiniteExact.evaluate_def_rebound (width := width) (C := C)
    (F := F)).2.2.2.2.2.2.2.2.2.2.2.2.1 s c2 c1

private theorem evaluate_skip_rebound {width : Nat} [NeZero width] {C F : Type}
    (s : WordSemStateFiniteExact width C F) :
    WordSemStateFiniteExact.evaluate .skip s = (none, s) :=
  (WordSemStateFiniteExact.evaluate_def_rebound (width := width) (C := C) (F := F)).1 s

private theorem compilePost_skip {width : Nat} [NeZero width] {β C F : Type}
    (r : Option (Mini (BitVec width))) (s : MiniState width) :
    CompilePost (width := width) (β := β) (C := C) (F := F) r s .skip (.inr s) := by
  intro n l i cs p1 l1 i1 cs1 cs2 t1 retVal p9 t0 frame hpre
  rcases hpre with ⟨hcomp, hrel, hpos, hsyn, hsub, hrec, hloop, hget, hgood⟩
  rw [compile_skip] at hcomp
  simp only [Prod.mk.injEq] at hcomp
  rcases hcomp with ⟨hp1, hl1, hi1, hcs1⟩
  subst p1
  subst l1
  subst i1
  subst cs1
  refine ⟨t1, WordSemStateFiniteExact.evaluate p9 t1, ?_, ?_⟩
  · rw [evaluate_seq_rebound, evaluate_skip_rebound]
  · simp [hpos, hget, hrel]

private theorem evaluate_seq_of_non_none {width : Nat} [NeZero width] {C F : Type}
    (c1 c2 : WordLangProgHOL (BitVec width)) (s : WordSemStateFiniteExact width C F)
    (hnone : ∀ res s1, WordSemStateFiniteExact.evaluate c1 s = (res, s1) → res ≠ none) :
    WordSemStateFiniteExact.evaluate (.seq c1 c2) s =
      WordSemStateFiniteExact.evaluate c1 s := by
  rw [evaluate_seq_rebound]
  cases h : WordSemStateFiniteExact.evaluate c1 s with
  | mk res s1 =>
    cases res with
    | none => exact absurd rfl (hnone none s1 h)
    | some result => rfl

private theorem evaluate_assign_rebound {width : Nat} [NeZero width] {C F : Type}
    (v : Nat) (s : WordSemStateFiniteExact width C F)
    (exp : WordLangExpHOL (BitVec width)) :
    WordSemStateFiniteExact.evaluate (.assign v exp) s =
      match WordSemStateFiniteExact.wordExp s exp with
      | none => (some .error, s)
      | some w => (none, WordSemStateFiniteExact.setVar v w s) :=
  (WordSemStateFiniteExact.evaluate_def_rebound (width := width) (C := C)
    (F := F)).2.2.2.2.2.1 v s exp

private theorem evaluate_get_rebound {width : Nat} [NeZero width] {C F : Type}
    (v : Nat) (s : WordSemStateFiniteExact width C F) (name : WordStoreHOL) :
    WordSemStateFiniteExact.evaluate (.get v name) s =
      match WordSemStateFiniteExact.getStore name s with
      | none => (some .error, s)
      | some x => (none, WordSemStateFiniteExact.setVar v x s) :=
  (WordSemStateFiniteExact.evaluate_def_rebound (width := width) (C := C)
    (F := F)).2.2.2.2.2.2.1 v s name

private theorem evaluate_set_rebound {width : Nat} [NeZero width] {C F : Type}
    (v : WordStoreHOL) (s : WordSemStateFiniteExact width C F)
    (exp : WordLangExpHOL (BitVec width)) :
    WordSemStateFiniteExact.evaluate (.set v exp) s =
      if v = .handler ∨ v = .bitmapBase then (some .error, s)
      else
        match WordSemStateFiniteExact.wordExp s exp with
        | none => (some .error, s)
        | some w => (none, WordSemStateFiniteExact.setStore v w s) :=
  (WordSemStateFiniteExact.evaluate_def_rebound (width := width) (C := C)
    (F := F)).2.2.2.2.2.2.2.1 v s exp

private theorem evaluate_store_rebound {width : Nat} [NeZero width] {C F : Type}
    (v : Nat) (s : WordSemStateFiniteExact width C F)
    (exp : WordLangExpHOL (BitVec width)) :
    WordSemStateFiniteExact.evaluate (.store exp v) s =
      match WordSemStateFiniteExact.wordExp s exp,
          WordSemStateFiniteExact.getVar v s with
      | some (.word a), some w =>
          match WordSemStateFiniteExact.memStore a w s with
          | some s1 => (none, s1)
          | none => (some .error, s)
      | _, _ => (some .error, s) :=
  (WordSemStateFiniteExact.evaluate_def_rebound (width := width) (C := C)
    (F := F)).2.2.2.2.2.2.2.2.2.1 v s exp

private theorem evaluate_tick_rebound {width : Nat} [NeZero width] {C F : Type}
    (s : WordSemStateFiniteExact width C F) :
    WordSemStateFiniteExact.evaluate .tick s =
      if s.clock = 0 then
        (some .timeOut, WordSemStateFiniteExact.flushState true s)
      else (none, WordSemStateFiniteExact.decClock s) :=
  (WordSemStateFiniteExact.evaluate_def_rebound (width := width) (C := C)
    (F := F)).2.2.2.2.2.2.2.2.2.2.1 s

private theorem evaluate_mustTerminate_rebound {width : Nat} [NeZero width] {C F : Type}
    (s : WordSemStateFiniteExact width C F) (p : WordLangProgHOL (BitVec width)) :
    WordSemStateFiniteExact.evaluate (.mustTerminate p) s =
      if s.termdep = 0 then (some .error, s)
      else
        match WordSemStateFiniteExact.evaluate p
            { s with clock := wordSemMustTerminateLimit width, termdep := s.termdep - 1 } with
        | (res, s1) =>
            match res with
            | some .timeOut => (some .error, s)
            | _ => (res, { s1 with clock := s.clock, termdep := s.termdep }) :=
  (WordSemStateFiniteExact.evaluate_def_rebound (width := width) (C := C)
    (F := F)).2.2.2.2.2.2.2.2.2.2.2.1 s p

private theorem evaluate_return_rebound {width : Nat} [NeZero width] {C F : Type}
    (s : WordSemStateFiniteExact width C F) (n : Nat) (ms : List Nat) :
    WordSemStateFiniteExact.evaluate (.return n ms) s =
      match WordSemStateFiniteExact.getVar n s,
          WordSemStateFiniteExact.getVars ms s with
      | some (.loc l1 l2), some ys =>
          (some (.result (.loc l1 l2) ys), WordSemStateFiniteExact.flushState false s)
      | _, _ => (some .error, s) :=
  (WordSemStateFiniteExact.evaluate_def_rebound (width := width) (C := C)
    (F := F)).2.2.2.2.2.2.2.2.2.2.2.2.2.1 s n ms

private theorem evaluate_raise_rebound {width : Nat} [NeZero width] {C F : Type}
    (s : WordSemStateFiniteExact width C F) (n : Nat) :
    WordSemStateFiniteExact.evaluate (.raise n) s =
      match WordSemStateFiniteExact.getVar n s with
      | none => (some .error, s)
      | some w =>
          match WordSemStateFiniteExact.jumpExc s with
          | none => (some .error, s)
          | some (s, l1, l2) => (some (.exception (.loc l1 l2) w), s) :=
  (WordSemStateFiniteExact.evaluate_def_rebound (width := width) (C := C)
    (F := F)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s n

private theorem evaluate_ite_rebound {width : Nat} [NeZero width] {C F : Type}
    (s : WordSemStateFiniteExact width C F) (ri : WordRegImm (BitVec width))
    (r1 : Nat) (cmp : Cmp) (c2 c1 : WordLangProgHOL (BitVec width)) :
    WordSemStateFiniteExact.evaluate (.ite cmp r1 ri c1 c2) s =
      match WordSemStateFiniteExact.getVar r1 s,
          WordSemStateFiniteExact.getVarImm ri s with
      | some x, some y =>
          match wordSemWordCmp cmp x y with
          | some true => WordSemStateFiniteExact.evaluate c1 s
          | some false => WordSemStateFiniteExact.evaluate c2 s
          | none => (some .error, s)
      | _, _ => (some .error, s) :=
  (WordSemStateFiniteExact.evaluate_def_rebound (width := width) (C := C)
    (F := F)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s ri r1 cmp c2 c1

private theorem evaluate_call_none_none_result_some {width : Nat} [NeZero width]
    {C F : Type} (dest : Option Nat) (args : List Nat)
    (s : WordSemStateFiniteExact width C F) :
    ∀ res s1, WordSemStateFiniteExact.evaluate (.call none dest args none) s = (res, s1) →
      res ≠ none := by
  intro res s1 h
  have hcall := (WordSemStateFiniteExact.evaluate_def_rebound (width := width) (C := C)
    (F := F)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s none none dest args
  rw [hcall] at h
  repeat' split at h
  all_goals
    intro hr
    subst hr
    simp_all [wordSemBadFunReturn]

private theorem tempTempNe {a b : Nat} (ha : a < 32) (hb : b < 32) (hab : a ≠ b) :
    (.temp (BitVec.ofNat 5 a) : WordStoreHOL) ≠ .temp (BitVec.ofNat 5 b) := by
  intro h
  exact hab ((temp_eq_iff ha hb).mp h)

private theorem temp_ne_in1 {n : Nat} (hn : n < 25) :
    (.temp (BitVec.ofNat 5 n) : WordStoreHOL) ≠ tempIn1 := by
  unfold tempIn1
  intro h
  have hEq : n = 31 := (temp_eq_iff (a := n) (b := 31) (by omega) (by omega)).mp h
  omega

private theorem temp_ne_in2 {n : Nat} (hn : n < 25) :
    (.temp (BitVec.ofNat 5 n) : WordStoreHOL) ≠ tempIn2 := by
  unfold tempIn2
  intro h
  have hEq : n = 30 := (temp_eq_iff (a := n) (b := 30) (by omega) (by omega)).mp h
  omega

private theorem temp_ne_out {n : Nat} (hn : n < 25) :
    (.temp (BitVec.ofNat 5 n) : WordStoreHOL) ≠ tempOut := by
  unfold tempOut
  intro h
  have hEq : n = 29 := (temp_eq_iff (a := n) (b := 29) (by omega) (by omega)).mp h
  omega

private theorem setStore_lookup_ne {width : Nat} [NeZero width] {C F : Type}
    (t : WordSemStateFiniteExact width C F) (n : Nat) (w : BitVec width)
    {key : WordStoreHOL} (hne : key ≠ .temp (BitVec.ofNat 5 n)) :
    (WordSemStateFiniteExact.setStore (.temp (BitVec.ofNat 5 n)) (.word w) t).store.lookup
      key = t.store.lookup key := by
  unfold WordSemStateFiniteExact.setStore
  simp only [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL, hne, ite_false]

private theorem regWrite_some_lookup {width : Nat} [NeZero width]
    (s : MiniState width) (n : Nat) (w : BitVec width) (a : Nat) :
    (regWrite n (some w) s).regs.lookup a =
      if a = n then some w else s.regs.lookup a := by
  rw [(regWrite_simp n w (some w) s).2.1]
  simp only [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL]

private theorem stateRel_setVar {width : Nat} [NeZero width] {β C F : Type}
    (s : MiniState width) (t : WordSemStateFiniteExact width C F)
    (cs : β × List (CodeEntry width))
    (t0 : WordSemStateFiniteExact width C F)
    (frame : ((BitVec width × WordLocW width) → Prop) → Prop)
    (key : Nat) (value : WordLocW width)
    (hrel : stateRel s t cs t0 frame) :
    stateRel s (WordSemStateFiniteExact.setVar key value t) cs t0 frame := by
  simpa only [WordSemStateFiniteExact.setVar, stateRel] using hrel

private theorem stateRel_regWrite_setStore {width : Nat} [NeZero width] {β C F : Type}
    (s : MiniState width) (t : WordSemStateFiniteExact width C F)
    (cs : β × List (CodeEntry width))
    (t0 : WordSemStateFiniteExact width C F)
    (frame : ((BitVec width × WordLocW width) → Prop) → Prop)
    (n : Nat) (w : BitVec width) (hn : n < 25)
    (hrel : stateRel s t cs t0 frame) :
    stateRel (regWrite n (some w) s)
      (WordSemStateFiniteExact.setStore (.temp (BitVec.ofNat 5 n)) (.word w) t)
      cs t0 frame := by
  obtain ⟨hc, ha, hr, hcode, hdiv, htd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14⟩ := hrel
  refine ⟨?_, ?_, ?_, hcode, hdiv, htd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · simpa [regWrite, WordSemStateFiniteExact.setStore] using hc
  · have h1' := setStore_lookup_ne t n w (key := tempIn1) (temp_ne_in1 hn).symm
    have h2' := setStore_lookup_ne t n w (key := tempIn2) (temp_ne_in2 hn).symm
    have h3' := setStore_lookup_ne t n w (key := tempOut) (temp_ne_out hn).symm
    rw [h1', h2', h3']
    simpa [regWrite, WordSemStateFiniteExact.setStore] using ha
  · intro a v hv
    rw [regWrite_some_lookup] at hv
    by_cases han : a = n
    · subst han
      rw [ite_eq_left rfl] at hv
      injection hv with hv
      subst hv
      refine ⟨hn, ?_⟩
      unfold WordSemStateFiniteExact.setStore
      simp only [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL, ite_true]
    · rw [ite_eq_right han] at hv
      have hoda := hr a v hv
      refine ⟨hoda.1, ?_⟩
      have hne : (.temp (BitVec.ofNat 5 a) : WordStoreHOL) ≠
          .temp (BitVec.ofNat 5 n) :=
        tempTempNe (by omega) (by omega) (by omega)
      rw [setStore_lookup_ne t n w hne]
      exact hoda.2
  · simpa [WordSemStateFiniteExact.setStore] using h1
  · simpa [WordSemStateFiniteExact.setStore] using h2
  · simpa [WordSemStateFiniteExact.setStore] using h3
  · simpa [WordSemStateFiniteExact.setStore] using h4
  · simpa [WordSemStateFiniteExact.setStore] using h5
  · simpa [WordSemStateFiniteExact.setStore] using h6
  · simpa [WordSemStateFiniteExact.setStore] using h7
  · simpa [WordSemStateFiniteExact.setStore] using h8
  · simpa [WordSemStateFiniteExact.setStore] using h9
  · simpa [WordSemStateFiniteExact.setStore] using h10
  · simpa [WordSemStateFiniteExact.setStore] using h11
  · simpa [WordSemStateFiniteExact.setStore] using h12
  · have h13' := setStore_lookup_ne t n w (key := tempOut) (temp_ne_out hn).symm
    rw [h13', h13]
  · intro name hname
    have hne : name ≠ .temp (BitVec.ofNat 5 n) :=
      fun heq => hname (BitVec.ofNat 5 n) heq
    rw [setStore_lookup_ne t n w hne]
    exact h14 name hname

private theorem compilePost_continue {width : Nat} [NeZero width] {β C F : Type}
    (r : Option (Mini (BitVec width))) (s : MiniState width) :
    CompilePost (width := width) (β := β) (C := C) (F := F) r s .continue (.inl s) := by
  intro n l i cs p1 l1 i1 cs1 cs2 t1 retVal p9 t0 frame hpre
  rcases hpre with ⟨hcomp, hrel, hpos, hsyn, hsub, hrec, hloop, hget, hgood⟩
  rw [compile_continue] at hcomp
  simp only [Prod.mk.injEq] at hcomp
  rcases hcomp with ⟨hp1, hl1, hi1, hcs1⟩
  subst p1
  subst l1
  subst i1
  subst cs1
  refine ⟨t1, WordSemStateFiniteExact.evaluate (.call none (some n) [0] none) t1, ?_, ?_⟩
  · exact evaluate_seq_of_non_none _ p9 t1
      (evaluate_call_none_none_result_some (some n) [0] t1)
  · simp [hpos, hget, hrel]

private theorem compilePost_delete {width : Nat} [NeZero width] {β C F : Type}
    (r : Option (Mini (BitVec width))) (vs : List Nat) (s : MiniState width) :
    CompilePost (width := width) (β := β) (C := C) (F := F) r s
      (.delete vs) (.inr (deleteVars vs s)) := by
  intro n l i cs p1 l1 i1 cs1 cs2 t1 retVal p9 t0 frame hpre
  rcases hpre with ⟨hcomp, hrel, hpos, hsyn, hsub, hrec, hloop, hget, hgood⟩
  rw [compile_delete] at hcomp
  simp only [Prod.mk.injEq] at hcomp
  rcases hcomp with ⟨hp1, hl1, hi1, hcs1⟩
  subst p1
  subst l1
  subst i1
  subst cs1
  have hrel' := stateRel_delete_vars vs s t1 cs2 t0 frame hrel
  refine ⟨t1, WordSemStateFiniteExact.evaluate p9 t1, ?_, ?_⟩
  · rw [evaluate_seq_rebound, evaluate_skip_rebound]
  · simp [hpos, hget, hrel']

private theorem compilePost_assign {width : Nat} [NeZero width] {β C F : Type}
    (r : Option (Mini (BitVec width))) (s : MiniState width)
    (x : WordLangExpHOL (BitVec width)) (dest : Nat) (hpreE : evalExpPre s x) :
    CompilePost (width := width) (β := β) (C := C) (F := F) r s
      (.assign dest x) (.inr (regWrite dest (some (evalExp s x)) s)) := by
  intro n l i cs p1 l1 i1 cs1 cs2 t1 retVal p9 t0 frame hpre
  rcases hpre with ⟨hcomp, hrel, hpos, hsyn, hsub, hrec, hloop, hget, hgood⟩
  rw [compile_assign] at hcomp
  simp only [Prod.mk.injEq] at hcomp
  rcases hcomp with ⟨hp1, hl1, hi1, hcs1⟩
  subst p1
  subst l1
  subst i1
  subst cs1
  have hsyn' := hsyn
  simp only [syntaxOk, syntaxOkAux] at hsyn'
  obtain ⟨hlt, _⟩ := hsyn'
  have hword := compile_exp_thm s t1 cs2 t0 frame x ⟨hrel, hpreE, hgood⟩
  let w := evalExp s x
  let t_setvar := WordSemStateFiniteExact.setVar i (.word w) t1
  let t2 := WordSemStateFiniteExact.setStore (.temp (BitVec.ofNat 5 dest)) (.word w)
    t_setvar
  have htw : WordSemStateFiniteExact.evaluate (.assign i (compileExp x)) t1 =
      (none, t_setvar) := by
    rw [evaluate_assign_rebound]
    simp only [hword, t_setvar, w]
  have hset : WordSemStateFiniteExact.evaluate
      (.set (.temp (BitVec.ofNat 5 dest)) (.var i)) t_setvar = (none, t2) := by
    rw [evaluate_set_rebound]
    have hguard : ¬ ((.temp (BitVec.ofNat 5 dest) : WordStoreHOL) = .handler ∨
        (.temp (BitVec.ofNat 5 dest) : WordStoreHOL) = .bitmapBase) := by
      simp
    rw [ite_eq_right hguard]
    simp only [WordSemStateFiniteExact.wordExp, WordSemStateFiniteExact.getVar,
      WordSemStateFiniteExact.setVar, t_setvar, t2, sptLookup_sptInsert_same]
  have hrun_p1 : WordSemStateFiniteExact.evaluate
      (.seq (.assign i (compileExp x))
        (.set (.temp (BitVec.ofNat 5 dest)) (.var i))) t1 = (none, t2) := by
    rw [evaluate_seq_rebound, htw]
    simp only [hset]
  have houter : WordSemStateFiniteExact.evaluate
      (.seq (.seq (.assign i (compileExp x))
        (.set (.temp (BitVec.ofNat 5 dest)) (.var i))) p9) t1 =
      WordSemStateFiniteExact.evaluate p9 t2 := by
    rw [evaluate_seq_rebound, hrun_p1]
  have hget' : WordSemStateFiniteExact.getVar 0 t2 = some retVal := by
    have hne0 : (0 : Nat) ≠ i := by omega
    simp only [WordSemStateFiniteExact.getVar, t2, t_setvar,
      WordSemStateFiniteExact.setStore, WordSemStateFiniteExact.setVar]
    rw [sptLookup_sptInsert_ne i 0 (.word w) t1.locals hne0]
    exact hget
  have hrel0 := stateRel_setVar s t1 cs2 t0 frame i (.word w) hrel
  have hrel2 := stateRel_regWrite_setStore s _ cs2 t0 frame dest w hlt hrel0
  refine ⟨t2, WordSemStateFiniteExact.evaluate p9 t2, ?_, ?_⟩
  · exact houter
  · dsimp only
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · simp only [t2, t_setvar, WordSemStateFiniteExact.setStore,
        WordSemStateFiniteExact.setVar]
    · exact hget'
    · simpa [t2, t_setvar, w] using hrel2
    · simp only [t2, t_setvar, WordSemStateFiniteExact.setStore,
        WordSemStateFiniteExact.setVar]

private theorem syntaxOk_of_aux_of_not_loop {width : Nat} [NeZero width]
    {p : Mini (BitVec width)} (h : syntaxOkAux p)
    (hnot : ∀ body : Mini (BitVec width), p ≠ .loopBody body) : syntaxOk p := by
  cases p with
  | loopBody body => exact absurd rfl (hnot body)
  | _ => exact h

private theorem compilePost_seq {width : Nat} [NeZero width] {β C F : Type}
    (r : Option (Mini (BitVec width))) (s1 s2 : MiniState width)
    (s3 : Sum (MiniState width) (MiniState width))
    (a b : Mini (BitVec width))
    (ih1 : CompilePost (width := width) (β := β) (C := C) (F := F)
      r s1 a (.inr s2))
    (ih2 : CompilePost (width := width) (β := β) (C := C) (F := F) r s2 b s3) :
    CompilePost (width := width) (β := β) (C := C) (F := F) r s1 (.seq a b) s3 := by
  intro n l i cs p1 l1 i1 cs1 cs2 t1 retVal p9 t0 frame hpre
  rcases hpre with ⟨hcomp, hrel, hpos, hsyn, hsub, hrec, hloop, hget, hgood⟩
  have hsyn' := hsyn
  simp only [syntaxOk, syntaxOkAux] at hsyn'
  obtain ⟨hsynA, hsynB⟩ := hsyn'
  have ha_not_loop : ∀ body : Mini (BitVec width), a ≠ .loopBody body := by
    intro body heq
    rw [heq] at hsynA
    simp [syntaxOkAux] at hsynA
  have hb_not_loop : ∀ body : Mini (BitVec width), b ≠ .loopBody body := by
    intro body heq
    rw [heq] at hsynB
    simp [syntaxOkAux] at hsynB
  rw [compile_seq] at hcomp
  obtain ⟨cp1, lA, iA, csA, hca⟩ : ∃ cp1 lA iA csA,
      compile n l i cs a = (cp1, lA, iA, csA) := by
    rcases h : compile n l i cs a with ⟨cp1, lA, iA, csA⟩
    exact ⟨cp1, lA, iA, csA, rfl⟩
  rw [hca] at hcomp
  dsimp only at hcomp
  obtain ⟨cp2, lB, iB, csB, hcb⟩ : ∃ cp2 lB iB csB,
      compile n lA iA csA b = (cp2, lB, iB, csB) := by
    rcases h : compile n lA iA csA b with ⟨cp2, lB, iB, csB⟩
    exact ⟨cp2, lB, iB, csB, rfl⟩
  rw [hcb] at hcomp
  dsimp only at hcomp
  simp only [Prod.mk.injEq] at hcomp
  rcases hcomp with ⟨hp1, hl1, hi1, hcs1⟩
  subst p1
  subst l1
  subst i1
  subst cs1
  have hab : codeSubset csA csB :=
    (compile_IMP_code_subset b n lA iA csA cp2 lB iB csB hcb).1
  have hsubA : codeSubset csA cs2 := codeSubset_trans csA csB cs2 ⟨hab, hsub⟩
  have hsynA_ok : syntaxOk a := syntaxOk_of_aux_of_not_loop hsynA ha_not_loop
  have hpre1 : compile n l i cs a = (cp1, lA, iA, csA) ∧
      stateRel s1 t1 cs2 t0 frame ∧ 0 < i ∧ syntaxOk a ∧
      codeSubset csA cs2 ∧
      (∀ body : Mini (BitVec width), r = some body →
        ∃ (l i : Nat) (cs : CodeAcc width) (p1 : WordLangProgHOL (BitVec width))
          (l1 i1 : Nat) (cs1 : CodeAcc width),
          compile n l i cs body = (p1, l1, i1, cs1) ∧
            0 < i ∧ syntaxOkAux body ∧ codeSubset cs1 cs2 ∧
            sptLookup n t1.code = some (1, .seq p1 (.return 0 [0]))) ∧
      (∀ body : Mini (BitVec width), a = .loopBody body →
        WordLangProgHOL.seq cp2 p9 = .return 0 [0] ∧
          sptLookup n t1.code = some (1, .seq cp1 (.return 0 [0]))) ∧
      WordSemStateFiniteExact.getVar 0 t1 = some retVal ∧
      goodDimindex width := by
    refine ⟨hca, hrel, hpos, hsynA_ok, hsubA, hrec, ?_, hget, hgood⟩
    intro body heq
    exact absurd heq (ha_not_loop body)
  obtain ⟨tA, resA, hEvalA, hMatchA⟩ := ih1 n l i cs cp1 lA iA csA cs2 t1
    retVal (.seq cp2 p9) t0 frame hpre1
  dsimp only at hMatchA
  obtain ⟨hresA, hposA, hstackA, hgetA, hrelA, hcodeA⟩ := hMatchA
  have hrecA : ∀ body : Mini (BitVec width), r = some body →
      ∃ (l i : Nat) (cs : CodeAcc width) (p1 : WordLangProgHOL (BitVec width))
        (l1 i1 : Nat) (cs1 : CodeAcc width),
        compile n l i cs body = (p1, l1, i1, cs1) ∧
          0 < i ∧ syntaxOkAux body ∧ codeSubset cs1 cs2 ∧
          sptLookup n tA.code = some (1, .seq p1 (.return 0 [0])) := by
    intro body hbody
    obtain ⟨l0, i0, cs0, p0, l0', i0', cs0', h0, hi0, hs0, hss0, hlook0⟩ :=
      hrec body hbody
    refine ⟨l0, i0, cs0, p0, l0', i0', cs0', h0, hi0, hs0, hss0, ?_⟩
    rw [hcodeA]
    exact hlook0
  have hsynB_ok : syntaxOk b := syntaxOk_of_aux_of_not_loop hsynB hb_not_loop
  have hpre2 : compile n lA iA csA b = (cp2, lB, iB, csB) ∧
      stateRel s2 tA cs2 t0 frame ∧ 0 < iA ∧ syntaxOk b ∧
      codeSubset csB cs2 ∧
      (∀ body : Mini (BitVec width), r = some body →
        ∃ (l i : Nat) (cs : CodeAcc width) (p1 : WordLangProgHOL (BitVec width))
          (l1 i1 : Nat) (cs1 : CodeAcc width),
          compile n l i cs body = (p1, l1, i1, cs1) ∧
            0 < i ∧ syntaxOkAux body ∧ codeSubset cs1 cs2 ∧
            sptLookup n tA.code = some (1, .seq p1 (.return 0 [0]))) ∧
      (∀ body : Mini (BitVec width), b = .loopBody body →
        p9 = .return 0 [0] ∧
          sptLookup n tA.code = some (1, .seq cp2 (.return 0 [0]))) ∧
      WordSemStateFiniteExact.getVar 0 tA = some retVal ∧
      goodDimindex width := by
    refine ⟨hcb, hrelA, hposA, hsynB_ok, hsub, hrecA, ?_, hgetA, hgood⟩
    intro body heq
    exact absurd heq (hb_not_loop body)
  obtain ⟨tB, resB, hEvalB, hMatchB⟩ := ih2 n lA iA csA cp2 lB iB csB cs2 tA
    retVal p9 t0 frame hpre2
  have hEvalOuter : WordSemStateFiniteExact.evaluate (.seq (.seq cp1 cp2) p9) t1 =
      resB := by
    rw [← evaluate_seqSeq cp1 cp2 p9 t1]
    rw [hEvalA, hresA, hEvalB]
  refine ⟨tB, resB, hEvalOuter, ?_⟩
  simpa [hstackA, hcodeA] using hMatchB

end Flapjack.Compiler.Backend.WordBignum
