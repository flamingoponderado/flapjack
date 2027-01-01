module

public import Flapjack.Compiler.Backend.WordBignum.Proofs.EvaluateRegs
public import Flapjack.Compiler.Backend.WordBignum.Proofs.Syntax
public import Flapjack.Compiler.Backend.WordBignum.Proofs.CompileEquations
public import Flapjack.Compiler.Backend.Semantics.WordSem.Props.StateLaws
public import Flapjack.Misc.Sptree.FromList2.Lookup
public import Flapjack.Compiler.Backend.StackRemove.Proofs.StackHeapWrites

@[expose] public section

/-! Correctness of the total executable mini-language compiler against the
source evaluator. The source theorem is `word_bignumProofScript.sml:compile_thm`;
`CompilePost` packages its postcondition so the inductive case lemmas can be
stated and checked separately. -/
namespace Flapjack.Compiler.Backend.WordBignum

open Flapjack
open Flapjack.Misc
open Flapjack.Compiler.Backend.StackRemove
open Flapjack.SetSep
open Flapjack.Compiler.Encoders.Asm

/-- The postcondition of HOL `compile_thm` for one source evaluation. This is
Flapjack-only packaging of the theorem's conclusion, not a separate HOL
declaration; the theorem keeps the shape. -/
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

private theorem compilePost_if_reg {width : Nat} [NeZero width] {β C F : Type}
    (r : Option (Mini (BitVec width))) (s1 : MiniState width)
    (s2 : Sum (MiniState width) (MiniState width))
    (cmp : Cmp) (r1 r2 : Nat) (p1 p2 : Mini (BitVec width))
    (hreg : r1 ∈ s1.regs.dom) (hri : evalRiPre s1 (.reg r2))
    (ih : CompilePost (width := width) (β := β) (C := C) (F := F) r s1
      (if wordCmpHOL cmp (evalExp s1 (.var r1)) (evalExp s1 (.var r2))
        then p1 else p2) s2) :
    CompilePost (width := width) (β := β) (C := C) (F := F) r s1
      (.ite cmp r1 (.reg r2) p1 p2) s2 := by
  intro n l i cs p1c l1 i1 cs1 cs2 t1 retVal p9 t0 frame hpre
  rcases hpre with ⟨hcomp, hrel, hpos, hsyn, hsub, hrec, hloop, hget, hgood⟩
  have hsyn' := hsyn
  simp only [syntaxOk, syntaxOkAux] at hsyn'
  obtain ⟨hr1lt, hri_lt, hsynA, hsynB⟩ := hsyn'
  have hp1_not_loop : ∀ body : Mini (BitVec width), p1 ≠ .loopBody body := by
    intro body heq
    rw [heq] at hsynA
    simp [syntaxOkAux] at hsynA
  have hp2_not_loop : ∀ body : Mini (BitVec width), p2 ≠ .loopBody body := by
    intro body heq
    rw [heq] at hsynB
    simp [syntaxOkAux] at hsynB
  have hsynA_ok : syntaxOk p1 := syntaxOk_of_aux_of_not_loop hsynA hp1_not_loop
  have hsynB_ok : syntaxOk p2 := syntaxOk_of_aux_of_not_loop hsynB hp2_not_loop
  have hr2lt : r2 < 25 := hri_lt r2 rfl
  have hr2dom : r2 ∈ s1.regs.dom := by
    simpa [evalRiPre, evalExpPre] using hri
  rw [compile_ite] at hcomp
  obtain ⟨cp1, lA, iA, csA, hca⟩ : ∃ cp1 lA iA csA,
      compile n l i cs p1 = (cp1, lA, iA, csA) := by
    rcases h : compile n l i cs p1 with ⟨cp1, lA, iA, csA⟩
    exact ⟨cp1, lA, iA, csA, rfl⟩
  rw [hca] at hcomp
  dsimp only at hcomp
  obtain ⟨cp2, lB, iB, csB, hcb⟩ : ∃ cp2 lB iB csB,
      compile n lA iA csA p2 = (cp2, lB, iB, csB) := by
    rcases h : compile n lA iA csA p2 with ⟨cp2, lB, iB, csB⟩
    exact ⟨cp2, lB, iB, csB, rfl⟩
  rw [hcb] at hcomp
  dsimp only at hcomp
  simp only [Prod.mk.injEq] at hcomp
  rcases hcomp with ⟨hp1, hl1, hi1, hcs1⟩
  subst p1c
  subst l1
  subst i1
  subst cs1
  have hab : codeSubset csA csB :=
    (compile_IMP_code_subset p2 n lA iA csA cp2 lB iB csB hcb).1
  have hsubA : codeSubset csA cs2 := codeSubset_trans csA csB cs2 ⟨hab, hsub⟩
  have hi_le_iA : i ≤ iA :=
    (compile_IMP_code_subset p1 n l i cs cp1 lA iA csA hca).2
  have hiA_le_iB : iA ≤ iB :=
    (compile_IMP_code_subset p2 n lA iA csA cp2 lB iB csB hcb).2
  have hiBpos : 0 < iB := by omega
  have hfd1 := stateRel_IN_FDOM s1 t1 cs2 t0 frame r1 ⟨hrel, hreg⟩
  have hfd2 := stateRel_IN_FDOM s1 t1 cs2 t0 frame r2 ⟨hrel, hr2dom⟩
  let w1 := evalExp s1 (.var r1)
  let w2 := evalExp s1 (.var r2)
  let tA := WordSemStateFiniteExact.setVar iB (.word w1) t1
  let t5 := WordSemStateFiniteExact.setVar (iB + 1) (.word w2) tA
  have hv1 : holFapply t1.store (.temp (BitVec.ofNat 5 r1)) = .word w1 := by
    simpa [w1, evalExp] using hfd1.2
  have hv2 : holFapply t1.store (.temp (BitVec.ofNat 5 r2)) = .word w2 := by
    simpa [w2, evalExp] using hfd2.2
  have hEvalTemp1 : WordSemStateFiniteExact.evaluate
      (seqTemp iB r1 (seqTemp (iB + 1) r2
        (.ite cmp iB (.reg (iB + 1)) cp1 cp2))) t1 =
      WordSemStateFiniteExact.evaluate
        (seqTemp (iB + 1) r2 (.ite cmp iB (.reg (iB + 1)) cp1 cp2)) tA := by
    rw [evaluate_seqTemp]
    rw [ite_eq_left hfd1.1]
    simp only [hv1, tA]
  have hdom2 : (.temp (BitVec.ofNat 5 r2)) ∈ tA.store.dom := by
    simpa [tA, WordSemStateFiniteExact.setVar] using hfd2.1
  have hv2' : holFapply tA.store (.temp (BitVec.ofNat 5 r2)) = .word w2 := by
    simpa [tA, WordSemStateFiniteExact.setVar] using hv2
  have hEvalTemp2 : WordSemStateFiniteExact.evaluate
      (seqTemp (iB + 1) r2 (.ite cmp iB (.reg (iB + 1)) cp1 cp2)) tA =
      WordSemStateFiniteExact.evaluate
        (.ite cmp iB (.reg (iB + 1)) cp1 cp2) t5 := by
    rw [evaluate_seqTemp]
    rw [ite_eq_left hdom2]
    simp only [hv2', t5]
  have hgv1 : WordSemStateFiniteExact.getVar iB t5 = some (.word w1) := by
    simp [t5, tA, WordSemStateFiniteExact.getVarSetVar]
  have hgv2 : WordSemStateFiniteExact.getVar (iB + 1) t5 = some (.word w2) := by
    simp [t5, WordSemStateFiniteExact.getVarSetVar]
  have hite : WordSemStateFiniteExact.evaluate
      (.ite cmp iB (.reg (iB + 1)) cp1 cp2) t5 =
      if wordCmpHOL cmp w1 w2 then
        WordSemStateFiniteExact.evaluate cp1 t5
      else WordSemStateFiniteExact.evaluate cp2 t5 := by
    rw [evaluate_ite_rebound]
    simp only [hgv1, WordSemStateFiniteExact.getVarImm, hgv2]
    rw [wordCmpWordWord]
    cases hcmp' : wordCmpHOL cmp w1 w2 with
    | true => simp
    | false => simp
  have hrelA : stateRel s1 tA cs2 t0 frame :=
    stateRel_setVar s1 t1 cs2 t0 frame iB (.word w1) hrel
  have hrelT5 : stateRel s1 t5 cs2 t0 frame :=
    stateRel_setVar s1 tA cs2 t0 frame (iB + 1) (.word w2) hrelA
  have hcodeT5 : t5.code = t1.code := by
    simp [t5, tA, WordSemStateFiniteExact.setVar]
  have hstackT5 : t5.stack = t1.stack := by
    simp [t5, tA, WordSemStateFiniteExact.setVar]
  have hgetT5 : WordSemStateFiniteExact.getVar 0 t5 = some retVal := by
    have h0a : (0 : Nat) ≠ iB := by omega
    have h0b : (0 : Nat) ≠ iB + 1 := by omega
    simpa [t5, tA, WordSemStateFiniteExact.getVarSetVar, h0b, h0a] using hget
  have hrecT5 : ∀ body : Mini (BitVec width), r = some body →
      ∃ (l i : Nat) (cs : CodeAcc width) (p1 : WordLangProgHOL (BitVec width))
        (l1 i1 : Nat) (cs1 : CodeAcc width),
        compile n l i cs body = (p1, l1, i1, cs1) ∧
          0 < i ∧ syntaxOkAux body ∧ codeSubset cs1 cs2 ∧
          sptLookup n t5.code = some (1, .seq p1 (.return 0 [0])) := by
    intro body hbody
    obtain ⟨l0, i0, cs0, p0, l0', i0', cs0', h0, hi0, hs0, hss0, hlook0⟩ :=
      hrec body hbody
    refine ⟨l0, i0, cs0, p0, l0', i0', cs0', h0, hi0, hs0, hss0, ?_⟩
    rw [hcodeT5]
    exact hlook0
  cases hcmp : wordCmpHOL cmp w1 w2 with
  | true =>
      have hcmpE : wordCmpHOL cmp (evalExp s1 (.var r1))
          (evalExp s1 (.var r2)) = true := by
        simpa [w1, w2] using hcmp
      have ihTrue : CompilePost (width := width) (β := β) (C := C) (F := F)
          r s1 p1 s2 := by
        simpa [hcmpE] using ih
      have hpreBranch : compile n l i cs p1 = (cp1, lA, iA, csA) ∧
          stateRel s1 t5 cs2 t0 frame ∧ 0 < i ∧ syntaxOk p1 ∧
          codeSubset csA cs2 ∧
          (∀ body : Mini (BitVec width), r = some body →
            ∃ (l i : Nat) (cs : CodeAcc width)
              (p1 : WordLangProgHOL (BitVec width))
              (l1 i1 : Nat) (cs1 : CodeAcc width),
              compile n l i cs body = (p1, l1, i1, cs1) ∧
                0 < i ∧ syntaxOkAux body ∧ codeSubset cs1 cs2 ∧
                sptLookup n t5.code = some (1, .seq p1 (.return 0 [0]))) ∧
          (∀ body : Mini (BitVec width), p1 = .loopBody body →
            p9 = .return 0 [0] ∧
              sptLookup n t5.code = some (1, .seq cp1 (.return 0 [0]))) ∧
          WordSemStateFiniteExact.getVar 0 t5 = some retVal ∧
          goodDimindex width := by
        refine ⟨hca, hrelT5, hpos, hsynA_ok, hsubA, hrecT5, ?_, hgetT5, hgood⟩
        intro body heq
        exact absurd heq (hp1_not_loop body)
      obtain ⟨t2, res, hEvalBranch, hMatchBranch⟩ := ihTrue n l i cs cp1 lA iA csA
        cs2 t5 retVal p9 t0 frame hpreBranch
      have hEvalCond : WordSemStateFiniteExact.evaluate
          (seqTemp iB r1 (seqTemp (iB + 1) r2
            (.ite cmp iB (.reg (iB + 1)) cp1 cp2))) t1 =
          WordSemStateFiniteExact.evaluate cp1 t5 := by
        rw [hEvalTemp1, hEvalTemp2, hite, ite_eq_left hcmp]
      have hEvalSeq : WordSemStateFiniteExact.evaluate
          (.seq (seqTemp iB r1 (seqTemp (iB + 1) r2
            (.ite cmp iB (.reg (iB + 1)) cp1 cp2))) p9) t1 =
          WordSemStateFiniteExact.evaluate (.seq cp1 p9) t5 := by
        simp only [evaluate_seq_rebound, hEvalCond]
      have hEvalOuter : WordSemStateFiniteExact.evaluate
          (.seq (seqTemp iB r1 (seqTemp (iB + 1) r2
            (.ite cmp iB (.reg (iB + 1)) cp1 cp2))) p9) t1 = res :=
        hEvalSeq.trans hEvalBranch
      refine ⟨t2, res, hEvalOuter, ?_⟩
      cases s2 with
      | inr s =>
          dsimp only at hMatchBranch ⊢
          obtain ⟨hresEq, _, hst, hget2, hrel2, hcd2⟩ := hMatchBranch
          exact ⟨hresEq, by omega, hst.trans hstackT5, hget2, hrel2,
            hcd2.trans hcodeT5⟩
      | inl s =>
          dsimp only at hMatchBranch ⊢
          obtain ⟨hresEq, _, hst, hget2, hrel2, hcd2⟩ := hMatchBranch
          exact ⟨hresEq, by omega, hst.trans hstackT5, hget2, hrel2,
            hcd2.trans hcodeT5⟩
  | false =>
      have hne : ¬ wordCmpHOL cmp w1 w2 = true := by
        rw [hcmp]
        simp
      have hcmpE : wordCmpHOL cmp (evalExp s1 (.var r1))
          (evalExp s1 (.var r2)) = false := by
        simpa [w1, w2] using hcmp
      have ihFalse : CompilePost (width := width) (β := β) (C := C) (F := F)
          r s1 p2 s2 := by
        simpa [hcmpE] using ih
      have hpreBranch : compile n lA iA csA p2 = (cp2, lB, iB, csB) ∧
          stateRel s1 t5 cs2 t0 frame ∧ 0 < iA ∧ syntaxOk p2 ∧
          codeSubset csB cs2 ∧
          (∀ body : Mini (BitVec width), r = some body →
            ∃ (l i : Nat) (cs : CodeAcc width)
              (p1 : WordLangProgHOL (BitVec width))
              (l1 i1 : Nat) (cs1 : CodeAcc width),
              compile n l i cs body = (p1, l1, i1, cs1) ∧
                0 < i ∧ syntaxOkAux body ∧ codeSubset cs1 cs2 ∧
                sptLookup n t5.code = some (1, .seq p1 (.return 0 [0]))) ∧
          (∀ body : Mini (BitVec width), p2 = .loopBody body →
            p9 = .return 0 [0] ∧
              sptLookup n t5.code = some (1, .seq cp2 (.return 0 [0]))) ∧
          WordSemStateFiniteExact.getVar 0 t5 = some retVal ∧
          goodDimindex width := by
        refine ⟨hcb, hrelT5, by omega, hsynB_ok, hsub, hrecT5, ?_, hgetT5, hgood⟩
        intro body heq
        exact absurd heq (hp2_not_loop body)
      obtain ⟨t2, res, hEvalBranch, hMatchBranch⟩ := ihFalse n lA iA csA cp2 lB iB
        csB cs2 t5 retVal p9 t0 frame hpreBranch
      have hEvalCond : WordSemStateFiniteExact.evaluate
          (seqTemp iB r1 (seqTemp (iB + 1) r2
            (.ite cmp iB (.reg (iB + 1)) cp1 cp2))) t1 =
          WordSemStateFiniteExact.evaluate cp2 t5 := by
        rw [hEvalTemp1, hEvalTemp2, hite, ite_eq_right hne]
      have hEvalSeq : WordSemStateFiniteExact.evaluate
          (.seq (seqTemp iB r1 (seqTemp (iB + 1) r2
            (.ite cmp iB (.reg (iB + 1)) cp1 cp2))) p9) t1 =
          WordSemStateFiniteExact.evaluate (.seq cp2 p9) t5 := by
        simp only [evaluate_seq_rebound, hEvalCond]
      have hEvalOuter : WordSemStateFiniteExact.evaluate
          (.seq (seqTemp iB r1 (seqTemp (iB + 1) r2
            (.ite cmp iB (.reg (iB + 1)) cp1 cp2))) p9) t1 = res :=
        hEvalSeq.trans hEvalBranch
      refine ⟨t2, res, hEvalOuter, ?_⟩
      cases s2 with
      | inr s =>
          dsimp only at hMatchBranch ⊢
          obtain ⟨hresEq, _, hst, hget2, hrel2, hcd2⟩ := hMatchBranch
          exact ⟨hresEq, by omega, hst.trans hstackT5, hget2, hrel2,
            hcd2.trans hcodeT5⟩
      | inl s =>
          dsimp only at hMatchBranch ⊢
          obtain ⟨hresEq, _, hst, hget2, hrel2, hcd2⟩ := hMatchBranch
          exact ⟨hresEq, by omega, hst.trans hstackT5, hget2, hrel2,
            hcd2.trans hcodeT5⟩

private theorem compilePost_if_imm {width : Nat} [NeZero width] {β C F : Type}
    (r : Option (Mini (BitVec width))) (s1 : MiniState width)
    (s2 : Sum (MiniState width) (MiniState width))
    (cmp : Cmp) (r1 : Nat) (imm : BitVec width) (p1 p2 : Mini (BitVec width))
    (hreg : r1 ∈ s1.regs.dom)
    (ih : CompilePost (width := width) (β := β) (C := C) (F := F) r s1
      (if wordCmpHOL cmp (evalExp s1 (.var r1)) (evalRi s1 (.imm imm))
        then p1 else p2) s2) :
    CompilePost (width := width) (β := β) (C := C) (F := F) r s1
      (.ite cmp r1 (.imm imm) p1 p2) s2 := by
  intro n l i cs p1c l1 i1 cs1 cs2 t1 retVal p9 t0 frame hpre
  rcases hpre with ⟨hcomp, hrel, hpos, hsyn, hsub, hrec, hloop, hget, hgood⟩
  have hsyn' := hsyn
  simp only [syntaxOk, syntaxOkAux] at hsyn'
  obtain ⟨hr1lt, hri_lt, hsynA, hsynB⟩ := hsyn'
  have hp1_not_loop : ∀ body : Mini (BitVec width), p1 ≠ .loopBody body := by
    intro body heq
    rw [heq] at hsynA
    simp [syntaxOkAux] at hsynA
  have hp2_not_loop : ∀ body : Mini (BitVec width), p2 ≠ .loopBody body := by
    intro body heq
    rw [heq] at hsynB
    simp [syntaxOkAux] at hsynB
  have hsynA_ok : syntaxOk p1 := syntaxOk_of_aux_of_not_loop hsynA hp1_not_loop
  have hsynB_ok : syntaxOk p2 := syntaxOk_of_aux_of_not_loop hsynB hp2_not_loop
  rw [compile_ite] at hcomp
  obtain ⟨cp1, lA, iA, csA, hca⟩ : ∃ cp1 lA iA csA,
      compile n l i cs p1 = (cp1, lA, iA, csA) := by
    rcases h : compile n l i cs p1 with ⟨cp1, lA, iA, csA⟩
    exact ⟨cp1, lA, iA, csA, rfl⟩
  rw [hca] at hcomp
  dsimp only at hcomp
  obtain ⟨cp2, lB, iB, csB, hcb⟩ : ∃ cp2 lB iB csB,
      compile n lA iA csA p2 = (cp2, lB, iB, csB) := by
    rcases h : compile n lA iA csA p2 with ⟨cp2, lB, iB, csB⟩
    exact ⟨cp2, lB, iB, csB, rfl⟩
  rw [hcb] at hcomp
  dsimp only at hcomp
  simp only [Prod.mk.injEq] at hcomp
  rcases hcomp with ⟨hp1, hl1, hi1, hcs1⟩
  subst p1c
  subst l1
  subst i1
  subst cs1
  have hab : codeSubset csA csB :=
    (compile_IMP_code_subset p2 n lA iA csA cp2 lB iB csB hcb).1
  have hsubA : codeSubset csA cs2 := codeSubset_trans csA csB cs2 ⟨hab, hsub⟩
  have hi_le_iA : i ≤ iA :=
    (compile_IMP_code_subset p1 n l i cs cp1 lA iA csA hca).2
  have hiA_le_iB : iA ≤ iB :=
    (compile_IMP_code_subset p2 n lA iA csA cp2 lB iB csB hcb).2
  have hiBpos : 0 < iB := by omega
  have hfd1 := stateRel_IN_FDOM s1 t1 cs2 t0 frame r1 ⟨hrel, hreg⟩
  let w1 := evalExp s1 (.var r1)
  let t5 := WordSemStateFiniteExact.setVar iB (.word w1) t1
  have hv1 : holFapply t1.store (.temp (BitVec.ofNat 5 r1)) = .word w1 := by
    simpa [w1, evalExp] using hfd1.2
  have hEvalTemp1 : WordSemStateFiniteExact.evaluate
      (seqTemp iB r1 (.ite cmp iB (.imm imm) cp1 cp2)) t1 =
      WordSemStateFiniteExact.evaluate (.ite cmp iB (.imm imm) cp1 cp2) t5 := by
    rw [evaluate_seqTemp]
    rw [ite_eq_left hfd1.1]
    simp only [hv1, t5]
  have hgv1 : WordSemStateFiniteExact.getVar iB t5 = some (.word w1) := by
    simp [t5, WordSemStateFiniteExact.getVarSetVar]
  have hite : WordSemStateFiniteExact.evaluate
      (.ite cmp iB (.imm imm) cp1 cp2) t5 =
      if wordCmpHOL cmp w1 imm then
        WordSemStateFiniteExact.evaluate cp1 t5
      else WordSemStateFiniteExact.evaluate cp2 t5 := by
    rw [evaluate_ite_rebound]
    simp only [hgv1, WordSemStateFiniteExact.getVarImm, wordCmpWordWord]
    cases hcmp' : wordCmpHOL cmp w1 imm with
    | true => simp
    | false => simp
  have hrelT5 : stateRel s1 t5 cs2 t0 frame :=
    stateRel_setVar s1 t1 cs2 t0 frame iB (.word w1) hrel
  have hcodeT5 : t5.code = t1.code := by
    simp [t5, WordSemStateFiniteExact.setVar]
  have hstackT5 : t5.stack = t1.stack := by
    simp [t5, WordSemStateFiniteExact.setVar]
  have hgetT5 : WordSemStateFiniteExact.getVar 0 t5 = some retVal := by
    have h0a : (0 : Nat) ≠ iB := by omega
    simpa [t5, WordSemStateFiniteExact.getVarSetVar, h0a] using hget
  have hrecT5 : ∀ body : Mini (BitVec width), r = some body →
      ∃ (l i : Nat) (cs : CodeAcc width) (p1 : WordLangProgHOL (BitVec width))
        (l1 i1 : Nat) (cs1 : CodeAcc width),
        compile n l i cs body = (p1, l1, i1, cs1) ∧
          0 < i ∧ syntaxOkAux body ∧ codeSubset cs1 cs2 ∧
          sptLookup n t5.code = some (1, .seq p1 (.return 0 [0])) := by
    intro body hbody
    obtain ⟨l0, i0, cs0, p0, l0', i0', cs0', h0, hi0, hs0, hss0, hlook0⟩ :=
      hrec body hbody
    refine ⟨l0, i0, cs0, p0, l0', i0', cs0', h0, hi0, hs0, hss0, ?_⟩
    rw [hcodeT5]
    exact hlook0
  cases hcmp : wordCmpHOL cmp w1 imm with
  | true =>
      have hcmpE : wordCmpHOL cmp (evalExp s1 (.var r1))
          (evalRi s1 (.imm imm)) = true := by
        simpa [w1, evalRi] using hcmp
      have ihTrue : CompilePost (width := width) (β := β) (C := C) (F := F)
          r s1 p1 s2 := by
        simpa [hcmpE] using ih
      have hpreBranch : compile n l i cs p1 = (cp1, lA, iA, csA) ∧
          stateRel s1 t5 cs2 t0 frame ∧ 0 < i ∧ syntaxOk p1 ∧
          codeSubset csA cs2 ∧
          (∀ body : Mini (BitVec width), r = some body →
            ∃ (l i : Nat) (cs : CodeAcc width)
              (p1 : WordLangProgHOL (BitVec width))
              (l1 i1 : Nat) (cs1 : CodeAcc width),
              compile n l i cs body = (p1, l1, i1, cs1) ∧
                0 < i ∧ syntaxOkAux body ∧ codeSubset cs1 cs2 ∧
                sptLookup n t5.code = some (1, .seq p1 (.return 0 [0]))) ∧
          (∀ body : Mini (BitVec width), p1 = .loopBody body →
            p9 = .return 0 [0] ∧
              sptLookup n t5.code = some (1, .seq cp1 (.return 0 [0]))) ∧
          WordSemStateFiniteExact.getVar 0 t5 = some retVal ∧
          goodDimindex width := by
        refine ⟨hca, hrelT5, hpos, hsynA_ok, hsubA, hrecT5, ?_, hgetT5, hgood⟩
        intro body heq
        exact absurd heq (hp1_not_loop body)
      obtain ⟨t2, res, hEvalBranch, hMatchBranch⟩ := ihTrue n l i cs cp1 lA iA csA
        cs2 t5 retVal p9 t0 frame hpreBranch
      have hEvalCond : WordSemStateFiniteExact.evaluate
          (seqTemp iB r1 (.ite cmp iB (.imm imm) cp1 cp2)) t1 =
          WordSemStateFiniteExact.evaluate cp1 t5 := by
        rw [hEvalTemp1, hite, ite_eq_left hcmp]
      have hEvalSeq : WordSemStateFiniteExact.evaluate
          (.seq (seqTemp iB r1 (.ite cmp iB (.imm imm) cp1 cp2)) p9) t1 =
          WordSemStateFiniteExact.evaluate (.seq cp1 p9) t5 := by
        simp only [evaluate_seq_rebound, hEvalCond]
      have hEvalOuter : WordSemStateFiniteExact.evaluate
          (.seq (seqTemp iB r1 (.ite cmp iB (.imm imm) cp1 cp2)) p9) t1 = res :=
        hEvalSeq.trans hEvalBranch
      refine ⟨t2, res, hEvalOuter, ?_⟩
      cases s2 with
      | inr s =>
          dsimp only at hMatchBranch ⊢
          obtain ⟨hresEq, _, hst, hget2, hrel2, hcd2⟩ := hMatchBranch
          exact ⟨hresEq, by omega, hst.trans hstackT5, hget2, hrel2,
            hcd2.trans hcodeT5⟩
      | inl s =>
          dsimp only at hMatchBranch ⊢
          obtain ⟨hresEq, _, hst, hget2, hrel2, hcd2⟩ := hMatchBranch
          exact ⟨hresEq, by omega, hst.trans hstackT5, hget2, hrel2,
            hcd2.trans hcodeT5⟩
  | false =>
      have hne : ¬ wordCmpHOL cmp w1 imm = true := by
        rw [hcmp]
        simp
      have hcmpE : wordCmpHOL cmp (evalExp s1 (.var r1))
          (evalRi s1 (.imm imm)) = false := by
        simpa [w1, evalRi] using hcmp
      have ihFalse : CompilePost (width := width) (β := β) (C := C) (F := F)
          r s1 p2 s2 := by
        simpa [hcmpE] using ih
      have hpreBranch : compile n lA iA csA p2 = (cp2, lB, iB, csB) ∧
          stateRel s1 t5 cs2 t0 frame ∧ 0 < iA ∧ syntaxOk p2 ∧
          codeSubset csB cs2 ∧
          (∀ body : Mini (BitVec width), r = some body →
            ∃ (l i : Nat) (cs : CodeAcc width)
              (p1 : WordLangProgHOL (BitVec width))
              (l1 i1 : Nat) (cs1 : CodeAcc width),
              compile n l i cs body = (p1, l1, i1, cs1) ∧
                0 < i ∧ syntaxOkAux body ∧ codeSubset cs1 cs2 ∧
                sptLookup n t5.code = some (1, .seq p1 (.return 0 [0]))) ∧
          (∀ body : Mini (BitVec width), p2 = .loopBody body →
            p9 = .return 0 [0] ∧
              sptLookup n t5.code = some (1, .seq cp2 (.return 0 [0]))) ∧
          WordSemStateFiniteExact.getVar 0 t5 = some retVal ∧
          goodDimindex width := by
        refine ⟨hcb, hrelT5, by omega, hsynB_ok, hsub, hrecT5, ?_, hgetT5, hgood⟩
        intro body heq
        exact absurd heq (hp2_not_loop body)
      obtain ⟨t2, res, hEvalBranch, hMatchBranch⟩ := ihFalse n lA iA csA cp2 lB iB
        csB cs2 t5 retVal p9 t0 frame hpreBranch
      have hEvalCond : WordSemStateFiniteExact.evaluate
          (seqTemp iB r1 (.ite cmp iB (.imm imm) cp1 cp2)) t1 =
          WordSemStateFiniteExact.evaluate cp2 t5 := by
        rw [hEvalTemp1, hite, ite_eq_right hne]
      have hEvalSeq : WordSemStateFiniteExact.evaluate
          (.seq (seqTemp iB r1 (.ite cmp iB (.imm imm) cp1 cp2)) p9) t1 =
          WordSemStateFiniteExact.evaluate (.seq cp2 p9) t5 := by
        simp only [evaluate_seq_rebound, hEvalCond]
      have hEvalOuter : WordSemStateFiniteExact.evaluate
          (.seq (seqTemp iB r1 (.ite cmp iB (.imm imm) cp1 cp2)) p9) t1 = res :=
        hEvalSeq.trans hEvalBranch
      refine ⟨t2, res, hEvalOuter, ?_⟩
      cases s2 with
      | inr s =>
          dsimp only at hMatchBranch ⊢
          obtain ⟨hresEq, _, hst, hget2, hrel2, hcd2⟩ := hMatchBranch
          exact ⟨hresEq, by omega, hst.trans hstackT5, hget2, hrel2,
            hcd2.trans hcodeT5⟩
      | inl s =>
          dsimp only at hMatchBranch ⊢
          obtain ⟨hresEq, _, hst, hget2, hrel2, hcd2⟩ := hMatchBranch
          exact ⟨hresEq, by omega, hst.trans hstackT5, hget2, hrel2,
            hcd2.trans hcodeT5⟩

private theorem compilePost_if {width : Nat} [NeZero width] {β C F : Type}
    (r : Option (Mini (BitVec width))) (s1 : MiniState width)
    (s2 : Sum (MiniState width) (MiniState width))
    (cmp : Cmp) (r1 : Nat) (ri : WordRegImm (BitVec width))
    (p1 p2 : Mini (BitVec width))
    (hreg : r1 ∈ s1.regs.dom) (hri : evalRiPre s1 ri)
    (ih : CompilePost (width := width) (β := β) (C := C) (F := F) r s1
      (if wordCmpHOL cmp (evalExp s1 (.var r1)) (evalRi s1 ri)
        then p1 else p2) s2) :
    CompilePost (width := width) (β := β) (C := C) (F := F) r s1
      (.ite cmp r1 ri p1 p2) s2 := by
  cases ri with
  | reg r2 =>
      exact compilePost_if_reg r s1 s2 cmp r1 r2 p1 p2 hreg hri ih
  | imm imm =>
      exact compilePost_if_imm r s1 s2 cmp r1 imm p1 p2 hreg ih

private theorem evaluate_call_none_some_eq {width : Nat} [NeZero width] {C F : Type}
    (n : Nat) (args2 : List Nat) (t : WordSemStateFiniteExact width C F)
    (xs : List (WordLocW width)) (prog : WordLangProgHOL (BitVec width))
    (ss : Option Nat)
    (hgetVars : WordSemStateFiniteExact.getVars args2 t = some xs)
    (hfind : wordSemFindCode (some n)
        (wordSemAddRetLoc (ReturnValue := List Nat)
          (ReturnNames := WordLangCutsetsHOL)
          (ReturnHandler := WordLangProgHOL (BitVec width)) none xs)
        t.code t.stackSize = some (xs, prog, ss))
    (hclk : t.clock ≠ 0)
    (hbadret : wordSemBadFunReturn
        (WordSemStateFiniteExact.evaluate prog
          (WordSemStateFiniteExact.callEnv xs ss
            (WordSemStateFiniteExact.decClock t))).1 = false) :
    WordSemStateFiniteExact.evaluate (.call none (some n) args2 none) t =
      WordSemStateFiniteExact.evaluate prog
        (WordSemStateFiniteExact.callEnv xs ss
          (WordSemStateFiniteExact.decClock t)) := by
  have hcall := (WordSemStateFiniteExact.evaluate_def_rebound (width := width) (C := C)
    (F := F)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t none none
    (some n) args2
  rw [hcall]
  have hbad : wordSemBadDestArgs (some n) args2 = false := by
    simp [wordSemBadDestArgs]
  simp [hgetVars, hbad, hfind, hclk, hbadret]

private theorem evaluate_return_badFunReturn_false {width : Nat} [NeZero width] {C F : Type}
    (n : Nat) (ms : List Nat) (s : WordSemStateFiniteExact width C F) :
    wordSemBadFunReturn
        (WordSemStateFiniteExact.evaluate (.return n ms) s).1 = false := by
  rw [evaluate_return_rebound]
  cases WordSemStateFiniteExact.getVar n s with
  | none => simp [wordSemBadFunReturn]
  | some v =>
      cases v with
      | word w => simp [wordSemBadFunReturn]
      | loc l1 l2 =>
          cases WordSemStateFiniteExact.getVars ms s with
          | none => simp [wordSemBadFunReturn]
          | some ys => simp [wordSemBadFunReturn]

private theorem stateRel_decClock_callEnv {width : Nat} [NeZero width] {β C F : Type}
    (s : MiniState width) (t : WordSemStateFiniteExact width C F)
    (cs : β × List (CodeEntry width))
    (t0 : WordSemStateFiniteExact width C F)
    (frame : ((BitVec width × WordLocW width) → Prop) → Prop)
    (args : List (WordLocW width)) (size : Option Nat)
    (hrel : stateRel s t cs t0 frame) :
    stateRel (decClock s)
      (WordSemStateFiniteExact.callEnv args size
        (WordSemStateFiniteExact.decClock t)) cs t0 frame := by
  obtain ⟨hc, ha, hr, hcode, hdiv, htd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14⟩ := hrel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · simp [decClock, WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.decClock, hc]
  · simpa [decClock, WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.decClock] using ha
  · simpa [decClock, WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.decClock] using hr
  · simpa [WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.decClock] using hcode
  · simpa [WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.decClock] using hdiv
  · simpa [WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.decClock] using htd
  · simpa [WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.decClock] using h1
  · simpa [WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.decClock] using h2
  · simpa [WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.decClock] using h3
  · simpa [WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.decClock] using h4
  · simpa [WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.decClock] using h5
  · simpa [WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.decClock] using h6
  · simpa [WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.decClock] using h7
  · simpa [WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.decClock] using h8
  · simpa [WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.decClock] using h9
  · simpa [WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.decClock] using h10
  · simpa [WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.decClock] using h11
  · simpa [WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.decClock] using h12
  · simpa [WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.decClock] using h13
  · intro name hname
    simpa [WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.decClock] using h14 name hname

private theorem compilePost_loopBodyRet {width : Nat} [NeZero width] {β C F : Type}
    (r : Option (Mini (BitVec width))) (s1 s2 : MiniState width)
    (p : Mini (BitVec width))
    (ih : CompilePost (width := width) (β := β) (C := C) (F := F) r s1 p (.inr s2)) :
    CompilePost (width := width) (β := β) (C := C) (F := F) r s1
      (.loopBody p) (.inr s2) := by
  intro n l i cs p1 l1 i1 cs1 cs2 t1 retVal p9 t0 frame hpre
  rcases hpre with ⟨hcomp, hrel, hpos, hsyn, hsub, hrec, hloop, hget, hgood⟩
  have hsyn' := hsyn
  simp only [syntaxOk] at hsyn'
  have hp_not_loop : ∀ body : Mini (BitVec width), p ≠ .loopBody body := by
    intro body heq
    rw [heq] at hsyn'
    simp [syntaxOkAux] at hsyn'
  have hsynp : syntaxOk p := syntaxOk_of_aux_of_not_loop hsyn' hp_not_loop
  rw [compile_loopBody] at hcomp
  refine ih n l i cs p1 l1 i1 cs1 cs2 t1 retVal p9 t0 frame ?_
  refine ⟨hcomp, hrel, hpos, hsynp, hsub, hrec, ?_, hget, hgood⟩
  intro body heq
  exact absurd heq (hp_not_loop body)

private theorem compilePost_loopBodyCont {width : Nat} [NeZero width] {β C F : Type}
    (r : Option (Mini (BitVec width))) (s1 s2 s3 : MiniState width)
    (p : Mini (BitVec width)) (hclock : s2.clock ≠ 0)
    (ih1 : CompilePost (width := width) (β := β) (C := C) (F := F) r s1 p (.inl s2))
    (ih2 : CompilePost (width := width) (β := β) (C := C) (F := F) r
      (decClock s2) (.loopBody p) (.inr s3)) :
    CompilePost (width := width) (β := β) (C := C) (F := F) r s1
      (.loopBody p) (.inr s3) := by
  intro n l i cs p1 l1 i1 cs1 cs2 t1 retVal p9 t0 frame hpre
  rcases hpre with ⟨hcomp, hrel, hpos, hsyn, hsub, hrec, hloop, hget, hgood⟩
  have hcompLoop := hcomp
  have hsyn' := hsyn
  simp only [syntaxOk] at hsyn'
  have hp_not_loop : ∀ body : Mini (BitVec width), p ≠ .loopBody body := by
    intro body heq
    rw [heq] at hsyn'
    simp [syntaxOkAux] at hsyn'
  have hsynp : syntaxOk p := syntaxOk_of_aux_of_not_loop hsyn' hp_not_loop
  rw [compile_loopBody] at hcomp
  obtain ⟨hp9, hlookup⟩ := hloop p rfl
  have hpre1 : compile n l i cs p = (p1, l1, i1, cs1) ∧
      stateRel s1 t1 cs2 t0 frame ∧ 0 < i ∧ syntaxOk p ∧
      codeSubset cs1 cs2 ∧
      (∀ body : Mini (BitVec width), r = some body →
        ∃ (l i : Nat) (cs : CodeAcc width) (p1 : WordLangProgHOL (BitVec width))
          (l1 i1 : Nat) (cs1 : CodeAcc width),
          compile n l i cs body = (p1, l1, i1, cs1) ∧
            0 < i ∧ syntaxOkAux body ∧ codeSubset cs1 cs2 ∧
            sptLookup n t1.code = some (1, .seq p1 (.return 0 [0]))) ∧
      (∀ body : Mini (BitVec width), p = .loopBody body →
        p9 = .return 0 [0] ∧
          sptLookup n t1.code = some (1, .seq p1 (.return 0 [0]))) ∧
      WordSemStateFiniteExact.getVar 0 t1 = some retVal ∧
      goodDimindex width := by
    refine ⟨hcomp, hrel, hpos, hsynp, hsub, hrec, ?_, hget, hgood⟩
    intro body heq
    exact absurd heq (hp_not_loop body)
  obtain ⟨t2, res1, hEval1, hMatch1⟩ := ih1 n l i cs p1 l1 i1 cs1 cs2 t1
    retVal p9 t0 frame hpre1
  dsimp only at hMatch1
  obtain ⟨hres1, hpos1, hstack1, hget2, hrel2, hcode2⟩ := hMatch1
  have hclk2 : t2.clock ≠ 0 := by
    intro hzero
    exact hclock (hrel2.1.trans hzero)
  let tCall := WordSemStateFiniteExact.callEnv [retVal] (sptLookup n t2.stackSize)
    (WordSemStateFiniteExact.decClock t2)
  have hrelCall : stateRel (decClock s2) tCall cs2 t0 frame :=
    stateRel_decClock_callEnv s2 t2 cs2 t0 frame [retVal]
      (sptLookup n t2.stackSize) hrel2
  have hlookZero : sptLookup 0 (sptFromList2 [retVal]) = some retVal := by
    rw [sptLookupFromList2]
    simp [sptFromList, sptLookup]
  have hgetCall : WordSemStateFiniteExact.getVar 0 tCall = some retVal := by
    simp only [WordSemStateFiniteExact.getVar, tCall, WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.decClock]
    exact hlookZero
  have hstackCall : tCall.stack = t1.stack := by
    simpa [tCall, WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.decClock] using hstack1
  have hcodeCall : tCall.code = t1.code := by
    simpa [tCall, WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.decClock] using hcode2
  have hrecCall : ∀ body : Mini (BitVec width), r = some body →
      ∃ (l i : Nat) (cs : CodeAcc width) (p1 : WordLangProgHOL (BitVec width))
        (l1 i1 : Nat) (cs1 : CodeAcc width),
        compile n l i cs body = (p1, l1, i1, cs1) ∧
          0 < i ∧ syntaxOkAux body ∧ codeSubset cs1 cs2 ∧
          sptLookup n tCall.code = some (1, .seq p1 (.return 0 [0])) := by
    intro body hbody
    obtain ⟨l0, i0, cs0, p0, l0', i0', cs0', h0, hi0, hs0, hss0, hlook0⟩ :=
      hrec body hbody
    refine ⟨l0, i0, cs0, p0, l0', i0', cs0', h0, hi0, hs0, hss0, ?_⟩
    rw [hcodeCall]
    exact hlook0
  have hlookCall : sptLookup n tCall.code =
      some (1, .seq p1 (.return 0 [0])) := by
    rw [hcodeCall]
    exact hlookup
  have hpre2 : compile n l i cs (.loopBody p) = (p1, l1, i1, cs1) ∧
      stateRel (decClock s2) tCall cs2 t0 frame ∧ 0 < i ∧
      syntaxOk (.loopBody p) ∧ codeSubset cs1 cs2 ∧
      (∀ body : Mini (BitVec width), r = some body →
        ∃ (l i : Nat) (cs : CodeAcc width) (p1 : WordLangProgHOL (BitVec width))
          (l1 i1 : Nat) (cs1 : CodeAcc width),
          compile n l i cs body = (p1, l1, i1, cs1) ∧
            0 < i ∧ syntaxOkAux body ∧ codeSubset cs1 cs2 ∧
            sptLookup n tCall.code = some (1, .seq p1 (.return 0 [0]))) ∧
      (∀ body : Mini (BitVec width), Mini.loopBody p = Mini.loopBody body →
        p9 = .return 0 [0] ∧
          sptLookup n tCall.code = some (1, .seq p1 (.return 0 [0]))) ∧
      WordSemStateFiniteExact.getVar 0 tCall = some retVal ∧
      goodDimindex width := by
    refine ⟨hcompLoop, hrelCall, hpos, hsyn, hsub, hrecCall, ?_, hgetCall, hgood⟩
    intro body heq
    cases heq
    exact ⟨hp9, hlookCall⟩
  obtain ⟨t2', res2, hEval2, hMatch2⟩ := ih2 n l i cs p1 l1 i1 cs1 cs2 tCall
    retVal p9 t0 frame hpre2
  dsimp only at hMatch2
  obtain ⟨hres2, hpos2, hstack2, hget2', hrel3, hcode2'⟩ := hMatch2
  have hgetVars0 : WordSemStateFiniteExact.getVars [0] t2 = some [retVal] := by
    simp [WordSemStateFiniteExact.getVars, hget2]
  have hfind : wordSemFindCode (some n)
      (wordSemAddRetLoc (ReturnValue := List Nat)
        (ReturnNames := WordLangCutsetsHOL)
        (ReturnHandler := WordLangProgHOL (BitVec width)) none [retVal])
      t2.code t2.stackSize =
      some ([retVal], .seq p1 (.return 0 [0]), sptLookup n t2.stackSize) := by
    simp [wordSemFindCode, wordSemAddRetLoc, hcode2, hlookup]
  have hevalProg : WordSemStateFiniteExact.evaluate
      (.seq p1 (.return 0 [0])) tCall = res2 := by
    rw [← hp9]
    exact hEval2
  have hbadret2 : wordSemBadFunReturn
      (WordSemStateFiniteExact.evaluate (.seq p1 (.return 0 [0])) tCall).1 = false := by
    rw [hevalProg, hres2, hp9]
    exact evaluate_return_badFunReturn_false 0 [0] t2'
  have hcallEval := evaluate_call_none_some_eq n [0] t2 [retVal]
    (.seq p1 (.return 0 [0])) (sptLookup n t2.stackSize) hgetVars0 hfind hclk2 hbadret2
  have hEvalFinal : WordSemStateFiniteExact.evaluate (.seq p1 p9) t1 = res2 := by
    rw [hEval1, hres1, hcallEval, hevalProg]
  refine ⟨t2', res2, hEvalFinal, ?_⟩
  dsimp only
  exact ⟨hres2, hpos2, hstack2.trans hstackCall, hget2', hrel3,
    hcode2'.trans hcodeCall⟩

private theorem setStoreLookupSame {width : Nat} [NeZero width] {C F : Type}
    (t : WordSemStateFiniteExact width C F) (key : WordStoreHOL) (value : WordLocW width) :
    (WordSemStateFiniteExact.setStore key value t).store.lookup key = some value := by
  unfold WordSemStateFiniteExact.setStore
  simp only [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL, ite_true]

private theorem setStoreLookupNe {width : Nat} [NeZero width] {C F : Type}
    (t : WordSemStateFiniteExact width C F) (key : WordStoreHOL) (value : WordLocW width)
    (other : WordStoreHOL) (hne : other ≠ key) :
    (WordSemStateFiniteExact.setStore key value t).store.lookup other =
      t.store.lookup other := by
  unfold WordSemStateFiniteExact.setStore
  simp only [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL, hne, ite_false]

private theorem tempIn1_ne_tempIn2 : tempIn1 ≠ tempIn2 := by
  unfold tempIn1 tempIn2
  decide

private theorem tempIn1_ne_tempOut : tempIn1 ≠ tempOut := by
  unfold tempIn1 tempOut
  decide

private theorem tempIn2_ne_tempOut : tempIn2 ≠ tempOut := by
  unfold tempIn2 tempOut
  decide

private def seqBase (a : Address) : WordStoreHOL :=
  match a with
  | .out => tempOut
  | .in2 => tempIn2
  | .in1 => tempIn1

private theorem seqIndex_eq_seqBase {width : Nat} [NeZero width]
    (i r : Nat) (a : Address) (p : WordLangProgHOL (BitVec width)) :
    seqIndex i r a p = .seq (.assign i (.op .add
      [.lookup (seqBase a),
       .shift .lsl (.lookup (.temp (BitVec.ofNat 5 r)))
         (.const (BitVec.ofNat width (wordShiftAmount width)))])) p := by
  cases a
  all_goals rfl

private theorem wordShiftHOL_lsl_shift {width : Nat} [NeZero width]
    (w : BitVec width) (hgood : goodDimindex width) :
    wordShiftHOL .lsl w (BitVec.ofNat width (wordShiftAmount width)).toNat =
      some (w * bytesInWord width) := by
  rcases hgood with rfl | rfl
  · have hw : wordShiftAmount 32 = 2 := by simp [wordShiftAmount]
    have hcond : ¬ (wordShiftAmount 32 % 2 ^ 32 ≠ 0 ∧
        32 ≤ wordShiftAmount 32 % 2 ^ 32) := by
      rw [hw]
      decide
    have hto : (BitVec.ofNat 32 (wordShiftAmount 32)).toNat =
        wordShiftAmount 32 % 2 ^ 32 := by
      simp [BitVec.toNat_ofNat]
    have hshift := shiftEqBytesInWord (width := 32) w (Or.inl rfl)
    unfold wordShiftHOL
    rw [hto]
    simp only [hcond, ite_false]
    rw [hshift]
  · have hw : wordShiftAmount 64 = 3 := by simp [wordShiftAmount]
    have hcond : ¬ (wordShiftAmount 64 % 2 ^ 64 ≠ 0 ∧
        64 ≤ wordShiftAmount 64 % 2 ^ 64) := by
      rw [hw]
      decide
    have hto : (BitVec.ofNat 64 (wordShiftAmount 64)).toNat =
        wordShiftAmount 64 % 2 ^ 64 := by
      simp [BitVec.toNat_ofNat]
    have hshift := shiftEqBytesInWord (width := 64) w (Or.inr rfl)
    unfold wordShiftHOL
    rw [hto]
    simp only [hcond, ite_false]
    rw [hshift]

private theorem wordExp_add_lookup_shift {width : Nat} [NeZero width] {C F : Type}
    (t : WordSemStateFiniteExact width C F) (a : Address) (r : Nat)
    (b w : BitVec width) (hgood : goodDimindex width)
    (hbase : t.store.lookup (seqBase a) = some (.word b))
    (hreg : t.store.lookup (.temp (BitVec.ofNat 5 r)) = some (.word w)) :
    WordSemStateFiniteExact.wordExp t
      (.op .add [.lookup (seqBase a),
        .shift .lsl (.lookup (.temp (BitVec.ofNat 5 r)))
          (.const (BitVec.ofNat width (wordShiftAmount width)))]) =
      some (.word (b + w * bytesInWord width)) := by
  have hshift := wordShiftHOL_lsl_shift w hgood
  simp only [WordSemStateFiniteExact.wordExp, WordSemStateFiniteExact.getStore,
    List.attach_cons, List.attach_nil, List.map_cons, List.map_nil,
    hbase, hreg, hshift, Option.map_some, theWords, wordOpHOL, wordOp,
    List.foldr_cons, List.foldr_nil]
  simp

private theorem evaluate_seqIndex {width : Nat} [NeZero width] {C F : Type}
    (i r : Nat) (a : Address) (p : WordLangProgHOL (BitVec width))
    (t : WordSemStateFiniteExact width C F) (b w : BitVec width)
    (hgood : goodDimindex width)
    (hbase : t.store.lookup (seqBase a) = some (.word b))
    (hreg : t.store.lookup (.temp (BitVec.ofNat 5 r)) = some (.word w)) :
    WordSemStateFiniteExact.evaluate (seqIndex i r a p) t =
      WordSemStateFiniteExact.evaluate p
        (WordSemStateFiniteExact.setVar i (.word (b + w * bytesInWord width)) t) := by
  rw [seqIndex_eq_seqBase]
  have hword := wordExp_add_lookup_shift t a r b w hgood hbase hreg
  have hevalassign : WordSemStateFiniteExact.evaluate
      (.assign i (.op .add [.lookup (seqBase a),
        .shift .lsl (.lookup (.temp (BitVec.ofNat 5 r)))
          (.const (BitVec.ofNat width (wordShiftAmount width)))])) t =
      (none, WordSemStateFiniteExact.setVar i (.word (b + w * bytesInWord width)) t) := by
    rw [evaluate_assign_rebound, hword]
  rw [evaluate_seq_rebound, hevalassign]

private theorem starWordList_mem {width : Nat} [NeZero width] {β : Type}
    (base : BitVec width) (xs : List β) (index : Nat) (hb : index < xs.length)
    {rest : ((BitVec width × β) → Prop) → Prop}
    {m : BitVec width → β} {dm : BitVec width → Prop}
    (hstar : SetSep.star (Misc.wordList base xs) rest (SetSep.fun2Set (m, dm))) :
    m (base + bytesInWord width * BitVec.ofNat width index) = xs[index] ∧
      dm (base + bytesInWord width * BitVec.ofNat width index) := by
  rcases hstar with ⟨first, second, partition, hlist, hrest⟩
  have hmem := StackHeap.wordListNth base xs first index hb hlist
  have hin : SetSep.fun2Set (m, dm)
      (base + bytesInWord width * BitVec.ofNat width index, xs[index]) := by
    rw [← partition.1]
    exact Or.inl hmem
  exact (SetSep.fun2SetThm m dm _ _).mp hin

private theorem bitVec_ofNat_toNat {width : Nat} [NeZero width] (w : BitVec width) :
    BitVec.ofNat width w.toNat = w := by
  apply BitVec.eq_of_toNat_eq
  simp

private theorem arrayRel_read_word {width : Nat} [NeZero width]
    (arr : Address → List (BitVec width))
    (v1 v2 v3 : Option (WordLocW width))
    (m : BitVec width → WordLocW width) (dm : BitVec width → Bool)
    (frame : ((BitVec width × WordLocW width) → Prop) → Prop)
    (ha : arrayRel arr v1 v2 v3 m dm frame)
    (a : Address) (w : BitVec width)
    (hbound : w.toNat < (arr a).length) :
    ∃ (base : BitVec width),
      (match a with | .in1 => v1 | .in2 => v2 | .out => v3) = some (.word base) ∧
      m (base + w * bytesInWord width) = .word (holEl w.toNat (arr a)) ∧
      dm (base + w * bytesInWord width) = true := by
  rcases ha with ⟨a1, a2, a3, rest1, rest2, hv1, hv2, hv3, hs1, hs2, hs3⟩
  let heapSet : (BitVec width × WordLocW width → Prop) :=
    SetSep.fun2Set (m, fun x => dm x = true)
  let mapWord : List (BitVec width) → List (WordLocW width) :=
    fun xs => xs.map (fun x => WordLocW.word x)
  have haw : ∀ (base : BitVec width) (xs : List (BitVec width))
      (rest : ((BitVec width × WordLocW width) → Prop) → Prop)
      (hindex : w.toNat < xs.length)
      (hstar : SetSep.star (Misc.wordList base (mapWord xs)) rest heapSet),
      m (base + w * bytesInWord width) = .word (holEl w.toNat xs) ∧
        dm (base + w * bytesInWord width) = true := by
    intro base xs rest hindex hstar
    have hboundMap : w.toNat < (mapWord xs).length := by simpa [mapWord] using hindex
    have hmem := starWordList_mem base (mapWord xs) w.toNat hboundMap hstar
    have hof := bitVec_ofNat_toNat w
    have hmul : bytesInWord width * BitVec.ofNat width w.toNat = w * bytesInWord width := by
      rw [hof, BitVec.mul_comm]
    rw [hmul] at hmem
    have hval : (mapWord xs)[w.toNat]'hboundMap = .word (holEl w.toNat xs) := by
      simp only [mapWord, List.getElem_map]
      rw [← holEl_eq_getElem w.toNat xs hindex]
    refine ⟨?_, ?_⟩
    · rw [hmem.1, hval]
    · rw [hmem.2]
  cases a with
  | in1 =>
    have hs1' : SetSep.star (Misc.wordList a1 (mapWord (arr .in1)))
        (SetSep.star (Misc.wordList a3 (mapWord (arr .out))) rest1) heapSet := by
      rw [← SetSep.starAssoc] at hs1
      simpa [mapWord, heapSet] using hs1
    have hlen : w.toNat < (arr .in1).length := by simpa using hbound
    obtain ⟨hmem, hdom⟩ := haw a1 (arr .in1) _ hlen hs1'
    exact ⟨a1, hv1, hmem, hdom⟩
  | in2 =>
    have hs2' : SetSep.star (Misc.wordList a2 (mapWord (arr .in2)))
        (SetSep.star (Misc.wordList a3 (mapWord (arr .out))) rest2) heapSet := by
      rw [← SetSep.starAssoc] at hs2
      simpa [mapWord, heapSet] using hs2
    have hlen : w.toNat < (arr .in2).length := by simpa using hbound
    obtain ⟨hmem, hdom⟩ := haw a2 (arr .in2) _ hlen hs2'
    exact ⟨a2, hv2, hmem, hdom⟩
  | out =>
    have hlen : w.toNat < (arr .out).length := by simpa using hbound
    have hs3' : SetSep.star (Misc.wordList a3 (mapWord (arr .out))) frame heapSet := by
      simpa [mapWord, heapSet] using hs3
    obtain ⟨hmem, hdom⟩ := haw a3 (arr .out) _ hlen hs3'
    exact ⟨a3, hv3, hmem, hdom⟩

private theorem stateRel_read_word {width : Nat} [NeZero width] {β C F : Type}
    (s : MiniState width) (t : WordSemStateFiniteExact width C F)
    (cs : β × List (CodeEntry width))
    (t0 : WordSemStateFiniteExact width C F)
    (frame : ((BitVec width × WordLocW width) → Prop) → Prop)
    (hrel : stateRel s t cs t0 frame) (a : Address) (w : BitVec width)
    (hbound : w.toNat < (s.arrays a).length) :
    ∃ (base : BitVec width),
      t.store.lookup (seqBase a) = some (.word base) ∧
      t.memory (base + w * bytesInWord width) = .word (holEl w.toNat (s.arrays a)) ∧
      t.mdomain (base + w * bytesInWord width) = true := by
  obtain ⟨_, ha, _⟩ := hrel
  obtain ⟨base, hlook, hmem, hdom⟩ := arrayRel_read_word s.arrays
    (t.store.lookup tempIn1) (t.store.lookup tempIn2) (t.store.lookup tempOut)
    t.memory t.mdomain frame ha a w hbound
  refine ⟨base, ?_, hmem, hdom⟩
  cases a
  all_goals simpa [seqBase] using hlook

private theorem starMiddle {α : Type} (p q r : (α → Prop) → Prop) :
    SetSep.star p (SetSep.star q r) = SetSep.star (SetSep.star q p) r := by
  rw [SetSep.starAssoc, SetSep.starComm p q]

private theorem stateRel_store_exists {width : Nat} [NeZero width] {β C F : Type}
    (s : MiniState width) (t : WordSemStateFiniteExact width C F)
    (cs : β × List (CodeEntry width))
    (t0 : WordSemStateFiniteExact width C F)
    (frame : ((BitVec width × WordLocW width) → Prop) → Prop)
    (w wr : BitVec width) (base : BitVec width)
    (hbound : w.toNat < (s.arrays .out).length)
    (hbase : t.store.lookup tempOut = some (.word base))
    (hrel : stateRel s t cs t0 frame) :
    stateRel (arrayWrite .out ((s.arrays .out).set w.toNat wr) s)
      { t with memory := fun key =>
          if key = base + w * bytesInWord width then .word wr else t.memory key }
      cs t0 frame := by
  obtain ⟨hc, ha, hr, hcode, hdiv, htd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14⟩ := hrel
  rcases ha with ⟨a1, a2, a3, rest1, rest2, hv1, hv2, hv3, hs1, hs2, hs3⟩
  have hbase3 : a3 = base := by
    apply WordLocW.word.inj
    exact Option.some.inj (hv3.symm.trans hbase)
  subst a3
  let outWords : List (WordLocW width) :=
    (s.arrays .out).map (fun x => WordLocW.word x)
  let in1Words : List (WordLocW width) :=
    (s.arrays .in1).map (fun x => WordLocW.word x)
  let in2Words : List (WordLocW width) :=
    (s.arrays .in2).map (fun x => WordLocW.word x)
  let heapSet : (BitVec width × WordLocW width → Prop) :=
    SetSep.fun2Set (t.memory, fun x => t.mdomain x = true)
  have hboundWords : w.toNat < outWords.length := by simpa [outWords] using hbound
  have hof := bitVec_ofNat_toNat w
  have hmuladdr : base + bytesInWord width * BitVec.ofNat width w.toNat =
      base + w * bytesInWord width := by
    rw [hof, BitVec.mul_comm]
  have hwordSet : outWords.set w.toNat (.word wr) =
      ((s.arrays .out).set w.toNat wr).map (fun x => WordLocW.word x) := by
    simp [outWords]
  let dom : BitVec width → Prop := fun x => t.mdomain x = true
  have hs1' : SetSep.star (Misc.wordList base outWords)
      (SetSep.star (Misc.wordList a1 in1Words) rest1) heapSet := by
    have h := hs1
    rw [SetSep.starComm (Misc.wordList a1 in1Words) (Misc.wordList base outWords)] at h
    rw [← SetSep.starAssoc] at h
    simpa [heapSet, in1Words, outWords] using h
  have hs2' : SetSep.star (Misc.wordList base outWords)
      (SetSep.star (Misc.wordList a2 in2Words) rest2) heapSet := by
    have h := hs2
    rw [SetSep.starComm (Misc.wordList a2 in2Words) (Misc.wordList base outWords)] at h
    rw [← SetSep.starAssoc] at h
    simpa [heapSet, in2Words, outWords] using h
  have hs3' : SetSep.star (Misc.wordList base outWords) frame heapSet := by
    simpa [heapSet, outWords] using hs3
  have hwrite1 := StackHeapWrites.stackWrite (width := width)
    (values := outWords) (base := base)
    (frame := SetSep.star (Misc.wordList a1 in1Words) rest1)
    (memory := t.memory) (domain := dom) w.toNat (.word wr) ⟨hs1', hboundWords⟩
  have hwrite2 := StackHeapWrites.stackWrite (width := width)
    (values := outWords) (base := base)
    (frame := SetSep.star (Misc.wordList a2 in2Words) rest2)
    (memory := t.memory) (domain := dom) w.toNat (.word wr) ⟨hs2', hboundWords⟩
  have hwrite3 := StackHeapWrites.stackWrite (width := width)
    (values := outWords) (base := base) (frame := frame)
    (memory := t.memory) (domain := dom) w.toNat (.word wr) ⟨hs3', hboundWords⟩
  simp only [hmuladdr, hwordSet] at hwrite1 hwrite2 hwrite3
  let newOut : List (WordLocW width) :=
    ((s.arrays .out).set w.toNat wr).map (fun x => WordLocW.word x)
  have hw1 : SetSep.star (SetSep.star (Misc.wordList a1 in1Words)
      (Misc.wordList base newOut)) rest1
      (SetSep.fun2Set ((fun key => if key = base + w * bytesInWord width
          then .word wr else t.memory key), dom)) := by
    rw [starMiddle] at hwrite1
    simpa [newOut, dom, heapSet] using hwrite1
  have hw2 : SetSep.star (SetSep.star (Misc.wordList a2 in2Words)
      (Misc.wordList base newOut)) rest2
      (SetSep.fun2Set ((fun key => if key = base + w * bytesInWord width
          then .word wr else t.memory key), dom)) := by
    rw [starMiddle] at hwrite2
    simpa [newOut, dom, heapSet] using hwrite2
  have hw3 : SetSep.star (Misc.wordList base newOut) frame
      (SetSep.fun2Set ((fun key => if key = base + w * bytesInWord width
          then .word wr else t.memory key), dom)) := by
    simpa [newOut, dom, heapSet] using hwrite3
  refine ⟨?_, ?_, ?_, hcode, hdiv, htd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · simpa [arrayWrite] using hc
  · refine ⟨a1, a2, base, rest1, rest2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hv1
    · simpa using hv2
    · simpa using hv3
    · simpa [arrayWrite, in1Words, newOut, heapSet] using hw1
    · simpa [arrayWrite, in2Words, newOut, heapSet] using hw2
    · simpa [arrayWrite, newOut, heapSet] using hw3
  · intro a v hv
    have hv' : s.regs.lookup a = some v := by simpa [arrayWrite] using hv
    have hoda := hr a v hv'
    refine ⟨hoda.1, ?_⟩
    simpa [WordSemStateFiniteExact.setStore] using hoda.2
  · simpa using h1
  · simpa using h2
  · simpa using h3
  · simpa using h4
  · simpa using h5
  · simpa using h6
  · simpa using h7
  · simpa using h8
  · simpa using h9
  · simpa using h10
  · simpa using h11
  · simpa using h12
  · simpa using h13
  · intro name hname
    simpa using h14 name hname

private theorem storeLookupTempWord {width : Nat} [NeZero width] {β C F : Type}
    (s : MiniState width) (t : WordSemStateFiniteExact width C F)
    (cs : β × List (CodeEntry width))
    (t0 : WordSemStateFiniteExact width C F)
    (frame : ((BitVec width × WordLocW width) → Prop) → Prop)
    (r : Nat) (w : BitVec width)
    (hrel : stateRel s t cs t0 frame) (hlook : s.regs.lookup r = some w) :
    t.store.lookup (.temp (BitVec.ofNat 5 r)) = some (.word w) := by
  have hdom : r ∈ s.regs.dom := by
    simp [HolFiniteMapExact.dom, hlook]
  have hfd := stateRel_IN_FDOM s t cs t0 frame r ⟨hrel, hdom⟩
  have hne : t.store.lookup (.temp (BitVec.ofNat 5 r)) ≠ none := by
    simpa [HolFiniteMapExact.dom] using hfd.1
  cases hl : t.store.lookup (.temp (BitVec.ofNat 5 r)) with
  | none => exact absurd hl hne
  | some v =>
    have hv : v = .word w := by
      rw [← holFapply_of_lookup hl, hfd.2, holFapply_of_lookup hlook]
    rw [hv]

private theorem compilePost_store {width : Nat} [NeZero width] {β C F : Type}
    (rec : Option (Mini (BitVec width))) (s : MiniState width)
    (r1 r2 : Nat) (w wr : BitVec width)
    (hpreE : s.regs.lookup r2 = some w ∧ s.regs.lookup r1 = some wr ∧
      w.toNat < (s.arrays .out).length) :
    CompilePost (width := width) (β := β) (C := C) (F := F) rec s
      (.store r1 r2) (.inr (arrayWrite .out ((s.arrays .out).set w.toNat wr) s)) := by
  intro n l i cs p1c l1 i1 cs1 cs2 t1 retVal p9 t0 frame hpre
  rcases hpre with ⟨hcomp, hrel, hpos, hsyn, hsub, hrec, hloop, hget, hgood⟩
  have hsyn' := hsyn
  simp only [syntaxOk, syntaxOkAux] at hsyn'
  obtain ⟨hr1lt, hr2lt⟩ := hsyn'
  rw [compile_store] at hcomp
  simp only [Prod.mk.injEq] at hcomp
  rcases hcomp with ⟨hp1, hl1, hi1, hcs1⟩
  subst p1c
  subst l1
  subst i1
  subst cs1
  obtain ⟨base, hbaseLook, _, hdom⟩ :=
    stateRel_read_word s t1 cs2 t0 frame hrel .out w hpreE.2.2
  have htemp1 := storeLookupTempWord s t1 cs2 t0 frame r1 wr hrel hpreE.2.1
  have htemp2 := storeLookupTempWord s t1 cs2 t0 frame r2 w hrel hpreE.1
  have hfd1 := stateRel_IN_FDOM s t1 cs2 t0 frame r1
    ⟨hrel, by simp [HolFiniteMapExact.dom, hpreE.2.1]⟩
  have hfw1 : holFapply t1.store (.temp (BitVec.ofNat 5 r1)) = .word wr := by
    rw [hfd1.2, holFapply_of_lookup hpreE.2.1]
  let addr := base + w * bytesInWord width
  let tA := WordSemStateFiniteExact.setVar i (.word wr) t1
  let tB := WordSemStateFiniteExact.setVar (i + 1) (.word addr) tA
  let t_store : WordSemStateFiniteExact width C F :=
    { tB with memory := fun key =>
        if key = base + w * bytesInWord width then .word wr else tB.memory key }
  let body : WordLangProgHOL (BitVec width) := .store (.var (i + 1)) i
  have htemp1dom : (.temp (BitVec.ofNat 5 r1)) ∈ t1.store.dom := hfd1.1
  have hbaseA : tA.store.lookup (seqBase .out) = some (.word base) := by
    simpa [tA, WordSemStateFiniteExact.setVar] using hbaseLook
  have hreg2A : tA.store.lookup (.temp (BitVec.ofNat 5 r2)) = some (.word w) := by
    simpa [tA, WordSemStateFiniteExact.setVar] using htemp2
  have hevalTemp : WordSemStateFiniteExact.evaluate
      (seqTemp i r1 (seqIndex (i + 1) r2 .out body)) t1 =
      WordSemStateFiniteExact.evaluate (seqIndex (i + 1) r2 .out body) tA := by
    rw [evaluate_seqTemp, ite_eq_left htemp1dom]
    simp only [hfw1, tA]
  have hevalSeqIndex : WordSemStateFiniteExact.evaluate
      (seqIndex (i + 1) r2 .out body) tA =
      WordSemStateFiniteExact.evaluate body tB :=
    evaluate_seqIndex (i + 1) r2 .out body tA base w hgood hbaseA hreg2A
  have hgetAddrB : WordSemStateFiniteExact.getVar (i + 1) tB = some (.word addr) := by
    simp [tB, WordSemStateFiniteExact.getVarSetVar]
  have hgetValB : WordSemStateFiniteExact.getVar i tB = some (.word wr) := by
    simp [tB, tA, WordSemStateFiniteExact.getVarSetVar]
  have hwordAddrB : WordSemStateFiniteExact.wordExp tB (.var (i + 1)) =
      some (.word addr) := by
    simp only [WordSemStateFiniteExact.wordExp, hgetAddrB]
  have hdomB : tB.mdomain addr = true := by
    simpa [tB, tA, WordSemStateFiniteExact.setVar] using hdom
  have hmemStore : WordSemStateFiniteExact.memStore addr (.word wr) tB =
      some t_store := by
    unfold WordSemStateFiniteExact.memStore
    rw [show tB.mdomain addr = true from hdomB]
    simp only [ite_true]
    rfl
  have hevalStore : WordSemStateFiniteExact.evaluate body tB = (none, t_store) := by
    rw [show body = .store (.var (i + 1)) i from rfl, evaluate_store_rebound]
    simp only [hwordAddrB, hgetValB, hmemStore]
  have hEvalTempFinal : WordSemStateFiniteExact.evaluate
      (seqTemp i r1 (seqIndex (i + 1) r2 .out body)) t1 = (none, t_store) := by
    rw [hevalTemp, hevalSeqIndex, hevalStore]
  have hEvalFinal : WordSemStateFiniteExact.evaluate
      (.seq (seqTemp i r1 (seqIndex (i + 1) r2 .out body)) p9) t1 =
      WordSemStateFiniteExact.evaluate p9 t_store := by
    rw [evaluate_seq_rebound, hEvalTempFinal]
  have hrelA : stateRel s tA cs2 t0 frame :=
    stateRel_setVar s t1 cs2 t0 frame i (.word wr) hrel
  have hrelB : stateRel s tB cs2 t0 frame :=
    stateRel_setVar s tA cs2 t0 frame (i + 1) (.word addr) hrelA
  have hbaseB : tB.store.lookup tempOut = some (.word base) := by
    simpa [tB, tA, WordSemStateFiniteExact.setVar, seqBase] using hbaseLook
  have hrelStore : stateRel (arrayWrite .out ((s.arrays .out).set w.toNat wr) s)
      t_store cs2 t0 frame := by
    have h := stateRel_store_exists s tB cs2 t0 frame w wr base hpreE.2.2
      hbaseB hrelB
    simpa [t_store] using h
  refine ⟨t_store, WordSemStateFiniteExact.evaluate p9 t_store, hEvalFinal, ?_⟩
  dsimp only
  refine ⟨rfl, by omega, ?_, ?_, ?_, ?_⟩
  · simp [t_store, tB, tA, WordSemStateFiniteExact.setVar]
  · have hlocals : t_store.locals =
        sptInsert (i + 1) (.word addr) (sptInsert i (.word wr) t1.locals) := by
      simp [t_store, tB, tA, WordSemStateFiniteExact.setVar]
    have h0i : (0 : Nat) ≠ i := by omega
    have h0i1 : (0 : Nat) ≠ i + 1 := by omega
    simp only [WordSemStateFiniteExact.getVar, hlocals]
    rw [sptLookup_sptInsert_ne (i + 1) 0 (.word addr)
      (sptInsert i (.word wr) t1.locals) h0i1]
    rw [sptLookup_sptInsert_ne i 0 (.word wr) t1.locals h0i]
    simpa [WordSemStateFiniteExact.getVar] using hget
  · simpa [t_store] using hrelStore
  · simp [t_store, tB, tA, WordSemStateFiniteExact.setVar]

private theorem compilePost_load {width : Nat} [NeZero width] {β C F : Type}
    (rec : Option (Mini (BitVec width))) (s : MiniState width)
    (r1 r2 : Nat) (a : Address) (w : BitVec width)
    (hpreE : s.regs.lookup r2 = some w ∧ w.toNat < (s.arrays a).length) :
    CompilePost (width := width) (β := β) (C := C) (F := F) rec s
      (.load r1 r2 a) (.inr (regWrite r1 (some (holEl w.toNat (s.arrays a))) s)) := by
  intro n l i cs p1c l1 i1 cs1 cs2 t1 retVal p9 t0 frame hpre
  rcases hpre with ⟨hcomp, hrel, hpos, hsyn, hsub, hrec, hloop, hget, hgood⟩
  have hsyn' := hsyn
  simp only [syntaxOk, syntaxOkAux] at hsyn'
  obtain ⟨hr1lt, hr2lt⟩ := hsyn'
  rw [compile_load] at hcomp
  simp only [Prod.mk.injEq] at hcomp
  rcases hcomp with ⟨hp1, hl1, hi1, hcs1⟩
  subst p1c
  subst l1
  subst i1
  subst cs1
  let val := holEl w.toNat (s.arrays a)
  obtain ⟨base, hbaseLook, hmem, hdom⟩ :=
    stateRel_read_word s t1 cs2 t0 frame hrel a w hpreE.2
  have hr2dom : r2 ∈ s.regs.dom := by
    simp [HolFiniteMapExact.dom, hpreE.1]
  have hfd2 := stateRel_IN_FDOM s t1 cs2 t0 frame r2 ⟨hrel, hr2dom⟩
  have hreg : t1.store.lookup (.temp (BitVec.ofNat 5 r2)) = some (.word w) := by
    have hne : t1.store.lookup (.temp (BitVec.ofNat 5 r2)) ≠ none := by
      simpa [HolFiniteMapExact.dom] using hfd2.1
    cases hl : t1.store.lookup (.temp (BitVec.ofNat 5 r2)) with
    | none => exact absurd hl hne
    | some v =>
      have hv : v = .word w := by
        rw [← holFapply_of_lookup hl, hfd2.2, holFapply_of_lookup hpreE.1]
      rw [hv]
  let addr := base + w * bytesInWord width
  let t_addr := WordSemStateFiniteExact.setVar i (.word addr) t1
  let t_load := WordSemStateFiniteExact.setVar (i + 1) (.word val) t_addr
  let t2 := WordSemStateFiniteExact.setStore
    (.temp (BitVec.ofNat 5 r1)) (.word val) t_load
  have hgeti : WordSemStateFiniteExact.getVar i t_addr = some (.word addr) := by
    simp [t_addr, WordSemStateFiniteExact.getVarSetVar]
  have hmemLoad : WordSemStateFiniteExact.memLoad addr t_addr = some (.word val) := by
    unfold WordSemStateFiniteExact.memLoad
    simp only [t_addr, WordSemStateFiniteExact.setVar]
    rw [hdom]
    simp only [ite_true]
    simpa [addr, val] using congrArg some hmem
  have hwordLoad : WordSemStateFiniteExact.wordExp t_addr (.load (.var i)) =
      some (.word val) := by
    simp only [WordSemStateFiniteExact.wordExp, hgeti, hmemLoad]
  have hevalAssignLoad : WordSemStateFiniteExact.evaluate
      (.assign (i + 1) (.load (.var i))) t_addr = (none, t_load) := by
    rw [evaluate_assign_rebound, hwordLoad]
  have hgetLoad : WordSemStateFiniteExact.getVar (i + 1) t_load = some (.word val) := by
    simp [t_load, WordSemStateFiniteExact.getVarSetVar]
  have hwordSet : WordSemStateFiniteExact.wordExp t_load (.var (i + 1)) =
      some (.word val) := by
    simp only [WordSemStateFiniteExact.wordExp, hgetLoad]
  have hguard : ¬ ((.temp (BitVec.ofNat 5 r1) : WordStoreHOL) = .handler ∨
      (.temp (BitVec.ofNat 5 r1) : WordStoreHOL) = .bitmapBase) := by
    simp
  have hevalSet : WordSemStateFiniteExact.evaluate
      (.set (.temp (BitVec.ofNat 5 r1)) (.var (i + 1))) t_load = (none, t2) := by
    rw [evaluate_set_rebound, ite_eq_right hguard, hwordSet]
  let body : WordLangProgHOL (BitVec width) :=
    .seq (.assign (i + 1) (.load (.var i)))
      (.set (.temp (BitVec.ofNat 5 r1)) (.var (i + 1)))
  have hEvalSeqIndex : WordSemStateFiniteExact.evaluate (seqIndex i r2 a body) t1 =
      WordSemStateFiniteExact.evaluate body t_addr :=
    evaluate_seqIndex i r2 a body t1 base w hgood hbaseLook hreg
  have hEvalBody : WordSemStateFiniteExact.evaluate body t_addr = (none, t2) := by
    simp only [body, evaluate_seq_rebound, hevalAssignLoad, hevalSet]
  have hEvalFinal : WordSemStateFiniteExact.evaluate (.seq (seqIndex i r2 a body) p9) t1 =
      WordSemStateFiniteExact.evaluate p9 t2 := by
    rw [evaluate_seq_rebound, hEvalSeqIndex, hEvalBody]
  have hrel1 : stateRel s t_addr cs2 t0 frame :=
    stateRel_setVar s t1 cs2 t0 frame i (.word addr) hrel
  have hrel2 : stateRel s t_load cs2 t0 frame :=
    stateRel_setVar s t_addr cs2 t0 frame (i + 1) (.word val) hrel1
  have hrelFinal : stateRel (regWrite r1 (some val) s) t2 cs2 t0 frame :=
    stateRel_regWrite_setStore s t_load cs2 t0 frame r1 val hr1lt hrel2
  refine ⟨t2, WordSemStateFiniteExact.evaluate p9 t2, hEvalFinal, ?_⟩
  dsimp only
  refine ⟨rfl, by omega, ?_, ?_, ?_, ?_⟩
  · simp [t2, t_load, t_addr, WordSemStateFiniteExact.setStore,
      WordSemStateFiniteExact.setVar]
  · have hlocals : t2.locals =
        sptInsert (i + 1) (.word val) (sptInsert i (.word addr) t1.locals) := by
      simp [t2, t_load, t_addr, WordSemStateFiniteExact.setStore,
        WordSemStateFiniteExact.setVar]
    have h0i : (0 : Nat) ≠ i := by omega
    have h0i1 : (0 : Nat) ≠ i + 1 := by omega
    simp only [WordSemStateFiniteExact.getVar, hlocals]
    rw [sptLookup_sptInsert_ne (i + 1) 0 (.word val)
      (sptInsert i (.word addr) t1.locals) h0i1]
    rw [sptLookup_sptInsert_ne i 0 (.word addr) t1.locals h0i]
    simpa [WordSemStateFiniteExact.getVar] using hget
  · simpa [val] using hrelFinal
  · simp [t2, t_load, t_addr, WordSemStateFiniteExact.setStore,
      WordSemStateFiniteExact.setVar]

private theorem stateRel_swap_exists {width : Nat} [NeZero width] {β C F : Type}
    (s : MiniState width) (t : WordSemStateFiniteExact width C F)
    (cs : β × List (CodeEntry width))
    (t0 : WordSemStateFiniteExact width C F)
    (frame : ((BitVec width × WordLocW width) → Prop) → Prop)
    (i : Nat) (hrel : stateRel s t cs t0 frame) :
    ∃ (a1 a2 a3 : BitVec width),
      t.store.lookup tempIn1 = some (.word a1) ∧
      t.store.lookup tempIn2 = some (.word a2) ∧
      t.store.lookup tempOut = some (.word a3) ∧
      stateRel (arrayWrite .in1 (s.arrays .in2) (arrayWrite .in2 (s.arrays .in1) s))
        (WordSemStateFiniteExact.setStore tempIn2 (.word a1)
          (WordSemStateFiniteExact.setStore tempIn1 (.word a2)
            (WordSemStateFiniteExact.setVar i (.word a1) t)))
        cs t0 frame := by
  obtain ⟨hc, ha, hr, hcode, hdiv, htd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14⟩ := hrel
  rcases ha with ⟨a1, a2, a3, rest1, rest2, hv1, hv2, hv3, hs1, hs2, hs3⟩
  let tSwap := WordSemStateFiniteExact.setStore tempIn2 (.word a1)
    (WordSemStateFiniteExact.setStore tempIn1 (.word a2)
      (WordSemStateFiniteExact.setVar i (.word a1) t))
  have hswapIn1 : tSwap.store.lookup tempIn1 = some (.word a2) := by
    rw [show tSwap.store.lookup tempIn1 =
      (WordSemStateFiniteExact.setStore tempIn1 (.word a2)
        (WordSemStateFiniteExact.setVar i (.word a1) t)).store.lookup tempIn1 from ?_]
    · exact setStoreLookupSame (WordSemStateFiniteExact.setVar i (.word a1) t)
        tempIn1 (.word a2)
    · exact setStoreLookupNe _ tempIn2 (.word a1) tempIn1 tempIn1_ne_tempIn2
  have hswapIn2 : tSwap.store.lookup tempIn2 = some (.word a1) := by
    exact setStoreLookupSame _ tempIn2 (.word a1)
  have hswapOut : tSwap.store.lookup tempOut = some (.word a3) := by
    rw [show tSwap.store.lookup tempOut =
      (WordSemStateFiniteExact.setStore tempIn1 (.word a2)
        (WordSemStateFiniteExact.setVar i (.word a1) t)).store.lookup tempOut from ?_]
    · rw [show (WordSemStateFiniteExact.setStore tempIn1 (.word a2)
          (WordSemStateFiniteExact.setVar i (.word a1) t)).store.lookup tempOut =
          (WordSemStateFiniteExact.setVar i (.word a1) t).store.lookup tempOut from ?_]
      · simpa [WordSemStateFiniteExact.setVar] using hv3
      · exact setStoreLookupNe _ tempIn1 (.word a2) tempOut
          (fun heq => tempIn1_ne_tempOut heq.symm)
    · exact setStoreLookupNe _ tempIn2 (.word a1) tempOut
        (fun heq => tempIn2_ne_tempOut heq.symm)
  let heapSet : (BitVec width × WordLocW width → Prop) :=
    fun2Set (t.memory, fun a => t.mdomain a = true)
  have hs1' : Flapjack.SetSep.star
      (Flapjack.SetSep.star
        (Misc.wordList a2 ((s.arrays .in2).map (fun w : BitVec width => WordLocW.word w)))
        (Misc.wordList a3 ((s.arrays .out).map (fun w : BitVec width => WordLocW.word w))))
      rest2 heapSet := by
    simpa [heapSet] using hs2
  have hs2' : Flapjack.SetSep.star
      (Flapjack.SetSep.star
        (Misc.wordList a1 ((s.arrays .in1).map (fun w : BitVec width => WordLocW.word w)))
        (Misc.wordList a3 ((s.arrays .out).map (fun w : BitVec width => WordLocW.word w))))
      rest1 heapSet := by
    simpa [heapSet] using hs1
  have hs3' : Flapjack.SetSep.star
      (Misc.wordList a3 ((s.arrays .out).map (fun w : BitVec width => WordLocW.word w)))
      frame heapSet := by
    simpa [heapSet] using hs3
  have hlookupSwap : ∀ key : WordStoreHOL, key ≠ tempIn1 → key ≠ tempIn2 →
      tSwap.store.lookup key = t.store.lookup key := by
    intro key hne1 hne2
    rw [show tSwap.store.lookup key =
      (WordSemStateFiniteExact.setStore tempIn1 (.word a2)
        (WordSemStateFiniteExact.setVar i (.word a1) t)).store.lookup key from ?_]
    · rw [show (WordSemStateFiniteExact.setStore tempIn1 (.word a2)
          (WordSemStateFiniteExact.setVar i (.word a1) t)).store.lookup key =
          (WordSemStateFiniteExact.setVar i (.word a1) t).store.lookup key from ?_]
      · simp [WordSemStateFiniteExact.setVar]
      · exact setStoreLookupNe _ tempIn1 (.word a2) key hne1
    · exact setStoreLookupNe _ tempIn2 (.word a1) key hne2

  refine ⟨a1, a2, a3, hv1, hv2, hv3, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · simpa [arrayWrite, WordSemStateFiniteExact.setStore,
      WordSemStateFiniteExact.setVar] using hc
  · refine ⟨a2, a1, a3, rest2, rest1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hswapIn1
    · exact hswapIn2
    · exact hswapOut
    · simpa [arrayWrite, tSwap, heapSet, WordSemStateFiniteExact.setStore,
        WordSemStateFiniteExact.setVar] using hs1'
    · simpa [arrayWrite, tSwap, heapSet, WordSemStateFiniteExact.setStore,
        WordSemStateFiniteExact.setVar] using hs2'
    · simpa [arrayWrite, tSwap, heapSet, WordSemStateFiniteExact.setStore,
        WordSemStateFiniteExact.setVar] using hs3'
  · intro a v hv
    have hv' : s.regs.lookup a = some v := by
      simpa [arrayWrite] using hv
    have hoda := hr a v hv'
    refine ⟨hoda.1, ?_⟩
    have hne1 : (.temp (BitVec.ofNat 5 a) : WordStoreHOL) ≠ tempIn1 := by
      simpa [tempIn1] using tempTempNe (a := a) (b := 31) (by omega) (by omega) (by omega)
    have hne2 : (.temp (BitVec.ofNat 5 a) : WordStoreHOL) ≠ tempIn2 := by
      simpa [tempIn2] using tempTempNe (a := a) (b := 30) (by omega) (by omega) (by omega)
    rw [hlookupSwap _ hne1 hne2]
    exact hoda.2
  · simpa [WordSemStateFiniteExact.setStore, WordSemStateFiniteExact.setVar] using hcode
  · simpa [WordSemStateFiniteExact.setStore, WordSemStateFiniteExact.setVar] using hdiv
  · simpa [WordSemStateFiniteExact.setStore, WordSemStateFiniteExact.setVar] using htd
  · simpa [WordSemStateFiniteExact.setStore, WordSemStateFiniteExact.setVar] using h1
  · simpa [WordSemStateFiniteExact.setStore, WordSemStateFiniteExact.setVar] using h2
  · simpa [WordSemStateFiniteExact.setStore, WordSemStateFiniteExact.setVar] using h3
  · simpa [WordSemStateFiniteExact.setStore, WordSemStateFiniteExact.setVar] using h4
  · simpa [WordSemStateFiniteExact.setStore, WordSemStateFiniteExact.setVar] using h5
  · simpa [WordSemStateFiniteExact.setStore, WordSemStateFiniteExact.setVar] using h6
  · simpa [WordSemStateFiniteExact.setStore, WordSemStateFiniteExact.setVar] using h7
  · simpa [WordSemStateFiniteExact.setStore, WordSemStateFiniteExact.setVar] using h8
  · simpa [WordSemStateFiniteExact.setStore, WordSemStateFiniteExact.setVar] using h9
  · simpa [WordSemStateFiniteExact.setStore, WordSemStateFiniteExact.setVar] using h10
  · simpa [WordSemStateFiniteExact.setStore, WordSemStateFiniteExact.setVar] using h11
  · simpa [WordSemStateFiniteExact.setStore, WordSemStateFiniteExact.setVar] using h12
  · have hneOut1 : (.temp (BitVec.ofNat 5 29) : WordStoreHOL) ≠ tempIn1 := by
      intro heq
      exact tempIn1_ne_tempOut (by simpa [tempOut] using heq.symm)
    have hneOut2 : (.temp (BitVec.ofNat 5 29) : WordStoreHOL) ≠ tempIn2 := by
      intro heq
      exact tempIn2_ne_tempOut (by simpa [tempOut] using heq.symm)
    have h13' : tSwap.store.lookup tempOut = t.store.lookup tempOut := by
      simpa [tempOut] using hlookupSwap (.temp (BitVec.ofNat 5 29)) hneOut1 hneOut2
    rw [h13', h13]
  · intro name hname
    have hne1 : name ≠ tempIn1 := by
      unfold tempIn1
      exact hname (BitVec.ofNat 5 31)
    have hne2 : name ≠ tempIn2 := by
      unfold tempIn2
      exact hname (BitVec.ofNat 5 30)
    rw [hlookupSwap name hne1 hne2]
    exact h14 name hname

private theorem compilePost_swap {width : Nat} [NeZero width] {β C F : Type}
    (r : Option (Mini (BitVec width))) (s : MiniState width) :
    CompilePost (width := width) (β := β) (C := C) (F := F) r s .swap
      (.inr (arrayWrite .in1 (s.arrays .in2) (arrayWrite .in2 (s.arrays .in1) s))) := by
  intro n l i cs p1c l1 i1 cs1 cs2 t1 retVal p9 t0 frame hpre
  rcases hpre with ⟨hcomp, hrel, hpos, hsyn, hsub, hrec, hloop, hget, hgood⟩
  rw [compile_swap] at hcomp
  simp only [Prod.mk.injEq] at hcomp
  rcases hcomp with ⟨hp1, hl1, hi1, hcs1⟩
  subst p1c
  subst l1
  subst i1
  subst cs1
  obtain ⟨a1, a2, a3, h1, h2, h3, hrelSwap⟩ :=
    stateRel_swap_exists s t1 cs2 t0 frame i hrel
  let tA := WordSemStateFiniteExact.setVar i (.word a1) t1
  let tB := WordSemStateFiniteExact.setStore tempIn1 (.word a2) tA
  let tC := WordSemStateFiniteExact.setStore tempIn2 (.word a1) tB
  have hword1 : WordSemStateFiniteExact.wordExp t1 (.lookup tempIn1) =
      some (.word a1) := by
    simp [WordSemStateFiniteExact.wordExp, WordSemStateFiniteExact.getStore, h1]
  have heval_assign : WordSemStateFiniteExact.evaluate
      (.assign i (.lookup tempIn1)) t1 = (none, tA) := by
    rw [evaluate_assign_rebound]
    simp [hword1, tA]
  have hguard1 : ¬ (tempIn1 = .handler ∨ tempIn1 = .bitmapBase) := by
    simp [tempIn1]
  have hword2 : WordSemStateFiniteExact.wordExp tA (.lookup tempIn2) =
      some (.word a2) := by
    simp [WordSemStateFiniteExact.wordExp, WordSemStateFiniteExact.getStore, tA,
      WordSemStateFiniteExact.setVar, h2]
  have heval_setin1 : WordSemStateFiniteExact.evaluate
      (.set tempIn1 (.lookup tempIn2)) tA = (none, tB) := by
    rw [evaluate_set_rebound]
    rw [ite_eq_right hguard1]
    simp [hword2, tB]
  have hguard2 : ¬ (tempIn2 = .handler ∨ tempIn2 = .bitmapBase) := by
    simp [tempIn2]
  have hget_tA : WordSemStateFiniteExact.getVar i tA = some (.word a1) := by
    simp [tA, WordSemStateFiniteExact.getVar, WordSemStateFiniteExact.setVar,
      sptLookup_sptInsert_same]
  have hget_tB : WordSemStateFiniteExact.getVar i tB = some (.word a1) := by
    have hlocals : WordSemStateFiniteExact.getVar i tB =
        WordSemStateFiniteExact.getVar i tA := by
      simp [tB, WordSemStateFiniteExact.setStore, WordSemStateFiniteExact.getVar]
    rw [hlocals]
    exact hget_tA
  have hword3 : WordSemStateFiniteExact.wordExp tB (.var i) = some (.word a1) := by
    simp [WordSemStateFiniteExact.wordExp, hget_tB]
  have heval_setin2 : WordSemStateFiniteExact.evaluate
      (.set tempIn2 (.var i)) tB = (none, tC) := by
    rw [evaluate_set_rebound]
    rw [ite_eq_right hguard2]
    simp [hword3, tC]
  have hrun_inner : WordSemStateFiniteExact.evaluate
      (.seq (.set tempIn1 (.lookup tempIn2)) (.set tempIn2 (.var i))) tA =
      (none, tC) := by
    rw [evaluate_seq_rebound, heval_setin1]
    simp only [heval_setin2]
  have hrun_p1 : WordSemStateFiniteExact.evaluate
      (.seq (.assign i (.lookup tempIn1))
        (.seq (.set tempIn1 (.lookup tempIn2)) (.set tempIn2 (.var i)))) t1 =
      (none, tC) := by
    rw [evaluate_seq_rebound, heval_assign]
    simp only [hrun_inner]
  have hEvalOuter : WordSemStateFiniteExact.evaluate
      (.seq (.seq (.assign i (.lookup tempIn1))
        (.seq (.set tempIn1 (.lookup tempIn2)) (.set tempIn2 (.var i)))) p9) t1 =
      WordSemStateFiniteExact.evaluate p9 tC := by
    rw [evaluate_seq_rebound, hrun_p1]
  have hstackT : tC.stack = t1.stack := by
    simp [tC, tB, tA, WordSemStateFiniteExact.setStore, WordSemStateFiniteExact.setVar]
  have hcodeT : tC.code = t1.code := by
    simp [tC, tB, tA, WordSemStateFiniteExact.setStore, WordSemStateFiniteExact.setVar]
  have hgetT : WordSemStateFiniteExact.getVar 0 tC = some retVal := by
    have hlocalsC : tC.locals = sptInsert i (.word a1) t1.locals := by
      simp [tC, tB, tA, WordSemStateFiniteExact.setStore,
        WordSemStateFiniteExact.setVar]
    have hne0 : (0 : Nat) ≠ i := by omega
    simp only [WordSemStateFiniteExact.getVar, hlocalsC]
    rw [sptLookup_sptInsert_ne i 0 (.word a1) t1.locals hne0]
    simpa [WordSemStateFiniteExact.getVar] using hget
  have hrelSwap' : stateRel
      (arrayWrite .in1 (s.arrays .in2) (arrayWrite .in2 (s.arrays .in1) s))
      tC cs2 t0 frame := by
    simpa [tC, tB, tA] using hrelSwap
  refine ⟨tC, WordSemStateFiniteExact.evaluate p9 tC, ?_, ?_⟩
  · exact hEvalOuter
  · dsimp only
    exact ⟨rfl, by omega, hstackT, hgetT, hrelSwap', hcodeT⟩

end Flapjack.Compiler.Backend.WordBignum

