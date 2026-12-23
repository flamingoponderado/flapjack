module

public import Flapjack.Compiler.Backend.WordDepthProof.CallGraphLemma

@[expose] public section

/-!
# `max_depth_call_graph` and `max_depth_Call_NONE`

`word_depthProofScript.sml:790-806` and `857-880`: the full-call-graph
corollaries of `max_depth_call_graph_lemma`, the latter for a tail call to a
named function (used by the Pancake-to-target proof).
-/

namespace Flapjack.Compiler.Backend.WordDepthProof

open Flapjack Flapjack.Compiler.Backend.WordDepth Flapjack.Compiler.Backend.BackendProps
open WordSemStateFiniteExact

namespace CallGraphWitnesses

/-- Canonical imported WordSem carrier roundtrip for the state-field ports. -/
theorem holFmapAsFiniteSupportWitness
    {width : Nat} [NeZero width] {C F : Type} :
    (∀ (state : WordSemStateBroad width C F) (h : state.FiniteSupport),
        (WordSemStateBroad.ofBroad state h).toBroad = state) ∧
      (∀ state : WordSemStateFiniteExact width C F,
        WordSemStateBroad.ofBroad state.toBroad state.toBroad_finiteSupport = state) :=
  WordSemStateExact.holFmapAsFiniteSupportWitness

end CallGraphWitnesses

open CallGraphWitnesses

/-- Arithmetic of `max_depth_call_graph` (Flapjack infrastructure). -/
theorem full_graph_bound (m sz l d t : Option Nat)
    (h : optionLe t (optionMap₂ max m (optionMap₂ (· + ·) sz
      (optionMap₂ max (optionMap₂ max l (optionMap₂ max d (some 0))) d)))) :
    optionLe t (optionMap₂ max m (optionMap₂ (· + ·) sz
      (optionMap₂ max (optionMap₂ (· + ·) l (some 0)) d))) := by
  rcases m with _ | m <;> rcases sz with _ | sz <;> rcases l with _ | l <;>
    rcases d with _ | d <;> rcases t with _ | t <;>
    simp only [optionMap₂, optionLe] at h ⊢
  all_goals omega

/-- Arithmetic of `max_depth_Call_NONE` (Flapjack infrastructure). -/
theorem call_none_bound (m sz l d t : Option Nat)
    (h : optionLe t (optionMap₂ max (wordSemOptionMax m (wordSemOptionAdd sz l))
      (optionMap₂ (· + ·) sz (optionMap₂ max (optionMap₂ (· + ·) l (some 0)) d)))) :
    optionLe t (optionMap₂ max m (optionMap₂ (· + ·) sz
      (optionMap₂ max (optionMap₂ (· + ·) l (some 0)) d))) := by
  rcases m with _ | m <;> rcases sz with _ | sz <;> rcases l with _ | l <;>
    rcases d with _ | d <;> rcases t with _ | t <;>
    simp only [wordSemOptionMax, wordSemOptionAdd, optionMap₂, optionLe] at h ⊢
  all_goals omega

/-- Full original `max_depth_call_graph` (`word_depthProofScript.sml:790-806`):
`!prog s res s1 funs n a. evaluate (prog, s) = (res,s1) /\ subspt funs s.code /\
lookup n funs = SOME (a,prog) /\ s.locals_size = lookup n s.stack_size /\
res <> SOME Error ==> option_le s1.stack_max (OPTION_MAP2 MAX s.stack_max
(OPTION_MAP2 (+) (stack_size s.stack) (max_depth s.stack_size (full_call_graph n funs))))`. -/
@[hol "cakeml/compiler/backend/proofs/word_depthProofScript.sml" "max_depth_call_graph"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem maxDepthCallGraph {width : Nat} [NeZero width] {C F : Type} :
    ∀ (prog : WordLangProgHOL (BitVec width)) (s : WordSemStateFiniteExact width C F)
      (res : Option (WordSemResult width)) (s1 : WordSemStateFiniteExact width C F)
      (funs : Spt (Nat × WordLangProgHOL (BitVec width))) (n a : Nat),
      evaluate prog s = (res, s1) ∧ sptSubspt funs s.code ∧ sptLookup n funs = some (a, prog) ∧
        s.localsSize = sptLookup n s.stackSize ∧ res ≠ some .error →
      optionLe s1.stackMax
        (optionMap₂ max s.stackMax
          (optionMap₂ (· + ·) (wordSemStackSize s.stack)
            (maxDepth s.stackSize (fullCallGraph n funs)))) := by
  intro prog s res s1 funs n a ⟨hev, hcode, hl, hloc, herr⟩
  have h := (maxDepthCallGraphLemma prog s res s1 funs n [n] funs
    ⟨hev, (sptSubsptLookup funs funs).mpr fun _ _ h => h, hcode, hloc, herr,
      List.mem_singleton_self _, by simp, by
        intro x hx; rw [List.mem_singleton] at hx; subst hx; simp [hl]⟩).1
  simp only [maxDepthGraphs, hl] at h
  simp only [fullCallGraph, hl, maxDepth]
  exact full_graph_bound _ _ _ _ _ h

/-- Full original `max_depth_Call_NONE` (`word_depthProofScript.sml:857-880`):
`evaluate (Call NONE (SOME dest) args NONE, s) = (res,s1) /\ res <> SOME Error /\
subspt funs s.code ==> option_le s1.stack_max (OPTION_MAP2 MAX s.stack_max
(OPTION_MAP2 (+) (stack_size s.stack) (max_depth s.stack_size (full_call_graph dest funs))))`,
with its free variables universally bound. -/
@[hol "cakeml/compiler/backend/proofs/word_depthProofScript.sml" "max_depth_Call_NONE"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem maxDepthCallNONE {width : Nat} [NeZero width] {C F : Type}
    (dest : Nat) (args : List Nat) (s : WordSemStateFiniteExact width C F)
    (res : Option (WordSemResult width)) (s1 : WordSemStateFiniteExact width C F)
    (funs : Spt (Nat × WordLangProgHOL (BitVec width))) :
    evaluate (.call none (some dest) args none) s = (res, s1) ∧ res ≠ some .error ∧
        sptSubspt funs s.code →
      optionLe s1.stackMax
        (optionMap₂ max s.stackMax
          (optionMap₂ (· + ·) (wordSemStackSize s.stack)
            (maxDepth s.stackSize (fullCallGraph dest funs)))) := by
  rintro ⟨hev, herr, hcode⟩
  rcases hl : sptLookup dest funs with _ | ⟨a, body⟩
  · simp only [fullCallGraph, hl, maxDepth]
    rw [optionMap2_none_right, optionMap2_none_right]
    trivial
  simp only [fullCallGraph, hl, maxDepth]
  have hc := subspt_lookup_some hcode hl
  have ht := (evaluate_def_rebound (width := width) (C := C) (F := F)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [ht] at hev
  rcases hg : WordSemStateFiniteExact.getVars args s with _ | xs
  · simp only [hg, Prod.mk.injEq] at hev; exact absurd hev.1.symm herr
  have hbad : ¬ wordSemBadDestArgs (some dest) args = true := by simp [wordSemBadDestArgs]
  simp only [hg, hbad, Bool.false_eq_true, ite_false] at hev
  rcases hf : wordSemFindCode (some dest) (wordSemAddRetLoc (none : Option (List Nat × WordLangCutsetsHOL × WordLangProgHOL (BitVec width) × Nat × Nat)) xs) s.code s.stackSize with
    _ | ⟨args1, prog, ss⟩
  · simp only [hf, Prod.mk.injEq] at hev; exact absurd hev.1.symm herr
  obtain ⟨⟨a', hcd⟩, hss, -⟩ := findCode_some_dest hf
  rw [hcd] at hc
  cases hc
  subst hss
  simp only [hf] at hev
  by_cases hz : s.clock = 0
  · simp only [hz, ↓reduceIte, Prod.mk.injEq] at hev
    obtain ⟨-, rfl⟩ := hev
    exact (optionLe_X_MAX_X _ _).2
  simp only [hz, ↓reduceIte] at hev
  rcases hr : evaluate body (WordSemStateFiniteExact.callEnv args1 (sptLookup dest s.stackSize)
      (decClock s)) with ⟨r, t⟩
  rw [hr] at hev
  dsimp only at hev
  by_cases hb : wordSemBadFunReturn r = true
  · simp only [hb, ite_true, Prod.mk.injEq] at hev; exact absurd hev.1.symm herr
  simp only [hb, Bool.false_eq_true, ite_false, Prod.mk.injEq] at hev
  obtain ⟨rfl, rfl⟩ := hev
  have h := maxDepthCallGraph body _ _ _ funs dest a
    ⟨hr, hcode, hl, rfl, herr⟩
  simp only [fullCallGraph, hl, maxDepth] at h
  exact call_none_bound _ _ _ _ _ h

/-- HOL `OPTION_MAP2 MAX` is `optionMap₂ max` on `num option`.  Untagged
    Flapjack infrastructure for `max_depth_Call_SOME`; no separate HOL original. -/
theorem wordSemOptionMax_eq_optionMap2 (a b : Option Nat) :
    wordSemOptionMax a b = optionMap₂ max a b := by
  rcases a with _ | a
  all_goals rcases b with _ | b
  all_goals rfl

/-- HOL `OPTION_MAP2 $+` is `optionMap₂ (· + ·)` on `num option`.  Untagged
    Flapjack infrastructure for `max_depth_Call_SOME`; no separate HOL original. -/
theorem wordSemOptionAdd_eq_optionMap2 (a b : Option Nat) :
    wordSemOptionAdd a b = optionMap₂ (· + ·) a b := by
  rcases a with _ | a
  all_goals rcases b with _ | b
  all_goals rfl

/-- The stack size of a cons.  Untagged Flapjack infrastructure for
    `max_depth_Call_SOME`; no separate HOL original. -/
theorem wordSemStackSize_cons_eq {width : Nat} [NeZero width]
    (fr : WordSemStackFrame width) (rest : List (WordSemStackFrame width)) :
    wordSemStackSize (fr :: rest) =
      wordSemOptionAdd (wordSemStackSizeFrame fr) (wordSemStackSize rest) := rfl

/-- `pop_env` keeps the stack maximum.  Untagged Flapjack infrastructure for
    `max_depth_Call_SOME`; no separate HOL original. -/
theorem popEnv_stackMax_eq {width : Nat} [NeZero width] {C F : Type}
    {s s1 : WordSemStateFiniteExact width C F} (h : popEnv s = some s1) :
    s1.stackMax = s.stackMax := by
  unfold popEnv at h
  split at h
  · cases h
    rfl
  · cases h
    rfl
  · cases h

/-- `set_vars` keeps the stack maximum.  Untagged Flapjack infrastructure for
    `max_depth_Call_SOME`; no separate HOL original. -/
theorem setVars_stackMax_eq {width : Nat} [NeZero width] {C F : Type}
    (names : List Nat) (values : List (WordLocW width))
    (s : WordSemStateFiniteExact width C F) :
    (setVars names values s).stackMax = s.stackMax := rfl

/-- `call_env` keeps the stack.  Untagged Flapjack infrastructure for
    `max_depth_Call_SOME`; no separate HOL original. -/
theorem callEnv_stack_eq {width : Nat} [NeZero width] {C F : Type}
    (args1 : List (WordLocW width)) (ss : Option Nat)
    (s : WordSemStateFiniteExact width C F) :
    (WordSemStateFiniteExact.callEnv args1 ss s).stack = s.stack := rfl

/-- `call_env` keeps the stack size map.  Untagged Flapjack infrastructure for
    `max_depth_Call_SOME`; no separate HOL original. -/
theorem callEnv_stackSize_eq {width : Nat} [NeZero width] {C F : Type}
    (args1 : List (WordLocW width)) (ss : Option Nat)
    (s : WordSemStateFiniteExact width C F) :
    (WordSemStateFiniteExact.callEnv args1 ss s).stackSize = s.stackSize := rfl

/-- `push_env` without a handler puts one frame on top of the stack.  Untagged
    Flapjack infrastructure for `max_depth_Call_SOME`; no separate HOL original. -/
theorem pushEnv_none_stack_eq {width : Nat} [NeZero width] {C F : Type}
    (envs : Spt (WordLocW width) × Spt (WordLocW width))
    (s : WordSemStateFiniteExact width C F) :
    (pushEnv envs none s).stack =
      WordSemStackFrame.stackFrame s.localsSize (sptToAList envs.1)
        (wordSemEnvToList envs.2 s.permute).1 none :: s.stack := by
  obtain ⟨l, permute, hl⟩ : ∃ l permute, wordSemEnvToList envs.2 s.permute = (l, permute) :=
    ⟨_, _, rfl⟩
  simp only [pushEnv, hl]

/-- `push_env` without a handler keeps the stack size map.  Untagged Flapjack
    infrastructure for `max_depth_Call_SOME`; no separate HOL original. -/
theorem pushEnv_none_stackSize_eq {width : Nat} [NeZero width] {C F : Type}
    (envs : Spt (WordLocW width) × Spt (WordLocW width))
    (s : WordSemStateFiniteExact width C F) : (pushEnv envs none s).stackSize = s.stackSize := by
  simp only [pushEnv]

/-- `push_env` without a handler sets `stack_max` to `OPTION_MAP2 MAX s.stack_max
    (OPTION_MAP2 $+ s.locals_size (stack_size s.stack))`.  Untagged Flapjack
    infrastructure for `max_depth_Call_SOME`; no separate HOL original. -/
theorem pushEnv_none_stackMax_eq {width : Nat} [NeZero width] {C F : Type}
    (envs : Spt (WordLocW width) × Spt (WordLocW width))
    (s : WordSemStateFiniteExact width C F) :
    (pushEnv envs none s).stackMax =
      optionMap₂ max s.stackMax (optionMap₂ (· + ·) s.localsSize (wordSemStackSize s.stack)) := by
  obtain ⟨l, permute, hl⟩ : ∃ l permute, wordSemEnvToList envs.2 s.permute = (l, permute) :=
    ⟨_, _, rfl⟩
  simp only [pushEnv, hl, wordSemStackSize_cons_eq, wordSemStackSizeFrame,
    wordSemOptionMax_eq_optionMap2, wordSemOptionAdd_eq_optionMap2]

/-- `push_env` without a handler pushes a frame of size `s.locals_size`.  Untagged
    Flapjack infrastructure for `max_depth_Call_SOME`; no separate HOL original. -/
theorem pushEnv_none_stackSize' {width : Nat} [NeZero width] {C F : Type}
    (envs : Spt (WordLocW width) × Spt (WordLocW width))
    (s : WordSemStateFiniteExact width C F) :
    wordSemStackSize (pushEnv envs none s).stack =
      optionMap₂ (· + ·) s.localsSize (wordSemStackSize s.stack) := by
  rw [pushEnv_none_stack_eq, wordSemStackSize_cons_eq, wordSemStackSizeFrame,
    wordSemOptionAdd_eq_optionMap2]

/-- `call_env` sets `stack_max` to `OPTION_MAP2 MAX s.stack_max
    (OPTION_MAP2 $+ (stack_size s.stack) size)`.  Untagged Flapjack
    infrastructure for `max_depth_Call_SOME`; no separate HOL original. -/
theorem callEnv_stackMax_eq {width : Nat} [NeZero width] {C F : Type}
    (args1 : List (WordLocW width)) (ss : Option Nat)
    (s : WordSemStateFiniteExact width C F) :
    (WordSemStateFiniteExact.callEnv args1 ss s).stackMax =
      optionMap₂ max s.stackMax (optionMap₂ (· + ·) (wordSemStackSize s.stack) ss) := by
  simp only [WordSemStateFiniteExact.callEnv, wordSemOptionMax_eq_optionMap2,
    wordSemOptionAdd_eq_optionMap2]

/-- Arithmetic of the `clock = 0` branch of `max_depth_Call_SOME`: the
    `stack_max` after `call_env`/`push_env` is below `MAX s.stack_max
    (s.locals_size + (stack_size s.stack + d))` whenever `ss <= d`.  Untagged
    Flapjack infrastructure; no separate HOL original. -/
theorem call_some_clock_zero_bound (m l sz ss d : Option Nat) (h : optionLe ss d) :
    optionLe (optionMap₂ max (optionMap₂ max m (optionMap₂ (· + ·) l sz))
      (optionMap₂ (· + ·) (optionMap₂ (· + ·) l sz) ss))
      (optionMap₂ max m (optionMap₂ (· + ·) l (optionMap₂ (· + ·) sz d))) := by
  rcases m with _ | m
  all_goals rcases l with _ | l
  all_goals rcases sz with _ | sz
  all_goals rcases ss with _ | ss
  all_goals rcases d with _ | d
  all_goals simp only [optionMap₂, optionLe] at *
  all_goals omega

/-- Arithmetic of the recursive branch of `max_depth_Call_SOME`, composing
    `max_depth_call_graph` on the callee with the `call_env`/`push_env` bound.
    Untagged Flapjack infrastructure; no separate HOL original. -/
theorem call_some_rec_bound (m l sz ss d t : Option Nat) (h1 : optionLe ss d)
    (h2 : optionLe t (optionMap₂ max
      (optionMap₂ max (optionMap₂ max m (optionMap₂ (· + ·) l sz))
        (optionMap₂ (· + ·) (optionMap₂ (· + ·) l sz) ss))
      (optionMap₂ (· + ·) (optionMap₂ (· + ·) l sz) d))) :
    optionLe t (optionMap₂ max m (optionMap₂ (· + ·) l (optionMap₂ (· + ·) sz d))) := by
  rcases m with _ | m
  all_goals rcases l with _ | l
  all_goals rcases sz with _ | sz
  all_goals rcases ss with _ | ss
  all_goals rcases d with _ | d
  all_goals rcases t with _ | t
  all_goals simp only [optionMap₂, optionLe] at *
  all_goals omega

/-- Full original `max_depth_Call_SOME` (`word_depthProofScript.sml:808-856`):
    `evaluate (Call (SOME (n1,n2,Skip,n3,n4)) (SOME dest) args NONE, s) = (res,s1) /\
    res <> SOME Error /\ subspt funs s.code ==> option_le s1.stack_max
    (OPTION_MAP2 MAX s.stack_max (OPTION_MAP2 $+ s.locals_size (OPTION_MAP2 $+
    (stack_size s.stack) (max_depth s.stack_size (full_call_graph dest funs)))))`,
    with its free variables universally bound.  The recursive branch applies
    `max_depth_call_graph` to the callee as in HOL and then bounds the
    `call_env`/`push_env` frame; the `clock = 0` branch is pure option
    arithmetic.

    Q27 disclosure: HOL's proof is 48 lines; this port is about 4x that.  The
    excess is the explicit 8-way case analysis of `evaluate`'s `result option`
    (HOL's `CaseEq"wordSem$result"`), the explicit `if`/`match` case splits
    that HOL discharges inside one `simp [...]`, and the two untagged option
    arithmetic lemmas above, which replace `Cases_on` + `fs [OPTION_MAP2_DEF]`.
    -/
@[hol "cakeml/compiler/backend/proofs/word_depthProofScript.sml" "max_depth_Call_SOME"
  (fmap_as_finite_support := [fpRegs, store]) (words_as_type_indexed_bitvec)]
theorem maxDepthCallSOME {width : Nat} [NeZero width] {C F : Type}
    (n1 : List Nat) (n2 : WordLangCutsetsHOL) (n3 n4 : Nat)
    (dest : Nat) (args : List Nat) (s : WordSemStateFiniteExact width C F)
    (res : Option (WordSemResult width)) (s1 : WordSemStateFiniteExact width C F)
    (funs : Spt (Nat × WordLangProgHOL (BitVec width))) :
    evaluate (.call (some (n1, n2, WordLangProgHOL.skip, n3, n4)) (some dest) args none) s =
        (res, s1) ∧ res ≠ some .error ∧ sptSubspt funs s.code →
      optionLe s1.stackMax
        (optionMap₂ max s.stackMax
          (optionMap₂ (· + ·) s.localsSize
            (optionMap₂ (· + ·) (wordSemStackSize s.stack)
              (maxDepth s.stackSize (fullCallGraph dest funs))))) := by
  rintro ⟨hev, herr, hcode⟩
  rcases hl : sptLookup dest funs with _ | ⟨a, body⟩
  · simp only [fullCallGraph, hl, maxDepth]
    rw [optionMap2_none_right, optionMap2_none_right, optionMap2_none_right]
    rcases s.stackMax with _ | m
    all_goals simp [optionLe]
  simp only [fullCallGraph, hl, maxDepth]
  have hc := subspt_lookup_some hcode hl
  have hdef := evaluate_def_rebound (width := width) (C := C) (F := F)
  have ht := hdef.2.2.2.2.2.2.2.2.2.2.2.2
  have ht := ht.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [ht] at hev
  rcases hg : WordSemStateFiniteExact.getVars args s with _ | xs
  · simp only [hg, Prod.mk.injEq] at hev
    exact absurd hev.1.symm herr
  have hbad : ¬ wordSemBadDestArgs (some dest) args = true := by simp [wordSemBadDestArgs]
  simp only [hg, hbad, Bool.false_eq_true, ite_false] at hev
  rcases hf : wordSemFindCode (some dest)
      (wordSemAddRetLoc (some (n1, n2, WordLangProgHOL.skip, n3, n4)) xs) s.code
      s.stackSize with
    _ | ⟨args1, prog, ss⟩
  · rw [hf] at hev
    simp only [Prod.mk.injEq] at hev
    exact absurd hev.1.symm herr
  obtain ⟨⟨a', hcd⟩, hss, -⟩ := findCode_some_dest hf
  rw [hcd] at hc
  simp only [Option.some.injEq, Prod.mk.injEq] at hc
  obtain ⟨-, hpb⟩ := hc
  have hlook : sptLookup dest funs = some (a, prog) := by
    rw [hpb]
    exact hl
  subst hss
  rw [hf] at hev
  simp only [] at hev
  by_cases hdom : sptDomainEmpty n2.1 ∨ ¬n1.Nodup
  · rw [ite_eq_left hdom] at hev
    simp only [Prod.mk.injEq] at hev
    exact absurd hev.1.symm herr
  rw [ite_eq_right hdom] at hev
  rcases he : wordSemCutEnvs n2 s.locals with _ | envs
  · rw [he] at hev
    simp only [Prod.mk.injEq] at hev
    exact absurd hev.1.symm herr
  rw [he] at hev
  simp only [] at hev
  by_cases hz : s.clock = 0
  · rw [ite_eq_left hz] at hev
    simp only [Prod.mk.injEq] at hev
    obtain ⟨-, rfl⟩ := hev
    simp only [flushState]
    rw [callEnv_stackMax_eq, pushEnv_none_stackMax_eq, pushEnv_none_stackSize']
    have hD : optionLe (sptLookup dest s.stackSize)
        (optionMap₂ max (optionMap₂ (· + ·) (sptLookup dest s.stackSize) (some 0))
          (maxDepth s.stackSize (callGraph funs dest [dest] (sptSize funs) body))) := by
      rcases sptLookup dest s.stackSize with _ | n
      · simp only [optionMap₂, optionLe]
      rcases maxDepth s.stackSize (callGraph funs dest [dest] (sptSize funs) body) with _ | x
      · simp only [optionMap₂, optionLe]
      · simp only [optionMap₂, optionLe]
        omega
    exact call_some_clock_zero_bound _ _ _ _ _ hD
  rw [ite_eq_right hz] at hev
  obtain ⟨r2, s2, hev2⟩ : ∃ r2 s2, evaluate prog
      (WordSemStateFiniteExact.callEnv args1 (sptLookup dest s.stackSize)
        (pushEnv envs none (decClock s))) = (r2, s2) := ⟨_, _, rfl⟩
  rw [hev2] at hev
  have key : ∀ (r2 : Option (WordSemResult width)) (s2 : WordSemStateFiniteExact width C F),
      evaluate prog (WordSemStateFiniteExact.callEnv args1 (sptLookup dest s.stackSize)
        (pushEnv envs none (decClock s))) = (r2, s2) → r2 ≠ some .error →
      optionLe s2.stackMax (optionMap₂ max s.stackMax
        (optionMap₂ (· + ·) s.localsSize
          (optionMap₂ (· + ·) (wordSemStackSize s.stack)
            (optionMap₂ max (optionMap₂ (· + ·) (sptLookup dest s.stackSize) (some 0))
              (maxDepth s.stackSize (callGraph funs dest [dest] (sptSize funs) body)))))) := by
    intro r2 s2 hev2' herr2
    have hcode' : sptSubspt funs (WordSemStateFiniteExact.callEnv args1
        (sptLookup dest s.stackSize) (pushEnv envs none (decClock s))).code := by
      simpa only [WordSemStateFiniteExact.callEnv, pushEnv, decClock] using hcode
    have hloc : (WordSemStateFiniteExact.callEnv args1 (sptLookup dest s.stackSize)
          (pushEnv envs none (decClock s))).localsSize =
        sptLookup dest (WordSemStateFiniteExact.callEnv args1 (sptLookup dest s.stackSize)
          (pushEnv envs none (decClock s))).stackSize := by
      simp only [WordSemStateFiniteExact.callEnv, pushEnv, decClock]
    have hb := maxDepthCallGraph prog (WordSemStateFiniteExact.callEnv args1
        (sptLookup dest s.stackSize) (pushEnv envs none (decClock s))) r2 s2 funs dest a
      ⟨hev2', hcode', hlook, hloc, herr2⟩
    simp only [fullCallGraph, hl, maxDepth] at hb
    simp only [decClock] at hb
    rw [callEnv_stackMax_eq, callEnv_stack_eq, callEnv_stackSize_eq,
      pushEnv_none_stackMax_eq, pushEnv_none_stackSize', pushEnv_none_stackSize_eq] at hb
    have hD : optionLe (sptLookup dest s.stackSize)
        (optionMap₂ max (optionMap₂ (· + ·) (sptLookup dest s.stackSize) (some 0))
          (maxDepth s.stackSize (callGraph funs dest [dest] (sptSize funs) body))) := by
      rcases sptLookup dest s.stackSize with _ | n
      · simp only [optionMap₂, optionLe]
      rcases maxDepth s.stackSize (callGraph funs dest [dest] (sptSize funs) body) with _ | x
      · simp only [optionMap₂, optionLe]
      · simp only [optionMap₂, optionLe]
        omega
    exact call_some_rec_bound _ _ _ _ _ _ hD hb
  cases r2 with
  | none =>
    simp only [Prod.mk.injEq] at hev
    exact absurd hev.1.symm herr
  | some r =>
    cases r with
    | error =>
      simp only [Prod.mk.injEq] at hev
      exact absurd hev.1.symm herr
    | «break» lbl =>
      simp only [Prod.mk.injEq] at hev
      exact absurd hev.1.symm herr
    | «continue» lbl =>
      simp only [Prod.mk.injEq] at hev
      exact absurd hev.1.symm herr
    | exception x y =>
      simp only [Prod.mk.injEq] at hev
      obtain ⟨-, rfl⟩ := hev
      exact key _ s2 hev2 (by simp)
    | timeOut =>
      simp only [Prod.mk.injEq] at hev
      obtain ⟨-, rfl⟩ := hev
      exact key _ s2 hev2 (by simp)
    | notEnoughSpace =>
      simp only [Prod.mk.injEq] at hev
      obtain ⟨-, rfl⟩ := hev
      exact key _ s2 hev2 (by simp)
    | finalFfi ev =>
      simp only [Prod.mk.injEq] at hev
      obtain ⟨-, rfl⟩ := hev
      exact key _ s2 hev2 (by simp)
    | result x ys =>
      simp only [] at hev
      by_cases hloc2 : x ≠ WordLocW.loc n3 n4 ∨ ys.length ≠ n1.length
      · rw [ite_eq_left hloc2] at hev
        simp only [Prod.mk.injEq] at hev
        exact absurd hev.1.symm herr
      rw [ite_eq_right hloc2] at hev
      rcases hp : popEnv s2 with _ | s1'
      · rw [hp] at hev
        simp only [Prod.mk.injEq] at hev
        exact absurd hev.1.symm herr
      rw [hp] at hev
      simp only [] at hev
      by_cases hdu : sptDomainEqUnion s1'.locals envs.1 envs.2
      · rw [ite_eq_left hdu] at hev
        rw [(evaluate_def_rebound (width := width) (C := C) (F := F)).1 (setVars n1 ys s1')] at hev
        simp only [Prod.mk.injEq] at hev
        obtain ⟨-, rfl⟩ := hev
        rw [setVars_stackMax_eq, popEnv_stackMax_eq hp]
        exact key _ s2 hev2 (by simp)
      · rw [ite_eq_right hdu] at hev
        simp only [Prod.mk.injEq] at hev
        exact absurd hev.1.symm herr

end Flapjack.Compiler.Backend.WordDepthProof
