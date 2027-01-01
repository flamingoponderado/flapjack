module

public import Flapjack.Compiler.Backend.WordElim.Proofs.Removal.Common

@[expose] public section

/-!
# `Call` case of `word_removal_lemma`

The tail-call and returning-call clauses.  This file first provides the
lookup and reachability helpers shared by the two clauses, then the case
lemma itself, with untagged helpers tracking the tagged `wordStateRel`.
-/

namespace Flapjack.Compiler.Backend.WordElim

open WordSemStateFiniteExact
open Flapjack.Compiler.Backend.FlatElim

private theorem holAlookup_eq_lookup {α β : Type} [DecidableEq α] [BEq α] [LawfulBEq α]
    (entries : List (α × β)) (key : α) :
    holAlookup entries key = List.lookup key entries := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
      obtain ⟨first, second⟩ := entry
      rw [holAlookup, List.lookup_cons]
      by_cases h : first = key
      · subst h
        simp
      · have hb : (key == first) = false := beq_eq_false_iff_ne.mpr (fun he => h he.symm)
        simp [h, hb, ih]

private theorem getVars_nil_imp {width : Nat} [NeZero width] {C : Type} {F : Type}
    (args : List Nat) (state : WordSemStateFiniteExact width C F)
    {xs : List (WordLocW width)}
    (hg : WordSemStateFiniteExact.getVars args state = some xs) :
    xs = [] → args = [] := by
  induction args generalizing xs with
  | nil => exact fun _ => rfl
  | cons head tail ih =>
      intro hx
      exfalso
      simp only [WordSemStateFiniteExact.getVars] at hg
      split at hg
      · simp at hg
      · rename_i value hvalue
        split at hg
        · simp at hg
        · rename_i rest hrest
          obtain rfl := Option.some.inj hg
          simp at hx

private theorem getVars_ne_nil_of_args_ne_nil {width : Nat} [NeZero width]
    {C : Type} {F : Type} {args : List Nat}
    {state : WordSemStateFiniteExact width C F} {xs : List (WordLocW width)}
    (hg : WordSemStateFiniteExact.getVars args state = some xs) (ha : args ≠ []) :
    xs ≠ [] := by
  intro hx
  exact ha (getVars_nil_imp args state hg hx)

private theorem addRetLoc_ne_nil {width : Nat} [NeZero width]
    {ReturnValue ReturnNames ReturnHandler : Type}
    {ret : Option (ReturnValue × ReturnNames × ReturnHandler × Nat × Nat)}
    {xs : List (WordLocW width)} (hx : xs ≠ []) :
    wordSemAddRetLoc ret xs ≠ [] := by
  cases ret with
  | none => exact hx
  | some entry =>
      obtain ⟨a, b, c, l1, l2⟩ := entry
      simp only [wordSemAddRetLoc]
      intro h
      simp at h

private theorem getLast_addRetLoc {width : Nat} [NeZero width]
    {ReturnValue ReturnNames ReturnHandler : Type}
    {ret : Option (ReturnValue × ReturnNames × ReturnHandler × Nat × Nat)}
    {xs : List (WordLocW width)} (hx : xs ≠ []) :
    (wordSemAddRetLoc ret xs).getLast (addRetLoc_ne_nil hx) = xs.getLast hx := by
  cases ret with
  | none => rfl
  | some entry =>
      obtain ⟨a, b, c, l1, l2⟩ := entry
      cases xs with
      | nil => exact absurd rfl hx
      | cons y ys => rfl

private theorem getLast_addRetLoc_mem {width : Nat} [NeZero width]
    {ReturnValue ReturnNames ReturnHandler : Type}
    {ret : Option (ReturnValue × ReturnNames × ReturnHandler × Nat × Nat)}
    {xs : List (WordLocW width)} (hx : xs ≠ []) :
    (wordSemAddRetLoc ret xs).getLast (addRetLoc_ne_nil hx) ∈ xs := by
  rw [getLast_addRetLoc hx]
  exact List.getLast_mem hx

private theorem findCode_eq_of_wordStateRel {width : Nat} [NeZero width] {C : Type} {F : Type}
    {reachable : NumSet} {s t : WordSemStateFiniteExact width C F}
    {ret : Option (List Nat × WordLangCutsetsHOL × WordLangProgHOL (BitVec width) ×
      Nat × Nat)}
    {dest : Option Nat} {args : List Nat}
    {handler : Option (Nat × WordLangProgHOL (BitVec width) × Nat × Nat)}
    {xs : List (WordLocW width)}
    (hrel : wordStateRel reachable s t)
    (hg : WordSemStateFiniteExact.getVars args s = some xs)
    (hbad : ¬ wordSemBadDestArgs dest args = true)
    (hdom : sptDomainSet (findWordRef (.call ret dest args handler)) ⊆
      sptDomainSet reachable) :
    wordSemFindCode dest (wordSemAddRetLoc ret xs) s.code s.stackSize =
      wordSemFindCode dest (wordSemAddRetLoc ret xs) t.code t.stackSize := by
  have hcode := wordStateRel_codeRel hrel
  have hss : t.stackSize = s.stackSize := (stateRelReads hrel).stackSize
  rw [hss]
  cases dest with
  | some p =>
      have hp : sptMem p reachable := by
        apply hdom
        rw [sptDomainSet_mem]
        unfold findWordRef
        simp [sptMem_sptUnion, sptMem_sptInsert]
      have hlook : sptLookup p s.code = sptLookup p t.code := (hcode p hp).symm
      simp only [wordSemFindCode, hlook]
  | none =>
      have hargs_ne : args ≠ [] := by
        intro hargs
        apply hbad
        subst hargs
        rfl
      have hxne : xs ≠ [] := getVars_ne_nil_of_args_ne_nil hg hargs_ne
      have hne : wordSemAddRetLoc ret xs ≠ [] := addRetLoc_ne_nil hxne
      cases hlast : (wordSemAddRetLoc ret xs).getLast hne with
      | word value =>
          simp only [wordSemFindCode, dite_eq_right hne, hlast]
      | loc block offset =>
          cases offset with
          | succ offset =>
              simp only [wordSemFindCode, dite_eq_right hne, hlast]
          | zero =>
              have hmem : (.loc block 0 : WordLocW width) ∈ xs := by
                rw [← hlast]
                exact getLast_addRetLoc_mem hxne
              have hmemLocals : sptMem block (getLocals s.locals) :=
                getVars_get_locals args s xs block 0 ⟨hg, hmem⟩
              have hreach : sptMem block reachable := by
                apply wordStateRel_domain hrel block
                change block ∈ sptDomainSet (findLocState s)
                rw [domain_findLocState s]
                exact Or.inl (Or.inl (Or.inl
                  ((sptDomainSet_mem (getLocals s.locals) block).mpr hmemLocals)))
              have hlook : sptLookup block s.code = sptLookup block t.code :=
                (hcode block hreach).symm
              simp only [wordSemFindCode, dite_eq_right hne, hlast, hlook]

private theorem findWordRef_subset_of_codeClosed {width : Nat} [NeZero width]
    {reachable : NumSet} {code : Spt (Nat × WordLangProgHOL (BitVec width))}
    {prog : WordLangProgHOL (BitVec width)} {k arity : Nat}
    (hclosed : codeClosed reachable code)
    (hlookup : sptLookup k code = some (arity, prog))
    (hk : sptMem k reachable) :
    sptDomainSet (findWordRef prog) ⊆ sptDomainSet reachable := by
  rcases hclosed with ⟨code1, hcode, hprop⟩
  rw [hcode, sptLookup_sptFromAList, sptAListLookup_eq_lookup] at hlookup
  have hhol : holAlookup code1 k = some (arity, prog) := by
    rw [holAlookup_eq_lookup]
    exact hlookup
  have hana := lookupAnalyseWordCode code1 k arity prog hhol
  intro m hm
  have hm' : sptMem m (findWordRef prog) := (sptDomainSet_mem _ m).mp hm
  obtain ⟨u, hu⟩ := (sptMem_iff_lookup m (findWordRef prog)).mp hm'
  cases u
  have hadj : isAdjacent (analyseWordCode code1) k m :=
    ⟨findWordRef prog, hana, hu⟩
  have hpath : isReachable (analyseWordCode code1) k m :=
    Relation.ReflTransGen.head hadj .refl
  exact (sptDomainSet_mem reachable m).mpr (hprop k m ⟨hk, hpath⟩)

private theorem findCode_lookup_reachable {width : Nat} [NeZero width] {C : Type} {F : Type}
    {reachable : NumSet} {s t : WordSemStateFiniteExact width C F}
    {ret : Option (List Nat × WordLangCutsetsHOL × WordLangProgHOL (BitVec width) ×
      Nat × Nat)}
    {dest : Option Nat} {args : List Nat}
    {handler : Option (Nat × WordLangProgHOL (BitVec width) × Nat × Nat)}
    {xs args1 : List (WordLocW width)} {prog : WordLangProgHOL (BitVec width)}
    {ss : Option Nat}
    (hrel : wordStateRel reachable s t)
    (hg : WordSemStateFiniteExact.getVars args s = some xs)
    (hbad : ¬ wordSemBadDestArgs dest args = true)
    (hf : wordSemFindCode dest (wordSemAddRetLoc ret xs) s.code s.stackSize =
      some (args1, prog, ss))
    (hdom : sptDomainSet (findWordRef (.call ret dest args handler)) ⊆
      sptDomainSet reachable) :
    ∃ k arity, sptLookup k s.code = some (arity, prog) ∧ sptMem k reachable := by
  cases dest with
  | some p =>
      simp only [wordSemFindCode] at hf
      cases hlook : sptLookup p s.code with
      | none =>
          simp only [hlook] at hf
          simp at hf
      | some entry =>
          obtain ⟨arity, exp⟩ := entry
          by_cases hlen : (wordSemAddRetLoc ret xs).length = arity
          · simp only [hlook, ite_eq_left hlen, Option.some.injEq, Prod.mk.injEq] at hf
            obtain ⟨-, rfl, -⟩ := hf
            refine ⟨p, arity, hlook, ?_⟩
            apply hdom
            rw [sptDomainSet_mem]
            unfold findWordRef
            simp [sptMem_sptUnion, sptMem_sptInsert]
          · simp only [hlook, ite_eq_right hlen] at hf
            simp at hf
  | none =>
      have hargs_ne : args ≠ [] := by
        intro hargs
        apply hbad
        subst hargs
        rfl
      have hxne : xs ≠ [] := getVars_ne_nil_of_args_ne_nil hg hargs_ne
      have hne : wordSemAddRetLoc ret xs ≠ [] := addRetLoc_ne_nil hxne
      cases hlast : (wordSemAddRetLoc ret xs).getLast hne with
      | word value =>
          simp only [wordSemFindCode, dite_eq_right hne, hlast] at hf
          simp at hf
      | loc block offset =>
          cases offset with
          | succ offset =>
              simp only [wordSemFindCode, dite_eq_right hne, hlast] at hf
              simp at hf
          | zero =>
              have hmem : (.loc block 0 : WordLocW width) ∈ xs := by
                rw [← hlast]
                exact getLast_addRetLoc_mem hxne
              have hmemLocals : sptMem block (getLocals s.locals) :=
                getVars_get_locals args s xs block 0 ⟨hg, hmem⟩
              have hreach : sptMem block reachable := by
                apply wordStateRel_domain hrel block
                change block ∈ sptDomainSet (findLocState s)
                rw [domain_findLocState s]
                exact Or.inl (Or.inl (Or.inl
                  ((sptDomainSet_mem (getLocals s.locals) block).mpr hmemLocals)))
              cases hlook : sptLookup block s.code with
              | none =>
                  simp only [wordSemFindCode, dite_eq_right hne, hlast, hlook] at hf
                  simp at hf
              | some entry =>
                  obtain ⟨arity, exp⟩ := entry
                  by_cases hlen : (wordSemAddRetLoc ret xs).length = arity + 1
                  · simp only [wordSemFindCode, dite_eq_right hne, hlast, hlook,
                      ite_eq_left hlen, Option.some.injEq, Prod.mk.injEq] at hf
                    obtain ⟨-, rfl, -⟩ := hf
                    exact ⟨block, arity, hlook, hreach⟩
                  · simp only [wordSemFindCode, dite_eq_right hne, hlast, hlook,
                      ite_eq_right hlen] at hf
                    simp at hf

private theorem findWordRef_subset_of_findCode {width : Nat} [NeZero width]
    {C : Type} {F : Type} {reachable : NumSet}
    {s t : WordSemStateFiniteExact width C F}
    {ret : Option (List Nat × WordLangCutsetsHOL × WordLangProgHOL (BitVec width) ×
      Nat × Nat)}
    {dest : Option Nat} {args : List Nat}
    {handler : Option (Nat × WordLangProgHOL (BitVec width) × Nat × Nat)}
    {xs args1 : List (WordLocW width)} {prog : WordLangProgHOL (BitVec width)}
    {ss : Option Nat}
    (hclosed : codeClosed reachable s.code)
    (hrel : wordStateRel reachable s t)
    (hg : WordSemStateFiniteExact.getVars args s = some xs)
    (hbad : ¬ wordSemBadDestArgs dest args = true)
    (hf : wordSemFindCode dest (wordSemAddRetLoc ret xs) s.code s.stackSize =
      some (args1, prog, ss))
    (hdom : sptDomainSet (findWordRef (.call ret dest args handler)) ⊆
      sptDomainSet reachable) :
    sptDomainSet (findWordRef prog) ⊆ sptDomainSet reachable := by
  obtain ⟨k, arity, hlook, hreach⟩ :=
    findCode_lookup_reachable hrel hg hbad hf hdom
  exact findWordRef_subset_of_codeClosed hclosed hlook hreach

private theorem wordStateRel_callEnv {width : Nat} [NeZero width] {C : Type} {F : Type}
    {reachable : NumSet} {s t : WordSemStateFiniteExact width C F}
    (args : List (WordLocW width)) (ss : Option Nat)
    (hrel : wordStateRel reachable s t)
    (hsub : sptDomainSet (getLocals (sptFromList2 args)) ⊆
      sptDomainSet reachable) :
    wordStateRel reachable
      (WordSemStateFiniteExact.callEnv args ss s)
      (WordSemStateFiniteExact.callEnv args ss t) := by
  have hfields := hrel
  rw [wordStateRel] at hfields
  rcases hfields with ⟨hlocals, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain,
    hpermute, hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler,
    hclock, htermdep, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize,
    hcodeRel, hdomain⟩
  rw [wordStateRel]
  refine ⟨rfl, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain, hpermute,
    hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler, hclock,
    htermdep, hbe, hffi, rfl, ?_, hstackLimit, hstackSize, hcodeRel, ?_⟩
  · simp only [WordSemStateFiniteExact.callEnv, hstackMax, hstack]
  · intro n hn
    have hn' : n ∈ sptDomainSet
        (findLocState (WordSemStateFiniteExact.callEnv args ss s)) := hn
    rw [domain_findLocState] at hn'
    dsimp only [WordSemStateFiniteExact.callEnv] at hn'
    rcases hn' with ((hgl | hgs) | hgk) | hgm
    · exact (sptDomainSet_mem reachable n).mp
        (hsub ((sptDomainSet_mem (getLocals (sptFromList2 args)) n).mpr hgl))
    · exact hdomain n (by
        show n ∈ sptDomainSet (findLocState s)
        rw [domain_findLocState s]
        exact Or.inl (Or.inl (Or.inr hgs)))
    · exact hdomain n (by
        show n ∈ sptDomainSet (findLocState s)
        rw [domain_findLocState s]
        exact Or.inl (Or.inr hgk))
    · exact hdomain n (by
        show n ∈ sptDomainSet (findLocState s)
        rw [domain_findLocState s]
        exact Or.inr hgm)

private theorem wordStateRel_pushEnv_inter {width : Nat} [NeZero width] {C : Type} {F : Type}
    {reachable : NumSet} {s t : WordSemStateFiniteExact width C F}
    (l1 l2 : WordLangNumSetHOL)
    (handler : Option (Nat × WordLangProgHOL (BitVec width) × Nat × Nat))
    (hrel : wordStateRel reachable s t) :
    wordStateRel reachable
      (WordSemStateFiniteExact.pushEnv (sptInter s.locals l1, sptInter s.locals l2)
        handler (decClock s))
      (WordSemStateFiniteExact.pushEnv (sptInter s.locals l1, sptInter s.locals l2)
        handler (decClock t)) := by
  rcases handler with _ | ⟨w, h, hl1, hl2⟩
  all_goals
    have hfields := hrel
    rw [wordStateRel] at hfields
    rcases hfields with ⟨hlocals, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain,
      hpermute, hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler,
      hclock, htermdep, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize,
      hcodeRel, hdomain⟩
    have hlocalsDom : ∀ x, sptMem x (getLocals s.locals) → sptMem x reachable := by
      intro x hx
      exact hdomain x (by
        show x ∈ sptDomainSet (findLocState s)
        rw [domain_findLocState s]
        exact Or.inl (Or.inl (Or.inl hx)))
    have hstackDom : ∀ x, sptMem x (getStack s.stack) → sptMem x reachable := by
      intro x hx
      exact hdomain x (by
        show x ∈ sptDomainSet (findLocState s)
        rw [domain_findLocState s]
        exact Or.inl (Or.inr hx))
    have hnewStackSub := stackListRearrangeLemma s (fun x => sptMem x reachable)
      l2 none s.localsSize l1 ⟨hlocalsDom, hstackDom⟩
    rw [wordStateRel]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      first
      | assumption
      | (simp only [WordSemStateFiniteExact.pushEnv, decClock, hlocals, hfpRegs, hstore,
          hstack, hmemory, hmdomain, hshMdomain, hpermute, hcompile, hcompileOracle,
          hcodeBuffer, hdataBuffer, hgcFun, hhandler, hclock, htermdep, hbe, hffi,
          hlocalsSize, hstackMax, hstackLimit, hstackSize]
         done)
      | (simpa only [WordSemStateFiniteExact.pushEnv, decClock] using hcodeRel)
      | (intro n hn
         rw [← sptDomainSet_mem] at hn
         rw [domain_findLocState] at hn
         dsimp only [WordSemStateFiniteExact.pushEnv, decClock] at hn
         rcases hn with ((hgl | hgs) | hgk) | hgm
         · exact hlocalsDom n ((sptDomainSet_mem (getLocals s.locals) n).mp hgl)
         · exact hdomain n (by
             show n ∈ sptDomainSet (findLocState s)
             rw [domain_findLocState s]
             exact Or.inl (Or.inl (Or.inr hgs)))
         · apply hnewStackSub
           simpa only [getStack_cons] using hgk
         · exact hdomain n (by
             show n ∈ sptDomainSet (findLocState s)
             rw [domain_findLocState s]
             exact Or.inr hgm))

private theorem pushEnv_code {width : Nat} [NeZero width] {C : Type} {F : Type}
    (envs : Spt (WordLocW width) × Spt (WordLocW width))
    (handler : Option (Nat × WordLangProgHOL (BitVec width) × Nat × Nat))
    (state : WordSemStateFiniteExact width C F) :
    (WordSemStateFiniteExact.pushEnv envs handler state).code = state.code := by
  cases handler with
  | none => rfl
  | some entry =>
      obtain ⟨w, h, l1, l2⟩ := entry
      rfl

private theorem pushEnv_gcFun {width : Nat} [NeZero width] {C : Type} {F : Type}
    (envs : Spt (WordLocW width) × Spt (WordLocW width))
    (handler : Option (Nat × WordLangProgHOL (BitVec width) × Nat × Nat))
    (state : WordSemStateFiniteExact width C F) :
    (WordSemStateFiniteExact.pushEnv envs handler state).gcFun = state.gcFun := by
  cases handler with
  | none => rfl
  | some entry =>
      obtain ⟨w, h, l1, l2⟩ := entry
      rfl

private theorem getLocals_fromList2_subset {width : Nat} [NeZero width]
    {C : Type} {F : Type} {args : List Nat}
    {state : WordSemStateFiniteExact width C F} {x : List (WordLocW width)}
    (hg : WordSemStateFiniteExact.getVars args state = some x) :
    sptDomainSet (getLocals (sptFromList2 x)) ⊆
      sptDomainSet (getLocals state.locals) := by
  cases x with
  | nil =>
      intro location hmem
      simp only [sptFromList2, List.foldl_nil, getLocals_ln, sptDomainSet_mem] at hmem
      simp at hmem
  | cons y ys =>
      exact getLocals_fromList2 args state (y :: ys) (sptFromList2 (y :: ys))
        ⟨hg, by simp, rfl⟩

private theorem destWordLoc_subset_of_exception_dest {width : Nat} [NeZero width]
    {reachable : NumSet} {x' y : WordLocW width}
    (hdest : (destResultLoc (some (.exception x' y)) : Set Nat) ⊆
      sptDomainSet reachable) :
    (match destWordLoc y with
      | none => (∅ : Set Nat)
      | some n => ({n} : Set Nat)) ⊆ sptDomainSet reachable := by
  cases y with
  | word w => simp
  | loc block offset =>
      intro m hm
      simp only [destWordLoc_loc, Set.mem_singleton_iff] at hm
      subst m
      have hmem : block ∈ (destResultLoc (some (.exception x' (.loc block offset))) :
          Set Nat) := by
        simp [destResultLoc]
      exact hdest hmem

private theorem noInstallCode_of_eval {width : Nat} [NeZero width] {C : Type} {F : Type}
    (p : WordLangProgHOL (BitVec width)) (st : WordSemStateFiniteExact width C F)
    (res : Option (WordSemResult width)) (s1 : WordSemStateFiniteExact width C F)
    (hev : evaluate p st = (res, s1))
    (hni : noInstallSubprogsHOL p = true)
    (hcode : WordProps.noInstallCode st.code) :
    WordProps.noInstallCode s1.code := by
  have h := noInstallEvaluateConstCode p st res s1 ⟨hev, hni, hcode⟩
  rw [← h]
  exact hcode

private theorem codeClosed_of_eval {width : Nat} [NeZero width] {C : Type} {F : Type}
    (reachable : NumSet) (p : WordLangProgHOL (BitVec width))
    (st : WordSemStateFiniteExact width C F)
    (res : Option (WordSemResult width)) (s1 : WordSemStateFiniteExact width C F)
    (hev : evaluate p st = (res, s1))
    (hni : noInstallSubprogsHOL p = true)
    (hcode : WordProps.noInstallCode st.code)
    (hclosed : codeClosed reachable st.code) :
    codeClosed reachable s1.code := by
  have h := noInstallEvaluateConstCode p st res s1 ⟨hev, hni, hcode⟩
  rw [← h]
  exact hclosed

private theorem gcNoNewLocs_of_eval {width : Nat} [NeZero width] {C : Type} {F : Type}
    (p : WordLangProgHOL (BitVec width)) (st : WordSemStateFiniteExact width C F)
    (res : Option (WordSemResult width)) (s1 : WordSemStateFiniteExact width C F)
    (hev : evaluate p st = (res, s1))
    (hgc : gcNoNewLocs st.gcFun) :
    gcNoNewLocs s1.gcFun := by
  have h := (evaluate_consts p st res s1 hev).1
  rw [← h]
  exact hgc

private theorem popEnv_code_eq {width : Nat} [NeZero width] {C : Type} {F : Type}
    (s s' : WordSemStateFiniteExact width C F) (hp : popEnv s = some s') :
    s.code = s'.code := (popEnvCodeGcFunClock s s' hp).1

private theorem popEnv_gcFun_eq {width : Nat} [NeZero width] {C : Type} {F : Type}
    (s s' : WordSemStateFiniteExact width C F) (hp : popEnv s = some s') :
    s.gcFun = s'.gcFun := (popEnvCodeGcFunClock s s' hp).2.2.2.1

private theorem getLocals_fromList2_values_subset {width : Nat} [NeZero width]
    {reachable : NumSet} {values : List (WordLocW width)}
    (hvals : ∀ v ∈ values,
      (match destWordLoc v with
        | none => (∅ : Set Nat)
        | some n => ({n} : Set Nat)) ⊆ sptDomainSet reachable) :
    sptDomainSet (getLocals (sptFromList2 values)) ⊆ sptDomainSet reachable := by
  intro location hmem
  obtain ⟨key, offset, hkey⟩ :=
    (domainGetLocalsLookup location (sptFromList2 values)).mp hmem
  have hmemList : (.loc location offset : WordLocW width) ∈ values :=
    sptLookup_sptFromList2_mem values key (.loc location offset) hkey
  have hv := hvals (.loc location offset) hmemList
  exact hv (by simp)

private theorem callEnv_args_subset {width : Nat} [NeZero width] {C : Type} {F : Type}
    {reachable : NumSet} {s t : WordSemStateFiniteExact width C F}
    {ret : Option (List Nat × WordLangCutsetsHOL × WordLangProgHOL (BitVec width) ×
      Nat × Nat)}
    {dest : Option Nat} {args : List Nat}
    {handler : Option (Nat × WordLangProgHOL (BitVec width) × Nat × Nat)}
    {xs args1 : List (WordLocW width)} {prog : WordLangProgHOL (BitVec width)}
    {ss : Option Nat}
    (hrel : wordStateRel reachable s t)
    (hg : WordSemStateFiniteExact.getVars args s = some xs)
    (hbad : ¬ wordSemBadDestArgs dest args = true)
    (hf : wordSemFindCode dest (wordSemAddRetLoc ret xs) s.code s.stackSize =
      some (args1, prog, ss))
    (hdom : sptDomainSet (findWordRef (.call ret dest args handler)) ⊆
      sptDomainSet reachable) :
    sptDomainSet (getLocals (sptFromList2 args1)) ⊆ sptDomainSet reachable := by
  have hxs_reach : ∀ v ∈ xs,
      (match destWordLoc v with
        | none => (∅ : Set Nat)
        | some n => ({n} : Set Nat)) ⊆ sptDomainSet reachable := by
    intro v hv
    cases v with
    | word w => simp
    | loc block offset =>
        intro location hloc
        simp only [destWordLoc_loc, Set.mem_singleton_iff] at hloc
        subst location
        have hmemLocals := getVars_get_locals args s xs block offset ⟨hg, hv⟩
        have hreach : sptMem block reachable := by
          apply wordStateRel_domain hrel block
          change block ∈ sptDomainSet (findLocState s)
          rw [domain_findLocState s]
          exact Or.inl (Or.inl (Or.inl ((sptDomainSet_mem _ block).mpr hmemLocals)))
        exact (sptDomainSet_mem reachable block).mpr hreach
  have hvals_add : ∀ v ∈ wordSemAddRetLoc ret xs,
      (match destWordLoc v with
        | none => (∅ : Set Nat)
        | some n => ({n} : Set Nat)) ⊆ sptDomainSet reachable := by
    intro v hv
    cases ret with
    | none => exact hxs_reach v hv
    | some rt =>
        obtain ⟨n, names, retHandler, l1, l2⟩ := rt
        simp only [wordSemAddRetLoc, List.mem_cons] at hv
        rcases hv with rfl | hv
        · intro location hloc
          simp only [destWordLoc_loc, Set.mem_singleton_iff] at hloc
          subst location
          apply (sptDomainSet_mem reachable l1).mpr
          apply hdom
          rw [sptDomainSet_mem]
          unfold findWordRef
          simp [sptMem_sptUnion, sptMem_sptInsert]
        · exact hxs_reach v hv
  cases dest with
  | some p =>
      simp only [wordSemFindCode] at hf
      cases hlook : sptLookup p s.code with
      | none =>
          simp only [hlook] at hf
          simp at hf
      | some entry =>
          obtain ⟨arity, exp⟩ := entry
          by_cases hlen : (wordSemAddRetLoc ret xs).length = arity
          · simp only [hlook, ite_eq_left hlen, Option.some.injEq, Prod.mk.injEq] at hf
            obtain ⟨hargs, -, -⟩ := hf
            apply getLocals_fromList2_values_subset
            intro v hv
            exact hvals_add v (hargs ▸ hv)
          · simp only [hlook, ite_eq_right hlen] at hf
            simp at hf
  | none =>
      have hargs_ne : args ≠ [] := by
        intro hargs
        apply hbad
        subst hargs
        rfl
      have hxne : xs ≠ [] := getVars_ne_nil_of_args_ne_nil hg hargs_ne
      have hne : wordSemAddRetLoc ret xs ≠ [] := addRetLoc_ne_nil hxne
      cases hlast : (wordSemAddRetLoc ret xs).getLast hne with
      | word value =>
          simp only [wordSemFindCode, dite_eq_right hne, hlast] at hf
          simp at hf
      | loc block offset =>
          cases offset with
          | succ offset =>
              simp only [wordSemFindCode, dite_eq_right hne, hlast] at hf
              simp at hf
          | zero =>
              cases hlook : sptLookup block s.code with
              | none =>
                  simp only [wordSemFindCode, dite_eq_right hne, hlast, hlook] at hf
                  simp at hf
              | some entry =>
                  obtain ⟨arity, exp⟩ := entry
                  by_cases hlen : (wordSemAddRetLoc ret xs).length = arity + 1
                  · simp only [wordSemFindCode, dite_eq_right hne, hlast, hlook,
                      ite_eq_left hlen, Option.some.injEq, Prod.mk.injEq] at hf
                    obtain ⟨hargs, -, -⟩ := hf
                    apply getLocals_fromList2_values_subset
                    intro v hv
                    apply hvals_add v
                    apply List.mem_of_mem_dropLast
                    exact hargs ▸ hv
                  · simp only [wordSemFindCode, dite_eq_right hne, hlast, hlook,
                      ite_eq_right hlen] at hf
                    simp at hf

private theorem pushEnv_stack_eq {width : Nat} [NeZero width] {C : Type} {F : Type}
    {reachable : NumSet} {s t : WordSemStateFiniteExact width C F}
    (hrel : wordStateRel reachable s t)
    (envs : Spt (WordLocW width) × Spt (WordLocW width))
    (handler : Option (Nat × WordLangProgHOL (BitVec width) × Nat × Nat)) :
    (WordSemStateFiniteExact.pushEnv envs handler s).stack =
      (WordSemStateFiniteExact.pushEnv envs handler t).stack := by
  rcases handler with _ | ⟨w, h, hl1, hl2⟩
  all_goals
    have reads := stateRelReads hrel
    simp only [WordSemStateFiniteExact.pushEnv, reads.stack, reads.localsSize,
      reads.permute, reads.handler]

private theorem pushEnv_stackMax_eq {width : Nat} [NeZero width] {C : Type} {F : Type}
    {reachable : NumSet} {s t : WordSemStateFiniteExact width C F}
    (hrel : wordStateRel reachable s t)
    (envs : Spt (WordLocW width) × Spt (WordLocW width))
    (handler : Option (Nat × WordLangProgHOL (BitVec width) × Nat × Nat)) :
    (WordSemStateFiniteExact.pushEnv envs handler s).stackMax =
      (WordSemStateFiniteExact.pushEnv envs handler t).stackMax := by
  rcases handler with _ | ⟨w, h, hl1, hl2⟩
  all_goals
    have reads := stateRelReads hrel
    simp only [WordSemStateFiniteExact.pushEnv, reads.stackMax, reads.stack,
      reads.localsSize, reads.permute, reads.handler]

private theorem callEnv_stackMax_eq {width : Nat} [NeZero width] {C : Type} {F : Type}
    {reachable : NumSet} {s t : WordSemStateFiniteExact width C F}
    (hrel : wordStateRel reachable s t)
    (args1 : List (WordLocW width)) (ss2 : Option Nat)
    (envs : Spt (WordLocW width) × Spt (WordLocW width))
    (handler : Option (Nat × WordLangProgHOL (BitVec width) × Nat × Nat)) :
    (WordSemStateFiniteExact.callEnv args1 ss2
        (WordSemStateFiniteExact.pushEnv envs handler s)).stackMax =
      (WordSemStateFiniteExact.callEnv args1 ss2
        (WordSemStateFiniteExact.pushEnv envs handler t)).stackMax := by
  have hmax := pushEnv_stackMax_eq hrel envs handler
  have hstack := pushEnv_stack_eq hrel envs handler
  simp only [WordSemStateFiniteExact.callEnv, hmax, hstack]

private theorem wordStateRel_timeoutState {width : Nat} [NeZero width]
    {C : Type} {F : Type} {reachable : NumSet}
    {s t : WordSemStateFiniteExact width C F}
    (hrel : wordStateRel reachable s t)
    (args1 : List (WordLocW width)) (ss2 : Option Nat)
    (envs : Spt (WordLocW width) × Spt (WordLocW width))
    (handler : Option (Nat × WordLangProgHOL (BitVec width) × Nat × Nat)) :
    wordStateRel reachable
      (flushState true { s with
        stack := []
        stackMax := (WordSemStateFiniteExact.callEnv args1 ss2
          (WordSemStateFiniteExact.pushEnv envs handler s)).stackMax })
      (flushState true { t with
        stack := []
        stackMax := (WordSemStateFiniteExact.callEnv args1 ss2
          (WordSemStateFiniteExact.pushEnv envs handler t)).stackMax }) := by
  have hfields := hrel
  rw [wordStateRel] at hfields
  rcases hfields with ⟨hlocals, hfpRegs, hstore, hstack, hmemory, hmdomain, hshMdomain,
    hpermute, hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler,
    hclock, htermdep, hbe, hffi, hlocalsSize, hstackMax, hstackLimit, hstackSize,
    hcodeRel, hdomain⟩
  have hmax : (WordSemStateFiniteExact.callEnv args1 ss2
        (WordSemStateFiniteExact.pushEnv envs handler t)).stackMax =
      (WordSemStateFiniteExact.callEnv args1 ss2
        (WordSemStateFiniteExact.pushEnv envs handler s)).stackMax :=
    (callEnv_stackMax_eq hrel args1 ss2 envs handler).symm
  have hmid : wordStateRel reachable
      { s with
        stack := []
        stackMax := (WordSemStateFiniteExact.callEnv args1 ss2
          (WordSemStateFiniteExact.pushEnv envs handler s)).stackMax }
      { t with
        stack := []
        stackMax := (WordSemStateFiniteExact.callEnv args1 ss2
          (WordSemStateFiniteExact.pushEnv envs handler t)).stackMax } := by
    rw [wordStateRel]
    refine ⟨hlocals, hfpRegs, hstore, rfl, hmemory, hmdomain, hshMdomain, hpermute,
      hcompile, hcompileOracle, hcodeBuffer, hdataBuffer, hgcFun, hhandler, hclock,
      htermdep, hbe, hffi, hlocalsSize, hmax, hstackLimit, hstackSize, hcodeRel, ?_⟩
    intro n hn
    have hn' : n ∈ sptDomainSet (findLocState
        { s with
          stack := []
          stackMax := (WordSemStateFiniteExact.callEnv args1 ss2
            (WordSemStateFiniteExact.pushEnv envs handler s)).stackMax }) := hn
    rw [domain_findLocState] at hn'
    dsimp only at hn'
    rcases hn' with ((hgl | hgs) | hgk) | hgm
    · exact hdomain n (by
        show n ∈ sptDomainSet (findLocState s)
        rw [domain_findLocState s]
        exact Or.inl (Or.inl (Or.inl hgl)))
    · exact hdomain n (by
        show n ∈ sptDomainSet (findLocState s)
        rw [domain_findLocState s]
        exact Or.inl (Or.inl (Or.inr hgs)))
    · have hemp : n ∈ sptDomainSet (Spt.ln : NumSet) := hgk
      rw [sptDomainSet_mem] at hemp
      simp only [sptMem_ln] at hemp
    · exact hdomain n (by
        show n ∈ sptDomainSet (findLocState s)
        rw [domain_findLocState s]
        exact Or.inr hgm)
  exact wordStateRel_flushState_true reachable _ _ hmid

private theorem retHandler_domain_subset {width : Nat} [NeZero width]
    {reachable : NumSet} {dest : Option Nat} {args : List Nat}
    {handler : Option (Nat × WordLangProgHOL (BitVec width) × Nat × Nat)}
    {n : List Nat} {names : WordLangCutsetsHOL}
    {retHandler : WordLangProgHOL (BitVec width)} {l1 l2 : Nat}
    (hdom : sptDomainSet (findWordRef (.call
      (some (n, names, retHandler, l1, l2)) dest args handler)) ⊆
      sptDomainSet reachable) :
    sptDomainSet (findWordRef retHandler) ⊆ sptDomainSet reachable := by
  intro x hx
  apply hdom
  rw [sptDomainSet_mem] at hx ⊢
  unfold findWordRef
  simp only [sptMem_sptUnion, sptMem_sptInsert]
  exact Or.inr (Or.inl (Or.inr hx))

private theorem handler_domain_subset {width : Nat} [NeZero width]
    {reachable : NumSet} {dest : Option Nat} {args : List Nat}
    {ret : Option (List Nat × WordLangCutsetsHOL × WordLangProgHOL (BitVec width) ×
      Nat × Nat)}
    {n' : Nat} {hprog : WordLangProgHOL (BitVec width)} {l1' l2' : Nat}
    (hdom : sptDomainSet (findWordRef (.call ret dest args
      (some (n', hprog, l1', l2')))) ⊆ sptDomainSet reachable) :
    sptDomainSet (findWordRef hprog) ⊆ sptDomainSet reachable := by
  intro x hx
  apply hdom
  rw [sptDomainSet_mem] at hx ⊢
  unfold findWordRef
  simp only [sptMem_sptUnion]
  exact Or.inr (Or.inr hx)

private theorem noInstall_retHandler_of_call {width : Nat} [NeZero width]
    {dest : Option Nat} {args : List Nat}
    {handler : Option (Nat × WordLangProgHOL (BitVec width) × Nat × Nat)}
    {n : List Nat} {names : WordLangCutsetsHOL}
    {retHandler : WordLangProgHOL (BitVec width)} {l1 l2 : Nat}
    (h : noInstallSubprogsHOL (.call (some (n, names, retHandler, l1, l2))
      dest args handler) = true) :
    noInstallSubprogsHOL retHandler = true := by
  have h' := h
  unfold noInstallSubprogsHOL notCreatedSubprogsWithMemOp at h'
  dsimp only at h'
  simp only [Bool.and_eq_true, true_and] at h'
  exact h'.1

private theorem noInstall_handler_of_call {width : Nat} [NeZero width]
    {ret : Option (List Nat × WordLangCutsetsHOL × WordLangProgHOL (BitVec width) ×
      Nat × Nat)}
    {dest : Option Nat} {args : List Nat}
    {n' : Nat} {hprog : WordLangProgHOL (BitVec width)} {l1' l2' : Nat}
    (h : noInstallSubprogsHOL (.call ret dest args
      (some (n', hprog, l1', l2'))) = true) :
    noInstallSubprogsHOL hprog = true := by
  have h' := h
  unfold noInstallSubprogsHOL notCreatedSubprogsWithMemOp at h'
  dsimp only at h'
  simp only [Bool.and_eq_true, true_and] at h'
  exact h'.2

private theorem cutName_eq_inter {width : Nat} [NeZero width]
    (nameSet : Spt Unit) (locals : Spt (WordLocW width))
    (e : Spt (WordLocW width))
    (h : wordSemCutNames nameSet locals = some e) :
    e = sptInter locals nameSet := by
  unfold wordSemCutNames at h
  split at h
  · simp only [Option.some.injEq] at h
    exact h.symm
  · simp at h

private theorem cutEnvs_eq_inter {width : Nat} [NeZero width]
    (names : WordLangCutsetsHOL) (locals : Spt (WordLocW width))
    (envs : Spt (WordLocW width) × Spt (WordLocW width))
    (h : wordSemCutEnvs names locals = some envs) :
    envs = (sptInter locals names.1, sptInter locals names.2) := by
  unfold wordSemCutEnvs at h
  cases h1 : wordSemCutNames names.1 locals with
  | none =>
      simp only [h1] at h
      simp at h
  | some e1 =>
      cases h2 : wordSemCutNames names.2 locals with
      | none =>
          simp only [h1, h2] at h
          simp at h
      | some e2 =>
          simp only [h1, h2, Option.some.injEq] at h
          subst h
          have he1 := cutName_eq_inter names.1 locals e1 h1
          have he2 := cutName_eq_inter names.2 locals e2 h2
          rw [he1, he2]

theorem wordRemoval_Call {width : Nat} [NeZero width] {C : Type} {F : Type}
    (ret : Option (List Nat × WordLangCutsetsHOL × WordLangProgHOL (BitVec width) ×
      Nat × Nat))
    (dest : Option Nat) (args : List Nat)
    (handler : Option (Nat × WordLangProgHOL (BitVec width) × Nat × Nat))
    (s : WordSemStateFiniteExact width C F)
    (ihReturn : ∀ (xs args1 : List (WordLocW width))
      (prog : WordLangProgHOL (BitVec width)) (ss2 : Option Nat)
      (n : List Nat) (names : WordLangCutsetsHOL)
      (retHandler : WordLangProgHOL (BitVec width)) (l1 l2 : Nat)
      (envs : Spt (WordLocW width) × Spt (WordLocW width))
      (s2 : WordSemStateFiniteExact width C F)
      (x : WordLocW width) (ys : List (WordLocW width))
      (s1 : WordSemStateFiniteExact width C F),
      WordSemStateFiniteExact.getVars args s = some xs →
      ¬ wordSemBadDestArgs dest args = true →
      wordSemFindCode dest (wordSemAddRetLoc ret xs) s.code s.stackSize =
        some (args1, prog, ss2) →
      ret = some (n, names, retHandler, l1, l2) →
      ¬ (sptDomainEmpty names.1 ∨ ¬ n.Nodup) →
      wordSemCutEnvs names s.locals = some envs →
      s.clock ≠ 0 →
      evaluate prog (WordSemStateFiniteExact.callEnv args1 ss2
          (WordSemStateFiniteExact.pushEnv envs handler
            (WordSemStateFiniteExact.decClock s))) =
        (some (.result x ys), s2) →
      ¬ (x ≠ .loc l1 l2 ∨ ys.length ≠ n.length) →
      popEnv s2 = some s1 →
      sptDomainEqUnion s1.locals envs.1 envs.2 →
      removalPost retHandler (setVars n ys s1))
    (ihException : ∀ (xs args1 : List (WordLocW width))
      (prog : WordLangProgHOL (BitVec width)) (ss2 : Option Nat)
      (n : List Nat) (names : WordLangCutsetsHOL)
      (retHandler : WordLangProgHOL (BitVec width)) (l1 l2 : Nat)
      (envs : Spt (WordLocW width) × Spt (WordLocW width))
      (s2 : WordSemStateFiniteExact width C F)
      (x' y : WordLocW width) (n' : Nat)
      (hprog : WordLangProgHOL (BitVec width)) (l1' l2' : Nat),
      WordSemStateFiniteExact.getVars args s = some xs →
      ¬ wordSemBadDestArgs dest args = true →
      wordSemFindCode dest (wordSemAddRetLoc ret xs) s.code s.stackSize =
        some (args1, prog, ss2) →
      ret = some (n, names, retHandler, l1, l2) →
      ¬ (sptDomainEmpty names.1 ∨ ¬ n.Nodup) →
      wordSemCutEnvs names s.locals = some envs →
      s.clock ≠ 0 →
      evaluate prog (WordSemStateFiniteExact.callEnv args1 ss2
          (WordSemStateFiniteExact.pushEnv envs handler
            (WordSemStateFiniteExact.decClock s))) =
        (some (.exception x' y), s2) →
      handler = some (n', hprog, l1', l2') →
      x' = .loc l1' l2' →
      sptDomainEqUnion s2.locals envs.1 envs.2 →
      removalPost hprog (setVar n' y s2))
    (ihCallee : ∀ (xs args1 : List (WordLocW width))
      (prog : WordLangProgHOL (BitVec width)) (ss2 : Option Nat)
      (n : List Nat) (names : WordLangCutsetsHOL)
      (retHandler : WordLangProgHOL (BitVec width)) (l1 l2 : Nat)
      (envs : Spt (WordLocW width) × Spt (WordLocW width)),
      WordSemStateFiniteExact.getVars args s = some xs →
      ¬ wordSemBadDestArgs dest args = true →
      wordSemFindCode dest (wordSemAddRetLoc ret xs) s.code s.stackSize =
        some (args1, prog, ss2) →
      ret = some (n, names, retHandler, l1, l2) →
      ¬ (sptDomainEmpty names.1 ∨ ¬ n.Nodup) →
      wordSemCutEnvs names s.locals = some envs →
      s.clock ≠ 0 →
      removalPost prog (WordSemStateFiniteExact.callEnv args1 ss2
        (WordSemStateFiniteExact.pushEnv envs handler
          (WordSemStateFiniteExact.decClock s))))
    (ihTail : ∀ (xs args1 : List (WordLocW width))
      (prog : WordLangProgHOL (BitVec width)) (ss2 : Option Nat),
      WordSemStateFiniteExact.getVars args s = some xs →
      ¬ wordSemBadDestArgs dest args = true →
      wordSemFindCode dest (wordSemAddRetLoc ret xs) s.code s.stackSize =
        some (args1, prog, ss2) →
      ret = none → handler = none → s.clock ≠ 0 →
      removalPost prog (WordSemStateFiniteExact.callEnv args1 ss2
        (WordSemStateFiniteExact.decClock s))) :
    removalPost (width := width) (C := C) (F := F)
      (.call ret dest args handler) s := by
  intro result newState reachable removedState hprem
  rcases hprem with ⟨hEval, hresErr, hrel, hgc, hni, hcodeS, hcodeT, hdomain, hclosed⟩
  have hreb := evaluate_def_rebound (width := width) (C := C) (F := F)
  have ht := hreb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [ht s] at hEval
  rw [ht removedState]
  have hvarT : WordSemStateFiniteExact.getVars args removedState =
      WordSemStateFiniteExact.getVars args s :=
    wordStateRel_getVars reachable s removedState args hrel
  cases hg : WordSemStateFiniteExact.getVars args s with
  | none =>
      simp only [hg, Prod.mk.injEq] at hEval
      exact absurd hEval.1.symm hresErr
  | some xs =>
      simp only [hg] at hEval
      simp only [hvarT, hg]
      by_cases hbad : wordSemBadDestArgs dest args = true
      · simp only [hbad, ↓reduceIte, Prod.mk.injEq] at hEval
        exact absurd hEval.1.symm hresErr
      · have hf_eq := findCode_eq_of_wordStateRel hrel hg hbad hdomain
        rw [← hf_eq]
        cases hf : wordSemFindCode dest (wordSemAddRetLoc ret xs) s.code s.stackSize with
        | none =>
            simp only [hbad, hf, ↓reduceIte, Bool.false_eq_true] at hEval
            rcases Prod.mk.inj hEval with ⟨hresEq, -⟩
            exact absurd hresEq.symm hresErr
        | some triple =>
            obtain ⟨args1, prog, ss2⟩ := triple
            simp only [hbad, hf] at hEval ⊢
            cases ret with
            | none =>
                cases handler with
                | some _ =>
                    simp only [Bool.false_eq_true, ite_false] at hEval
                    rcases Prod.mk.inj hEval with ⟨hresEq, -⟩
                    exact absurd hresEq.symm hresErr
                | none =>
                    have hf' : wordSemFindCode dest xs s.code s.stackSize =
                        some (args1, prog, ss2) := by
                      simpa only [wordSemAddRetLoc] using hf
                    by_cases hz : s.clock = 0
                    · have hzT : removedState.clock = 0 := by
                        rw [wordStateRel_clock_eq hrel]
                        exact hz
                      rw [ite_eq_left hz] at hEval
                      rw [ite_eq_left hzT]
                      rcases Prod.mk.inj hEval with ⟨hresEq, hstateEq⟩
                      rw [← hresEq, ← hstateEq]
                      refine ⟨flushState true removedState, rfl, ?_,
                        by simp [destResultLoc]⟩
                      exact wordStateRel_flushState_true reachable s removedState hrel
                    · have hzT : removedState.clock ≠ 0 := by
                        intro h0
                        apply hz
                        rw [← wordStateRel_clock_eq hrel]
                        exact h0
                      rw [ite_eq_right hz] at hEval
                      rw [ite_eq_right hzT]
                      cases hevC : evaluate prog
                          (WordSemStateFiniteExact.callEnv args1 ss2
                            (WordSemStateFiniteExact.decClock s)) with
                      | mk res s2 =>
                          simp only [hevC] at hEval
                          by_cases hbfr : wordSemBadFunReturn res = true
                          · rw [ite_eq_left hbfr] at hEval
                            rcases Prod.mk.inj hEval with ⟨hresEq, -⟩
                            exact absurd hresEq.symm hresErr
                          · rw [ite_eq_right hbfr] at hEval
                            rcases Prod.mk.inj hEval with ⟨hresEq, hstateEq⟩
                            rw [show result = res from hresEq.symm] at hresErr ⊢
                            rw [← hstateEq]
                            have hresRes : res ≠ some .error := hresErr
                            have hniProg : noInstallSubprogsHOL prog = true :=
                              WordProps.noInstallFindCode s.code dest
                                xs s.stackSize args1 prog ss2 ⟨hcodeS, hf'⟩
                            have hdomainProg : sptDomainSet (findWordRef prog) ⊆
                                sptDomainSet reachable :=
                              findWordRef_subset_of_findCode (ret := none)
                                hclosed hrel hg hbad hf' hdomain
                            have hrelDec := wordStateRel_decClock reachable s removedState hrel
                            have hsubArgs := callEnv_args_subset (ret := none)
                              hrel hg hbad hf' hdomain
                            have hrelCall := wordStateRel_callEnv args1 ss2 hrelDec hsubArgs
                            have hcodeCallS : WordProps.noInstallCode
                                (WordSemStateFiniteExact.callEnv args1 ss2
                                  (WordSemStateFiniteExact.decClock s)).code := by
                              simpa only [WordSemStateFiniteExact.callEnv,
                                WordSemStateFiniteExact.decClock] using hcodeS
                            have hcodeCallT : WordProps.noInstallCode
                                (WordSemStateFiniteExact.callEnv args1 ss2
                                  (WordSemStateFiniteExact.decClock removedState)).code := by
                              simpa only [WordSemStateFiniteExact.callEnv,
                                WordSemStateFiniteExact.decClock] using hcodeT
                            have hclosedCallS : codeClosed reachable
                                (WordSemStateFiniteExact.callEnv args1 ss2
                                  (WordSemStateFiniteExact.decClock s)).code := by
                              simpa only [WordSemStateFiniteExact.callEnv,
                                WordSemStateFiniteExact.decClock] using hclosed
                            have hgcCallS : gcNoNewLocs
                                (WordSemStateFiniteExact.callEnv args1 ss2
                                  (WordSemStateFiniteExact.decClock s)).gcFun := by
                              simpa only [WordSemStateFiniteExact.callEnv,
                                WordSemStateFiniteExact.decClock] using hgc
                            have htailPost := ihTail xs args1 prog ss2 hg hbad hf' rfl rfl hz
                            obtain ⟨s2', hevT, hrelOut, hdestOut⟩ :=
                              htailPost res s2 reachable
                                (WordSemStateFiniteExact.callEnv args1 ss2
                                  (WordSemStateFiniteExact.decClock removedState))
                                ⟨hevC, hresRes, hrelCall, hgcCallS, hniProg,
                                  hcodeCallS, hcodeCallT, hdomainProg, hclosedCallS⟩
                            simp only [hevT]
                            rw [ite_eq_right hbfr]
                            refine ⟨s2', rfl, hrelOut, hdestOut⟩
            | some rt =>
                obtain ⟨n, names, retHandler, l1, l2⟩ := rt
                simp only [Bool.false_eq_true, ite_false] at hEval ⊢
                by_cases hnames : sptDomainEmpty names.1 ∨ ¬ n.Nodup
                · rw [ite_eq_left hnames] at hEval
                  rcases Prod.mk.inj hEval with ⟨hresEq, -⟩
                  exact absurd hresEq.symm hresErr
                · rw [ite_eq_right hnames] at hEval ⊢
                  have hlocEq := wordStateRel_locals_eq hrel
                  rw [hlocEq]
                  cases he : wordSemCutEnvs names s.locals with
                  | none =>
                      simp only [he] at hEval
                      rcases Prod.mk.inj hEval with ⟨hresEq, -⟩
                      exact absurd hresEq.symm hresErr
                  | some envs =>
                      simp only [he] at hEval ⊢
                      have henvEq := cutEnvs_eq_inter names s.locals envs he
                      subst envs
                      by_cases hz : s.clock = 0
                      · have hzT : removedState.clock = 0 := by
                          rw [wordStateRel_clock_eq hrel]
                          exact hz
                        rw [ite_eq_left hz] at hEval
                        rw [ite_eq_left hzT]
                        rcases Prod.mk.inj hEval with ⟨hresEq, hstateEq⟩
                        rw [← hresEq, ← hstateEq]
                        refine ⟨flushState true { removedState with
                          stack := []
                          stackMax := (WordSemStateFiniteExact.callEnv args1 ss2
                            (WordSemStateFiniteExact.pushEnv
                              (sptInter s.locals names.1, sptInter s.locals names.2)
                              handler removedState)).stackMax }, rfl, ?_,
                          by simp [destResultLoc]⟩
                        exact wordStateRel_timeoutState hrel args1 ss2
                          (sptInter s.locals names.1, sptInter s.locals names.2) handler
                      · have hzT : removedState.clock ≠ 0 := by
                          intro h0
                          apply hz
                          rw [← wordStateRel_clock_eq hrel]
                          exact h0
                        rw [ite_eq_right hz] at hEval
                        rw [ite_eq_right hzT]
                        have hrelPush := wordStateRel_pushEnv_inter names.1 names.2 handler hrel
                        have hsubArgs := callEnv_args_subset
                          (ret := some (n, names, retHandler, l1, l2))
                          hrel hg hbad hf hdomain
                        have hrelCallee := wordStateRel_callEnv args1 ss2 hrelPush hsubArgs
                        have hniProg : noInstallSubprogsHOL prog = true :=
                          WordProps.noInstallFindCode s.code dest
                            (wordSemAddRetLoc (some (n, names, retHandler, l1, l2)) xs)
                            s.stackSize args1 prog ss2 ⟨hcodeS, hf⟩
                        have hdomainProg : sptDomainSet (findWordRef prog) ⊆
                            sptDomainSet reachable :=
                          findWordRef_subset_of_findCode
                            (ret := some (n, names, retHandler, l1, l2))
                            hclosed hrel hg hbad hf hdomain
                        have hcodeCallS : WordProps.noInstallCode
                            (WordSemStateFiniteExact.callEnv args1 ss2
                              (WordSemStateFiniteExact.pushEnv
                                (sptInter s.locals names.1, sptInter s.locals names.2)
                                handler (WordSemStateFiniteExact.decClock s))).code := by
                          simpa only [WordSemStateFiniteExact.callEnv,
                            WordSemStateFiniteExact.decClock, pushEnv_code] using hcodeS
                        have hcodeCallT : WordProps.noInstallCode
                            (WordSemStateFiniteExact.callEnv args1 ss2
                              (WordSemStateFiniteExact.pushEnv
                                (sptInter s.locals names.1, sptInter s.locals names.2)
                                handler
                                (WordSemStateFiniteExact.decClock removedState))).code := by
                          simpa only [WordSemStateFiniteExact.callEnv,
                            WordSemStateFiniteExact.decClock, pushEnv_code] using hcodeT
                        have hclosedCallS : codeClosed reachable
                            (WordSemStateFiniteExact.callEnv args1 ss2
                              (WordSemStateFiniteExact.pushEnv
                                (sptInter s.locals names.1, sptInter s.locals names.2)
                                handler (WordSemStateFiniteExact.decClock s))).code := by
                          simpa only [WordSemStateFiniteExact.callEnv,
                            WordSemStateFiniteExact.decClock, pushEnv_code] using hclosed
                        have hgcCallS : gcNoNewLocs
                            (WordSemStateFiniteExact.callEnv args1 ss2
                              (WordSemStateFiniteExact.pushEnv
                                (sptInter s.locals names.1, sptInter s.locals names.2)
                                handler (WordSemStateFiniteExact.decClock s))).gcFun := by
                          simpa only [WordSemStateFiniteExact.callEnv,
                            WordSemStateFiniteExact.decClock, pushEnv_gcFun] using hgc
                        cases hevC : evaluate prog
                            (WordSemStateFiniteExact.callEnv args1 ss2
                              (WordSemStateFiniteExact.pushEnv
                                (sptInter s.locals names.1, sptInter s.locals names.2)
                                handler
                                (WordSemStateFiniteExact.decClock s))) with
                        | mk res s2 =>
                            simp only [hevC] at hEval
                            have hresRes : res ≠ some .error := by
                              intro hr
                              rw [hr] at hEval
                              simp at hEval
                              exact hresErr hEval.1.symm
                            have hgcS2 := gcNoNewLocs_of_eval prog
                              (WordSemStateFiniteExact.callEnv args1 ss2
                                (WordSemStateFiniteExact.pushEnv
                                  (sptInter s.locals names.1, sptInter s.locals names.2)
                                  handler
                                  (WordSemStateFiniteExact.decClock s)))
                              res s2 hevC hgcCallS
                            have hcodeS2 := noInstallCode_of_eval prog
                              (WordSemStateFiniteExact.callEnv args1 ss2
                                (WordSemStateFiniteExact.pushEnv
                                  (sptInter s.locals names.1, sptInter s.locals names.2)
                                  handler
                                  (WordSemStateFiniteExact.decClock s)))
                              res s2 hevC hniProg hcodeCallS
                            have hclosedS2 := codeClosed_of_eval reachable prog
                              (WordSemStateFiniteExact.callEnv args1 ss2
                                (WordSemStateFiniteExact.pushEnv
                                  (sptInter s.locals names.1, sptInter s.locals names.2)
                                  handler
                                  (WordSemStateFiniteExact.decClock s)))
                              res s2 hevC hniProg hcodeCallS hclosedCallS
                            have hcalleePost := ihCallee xs args1 prog ss2 n names
                              retHandler l1 l2
                              (sptInter s.locals names.1, sptInter s.locals names.2)
                              hg hbad hf rfl hnames he hz
                            obtain ⟨s2', hevT, hrelRes, hdestRes⟩ :=
                              hcalleePost res s2 reachable
                                (WordSemStateFiniteExact.callEnv args1 ss2
                                  (WordSemStateFiniteExact.pushEnv
                                    (sptInter s.locals names.1, sptInter s.locals names.2)
                                    handler
                                    (WordSemStateFiniteExact.decClock removedState)))
                                ⟨hevC, hresRes, hrelCallee, hgcCallS, hniProg,
                                  hcodeCallS, hcodeCallT, hdomainProg, hclosedCallS⟩
                            simp only [hevT]
                            cases res with
                            | none =>
                                dsimp only at hEval ⊢
                                simp only [Prod.mk.injEq] at hEval
                                exact absurd hEval.1.symm hresErr
                            | some r =>
                                cases r with
                                | «break» k =>
                                    dsimp only at hEval ⊢
                                    simp only [Prod.mk.injEq] at hEval
                                    exact absurd hEval.1.symm hresErr
                                | «continue» k =>
                                    dsimp only at hEval ⊢
                                    simp only [Prod.mk.injEq] at hEval
                                    exact absurd hEval.1.symm hresErr
                                | error =>
                                    exact (hresRes rfl).elim
                                | timeOut =>
                                    dsimp only at hEval ⊢
                                    rcases Prod.mk.inj hEval with ⟨hresEq, hstateEq⟩
                                    rw [show result = some .timeOut from hresEq.symm] at hresErr ⊢
                                    rw [← hstateEq]
                                    exact ⟨s2', rfl, hrelRes, hdestRes⟩
                                | notEnoughSpace =>
                                    dsimp only at hEval ⊢
                                    rcases Prod.mk.inj hEval with ⟨hresEq, hstateEq⟩
                                    rw [show result = some .notEnoughSpace from
                                      hresEq.symm] at hresErr ⊢
                                    rw [← hstateEq]
                                    exact ⟨s2', rfl, hrelRes, hdestRes⟩
                                | finalFfi e =>
                                    dsimp only at hEval ⊢
                                    rcases Prod.mk.inj hEval with ⟨hresEq, hstateEq⟩
                                    rw [show result = some (.finalFfi e) from
                                      hresEq.symm] at hresErr ⊢
                                    rw [← hstateEq]
                                    exact ⟨s2', rfl, hrelRes, hdestRes⟩
                                | result x ys =>
                                    dsimp only at hEval ⊢
                                    by_cases hlocbad :
                                        x ≠ .loc l1 l2 ∨ ys.length ≠ n.length
                                    · rw [ite_eq_left hlocbad] at hEval
                                      rcases Prod.mk.inj hEval with ⟨hresEq, -⟩
                                      exact absurd hresEq.symm hresErr
                                    · rw [ite_eq_right hlocbad] at hEval ⊢
                                      cases hp : popEnv s2 with
                                      | none =>
                                          simp only [hp] at hEval
                                          rcases Prod.mk.inj hEval with ⟨hresEq, -⟩
                                          exact absurd hresEq.symm hresErr
                                      | some popped =>
                                          simp only [hp] at hEval
                                          obtain ⟨poppedT, hpT, hrelPop⟩ :=
                                            wordStateRel_popEnv reachable s2 s2' popped
                                              hrelRes hp
                                          simp only [hpT]
                                          by_cases hdomEq : sptDomainEqUnion popped.locals
                                              (sptInter s.locals names.1)
                                              (sptInter s.locals names.2)
                                          · rw [ite_eq_left hdomEq] at hEval
                                            have hdomEqT : sptDomainEqUnion poppedT.locals
                                                (sptInter s.locals names.1)
                                                (sptInter s.locals names.2) := by
                                              rw [wordStateRel_locals_eq hrelPop]
                                              exact hdomEq
                                            rw [ite_eq_left hdomEqT]
                                            have hlen : n.length = ys.length := by
                                              by_contra h
                                              exact hlocbad
                                                (Or.inr (fun h2 => h h2.symm))
                                            have hsubsetYs : {location | ∃ value ∈ ys,
                                                location ∈ (match destWordLoc value with
                                                  | none => (∅ : Set Nat)
                                                  | some n => ({n} : Set Nat))} ⊆
                                                sptDomainSet reachable := by
                                              rintro location ⟨value, hvalue, hloc⟩
                                              have hmem : location ∈
                                                  (destResultLoc (some (.result x ys)) :
                                                    Set Nat) := by
                                                simp only [destResultLoc]
                                                cases hd : destWordLoc value with
                                                | none => simp [hd] at hloc
                                                | some n =>
                                                    simp only [hd, Set.mem_singleton_iff] at hloc
                                                    obtain rfl : location = n := hloc
                                                    exact ⟨value, hvalue, hd⟩
                                              exact hdestRes hmem
                                            have hrelSetVars := wordStateRel_setVars
                                              reachable popped poppedT ys n
                                              ⟨hrelPop, hsubsetYs, hlen⟩
                                            have hgcPopped : gcNoNewLocs popped.gcFun := by
                                              rw [← popEnv_gcFun_eq s2 popped hp]
                                              exact hgcS2
                                            have hgcRetS : gcNoNewLocs
                                                (setVars n ys popped).gcFun := by
                                              simpa only [setVars] using hgcPopped
                                            have hniRet : noInstallSubprogsHOL retHandler = true :=
                                              noInstall_retHandler_of_call hni
                                            have hcodePopped : WordProps.noInstallCode
                                                popped.code := by
                                              rw [← popEnv_code_eq s2 popped hp]
                                              exact hcodeS2
                                            have hcodeRetS : WordProps.noInstallCode
                                                (setVars n ys popped).code := by
                                              simpa only [setVars] using hcodePopped
                                            have hcodePoppedT : WordProps.noInstallCode
                                                poppedT.code := by
                                              have hcodeS2' := noInstallCode_of_eval prog
                                                (WordSemStateFiniteExact.callEnv args1 ss2
                                                  (WordSemStateFiniteExact.pushEnv
                                                    (sptInter s.locals names.1,
                                                      sptInter s.locals names.2)
                                                    handler
                                                    (WordSemStateFiniteExact.decClock
                                                      removedState)))
                                                (some (.result x ys)) s2' hevT hniProg
                                                hcodeCallT
                                              rw [← popEnv_code_eq s2' poppedT hpT]
                                              exact hcodeS2'
                                            have hcodeRetT : WordProps.noInstallCode
                                                (setVars n ys poppedT).code := by
                                              simpa only [setVars] using hcodePoppedT
                                            have hclosedPopped : codeClosed reachable
                                                popped.code := by
                                              rw [popEnv_code_eq s2 popped hp] at hclosedS2
                                              exact hclosedS2
                                            have hclosedRetS : codeClosed reachable
                                                (setVars n ys popped).code := by
                                              simpa only [setVars] using hclosedPopped
                                            have hdomainRet : sptDomainSet (findWordRef
                                                retHandler) ⊆ sptDomainSet reachable :=
                                              retHandler_domain_subset hdomain
                                            have hreturnPost := ihReturn xs args1 prog ss2 n
                                              names retHandler l1 l2
                                              (sptInter s.locals names.1,
                                                sptInter s.locals names.2)
                                              s2 x ys popped hg hbad hf rfl hnames he hz
                                              hevC hlocbad hp hdomEq
                                            obtain ⟨sFinal, hevFinalT, hrelFinal, hdestFinal⟩ :=
                                              hreturnPost result newState reachable
                                                (setVars n ys poppedT)
                                                ⟨hEval, hresErr, hrelSetVars, hgcRetS,
                                                  hniRet, hcodeRetS, hcodeRetT,
                                                  hdomainRet, hclosedRetS⟩
                                            exact ⟨sFinal, hevFinalT, hrelFinal, hdestFinal⟩
                                          · rw [ite_eq_right hdomEq] at hEval
                                            rcases Prod.mk.inj hEval with ⟨hresEq, -⟩
                                            exact absurd hresEq.symm hresErr
                                | exception x' y =>
                                    dsimp only at hEval ⊢
                                    cases handler with
                                    | none =>
                                        dsimp only at hEval ⊢
                                        rcases Prod.mk.inj hEval with ⟨hresEq, hstateEq⟩
                                        rw [show result = some (.exception x' y) from
                                          hresEq.symm] at hresErr ⊢
                                        rw [← hstateEq]
                                        exact ⟨s2', rfl, hrelRes, hdestRes⟩
                                    | some hEnt =>
                                        obtain ⟨n', hprog, l1', l2'⟩ := hEnt
                                        dsimp only at hEval ⊢
                                        by_cases hloc : x' = .loc l1' l2'
                                        · have hnot : ¬ (x' ≠ .loc l1' l2') :=
                                            fun h => h hloc
                                          rw [ite_eq_right hnot] at hEval ⊢
                                          by_cases hdomEq : sptDomainEqUnion s2.locals
                                              (sptInter s.locals names.1)
                                              (sptInter s.locals names.2)
                                          · rw [ite_eq_left hdomEq] at hEval
                                            have hdomEqT : sptDomainEqUnion s2'.locals
                                                (sptInter s.locals names.1)
                                                (sptInter s.locals names.2) := by
                                              rw [wordStateRel_locals_eq hrelRes]
                                              exact hdomEq
                                            rw [ite_eq_left hdomEqT]
                                            have hsubY :=
                                              destWordLoc_subset_of_exception_dest
                                                (x' := x') hdestRes
                                            have hrelSetVar := wordStateRel_setVar
                                              reachable s2 s2' y n'
                                              ⟨hrelRes, hsubY⟩
                                            have hgcExcS : gcNoNewLocs
                                                (setVar n' y s2).gcFun := by
                                              simpa only [setVar] using hgcS2
                                            have hniExc : noInstallSubprogsHOL hprog = true :=
                                              noInstall_handler_of_call hni
                                            have hcodeExcS : WordProps.noInstallCode
                                                (setVar n' y s2).code := by
                                              simpa only [setVar] using hcodeS2
                                            have hcodeS2' := noInstallCode_of_eval prog
                                              (WordSemStateFiniteExact.callEnv args1 ss2
                                                (WordSemStateFiniteExact.pushEnv
                                                  (sptInter s.locals names.1,
                                                    sptInter s.locals names.2)
                                                  (some (n', hprog, l1', l2'))
                                                  (WordSemStateFiniteExact.decClock
                                                    removedState)))
                                              (some (.exception x' y)) s2' hevT hniProg
                                              hcodeCallT
                                            have hcodeExcT : WordProps.noInstallCode
                                                (setVar n' y s2').code := by
                                              simpa only [setVar] using hcodeS2'
                                            have hdomainExc : sptDomainSet (findWordRef
                                                hprog) ⊆ sptDomainSet reachable :=
                                              handler_domain_subset hdomain
                                            have hclosedExcS : codeClosed reachable
                                                (setVar n' y s2).code := by
                                              simpa only [setVar] using hclosedS2
                                            have hexPost := ihException xs args1 prog ss2 n
                                              names retHandler l1 l2
                                              (sptInter s.locals names.1,
                                                sptInter s.locals names.2)
                                              s2 x' y n' hprog l1' l2' hg hbad hf rfl hnames
                                              he hz hevC rfl hloc hdomEq
                                            obtain ⟨sFinal, hevFinalT, hrelFinal, hdestFinal⟩ :=
                                              hexPost result newState reachable
                                                (setVar n' y s2')
                                                ⟨hEval, hresErr, hrelSetVar, hgcExcS,
                                                  hniExc, hcodeExcS, hcodeExcT,
                                                  hdomainExc, hclosedExcS⟩
                                            exact ⟨sFinal, hevFinalT, hrelFinal, hdestFinal⟩
                                          · rw [ite_eq_right hdomEq] at hEval
                                            rcases Prod.mk.inj hEval with ⟨hresEq, -⟩
                                            exact absurd hresEq.symm hresErr
                                        · have hne : x' ≠ .loc l1' l2' := hloc
                                          rw [ite_eq_left hne] at hEval
                                          rcases Prod.mk.inj hEval with ⟨hresEq, -⟩
                                          exact absurd hresEq.symm hresErr

end Flapjack.Compiler.Backend.WordElim
