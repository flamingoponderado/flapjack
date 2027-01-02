module

public import Flapjack.Compiler.Backend.WordBignum.Proofs.CompileCorrectness
public import Flapjack.Compiler.Backend.WordBignum.Proofs.CompileCorrectness.Loop
public import Flapjack.Compiler.Backend.WordBignum.Proofs.EvaluateRegs
public import Flapjack.Compiler.Backend.Semantics.WordSem.EnvListSupport
public import Flapjack.Pancake.Semantics.LoopProps.EvalExact

@[expose] public section

/-! The `Rec` case of the `compile_thm` proof
(`word_bignumProofScript.sml`), split out of `CompileCorrectness.lean`. -/

namespace Flapjack.Compiler.Backend.WordBignum

open Flapjack
open Flapjack.Misc
open Flapjack.SetSep

private theorem sptInter_ls_eq {α β : Type} (t : Spt α) (u : β) (v : α)
    (h : sptLookup 0 t = some v) :
    sptInter t (.ls u) = sptInsert 0 v (.ln : Spt α) := by
  have hwf1 : sptWf (sptInter t (.ls u)) = true := sptWfInter t (.ls u)
  have hwf2 : sptWf (sptInsert 0 v (.ln : Spt α)) = true :=
    sptWfInsert 0 v .ln rfl
  apply (sptEqThm _ _ ⟨hwf1, hwf2⟩).mpr
  intro n
  rw [sptLookup_sptInterCases]
  by_cases hn : n = 0
  · subst hn
    simp [h, sptLookup]
  · have hls : sptLookup n (.ls u : Spt β) = none := by simp [sptLookup, hn]
    rw [hls, sptLookup_sptInsert]
    simp [hn]

private theorem sptMem_sptListInsert (key : Nat) (keys : List Nat)
    (tree : NumSet) :
    sptMem key (sptListInsert keys tree) ↔ key ∈ keys ∨ sptMem key tree := by
  induction keys generalizing tree with
  | nil => simp [sptListInsert]
  | cons head tail ih =>
      simp only [sptListInsert, List.mem_cons, ih, sptMem_sptInsert]
      tauto

private theorem sptLookup_sptListInsert_mem (keys : List Nat) (tree : NumSet)
    (key : Nat) (hk : key ∈ keys) :
    ∃ v, sptLookup key (sptListInsert keys tree) = some v := by
  have hmem : sptMem key (sptListInsert keys tree) :=
    (sptMem_sptListInsert key keys tree).mpr (Or.inl hk)
  exact (sptMem_iff_lookup key _).mp hmem

private theorem forall2_lookup_sptInsert_ne {width : Nat} [NeZero width]
    (saveRegs : List Nat) :
    ∀ (vals : List (BitVec width)) (t : Spt (WordLocW width)) (m : Nat)
      (u : WordLocW width),
      (∀ n ∈ saveRegs, n + 2 ≠ m) →
      List.Forall₂ (fun n v => sptLookup (n + 2) t = some (.word v)) saveRegs vals →
      List.Forall₂ (fun n v => sptLookup (n + 2) (sptInsert m u t) = some (.word v))
        saveRegs vals := by
  induction saveRegs with
  | nil =>
      intro vals t m u hne hrel
      cases hrel
      exact .nil
  | cons n ns ih =>
      intro vals t m u hne hrel
      cases vals with
      | nil => cases hrel
      | cons v vs =>
          cases hrel with
          | cons hhead htail =>
              refine .cons ?_ ?_
              · rw [sptLookup_sptInsert]
                rw [ite_eq_right (hne n List.mem_cons_self)]
                exact hhead
              · exact ih vs t m u
                  (fun k hk => hne k (List.mem_cons_of_mem n hk)) htail

private theorem forall2_lookup_sptAlistInsert_shift {width : Nat} [NeZero width]
    (saveRegs : List Nat) :
    ∀ (vals : List (BitVec width)) (t : Spt (WordLocW width)),
      saveRegs.Nodup → saveRegs.length = vals.length →
      List.Forall₂ (fun n v =>
        sptLookup (n + 2)
          (LoopSemStateFiniteExact.sptAlistInsert (saveRegs.map (· + 2))
            (vals.map (fun w => (.word w : WordLocW width))) t) = some (.word v))
        saveRegs vals := by
  induction saveRegs with
  | nil =>
      intro vals t hnodup hlen
      cases vals with
      | nil => exact .nil
      | cons _ _ => simp at hlen
  | cons n ns ih =>
      intro vals t hnodup hlen
      cases vals with
      | nil => simp at hlen
      | cons v vs =>
          have hparts := List.nodup_cons.mp hnodup
          have hlen' : ns.length = vs.length := by simpa using hlen
          simp only [List.map_cons, LoopSemStateFiniteExact.sptAlistInsert]
          refine .cons ?_ ?_
          · rw [sptLookup_sptInsert]
            simp
          · have htail := ih vs t hparts.2 hlen'
            refine forall2_lookup_sptInsert_ne ns vs
              (LoopSemStateFiniteExact.sptAlistInsert (ns.map (· + 2))
                (vs.map (fun w => (.word w : WordLocW width))) t)
              (n + 2) (.word v) ?_ htail
            intro k hk
            have hne : k ≠ n := by
              intro h
              exact hparts.1 (h ▸ hk)
            omega

private theorem forall2_lookup_sptInter {width : Nat} [NeZero width]
    (saveRegs : List Nat) :
    ∀ (vals : List (BitVec width)) (locals : Spt (WordLocW width)) (names : NumSet),
      List.Forall₂ (fun n v => sptLookup (n + 2) locals = some (.word v)) saveRegs vals →
      (∀ n ∈ saveRegs, sptLookup (n + 2) names = some ()) →
      List.Forall₂ (fun n v =>
        sptLookup (n + 2) (sptInter locals names) = some (.word v)) saveRegs vals := by
  induction saveRegs with
  | nil =>
      intro vals locals names hvals _
      cases hvals
      exact .nil
  | cons n ns ih =>
      intro vals locals names hvals hnames
      cases vals with
      | nil => cases hvals
      | cons v vs =>
          cases hvals with
          | cons hhead htail =>
              refine .cons ?_ ?_
              · rw [sptLookup_sptInterCases locals names (n + 2), hhead,
                  hnames n List.mem_cons_self]
              · exact ih vs locals names htail
                  (fun k hk => hnames k (List.mem_cons_of_mem n hk))

private theorem forall2_lookup_final {width : Nat} [NeZero width]
    (saveRegs : List Nat) :
    ∀ (vals : List (BitVec width)) (locals : Spt (WordLocW width)) (names : NumSet)
      (entries : List (Nat × WordLocW width)) (envs1 : Spt (WordLocW width))
      (retLoc : WordLocW width),
      List.Forall₂ (fun n v => sptLookup (n + 2) locals = some (.word v)) saveRegs vals →
      (∀ n ∈ saveRegs, sptLookup (n + 2) names = some ()) →
      (∀ k, sptAListLookup k entries = sptLookup k (sptInter locals names)) →
      List.Forall₂ (fun n v =>
        sptLookup (n + 2)
          (LoopSemStateFiniteExact.sptAlistInsert [1] [retLoc]
            (sptUnion (sptFromAList entries)
              (sptFromAList (sptToAList envs1)))) = some (.word v))
        saveRegs vals := by
  induction saveRegs with
  | nil =>
      intro vals locals names entries envs1 retLoc hvals _ _
      cases hvals
      exact .nil
  | cons n ns ih =>
      intro vals locals names entries envs1 retLoc hvals hnames henv
      cases vals with
      | nil => cases hvals
      | cons v vs =>
          cases hvals with
          | cons hhead htail =>
              refine .cons ?_ ?_
              · have hlookNames := hnames n List.mem_cons_self
                have hlookInter :
                    sptLookup (n + 2) (sptInter locals names) = some (.word v) := by
                  rw [sptLookup_sptInterCases locals names (n + 2), hhead, hlookNames]
                have hlookEnt : sptAListLookup (n + 2) entries = some (.word v) := by
                  rw [henv, hlookInter]
                have hlookFrom : sptLookup (n + 2) (sptFromAList entries) =
                    some (.word v) := by
                  rw [sptLookup_sptFromAList, hlookEnt]
                have hnot1 : (n + 2) ∉ ([1] : List Nat) := by simp
                rw [LoopSemStateFiniteExact.sptLookup_sptAlistInsert_not_mem
                  (n + 2) [1] [retLoc] _ hnot1]
                rw [sptLookup_sptUnion, hlookFrom]
              · exact ih vs locals names entries envs1 retLoc htail
                  (fun k hk => hnames k (List.mem_cons_of_mem n hk)) henv

private theorem listStore_lookup_temp_not_mem {width : Nat} [NeZero width]
    (saveRegs : List Nat) :
    ∀ (vals : List (WordLocW width))
      (st : HolFiniteMapExact WordStoreHOL (WordLocW width)),
      (∀ n ∈ saveRegs, n < 25) → ∀ (a : Nat), a < 25 → a ∉ saveRegs →
        (listStore saveRegs vals st).lookup (.temp (BitVec.ofNat 5 a)) =
          st.lookup (.temp (BitVec.ofNat 5 a)) := by
  induction saveRegs with
  | nil =>
      intro vals st hbound a ha hnot
      rfl
  | cons head tail ih =>
      intro vals st hbound a ha hnot
      have hheadlt : head < 25 := hbound head List.mem_cons_self
      have htailbound : ∀ n ∈ tail, n < 25 :=
        fun n hn => hbound n (List.mem_cons_of_mem head hn)
      have hnotHead : a ≠ head := fun h =>
        hnot (h ▸ List.mem_cons_self)
      have hnotTail : a ∉ tail := fun h => hnot (List.mem_cons_of_mem head h)
      have htempne : (.temp (BitVec.ofNat 5 a) : WordStoreHOL) ≠
          .temp (BitVec.ofNat 5 head) := by
        intro heq
        exact hnotHead ((temp_eq_iff (a := a) (b := head) (by omega) (by omega)).mp heq)
      simp only [listStore, listStoreLookupUpdateEq, FUPDATE_HOL]
      rw [ite_eq_right htempne]
      exact ih vals.tail st htailbound a ha hnotTail

private theorem listStore_lookup_word {width : Nat} [NeZero width]
    (source : HolFiniteMapExact Nat (BitVec width))
    (saveRegs : List Nat) :
    ∀ (vals : List (BitVec width))
      (st : HolFiniteMapExact WordStoreHOL (WordLocW width)),
      saveRegs.Nodup → (∀ n ∈ saveRegs, n < 25) →
      List.Forall₂ (fun n v => source.lookup n = some v) saveRegs vals →
      ∀ (n : Nat) (v : BitVec width), n ∈ saveRegs →
        source.lookup n = some v →
        (listStore saveRegs (vals.map (fun w => (.word w : WordLocW width))) st).lookup
          (.temp (BitVec.ofNat 5 n)) = some (.word v) := by
  induction saveRegs with
  | nil =>
      intro vals st hnodup hbound hvals n v hmem hlook
      simp at hmem
  | cons head tail ih =>
      intro vals st hnodup hbound hvals n v hmem hlook
      have hparts := List.nodup_cons.mp hnodup
      have hboundHead : head < 25 := hbound head List.mem_cons_self
      have hboundTail : ∀ k ∈ tail, k < 25 :=
        fun k hk => hbound k (List.mem_cons_of_mem head hk)
      cases vals with
      | nil => cases hvals
      | cons val vs =>
          cases hvals with
          | cons hhead htail =>
              simp only [List.map_cons, listStore, listStoreLookupUpdateEq, FUPDATE_HOL]
              rcases List.mem_cons.mp hmem with heq | hmemTail
              · subst n
                have hvalEq : val = v :=
                  Option.some.inj (hhead.symm.trans hlook)
                subst v
                simp [holHd]
              · have hne : head ≠ n := by
                  intro h
                  rw [← h] at hmemTail
                  exact hparts.1 hmemTail
                have hnlt : n < 25 := hboundTail n hmemTail
                have htempne : (.temp (BitVec.ofNat 5 n) : WordStoreHOL) ≠
                    .temp (BitVec.ofNat 5 head) := by
                  intro heq
                  exact hne ((temp_eq_iff (a := n) (b := head) (by omega)
                    (by omega)).mp heq).symm
                rw [ite_eq_right htempne]
                exact ih vs st hparts.2 hboundTail htail n v hmemTail hlook

private theorem domainEqUnion_union_fromAList {α : Type}
    (entries : List (Nat × α)) (tree1 env2 : Spt α)
    (henv : ∀ k, sptAListLookup k entries = sptLookup k env2) :
    sptDomainEqUnion
      (sptUnion (sptFromAList entries) (sptFromAList (sptToAList tree1)))
      tree1 env2 := by
  intro k
  rw [sptMem_iff_lookup, sptMem_iff_lookup, sptMem_iff_lookup]
  rw [sptLookup_sptUnion]
  have hent : sptLookup k (sptFromAList entries) = sptLookup k env2 := by
    rw [sptLookup_sptFromAList, henv]
  have htree : sptLookup k (sptFromAList (sptToAList tree1)) = sptLookup k tree1 :=
    sptLookup_sptFromAList_sptToAList k tree1
  cases h2 : sptLookup k env2 with
  | some v =>
      rw [hent, h2]
      simp
  | none =>
      rw [hent, h2, htree]
      simp

private theorem copyVars_lookup_not_mem {width : Nat} [NeZero width]
    (saveRegs : List Nat) (source : HolFiniteMapExact Nat (BitVec width))
    (s2 s3 : MiniState width) (hcopy : copyVars saveRegs source s2 = some s3) :
    ∀ a, a ∉ saveRegs → s3.regs.lookup a = s2.regs.lookup a := by
  induction saveRegs generalizing s2 s3 with
  | nil =>
      intro a _
      simp only [copyVars, Option.some.injEq] at hcopy
      subst hcopy
      rfl
  | cons n ns ih =>
      intro a hnot
      simp only [copyVars] at hcopy
      cases hsource : source.lookup n with
      | none => simp [hsource] at hcopy
      | some x =>
          simp only [hsource] at hcopy
          have hnotN : a ≠ n := fun h => hnot (h ▸ List.mem_cons_self)
          have hnotNs : a ∉ ns := fun h => hnot (List.mem_cons_of_mem n h)
          have hprev := ih (regWrite n (some x) s2) s3 hcopy a hnotNs
          have hreg : (regWrite n (some x) s2).regs.lookup a = s2.regs.lookup a := by
            simp only [regWrite, HolFiniteMapExact.updateEq, FUPDATE_HOL]
            simp [hnotN]
          exact hprev.trans hreg

private theorem copyVars_lookup_mem {width : Nat} [NeZero width]
    (source : HolFiniteMapExact Nat (BitVec width))
    (saveRegs : List Nat) (s2 s3 : MiniState width)
    (hcopy : copyVars saveRegs source s2 = some s3) (hnodup : saveRegs.Nodup) :
    ∀ a, a ∈ saveRegs → s3.regs.lookup a = source.lookup a := by
  induction saveRegs generalizing s2 s3 with
  | nil =>
      intro a hmem
      simp at hmem
  | cons n ns ih =>
      intro a hmem
      simp only [copyVars] at hcopy
      cases hsource : source.lookup n with
      | none => simp [hsource] at hcopy
      | some x =>
          simp only [hsource] at hcopy
          have hparts := List.nodup_cons.mp hnodup
          rcases List.mem_cons.mp hmem with heq | hmemNs
          · subst a
            have hprev := copyVars_lookup_not_mem ns source
                (regWrite n (some x) s2) s3 hcopy n hparts.1
            have hreg : (regWrite n (some x) s2).regs.lookup n = some x := by
              simp only [regWrite, HolFiniteMapExact.updateEq, FUPDATE_HOL]
              simp
            rw [hprev, hreg, hsource]
          · exact ih (regWrite n (some x) s2) s3 hcopy hparts.2 a hmemNs

private theorem stateRel_after_callEnv {width : Nat} [NeZero width] {β C F : Type}
    (s : MiniState width) (t : WordSemStateFiniteExact width C F)
    (cs : β × List (CodeEntry width))
    (t0 : WordSemStateFiniteExact width C F)
    (frame : ((BitVec width × WordLocW width) → Prop) → Prop)
    (args : List (WordLocW width)) (ss : Option Nat)
    (envs : Spt (WordLocW width) × Spt (WordLocW width))
    (hrel : stateRel s t cs t0 frame) :
    stateRel (decClock s)
      (WordSemStateFiniteExact.callEnv args ss
        (WordSemStateFiniteExact.pushEnv envs none
          (WordSemStateFiniteExact.decClock t)))
      cs t0 frame := by
  unfold stateRel at hrel ⊢
  obtain ⟨hc, hrest⟩ := hrel
  refine ⟨?_, ?_⟩
  · simp only [decClock, WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.pushEnv, WordSemStateFiniteExact.decClock]
    omega
  · simpa only [decClock, WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.pushEnv, WordSemStateFiniteExact.decClock] using hrest

theorem compilePost_recurse {width : Nat} [NeZero width] {β C F : Type}
    (s1 s2 s3 : MiniState width) (saveRegs vs : List Nat)
    (body : Mini (BitVec width)) (hclock : s1.clock ≠ 0)
    (hcopy : copyVars saveRegs s1.regs s2 = some s3)
    (ih : CompilePost (width := width) (β := β) (C := C) (F := F)
      (some body) (deleteVars vs (decClock s1)) (.loopBody body) (.inr s2)) :
    CompilePost (width := width) (β := β) (C := C) (F := F)
      (some body) s1 (.recurse saveRegs vs) (.inr s3) := by
  intro n l i cs p1c l1c i1c cs1c cs2 t1 retVal p9 t0 frame hpre
  rcases hpre with ⟨hcomp, hrel, hpos, hsyn, hsub, hrec, hloop, hget, hgood⟩
  have hsyn' := hsyn
  simp only [syntaxOk, syntaxOkAux] at hsyn'
  obtain ⟨hbound, hnodup⟩ := hsyn'
  rw [compile_recurse] at hcomp
  simp only [Prod.mk.injEq] at hcomp
  rcases hcomp with ⟨hp1, hl1, hi1, hcs1⟩
  subst p1c
  subst l1c
  subst i1c
  subst cs1c
  let namesTree : NumSet := sptListInsert (saveRegs.map (· + 2)) (.ln : NumSet)
  let retT : Option (List Nat × WordLangCutsetsHOL ×
      WordLangProgHOL (BitVec width) × Nat × Nat) :=
    some ([1], ((.ls (), namesTree) : WordLangCutsetsHOL),
      WordBignum.saveRegs saveRegs, n, l)
  let callprog : WordLangProgHOL (BitVec width) :=
    .call retT (some n) ([] : List Nat) none
  obtain ⟨l0, i0, cs0, pb, l1b, i1b, cs1b, hcompileBody, hi0, hsynBody,
      hsubBody, hlookBody⟩ := hrec body rfl
  obtain ⟨valsBits, hvalsBits⟩ := copyVars_IMP s1 saveRegs s2 s3 hcopy
  let tLLocals := listUpdateSpt (saveRegs.map (· + 2))
    (valsBits.map (fun w => (.word w : WordLocW width))) t1.locals
  let tL : WordSemStateFiniteExact width C F := { t1 with locals := tLLocals }
  have hloadEval : WordSemStateFiniteExact.evaluate
      (loadRegs saveRegs callprog) t1 = WordSemStateFiniteExact.evaluate callprog tL :=
    evaluate_loadRegs saveRegs valsBits t1 s1 cs2 t0 frame callprog
      ⟨hrel, hbound, hnodup, hvalsBits⟩
  have hrelL : stateRel s1 tL cs2 t0 frame := by
    simpa [stateRel, tL] using hrel
  have hclockL : tL.clock ≠ 0 := by
    intro hz
    exact hclock (hrelL.1.trans hz)
  let envs1 : Spt (WordLocW width) :=
    sptInsert 0 retVal (.ln : Spt (WordLocW width))
  let envs2 : Spt (WordLocW width) := sptInter tL.locals namesTree
  let envsT : Spt (WordLocW width) × Spt (WordLocW width) := (envs1, envs2)
  have hlook0tL : sptLookup 0 tL.locals = some retVal := by
    have h01 : sptLookup 0 t1.locals = some retVal := by
      simpa [WordSemStateFiniteExact.getVar] using hget
    simpa [tL, tLLocals, lookupListUpdateAdd2] using h01
  have hsubset1 : LoopSemStateFiniteExact.sptSubsetLive
      ((.ls () : NumSet)) tL.locals := by
    intro key hmem
    have hk : key = 0 := (sptMem_ls key ()).mp hmem
    rw [hk, sptMem_iff_lookup]
    exact ⟨retVal, hlook0tL⟩
  have hsubset2 : LoopSemStateFiniteExact.sptSubsetLive namesTree tL.locals := by
    intro key hmem
    have hcases := (sptMem_sptListInsert key (saveRegs.map (· + 2))
      (.ln : NumSet)).mp hmem
    rcases hcases with hmemKeys | hmemLn
    · rw [List.mem_map] at hmemKeys
      obtain ⟨m, hm, rfl⟩ := hmemKeys
      have hmemUpdate : sptMem (m + 2)
          (listUpdateSpt (saveRegs.map (· + 2))
            (valsBits.map (fun w => (.word w : WordLocW width))) t1.locals) :=
        (domainListUpdate (saveRegs.map (· + 2))
          (valsBits.map (fun w => (.word w : WordLocW width))) (m + 2) t1.locals).mpr
          (Or.inl (List.mem_map.mpr ⟨m, hm, rfl⟩))
      simpa [tL, tLLocals] using hmemUpdate
    · exact (sptMem_ln key hmemLn).elim
  have hcut : wordSemCutEnvs ((.ls (), namesTree) : WordLangCutsetsHOL) tL.locals =
      some envsT := by
    have hinter1 : sptInter tL.locals (.ls () : NumSet) = envs1 := by
      simpa [envs1] using sptInter_ls_eq tL.locals () retVal hlook0tL
    have hcut1 : wordSemCutNames ((.ls () : NumSet)) tL.locals = some envs1 := by
      unfold wordSemCutNames
      rw [ite_eq_left hsubset1]
      rw [hinter1]
    have hcut2 : wordSemCutNames namesTree tL.locals = some envs2 := by
      unfold wordSemCutNames
      rw [ite_eq_left hsubset2]
    unfold wordSemCutEnvs
    rw [hcut1, hcut2]
  have hgetvars : WordSemStateFiniteExact.getVars ([] : List Nat) tL = some [] := rfl
  have hbad : wordSemBadDestArgs (some n) ([] : List Nat) = false := by
    simp [wordSemBadDestArgs]
  have hcodeL : tL.code = t1.code := by
    simp [tL]
  have hfind : wordSemFindCode (some n)
      (wordSemAddRetLoc (ReturnValue := List Nat) (ReturnNames := WordLangCutsetsHOL)
        (ReturnHandler := WordLangProgHOL (BitVec width)) retT
        ([] : List (WordLocW width)))
      tL.code tL.stackSize =
      some ([.loc n l], .seq pb (.return 0 [0]), sptLookup n tL.stackSize) := by
    simp [retT, wordSemAddRetLoc, wordSemFindCode, hcodeL, hlookBody]
  have hguard : ¬ (sptDomainEmpty ((.ls () : NumSet)) ∨
      ¬ ([1] : List Nat).Nodup) := by
    intro h
    rcases h with h | h
    · exact h 0 ((sptMem_ls 0 ()).mpr rfl)
    · exact h (by simp)
  let tCallee : WordSemStateFiniteExact width C F :=
    WordSemStateFiniteExact.callEnv [.loc n l] (sptLookup n tL.stackSize)
      (WordSemStateFiniteExact.pushEnv envsT none (WordSemStateFiniteExact.decClock tL))
  have hrelDecCall : stateRel (decClock s1) tCallee cs2 t0 frame :=
    stateRel_after_callEnv s1 tL cs2 t0 frame [.loc n l]
      (sptLookup n tL.stackSize) envsT hrelL
  have hrelIhState : stateRel (deleteVars vs (decClock s1)) tCallee cs2 t0 frame :=
    stateRel_delete_vars vs (decClock s1) tCallee cs2 t0 frame hrelDecCall
  have hcodeCallee : tCallee.code = t1.code := by
    simp [tCallee, tL, WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.pushEnv, WordSemStateFiniteExact.decClock]
  have hgetCallee : WordSemStateFiniteExact.getVar 0 tCallee = some (.loc n l) := by
    simp only [WordSemStateFiniteExact.getVar, tCallee,
      WordSemStateFiniteExact.callEnv]
    rw [sptLookupFromList2]
    simp [sptFromList, sptLookup]
  have hrecCallee : ∀ body0 : Mini (BitVec width), some body = some body0 →
      ∃ (l' i' : Nat) (cs' : CodeAcc width)
        (p1' : WordLangProgHOL (BitVec width)) (l1' i1' : Nat)
        (cs1' : CodeAcc width),
        compile n l' i' cs' body0 = (p1', l1', i1', cs1') ∧
          0 < i' ∧ syntaxOkAux body0 ∧ codeSubset cs1' cs2 ∧
          sptLookup n tCallee.code = some (1, .seq p1' (.return 0 [0])) := by
    intro body0 hb
    cases hb
    refine ⟨l0, i0, cs0, pb, l1b, i1b, cs1b, hcompileBody, hi0, hsynBody,
      hsubBody, ?_⟩
    rw [hcodeCallee]
    exact hlookBody
  have hloopCallee : ∀ body0 : Mini (BitVec width),
      Mini.loopBody body = Mini.loopBody body0 →
      (.return 0 [0] : WordLangProgHOL (BitVec width)) = .return 0 [0] ∧
        sptLookup n tCallee.code = some (1, .seq pb (.return 0 [0])) := by
    intro body0 heq
    cases heq
    refine ⟨rfl, ?_⟩
    rw [hcodeCallee]
    exact hlookBody
  have hpin : compile n l0 i0 cs0 (.loopBody body) = (pb, l1b, i1b, cs1b) ∧
      stateRel (deleteVars vs (decClock s1)) tCallee cs2 t0 frame ∧ 0 < i0 ∧
      syntaxOk (.loopBody body) ∧ codeSubset cs1b cs2 ∧
      (∀ body0 : Mini (BitVec width), some body = some body0 →
        ∃ (l' i' : Nat) (cs' : CodeAcc width)
          (p1' : WordLangProgHOL (BitVec width)) (l1' i1' : Nat)
          (cs1' : CodeAcc width),
          compile n l' i' cs' body0 = (p1', l1', i1', cs1') ∧
            0 < i' ∧ syntaxOkAux body0 ∧ codeSubset cs1' cs2 ∧
            sptLookup n tCallee.code = some (1, .seq p1' (.return 0 [0]))) ∧
      (∀ body0 : Mini (BitVec width),
        Mini.loopBody body = Mini.loopBody body0 →
        (.return 0 [0] : WordLangProgHOL (BitVec width)) = .return 0 [0] ∧
          sptLookup n tCallee.code = some (1, .seq pb (.return 0 [0]))) ∧
      WordSemStateFiniteExact.getVar 0 tCallee = some (.loc n l) ∧
      goodDimindex width := by
    refine ⟨?_, hrelIhState, hi0, ?_, hsubBody, hrecCallee, hloopCallee,
      hgetCallee, hgood⟩
    · rw [compile_loopBody]
      exact hcompileBody
    · simpa [syntaxOk] using hsynBody
  obtain ⟨tBody, resBody, hEvalBodySeq, hMatchBody⟩ :=
    ih n l0 i0 cs0 pb l1b i1b cs1b cs2 tCallee (.loc n l) (.return 0 [0])
      t0 frame hpin
  dsimp only at hMatchBody
  obtain ⟨hresBody, _, hstackBody, hgetBody, hrelBody, hcodeBody⟩ := hMatchBody
  have hretEval : WordSemStateFiniteExact.evaluate (.return 0 [0]) tBody =
      (some (.result (.loc n l) [.loc n l]),
        WordSemStateFiniteExact.flushState false tBody) := by
    rw [evaluate_return_rebound]
    have hgvars : WordSemStateFiniteExact.getVars [0] tBody = some [.loc n l] := by
      simp [WordSemStateFiniteExact.getVars, hgetBody]
    simp [hgetBody, hgvars]
  have hEvalBodyFull : WordSemStateFiniteExact.evaluate
      (.seq pb (.return 0 [0])) tCallee =
      (some (.result (.loc n l) [.loc n l]),
        WordSemStateFiniteExact.flushState false tBody) := by
    rw [hEvalBodySeq, hresBody, hretEval]
  have hEvalBodyCall : WordSemStateFiniteExact.evaluate
      (.seq pb (.return 0 [0]))
      (WordSemStateFiniteExact.callEnv [.loc n l] (sptLookup n tL.stackSize)
        (WordSemStateFiniteExact.pushEnv envsT none
          (WordSemStateFiniteExact.decClock tL))) =
      (some (.result (.loc n l) [.loc n l]),
        WordSemStateFiniteExact.flushState false tBody) := by
    simpa [tCallee] using hEvalBodyFull
  let envList := wordSemEnvToList envsT.2
    (WordSemStateFiniteExact.decClock tL).permute
  let entries := envList.1
  let permNext := envList.2
  have hEnvEq : wordSemEnvToList envsT.2
      (WordSemStateFiniteExact.decClock tL).permute = (entries, permNext) := by
    simp [entries, permNext, envList]
  have hEnvEq' : wordSemEnvToList envs2 tL.permute = (entries, permNext) := by
    simpa [envsT, WordSemStateFiniteExact.decClock] using hEnvEq
  let stkFrame := WordSemStackFrame.stackFrame
    (WordSemStateFiniteExact.decClock tL).localsSize
    (sptToAList envsT.1) entries none
  let tail := (WordSemStateFiniteExact.decClock tL).stack
  have htCalleeStack : tCallee.stack = stkFrame :: tail := by
    simp [tCallee, stkFrame, tail, envsT, envs2, WordSemStateFiniteExact.callEnv,
      WordSemStateFiniteExact.pushEnv, WordSemStateFiniteExact.decClock,
      hEnvEq']
  let s1pop : WordSemStateFiniteExact width C F :=
    { WordSemStateFiniteExact.flushState false tBody with
        locals := sptUnion (sptFromAList entries)
          (sptFromAList (sptToAList envsT.1))
        stack := tail
        localsSize := (WordSemStateFiniteExact.decClock tL).localsSize }
  have hpopT : WordSemStateFiniteExact.popEnv
      (WordSemStateFiniteExact.flushState false tBody) = some s1pop := by
    have hstackBodyT : tBody.stack = stkFrame :: tail := hstackBody.trans htCalleeStack
    unfold WordSemStateFiniteExact.popEnv
    simp only [WordSemStateFiniteExact.flushState]
    rw [hstackBodyT]
    simp [stkFrame, tail, s1pop, WordSemStateFiniteExact.flushState]
  have henvResults := wordSemEnvToListLookupEquiv envsT.2
    (WordSemStateFiniteExact.decClock tL).permute entries permNext hEnvEq
  have henvEntries : ∀ k, sptAListLookup k entries = sptLookup k envsT.2 :=
    henvResults.1
  have hdomEqT : sptDomainEqUnion s1pop.locals envsT.1 envsT.2 := by
    simpa [s1pop] using
      domainEqUnion_union_fromAList entries envsT.1 envsT.2 henvEntries
  have hlenVals : saveRegs.length = valsBits.length :=
    List.Forall₂.length_eq hvalsBits
  have htlLocals : tL.locals =
      LoopSemStateFiniteExact.sptAlistInsert (saveRegs.map (· + 2))
        (valsBits.map (fun w => (.word w : WordLocW width))) t1.locals := by
    simp only [tL, tLLocals]
    exact listUpdateSpt_alistInsert _ _ _ (by simp [hlenVals])
  have hvalsShift := forall2_lookup_sptAlistInsert_shift saveRegs valsBits
    t1.locals hnodup hlenVals
  have hvalsLookup : List.Forall₂ (fun n v => sptLookup (n + 2) tL.locals =
      some (.word v)) saveRegs valsBits := by
    simpa [← htlLocals] using hvalsShift
  have hnamesAll : ∀ m ∈ saveRegs, sptLookup (m + 2) namesTree = some () := by
    intro m hm
    have hmem : sptMem (m + 2)
        (sptListInsert (saveRegs.map (· + 2)) (.ln : NumSet)) :=
      (sptMem_sptListInsert (m + 2) (saveRegs.map (· + 2))
        (.ln : NumSet)).mpr (Or.inl (List.mem_map.mpr ⟨m, hm, rfl⟩))
    obtain ⟨u, hu⟩ := (sptMem_iff_lookup (m + 2)
      (sptListInsert (saveRegs.map (· + 2)) (.ln : NumSet))).mp hmem
    cases u
    simpa [namesTree] using hu
  have henvInter : ∀ k, sptAListLookup k entries =
      sptLookup k (sptInter tL.locals namesTree) := by
    intro k
    simpa [envsT, envs2] using henvEntries k
  have hEvery2Raw := forall2_lookup_final saveRegs valsBits tL.locals namesTree
    entries envsT.1 (.loc n l) hvalsLookup hnamesAll henvInter
  let t7 : WordSemStateFiniteExact width C F :=
    WordSemStateFiniteExact.setVars [1] [.loc n l] s1pop
  have hEvery2 : List.Forall₂ (fun m v => sptLookup (m + 2) t7.locals =
      some (.word v)) saveRegs valsBits := by
    simpa [t7, s1pop, WordSemStateFiniteExact.setVars] using hEvery2Raw
  let t8Store := listStore saveRegs
    (valsBits.map (fun w => (.word w : WordLocW width))) t7.store
  let t8 : WordSemStateFiniteExact width C F := { t7 with store := t8Store }
  have hEvalSave : WordSemStateFiniteExact.evaluate
      (WordBignum.saveRegs saveRegs) t7 = (none, t8) := by
    simpa [t8, t8Store] using
      evaluate_saveRegs saveRegs t7 valsBits ⟨hEvery2, hnodup, hbound⟩
  have hEvalCallT : WordSemStateFiniteExact.evaluate callprog tL = (none, t8) := by
    have hcall := (WordSemStateFiniteExact.evaluate_def_rebound (width := width)
      (C := C) (F := F)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      tL retT none (some n) ([] : List Nat)
    rw [hcall]
    simp only [hgetvars, hbad, hfind, hguard, hcut, hclockL, hEvalBodyCall,
      hpopT, hdomEqT, hEvalSave, retT, t7, t8]
    simp
  have hLoadCall : WordSemStateFiniteExact.evaluate
      (loadRegs saveRegs callprog) t1 = (none, t8) := by
    rw [hloadEval, hEvalCallT]
  have hEvalFinal : WordSemStateFiniteExact.evaluate
      (.seq (loadRegs saveRegs callprog) p9) t1 =
      WordSemStateFiniteExact.evaluate p9 t8 := by
    rw [evaluate_seq_rebound, hLoadCall]
  have hcopyConst := copyVars_const s1 saveRegs s2 s3 hcopy
  obtain ⟨hcopyClock, hcopyArrays⟩ := hcopyConst
  have ht8Code : t8.code = tBody.code := by
    simp [t8, t7, s1pop, WordSemStateFiniteExact.setVars,
      WordSemStateFiniteExact.flushState]
  have ht8Stack : t8.stack = t1.stack := by
    simp [t8, t7, s1pop, tail, tL, WordSemStateFiniteExact.setVars,
      WordSemStateFiniteExact.flushState, WordSemStateFiniteExact.decClock]
  have hlook0env2 : sptLookup 0 envsT.2 = none := by
    have hnames0 : sptLookup 0 namesTree = none := by
      cases hl : sptLookup 0 namesTree with
      | none => rfl
      | some u =>
          have hmem : sptMem 0 namesTree := (sptMem_iff_lookup 0 namesTree).mpr ⟨u, hl⟩
          have hcases := (sptMem_sptListInsert 0 (saveRegs.map (· + 2))
            (.ln : NumSet)).mp (by simpa [namesTree] using hmem)
          rcases hcases with hmemKeys | hmemLn
          · rw [List.mem_map] at hmemKeys
            obtain ⟨m, _, hm⟩ := hmemKeys
            omega
          · exact (sptMem_ln 0 hmemLn).elim
    simp [envsT, envs2, sptLookup_sptInterCases, hnames0]
  have hlook0entries : sptAListLookup 0 entries = none := by
    rw [henvEntries]
    exact hlook0env2
  have hlook0env1 : sptLookup 0 envsT.1 = some retVal := by
    simp [envsT, envs1, sptLookup]
  have hlook0s1pop : sptLookup 0 s1pop.locals = some retVal := by
    have hfromEntries : sptLookup 0 (sptFromAList entries) = none := by
      rw [sptLookup_sptFromAList, hlook0entries]
    have hfromEnv1 : sptLookup 0
        (sptFromAList (sptToAList envsT.1)) = some retVal := by
      rw [sptLookup_sptFromAList_sptToAList]
      exact hlook0env1
    simp [s1pop, sptLookup_sptUnion, hfromEntries, hfromEnv1]
  have hlook0t7 : sptLookup 0 t7.locals = some retVal := by
    have hnot0 : (0 : Nat) ∉ ([1] : List Nat) := by simp
    simp only [t7, WordSemStateFiniteExact.setVars]
    rw [LoopSemStateFiniteExact.sptLookup_sptAlistInsert_not_mem 0 [1]
      [.loc n l] s1pop.locals hnot0]
    exact hlook0s1pop
  have hgetFinal : WordSemStateFiniteExact.getVar 0 t8 = some retVal := by
    simpa [WordSemStateFiniteExact.getVar, t8] using hlook0t7
  have hstoreEqT : t8.store = listStore saveRegs
      (valsBits.map (fun w => (.word w : WordLocW width))) tBody.store := by
    simp [t8, t8Store, t7, s1pop, WordSemStateFiniteExact.setVars,
      WordSemStateFiniteExact.flushState]
  have hrelFinal : stateRel s3 t8 cs2 t0 frame := by
    obtain ⟨hcT, haT, hrT, hcodeT, hdivT, htdT, h1T, h2T, h3T, h4T, h5T,
      h6T, h7T, h8T, h9T, h10T, h11T, h12T, h13T, h14T⟩ := hrelBody
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [hcopyClock, hcT]
      simp [t8, t7, s1pop, WordSemStateFiniteExact.setVars,
        WordSemStateFiniteExact.flushState]
    · have hignore := FLOOKUP_list_store_ignore saveRegs
        (valsBits.map (fun w => (.word w : WordLocW width))) tBody.store hbound
      rw [hcopyArrays, hstoreEqT, hignore.1, hignore.2.1, hignore.2.2.1]
      simpa [t8, t7, s1pop, WordSemStateFiniteExact.setVars,
        WordSemStateFiniteExact.flushState] using haT
    · intro a v hv
      by_cases hmem : a ∈ saveRegs
      · have hs1 : s3.regs.lookup a = s1.regs.lookup a :=
          copyVars_lookup_mem s1.regs saveRegs s2 s3 hcopy hnodup a hmem
        rw [hs1] at hv
        refine ⟨hbound a hmem, ?_⟩
        rw [hstoreEqT]
        exact listStore_lookup_word s1.regs saveRegs valsBits tBody.store
          hnodup hbound hvalsBits a v hmem hv
      · have hnotEq := copyVars_lookup_not_mem saveRegs s1.regs s2 s3
          hcopy a hmem
        rw [hnotEq] at hv
        obtain ⟨halt, hstorev⟩ := hrT a v hv
        refine ⟨halt, ?_⟩
        rw [hstoreEqT, listStore_lookup_temp_not_mem saveRegs
          (valsBits.map (fun w => (.word w : WordLocW width))) tBody.store
          hbound a halt hmem]
        exact hstorev
    · simpa [t8, t7, s1pop, WordSemStateFiniteExact.setVars,
        WordSemStateFiniteExact.flushState] using hcodeT
    · simpa [t8, t7, s1pop, WordSemStateFiniteExact.setVars,
        WordSemStateFiniteExact.flushState] using hdivT
    · simpa [t8, t7, s1pop, WordSemStateFiniteExact.setVars,
        WordSemStateFiniteExact.flushState] using htdT
    · simpa [t8, t7, s1pop, WordSemStateFiniteExact.setVars,
        WordSemStateFiniteExact.flushState] using h1T
    · simpa [t8, t7, s1pop, WordSemStateFiniteExact.setVars,
        WordSemStateFiniteExact.flushState] using h2T
    · simpa [t8, t7, s1pop, WordSemStateFiniteExact.setVars,
        WordSemStateFiniteExact.flushState] using h3T
    · simpa [t8, t7, s1pop, WordSemStateFiniteExact.setVars,
        WordSemStateFiniteExact.flushState] using h4T
    · simpa [t8, t7, s1pop, WordSemStateFiniteExact.setVars,
        WordSemStateFiniteExact.flushState] using h5T
    · simpa [t8, t7, s1pop, WordSemStateFiniteExact.setVars,
        WordSemStateFiniteExact.flushState] using h6T
    · simpa [t8, t7, s1pop, WordSemStateFiniteExact.setVars,
        WordSemStateFiniteExact.flushState] using h7T
    · simpa [t8, t7, s1pop, WordSemStateFiniteExact.setVars,
        WordSemStateFiniteExact.flushState] using h8T
    · simpa [t8, t7, s1pop, WordSemStateFiniteExact.setVars,
        WordSemStateFiniteExact.flushState] using h9T
    · simpa [t8, t7, s1pop, WordSemStateFiniteExact.setVars,
        WordSemStateFiniteExact.flushState] using h10T
    · simpa [t8, t7, s1pop, WordSemStateFiniteExact.setVars,
        WordSemStateFiniteExact.flushState] using h11T
    · simpa [t8, t7, s1pop, WordSemStateFiniteExact.setVars,
        WordSemStateFiniteExact.flushState] using h12T
    · have hignore := FLOOKUP_list_store_ignore saveRegs
        (valsBits.map (fun w => (.word w : WordLocW width))) tBody.store hbound
      rw [hstoreEqT, hignore.2.2.1, h13T]
    · intro n hn
      have hignore := FLOOKUP_list_store_ignore saveRegs
        (valsBits.map (fun w => (.word w : WordLocW width))) tBody.store hbound
      rw [hstoreEqT, hignore.2.2.2 n hn, h14T n hn]
  refine ⟨t8, WordSemStateFiniteExact.evaluate p9 t8, hEvalFinal, ?_⟩
  refine ⟨rfl, by omega, ht8Stack, hgetFinal, hrelFinal, ?_⟩
  rw [ht8Code]
  exact hcodeBody.trans hcodeCallee

end Flapjack.Compiler.Backend.WordBignum
