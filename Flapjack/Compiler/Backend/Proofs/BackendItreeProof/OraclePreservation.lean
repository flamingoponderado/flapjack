module

public import Flapjack.Compiler.Backend.Proofs.BackendItreeProof
public import Flapjack.AltSemantics.AltSemantics
public import Flapjack.Compiler.Backend.Semantics.TargetProps.MachineSemTotal

@[expose] public section

/-!
# `backend_itreeProofScript`: helpers for `oracle_IMP_itree_preservation`

Private helper lemmas for the `oracle_IMP_itree_preservation` proof in
`cakeml/compiler/backend/proofs/backend_itreeProofScript.sml`.
-/

namespace Flapjack.Compiler.Backend.Proofs

open Classical
open Flapjack Flapjack.AltSemantics
open Flapjack.SemanticsHOL Flapjack.SemanticsPropsHOL
open Flapjack.AstHOL Flapjack.SemanticPrimitivesHOL

private theorem lprefix_fromList_cons {α : Type} {a : α} {as : List α}
    {L : HolLList α}
    (h : HolLList.lprefix (HolLList.fromList (a :: as)) L) :
    ∃ t : HolLList α,
      L = HolLList.lcons a t ∧
      HolLList.lprefix (HolLList.fromList as) t := by
  let t := HolLList.ltail L
  have hx : HolLList.lnth 0 (HolLList.fromList (a :: as)) = some a := by
    rw [HolLList.lnth_eq_rep]
    rfl
  have hy := (HolLList.lprefix_lnth_iff _ _).mp h 0 a hx
  rw [HolLList.lnth_eq_rep] at hy
  have hL : L = HolLList.lcons a t := by
    simpa [t] using HolLList.lcons_lhd_ltail (ll := L) hy
  refine ⟨t, hL, ?_⟩
  apply (HolLList.lprefix_lnth_iff _ _).mpr
  intro n x hx'
  rw [HolLList.lnth_eq_rep] at hx' ⊢
  have hx'' : (HolLList.fromList (a :: as)).rep (n + 1) = some x := by
    simpa [HolLList.fromList, HolLList.lcons] using hx'
  have hLrep := (HolLList.lprefix_lnth_iff _ _).mp h (n + 1) x
    (by
      rw [HolLList.lnth_eq_rep]
      exact hx'')
  rw [HolLList.lnth_eq_rep] at hLrep
  simpa [t, HolLList.ltail] using hLrep

private theorem ltl_fromList {α : Type} (l : List α) :
    (HolLList.fromList l).ltl =
      match l with
      | [] => none
      | _ :: t => some (HolLList.fromList t) := by
  cases l with
  | nil => rfl
  | cons h t => simp [HolLList.fromList, HolLList.ltl_lcons]

private theorem list_eq_nil_of_prefix_nil {α : Type} {l : List α}
    (h : l <+: ([] : List α)) : l = [] := by
  rcases h with ⟨z, hz⟩
  cases l with
  | nil => rfl
  | cons x xs => simp at hz

private theorem take_eq_of_prefix {α : Type} {a b : List α}
    (h : a <+: b) {n : Nat} (hn : n ≤ a.length) :
    a.take n = b.take n := by
  have htake := (List.prefix_iff_eq_take).mp h
  rw [htake, List.take_take]
  rw [Nat.min_eq_left hn]

private theorem prefix_take_of_prefix {α : Type} {a b : List α}
    (h : a <+: b) {n : Nat} (hn : a.length ≤ n) :
    a <+: b.take n := by
  rw [List.prefix_iff_eq_take]
  have htake := (List.prefix_iff_eq_take).mp h
  rw [List.take_take, Nat.min_eq_left hn]
  exact htake

private theorem holListOracle_respectsInr
    {Q : List (BitVec 8) → Bool}
    (xs : List (HolFfiOutcome ⊕ List (BitVec 8)))
    (hxs : xs.all (holInrPredicate Q) = true) :
    HolFfiRespectsConvention
      (κ := HolFfiName) (μ := List (BitVec 8)) (ν := List (BitVec 8))
      (σ := List (HolFfiOutcome ⊕ List (BitVec 8)))
      (holInrPredicate Q) (holListOracle, xs) := by
  induction xs with
  | nil =>
      rw [HolFfiRespectsConvention_cases]
      intro s ws1 ws2 st' ws final
      constructor
      · intro hret
        simp [holListOracle] at hret
      · intro _hfin
        rfl
  | cons head rest ih =>
      cases head with
      | inl out =>
          rw [HolFfiRespectsConvention_cases]
          intro s ws1 ws2 st' ws final
          constructor
          · intro hret
            simp [holListOracle] at hret
          · intro _hfin
            rfl
      | inr bytes =>
          simp only [List.all_cons, Bool.and_eq_true] at hxs
          rw [HolFfiRespectsConvention_cases]
          intro s ws1 ws2 st' ws final
          constructor
          · intro hret
            simp only [holListOracle] at hret
            injection hret with hst hws
            subst hst
            subst hws
            exact ⟨hxs.1, ih hxs.2⟩
          · intro hfin
            simp [holListOracle] at hfin

private theorem extendWithResourceLimitPrimeHOL_diverge
    (exact : Bool) (behaviours : BehaviourSetHOL)
    (trace : HolLList HolIoEvent) :
    extendWithResourceLimitPrimeHOL exact behaviours (.diverge trace) ↔
      behaviours (.diverge trace) := by
  cases exact with
  | true => simp [extendWithResourceLimitPrimeHOL]
  | false => simp [extendWithResourceLimitPrimeHOL, extendWithResourceLimitHOL]

private theorem extendWithResourceLimitPrimeHOL_fail
    (exact : Bool) (behaviours : BehaviourSetHOL) :
    extendWithResourceLimitPrimeHOL exact behaviours .fail ↔
      behaviours .fail := by
  cases exact with
  | true => simp [extendWithResourceLimitPrimeHOL]
  | false => simp [extendWithResourceLimitPrimeHOL, extendWithResourceLimitHOL]

private theorem extendWithResourceLimitPrimeHOL_terminate_ne_rlh
    (exact : Bool) (behaviours : BehaviourSetHOL)
    (outcome : HolOutcome) (ioList : List HolIoEvent)
    (hne : outcome ≠ .resourceLimitHit) :
    extendWithResourceLimitPrimeHOL exact behaviours
        (.terminate outcome ioList) →
      behaviours (.terminate outcome ioList) := by
  intro h
  cases exact with
  | true => simpa [extendWithResourceLimitPrimeHOL] using h
  | false =>
      simp only [extendWithResourceLimitPrimeHOL, Bool.false_eq_true,
        ite_false] at h
      unfold extendWithResourceLimitHOL at h
      rcases h with h | ⟨events, out, complete, heq, _, _⟩ |
        ⟨events, trace, heq, _, _⟩
      · exact h
      · have hout := congrArg (fun b : HolBehaviour => b) heq
        cases heq
        exact False.elim (hne rfl)
      · cases heq
        exact False.elim (hne rfl)

private def traceSet {ρ : Type} [Nonempty ρ]
    (xs : List (HolFfiOutcome ⊕ List (BitVec 8)))
    (t : HolDivItree (HolFfiOutcome ⊕ List (BitVec 8))
      AltSemantics.FfiEvent ρ) :
    HolLList HolIoEvent → Prop :=
  fun l => ∃ (n : Nat) (res : Option ρ) (io : List HolIoEvent),
    l = HolLList.fromList io ∧
      tracePrefix n (holListOracle, xs) t = (io, res)

private theorem lprefixLub_traceSet_cons {ρ : Type} [Nonempty ρ]
    (xs : List (HolFfiOutcome ⊕ List (BitVec 8)))
    (rest : List (HolFfiOutcome ⊕ List (BitVec 8)))
    (bytes : List (BitVec 8))
    (e : AltSemantics.FfiEvent)
    (f : HolFfiOutcome ⊕ List (BitVec 8) →
      HolDivItree (HolFfiOutcome ⊕ List (BitVec 8))
        AltSemantics.FfiEvent ρ)
    (hxs : xs = .inr bytes :: rest)
    (hlen : e.2.2.length = bytes.length)
    (L : HolLList HolIoEvent)
    (hlub : HolLList.lprefixLub
      (traceSet xs (holDivVis e f)) L) :
    ∃ t : HolLList HolIoEvent,
      L = HolLList.lcons
        (⟨e.1, e.2.1, e.2.2.zip bytes⟩ : HolIoEvent) t ∧
      HolLList.lprefixLub (traceSet rest (f (.inr bytes))) t := by
  subst hxs
  let ev : HolIoEvent := ⟨e.1, e.2.1, e.2.2.zip bytes⟩
  have htr1 := tracePrefix_one_vis_inr_match (ρ := ρ) bytes rest e f hlen
  have hprefix : HolLList.lprefix
      (HolLList.fromList ([ev] : List HolIoEvent)) L := by
    apply hlub.1
    exact ⟨1, none, [ev], by simp [ev], by simpa [ev] using htr1⟩
  obtain ⟨t, hL, _⟩ :=
    lprefix_fromList_cons (as := ([] : List HolIoEvent)) (L := L)
      (a := ev) (by simpa [HolLList.fromList] using hprefix)
  refine ⟨t, by simpa [ev] using hL, ?_⟩
  have hset : traceSet rest (f (.inr bytes)) =
      fun ltl => ∃ l, traceSet (.inr bytes :: rest) (holDivVis e f) l ∧
        l.ltl = some ltl := by
    funext ltl
    apply propext
    constructor
    · rintro ⟨n, res, io, rfl, htr⟩
      refine ⟨HolLList.fromList (ev :: io), ?_, ?_⟩
      · refine ⟨n + 1, res, ev :: io, rfl, ?_⟩
        rw [tracePrefix_succ_vis_inr_match (ρ := ρ) n bytes rest e f hlen]
        simp [htr, ev]
      · simp [HolLList.fromList, HolLList.ltl_lcons]
    · rintro ⟨l, ⟨m, res, io, rfl, htr⟩, hltl⟩
      cases m with
      | zero =>
          simp [tracePrefix] at htr
          obtain ⟨rfl, _⟩ := htr
          simp [HolLList.fromList, HolLList.lnil, HolLList.ltl,
            HolLList.lhd] at hltl
      | succ m =>
          rw [tracePrefix_succ_vis_inr_match (ρ := ρ) m bytes rest e f hlen]
            at htr
          cases hchild :
              tracePrefix m (holListOracle, rest) (f (.inr bytes)) with
          | mk ioc resc =>
              simp only [hchild] at htr
              obtain ⟨hio, hres⟩ := Prod.mk.injEq _ _ _ _ |>.mp htr
              have hl : HolLList.fromList io =
                  HolLList.lcons (⟨e.1, e.2.1, e.2.2.zip bytes⟩ : HolIoEvent)
                    (HolLList.fromList ioc) := by
                rw [← hio]
                simp [HolLList.fromList]
              have hltl' : (HolLList.fromList io).ltl =
                  some (HolLList.fromList ioc) := by
                rw [hl, HolLList.ltl_lcons]
              rw [hltl'] at hltl
              have heq := Option.some.inj hltl
              rw [← heq]
              exact ⟨m, resc, ioc, rfl, by rw [hchild, hres]⟩
  have hL' : L = HolLList.lcons ev t := by simpa using hL
  rw [hL'] at hlub
  simpa [ev] using holLprefixLubLtl
    (traceSet (.inr bytes :: rest) (holDivVis e f)) ev t
    (traceSet rest (f (.inr bytes))) ⟨hlub, hset⟩

private theorem holLprefix_lnil_iff {α : Type} (ll : HolLList α) :
    HolLList.lprefix ll HolLList.lnil ↔ ll = HolLList.lnil := by
  constructor
  · intro h
    apply HolLList.eq_lnil_of_rep_none
    intro n
    by_contra hne
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hne
    have hxln : HolLList.lnth n ll = some x := by
      rw [HolLList.lnth_eq_rep]
      exact hx
    have hln := (HolLList.lprefix_lnth_iff ll HolLList.lnil).mp h n x hxln
    have hnil : HolLList.lnth n (HolLList.lnil : HolLList α) = none := by
      rw [HolLList.lnth_eq_rep]
      rfl
    rw [hnil] at hln
    cases hln
  · intro h
    subst h
    exact HolLList.lprefix_refl _

private theorem holTraceRel_none_inv {α : Type} {exact : Bool}
    {ioL ioR : List α}
    (h : HolTraceRel exact (ioL, none) (ioR, none)) : ioL = ioR := by
  cases h
  rfl

private theorem tracePrefix_vis_oracle_final {σ ρ : Type} [Nonempty ρ]
    (n : Nat) (oracle : HolOracle σ) (ffiSt : σ)
    (s : HolFfiName) (conf ws : List (BitVec 8))
    (g : HolFfiOutcome ⊕ List (BitVec 8) →
      HolDivItree (HolFfiOutcome ⊕ List (BitVec 8))
        AltSemantics.FfiEvent ρ)
    (out : HolFfiOutcome)
    (hor : oracle s ffiSt conf ws = .final out) :
    tracePrefix (n + 1) (oracle, ffiSt)
      (holDivVis (s, conf, ws) g) =
      tracePrefix n (oracle, ffiSt) (g (.inl out)) := by
  rw [tracePrefix_succ_vis_backend]
  simp [hor]

private theorem holTraceRel_all_none
    (exact : Bool) :
    ∀ (n : Nat) (L : HolLList HolIoEvent)
      (xs : List (HolFfiOutcome ⊕ List (BitVec 8)))
      (src : HolDivItree (HolFfiOutcome ⊕ List (BitVec 8))
        AltSemantics.FfiEvent ItreeResult)
      (trgt : HolDivItree (HolFfiOutcome ⊕ List (BitVec 8))
        AltSemantics.FfiEvent TargetItreeResult),
      HolFfiInvariant ItreeResult.finalFFI src →
      HolFfiInvariant TargetItreeResult.finalFFI trgt →
      (∀ m, ∃ io, tracePrefix m (holListOracle, xs) src = (io, none)) →
      (∀ m, ∃ io, tracePrefix m (holListOracle, xs) trgt = (io, none)) →
      HolLList.lprefixLub (traceSet xs src) L →
      HolLList.lprefixLub (traceSet xs trgt) L →
      HolTraceRel exact (tracePrefix n (holListOracle, xs) src)
        (tracePrefix n (holListOracle, xs) trgt) := by
  intro n
  induction n with
  | zero =>
      intro L xs src trgt hInvS hInvT hnoneS hnoneT hlubS hlubT
      simp [tracePrefix]
      exact HolTraceRel.none exact []
  | succ n ih =>
      intro L xs src trgt hInvS hInvT hnoneS hnoneT hlubS hlubT
      rcases holDivItree_cases src with ⟨rS, rfl⟩ | rfl | ⟨eS, gS, rfl⟩
      · obtain ⟨ioS, hS⟩ := hnoneS (n + 1)
        rw [tracePrefix_succ_ret_backend] at hS
        simp at hS
      · have hL : L = HolLList.lnil := by
          apply (holLprefix_lnil_iff L).mp
          apply hlubS.2 HolLList.lnil
          intro l hl
          rcases hl with ⟨m, res, io, rfl, htr⟩
          rw [holTracePrefixDiv] at htr
          obtain ⟨hio, _⟩ := Prod.mk.injEq _ _ _ _ |>.mp htr
          rw [← hio]
          exact HolLList.lprefix_refl _
        obtain ⟨ioT, hT⟩ := hnoneT (n + 1)
        have hioT : ioT = [] := by
          have hmem : traceSet xs trgt (HolLList.fromList ioT) :=
            ⟨n + 1, none, ioT, rfl, hT⟩
          have hp := hlubT.1 _ hmem
          rw [hL] at hp
          exact list_eq_nil_of_prefix_nil
            ((HolLList.lprefix_fromList ioT []).mp hp)
        have hT' : tracePrefix (n + 1) (holListOracle, xs) trgt = ([], none) := by
          rw [hT, hioT]
        rw [holTracePrefixDiv, hT']
        exact HolTraceRel.none exact []
      · rcases holDivItree_cases trgt with ⟨rT, rfl⟩ | rfl | ⟨eT, gT, rfl⟩
        · obtain ⟨ioT, hT⟩ := hnoneT (n + 1)
          rw [tracePrefix_succ_ret_backend] at hT
          simp at hT
        · have hL : L = HolLList.lnil := by
            apply (holLprefix_lnil_iff L).mp
            apply hlubT.2 HolLList.lnil
            intro l hl
            rcases hl with ⟨m, res, io, rfl, htr⟩
            rw [holTracePrefixDiv] at htr
            obtain ⟨hio, _⟩ := Prod.mk.injEq _ _ _ _ |>.mp htr
            rw [← hio]
            exact HolLList.lprefix_refl _
          obtain ⟨ioS, hS⟩ := hnoneS (n + 1)
          have hioS : ioS = [] := by
            have hmem : traceSet xs (holDivVis eS gS)
                (HolLList.fromList ioS) :=
              ⟨n + 1, none, ioS, rfl, hS⟩
            have hp := hlubS.1 _ hmem
            rw [hL] at hp
            exact list_eq_nil_of_prefix_nil
              ((HolLList.lprefix_fromList ioS []).mp hp)
          have hS' : tracePrefix (n + 1) (holListOracle, xs)
              (holDivVis eS gS) = ([], none) := by
            rw [hS, hioS]
          rw [hS', holTracePrefixDiv]
          exact HolTraceRel.none exact []
        · rcases eS with ⟨sS, confS, wsS⟩
          rcases eT with ⟨sT, confT, wsT⟩
          have hvisS := (holFfiInvariant_vis ItreeResult.finalFFI
            (sS, confS, wsS) gS).mp hInvS
          have hvisT := (holFfiInvariant_vis TargetItreeResult.finalFFI
            (sT, confT, wsT) gT).mp hInvT
          have hcontra_final : ∀ (out : HolFfiOutcome),
              holListOracle sS xs confS wsS = .final out → False := by
            intro out hor
            have hx2 := hnoneS 2
            obtain ⟨io2, h2⟩ := hx2
            rw [show (2 : Nat) = 1 + 1 from rfl,
              tracePrefix_vis_oracle_final (ρ := ItreeResult) 1
                holListOracle xs sS confS wsS gS out hor, hvisS.1 out,
              tracePrefix_one_ret] at h2
            simp at h2
          cases xs with
          | nil =>
              have hor : holListOracle sS [] confS wsS =
                  .final .diverged := rfl
              exact False.elim (hcontra_final .diverged hor)
          | cons head rest =>
              cases head with
              | inl out =>
                  have hor : holListOracle sS (.inl out :: rest) confS wsS =
                      .final out := rfl
                  exact False.elim (hcontra_final out hor)
              | inr bytes =>
                  by_cases hlenS : wsS.length = bytes.length
                  · by_cases hlenT : wsT.length = bytes.length
                    · obtain ⟨tailS, hLS, hlubTailS⟩ :=
                        lprefixLub_traceSet_cons (.inr bytes :: rest) rest bytes
                          (sS, confS, wsS) gS rfl hlenS L hlubS
                      obtain ⟨tailT, hLT, hlubTailT⟩ :=
                        lprefixLub_traceSet_cons (.inr bytes :: rest) rest bytes
                          (sT, confT, wsT) gT rfl hlenT L hlubT
                      have hconsEq : HolLList.lcons
                          (⟨sS, confS, wsS.zip bytes⟩ : HolIoEvent) tailS =
                          HolLList.lcons
                            (⟨sT, confT, wsT.zip bytes⟩ : HolIoEvent) tailT :=
                        hLS.symm.trans hLT
                      obtain ⟨hev, htail⟩ := HolLList.lcons_inj hconsEq
                      have hInvChildS := hvisS.2.2 bytes hlenS.symm
                      have hInvChildT := hvisT.2.2 bytes hlenT.symm
                      have hnoneChildS : ∀ m, ∃ io,
                          tracePrefix m (holListOracle, rest) (gS (.inr bytes)) =
                            (io, none) := by
                        intro m
                        obtain ⟨ioM, hM⟩ := hnoneS (m + 1)
                        rw [tracePrefix_succ_vis_inr_match (ρ := ItreeResult) m
                          bytes rest (sS, confS, wsS) gS hlenS] at hM
                        cases hchild :
                            tracePrefix m (holListOracle, rest)
                              (gS (.inr bytes)) with
                        | mk ioc resc =>
                            simp only [hchild] at hM
                            have hres : resc = none :=
                              (Prod.mk.injEq _ _ _ _ |>.mp hM).2
                            exact ⟨ioc, by rw [hres]⟩
                      have hnoneChildT : ∀ m, ∃ io,
                          tracePrefix m (holListOracle, rest) (gT (.inr bytes)) =
                            (io, none) := by
                        intro m
                        obtain ⟨ioM, hM⟩ := hnoneT (m + 1)
                        rw [tracePrefix_succ_vis_inr_match (ρ := TargetItreeResult) m
                          bytes rest (sT, confT, wsT) gT hlenT] at hM
                        cases hchild :
                            tracePrefix m (holListOracle, rest)
                              (gT (.inr bytes)) with
                        | mk ioc resc =>
                            simp only [hchild] at hM
                            have hres : resc = none :=
                              (Prod.mk.injEq _ _ _ _ |>.mp hM).2
                            exact ⟨ioc, by rw [hres]⟩
                      rw [← htail] at hlubTailT
                      have hrelChild := ih tailS rest (gS (.inr bytes))
                        (gT (.inr bytes)) hInvChildS hInvChildT
                        hnoneChildS hnoneChildT hlubTailS hlubTailT
                      obtain ⟨ioCS, hCS⟩ := hnoneChildS n
                      obtain ⟨ioCT, hCT⟩ := hnoneChildT n
                      rw [hCS, hCT] at hrelChild
                      have hioeq := holTraceRel_none_inv hrelChild
                      have hparentS :
                          tracePrefix (n + 1) (holListOracle, .inr bytes :: rest)
                            (holDivVis (sS, confS, wsS) gS) =
                            (⟨sS, confS, wsS.zip bytes⟩ :: ioCS, none) := by
                        rw [tracePrefix_succ_vis_inr_match (ρ := ItreeResult) n
                          bytes rest (sS, confS, wsS) gS hlenS]
                        rw [hCS]
                      have hparentT :
                          tracePrefix (n + 1) (holListOracle, .inr bytes :: rest)
                            (holDivVis (sT, confT, wsT) gT) =
                            (⟨sT, confT, wsT.zip bytes⟩ :: ioCT, none) := by
                        rw [tracePrefix_succ_vis_inr_match (ρ := TargetItreeResult) n
                          bytes rest (sT, confT, wsT) gT hlenT]
                        rw [hCT]
                      rw [hparentS, hparentT]
                      rw [hev, hioeq]
                      exact HolTraceRel.none exact _
                    · have hne : wsT.length ≠ bytes.length := hlenT
                      obtain ⟨_ioT, hT⟩ := hnoneT (n + 1)
                      have h2 := hnoneT 2
                      obtain ⟨io2, h2⟩ := h2
                      have hmis := hvisT.2.1 bytes (Ne.symm hne)
                      rw [show (2 : Nat) = 1 + 1 from rfl,
                        tracePrefix_succ_vis_inr_mismatch
                          (ρ := TargetItreeResult) 1
                          bytes rest (sT, confT, wsT) gT hne,
                        hmis, tracePrefix_one_ret] at h2
                      simp at h2
                  · have hne : wsS.length ≠ bytes.length := hlenS
                    obtain ⟨_ioS, hS⟩ := hnoneS (n + 1)
                    have h2 := hnoneS 2
                    obtain ⟨io2, h2⟩ := h2
                    have hmis := hvisS.2.1 bytes (Ne.symm hne)
                    rw [show (2 : Nat) = 1 + 1 from rfl,
                      tracePrefix_succ_vis_inr_mismatch (ρ := ItreeResult) 1
                        bytes rest (sS, confS, wsS) gS hne,
                      hmis, tracePrefix_one_ret] at h2
                    simp at h2

private theorem tracePrefix_none_prefix_events :
    ∀ (n : Nat) (xs : List (HolFfiOutcome ⊕ List (BitVec 8)))
      (L : HolLList HolIoEvent) (events : List HolIoEvent)
      (t : HolDivItree (HolFfiOutcome ⊕ List (BitVec 8))
        AltSemantics.FfiEvent ItreeResult),
      HolFfiInvariant ItreeResult.finalFFI t →
      (∀ m, ∃ io, tracePrefix m (holListOracle, xs) t = (io, none)) →
      HolLList.lprefixLub (traceSet xs t) L →
      HolLList.lprefix (HolLList.fromList events) L →
      (n ≤ events.length ∧
        tracePrefix n (holListOracle, xs) t = (events.take n, none)) ∨
      (n > events.length ∧ ∃ io,
        tracePrefix n (holListOracle, xs) t = (io, none) ∧ events <+: io) := by
  intro n
  induction n with
  | zero =>
      intro xs L events t hInv hnone hlub hevents
      left
      refine ⟨Nat.zero_le _, ?_⟩
      simp [tracePrefix]
  | succ n ih =>
      intro xs L events t hInv hnone hlub hevents
      obtain ⟨ioP, htrP⟩ := hnone (n + 1)
      rcases holDivItree_cases t with ⟨r, rfl⟩ | rfl | ⟨e, g, rfl⟩
      · rw [tracePrefix_succ_ret_backend] at htrP
        simp at htrP
      · have hL : L = HolLList.lnil := by
          apply (holLprefix_lnil_iff L).mp
          apply hlub.2 HolLList.lnil
          intro l hl
          rcases hl with ⟨m, res, io, rfl, htr⟩
          rw [holTracePrefixDiv] at htr
          obtain ⟨hio, _⟩ := Prod.mk.injEq _ _ _ _ |>.mp htr
          rw [← hio]
          exact HolLList.lprefix_refl _
        have hevNil : events = [] := by
          rw [hL] at hevents
          have hp : events <+: ([] : List HolIoEvent) :=
            (HolLList.lprefix_fromList events []).mp hevents
          exact list_eq_nil_of_prefix_nil hp
        have hioP : ioP = [] := by
          rw [holTracePrefixDiv] at htrP
          exact (Prod.mk.injEq _ _ _ _ |>.mp htrP).1.symm
        rw [hevNil]
        right
        refine ⟨by simp, ioP, htrP, ?_⟩
        rw [hioP]
        exact List.nil_prefix
      · rcases e with ⟨s, conf, ws⟩
        have hvis := (holFfiInvariant_vis ItreeResult.finalFFI
          (s, conf, ws) g).mp hInv
        have hcontra_final : ∀ (out : HolFfiOutcome),
            holListOracle s xs conf ws = .final out → False := by
          intro out hor
          obtain ⟨io2, h2⟩ := hnone 2
          rw [show (2 : Nat) = 1 + 1 from rfl,
            tracePrefix_vis_oracle_final (ρ := ItreeResult) 1
              holListOracle xs s conf ws g out hor, hvis.1 out,
            tracePrefix_one_ret] at h2
          simp at h2
        cases xs with
        | nil =>
            have hor : holListOracle s [] conf ws = .final .diverged := rfl
            exact False.elim (hcontra_final .diverged hor)
        | cons head rest =>
            cases head with
            | inl out =>
                have hor : holListOracle s (.inl out :: rest) conf ws =
                    .final out := rfl
                exact False.elim (hcontra_final out hor)
            | inr bytes =>
                by_cases hlen : ws.length = bytes.length
                · obtain ⟨tailL, hLcons, hlubTail⟩ :=
                    lprefixLub_traceSet_cons (.inr bytes :: rest) rest bytes
                      (s, conf, ws) g rfl hlen L hlub
                  have hInvChild := hvis.2.2 bytes hlen.symm
                  have hnoneChild : ∀ m, ∃ io,
                      tracePrefix m (holListOracle, rest) (g (.inr bytes)) =
                        (io, none) := by
                    intro m
                    obtain ⟨ioM, hM⟩ := hnone (m + 1)
                    rw [tracePrefix_succ_vis_inr_match (ρ := ItreeResult) m
                      bytes rest (s, conf, ws) g hlen] at hM
                    cases hchild :
                        tracePrefix m (holListOracle, rest)
                          (g (.inr bytes)) with
                    | mk ioc resc =>
                        simp only [hchild] at hM
                        have hres : resc = none :=
                          (Prod.mk.injEq _ _ _ _ |>.mp hM).2
                        exact ⟨ioc, by rw [hres]⟩
                  cases events with
                  | nil =>
                      right
                      refine ⟨by simp, ioP, htrP, ?_⟩
                      exact List.nil_prefix
                  | cons e0 es =>
                      obtain ⟨t0, hL0, hprefTail⟩ :=
                        lprefix_fromList_cons (as := es) (L := L)
                          (a := e0) hevents
                      have hconsEq : HolLList.lcons e0 t0 =
                          HolLList.lcons
                            (⟨s, conf, ws.zip bytes⟩ : HolIoEvent) tailL :=
                        hL0.symm.trans hLcons
                      obtain ⟨heqHead, heqTail⟩ :=
                        HolLList.lcons_inj hconsEq
                      rw [heqTail] at hprefTail
                      rw [heqHead]
                      have hrel := ih rest tailL es (g (.inr bytes))
                        hInvChild hnoneChild hlubTail hprefTail
                      rcases hrel with ⟨hle, hchild⟩ | ⟨hgt, hchild⟩
                      · left
                        refine ⟨by simp [hle], ?_⟩
                        rw [tracePrefix_succ_vis_inr_match (ρ := ItreeResult) n
                          bytes rest (s, conf, ws) g hlen, hchild]
                        simp [List.take_succ_cons]
                      · right
                        rcases hchild with ⟨ioC, hchild, hprefC⟩
                        refine ⟨by simp [hgt], ?_⟩
                        refine ⟨⟨s, conf, ws.zip bytes⟩ :: ioC, ?_, ?_⟩
                        · rw [tracePrefix_succ_vis_inr_match (ρ := ItreeResult) n
                            bytes rest (s, conf, ws) g hlen, hchild]
                        · exact List.cons_prefix_cons.mpr ⟨rfl, hprefC⟩
                · have hne : ws.length ≠ bytes.length := hlen
                  obtain ⟨io2, h2⟩ := hnone 2
                  have hmis := hvis.2.1 bytes (Ne.symm hne)
                  rw [show (2 : Nat) = 1 + 1 from rfl,
                    tracePrefix_succ_vis_inr_mismatch (ρ := ItreeResult) 1
                      bytes rest (s, conf, ws) g hne,
                    hmis, tracePrefix_one_ret] at h2
                  simp at h2

private theorem tracePrefix_closed_formula {ρ : Type} [Nonempty ρ]
    (f : AltSemantics.FfiEvent → HolFfiOutcome → ρ)
    (res : ρ) (hr : ∀ (e : AltSemantics.FfiEvent) (o : HolFfiOutcome),
      f e o ≠ res) :
    ∀ (n : Nat)
      (t : HolDivItree (HolFfiOutcome ⊕ List (BitVec 8))
        AltSemantics.FfiEvent ρ)
      (xs : List (HolFfiOutcome ⊕ List (BitVec 8)))
      (M : Nat) (io : List HolIoEvent),
      HolFfiInvariant f t →
      tracePrefix M (holListOracle, xs) t = (io, some res) →
      tracePrefix n (holListOracle, xs) t =
        if n ≤ io.length then (io.take n, none) else (io, some res) := by
  intro n
  induction n with
  | zero =>
      intro t xs M io hInv hterm
      simp [tracePrefix]
  | succ n ih =>
      intro t xs M io hInv hterm
      cases M with
      | zero =>
          simp [tracePrefix] at hterm
      | succ M0 =>
          rcases holDivItree_cases t with ⟨r, rfl⟩ | rfl | ⟨e, g, rfl⟩
          · rw [tracePrefix_succ_ret_backend] at hterm
            obtain ⟨hio, hsome⟩ := Prod.mk.injEq _ _ _ _ |>.mp hterm
            have hrEq : r = res := Option.some.inj hsome
            rw [← hio]
            simp only [List.length_nil]
            have hnot : ¬ (n + 1 ≤ (0 : Nat)) := by omega
            rw [ite_eq_right hnot]
            rw [hrEq]
            exact tracePrefix_succ_ret_backend (ρ := ρ) n holListOracle xs res
          · rw [tracePrefix_succ_div_backend] at hterm
            simp at hterm
          · rcases e with ⟨s, conf, ws⟩
            have hvis := (holFfiInvariant_vis f (s, conf, ws) g).mp hInv
            cases xs with
            | nil =>
                rw [tracePrefix_succ_vis_backend] at hterm
                simp only [holListOracle] at hterm
                rw [hvis.1 .diverged] at hterm
                cases M0 with
                | zero => simp [tracePrefix] at hterm
                | succ M1 =>
                    rw [tracePrefix_succ_ret_backend] at hterm
                    obtain ⟨_, hsome⟩ :=
                      Prod.mk.injEq _ _ _ _ |>.mp hterm
                    exact False.elim
                      (hr (s, conf, ws) .diverged (Option.some.inj hsome))
            | cons head rest =>
                cases head with
                | inl out =>
                    rw [tracePrefix_succ_vis_backend] at hterm
                    simp only [holListOracle] at hterm
                    rw [hvis.1 out] at hterm
                    cases M0 with
                    | zero => simp [tracePrefix] at hterm
                    | succ M1 =>
                        rw [tracePrefix_succ_ret_backend] at hterm
                        obtain ⟨_, hsome⟩ :=
                          Prod.mk.injEq _ _ _ _ |>.mp hterm
                        exact False.elim
                          (hr (s, conf, ws) out (Option.some.inj hsome))
                | inr bytes =>
                    rw [tracePrefix_succ_vis_backend] at hterm
                    simp only [holListOracle] at hterm
                    by_cases hlen : ws.length = bytes.length
                    · have hnot : ¬ (ws.length ≠ bytes.length) := by
                        simp [hlen]
                      rw [ite_eq_right hnot] at hterm
                      cases hchild :
                          tracePrefix M0 (holListOracle, rest) (g (.inr bytes)) with
                      | mk ioc resc =>
                          rw [hchild] at hterm
                          obtain ⟨hio, hresopt⟩ :=
                            Prod.mk.injEq _ _ _ _ |>.mp hterm
                          cases hresopt
                          have hInvChild := hvis.2.2 bytes hlen.symm
                          have hform := ih (g (.inr bytes)) rest M0 ioc
                            hInvChild hchild
                          let ev : HolIoEvent :=
                            ⟨s, conf, ws.zip bytes⟩
                          have hioEq : ev :: ioc = io := hio
                          rw [tracePrefix_succ_vis_inr_match (ρ := ρ) n
                            bytes rest (s, conf, ws) g hlen]
                          rw [← hioEq]
                          change (ev :: (tracePrefix n
                              (holListOracle, rest) (g (.inr bytes))).1,
                            (tracePrefix n
                              (holListOracle, rest) (g (.inr bytes))).2) =
                            if n + 1 ≤ (ev :: ioc).length then
                              ((ev :: ioc).take (n + 1), none)
                            else (ev :: ioc, some res)
                          by_cases hle : n ≤ ioc.length
                          · have hformVal :
                                tracePrefix n (holListOracle, rest) (g (.inr bytes)) =
                                  (ioc.take n, none) := by
                              simpa [hle] using hform
                            rw [hformVal]
                            have hle' : n + 1 ≤ (ev :: ioc).length := by
                              simp
                              omega
                            rw [ite_eq_left hle']
                            simp [List.take_succ_cons]
                          · have hformVal :
                                tracePrefix n (holListOracle, rest) (g (.inr bytes)) =
                                  (ioc, some res) := by
                              simpa [hle] using hform
                            rw [hformVal]
                            have hgt : ¬ (n + 1 ≤ (ev :: ioc).length) := by
                              simp
                              omega
                            rw [ite_eq_right hgt]
                    · have hne : ws.length ≠ bytes.length := hlen
                      rw [ite_eq_left hne] at hterm
                      have hmis := hvis.2.1 bytes (Ne.symm hne)
                      rw [hmis] at hterm
                      cases M0 with
                      | zero => simp [tracePrefix] at hterm
                      | succ M1 =>
                          rw [tracePrefix_succ_ret_backend] at hterm
                          obtain ⟨_, hsome⟩ :=
                            Prod.mk.injEq _ _ _ _ |>.mp hterm
                          exact False.elim
                            (hr (s, conf, ws) .failed (Option.some.inj hsome))

private theorem tracePrefix_finalFFI_formula {ρ : Type} [Nonempty ρ]
    (f : AltSemantics.FfiEvent → HolFfiOutcome → ρ)
    (res : ρ) (hres : ∃ (e0 : AltSemantics.FfiEvent) (o0 : HolFfiOutcome),
      res = f e0 o0) :
    ∀ (n : Nat)
      (t : HolDivItree (HolFfiOutcome ⊕ List (BitVec 8))
        AltSemantics.FfiEvent ρ)
      (xs : List (HolFfiOutcome ⊕ List (BitVec 8)))
      (M : Nat) (io : List HolIoEvent),
      HolFfiInvariant f t →
      tracePrefix M (holListOracle, xs) t = (io, some res) →
      tracePrefix n (holListOracle, xs) t =
        if n ≤ io.length + 1 then (io.take n, none) else (io, some res) := by
  intro n
  induction n with
  | zero =>
      intro t xs M io hInv hterm
      simp [tracePrefix]
  | succ n ih =>
      intro t xs M io hInv hterm
      cases M with
      | zero =>
          simp [tracePrefix] at hterm
      | succ M0 =>
          rcases holDivItree_cases t with ⟨r, rfl⟩ | rfl | ⟨e, g, rfl⟩
          · rw [tracePrefix_succ_ret_backend] at hterm
            obtain ⟨_, hsome⟩ := Prod.mk.injEq _ _ _ _ |>.mp hterm
            have hrEq : r = res := Option.some.inj hsome
            obtain ⟨e0, o0, hresEq⟩ := hres
            have hret := (holFfiInvariant_ret f r).mp hInv
            exact False.elim (hret e0 o0 (by rw [hrEq, hresEq]))
          · rw [tracePrefix_succ_div_backend] at hterm
            simp at hterm
          · rcases e with ⟨s, conf, ws⟩
            have hvis := (holFfiInvariant_vis f (s, conf, ws) g).mp hInv
            cases xs with
            | nil =>
                rw [tracePrefix_succ_vis_backend] at hterm
                simp only [holListOracle] at hterm
                rw [hvis.1 .diverged] at hterm
                cases M0 with
                | zero => simp [tracePrefix] at hterm
                | succ M1 =>
                    rw [tracePrefix_succ_ret_backend] at hterm
                    obtain ⟨hio, hsome⟩ :=
                      Prod.mk.injEq _ _ _ _ |>.mp hterm
                    have hresEq := Option.some.inj hsome
                    rw [← hio]
                    simp only [List.length_nil]
                    cases n with
                    | zero =>
                        have hor : holListOracle s [] conf ws =
                            .final .diverged := rfl
                        rw [tracePrefix_vis_oracle_final
                          (ρ := ρ) 0 holListOracle [] s conf ws g
                          .diverged hor]
                        rw [hvis.1 .diverged]
                        simp [tracePrefix]
                    | succ n' =>
                        have hor : holListOracle s [] conf ws =
                            .final .diverged := rfl
                        have hnot : ¬ (n' + 1 + 1 ≤ (0 : Nat) + 1) := by
                          omega
                        rw [ite_eq_right hnot]
                        rw [tracePrefix_vis_oracle_final
                          (ρ := ρ) (n' + 1) holListOracle [] s conf ws g
                          .diverged hor]
                        rw [hvis.1 .diverged]
                        rw [← hresEq]
                        exact tracePrefix_succ_ret_backend (ρ := ρ) n'
                          holListOracle [] (f (s, conf, ws) .diverged)
            | cons head rest =>
                cases head with
                | inl out =>
                    rw [tracePrefix_succ_vis_backend] at hterm
                    simp only [holListOracle] at hterm
                    rw [hvis.1 out] at hterm
                    cases M0 with
                    | zero => simp [tracePrefix] at hterm
                    | succ M1 =>
                        rw [tracePrefix_succ_ret_backend] at hterm
                        obtain ⟨hio, hsome⟩ :=
                          Prod.mk.injEq _ _ _ _ |>.mp hterm
                        have hresEq := Option.some.inj hsome
                        rw [← hio]
                        simp only [List.length_nil]
                        cases n with
                        | zero =>
                            have hor : holListOracle s (.inl out :: rest)
                                conf ws = .final out := rfl
                            rw [tracePrefix_vis_oracle_final
                              (ρ := ρ) 0 holListOracle (.inl out :: rest)
                              s conf ws g out hor]
                            rw [hvis.1 out]
                            simp [tracePrefix]
                        | succ n' =>
                            have hor : holListOracle s (.inl out :: rest)
                                conf ws = .final out := rfl
                            have hnot : ¬ (n' + 1 + 1 ≤ (0 : Nat) + 1) := by
                              omega
                            rw [ite_eq_right hnot]
                            rw [tracePrefix_vis_oracle_final
                              (ρ := ρ) (n' + 1) holListOracle
                              (.inl out :: rest) s conf ws g out hor]
                            rw [hvis.1 out]
                            rw [← hresEq]
                            exact tracePrefix_succ_ret_backend (ρ := ρ) n'
                              holListOracle (.inl out :: rest)
                              (f (s, conf, ws) out)
                | inr bytes =>
                    rw [tracePrefix_succ_vis_backend] at hterm
                    simp only [holListOracle] at hterm
                    by_cases hlen : ws.length = bytes.length
                    · have hnot : ¬ (ws.length ≠ bytes.length) := by
                        simp [hlen]
                      rw [ite_eq_right hnot] at hterm
                      cases hchild :
                          tracePrefix M0 (holListOracle, rest) (g (.inr bytes)) with
                      | mk ioc resc =>
                          rw [hchild] at hterm
                          obtain ⟨hio, hresopt⟩ :=
                            Prod.mk.injEq _ _ _ _ |>.mp hterm
                          cases hresopt
                          have hInvChild := hvis.2.2 bytes hlen.symm
                          have hform := ih (g (.inr bytes)) rest M0 ioc
                            hInvChild hchild
                          let ev : HolIoEvent :=
                            ⟨s, conf, ws.zip bytes⟩
                          have hioEq : ev :: ioc = io := hio
                          rw [tracePrefix_succ_vis_inr_match (ρ := ρ) n
                            bytes rest (s, conf, ws) g hlen]
                          rw [← hioEq]
                          change (ev :: (tracePrefix n
                              (holListOracle, rest) (g (.inr bytes))).1,
                            (tracePrefix n
                              (holListOracle, rest) (g (.inr bytes))).2) =
                            if n + 1 ≤ (ev :: ioc).length + 1 then
                              ((ev :: ioc).take (n + 1), none)
                            else (ev :: ioc, some res)
                          by_cases hle : n ≤ ioc.length + 1
                          · have hformVal :
                                tracePrefix n (holListOracle, rest) (g (.inr bytes)) =
                                  (ioc.take n, none) := by
                              simpa [hle] using hform
                            rw [hformVal]
                            have hle' : n + 1 ≤ (ev :: ioc).length + 1 := by
                              simp
                              omega
                            rw [ite_eq_left hle']
                            simp [List.take_succ_cons]
                          · have hformVal :
                                tracePrefix n (holListOracle, rest) (g (.inr bytes)) =
                                  (ioc, some res) := by
                              simpa [hle] using hform
                            rw [hformVal]
                            have hgt : ¬ (n + 1 ≤ (ev :: ioc).length + 1) := by
                              simp
                              omega
                            rw [ite_eq_right hgt]
                    · have hne : ws.length ≠ bytes.length := hlen
                      rw [ite_eq_left hne] at hterm
                      have hmis := hvis.2.1 bytes (Ne.symm hne)
                      rw [hmis] at hterm
                      cases M0 with
                      | zero => simp [tracePrefix] at hterm
                      | succ M1 =>
                          rw [tracePrefix_succ_ret_backend] at hterm
                          obtain ⟨hio, hsome⟩ :=
                            Prod.mk.injEq _ _ _ _ |>.mp hterm
                          have hresEq := Option.some.inj hsome
                          rw [← hio]
                          simp only [List.length_nil]
                          cases n with
                          | zero =>
                              rw [tracePrefix_succ_vis_inr_mismatch
                                (ρ := ρ) 0 bytes rest (s, conf, ws) g hne]
                              simp [tracePrefix]
                          | succ n' =>
                              have hnot : ¬ (n' + 1 + 1 ≤ (0 : Nat) + 1) := by
                                omega
                              rw [ite_eq_right hnot]
                              rw [tracePrefix_succ_vis_inr_mismatch
                                (ρ := ρ) (n' + 1) bytes rest
                                (s, conf, ws) g hne]
                              rw [hmis]
                              rw [← hresEq]
                              exact tracePrefix_succ_ret_backend (ρ := ρ) n'
                                holListOracle (.inr bytes :: rest)
                                (f (s, conf, ws) .failed)
private def sourceTerminalMatches (outcome : HolOutcome)
    (res : ItreeResult) : Prop :=
  match outcome with
  | .success => res = .termination
  | .resourceLimitHit => False
  | .ffiOutcome e =>
      res = .finalFFI (e.name, e.configuration, e.bytes) e.outcome

private def targetTerminalMatches (outcome : HolOutcome)
    (res : TargetItreeResult) : Prop :=
  match outcome with
  | .success => res = .termination
  | .resourceLimitHit => res = .outOfMemory
  | .ffiOutcome e =>
      res = .finalFFI (e.name, e.configuration, e.bytes) e.outcome

private theorem holTraceRel_terminate_non_rlh
    (exact : Bool) (outcome : HolOutcome) (io : List HolIoEvent)
    (xs : List (HolFfiOutcome ⊕ List (BitVec 8)))
    (src : HolDivItree (HolFfiOutcome ⊕ List (BitVec 8))
      AltSemantics.FfiEvent ItreeResult)
    (trgt : HolDivItree (HolFfiOutcome ⊕ List (BitVec 8))
      AltSemantics.FfiEvent TargetItreeResult)
    (hInvS : HolFfiInvariant ItreeResult.finalFFI src)
    (hInvT : HolFfiInvariant TargetItreeResult.finalFFI trgt)
    (hsrc : ∃ (ms : Nat) (resS : ItreeResult),
      tracePrefix ms (holListOracle, xs) src = (io, some resS) ∧
      sourceTerminalMatches outcome resS)
    (htrg : ∃ (mt : Nat) (resT : TargetItreeResult),
      tracePrefix mt (holListOracle, xs) trgt = (io, some resT) ∧
      targetTerminalMatches outcome resT)
    (n : Nat) :
    HolTraceRel exact (tracePrefix n (holListOracle, xs) src)
      (tracePrefix n (holListOracle, xs) trgt) := by
  rcases hsrc with ⟨ms, resS, hsrc, hmatchS⟩
  rcases htrg with ⟨mt, resT, htrg, hmatchT⟩
  cases outcome with
  | success =>
      simp only [sourceTerminalMatches] at hmatchS
      simp only [targetTerminalMatches] at hmatchT
      rw [hmatchS] at hsrc
      rw [hmatchT] at htrg
      have hfS := tracePrefix_closed_formula ItreeResult.finalFFI
        .termination (fun _ _ h => by cases h) n src xs ms io hInvS hsrc
      have hfT := tracePrefix_closed_formula TargetItreeResult.finalFFI
        .termination (fun _ _ h => by cases h) n trgt xs mt io hInvT htrg
      rw [hfS, hfT]
      by_cases hle : n ≤ io.length
      · simp only [ite_eq_left hle]
        exact HolTraceRel.none exact _
      · simp only [ite_eq_right hle]
        exact HolTraceRel.termination exact io
  | resourceLimitHit =>
      change False at hmatchS
      exact False.elim hmatchS
  | ffiOutcome e =>
      simp only [sourceTerminalMatches] at hmatchS
      simp only [targetTerminalMatches] at hmatchT
      let ev : AltSemantics.FfiEvent := (e.name, e.configuration, e.bytes)
      have hresS : resS = .finalFFI ev e.outcome := by
        simpa [ev] using hmatchS
      have hresT : resT = .finalFFI ev e.outcome := by
        simpa [ev] using hmatchT
      rw [hresS] at hsrc
      rw [hresT] at htrg
      have hfS := tracePrefix_finalFFI_formula ItreeResult.finalFFI
        (.finalFFI ev e.outcome) ⟨ev, e.outcome, rfl⟩ n src xs ms io
        hInvS hsrc
      have hfT := tracePrefix_finalFFI_formula TargetItreeResult.finalFFI
        (.finalFFI ev e.outcome) ⟨ev, e.outcome, rfl⟩ n trgt xs mt io
        hInvT htrg
      rw [hfS, hfT]
      by_cases hle : n ≤ io.length + 1
      · simp only [ite_eq_left hle]
        exact HolTraceRel.none exact _
      · simp only [ite_eq_right hle]
        exact HolTraceRel.finalFFI exact io ev e.outcome

private theorem holTraceRel_RLH_terminate
    (xs : List (HolFfiOutcome ⊕ List (BitVec 8)))
    (src : HolDivItree (HolFfiOutcome ⊕ List (BitVec 8))
      AltSemantics.FfiEvent ItreeResult)
    (trgt : HolDivItree (HolFfiOutcome ⊕ List (BitVec 8))
      AltSemantics.FfiEvent TargetItreeResult)
    (hInvS : HolFfiInvariant ItreeResult.finalFFI src)
    (hInvT : HolFfiInvariant TargetItreeResult.finalFFI trgt)
    (events complete : List HolIoEvent)
    (hprefix : events <+: complete)
    (hsrc : ∃ (ms : Nat) (resS : ItreeResult),
      tracePrefix ms (holListOracle, xs) src = (complete, some resS) ∧
      (resS = .termination ∨
        ∃ (e : AltSemantics.FfiEvent) (o : HolFfiOutcome),
          resS = .finalFFI e o))
    (htrg : ∃ (mt : Nat),
      tracePrefix mt (holListOracle, xs) trgt =
        (events, some .outOfMemory))
    (n : Nat) :
    HolTraceRel false (tracePrefix n (holListOracle, xs) src)
      (tracePrefix n (holListOracle, xs) trgt) := by
  rcases hsrc with ⟨ms, resS, hsrc, hshape⟩
  rcases htrg with ⟨mt, htrg⟩
  have hfT := tracePrefix_closed_formula TargetItreeResult.finalFFI
    .outOfMemory (fun _ _ h => by cases h) n trgt xs mt events hInvT htrg
  have hlenPrefix := List.IsPrefix.length_le hprefix
  rcases hshape with hres | ⟨ef, of, hres⟩
  · rw [hres] at hsrc
    have hfS := tracePrefix_closed_formula ItreeResult.finalFFI
      .termination (fun _ _ h => by cases h) n src xs ms complete hInvS hsrc
    rw [hfS, hfT]
    by_cases hle : n ≤ events.length
    · have hleC : n ≤ complete.length := le_trans hle hlenPrefix
      rw [ite_eq_left hle, ite_eq_left hleC]
      rw [take_eq_of_prefix hprefix hle]
      exact HolTraceRel.none false _
    · have hnotle : ¬ (n ≤ events.length) := hle
      have hge : events.length ≤ n := by omega
      rw [ite_eq_right hnotle]
      by_cases hleC : n ≤ complete.length
      · rw [ite_eq_left hleC]
        exact HolTraceRel.outOfMemory (complete.take n) none events
          (prefix_take_of_prefix hprefix hge)
      · rw [ite_eq_right hleC]
        exact HolTraceRel.outOfMemory complete (some .termination) events
          hprefix
  · rw [hres] at hsrc
    have hfS := tracePrefix_finalFFI_formula ItreeResult.finalFFI
      (.finalFFI ef of) ⟨ef, of, rfl⟩ n src xs ms complete hInvS hsrc
    rw [hfS, hfT]
    by_cases hle : n ≤ events.length
    · have hleC : n ≤ complete.length + 1 := by
        have : n ≤ complete.length := le_trans hle hlenPrefix
        omega
      rw [ite_eq_left hle, ite_eq_left hleC]
      rw [take_eq_of_prefix hprefix hle]
      exact HolTraceRel.none false _
    · have hnotle : ¬ (n ≤ events.length) := hle
      have hge : events.length ≤ n := by omega
      rw [ite_eq_right hnotle]
      by_cases hleC : n ≤ complete.length + 1
      · rw [ite_eq_left hleC]
        exact HolTraceRel.outOfMemory (complete.take n) none events
          (prefix_take_of_prefix hprefix hge)
      · rw [ite_eq_right hleC]
        exact HolTraceRel.outOfMemory complete (some (.finalFFI ef of))
          events hprefix

private theorem holTraceRel_RLH_diverge
    (xs : List (HolFfiOutcome ⊕ List (BitVec 8)))
    (src : HolDivItree (HolFfiOutcome ⊕ List (BitVec 8))
      AltSemantics.FfiEvent ItreeResult)
    (trgt : HolDivItree (HolFfiOutcome ⊕ List (BitVec 8))
      AltSemantics.FfiEvent TargetItreeResult)
    (hInvS : HolFfiInvariant ItreeResult.finalFFI src)
    (hInvT : HolFfiInvariant TargetItreeResult.finalFFI trgt)
    (trace : HolLList HolIoEvent) (events : List HolIoEvent)
    (hnone : ∀ m, ∃ io,
      tracePrefix m (holListOracle, xs) src = (io, none))
    (hlub : HolLList.lprefixLub (traceSet xs src) trace)
    (hevents : HolLList.lprefix (HolLList.fromList events) trace)
    (htrg : ∃ (mt : Nat),
      tracePrefix mt (holListOracle, xs) trgt =
        (events, some .outOfMemory))
    (n : Nat) :
    HolTraceRel false (tracePrefix n (holListOracle, xs) src)
      (tracePrefix n (holListOracle, xs) trgt) := by
  rcases htrg with ⟨mt, htrg⟩
  have hfT := tracePrefix_closed_formula TargetItreeResult.finalFFI
    .outOfMemory (fun _ _ h => by cases h) n trgt xs mt events hInvT htrg
  have hres := tracePrefix_none_prefix_events n xs trace events src
    hInvS hnone hlub hevents
  rw [hfT]
  rcases hres with ⟨hle, hsrc⟩ | ⟨hgt, hsrc⟩
  · rw [ite_eq_left hle, hsrc]
    exact HolTraceRel.none false _
  · rcases hsrc with ⟨io, hsrc, hpref⟩
    have hnotle : ¬ (n ≤ events.length) := by omega
    rw [ite_eq_right hnotle, hsrc]
    exact HolTraceRel.outOfMemory io none events hpref


private theorem holOutcome_resourceLimitHit_ne_success :
    HolOutcome.resourceLimitHit ≠ HolOutcome.success := by
  intro h
  cases h

private theorem holOutcome_ffiOutcome_ne_success (e : HolFinalEvent) :
    HolOutcome.ffiOutcome e ≠ HolOutcome.success := by
  intro h
  cases h

private theorem holOutcome_ffiOutcome_ne_resourceLimitHit (e : HolFinalEvent) :
    HolOutcome.ffiOutcome e ≠ HolOutcome.resourceLimitHit := by
  intro h
  cases h

private theorem sourceTerminalMatches_of_output {outcome : HolOutcome}
    {res : ItreeResult}
    (h : (if outcome = .success then res = .termination
          else ∃ (s : HolFfiName) (conf ws : List (BitVec 8))
            (f : HolFfiOutcome),
            outcome = .ffiOutcome (HolFinalEvent.mk s conf ws f) ∧
            res = .finalFFI (s, conf, ws) f)) :
    sourceTerminalMatches outcome res := by
  cases outcome with
  | success =>
      rw [ite_eq_left rfl] at h
      simpa [sourceTerminalMatches] using h
  | resourceLimitHit =>
      rw [ite_eq_right holOutcome_resourceLimitHit_ne_success] at h
      rcases h with ⟨s, conf, ws, f, hout, _⟩
      cases hout
  | ffiOutcome e =>
      rw [ite_eq_right (holOutcome_ffiOutcome_ne_success e)] at h
      rcases h with ⟨s, conf, ws, f, hout, hres⟩
      simp only [sourceTerminalMatches]
      have he : e = HolFinalEvent.mk s conf ws f := by
        injection hout
      subst e
      simpa using hres

private theorem targetTerminalMatches_of_output {outcome : HolOutcome}
    {res : TargetItreeResult}
    (h : (if outcome = .success then res = .termination
          else if outcome = .resourceLimitHit then res = .outOfMemory
          else ∃ (s : HolFfiName) (conf ws : List (BitVec 8))
            (f : HolFfiOutcome),
            outcome = .ffiOutcome (HolFinalEvent.mk s conf ws f) ∧
            res = .finalFFI (s, conf, ws) f)) :
    targetTerminalMatches outcome res := by
  cases outcome with
  | success =>
      rw [ite_eq_left rfl] at h
      simpa [targetTerminalMatches] using h
  | resourceLimitHit =>
      rw [ite_eq_right holOutcome_resourceLimitHit_ne_success] at h
      rw [ite_eq_left rfl] at h
      simpa [targetTerminalMatches] using h
  | ffiOutcome e =>
      rw [ite_eq_right (holOutcome_ffiOutcome_ne_success e)] at h
      rw [ite_eq_right
        (holOutcome_ffiOutcome_ne_resourceLimitHit e)] at h
      rcases h with ⟨s, conf, ws, f, hout, hres⟩
      simp only [targetTerminalMatches]
      have he : e = HolFinalEvent.mk s conf ws f := by
        injection hout
      subst e
      simpa using hres

private theorem itreeTerminalShape {outcome : HolOutcome} {res : ItreeResult}
    (h : (if outcome = .success then res = .termination
          else ∃ (s : HolFfiName) (conf ws : List (BitVec 8))
            (f : HolFfiOutcome),
            outcome = .ffiOutcome (HolFinalEvent.mk s conf ws f) ∧
            res = .finalFFI (s, conf, ws) f)) :
    res = .termination ∨
      ∃ (e : AltSemantics.FfiEvent) (o : HolFfiOutcome),
        res = .finalFFI e o := by
  cases outcome with
  | success =>
      rw [ite_eq_left rfl] at h
      exact Or.inl h
  | resourceLimitHit =>
      rw [ite_eq_right holOutcome_resourceLimitHit_ne_success] at h
      rcases h with ⟨s, conf, ws, f, hout, _⟩
      cases hout
  | ffiOutcome e =>
      rw [ite_eq_right (holOutcome_ffiOutcome_ne_success e)] at h
      rcases h with ⟨s, conf, ws, f, _hout, hres⟩
      exact Or.inr ⟨(s, conf, ws), f, hres⟩

private theorem semanticsDiverge_facts
    (st : State (List (HolFfiOutcome ⊕ List (BitVec 8))))
    (env : SemEnv Value) (prog : List Dec)
    (xs : List (HolFfiOutcome ⊕ List (BitVec 8)))
    (src : HolDivItree (HolFfiOutcome ⊕ List (BitVec 8))
      AltSemantics.FfiEvent ItreeResult)
    (trace : HolLList HolIoEvent)
    (hEval : st.evalState = none)
    (hffi : itreeFfi st = (holListOracle, xs))
    (htree : holItreeOf st env prog = src)
    (hEvents : st.ffi.ioEvents = [])
    (hdiv : semanticsProg st env prog (.diverge trace)) :
    (∀ m, ∃ io, tracePrefix m (holListOracle, xs) src = (io, none)) ∧
      HolLList.lprefixLub (traceSet xs src) trace := by
  have hdivIff := (itreeSemantics st env prog .success []
    trace hEval).2.1
  rcases hdivIff.mp hdiv with ⟨hnone, hlub⟩
  constructor
  · intro m
    rcases hnone m with ⟨io, hio⟩
    exact ⟨io, by simpa [hffi, htree] using hio⟩
  · have hset : (fun l : HolLList HolIoEvent =>
        ∃ io : List HolIoEvent,
          l = HolLList.fromList (st.ffi.ioEvents ++ io) ∧
          ∃ n res, tracePrefix n (itreeFfi st)
            (holItreeOf st env prog) = (io, res)) =
        traceSet xs src := by
      funext l
      apply propext
      constructor
      · rintro ⟨io, rfl, n, res, htr⟩
        exact ⟨n, res, io, by simp [hEvents],
          by simpa [hffi, htree, hEvents] using htr⟩
      · rintro ⟨n, res, io, rfl, htr⟩
        exact ⟨io, by simp [hEvents], n, res,
          by simpa [hffi, htree] using htr⟩
    simpa [hset] using hlub

private theorem machineDiverge_facts {width : Nat} [NeZero width]
    {state projection : Type}
    (mc : MachineConfig width state projection)
    (ffi : HolFfiState (List (HolFfiOutcome ⊕ List (BitVec 8))))
    (ms : state)
    (xs : List (HolFfiOutcome ⊕ List (BitVec 8)))
    (trace : HolLList HolIoEvent)
    (horacle : ffi.oracle = holListOracle)
    (hstate : ffi.ffiState = xs)
    (hEvents : ffi.ioEvents = [])
    (hdiv : machineSemHOL mc ffi ms (.diverge trace)) :
    (∀ m, ∃ io, tracePrefix m (holListOracle, xs)
        (holMachineSemItree (mc, ms)) = (io, none)) ∧
      HolLList.lprefixLub (traceSet xs (holMachineSemItree (mc, ms))) trace := by
  have hdivIff := (holItree_machine_semantics mc ffi ms .success []
    trace).2.1
  rcases hdivIff.mp hdiv with ⟨hnone, hlub⟩
  constructor
  · intro m
    rcases hnone m with ⟨io, hio⟩
    exact ⟨io, by simpa [horacle, hstate] using hio⟩
  · have hset : (fun ll : HolLList HolIoEvent =>
        ∃ io : List HolIoEvent,
          (∃ n res, tracePrefix n (ffi.oracle, ffi.ffiState)
            (holMachineSemItree (mc, ms)) = (io, res)) ∧
          HolLList.fromList (ffi.ioEvents ++ io) = ll) =
        traceSet xs (holMachineSemItree (mc, ms)) := by
      funext ll
      apply propext
      constructor
      · rintro ⟨io, ⟨n, res, htr⟩, rfl⟩
        exact ⟨n, res, io, by simp [hEvents],
          by simpa [horacle, hstate, hEvents] using htr⟩
      · rintro ⟨n, res, io, rfl, htr⟩
        exact ⟨io, ⟨n, res, by simpa [horacle, hstate] using htr⟩,
          by simp [hEvents]⟩
    simpa [hset] using hlub

/-- HOL `oracle_IMP_itree_preservation`
    (`backend_itreeProofScript.sml:310-594`).  HOL's proof is 274 lines, this
    port is 1103 lines (154 own + 949 private-helper lines, about 4.0x) because
    the trace-prefix closed formulas, all-none induction, and resource-limit
    case reductions are explicit helpers (disclosed in the manifest). -/
@[hol "cakeml/compiler/backend/proofs/backend_itreeProofScript.sml"
  "oracle_IMP_itree_preservation" 310 (words_as_type_indexed_bitvec)]
theorem holOracle_IMP_itreePreservation {width : Nat} [NeZero width]
    {state projection : Type} {σ : Type}
    (s : State σ) (P : List (BitVec 8) → Bool) (env : SemEnv Value)
    (prog : List Dec) (mc : MachineConfig width state projection) (ms : state)
    (safeForSpace : Bool)
    (h : s.evalState = none ∧
      ∀ (f : HolFfiState (List (HolFfiOutcome ⊕ List (BitVec 8)))),
        HolFfiRespectsConvention
          (holInrPredicate P) (f.oracle, f.ffiState) →
        ¬ semanticsProg (Flapjack.EvaluateProps.stateWithFfi s f)
            env prog .fail ∧
        ∀ b : HolBehaviour,
          machineSemHOL mc f ms b →
          extendWithResourceLimitPrimeHOL safeForSpace
            (semanticsProg (Flapjack.EvaluateProps.stateWithFfi s f)
              env prog) b) :
    holPrune (holInrPredicate P) safeForSpace (holItreeOf s env prog)
      (holMachineSemItree (mc, ms)) := by
  rw [← holPrune_eq_bisimilar_up_to_oom]
  unfold holBisimilarUpToOom
  intro ys hys
  have hInvS : HolFfiInvariant ItreeResult.finalFFI (holItreeOf s env prog) :=
    holFfiInvariant_itreeOf s env prog
  have hInvT : HolFfiInvariant TargetItreeResult.finalFFI
      (holMachineSemItree (mc, ms)) :=
    holFfiInvariant_machineSemItree mc ms
  refine holTraceRel_IMP_bisimilarUpToOom safeForSpace ys
    (holItreeOf s env prog) (holMachineSemItree (mc, ms))
    (holInrPredicate P) ⟨hInvS, hInvT, hys, ?_⟩
  intro n
  let st : State (List (HolFfiOutcome ⊕ List (BitVec 8))) :=
    Flapjack.EvaluateProps.stateWithFfi s (holMakeFfi ys)
  have hstEval : st.evalState = none := by
    simp [st, Flapjack.EvaluateProps.stateWithFfi, h.1]
  have hconv : HolFfiRespectsConvention (holInrPredicate P)
      ((holMakeFfi ys).oracle, (holMakeFfi ys).ffiState) := by
    simpa [holMakeFfi] using holListOracle_respectsInr ys hys
  obtain ⟨hfNoFail, hfMono⟩ := h.2 (holMakeFfi ys) hconv
  have hItreeSrc : holItreeOf st env prog = holItreeOf s env prog := by
    simp [st, Flapjack.EvaluateProps.stateWithFfi,
      holItreeOf, holDstateOf]
  have hFfiSt : itreeFfi st = (holListOracle, ys) := by
    simp [itreeFfi, st, Flapjack.EvaluateProps.stateWithFfi, holMakeFfi]
  have hEvents : st.ffi.ioEvents = [] := by
    simp [st, Flapjack.EvaluateProps.stateWithFfi, holMakeFfi]
  obtain ⟨b, hb⟩ := machineSemTotal mc (holMakeFfi ys) ms
  have hext : extendWithResourceLimitPrimeHOL safeForSpace
      (semanticsProg st env prog) b := hfMono b hb
  cases b with
  | diverge trace =>
      have hSemDiv : semanticsProg st env prog (.diverge trace) :=
        (extendWithResourceLimitPrimeHOL_diverge safeForSpace
          (semanticsProg st env prog) trace).mp hext
      have hDivS := semanticsDiverge_facts st env prog ys
        (holItreeOf s env prog) trace hstEval hFfiSt hItreeSrc hEvents hSemDiv
      have hDivT := machineDiverge_facts mc (holMakeFfi ys) ms ys trace
        rfl rfl rfl hb
      exact holTraceRel_all_none safeForSpace n trace ys
        (holItreeOf s env prog) (holMachineSemItree (mc, ms))
        hInvS hInvT hDivS.1 hDivT.1 hDivS.2 hDivT.2
  | terminate outcome ioList =>
      by_cases hRLH : outcome = .resourceLimitHit
      · subst outcome
        have hRLHNo : ¬ semanticsProg st env prog
            (.terminate .resourceLimitHit ioList) := by
          intro hSem
          have hterm := (itreeSemantics st env prog .resourceLimitHit
            ioList HolLList.lnil hstEval).1.mp hSem
          rcases hterm with ⟨ns, ioS, resS, _htr, _hio, hif⟩
          rw [ite_eq_right holOutcome_resourceLimitHit_ne_success] at hif
          rcases hif with ⟨ss, conf, ws, f, hout, _⟩
          cases hout
        have htrgOut : ∃ mt : Nat, tracePrefix mt (holListOracle, ys)
            (holMachineSemItree (mc, ms)) =
              (ioList, some .outOfMemory) := by
          have hmach := (holItree_machine_semantics mc (holMakeFfi ys) ms
            .resourceLimitHit ioList HolLList.lnil).1.mp hb
          rcases hmach with ⟨mt, ioT, resT, htrT, hioT, hifT⟩
          rw [ite_eq_right holOutcome_resourceLimitHit_ne_success] at hifT
          rw [ite_eq_left rfl] at hifT
          have hioT' : ioList = ioT := by
            simpa [holMakeFfi] using hioT
          have htrT' : tracePrefix mt (holListOracle, ys)
              (holMachineSemItree (mc, ms)) =
                (ioList, some .outOfMemory) := by
            have h' := htrT
            simp only [holMakeFfi] at h'
            rw [← hioT', hifT] at h'
            exact h'
          exact ⟨mt, htrT'⟩
        cases safeForSpace with
        | true =>
            have hSem : semanticsProg st env prog
                (.terminate .resourceLimitHit ioList) := by
              simpa [extendWithResourceLimitPrimeHOL] using hext
            exact False.elim (hRLHNo hSem)
        | false =>
            have hext' : extendWithResourceLimitHOL
                (semanticsProg st env prog)
                (.terminate .resourceLimitHit ioList) := by
              simpa [extendWithResourceLimitPrimeHOL] using hext
            simp only [extendWithResourceLimitHOL] at hext'
            rcases hext' with hdirect |
              ⟨events, outcomeS, complete, hresult, hsrcBeh, hprefix⟩ |
              ⟨events, trace, hresult, hsrcBeh, hevents⟩
            · exact False.elim (hRLHNo hdirect)
            · have hev : events = ioList := by
                injection hresult with _ hev
                exact hev.symm
              subst events
              have hsrc := (itreeSemantics st env prog outcomeS complete
                HolLList.lnil hstEval).1.mp hsrcBeh
              rcases hsrc with ⟨ns, ioS, resS, htrS, hioS, hifS⟩
              have hioS' : complete = ioS := by
                simpa [st, Flapjack.EvaluateProps.stateWithFfi,
                  holMakeFfi] using hioS
              have htrS' : tracePrefix ns (holListOracle, ys)
                  (holItreeOf s env prog) = (complete, some resS) := by
                have h' := htrS
                rw [hFfiSt, hItreeSrc, ← hioS'] at h'
                exact h'
              have hshapeS := itreeTerminalShape hifS
              exact holTraceRel_RLH_terminate ys (holItreeOf s env prog)
                (holMachineSemItree (mc, ms)) hInvS hInvT ioList complete
                hprefix ⟨ns, resS, htrS', hshapeS⟩ htrgOut n
            · have hev : events = ioList := by
                injection hresult with _ hev
                exact hev.symm
              subst events
              have hDivS := semanticsDiverge_facts st env prog ys
                (holItreeOf s env prog) trace hstEval hFfiSt hItreeSrc
                hEvents hsrcBeh
              exact holTraceRel_RLH_diverge ys (holItreeOf s env prog)
                (holMachineSemItree (mc, ms)) hInvS hInvT trace ioList
                hDivS.1 hDivS.2 hevents htrgOut n
      · have hSemTerm : semanticsProg st env prog
            (.terminate outcome ioList) :=
          extendWithResourceLimitPrimeHOL_terminate_ne_rlh safeForSpace
            (semanticsProg st env prog) outcome ioList hRLH hext
        have hsrc := (itreeSemantics st env prog outcome ioList
          HolLList.lnil hstEval).1.mp hSemTerm
        rcases hsrc with ⟨ns, ioS, resS, htrS, hioS, hifS⟩
        have hioS' : ioList = ioS := by
          simpa [st, Flapjack.EvaluateProps.stateWithFfi,
            holMakeFfi] using hioS
        have htrS' : tracePrefix ns (holListOracle, ys)
            (holItreeOf s env prog) = (ioList, some resS) := by
          have h' := htrS
          rw [hFfiSt, hItreeSrc, ← hioS'] at h'
          exact h'
        have hsrcMatch := sourceTerminalMatches_of_output hifS
        have hmach := (holItree_machine_semantics mc (holMakeFfi ys) ms
          outcome ioList HolLList.lnil).1.mp hb
        rcases hmach with ⟨nt, ioT, resT, htrT, hioT, hifT⟩
        have hioT' : ioList = ioT := by
          simpa [holMakeFfi] using hioT
        have htrT' : tracePrefix nt (holListOracle, ys)
            (holMachineSemItree (mc, ms)) = (ioList, some resT) := by
          have h' := htrT
          simp only [holMakeFfi] at h'
          rw [← hioT'] at h'
          exact h'
        have htrgMatch := targetTerminalMatches_of_output hifT
        exact holTraceRel_terminate_non_rlh safeForSpace outcome ioList ys
          (holItreeOf s env prog) (holMachineSemItree (mc, ms))
          hInvS hInvT ⟨ns, resS, htrS', hsrcMatch⟩
          ⟨nt, resT, htrT', htrgMatch⟩ n
  | fail =>
      have hSemFail : semanticsProg st env prog .fail :=
        (extendWithResourceLimitPrimeHOL_fail safeForSpace
          (semanticsProg st env prog)).mp hext
      exact False.elim (hfNoFail hSemFail)

end Flapjack.Compiler.Backend.Proofs
