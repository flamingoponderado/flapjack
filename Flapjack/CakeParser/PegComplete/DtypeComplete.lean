module

public import Flapjack.CakeParser.PegComplete.CompletenessBasic
public import Flapjack.CakeParser.PegSimp

@[expose] public section

/-! Counterpart for `dtype_complete` in `pegCompleteScript.sml`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

private abbrev TK :
    Token × Locs → Flapjack.Misc.Grammar.Symbol Token Nonterminal × Locs :=
  Prod.map Symbol.tok id

private theorem TK_injective : Function.Injective TK := by
  intro a b h
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [TK, Prod.map, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  cases h1
  cases h2
  rfl

/-- Unfold a successful `nDType` parse into its `nTbase` parse, the raw
    `nTyOp` repetition list, and the tree construction equation. -/
private theorem dtype_parse_parts
    {i0 i : List (Token × Locs)} {apt : PT}
    {eo : Option (Locs × List HolChar)}
    (h : PegEval cmlPEG (i0, .nt (mkNT .nDType) id) (.success i [apt] eo)) :
    ∃ (rh : List PT) (i1 : List (Token × Locs))
      (eo1 : Option (Locs × List HolChar))
      (l : List (List PT)) (err : Locs × List HolChar),
      PegEval cmlPEG (i0, .nt (mkNT .nTbase) id) (.success i1 rh eo1) ∧
      PegEvalList cmlPEG (i1, .nt (mkNT .nTyOp) id) (i, l, err) ∧
      ∃ (hd : PT) (tl : List PT),
        rh ++ List.flatten l = hd :: tl ∧
        apt = tl.foldl (fun a b => mkNd (mkNT .nDType) [a, b])
          (mkNd (mkNT .nDType) [hd]) := by
  have hrule := peg_nt_rule_eval cmlPEG_rules_nDType h
  rw [nDTypeRule_unfold] at hrule
  rw [pegEval_seqlCml_cons_some] at hrule
  obtain ⟨i1, rh, rt, eo1, htb, htail, hres⟩ := hrule
  rw [peg_seql_single_success_iff] at htail
  obtain ⟨i2, r1, eo2, hrpt, hi2, hrt, -⟩ := htail
  rw [peg_rpt_success_iff] at hrpt
  obtain ⟨l, err, hlist, hr1, -⟩ := hrpt
  subst hi2
  rw [hrt, hr1] at hres
  simp only [id_eq] at hres
  cases hfl : rh ++ List.flatten l with
  | nil =>
    rw [hfl] at hres
    simp at hres
  | cons hd tl =>
    rw [hfl] at hres
    refine ⟨rh, i1, eo1, l, err, htb, hlist, hd, tl, hfl, ?_⟩
    simpa using hres

/-- Original `dtype_complete` (`pegCompleteScript.sml:1769`): completeness for
    the `nDType` type spine.  Length note: HOL is 122 lines from the Theorem
    line through QED; this file is 400 lines including the `dtype_parse_parts`
    and `TK_injective` helpers, plus the shared `CompletenessBasic` module
    (141 lines), 541 lines total, about 4.4x HOL and disclosed per Q27. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "dtype_complete"]
theorem dtype_complete (master : List (Token × Locs))
    (h : (∀ (pt' : PT) (pfx' : List (Token × Locs))
        (sfx' : List (Token × Locs)) (N : Nonterminal),
      pfx'.length < master.length ∧ validLptree cmlG pt' ∧
      mkNT N ∈ cmlPEG.rules.dom ∧
      treeHead pt' = .nt (mkNT N) ∧
      realFringe pt' = pfx'.map (Prod.map Symbol.tok id) ∧
      (sfx' ≠ [] → (holHd sfx').1 ∈ stoppers N) →
      ∃ eo : Option (Locs × List HolChar),
        PegEval cmlPEG (pfx' ++ sfx', .nt (mkNT N) id)
          (.success sfx' [pt'] eo)) ∧
    (∀ (pt' : PT) (sfx' : List (Token × Locs)),
      validLptree cmlG pt' ∧ treeHead pt' = .nt (mkNT .nTbase) ∧
      realFringe pt' = master.map (Prod.map Symbol.tok id) ∧
      (sfx' ≠ [] → (holHd sfx').1 ∈ stoppers .nEbase) →
      ∃ eo : Option (Locs × List HolChar),
        PegEval cmlPEG (master ++ sfx', .nt (mkNT .nTbase) id)
          (.success sfx' [pt'] eo))) :
    ∀ (pfx : List (Token × Locs)) (apt : PT) (sfx : List (Token × Locs)),
      pfx <:+ master ∧ validLptree cmlG apt ∧
      treeHead apt = .nt (mkNT .nDType) ∧
      realFringe apt = pfx.map (Prod.map Symbol.tok id) ∧
      (sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nDType) →
      ∃ eo : Option (Locs × List HolChar),
        PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nDType) id)
          (.success sfx [apt] eo) := by
  obtain ⟨hstep, hbase⟩ := h
  have key : ∀ (n : Nat) (pfx : List (Token × Locs)) (apt : PT)
      (sfx : List (Token × Locs)), pfx.length = n →
      pfx <:+ master ∧ validLptree cmlG apt ∧
      treeHead apt = .nt (mkNT .nDType) ∧
      realFringe apt = pfx.map TK ∧
      (sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nDType) →
      ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nDType) id)
        (.success sfx [apt] eo) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro pfx apt sfx hlen hprem
      obtain ⟨hprefix, hvalid, hhead, hfringe, hstop⟩ := hprem
      obtain ⟨subs, hapt⟩ := treeHead_nt_mkNode apt .nDType pfx
        ⟨hhead, hvalid, hfringe⟩
      subst apt
      rw [validLptree_mkNd] at hvalid
      obtain ⟨⟨prods, hlook, hprod⟩, hchildren⟩ := hvalid
      rw [cmlG_lookup_DType] at hlook
      obtain rfl := Option.some.inj hlook
      rw [realFringe_mkNd] at hfringe
      have hprod' : subs.map treeHead =
          [.nt (mkNT .nDType), .nt (mkNT .nTyOp)] ∨
          subs.map treeHead = [.nt (mkNT .nTbase)] := by
        simpa using hprod
      rcases subs with _ | ⟨x, rest1⟩
      · simp at hprod'
      rcases rest1 with _ | ⟨y, rest2⟩
      · simp only [List.map_cons, List.map_nil] at hprod'
        rcases hprod' with hA | hB
        · simp at hA
        · simp only [List.cons.injEq] at hB
          obtain ⟨hheadx, -⟩ := hB
          have hvalidx : validLptree cmlG x := hchildren x (by simp)
          have hfringex : realFringe x = pfx.map TK := by
            simpa using hfringe
          have hmemTyOp : (.nt (mkNT .nTyOp) id) ∈ Gexprs cmlPEG := by ntsMem
          have htb : ∃ eoTb, PegEval cmlPEG (pfx ++ sfx,
              .nt (mkNT .nTbase) id) (.success sfx [x] eoTb) := by
            by_cases hlt : pfx.length < master.length
            · have hdom : mkNT .nTbase ∈ cmlPEG.rules.dom := by
                rw [FDOM_cmlPEG]
                simp
              exact hstep x pfx sfx .nTbase
                ⟨hlt, hvalidx, hdom, hheadx, hfringex,
                  fun _ => by simp [stoppers]⟩
            · have hpfx_le : pfx.length ≤ master.length := by
                obtain ⟨tail, htail⟩ := hprefix
                rw [← htail, List.length_append]
                omega
              obtain ⟨tail, htail⟩ := hprefix
              have hl := congrArg List.length htail
              simp only [List.length_append] at hl
              have htail0 : tail = [] :=
                List.eq_nil_of_length_eq_zero (by omega)
              have hpfxMaster : pfx = master := by
                subst htail0
                simpa using htail
              have hfrm : realFringe x = master.map TK := by
                rw [← hpfxMaster]
                exact hfringex
              obtain ⟨eoTb, hpe⟩ := hbase x sfx
                ⟨hvalidx, hheadx, hfrm, fun _ => by simp [stoppers]⟩
              refine ⟨eoTb, ?_⟩
              rw [← hpfxMaster] at hpe
              exact hpe
          obtain ⟨eoTb, htbpe⟩ := htb
          have hnot : sfx ≠ [] →
              (holHd sfx).1 ∉ firstSet cmlG [.nt (mkNT .nTyOp)] := by
            intro hne hmem
            have hk := hstop hne
            simp only [stoppers, Set.mem_sdiff, Set.mem_univ, true_and] at hk
            exact hk hmem
          obtain ⟨fl, fe, hfail⟩ :=
            nt_failure_of_notin .nTyOp notPeg0_nTyOp hmemTyOp sfx hnot
          have hlistNil : PegEvalList cmlPEG (sfx, .nt (mkNT .nTyOp) id)
              (sfx, [], (fl, fe)) :=
            PegEvalList.listNil (.nt (mkNT .nTyOp) id) sfx fl fe hfail
          have hrpt : PegEval cmlPEG (sfx, .rpt (pnt .nTyOp) List.flatten)
              (.success sfx [] (some (fl, fe))) := by
            have := peg_rpt_success_of_list cmlPEG
              (.nt (mkNT .nTyOp) id) List.flatten hlistNil
            simpa [pnt] using this
          have htailSeql : PegEval cmlPEG
              (sfx, seqlCml [.rpt (pnt .nTyOp) List.flatten] id)
              (.success sfx [] none) := by
            have := peg_seql_single_success cmlPEG
              (.rpt (pnt .nTyOp) List.flatten) id hrpt
            simpa [pnt] using this
          have hseql := peg_seql_cons_success cmlPEG (pnt .nTbase)
            [.rpt (pnt .nTyOp) List.flatten]
            (fun subs : List PT => match subs with
              | [] => []
              | h :: t => [List.foldl (fun a b => mkNd (mkNT .nDType) [a, b])
                  (mkNd (mkNT .nDType) [h]) t])
            htbpe htailSeql
          exact ⟨none, peg_nt_of_rule cmlPEG_rules_nDType (by
            rw [nDTypeRule_unfold]
            exact hseql)⟩
      · have hsubsmap : (treeHead x) :: (treeHead y) :: rest2.map treeHead =
            [.nt (mkNT .nDType), .nt (mkNT .nTyOp)] ∨
            (treeHead x) :: (treeHead y) :: rest2.map treeHead =
            [.nt (mkNT .nTbase)] := by
          simpa [List.map_cons] using hprod'
        have hrest2_nil : rest2 = [] := by
          rcases hsubsmap with hA | hB
          · have hl := congrArg List.length hA
            simp only [List.length_cons, List.length_map, List.length_nil] at hl
            apply List.eq_nil_of_length_eq_zero
            omega
          · have hl := congrArg List.length hB
            simp only [List.length_cons, List.length_map, List.length_nil] at hl
            omega
        subst rest2
        rcases hsubsmap with hA | hB
        · simp only [List.map_nil, List.cons.injEq, and_true] at hA
          obtain ⟨hheadx, hheady⟩ := hA
          have hvalidx : validLptree cmlG x := hchildren x (by simp)
          have hvalidy : validLptree cmlG y := hchildren y (by simp)
          have hfringeApp : realFringe x ++ realFringe y = pfx.map TK := by
            simpa using hfringe
          obtain ⟨pf, bf, hpfx, hfrx, hfry⟩ :=
            map_eq_append_split TK pfx (realFringe x) (realFringe y)
              hfringeApp.symm
          obtain ⟨pt', bpt', hpt'valid, hbpt'valid, hleftvalid, hlefthead,
            hpt'head, hbpt'head, hfrjoin, hleftLoc, hrightLoc, hreassoc⟩ :=
            dtype_reassociated x y pf bf
              ⟨hvalidx, hheadx, hfrx.symm, hvalidy, hheady, hfry.symm⟩
          have hfrjoin' : pfx.map TK =
              realFringe bpt' ++ realFringe pt' := by
            rw [hpfx]
            exact hfrjoin.symm
          obtain ⟨bf', af', hpfx', hbf', haf'⟩ :=
            map_eq_append_split TK pfx (realFringe bpt') (realFringe pt')
              hfrjoin'
          have hbpt'_pos : 0 < (realFringe bpt').length :=
            rfringe_length_not_nullable cmlG (.nt (mkNT .nTbase)) bpt'
              not_nullable_Tbase hbpt'head hbpt'valid
          have hbf'_pos : 0 < bf'.length := by
            rw [← List.length_map (f := TK), hbf']
            exact hbpt'_pos
          have hpt'_pos : 0 < (realFringe pt').length :=
            rfringe_length_not_nullable cmlG (.nt (mkNT .nDType)) pt'
              not_nullable_DType hpt'head hpt'valid
          have haf'_pos : 0 < af'.length := by
            rw [← List.length_map (f := TK), haf']
            exact hpt'_pos
          have haf'_lt_pfx : af'.length < pfx.length := by
            have hl := congrArg List.length hpfx'
            rw [List.length_append] at hl
            omega
          have hpfx_le_master : pfx.length ≤ master.length := by
            obtain ⟨tail, htail⟩ := hprefix
            rw [← htail, List.length_append]
            omega
          have haf'_suffix : af' <:+ master := by
            obtain ⟨tail, htail⟩ := hprefix
            refine ⟨tail ++ bf', ?_⟩
            rw [List.append_assoc, ← hpfx', htail]
          obtain ⟨eo0, hpt'pe⟩ := ih af'.length (by omega) af' pt' sfx rfl
            ⟨haf'_suffix, hpt'valid, hpt'head, haf'.symm, hstop⟩
          obtain ⟨rh, i1, eo1, l, err, htb2, hlist2, hd, tl,
            hcombine, hpt'eq⟩ := dtype_parse_parts hpt'pe
          obtain ⟨bpt2, hrh, hheadb2, hvalidb2, hsound2⟩ :=
            peg_sound (mkNT .nTbase) (af' ++ sfx) i1 rh eo1 htb2
          rw [hrh] at hcombine htb2
          simp only [List.singleton_append, List.cons.injEq] at hcombine
          obtain ⟨hhd, htl⟩ := hcombine
          rw [← hhd, ← htl] at hpt'eq
          obtain ⟨pf2, rest2, hio2, hpf2, hrest2⟩ :=
            map_eq_append_split TK (af' ++ sfx) (realFringe bpt2)
              (i1.map TK) hsound2
          obtain ⟨subs2, hbpt2⟩ := treeHead_nt_mkNode bpt2 .nTbase pf2
            ⟨hheadb2, hvalidb2, hpf2.symm⟩
          have hleftb2 : leftmostGen bpt2 = leftmostGen pt' := by
            rw [hpt'eq, leftmostGen_foldl, leftmostGen_mkNd_DType_single]
          have hvalidT := hvalidb2
          rw [hbpt2, validLptree_mkNd] at hvalidT
          obtain ⟨⟨prodsT, hlookT, hprodT⟩, hchildrenT⟩ := hvalidT
          rw [cmlG_lookup_Tbase] at hlookT
          obtain rfl := Option.some.inj hlookT
          rcases subs2 with _ | ⟨s0, srest⟩
          · simp at hprodT
          · have hleftb2s : s0 = leftmostGen pt' := by
              have h := hleftb2
              rw [hbpt2] at h
              simpa [leftmostGen, mkNd, holHd] using h
            have hs0head : treeHead s0 = .nt (mkNT .nTyOp) := by
              rw [hleftb2s]
              exact hlefthead
            rcases hprodT with ⟨m, hm⟩ | hm | hm | hm
            · simp only [List.map_cons, List.cons.injEq] at hm
              rw [hs0head] at hm
              simp at hm
            · simp only [List.map_cons, List.cons.injEq] at hm
              obtain ⟨hfirst, hrest⟩ := hm
              have hsrest : srest = [] := by
                cases srest with
                | nil => rfl
                | cons _ _ => simp at hrest
              have hs0valid : validLptree cmlG s0 := hchildrenT s0 (by simp)
              have hbpt2' : bpt2 = mkNd (mkNT .nTbase) [s0] := by
                rw [hbpt2, hsrest]
              have hrest2_eq : rest2 = i1 := by
                exact (List.map_inj_right TK_injective).mp hrest2
              have hsuf_sfx : sfx <:+ i1 :=
                (peg_eval_suffix cmlPEG).2.2 i1 (.nt (mkNT .nTyOp) id)
                  sfx l err hlist2
              have hpf2_lt_master : pf2.length < master.length := by
                obtain ⟨t, ht⟩ := hsuf_sfx
                have hright : af' ++ sfx = (pf2 ++ t) ++ sfx := by
                  rw [hio2, hrest2_eq, ← ht, List.append_assoc]
                have hcancel : af' = pf2 ++ t :=
                  List.append_inj_left' hright rfl
                have : pf2.length ≤ af'.length := by
                  rw [hcancel, List.length_append]
                  omega
                omega
              have hfr_s0 : realFringe s0 = pf2.map TK := by
                have hfrb2 : realFringe bpt2 = realFringe s0 := by
                  rw [hbpt2', realFringe_mkNd]
                  simp
                rw [← hfrb2, ← hpf2]
              have hdom : mkNT .nTyOp ∈ cmlPEG.rules.dom := by
                rw [FDOM_cmlPEG]
                simp
              obtain ⟨eoT, htyOpp0⟩ := hstep s0 pf2 i1 .nTyOp
                ⟨hpf2_lt_master, hs0valid, hdom, hs0head, hfr_s0,
                  fun _ => by simp [stoppers]⟩
              have hioc : pf2 ++ i1 = af' ++ sfx := by
                rw [← hrest2_eq]
                exact hio2.symm
              rw [hioc] at htyOpp0
              have hlistCons : PegEvalList cmlPEG
                  (af' ++ sfx, .nt (mkNT .nTyOp) id)
                  (sfx, [s0] :: l, err) :=
                PegEvalList.listCons (.nt (mkNT .nTyOp) id) eoT err
                  (af' ++ sfx) i1 sfx [s0] l htyOpp0 hlist2
              have hrptOuter : PegEval cmlPEG
                  (af' ++ sfx, .rpt (pnt .nTyOp) List.flatten)
                  (.success sfx (List.flatten ([s0] :: l)) (some err)) :=
                peg_rpt_success_of_list cmlPEG
                  (.nt (mkNT .nTyOp) id) List.flatten hlistCons
              have htailOuter : PegEval cmlPEG
                  (af' ++ sfx, seqlCml [.rpt (pnt .nTyOp) List.flatten] id)
                  (.success sfx (List.flatten ([s0] :: l)) none) :=
                peg_seql_single_success cmlPEG
                  (.rpt (pnt .nTyOp) List.flatten) id hrptOuter
              have hbf'_lt_master : bf'.length < master.length := by
                have hl := congrArg List.length hpfx'
                rw [List.length_append] at hl
                omega
              have hdomT : mkNT .nTbase ∈ cmlPEG.rules.dom := by
                rw [FDOM_cmlPEG]
                simp
              obtain ⟨eoB, htbOuter0⟩ := hstep bpt' bf' (af' ++ sfx) .nTbase
                ⟨hbf'_lt_master, hbpt'valid, hdomT, hbpt'head, hbf'.symm,
                  fun _ => by simp [stoppers]⟩
              have htbOuter : PegEval cmlPEG (pfx ++ sfx,
                  .nt (mkNT .nTbase) id)
                  (.success (af' ++ sfx) [bpt'] eoB) := by
                have heq : bf' ++ (af' ++ sfx) = pfx ++ sfx := by
                  rw [← List.append_assoc, ← hpfx']
                rwa [heq] at htbOuter0
              have hpt'eq'' : pt' = (List.flatten l).foldl
                  (fun a b => mkNd (mkNT .nDType) [a, b])
                  (mkNd (mkNT .nDType) [mkNd (mkNT .nTbase) [s0]]) := by
                rw [hpt'eq, hbpt2']
              have hrecon : (List.flatten l).foldl
                  (fun a b => mkNd (mkNT .nDType) [a, b])
                  (mkNd (mkNT .nDType)
                    [mkNd (mkNT .nDType) [bpt'], s0]) =
                  leftInsert2Gen bpt' pt' := by
                rw [hpt'eq'', leftInsert2Gen_foldl,
                  leftInsert2Gen_mkNd_DType bpt' (mkNT .nTbase) s0]
              have haptEq : mkNd (mkNT .nDType) [x, y] =
                  (List.flatten l).foldl
                    (fun a b => mkNd (mkNT .nDType) [a, b])
                    (mkNd (mkNT .nDType)
                      [mkNd (mkNT .nDType) [bpt'], s0]) := by
                rw [hreassoc]
                exact hrecon.symm
              have hseql := peg_seql_cons_success cmlPEG (pnt .nTbase)
                [.rpt (pnt .nTyOp) List.flatten]
                (fun subs : List PT => match subs with
                  | [] => []
                  | h :: t => [List.foldl
                      (fun a b => mkNd (mkNT .nDType) [a, b])
                      (mkNd (mkNT .nDType) [h]) t])
                htbOuter htailOuter
              have hseql' := hseql
              simp only [List.flatten] at hseql'
              exact ⟨none, peg_nt_of_rule cmlPEG_rules_nDType (by
                rw [nDTypeRule_unfold, haptEq]
                exact hseql')⟩
            · simp only [List.map_cons, List.cons.injEq] at hm
              rw [hs0head] at hm
              simp at hm
            · simp only [List.map_cons, List.cons.injEq] at hm
              rw [hs0head] at hm
              simp at hm
        · simp at hB
  intro pfx apt sfx hprem
  exact key pfx.length pfx apt sfx rfl hprem

end Flapjack.CakeParser
