module

public import Flapjack.CakeParser.PegComplete.CompletenessBasic
public import Flapjack.CakeParser.PegSimp

@[expose] public section

/-! Counterpart for `eapp_complete` in `pegCompleteScript.sml`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

private abbrev TK :
    Token × Locs → Flapjack.Misc.Grammar.Symbol Token Nonterminal × Locs :=
  Prod.map Symbol.tok id

/-- Unfold a successful `nEapp` parse into its `nEbase` parse, the raw
    `nEbase` repetition list, and the tree construction equation. -/
private theorem eapp_parse_parts
    {i0 i : List (Token × Locs)} {apt : PT}
    {eo : Option (Locs × List HolChar)}
    (h : PegEval cmlPEG (i0, .nt (mkNT .nEapp) id) (.success i [apt] eo)) :
    ∃ (rh : List PT) (i1 : List (Token × Locs))
      (eo1 : Option (Locs × List HolChar))
      (l : List (List PT)) (err : Locs × List HolChar),
      PegEval cmlPEG (i0, .nt (mkNT .nEbase) id) (.success i1 rh eo1) ∧
      PegEvalList cmlPEG (i1, .nt (mkNT .nEbase) id) (i, l, err) ∧
      ∃ (hd : PT) (tl : List PT),
        rh ++ List.flatten l = hd :: tl ∧
        apt = tl.foldl (fun a b => mkNd (mkNT .nEapp) [a, b])
          (mkNd (mkNT .nEapp) [hd]) := by
  have hrule := peg_nt_rule_eval cmlPEG_rules_nEapp h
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

/-- Original `eapp_complete` (`pegCompleteScript.sml:907`): completeness for
    the `nEapp` application spine.  Length note: HOL is 88 lines from the
    Theorem line through QED; this file is 320 lines including the
    `eapp_parse_parts` helper, plus the shared `CompletenessBasic` module
    (141 lines), 461 lines total, about 5.2x HOL and disclosed per Q27. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "eapp_complete"]
theorem eapp_complete (master : List (Token × Locs))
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
      validLptree cmlG pt' ∧ treeHead pt' = .nt (mkNT .nEbase) ∧
      realFringe pt' = master.map (Prod.map Symbol.tok id) ∧
      (sfx' ≠ [] → (holHd sfx').1 ∈ stoppers .nEbase) →
      ∃ eo : Option (Locs × List HolChar),
        PegEval cmlPEG (master ++ sfx', .nt (mkNT .nEbase) id)
          (.success sfx' [pt'] eo))) :
    ∀ (pfx : List (Token × Locs)) (apt : PT) (sfx : List (Token × Locs)),
      pfx <:+ master ∧ validLptree cmlG apt ∧
      treeHead apt = .nt (mkNT .nEapp) ∧
      realFringe apt = pfx.map (Prod.map Symbol.tok id) ∧
      (sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nEapp) →
      ∃ eo : Option (Locs × List HolChar),
        PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nEapp) id)
          (.success sfx [apt] eo) := by
  obtain ⟨hstep, hbase⟩ := h
  have hnotEbase : ¬ nullable cmlG [.nt (mkNT .nEbase)] := by
    simpa [nullableNT] using not_nullable_Ebase
  have hnotEapp : ¬ nullable cmlG [.nt (mkNT .nEapp)] := by
    simpa [nullableNT] using not_nullable_Eapp
  have key : ∀ (n : Nat) (pfx : List (Token × Locs)) (apt : PT)
      (sfx : List (Token × Locs)), pfx.length = n →
      pfx <:+ master ∧ validLptree cmlG apt ∧
      treeHead apt = .nt (mkNT .nEapp) ∧
      realFringe apt = pfx.map TK ∧
      (sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nEapp) →
      ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nEapp) id)
        (.success sfx [apt] eo) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro pfx apt sfx hlen hprem
      obtain ⟨hprefix, hvalid, hhead, hfringe, hstop⟩ := hprem
      obtain ⟨subs, hapt⟩ := treeHead_nt_mkNode apt .nEapp pfx
        ⟨hhead, hvalid, hfringe⟩
      subst apt
      rw [validLptree_mkNd] at hvalid
      obtain ⟨⟨prods, hlook, hprod⟩, hchildren⟩ := hvalid
      rw [cmlG_lookup_Eapp] at hlook
      obtain rfl := Option.some.inj hlook
      rw [realFringe_mkNd] at hfringe
      have hprod' : subs.map treeHead =
          [.nt (mkNT .nEapp), .nt (mkNT .nEbase)] ∨
          subs.map treeHead = [.nt (mkNT .nEbase)] := by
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
          have hmemEbase : (.nt (mkNT .nEbase) id) ∈ Gexprs cmlPEG := by ntsMem
          have htb : ∃ eoTb, PegEval cmlPEG (pfx ++ sfx,
              .nt (mkNT .nEbase) id) (.success sfx [x] eoTb) := by
            by_cases hlt : pfx.length < master.length
            · have hdom : mkNT .nEbase ∈ cmlPEG.rules.dom := by
                rw [FDOM_cmlPEG]
                simp
              exact hstep x pfx sfx .nEbase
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
              (holHd sfx).1 ∉ firstSet cmlG [.nt (mkNT .nEbase)] := by
            intro hne hmem
            have hk := hstop hne
            simp only [stoppers, Set.mem_sdiff, Set.mem_univ, true_and] at hk
            exact hk hmem
          obtain ⟨fl, fe, hfail⟩ :=
            nt_failure_of_notin .nEbase notPeg0_nEbase hmemEbase sfx hnot
          have hlistNil : PegEvalList cmlPEG (sfx, .nt (mkNT .nEbase) id)
              (sfx, [], (fl, fe)) :=
            PegEvalList.listNil (.nt (mkNT .nEbase) id) sfx fl fe hfail
          have hrpt : PegEval cmlPEG (sfx, .rpt (pnt .nEbase) List.flatten)
              (.success sfx [] (some (fl, fe))) := by
            have := peg_rpt_success_of_list cmlPEG
              (.nt (mkNT .nEbase) id) List.flatten hlistNil
            simpa [pnt] using this
          have htailSeql : PegEval cmlPEG
              (sfx, seqlCml [.rpt (pnt .nEbase) List.flatten] id)
              (.success sfx [] none) := by
            have := peg_seql_single_success cmlPEG
              (.rpt (pnt .nEbase) List.flatten) id hrpt
            simpa [pnt] using this
          have hseql := peg_seql_cons_success cmlPEG (pnt .nEbase)
            [.rpt (pnt .nEbase) List.flatten]
            (fun subs : List PT => match subs with
              | [] => []
              | h :: t => [List.foldl (fun a b => mkNd (mkNT .nEapp) [a, b])
                  (mkNd (mkNT .nEapp) [h]) t])
            htbpe htailSeql
          exact ⟨none, peg_nt_of_rule cmlPEG_rules_nEapp hseql⟩
      · have hsubsmap : (treeHead x) :: (treeHead y) :: rest2.map treeHead =
            [.nt (mkNT .nEapp), .nt (mkNT .nEbase)] ∨
            (treeHead x) :: (treeHead y) :: rest2.map treeHead =
            [.nt (mkNT .nEbase)] := by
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
          obtain ⟨pt', bpt', hpt'valid, hbpt'valid, hleftLoc, hrightLoc,
            hpt'head, hbpt'head, hfrjoin, hreassoc⟩ :=
            eapp_reassociated x y pf bf
              ⟨hvalidx, hheadx, hfrx.symm, hvalidy, hheady, hfry.symm⟩
          have hfrjoin' : pfx.map TK =
              realFringe bpt' ++ realFringe pt' := by
            rw [hpfx]
            exact hfrjoin.symm
          obtain ⟨bf', af', hpfx', hbf', haf'⟩ :=
            map_eq_append_split TK pfx (realFringe bpt') (realFringe pt')
              hfrjoin'
          have hbpt'_pos : 0 < (realFringe bpt').length :=
            rfringe_length_not_nullable cmlG (.nt (mkNT .nEbase)) bpt'
              hnotEbase hbpt'head hbpt'valid
          have hbf'_pos : 0 < bf'.length := by
            rw [← List.length_map (f := TK), hbf']
            exact hbpt'_pos
          have hpt'_pos : 0 < (realFringe pt').length :=
            rfringe_length_not_nullable cmlG (.nt (mkNT .nEapp)) pt'
              hnotEapp hpt'head hpt'valid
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
            hcombine, hpt'eq⟩ := eapp_parse_parts hpt'pe
          obtain ⟨bpt2, hrh, hheadb2, hvalidb2, -⟩ :=
            peg_sound (mkNT .nEbase) (af' ++ sfx) i1 rh eo1 htb2
          rw [hrh] at hcombine htb2
          simp only [List.singleton_append, List.cons.injEq] at hcombine
          obtain ⟨hhd, htl⟩ := hcombine
          rw [← hhd, ← htl] at hpt'eq
          have hbf'_lt_master : bf'.length < master.length := by
            have hl := congrArg List.length hpfx'
            rw [List.length_append] at hl
            omega
          have hdomT : mkNT .nEbase ∈ cmlPEG.rules.dom := by
            rw [FDOM_cmlPEG]
            simp
          obtain ⟨eoB, htbOuter0⟩ := hstep bpt' bf' (af' ++ sfx) .nEbase
            ⟨hbf'_lt_master, hbpt'valid, hdomT, hbpt'head, hbf'.symm,
              fun _ => by simp [stoppers]⟩
          have htbOuter : PegEval cmlPEG (pfx ++ sfx,
              .nt (mkNT .nEbase) id)
              (.success (af' ++ sfx) [bpt'] eoB) := by
            have heq : bf' ++ (af' ++ sfx) = pfx ++ sfx := by
              rw [← List.append_assoc, ← hpfx']
            rwa [heq] at htbOuter0
          have hlistCons : PegEvalList cmlPEG
              (af' ++ sfx, .nt (mkNT .nEbase) id)
              (sfx, [bpt2] :: l, err) :=
            PegEvalList.listCons (.nt (mkNT .nEbase) id) eo1 err
              (af' ++ sfx) i1 sfx [bpt2] l htb2 hlist2
          have hrptOuter : PegEval cmlPEG
              (af' ++ sfx, .rpt (pnt .nEbase) List.flatten)
              (.success sfx (List.flatten ([bpt2] :: l)) (some err)) :=
            peg_rpt_success_of_list cmlPEG
              (.nt (mkNT .nEbase) id) List.flatten hlistCons
          have htailOuter : PegEval cmlPEG
              (af' ++ sfx, seqlCml [.rpt (pnt .nEbase) List.flatten] id)
              (.success sfx (List.flatten ([bpt2] :: l)) none) :=
            peg_seql_single_success cmlPEG
              (.rpt (pnt .nEbase) List.flatten) id hrptOuter
          have hpt'eq'' : pt' = (List.flatten l).foldl
              (fun a b => mkNd (mkNT .nEapp) [a, b])
              (mkNd (mkNT .nEapp) [bpt2]) := hpt'eq
          have hrecon : (List.flatten l).foldl
              (fun a b => mkNd (mkNT .nEapp) [a, b])
              (mkNd (mkNT .nEapp)
                [mkNd (mkNT .nEapp) [bpt'], bpt2]) =
              leftInsert1Gen bpt' pt' := by
            rw [hpt'eq'', leftInsert1Gen_foldl,
              leftInsert1Gen_mkNd_single bpt' bpt2 (mkNT .nEapp)]
          have haptEq : mkNd (mkNT .nEapp) [x, y] =
              (List.flatten l).foldl
                (fun a b => mkNd (mkNT .nEapp) [a, b])
                (mkNd (mkNT .nEapp)
                  [mkNd (mkNT .nEapp) [bpt'], bpt2]) := by
            rw [hreassoc]
            exact hrecon.symm
          have hseql := peg_seql_cons_success cmlPEG (pnt .nEbase)
            [.rpt (pnt .nEbase) List.flatten]
            (fun subs : List PT => match subs with
              | [] => []
              | h :: t => [List.foldl
                  (fun a b => mkNd (mkNT .nEapp) [a, b])
                  (mkNd (mkNT .nEapp) [h]) t])
            htbOuter htailOuter
          have hseql' := hseql
          simp only [List.flatten] at hseql'
          exact ⟨none, peg_nt_of_rule cmlPEG_rules_nEapp (by
            rw [haptEq]
            exact hseql')⟩
        · simp at hB
  intro pfx apt sfx hprem
  exact key pfx.length pfx apt sfx rfl hprem

end Flapjack.CakeParser
