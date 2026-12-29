module

public import Flapjack.CakeParser.PegComplete.CompletenessBasic
public import Flapjack.CakeParser.PegSimp

@[expose] public section

/-! Counterpart for `peg_linfix_complete` in `pegCompleteScript.sml`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

private abbrev TK :
    Token × Locs → Flapjack.Misc.Grammar.Symbol Token Nonterminal × Locs :=
  Prod.map Symbol.tok id

private theorem leftInsertGen_mkNd_three (c s x y z : PT)
    (P : Sum Nonterminal Nat) :
    leftInsertGen c P s (mkNd P [x, y, z]) =
      mkNd P [leftInsertGen c P s x, y, z] := by
  change leftInsertGen c P s (.node (P, treeListLoc [x, y, z]) [x, y, z]) =
    mkNd P [leftInsertGen c P s x, y, z]
  rw [leftInsertGen_node_three]

private theorem leftInsertGen_mkNd_single (c s x : PT)
    (P : Sum Nonterminal Nat) :
    leftInsertGen c P s (mkNd P [x]) =
      mkNd P [mkNd P [c], s, x] := by
  change leftInsertGen c P s (.node (P, treeListLoc [x]) [x]) =
    mkNd P [mkNd P [c], s, x]
  rw [leftInsertGen_node_single]

private theorem leftInsertGen_mkLinfix (c s : PT) (P : Sum Nonterminal Nat)
    (acc : PT) (args : List PT) :
    leftInsertGen c P s (mkLinfix P acc args) =
      mkLinfix P (leftInsertGen c P s acc) args := by
  have key : ∀ (m : Nat) (args : List PT), args.length = m →
      ∀ acc : PT,
        leftInsertGen c P s (mkLinfix P acc args) =
          mkLinfix P (leftInsertGen c P s acc) args := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro args hargs acc
      match args with
      | [] => rfl
      | [_] => rfl
      | op :: value :: rest =>
        simp only [mkLinfix]
        have hlt : rest.length < m := by
          simp at hargs
          omega
        rw [ih rest.length hlt rest rfl (mkNd P [acc, op, value])]
        rw [leftInsertGen_mkNd_three]
  exact key args.length args rfl acc

private theorem sep_failure_of_stop
    (P : Nonterminal) (SEP : Symbol Token Nonterminal)
    (hSEP : ∀ n, SEP = .nt n →
      ∃ nn, n = mkNT nn ∧ (.nt (mkNT nn) id) ∈ Gexprs cmlPEG ∧
        stoppers nn = Set.univ)
    (hfirst : ∀ t, t ∈ firstSet cmlG [SEP] → t ∉ stoppers P)
    (hnotPeg0 : ¬ Peg0 cmlPEG (sym2peg SEP))
    (sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers P) :
    ∃ fl fe, PegEval cmlPEG (sfx, sym2peg SEP) (.failure fl fe) := by
  cases SEP with
  | tok tk =>
    cases sfx with
    | nil => exact ⟨eof, cmlPEG.tokEof, pegEval_tokeq_failure_nil cmlPEG tk⟩
    | cons hd tl =>
      obtain ⟨t, l⟩ := hd
      by_cases ht : t = tk
      · have hmem_t : t ∈ stoppers P := by
          simpa [holHd] using hstop (by simp)
        have hmem : tk ∈ stoppers P := by
          rwa [← ht]
        have hfs : tk ∈ firstSet cmlG [Symbol.tok tk] := by
          rw [firstSet_TOK]
          simp
        exact absurd hmem (hfirst tk hfs)
      · exact ⟨l, cmlPEG.tokFalse, by
          simpa [sym2peg] using
            pegEval_tokeq_failure_ne (G := cmlPEG) tk (tk := t)
              (l := l) (rest := tl) ht⟩
  | nt N =>
    obtain ⟨nn, rfl, hmemG, hstopUniv⟩ := hSEP N rfl
    have hnotPeg0' : ¬ Peg0 cmlPEG (.nt (mkNT nn) id) := by
      simpa [sym2peg] using hnotPeg0
    cases sfx with
    | nil =>
      obtain ⟨fl, fe, hfail⟩ := notPeg0PegEvalNilNone (.nt (mkNT nn) id)
        cmlPEG ⟨hnotPeg0', hmemG, PEG_wellformed⟩
      exact ⟨fl, fe, by simpa [sym2peg] using hfail⟩
    | cons hd tl =>
      obtain ⟨t, l⟩ := hd
      have hmem : t ∈ stoppers P := by
        simpa [holHd] using hstop (by simp)
      have hnotin : t ∉ firstSet cmlG [Symbol.nt (mkNT nn)] := by
        intro hfs
        exact hfirst t hfs hmem
      obtain ⟨fl, fe, hfail⟩ := peg_respects_firstSets (mkNT nn) tl t l
        ⟨hnotin, hnotPeg0', hmemG⟩
      exact ⟨fl, fe, by simpa [sym2peg] using hfail⟩

private def LinfixTarget (P : Nonterminal) (C SEP : Symbol Token Nonterminal)
    (pfx : List (Token × Locs)) (pt : PT) (sfx : List (Token × Locs)) : Prop :=
  ∃ (cpt0 : PT) (i1 : List (Token × Locs))
    (eo1 : Option (Locs × List HolChar))
    (l : List (List PT)) (err : Locs × List HolChar),
    PegEval cmlPEG (pfx ++ sfx, sym2peg C) (.success i1 [cpt0] eo1) ∧
    PegEvalList cmlPEG (i1, .seq (sym2peg SEP) (sym2peg C) (· ++ ·))
      (sfx, l, err) ∧
    pt = mkLinfix (mkNT P) (mkNd (mkNT P) [cpt0]) (List.flatten l)

private theorem linfixTarget_to_eval
    (P : Nonterminal) (C SEP : Symbol Token Nonterminal)
    (pfx : List (Token × Locs)) (pt : PT) (sfx : List (Token × Locs))
    (h : LinfixTarget P C SEP pfx pt sfx) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx,
      pegLinfix (mkNT P) (sym2peg C) (sym2peg SEP)) (.success sfx [pt] eo) := by
  obtain ⟨cpt0, i1, eo1, l, err, hC, hlist, heq⟩ := h
  have hrpt := peg_rpt_success_of_list cmlPEG
    (.seq (sym2peg SEP) (sym2peg C) (· ++ ·)) List.flatten hlist
  refine ⟨some err, ?_⟩
  rw [pegLinfix]
  apply (peg_eval_seq_SOME cmlPEG (pfx ++ sfx) (sym2peg C)
    (.rpt (.seq (sym2peg SEP) (sym2peg C) (· ++ ·)) List.flatten)
    _ sfx [pt] (some err)).mpr
  exact ⟨i1, [cpt0], List.flatten l, eo1, hC, hrpt, by simp [heq]⟩

/-- Original `peg_linfix_complete` (`pegCompleteScript.sml:1898`): completeness
    for the `peg_linfix` left-associative operator chain.  Length note: HOL is
    125 lines from the Theorem line through QED; this file is 441 lines
    including the `sep_failure_of_stop`, `leftInsertGen_mkLinfix`,
    `LinfixTarget` and conversion helpers, about 3.5x HOL and disclosed per
    Q27. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "peg_linfix_complete"]
theorem peg_linfix_complete
    (SEP : Symbol Token Nonterminal) (C : Symbol Token Nonterminal)
    (P : Nonterminal) (master : List (Token × Locs))
    (h : (∀ n, SEP = .nt n →
        ∃ nn, n = mkNT nn ∧ (.nt (mkNT nn) id) ∈ Gexprs cmlPEG ∧
          stoppers nn = Set.univ) ∧
      (∀ n, C = .nt n → ∃ nn, n = mkNT nn) ∧
      (∀ t, t ∈ firstSet cmlG [SEP] → t ∉ stoppers P) ∧
      (∀ n, C = .nt (mkNT n) →
        (∀ t, t ∈ firstSet cmlG [SEP] → t ∈ stoppers n) ∧
        (∀ t, t ∈ stoppers P → t ∈ stoppers n)) ∧
      ¬ Peg0 cmlPEG (sym2peg C) ∧ ¬ nullable cmlG [C] ∧
      ¬ Peg0 cmlPEG (sym2peg SEP) ∧ ¬ nullable cmlG [SEP] ∧
      holFapply cmlG.rules (mkNT P) =
        (fun rhs : List (Symbol Token Nonterminal) =>
          rhs = [.nt (mkNT P), SEP, C] ∨ rhs = [C]) ∧
      (∀ (pt : PT) (pfx0 : List (Token × Locs)) (sfx : List (Token × Locs)),
        pfx0.length < master.length ∧
        (∀ n, treeHead pt = .nt (mkNT n) ∧ sfx ≠ [] →
          (holHd sfx).1 ∈ stoppers n) ∧
        validLptree cmlG pt ∧ treeHead pt ∈ ({SEP, C} : Set (Symbol Token Nonterminal)) ∧
        realFringe pt = pfx0.map (Prod.map Symbol.tok id) →
        ∃ eo : Option (Locs × List HolChar),
          PegEval cmlPEG (pfx0 ++ sfx, sym2peg (treeHead pt))
            (.success sfx [pt] eo)) ∧
      (∀ (pt : PT) (sfx : List (Token × Locs)),
        validLptree cmlG pt ∧ treeHead pt = C ∧
        (∀ n, C = .nt (mkNT n) ∧ sfx ≠ [] →
          (holHd sfx).1 ∈ stoppers n) ∧
        realFringe pt = master.map (Prod.map Symbol.tok id) →
        ∃ eo : Option (Locs × List HolChar),
          PegEval cmlPEG (master ++ sfx, sym2peg C) (.success sfx [pt] eo))) :
    ∀ (pfx : List (Token × Locs)) (pt : PT) (sfx : List (Token × Locs)),
      pfx <:+ master ∧ validLptree cmlG pt ∧
      treeHead pt = .nt (mkNT P) ∧
      (sfx ≠ [] → (holHd sfx).1 ∈ stoppers P) ∧
      realFringe pt = pfx.map (Prod.map Symbol.tok id) →
      ∃ eo : Option (Locs × List HolChar),
        PegEval cmlPEG (pfx ++ sfx,
          pegLinfix (mkNT P) (sym2peg C) (sym2peg SEP))
          (.success sfx [pt] eo) := by
  obtain ⟨hSEP, hC, hfirst, hCstop, hnotPeg0C, hnotNullC,
    hnotPeg0SEP, hnotNullSEP, hRuleP, hGen, hBase⟩ := h
  have key : ∀ (n : Nat) (pfx : List (Token × Locs)) (pt : PT)
      (sfx : List (Token × Locs)), pfx.length = n →
      pfx <:+ master ∧ validLptree cmlG pt ∧
      treeHead pt = .nt (mkNT P) ∧
      (sfx ≠ [] → (holHd sfx).1 ∈ stoppers P) ∧
      realFringe pt = pfx.map TK →
      LinfixTarget P C SEP pfx pt sfx := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro pfx pt sfx hlen hprem
      obtain ⟨hprefix, hvalid, hhead, hstop, hfringe⟩ := hprem
      obtain ⟨subs, hpt⟩ := treeHead_nt_mkNode pt P pfx
        ⟨hhead, hvalid, hfringe⟩
      subst pt
      rw [validLptree_mkNd] at hvalid
      obtain ⟨⟨prods, hlook, hprod⟩, hchildren⟩ := hvalid
      have hRulePred : prods = (fun rhs : List (Symbol Token Nonterminal) =>
          rhs = [.nt (mkNT P), SEP, C] ∨ rhs = [C]) := by
        rw [← holFapply_of_lookup hlook]
        exact hRuleP
      rw [hRulePred] at hprod
      change subs.map treeHead = [.nt (mkNT P), SEP, C] ∨
        subs.map treeHead = [C] at hprod
      rw [realFringe_mkNd] at hfringe
      have hprod' : subs.map treeHead =
          [.nt (mkNT P), SEP, C] ∨ subs.map treeHead = [C] := hprod
      rcases subs with _ | ⟨x, rest1⟩
      · simp at hprod'
      rcases rest1 with _ | ⟨y, rest2⟩
      · simp only [List.map_cons, List.map_nil] at hprod'
        rcases hprod' with hA | hB
        · simp at hA
        · simp only [List.cons.injEq] at hB
          obtain ⟨hheadc, -⟩ := hB
          have hvalidc : validLptree cmlG x := hchildren x (by simp)
          have hfringec : realFringe x = pfx.map TK := by
            simpa using hfringe
          have hstopGenC : ∀ n, treeHead x = .nt (mkNT n) ∧ sfx ≠ [] →
              (holHd sfx).1 ∈ stoppers n := by
            intro m ⟨hxm, hne⟩
            have hCm : C = .nt (mkNT m) := by
              rw [← hheadc]
              exact hxm
            exact (hCstop m hCm).2 _ (hstop hne)
          have hxParse : ∃ eoC : Option (Locs × List HolChar),
              PegEval cmlPEG (pfx ++ sfx, sym2peg C)
                (.success sfx [x] eoC) := by
            by_cases hlt : pfx.length < master.length
            · obtain ⟨eoC, hpe⟩ := hGen x pfx sfx
                ⟨hlt, hstopGenC, hvalidc, by simp [hheadc], hfringec⟩
              rw [hheadc] at hpe
              exact ⟨eoC, hpe⟩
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
                exact hfringec
              obtain ⟨eoC, hpe⟩ := hBase x sfx
                ⟨hvalidc, hheadc, fun m ⟨hCm, hne⟩ =>
                    (hCstop m hCm).2 _ (hstop hne), hfrm⟩
              refine ⟨eoC, ?_⟩
              rw [← hpfxMaster] at hpe
              exact hpe
          obtain ⟨eoC, hxParse⟩ := hxParse
          obtain ⟨fl, fe, hsepfail⟩ := sep_failure_of_stop P SEP hSEP hfirst
            hnotPeg0SEP sfx hstop
          have hpairfail : PegEval cmlPEG
              (sfx, .seq (sym2peg SEP) (sym2peg C) (· ++ ·))
              (.failure fl fe) :=
            (peg_eval_seq_NONE cmlPEG sfx (sym2peg SEP) (sym2peg C)
              (· ++ ·) fl fe).mpr (Or.inl hsepfail)
          have hlistNil : PegEvalList cmlPEG
              (sfx, .seq (sym2peg SEP) (sym2peg C) (· ++ ·))
              (sfx, [], (fl, fe)) :=
            PegEvalList.listNil _ sfx fl fe hpairfail
          refine ⟨x, sfx, eoC, [], (fl, fe), hxParse, hlistNil, ?_⟩
          simp [mkLinfix]
      · have hsubsmap : (treeHead x) :: (treeHead y) :: rest2.map treeHead =
            [.nt (mkNT P), SEP, C] ∨
            (treeHead x) :: (treeHead y) :: rest2.map treeHead = [C] := by
          simpa [List.map_cons] using hprod'
        have hrest2_one : ∃ z, rest2 = [z] := by
          rcases hsubsmap with hA | hB
          · have hl := congrArg List.length hA
            simp only [List.length_cons, List.length_map, List.length_nil] at hl
            cases rest2 with
            | nil => simp at hl
            | cons z zs =>
              cases zs with
              | nil => exact ⟨z, rfl⟩
              | cons w ws => simp at hl
          · have hl := congrArg List.length hB
            simp only [List.length_cons, List.length_map, List.length_nil] at hl
            omega
        obtain ⟨z, rfl⟩ := hrest2_one
        rcases hsubsmap with hA | hB
        ·
            simp only [List.map_cons, List.map_nil, List.cons.injEq,
              and_true] at hA
            obtain ⟨hheadx, hheady, hheadz⟩ := hA
            have hvalidx : validLptree cmlG x := hchildren x (by simp)
            have hvalidy : validLptree cmlG y := hchildren y (by simp)
            have hvalidz : validLptree cmlG z := hchildren z (by simp)
            have hfringeApp : realFringe x ++ realFringe y ++ realFringe z =
                pfx.map TK := by
              simpa using hfringe
            have hfrAll : pfx.map TK =
                realFringe x ++ (realFringe y ++ realFringe z) := by
              rw [← hfringeApp, List.append_assoc]
            obtain ⟨pf, rest, hpfx1, hfrx, hrestfr⟩ :=
              map_eq_append_split TK pfx (realFringe x)
                (realFringe y ++ realFringe z) hfrAll
            obtain ⟨sf, cf, hrest, hfry, hfrz⟩ :=
              map_eq_append_split TK rest (realFringe y) (realFringe z) hrestfr
            have hpfx3 : pfx = pf ++ sf ++ cf := by
              rw [hpfx1, hrest, List.append_assoc]
            obtain ⟨cpt', spt', ppt', hvalidppt', hheadppt', hvalidsep',
              hheadsep', hvalidcpt', hheadcpt', hfrjoin, hleftLoc, hrightLoc,
              hreassoc⟩ := lassoc_reassociated cmlG (mkNT P) SEP C x y z
                pf sf cf hRuleP
                ⟨hvalidx, hheadx, hfrx.symm, hvalidy, hheady, hfry.symm,
                  hvalidz, hheadz, hfrz.symm⟩
            have hfrJoin' : pfx.map TK =
                (realFringe cpt' ++ realFringe spt') ++ realFringe ppt' := by
              rw [hpfx3]
              exact hfrjoin.symm
            obtain ⟨cst', pf', hpfx2, hfcst, hfppt'⟩ :=
              map_eq_append_split TK pfx
                (realFringe cpt' ++ realFringe spt') (realFringe ppt') hfrJoin'
            obtain ⟨cf', sf', hcst', hfcpt', hfspt'⟩ :=
              map_eq_append_split TK cst' (realFringe cpt') (realFringe spt') hfcst
            have hpfx' : pfx = cf' ++ sf' ++ pf' := by
              rw [hpfx2, hcst']
            have hcf'_pos : 0 < cf'.length := by
              have hpos := rfringe_length_not_nullable cmlG C cpt'
                hnotNullC hheadcpt' hvalidcpt'
              rw [← List.length_map (f := TK), hfcpt']
              exact hpos
            have hsf'_pos : 0 < sf'.length := by
              have hpos := rfringe_length_not_nullable cmlG SEP spt'
                hnotNullSEP hheadsep' hvalidsep'
              rw [← List.length_map (f := TK), hfspt']
              exact hpos
            have hpfx_le_master : pfx.length ≤ master.length := by
              obtain ⟨tail, htail⟩ := hprefix
              rw [← htail, List.length_append]
              omega
            have hpf'_lt_pfx : pf'.length < pfx.length := by
              rw [hpfx']
              simp only [List.length_append]
              omega
            have hpf'_suffix : pf' <:+ master := by
              obtain ⟨tail, htail⟩ := hprefix
              have hpfx_assoc : (cf' ++ sf') ++ pf' = pfx := hpfx'.symm
              refine ⟨tail ++ (cf' ++ sf'), ?_⟩
              rw [List.append_assoc, hpfx_assoc, htail]
            obtain ⟨cpt_inner, i2, eo2, l_inner, err_inner, hCinner,
              hlistInner, hpt'eq⟩ := ih pf'.length (by omega) pf' ppt' sfx rfl
                ⟨hpf'_suffix, hvalidppt', hheadppt', hstop, hfppt'.symm⟩
            obtain ⟨s1, ss, rfl⟩ := List.exists_cons_of_ne_nil
              (List.ne_nil_of_length_pos hsf'_pos)
            obtain ⟨t, l⟩ := s1
            have hfr_head : realFringe spt' =
                (Symbol.tok t, l) :: ss.map TK := by
              simpa [TK, Prod.map] using hfspt'.symm
            have ht_first : t ∈ firstSet cmlG [SEP] := by
              have hmem := rfirstSet_nonempty_fringe spt' t l (ss.map TK)
                cmlG ⟨hfr_head, hvalidsep'⟩
              simpa [hheadsep'] using hmem
            have hcf'_lt_master : cf'.length < master.length := by
              have hlt : cf'.length < pfx.length := by
                rw [hpfx']
                simp only [List.length_append, List.length_cons]
                omega
              omega
            have hstopGenCpt : ∀ m, treeHead cpt' = .nt (mkNT m) ∧
                (((t, l) :: ss) ++ (pf' ++ sfx)) ≠ [] →
                (holHd (((t, l) :: ss) ++ (pf' ++ sfx))).1 ∈ stoppers m := by
              intro m ⟨hm, _⟩
              have hCm : C = .nt (mkNT m) := hheadcpt'.symm.trans hm
              have hmem := (hCstop m hCm).1 t ht_first
              simpa [holHd, List.cons_append] using hmem
            obtain ⟨eoC, hCmd0⟩ := hGen cpt' cf'
              (((t, l) :: ss) ++ (pf' ++ sfx))
              ⟨hcf'_lt_master, hstopGenCpt, hvalidcpt', by simp [hheadcpt'],
                hfcpt'.symm⟩
            rw [hheadcpt'] at hCmd0
            have hCfirst : PegEval cmlPEG (pfx ++ sfx, sym2peg C)
                (.success (((t, l) :: ss) ++ (pf' ++ sfx)) [cpt'] eoC) := by
              have heq : cf' ++ (((t, l) :: ss) ++ (pf' ++ sfx)) = pfx ++ sfx := by
                rw [hpfx']
                simp only [List.append_assoc]
              rwa [heq] at hCmd0
            have hsf'_lt_master : ((t, l) :: ss).length < master.length := by
              have hlt : ((t, l) :: ss).length < pfx.length := by
                rw [hpfx']
                simp only [List.length_append, List.length_cons]
                omega
              omega
            have hstopGenSep : ∀ m, treeHead spt' = .nt (mkNT m) ∧
                (pf' ++ sfx) ≠ [] → (holHd (pf' ++ sfx)).1 ∈ stoppers m := by
              intro m ⟨hm, _⟩
              have hSEPm : SEP = .nt (mkNT m) := hheadsep'.symm.trans hm
              obtain ⟨nn, hnn, -, hstUniv⟩ := hSEP (mkNT m) hSEPm
              have hnm : m = nn := Sum.inl.inj hnn
              rw [hnm, hstUniv]
              simp
            obtain ⟨eoS, hsep0⟩ := hGen spt' ((t, l) :: ss) (pf' ++ sfx)
              ⟨hsf'_lt_master, hstopGenSep, hvalidsep', by simp [hheadsep'],
                hfspt'.symm⟩
            rw [hheadsep'] at hsep0
            have hpairHead : PegEval cmlPEG
                (((t, l) :: ss) ++ (pf' ++ sfx),
                  .seq (sym2peg SEP) (sym2peg C) (· ++ ·))
                (.success i2 ([spt'] ++ [cpt_inner]) eo2) :=
              (peg_eval_seq_SOME cmlPEG (((t, l) :: ss) ++ (pf' ++ sfx))
                (sym2peg SEP) (sym2peg C) (· ++ ·) i2
                ([spt'] ++ [cpt_inner]) eo2).mpr
                  ⟨pf' ++ sfx, [spt'], [cpt_inner], eoS, hsep0,
                    hCinner, rfl⟩
            have hlistOuter : PegEvalList cmlPEG
                (((t, l) :: ss) ++ (pf' ++ sfx),
                  .seq (sym2peg SEP) (sym2peg C) (· ++ ·))
                (sfx, ([spt'] ++ [cpt_inner]) :: l_inner, err_inner) :=
              PegEvalList.listCons
                (.seq (sym2peg SEP) (sym2peg C) (· ++ ·))
                eo2 err_inner (((t, l) :: ss) ++ (pf' ++ sfx)) i2 sfx
                ([spt'] ++ [cpt_inner]) l_inner hpairHead hlistInner
            have hsingle : leftInsertGen cpt' (mkNT P) spt'
                (mkNd (mkNT P) [cpt_inner]) =
                mkNd (mkNT P)
                  [mkNd (mkNT P) [cpt'], spt', cpt_inner] :=
              leftInsertGen_mkNd_single cpt' spt' cpt_inner (mkNT P)
            have hptEq : mkNd (mkNT P) [x, y, z] =
                mkLinfix (mkNT P) (mkNd (mkNT P) [cpt'])
                  (List.flatten (([spt'] ++ [cpt_inner]) :: l_inner)) := by
              rw [hreassoc, hpt'eq, leftInsertGen_mkLinfix, hsingle]
              simp [mkLinfix, List.flatten]
            refine ⟨cpt', ((t, l) :: ss) ++ (pf' ++ sfx), eoC,
              ([spt'] ++ [cpt_inner]) :: l_inner, err_inner,
              hCfirst, hlistOuter, hptEq⟩
        · simp at hB
  intro pfx pt sfx hprem
  obtain ⟨hprefix, hvalid, hhead, hstop, hfringe⟩ := hprem
  have htarget := key pfx.length pfx pt sfx rfl
    ⟨hprefix, hvalid, hhead, hstop, hfringe⟩
  exact linfixTarget_to_eval P C SEP pfx pt sfx htarget

end Flapjack.CakeParser
