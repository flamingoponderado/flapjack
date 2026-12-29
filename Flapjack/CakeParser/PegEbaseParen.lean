module

public import Flapjack.CakeParser.PegSound
public import Flapjack.CakeParser.PegWrongTok
public import Flapjack.CakeParser.PegComplete

@[expose] public section

/-! Counterpart for the pinned original
`cakeml/compiler/parsing/proofs/pegSoundScript.sml`: the first soundness
obligation of `peg_sound`, namely that a successful `peg_EbaseParen` parse is a
valid `nEbase` tree whose fringe is the input.  It is stated exactly as HOL's
`peg_EbaseParen_sound`, with the inner induction hypothesis over shorter inputs
as its second premise. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Location
open Flapjack.Misc.Peg

private abbrev PT := Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs
private abbrev MlStr := (List Flapjack.Basis.Pure.MlString.HolChar)

/-- Original `PAIR_MAP_I[local,simp]` (`pegSoundScript.sml:436`): the `PAIR_MAP`
    instance HOL uses in the `Ebase` proof. -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "PAIR_MAP_I"]
theorem prodMap_id {α β γ : Type} (f : α → β) (x : α × γ) :
    (Prod.map f id x = (f x.1, x.2)) ↔ True := by
  cases x with
  | mk a b => simp [Prod.map]

/-- The head of a leaf is its symbol. -/
private theorem treeHead_leaf {α β loc : Type} (s : Flapjack.Misc.Grammar.Symbol α β) (l : loc) :
    Flapjack.Misc.Grammar.treeHead (.leaf (s, l) : Flapjack.Misc.Grammar.ParseTree α β loc) = s :=
  rfl

/-- A leaf is a valid located parse tree. -/
private theorem validLptree_leaf {α β : Type} (G : Flapjack.Misc.Grammar.Grammar α β)
    (x : Flapjack.Misc.Grammar.Symbol α β × Locs) :
    Flapjack.Misc.Grammar.validLptree G (.leaf x) := by
  simp only [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
    Flapjack.Misc.Grammar.validPtree]
  trivial

/-- The empty tail of a `seqlCml` sequence consumes nothing and reports no
    error position. -/
private theorem seqlCml_nil_tail (i0 : List (Token × Locs))
    (i : List (Token × Locs)) (r : List PT) (eo : Option (Locs × MlStr))
    (h : PegEval cmlPEG (i0, seqlCml ([] : List (PegSym Token Nonterminal (List PT) MlStr)) id)
      (.success i r eo)) :
    i0 = i ∧ r = [] ∧ eo = none := by
  simp only [seqlCml, pegfCml, id_eq, List.foldr_nil] at h
  rw [peg_eval_seqempty] at h
  obtain ⟨r0, hem, hcase⟩ := h
  rw [peg_eval_empty] at hem
  subst hem
  rcases hcase with ⟨fl, fe, hx, -⟩ | ⟨i', r00, eo', hx, hx2⟩
  · simp at hx
  · simp only [PegResult.success.injEq] at hx hx2
    obtain ⟨h1, h2, h3⟩ := hx
    obtain ⟨h4, h5, h6⟩ := hx2
    exact ⟨by rw [h1, ← h4], by rw [h5, ← h2], h6⟩

/-- The empty ordered choice fails. -/
private theorem choicelCml_nil_fail (i0 : List (Token × Locs))
    (x : PegResult (List (Token × Locs)) (List PT) MlStr)
    (h : PegEval cmlPEG (i0, choicelCml ([] : List (PegSym Token Nonterminal (List PT) MlStr))) x) :
    ∃ fl fe, x = .failure fl fe := by
  rw [choicelCml] at h
  cases h with
  | notSuccess e s c r h1 h2 =>
    rw [peg_eval_empty] at h1
    rw [h1] at h2
    simp [isFailure] at h2
  | notFailure e s r c => exact ⟨_, _, rfl⟩

/-- `seqlCml [tokeq t₁, pnt n, tokeq t₂] id` splits into the two token leaves
    around the nonterminal's own parse. -/
private theorem seqlCml_tok_nt_tok (n : Nonterminal) (t1 t2 : Token)
    (i0 : List (Token × Locs)) (i : List (Token × Locs)) (r : List PT)
    (eo : Option (Locs × MlStr))
    (h : PegEval cmlPEG (i0, seqlCml [tokeq t1, pnt n, tokeq t2] id) (.success i r eo)) :
    ∃ l1 i1 r2 eo2 i2 l3 i3, i0 = (t1, l1) :: i1 ∧
      PegEval cmlPEG (i1, .nt (mkNT n) id) (.success i2 r2 eo2) ∧
      i2 = (t2, l3) :: i3 ∧ i3 = i ∧ eo = none ∧
      r = [.leaf (.tok t1, l1)] ++ r2 ++ [.leaf (.tok t2, l3)] := by
  rw [pegEval_seqlCml_cons_some] at h
  obtain ⟨ia, ra, rb, eoa, htok1, hrest, heq1⟩ := h
  rw [pegEval_seqlCml_cons_some] at hrest
  obtain ⟨ib, r2, rc, eob, hnt, hrest2, heq2⟩ := hrest
  rw [pegEval_seqlCml_cons_some] at hrest2
  obtain ⟨ic, rp, rtz, eoc, htok2, hnil, heq3⟩ := hrest2
  obtain ⟨hic, hrtz, heo⟩ := seqlCml_nil_tail ic i rtz eo hnil
  simp only [id_eq] at heq1 heq2 heq3
  rw [hrtz] at heq3
  simp only [List.append_nil] at heq3
  rw [heq3] at heq2
  rw [heq2] at heq1
  simp only [tokeq] at htok1
  obtain ⟨tk1, l1, htk1, hi0, hrp, -⟩ :=
    (peg_eval_tok_SOME cmlPEG i0 _ _ ia ra eoa).1 htok1
  have htk1' : tk1 = t1 := by simpa using htk1
  simp only [mktokLf, htk1'] at hrp
  simp only [tokeq] at htok2
  obtain ⟨tk2, l3, htk2, hi2, hrp2, -⟩ :=
    (peg_eval_tok_SOME cmlPEG ib _ _ ic rp eoc).1 htok2
  have htk2' : tk2 = t2 := by simpa using htk2
  simp only [mktokLf, htk2'] at hrp2 hi2
  simp only [pnt] at hnt
  refine ⟨l1, ia, r2, eob, ib, l3, ic, ?_, hnt, ?_, ?_, heo, ?_⟩
  · rw [hi0, htk1']
  · rw [hi2]
  · exact hic
  · rw [heq1, hrp, hrp2]
    simp only [List.append_assoc]

/-- Original `peg_EbaseParen_sound` (`pegSoundScript.sml:396`): a successful
    `peg_EbaseParen` parse yields a valid `nEbase` tree whose fringe is the
    input.

    Q27 disclosure: the Lean proof is about eleven times HOL's twenty-line
    script. HOL discharges the three alternatives and every `mkNd` rule check
    with `gs[]` plus the generated `cmlG_applied` bundle, which Lean does not
    have; here the sequence is decomposed with the reviewed
    `pegEval_seqlCml_cons_some`/`pegEval_choicelCml_cons` laws and each rule
    obligation is discharged by unfolding `cmlG.rules.lookup` directly. -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "peg_EbaseParen_sound"]
theorem pegEbaseParen_sound
    (i0 : List (Token × Locs)) (i : List (Token × Locs))
    (pts : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (eo : Option (Locs × (List Flapjack.Basis.Pure.MlString.HolChar)))
    (h : PegEval cmlPEG (i0, pegEbaseParen) (.success i pts eo))
    (hih : ∀ (i0' : List (Token × Locs)) (N : Nonterminal) (i' : List (Token × Locs))
        (pts' : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
        (eo' : Option (Locs × (List Flapjack.Basis.Pure.MlString.HolChar))),
        i0'.length < i0.length →
        PegEval cmlPEG (i0', .nt (mkNT N) id) (.success i' pts' eo') →
        ∃ pt, pts' = [pt] ∧ Flapjack.Misc.Grammar.treeHead pt = .nt (mkNT N) ∧
          Flapjack.Misc.Grammar.validLptree cmlG pt ∧
          i0'.map (Prod.map .tok id) =
            Flapjack.Misc.Grammar.realFringe pt ++ i'.map (Prod.map .tok id)) :
    ∃ pt, pts = [pt] ∧ Flapjack.Misc.Grammar.treeHead pt = .nt (mkNT .nEbase) ∧
      Flapjack.Misc.Grammar.validLptree cmlG pt ∧
      i0.map (Prod.map .tok id) =
        Flapjack.Misc.Grammar.realFringe pt ++ i.map (Prod.map .tok id) := by
  simp only [pegEbaseParen] at h
  rw [pegEval_seqlCml_cons_some] at h
  obtain ⟨i1, rh, rt, eo1, hlp, hrest, hpts⟩ := h
  rw [pegEval_seqlCml_cons_some] at hrest
  obtain ⟨i2, rh2, rt2, eo2, hne, hrest2, hrt⟩ := hrest
  rw [pegEval_seqlCml_cons_some] at hrest2
  obtain ⟨i3, rh3, rt3, eo3, hchoice, hnil, hrt2⟩ := hrest2
  obtain ⟨hi3, hrt3, -⟩ := seqlCml_nil_tail i3 i rt3 eo hnil
  rw [hrt3] at hrt2
  simp only [List.append_nil, id_eq] at hrt2
  rw [hrt2] at hrt
  simp only [id_eq] at hrt
  rw [hrt] at hpts
  simp only [tokeq] at hlp
  obtain ⟨tk, l0, htk, hi0, hrh, -⟩ := (peg_eval_tok_SOME cmlPEG i0 _ _ i1 rh eo1).1 hlp
  have htk' : tk = .lparT := by simpa using htk
  simp only [mktokLf, htk'] at hrh
  rw [htk'] at hi0
  have hlen1 : i1.length < i0.length := by
    rw [hi0]
    simp
  rw [pegEval_choicelCml_cons] at hchoice
  obtain ⟨rc, hrc, hccase⟩ := hchoice
  rcases hccase with ⟨ir, ptl, eor, hrc_eq, hx_eq⟩ |
    ⟨res2, fl1, fe1, i2', ptl, eopt, fl2, fe2, hrc_fail, htail, hres⟩
  · -- unit: the closing parenthesis follows the expression directly
    subst hrc_eq
    simp only [PegResult.success.injEq] at hx_eq
    obtain ⟨rfl, rfl, rfl⟩ := hx_eq
    simp only [tokeq] at hrc
    obtain ⟨tk2, l3, htk2, hi2, hrh3, -⟩ :=
      (peg_eval_tok_SOME cmlPEG i2 _ _ i3 rh3 eo3).1 hrc
    have htk2' : tk2 = .rparT := by simpa using htk2
    simp only [mktokLf, htk2'] at hrh3
    rw [htk2', hi3] at hi2
    obtain ⟨es, hrh2, hes_head, hes_valid, hes_fringe⟩ := hih i1 .nE i2 rh2 eo2 hlen1 hne
    rw [hrh, hrh2, hrh3] at hpts
    simp only [List.singleton_append, pegEbaseParenFn] at hpts
    refine ⟨mkNd (mkNT .nEbase) [.leaf (.tok .lparT, l0), mkNd (mkNT .nEseq) [es],
      .leaf (.tok .rparT, l3)], hpts, ?_, ?_, ?_⟩
    · simp only [treeHead_mkNd]
    · rw [validLptree_mkNd]
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, treeHead_mkNd, treeHead_leaf,
          cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
          FUPDATE_LIST_HOL_cons]
        exact ⟨_, rfl, Or.inl rfl⟩
      · intro pt hpt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
        rcases hpt with rfl | rfl | rfl
        · exact validLptree_leaf cmlG _
        · rw [validLptree_mkNd]
          refine ⟨?_, ?_⟩
          · simp only [List.map_cons, List.map_nil, hes_head, cmlG,
              HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
              FUPDATE_LIST_HOL_cons]
            exact ⟨_, rfl, Or.inr rfl⟩
          · intro pt hpt2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt2
            rcases hpt2 with rfl
            exact hes_valid
        · exact validLptree_leaf cmlG _
    · simp [hi0, hi2, hes_fringe, realFringe_mkNd, Flapjack.Misc.Grammar.realFringe,
        Prod.map, id_eq]
  · -- the closing parenthesis failed: a comma or semicolon sequence follows
    rcases hres with ⟨hres_s, hx⟩ | ⟨hres_f, hx⟩
    · rw [hres_s] at htail
      simp only [PegResult.success.injEq] at hx
      obtain ⟨rfl, rfl, -⟩ := hx
      rw [pegEval_choicelCml_cons] at htail
      obtain ⟨rc2, hrc2, hccase2⟩ := htail
      rcases hccase2 with ⟨i4, ptl4, eor4, hrc2_eq, hx2_eq⟩ |
        ⟨res3, fl1', fe1', i4', ptl4', eopt4, fl2', fe2', hrc2_fail, htail2, hres3⟩
      · -- comma: `( e , e₁ , … , eₙ )`
        subst hrc2_eq
        simp only [PegResult.success.injEq] at hx2_eq
        obtain ⟨rfl, rfl, -⟩ := hx2_eq
        obtain ⟨l1c, ic1, r2c, eo2c, ic2, l3c, hic, hi0c, hntc, hi2c, hic2, -, heqc⟩ :=
          seqlCml_tok_nt_tok .nElist1 .commaT .rparT i2 i3 rh3 eor4 hrc2
        have hlen_ic1 : ic1.length < i0.length := by
          have h2' := length_no_greater cmlPEG i1 (pnt .nE) i2 rh2 eo2 hne
          have h1' : ic1.length < i2.length := by
            rw [hi0c]
            simp
          omega
        obtain ⟨elist, hr2c, helist_head, helist_valid, helist_fringe⟩ :=
          hih ic1 .nElist1 ic2 r2c eo2c hlen_ic1 hntc
        obtain ⟨es, hrh2, hes_head, hes_valid, hes_fringe⟩ := hih i1 .nE i2 rh2 eo2 hlen1 hne
        have hrh3 : rh3 = [.leaf (.tok .commaT, l1c), elist, .leaf (.tok .rparT, l3c)] := by
          rw [heqc, hr2c]
          simp
        rw [hrh, hrh2, hrh3] at hpts
        simp only [List.singleton_append, pegEbaseParenFn, Flapjack.Misc.Grammar.destLf,
          Flapjack.Misc.Grammar.destTokSym] at hpts
        refine ⟨mkNd (mkNT .nEbase) [mkNd (mkNT .nEtuple) [.leaf (.tok .lparT, l0),
          mkNd (mkNT .nElist2) [es, .leaf (.tok .commaT, l1c), elist],
          .leaf (.tok .rparT, l3c)]], hpts, ?_, ?_, ?_⟩
        · simp only [treeHead_mkNd]
        · rw [validLptree_mkNd]
          refine ⟨?_, ?_⟩
          · simp only [List.map_cons, List.map_nil, treeHead_mkNd,
              cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
              FUPDATE_LIST_HOL_cons]
            exact ⟨_, rfl, Or.inr (Or.inl rfl)⟩
          · intro pt hpt
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
            rcases hpt with rfl
            rw [validLptree_mkNd]
            refine ⟨?_, ?_⟩
            · simp only [List.map_cons, List.map_nil, treeHead_mkNd, treeHead_leaf,
                cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
                FUPDATE_LIST_HOL_cons]
              exact ⟨_, rfl, rfl⟩
            · intro pt hpt2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt2
              rcases hpt2 with rfl | rfl | rfl
              · exact validLptree_leaf cmlG _
              · rw [validLptree_mkNd]
                refine ⟨?_, ?_⟩
                · simp only [List.map_cons, List.map_nil, treeHead_leaf,
                    hes_head, helist_head, cmlG, HolFiniteMapExact.updateListEq,
                    HolFiniteMapExact.empty, FUPDATE_LIST_HOL_cons]
                  exact ⟨_, rfl, rfl⟩
                · intro pt hpt3
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt3
                  rcases hpt3 with rfl | rfl | rfl
                  · exact hes_valid
                  · exact validLptree_leaf cmlG _
                  · exact helist_valid
              · exact validLptree_leaf cmlG _
        · simp [hi0, hi0c, hi2c, hic2, hi3, hes_fringe, helist_fringe, realFringe_mkNd,
            Flapjack.Misc.Grammar.realFringe, Prod.map, id_eq]
      · -- semicolon: `( e ; e₁ ; … ; eₙ )`
        rcases hres3 with ⟨hres3_s, hx⟩ | ⟨hres3_f, hx⟩
        · rw [hres3_s] at htail2
          simp only [PegResult.success.injEq] at hx
          obtain ⟨rfl, rfl, -⟩ := hx
          rw [pegEval_choicelCml_cons] at htail2
          obtain ⟨rc3, hrc3, hccase3⟩ := htail2
          rcases hccase3 with ⟨i5, ptl5, eor5, hrc3_eq, hx3_eq⟩ |
            ⟨res4, fl1'', fe1'', i5', ptl5', eopt5, fl2'', fe2'', hrc3_fail, htail3, hres4⟩
          · subst hrc3_eq
            simp only [PegResult.success.injEq] at hx3_eq
            obtain ⟨rfl, rfl, -⟩ := hx3_eq
            obtain ⟨l1s, is1, r2s, eo2s, is2, l3s, his, hi0s, hnts, hi2s, his2, -, heqs⟩ :=
              seqlCml_tok_nt_tok .nEseq .semicolonT .rparT i2 i3 rh3 eor5 hrc3
            have hlen_is1 : is1.length < i0.length := by
              have h2' := length_no_greater cmlPEG i1 (pnt .nE) i2 rh2 eo2 hne
              have h1' : is1.length < i2.length := by
                rw [hi0s]
                simp
              omega
            obtain ⟨eseq, hr2s, heseq_head, heseq_valid, heseq_fringe⟩ :=
              hih is1 .nEseq is2 r2s eo2s hlen_is1 hnts
            obtain ⟨es, hrh2, hes_head, hes_valid, hes_fringe⟩ := hih i1 .nE i2 rh2 eo2 hlen1 hne
            have hrh3 : rh3 = [.leaf (.tok .semicolonT, l1s), eseq,
                .leaf (.tok .rparT, l3s)] := by
              rw [heqs, hr2s]
              simp
            rw [hrh, hrh2, hrh3] at hpts
            simp only [List.singleton_append, pegEbaseParenFn, Flapjack.Misc.Grammar.destLf,
              Flapjack.Misc.Grammar.destTokSym] at hpts
            refine ⟨mkNd (mkNT .nEbase) [.leaf (.tok .lparT, l0),
              mkNd (mkNT .nEseq) [es, .leaf (.tok .semicolonT, l1s), eseq],
              .leaf (.tok .rparT, l3s)], hpts, ?_, ?_, ?_⟩
            · simp only [treeHead_mkNd]
            · rw [validLptree_mkNd]
              refine ⟨?_, ?_⟩
              · simp only [List.map_cons, List.map_nil, treeHead_mkNd, treeHead_leaf,
                  cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
                  FUPDATE_LIST_HOL_cons]
                exact ⟨_, rfl, Or.inl rfl⟩
              · intro pt hpt
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
                rcases hpt with rfl | rfl | rfl
                · exact validLptree_leaf cmlG _
                · rw [validLptree_mkNd]
                  refine ⟨?_, ?_⟩
                  · simp only [List.map_cons, List.map_nil, treeHead_leaf,
                      hes_head, heseq_head, cmlG, HolFiniteMapExact.updateListEq,
                      HolFiniteMapExact.empty, FUPDATE_LIST_HOL_cons]
                    exact ⟨_, rfl, Or.inl rfl⟩
                  · intro pt hpt2
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt2
                    rcases hpt2 with rfl | rfl | rfl
                    · exact hes_valid
                    · exact validLptree_leaf cmlG _
                    · exact heseq_valid
                · exact validLptree_leaf cmlG _
            · simp [hi0, hi0s, hi2s, his2, hi3, hes_fringe, heseq_fringe, realFringe_mkNd,
                Flapjack.Misc.Grammar.realFringe, Prod.map, id_eq]
          · -- the empty tail of `choicelCml []` cannot succeed
            rcases hres4 with ⟨hres4_s, hx4⟩ | ⟨hres4_f, hx4⟩
            · rw [hres4_s] at htail3
              obtain ⟨fl, fe, hfail⟩ := choicelCml_nil_fail i2 _ htail3
              simp at hfail
            · simp at hx4
        · simp at hx
    · simp at hx

end Flapjack.CakeParser
