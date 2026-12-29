module

public import Flapjack.CakeParser.PegSound
public import Flapjack.CakeParser.PegWrongTok
public import Flapjack.CakeParser.PegComplete

@[expose] public section

/-! Counterpart for the pinned original
`cakeml/compiler/parsing/proofs/pegSoundScript.sml`: the `ptPapply_lemma`
induction on the input-length limit that `peg_sound`'s `nPapp` case needs.  The
`Peg0` facts for the `nPbase` neighbourhood are proved here from the reviewed
`peg0_*` laws, because HOL discharges them with `simp[]` over its generated
`cmlPEG` bundles, which Lean does not have. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Location
open Flapjack.Misc.Peg

private abbrev PT := Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs
private abbrev MlStr := (List Flapjack.Basis.Pure.MlString.HolChar)
private abbrev PSym := PegSym Token Nonterminal (List PT) MlStr

/-- The head of a leaf is its symbol. -/
private theorem treeHead_leaf {α β loc : Type} (s : Flapjack.Misc.Grammar.Symbol α β)
    (l : loc) :
    Flapjack.Misc.Grammar.treeHead (.leaf (s, l) : Flapjack.Misc.Grammar.ParseTree α β loc) = s :=
  rfl

/-- The empty `choicelCml` is never `Peg0`. -/
private theorem not_peg0_choicel_nil {α β δ ε : Type} (G : Peg α β (List δ) ε) :
    ¬ Peg0 G (choicelCml ([] : List (PegSym α β (List δ) ε))) := by
  rw [(peg0_choicel G (.empty ([] : List δ)) []).1]
  exact fun h => h

/-- The recursive `choicelCml` `Peg0` equation, as a rewrite rule. -/
private theorem peg0_choicel_cons {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (h : PegSym α β (List δ) ε) (t : List (PegSym α β (List δ) ε)) :
    Peg0 G (choicelCml (h :: t)) ↔ Peg0 G h ∨ PegFail G h ∧ Peg0 G (choicelCml t) :=
  (peg0_choicel G h t).2

/-- The recursive `seqlCml` `Peg0` equation, as a rewrite rule. -/
private theorem peg0_seql_cons {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (f : List δ → List δ) (h : PegSym α β (List δ) ε)
    (t : List (PegSym α β (List δ) ε)) :
    Peg0 G (seqlCml (h :: t) f) ↔ Peg0 G h ∧ Peg0 G (seqlCml t id) :=
  (peg0_seql G f h t).2

/-- A `choicelCml` whose head and tail are both non-`Peg0` is non-`Peg0`. -/
private theorem not_peg0_choicel_cons {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (h : PegSym α β (List δ) ε) (t : List (PegSym α β (List δ) ε))
    (hh : ¬ Peg0 G h) (ht : ¬ Peg0 G (choicelCml t)) :
    ¬ Peg0 G (choicelCml (h :: t)) := by
  rw [peg0_choicel_cons]
  rintro (h1 | ⟨-, h2⟩)
  · exact hh h1
  · exact ht h2

/-- A `choicelCml` over a list of non-`Peg0` expressions is non-`Peg0`. -/
private theorem not_peg0_choicel_all (l : List PSym)
    (h : ∀ s, s ∈ l → ¬ Peg0 cmlPEG s) : ¬ Peg0 cmlPEG (choicelCml l) := by
  induction l with
  | nil => exact not_peg0_choicel_nil cmlPEG
  | cons hd tl ih =>
    refine not_peg0_choicel_cons cmlPEG hd tl (h hd (by simp)) (ih ?_)
    intro s hs
    exact h s (by simp [hs])

/-- A `seqlCml` whose head is non-`Peg0` is non-`Peg0`. -/
private theorem not_peg0_seql_cons {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (f : List δ → List δ) (h : PegSym α β (List δ) ε) (t : List (PegSym α β (List δ) ε))
    (hh : ¬ Peg0 G h) : ¬ Peg0 G (seqlCml (h :: t) f) := by
  rw [peg0_seql_cons]
  exact fun h1 => hh h1.1

/-- `nV` is never `Peg0`. -/
private theorem not_peg0_nV : ¬ Peg0 cmlPEG (.nt (mkNT .nV) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    simp only [pegV] at hrule
    rw [peg0_choicel_cons] at hrule
    rcases hrule with h1 | ⟨-, h2⟩
    · exact peg0_tok cmlPEG _ _ h1
    · rw [peg0_choicel_cons] at h2
      rcases h2 with h3 | ⟨-, h4⟩
      · rw [peg0_pegf] at h3
        rw [peg0_tokSymP] at h3
        exact h3
      · exact not_peg0_choicel_nil cmlPEG h4

/-- `nUQConstructorName` is never `Peg0`. -/
private theorem not_peg0_nUQConstructorName :
    ¬ Peg0 cmlPEG (.nt (mkNT .nUQConstructorName) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    simp only [pegUQConstructorName] at hrule
    exact peg0_tok cmlPEG _ _ hrule

/-- `nConstructorName` is never `Peg0`. -/
private theorem not_peg0_nConstructorName : ¬ Peg0 cmlPEG (.nt (mkNT .nConstructorName) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    rw [peg0_choicel_cons] at hrule
    rcases hrule with h1 | ⟨-, h2⟩
    · rw [peg0_pegf] at h1
      exact not_peg0_nUQConstructorName h1
    · rw [peg0_choicel_cons] at h2
      rcases h2 with h3 | ⟨-, h4⟩
      · exact peg0_tok cmlPEG _ _ h3
      · exact not_peg0_choicel_nil cmlPEG h4

/-- `nPtuple` is never `Peg0`. -/
private theorem not_peg0_nPtuple : ¬ Peg0 cmlPEG (.nt (mkNT .nPtuple) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    rw [peg0_choicel_cons] at hrule
    rcases hrule with h1 | ⟨-, h2⟩
    · rw [peg0_seql_cons] at h1
      exact (peg0_tokeq cmlPEG _).mp h1.1
    · rw [peg0_choicel_cons] at h2
      rcases h2 with h3 | ⟨-, h4⟩
      · rw [peg0_seql_cons] at h3
        exact (peg0_tokeq cmlPEG _).mp h3.1
      · exact not_peg0_choicel_nil cmlPEG h4

/-- `nPbase` is never `Peg0`. -/
private theorem not_peg0_nPbase : ¬ Peg0 cmlPEG (.nt (mkNT .nPbase) id) := by
  intro h0
  cases h0 with
  | nt n' f rule' hlook' hrule =>
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons] at hlook'
    obtain rfl := Option.some.inj hlook'
    rw [peg0_pegf] at hrule
    refine not_peg0_choicel_all _ ?_ hrule
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_peg0_nV
    · exact not_peg0_nConstructorName
    · exact peg0_tok cmlPEG _ _
    · exact peg0_tok cmlPEG _ _
    · exact peg0_tok cmlPEG _ _
    · exact not_peg0_nPtuple
    · exact (peg0_tokeq cmlPEG _).mp
    · exact not_peg0_seql_cons cmlPEG _ _ _ (peg0_tokeq cmlPEG _).mp
    · exact not_peg0_seql_cons cmlPEG _ _ _ (peg0_tokeq cmlPEG _).mp

/-- Original `ptPapply_lemma` (`pegSoundScript.sml:447`): the `nPapp` chain
    built from a list of `nPbase` parses is a valid `nPapp` tree whose fringe is
    the concatenation of the parts.  HOL leaves `i` free in the statement; Lean
    binds it after `err`.

    Q27 disclosure: the Lean proof is about thirteen times HOL's twenty-two-line
    script.  HOL gets `¬peg0 cmlPEG (nt (mkNT nPbase) I)` from `simp[]` over its
    generated `cmlPEG` rule bundle and its `peg0` simp set; Lean has neither, so
    `not_peg0_nPbase` and its four supporting nonterminal facts are proved here
    from the reviewed `peg0_*` laws by unfolding `cmlPEG.rules.lookup` directly.
    The rest follows HOL's induction on `limit` and its two `peg_eval_list`
    cases. -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "ptPapply_lemma"]
theorem ptPapply_lemma :
    ∀ (limit : Nat),
      (∀ (i0 : List (Token × Locs)) (i : List (Token × Locs))
          (pts : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
          (eo : Option (Locs × (List Flapjack.Basis.Pure.MlString.HolChar))),
          i0.length < limit →
          PegEval cmlPEG (i0, .nt (mkNT .nPbase) id) (.success i pts eo) →
          ∃ pt, pts = [pt] ∧
            Flapjack.Misc.Grammar.treeHead pt = .nt (mkNT .nPbase) ∧
            Flapjack.Misc.Grammar.validLptree cmlG pt ∧
            i0.map (Prod.map .tok id) =
              Flapjack.Misc.Grammar.realFringe pt ++ i.map (Prod.map .tok id)) →
      ∀ (ptlist : List (List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs)))
        (pt0 acc : Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs)
        (i0 : List (Token × Locs))
        (err : Locs × (List Flapjack.Basis.Pure.MlString.HolChar))
        (i : List (Token × Locs)),
        PegEvalList cmlPEG (i0, .nt (mkNT .nPbase) id) (i, ptlist, err) ∧
        Flapjack.Misc.Grammar.treeHead pt0 = .nt (mkNT .nPbase) ∧
        Flapjack.Misc.Grammar.validLptree cmlG pt0 ∧
        Flapjack.Misc.Grammar.treeHead acc = .nt (mkNT .nPConApp) ∧
        Flapjack.Misc.Grammar.validLptree cmlG acc ∧
        i0.length < limit →
        ∃ pt, ptPapply0 acc (pt0 :: ptlist.flatten) = [pt] ∧
          Flapjack.Misc.Grammar.treeHead pt = .nt (mkNT .nPapp) ∧
          Flapjack.Misc.Grammar.validLptree cmlG pt ∧
          Flapjack.Misc.Grammar.realFringe acc ++ Flapjack.Misc.Grammar.realFringe pt0 ++
            i0.map (Prod.map .tok id) =
          Flapjack.Misc.Grammar.realFringe pt ++ i.map (Prod.map .tok id) := by
  intro limit
  induction limit with
  | zero =>
    intro hbase ptlist pt0 acc i0 err i h
    obtain ⟨-, -, -, -, -, hlen⟩ := h
    omega
  | succ n ih =>
    intro hbase ptlist pt0 acc i0 err i h
    obtain ⟨hlist, hpt0_head, hpt0_valid, hacc_head, hacc_valid, hlen⟩ := h
    have hbase' : ∀ (i0 : List (Token × Locs)) (i : List (Token × Locs))
        (pts : List PT) (eo : Option (Locs × MlStr)),
        i0.length < n →
        PegEval cmlPEG (i0, .nt (mkNT .nPbase) id) (.success i pts eo) →
        ∃ pt, pts = [pt] ∧ Flapjack.Misc.Grammar.treeHead pt = .nt (mkNT .nPbase) ∧
          Flapjack.Misc.Grammar.validLptree cmlG pt ∧
          i0.map (Prod.map .tok id) =
            Flapjack.Misc.Grammar.realFringe pt ++ i.map (Prod.map .tok id) :=
      fun i0 i pts eo hlt hev => hbase i0 i pts eo (by omega) hev
    cases hlist with
    | listNil e s fl fe hfail =>
      -- the list stopped immediately: one `nPapp` node over `acc` and `pt0`
      refine ⟨mkNd (mkNT .nPapp) [acc, pt0], ?_, ?_, ?_, ?_⟩
      · simp only [List.flatten_nil, bindNT, bindNT0,
          mkNd, ptPapply0]
      · simp only [treeHead_mkNd]
      · rw [validLptree_mkNd]
        refine ⟨?_, ?_⟩
        · simp only [List.map_cons, List.map_nil]
          rw [hacc_head, hpt0_head]
          simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
            FUPDATE_LIST_HOL_cons]
          exact ⟨_, rfl, Or.inl rfl⟩
        · intro pt hpt
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
          rcases hpt with rfl | rfl
          · exact hacc_valid
          · exact hpt0_valid
      · simp only [realFringe_mkNd, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.append_assoc]
    | listCons e eo0 eo s0 s1 s2 c cs hcons htail =>
      obtain ⟨pt1, hc_eq, hpt1_head, hpt1_valid, hi0_fringe⟩ :=
        hbase i0 s1 c eo0 (by omega) hcons
      have hlen1 : s1.length < i0.length :=
        not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nPbase) id) i0 s1 c eo0 not_peg0_nPbase hcons
      have hmkNd_valid :
          Flapjack.Misc.Grammar.validLptree cmlG (mkNd (mkNT .nPConApp) [acc, pt0]) := by
        rw [validLptree_mkNd]
        refine ⟨?_, ?_⟩
        · simp only [List.map_cons, List.map_nil]
          rw [hacc_head, hpt0_head]
          simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
            FUPDATE_LIST_HOL_cons]
          exact ⟨_, rfl, Or.inr rfl⟩
        · intro pt hpt
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
          rcases hpt with rfl | rfl
          · exact hacc_valid
          · exact hpt0_valid
      obtain ⟨pt, hpapply, hhead, hvalid, hfringe⟩ :=
        ih hbase' cs pt1 (mkNd (mkNT .nPConApp) [acc, pt0]) s1 err i
          ⟨htail, hpt1_head, hpt1_valid, by simp only [treeHead_mkNd], hmkNd_valid, by omega⟩
      refine ⟨pt, ?_, hhead, hvalid, ?_⟩
      · rw [hc_eq]
        simp only [List.flatten_cons, mkNd] at hpapply ⊢
        exact hpapply
      · rw [hi0_fringe, ← hfringe]
        simp only [realFringe_mkNd, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.append_assoc]

end Flapjack.CakeParser
