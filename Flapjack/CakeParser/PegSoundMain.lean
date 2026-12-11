module

public import Flapjack.CakeParser.PegSound
public import Flapjack.CakeParser.PegWrongTok
public import Flapjack.CakeParser.CmlPegProps
public import Flapjack.CakeParser.GramProps

@[expose] public section

/-! Counterpart for `peg_sound` (`cakeml/compiler/parsing/proofs/pegSoundScript.sml:499`).

HOL proves the statement by a well-founded induction over the LEX order on
`(LENGTH i0, NT_rank N)` and then splits on the `cmlPEG` rule table
(`cmlpeg_rules_applied`), one case per nonterminal.  Lean has no
`cmlpeg_rules_applied`/`cmlG_applied` bundle, so the rule table is read with
per-nonterminal lookup lemmas and the `cmlG` production obligation is
discharged by unfolding the reviewed `cmlG` entry.

The induction is rendered as a strong induction on the encoded measure
`i0.length * 100 + ntRank N`; every `NT_rank` is below 100, so `<` on this
measure is exactly HOL's `LEX (measure LENGTH) (measure NT_rank)`.  The
per-nonterminal cases are private lemmas taking the "all smaller measures"
hypothesis explicitly, so each case can be committed on its own. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Location
open Flapjack.Misc.Peg
open Flapjack.Basis.Pure.MlString

private abbrev PT := Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs
private abbrev PSym :=
  PegSym Token Nonterminal (List PT) Flapjack.Basis.Pure.MlString.MlString
private abbrev MlStr := Flapjack.Basis.Pure.MlString.MlString

/-- HOL's conclusion for a successful parse of `nt N I` from `i0`. -/
private def PegSoundAt (N : Sum Nonterminal Nat) (i0 : List (Token × Locs)) : Prop :=
  ∀ (i : List (Token × Locs)) (pts : List PT) (eo : Option (Locs × MlStr)),
    PegEval cmlPEG (i0, .nt N id) (.success i pts eo) →
      ∃ pt : PT, pts = [pt] ∧ Flapjack.Misc.Grammar.treeHead pt = .nt N ∧
        Flapjack.Misc.Grammar.validLptree cmlG pt ∧
        i0.map (Prod.map .tok id) = Flapjack.Misc.Grammar.realFringe pt ++
          i.map (Prod.map .tok id)

/-- The induction hypothesis of `peg_sound`: every strictly smaller measure. -/
private def PegSoundBelow (N : Sum Nonterminal Nat) (i0 : List (Token × Locs)) : Prop :=
  ∀ (N' : Sum Nonterminal Nat) (i0' : List (Token × Locs)),
    i0'.length * 100 + ntRank N' < i0.length * 100 + ntRank N → PegSoundAt N' i0'

/-- Opening a case: invert the `cmlPEG` rule lookup of the nonterminal. -/
private theorem pegSound_rule_split {n : Nonterminal} {i0 : List (Token × Locs)}
    {i : List (Token × Locs)} {pts : List PT} {eo : Option (Locs × MlStr)} {rule : PSym}
    (h : PegEval cmlPEG (i0, .nt (mkNT n) id) (.success i pts eo))
    (hlook : cmlPEG.rules.lookup (mkNT n) = some rule) :
    PegEval cmlPEG (i0, rule) (.success i pts eo) := by
  rw [peg_eval_NT_SOME] at h
  obtain ⟨r0, rule', hpts, hlook', hrule⟩ := h
  rw [hlook] at hlook'
  obtain rfl := Option.some.inj hlook'
  subst hpts
  exact hrule

/-- A successful `.choice s1 s2 sumID` comes from one branch, keeping the
    result; the error option may differ. -/
private theorem pegEval_choice_sumID {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (i0 : List (α × Locs)) (s1 s2 : PegSym α β (List δ) ε)
    (i : List (α × Locs)) (r : List δ) (eo : Option (Locs × ε))
    (h : PegEval G (i0, .choice s1 s2 sumID) (.success i r eo)) :
    (∃ eo1, PegEval G (i0, s1) (.success i r eo1)) ∨
      ∃ eo1, PegEval G (i0, s2) (.success i r eo1) := by
  rw [peg_eval_choice G i0 s1 s2 sumID (.success i r eo)] at h
  rcases h with ⟨sr, h1, hs, hx⟩ | ⟨i2, r2, eo2, _, _, h1, h2, hx⟩ |
    ⟨_, _, _, _, _, _, hx⟩
  · cases sr with
    | success a b c =>
      simp only [resultmap, PegResult.success.injEq] at hx
      obtain ⟨rfl, hr, -⟩ := hx
      simp only [sumID] at hr
      subst hr
      exact Or.inl ⟨c, h1⟩
    | failure fl fe => simp [isSuccess] at hs
  · simp only [PegResult.success.injEq] at hx
    obtain ⟨rfl, hr, -⟩ := hx
    simp only [sumID] at hr
    subst hr
    exact Or.inr ⟨eo2, h2⟩
  · cases hx

/-- A successful `choicelCml l` comes from one listed expression, keeping the
    result. -/
private theorem pegEval_choicelCml_success_result {α β δ ε : Type}
    (G : Peg α β (List δ) ε) (l : List (PegSym α β (List δ) ε))
    (i0 : List (α × Locs)) (i : List (α × Locs)) (r : List δ)
    (eo : Option (Locs × ε))
    (h : PegEval G (i0, choicelCml l) (.success i r eo)) :
    ∃ a ∈ l, ∃ eo1, PegEval G (i0, a) (.success i r eo1) := by
  revert i0 i r eo
  induction l with
  | nil =>
    intro i0 i r eo h
    simp only [choicelCml] at h
    exact absurd h (pegEval_notEmpty_fail G i0 i r eo)
  | cons a t ih =>
    intro i0 i r eo h
    simp only [choicelCml] at h
    rcases pegEval_choice_sumID G i0 a (choicelCml t) i r eo h with ⟨eo1, h1⟩ | ⟨eo1, h1⟩
    · exact ⟨a, List.mem_cons_self .., eo1, h1⟩
    · obtain ⟨b, hb, eo2, hb'⟩ := ih i0 i r eo1 h1
      exact ⟨b, List.mem_cons_of_mem _ hb, eo2, hb'⟩

/-- A successful `pegfCml sym f` is a successful `sym` with `f` applied. -/
private theorem pegfCml_success {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (sym : PegSym α β (List δ) ε) (f : List δ → List δ)
    (i0 i : List (α × Locs)) (r : List δ) (eo : Option (Locs × ε))
    (h : PegEval G (i0, pegfCml sym f) (.success i r eo)) :
    ∃ r0 eo0, PegEval G (i0, sym) (.success i r0 eo0) ∧ r = f r0 := by
  obtain ⟨r0, h0, hc⟩ := (pegEval_pegfCml_cases G sym f i0 (.success i r eo)).mp h
  rcases hc with ⟨fl, fe, hx, hx2⟩ | ⟨i', r', eo', hx, hx2⟩
  · cases hx2
    cases hx
  · simp only [PegResult.success.injEq] at hx2
    obtain ⟨rfl, hr, -⟩ := hx2
    subst hr
    rw [hx] at h0
    exact ⟨r', eo', h0, rfl⟩

/-! ## Token-headed nodes -/

/-- The single-token node's four obligations. -/
private theorem tokNode_finish {n : Nonterminal} {tk : Token} {l : Locs}
    {prods : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) → Prop}
    (hlookG : cmlG.rules.lookup (mkNT n) = some prods)
    (hprod : prods [.tok tk])
    (i : List (Token × Locs)) :
    ∃ pt : PT, [mkNd (mkNT n) [.leaf (.tok tk, l)]] = [pt] ∧
      Flapjack.Misc.Grammar.treeHead pt = .nt (mkNT n) ∧
      Flapjack.Misc.Grammar.validLptree cmlG pt ∧
      ((tk, l) :: i).map (Prod.map .tok id) =
        Flapjack.Misc.Grammar.realFringe pt ++ i.map (Prod.map .tok id) := by
  refine ⟨mkNd (mkNT n) [.leaf (.tok tk, l)], rfl, ?_, ?_, ?_⟩
  · rw [treeHead_mkNd]
  · rw [validLptree_mkNd]
    refine ⟨⟨prods, hlookG, ?_⟩, ?_⟩
    · simpa [Flapjack.Misc.Grammar.treeHead] using hprod
    · intro pt hpt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
      subst hpt
      simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
        Flapjack.Misc.Grammar.validPtree]
  · rw [realFringe_mkNd]
    simp [Flapjack.Misc.Grammar.realFringe]

/-- A nonterminal whose rule is a single `.tok P f` producing the `n` node. -/
private theorem pegSound_tokNode {n : Nonterminal} {P : Token → Bool}
    {prods : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) → Prop}
    (hlookP : cmlPEG.rules.lookup (mkNT n) =
      some (.tok P (fun t => bindNT n (mktokLf t))))
    (hlookG : cmlG.rules.lookup (mkNT n) = some prods)
    (hbridge : ∀ tk : Token, P tk = true → prods [.tok tk])
    (i0 : List (Token × Locs)) : PegSoundAt (mkNT n) i0 := by
  intro i pts eo h
  have hrule := pegSound_rule_split h hlookP
  rw [peg_eval_tok_SOME] at hrule
  obtain ⟨tk, l, hP, hi0, hpts, -⟩ := hrule
  subst hi0
  subst hpts
  exact tokNode_finish hlookG (hbridge tk hP) i

/-- A nonterminal whose rule is `pegfCml (.tok P …) (bindNT n)`. -/
private theorem pegSound_pegfTokNode {n : Nonterminal} {P : Token → Bool}
    {prods : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) → Prop}
    (hlookP : cmlPEG.rules.lookup (mkNT n) =
      some (pegfCml (.tok P (fun t => mktokLf t)) (bindNT n)))
    (hlookG : cmlG.rules.lookup (mkNT n) = some prods)
    (hbridge : ∀ tk : Token, P tk = true → prods [.tok tk])
    (i0 : List (Token × Locs)) : PegSoundAt (mkNT n) i0 := by
  intro i pts eo h
  have hrule := pegSound_rule_split h hlookP
  obtain ⟨r0, eo0, h0, hpts⟩ := pegfCml_success cmlPEG _ (bindNT n) i0 i pts eo hrule
  rw [peg_eval_tok_SOME] at h0
  obtain ⟨tk, l, hP, hi0, hr0, -⟩ := h0
  subst hi0
  subst hr0
  subst hpts
  exact tokNode_finish hlookG (hbridge tk hP) i

/-! ## `cmlG` rule lookups -/

private theorem cmlG_lookup_StructName :
    cmlG.rules.lookup (mkNT .nStructName) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        ∃ s, s ≠ Flapjack.Basis.Pure.MlString.ofString "" ∧ rhs = [.tok (.alphaT s)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_UQConstructorName :
    cmlG.rules.lookup (mkNT .nUQConstructorName) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        ∃ s, s ≠ Flapjack.Basis.Pure.MlString.ofString "" ∧
          Flapjack.Basis.Pure.MlString.isUpperChar (Flapjack.Basis.Pure.MlString.strsub s 0)
            = true ∧
          rhs = [.tok (.alphaT s)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_TyvarN :
    cmlG.rules.lookup (mkNT .nTyvarN) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        ∃ m, rhs = [.tok (.tyvarT m)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_UQTyOp :
    cmlG.rules.lookup (mkNT .nUQTyOp) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        (∃ m, rhs = [.tok (.alphaT m)]) ∨ (∃ m, rhs = [.tok (.symbolT m)])) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-! ## Guards -/

/-- The `pegStructName` guard decomposes into a nonempty `AlphaT` token. -/
private theorem pegStructName_head {t : Token} :
    (decide (((destAlphaT t).bind (fun s =>
        if s ≠ ofString "" then some () else none)) = some ()) = true) ↔
      ∃ s, t = Token.alphaT s ∧ s ≠ ofString "" := by
  rw [decide_eq_true_eq]
  cases t
  all_goals simp [destAlphaT]

/-- The `pegUQConstructorName` guard decomposes into an uppercase `AlphaT`. -/
private theorem pegUQConstructorName_head {t : Token} :
    (decide (((destAlphaT t).bind (fun s =>
        if s ≠ ofString "" ∧ isUpperChar (strsub s 0) then some () else none)) = some ())
        = true) ↔
      ∃ s, t = Token.alphaT s ∧ s ≠ ofString "" ∧ isUpperChar (strsub s 0) = true := by
  rw [decide_eq_true_eq]
  cases t
  all_goals simp [destAlphaT]

/-- `isTyvarT` recognises exactly the `TyvarT` tokens. -/
private theorem isTyvarT_eq {t : Token} (h : isTyvarT t = true) :
    ∃ m, t = Token.tyvarT m := by
  cases t
  all_goals simp [isTyvarT] at h ⊢

/-- `isAlphaSym` recognises exactly the `AlphaT`/`SymbolT` tokens. -/
private theorem isAlphaSym_cases {t : Token} (h : isAlphaSym t = true) :
    (∃ m, t = Token.alphaT m) ∨ ∃ m, t = Token.symbolT m := by
  cases t
  all_goals simp [isAlphaSym] at h ⊢

/-! ## The token-headed cases -/

/-- Original `peg_sound` case `nStructName`. -/
private theorem pegSound_nStructName (i0 : List (Token × Locs))
    (_ih : PegSoundBelow (mkNT .nStructName) i0) : PegSoundAt (mkNT .nStructName) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nStructName) =
      some (pegStructName (ε := MlStr)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  refine pegSound_tokNode (P := fun t => decide (((destAlphaT t).bind (fun s =>
      if s ≠ Flapjack.Basis.Pure.MlString.ofString "" then some () else none)) = some ()))
    hlook cmlG_lookup_StructName ?_ i0
  · intro tk hP
    obtain ⟨s, hs, hne⟩ := pegStructName_head.mp hP
    subst hs
    exact ⟨s, hne, rfl⟩

/-- Original `peg_sound` case `nUQConstructorName`. -/
private theorem pegSound_nUQConstructorName (i0 : List (Token × Locs))
    (_ih : PegSoundBelow (mkNT .nUQConstructorName) i0) :
    PegSoundAt (mkNT .nUQConstructorName) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nUQConstructorName) =
      some (pegUQConstructorName (ε := MlStr)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT,
      pegUQConstructorName]
    simp
  refine pegSound_tokNode (P := fun t => decide (((destAlphaT t).bind (fun s =>
      if s ≠ Flapjack.Basis.Pure.MlString.ofString "" ∧
        Flapjack.Basis.Pure.MlString.isUpperChar (Flapjack.Basis.Pure.MlString.strsub s 0)
        then some () else none)) = some ()))
    hlook cmlG_lookup_UQConstructorName ?_ i0
  · intro tk hP
    obtain ⟨s, hs, hne, hupper⟩ := pegUQConstructorName_head.mp hP
    subst hs
    exact ⟨s, hne, hupper, rfl⟩

/-- Original `peg_sound` case `nTyvarN`. -/
private theorem pegSound_nTyvarN (i0 : List (Token × Locs))
    (_ih : PegSoundBelow (mkNT .nTyvarN) i0) : PegSoundAt (mkNT .nTyvarN) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nTyvarN) =
      some (pegfCml (.tok isTyvarT (fun t => mktokLf t)) (bindNT .nTyvarN)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  refine pegSound_pegfTokNode (P := isTyvarT) hlook cmlG_lookup_TyvarN ?_ i0
  · intro tk hP
    obtain ⟨m, hm⟩ := isTyvarT_eq hP
    subst hm
    exact ⟨m, rfl⟩

/-- Original `peg_sound` case `nUQTyOp`. -/
private theorem pegSound_nUQTyOp (i0 : List (Token × Locs))
    (_ih : PegSoundBelow (mkNT .nUQTyOp) i0) : PegSoundAt (mkNT .nUQTyOp) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nUQTyOp) =
      some (pegfCml (.tok isAlphaSym (fun t => mktokLf t)) (bindNT .nUQTyOp)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  refine pegSound_pegfTokNode (P := isAlphaSym) hlook cmlG_lookup_UQTyOp ?_ i0
  · intro tk hP
    rcases isAlphaSym_cases hP with ⟨m, hm⟩ | ⟨m, hm⟩
    · subst hm
      exact Or.inl ⟨m, rfl⟩
    · subst hm
      exact Or.inr ⟨m, rfl⟩

/-! ## Branch helpers -/

/-- A bare `tokeq t` branch: the head token is `t` and the result is its leaf. -/
private theorem tokeqResult {t : Token} {i0 i : List (Token × Locs)} {r0 : List PT}
    {eo : Option (Locs × MlStr)}
    (h : PegEval cmlPEG (i0, tokeq t) (.success i r0 eo)) :
    ∃ l0, i0 = (t, l0) :: i ∧ r0 = [.leaf (.tok t, l0)] := by
  rw [tokeq, peg_eval_tok_SOME] at h
  obtain ⟨tk, l0, hP, hi0, hr0, -⟩ := h
  simp at hP
  subst tk
  have hr : r0 = [.leaf (.tok t, l0)] := by
    rw [hr0]
    simp [mktokLf]
  exact ⟨l0, hi0, hr⟩

/-- A bare `.tok P (fun t => bindNT n (mktokLf t))` branch. -/
private theorem tokBranch {n : Nonterminal} {P : Token → Bool}
    {prods : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) → Prop}
    (hlookG : cmlG.rules.lookup (mkNT n) = some prods)
    (hbridge : ∀ tk : Token, P tk = true → prods [.tok tk])
    {i0 i : List (Token × Locs)} {pts : List PT} {eo : Option (Locs × MlStr)}
    (h : PegEval cmlPEG (i0, .tok P (fun t => bindNT n (mktokLf t))) (.success i pts eo)) :
    ∃ pt : PT, pts = [pt] ∧ Flapjack.Misc.Grammar.treeHead pt = .nt (mkNT n) ∧
      Flapjack.Misc.Grammar.validLptree cmlG pt ∧
      i0.map (Prod.map .tok id) = Flapjack.Misc.Grammar.realFringe pt ++
        i.map (Prod.map .tok id) := by
  rw [peg_eval_tok_SOME] at h
  obtain ⟨tk, l0, hP, hi0, hpts, -⟩ := h
  subst hi0
  subst hpts
  exact tokNode_finish hlookG (hbridge tk hP) i

/-- A bare `tokeq t` branch of a `pegfCml (choicelCml …) (bindNT n)` rule. -/
private theorem tokeqNodeBranch {n : Nonterminal} {t : Token}
    {prods : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) → Prop}
    (hlookG : cmlG.rules.lookup (mkNT n) = some prods)
    (hprod : prods [.tok t])
    {i0 i : List (Token × Locs)} {r0 : List PT} {eo : Option (Locs × MlStr)}
    (h : PegEval cmlPEG (i0, tokeq t) (.success i r0 eo)) :
    ∃ pt : PT, [mkNd (mkNT n) r0] = [pt] ∧
      Flapjack.Misc.Grammar.treeHead pt = .nt (mkNT n) ∧
      Flapjack.Misc.Grammar.validLptree cmlG pt ∧
      i0.map (Prod.map .tok id) = Flapjack.Misc.Grammar.realFringe pt ++
        i.map (Prod.map .tok id) := by
  obtain ⟨l0, hi0, hr0⟩ := tokeqResult h
  subst hi0
  subst hr0
  exact tokNode_finish hlookG hprod i

/-- A bare `tokSymP P` branch of a `pegfCml (choicelCml …) (bindNT n)` rule. -/
private theorem tokSymPBranch {n : Nonterminal} {P : MlStr → Bool}
    {prods : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) → Prop}
    (hlookG : cmlG.rules.lookup (mkNT n) = some prods)
    (hbridge : ∀ s : MlStr, P s = true → prods [.tok (.symbolT s)])
    {i0 i : List (Token × Locs)} {r0 : List PT} {eo : Option (Locs × MlStr)}
    (h : PegEval cmlPEG (i0, tokSymP P) (.success i r0 eo)) :
    ∃ pt : PT, [mkNd (mkNT n) r0] = [pt] ∧
      Flapjack.Misc.Grammar.treeHead pt = .nt (mkNT n) ∧
      Flapjack.Misc.Grammar.validLptree cmlG pt ∧
      i0.map (Prod.map .tok id) = Flapjack.Misc.Grammar.realFringe pt ++
        i.map (Prod.map .tok id) := by
  rw [tokSymP, peg_eval_tok_SOME] at h
  obtain ⟨tk, l0, hP, hi0, hr0, -⟩ := h
  obtain ⟨s, hs, hvalid⟩ := tokSymP_head.mp (decide_eq_true_eq.mp hP)
  subst hs
  subst hi0
  subst hr0
  exact tokNode_finish hlookG (hbridge s hvalid) i

/-- A `pegfCml (.tok …) (bindNT n)` branch. -/
private theorem pegfTokBranch {n : Nonterminal} {P : Token → Bool}
    {prods : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) → Prop}
    (hlookG : cmlG.rules.lookup (mkNT n) = some prods)
    (hbridge : ∀ tk : Token, P tk = true → prods [.tok tk])
    {i0 i : List (Token × Locs)} {pts : List PT} {eo : Option (Locs × MlStr)}
    (h : PegEval cmlPEG (i0, pegfCml (.tok P (fun t => mktokLf t)) (bindNT n))
      (.success i pts eo)) :
    ∃ pt : PT, pts = [pt] ∧ Flapjack.Misc.Grammar.treeHead pt = .nt (mkNT n) ∧
      Flapjack.Misc.Grammar.validLptree cmlG pt ∧
      i0.map (Prod.map .tok id) = Flapjack.Misc.Grammar.realFringe pt ++
        i.map (Prod.map .tok id) := by
  obtain ⟨r0, _, h0, hpts⟩ := pegfCml_success cmlPEG _ (bindNT n) i0 i pts eo h
  rw [peg_eval_tok_SOME] at h0
  obtain ⟨tk, l0, hP, hi0, hr0, -⟩ := h0
  subst hi0
  subst hr0
  subst hpts
  exact tokNode_finish hlookG (hbridge tk hP) i

/-- A `pegfCml (tokeq t) (bindNT n)` branch. -/
private theorem pegfTokeqBranch {n : Nonterminal} {t : Token}
    {prods : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) → Prop}
    (hlookG : cmlG.rules.lookup (mkNT n) = some prods)
    (hprod : prods [.tok t])
    {i0 i : List (Token × Locs)} {pts : List PT} {eo : Option (Locs × MlStr)}
    (h : PegEval cmlPEG (i0, pegfCml (tokeq t) (bindNT n)) (.success i pts eo)) :
    ∃ pt : PT, pts = [pt] ∧ Flapjack.Misc.Grammar.treeHead pt = .nt (mkNT n) ∧
      Flapjack.Misc.Grammar.validLptree cmlG pt ∧
      i0.map (Prod.map .tok id) = Flapjack.Misc.Grammar.realFringe pt ++
        i.map (Prod.map .tok id) := by
  obtain ⟨r0, _, h0, hpts⟩ := pegfCml_success cmlPEG _ (bindNT n) i0 i pts eo h
  obtain ⟨l0, hi0, hr0⟩ := tokeqResult h0
  subst hi0
  subst hr0
  subst hpts
  exact tokNode_finish hlookG hprod i

/-! ## Guard characterisations -/

private theorem isInt_eq {t : Token} (h : isInt t = true) :
    ∃ m, t = Token.intT m := by
  cases t
  all_goals simp [isInt] at h ⊢

private theorem isString_eq {t : Token} (h : isString t = true) :
    ∃ m, t = Token.stringT m := by
  cases t
  all_goals simp [isString] at h ⊢

private theorem isCharT_eq {t : Token} (h : isCharT t = true) :
    ∃ m, t = Token.charT m := by
  cases t
  all_goals simp [isCharT] at h ⊢

private theorem isWordT_eq {t : Token} (h : isWordT t = true) :
    ∃ m, t = Token.wordT m := by
  cases t
  all_goals simp [isWordT] at h ⊢

private theorem destFFIT_some {t : Token} (h : (destFFIT t).isSome = true) :
    ∃ m, t = Token.ffiT m := by
  cases t
  all_goals simp [destFFIT] at h ⊢

/-- A `destLongidT` guard decomposes into a nonempty qualified identifier. -/
private theorem destLongidT_head {t : Token} :
    (decide (((destLongidT t).bind (fun p =>
        if p.2 ≠ ofString "" then some () else none)) = some ()) = true) ↔
      ∃ str s, t = Token.longidT str s ∧ s ≠ ofString "" := by
  rw [decide_eq_true_eq]
  cases t
  all_goals simp [destLongidT]

/-- A `destSymbolT` guard decomposes into a nonempty symbol token. -/
private theorem destSymbolT_head {t : Token} :
    (decide (((destSymbolT t).bind (fun s =>
        if s ≠ ofString "" then some () else none)) = some ()) = true) ↔
      ∃ s, t = Token.symbolT s ∧ s ≠ ofString "" := by
  rw [decide_eq_true_eq]
  cases t
  all_goals simp [destSymbolT]

/-! ## `cmlG` lookups for the literal and operator nonterminals -/

private theorem cmlG_lookup_Eliteral :
    cmlG.rules.lookup (mkNT .nEliteral) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        (∃ m, rhs = [.tok (.intT m)]) ∨ (∃ m, rhs = [.tok (.charT m)]) ∨
          (∃ m, rhs = [.tok (.stringT m)]) ∨ (∃ m, rhs = [.tok (.wordT m)]) ∨
          (∃ m, rhs = [.tok (.ffiT m)])) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_OpID :
    cmlG.rules.lookup (mkNT .nOpID) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        (∃ str s, s ≠ ofString "" ∧ rhs = [.tok (.longidT str s)]) ∨
          (∃ s, s ≠ ofString "" ∧ rhs = [.tok (.alphaT s)]) ∨
          (∃ s, s ≠ ofString "" ∧ rhs = [.tok (.symbolT s)]) ∨
          rhs = [.tok .starT] ∨ rhs = [.tok .equalsT]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_CompOps :
    cmlG.rules.lookup (mkNT .nCompOps) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.tok (.alphaT (ofString "o"))] ∨
          rhs = [.tok (.symbolT (ofString ":="))]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_ListOps :
    cmlG.rules.lookup (mkNT .nListOps) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        ∃ s, Grammar.validListSym (MlString.explode s) = true ∧
          rhs = [.tok (.symbolT s)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_AddOps :
    cmlG.rules.lookup (mkNT .nAddOps) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        ∃ s, Grammar.validAddSym (MlString.explode s) = true ∧
          rhs = [.tok (.symbolT s)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_MultOps :
    cmlG.rules.lookup (mkNT .nMultOps) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.tok (.alphaT (ofString "div"))] ∨
          rhs = [.tok (.alphaT (ofString "mod"))] ∨
          rhs = [.tok .starT] ∨
          (∃ s, Grammar.validMultSym (MlString.explode s) = true ∧
            rhs = [.tok (.symbolT s)])) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_RelOps :
    cmlG.rules.lookup (mkNT .nRelOps) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        (∃ s, Grammar.validRelSym (MlString.explode s) = true ∧
          rhs = [.tok (.symbolT s)]) ∨
          rhs = [.tok .equalsT]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-! ## The literal and operator cases -/

/-- Original `peg_sound` case `nEliteral`. -/
private theorem pegSound_nEliteral (i0 : List (Token × Locs))
    (_ih : PegSoundBelow (mkNT .nEliteral) i0) : PegSoundAt (mkNT .nEliteral) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nEliteral) = some (choicelCml [
      .tok isInt (fun t => bindNT .nEliteral (mktokLf t)),
      .tok isString (fun t => bindNT .nEliteral (mktokLf t)),
      .tok isCharT (fun t => bindNT .nEliteral (mktokLf t)),
      .tok isWordT (fun t => bindNT .nEliteral (mktokLf t)),
      .tok (fun t => (destFFIT t).isSome) (fun t => bindNT .nEliteral (mktokLf t))]) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨a, ha, _, h1⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i pts eo hrule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact tokBranch cmlG_lookup_Eliteral (fun tk hP => by
      obtain ⟨m, hm⟩ := isInt_eq hP
      subst hm
      exact Or.inl ⟨m, rfl⟩) h1
  · exact tokBranch cmlG_lookup_Eliteral (fun tk hP => by
      obtain ⟨m, hm⟩ := isString_eq hP
      subst hm
      exact Or.inr (Or.inr (Or.inl ⟨m, rfl⟩))) h1
  · exact tokBranch cmlG_lookup_Eliteral (fun tk hP => by
      obtain ⟨m, hm⟩ := isCharT_eq hP
      subst hm
      exact Or.inr (Or.inl ⟨m, rfl⟩)) h1
  · exact tokBranch cmlG_lookup_Eliteral (fun tk hP => by
      obtain ⟨m, hm⟩ := isWordT_eq hP
      subst hm
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩)))) h1
  · exact tokBranch cmlG_lookup_Eliteral (fun tk hP => by
      obtain ⟨m, hm⟩ := destFFIT_some hP
      subst hm
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨m, rfl⟩)))) h1

/-- Original `peg_sound` case `nOpID`. -/
private theorem pegSound_nOpID (i0 : List (Token × Locs))
    (_ih : PegSoundBelow (mkNT .nOpID) i0) : PegSoundAt (mkNT .nOpID) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nOpID) = some (choicelCml [
      .tok (fun t => (destLongidT t).bind (fun p =>
          if p.2 ≠ ofString "" then some () else none) = some ())
        (fun t => bindNT .nOpID (mktokLf t)),
      .tok (fun t => (destSymbolT t).bind (fun s =>
          if s ≠ ofString "" then some () else none) = some ())
        (fun t => bindNT .nOpID (mktokLf t)),
      .tok (fun t => (destAlphaT t).bind (fun s =>
          if s ≠ ofString "" then some () else none) = some ())
        (fun t => bindNT .nOpID (mktokLf t)),
      pegfCml (tokeq .starT) (bindNT .nOpID),
      pegfCml (tokeq .equalsT) (bindNT .nOpID)]) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨a, ha, _, h1⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i pts eo hrule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact tokBranch cmlG_lookup_OpID (fun tk hP => by
      obtain ⟨str, s, hs, hne⟩ := destLongidT_head.mp hP
      subst hs
      exact Or.inl ⟨str, s, hne, rfl⟩) h1
  · exact tokBranch cmlG_lookup_OpID (fun tk hP => by
      obtain ⟨s, hs, hne⟩ := destSymbolT_head.mp hP
      subst hs
      exact Or.inr (Or.inr (Or.inl ⟨s, hne, rfl⟩))) h1
  · exact tokBranch cmlG_lookup_OpID (fun tk hP => by
      obtain ⟨s, hs, hne⟩ := pegStructName_head.mp hP
      subst hs
      exact Or.inr (Or.inl ⟨s, hne, rfl⟩)) h1
  · exact pegfTokeqBranch cmlG_lookup_OpID (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h1
  · exact pegfTokeqBranch cmlG_lookup_OpID (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h1

/-- Original `peg_sound` case `nCompOps`. -/
private theorem pegSound_nCompOps (i0 : List (Token × Locs))
    (_ih : PegSoundBelow (mkNT .nCompOps) i0) : PegSoundAt (mkNT .nCompOps) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nCompOps) = some (pegfCml (choicelCml [
      tokeq (.symbolT (ofString ":=")),
      tokeq (.alphaT (ofString "o"))]) (bindNT .nCompOps)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨r0, eo0, h0, hpts⟩ := pegfCml_success cmlPEG _ (bindNT .nCompOps) i0 i pts eo hrule
  obtain ⟨a, ha, _, h1⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i r0 eo0 h0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  subst hpts
  rcases ha with rfl | rfl
  · exact tokeqNodeBranch cmlG_lookup_CompOps (Or.inr rfl) h1
  · exact tokeqNodeBranch cmlG_lookup_CompOps (Or.inl rfl) h1

/-- Original `peg_sound` case `nListOps`. -/
private theorem pegSound_nListOps (i0 : List (Token × Locs))
    (_ih : PegSoundBelow (mkNT .nListOps) i0) : PegSoundAt (mkNT .nListOps) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nListOps) =
      some (pegfCml (tokSymP (fun s => Grammar.validListSym (MlString.explode s)))
        (bindNT .nListOps)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  refine pegSound_pegfTokNode (P := fun t => decide (((destSymbolT t).bind (fun s =>
      if Grammar.validListSym (MlString.explode s) then some () else none)) = some ()))
    hlook cmlG_lookup_ListOps ?_ i0
  intro tk hP
  obtain ⟨s, hs, hvalid⟩ := tokSymP_head.mp (decide_eq_true_eq.mp hP)
  subst hs
  exact ⟨s, hvalid, rfl⟩

/-- Original `peg_sound` case `nAddOps`. -/
private theorem pegSound_nAddOps (i0 : List (Token × Locs))
    (_ih : PegSoundBelow (mkNT .nAddOps) i0) : PegSoundAt (mkNT .nAddOps) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nAddOps) =
      some (pegfCml (tokSymP (fun s => Grammar.validAddSym (MlString.explode s)))
        (bindNT .nAddOps)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  refine pegSound_pegfTokNode (P := fun t => decide (((destSymbolT t).bind (fun s =>
      if Grammar.validAddSym (MlString.explode s) then some () else none)) = some ()))
    hlook cmlG_lookup_AddOps ?_ i0
  intro tk hP
  obtain ⟨s, hs, hvalid⟩ := tokSymP_head.mp (decide_eq_true_eq.mp hP)
  subst hs
  exact ⟨s, hvalid, rfl⟩

/-- Original `peg_sound` case `nRelOps`. -/
private theorem pegSound_nRelOps (i0 : List (Token × Locs))
    (_ih : PegSoundBelow (mkNT .nRelOps) i0) : PegSoundAt (mkNT .nRelOps) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nRelOps) = some (pegfCml (choicelCml [
      tokeq .equalsT,
      tokSymP (fun s => Grammar.validRelSym (MlString.explode s))]) (bindNT .nRelOps)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨r0, eo0, h0, hpts⟩ := pegfCml_success cmlPEG _ (bindNT .nRelOps) i0 i pts eo hrule
  obtain ⟨a, ha, _, h1⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i r0 eo0 h0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  subst hpts
  rcases ha with rfl | rfl
  · exact tokeqNodeBranch cmlG_lookup_RelOps (Or.inr rfl) h1
  · exact tokSymPBranch cmlG_lookup_RelOps (fun s hvalid => Or.inl ⟨s, hvalid, rfl⟩) h1

/-- Original `peg_sound` case `nMultOps`. -/
private theorem pegSound_nMultOps (i0 : List (Token × Locs))
    (_ih : PegSoundBelow (mkNT .nMultOps) i0) : PegSoundAt (mkNT .nMultOps) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nMultOps) = some (pegfCml (choicelCml (
      tokSymP (fun s => Grammar.validMultSym (MlString.explode s)) ::
      List.map tokeq [.starT, .alphaT (ofString "mod"),
        .alphaT (ofString "div")])) (bindNT .nMultOps)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨r0, eo0, h0, hpts⟩ := pegfCml_success cmlPEG _ (bindNT .nMultOps) i0 i pts eo hrule
  obtain ⟨a, ha, _, h1⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i r0 eo0 h0
  simp only [List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil] at ha
  subst hpts
  rcases ha with rfl | rfl | rfl | rfl
  · exact tokSymPBranch cmlG_lookup_MultOps
      (fun s hvalid => Or.inr (Or.inr (Or.inr ⟨s, hvalid, rfl⟩))) h1
  · exact tokeqNodeBranch cmlG_lookup_MultOps (Or.inr (Or.inr (Or.inl rfl))) h1
  · exact tokeqNodeBranch cmlG_lookup_MultOps (Or.inr (Or.inl rfl)) h1
  · exact tokeqNodeBranch cmlG_lookup_MultOps (Or.inl rfl) h1

end Flapjack.CakeParser

