module

public import Flapjack.CakeParser.PegSound
public import Flapjack.CakeParser.PegEbaseParen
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
  PegSym Token Nonterminal (List PT) (List HolChar)
private abbrev MlStr := Flapjack.Basis.Pure.MlString.MlString

/-- HOL's conclusion for a successful parse of `nt N I` from `i0`. -/
private def PegSoundAt (N : Sum Nonterminal Nat) (i0 : List (Token × Locs)) : Prop :=
  ∀ (i : List (Token × Locs)) (pts : List PT) (eo : Option (Locs × List HolChar)),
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
    {i : List (Token × Locs)} {pts : List PT} {eo : Option (Locs × List HolChar)} {rule : PSym}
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

/-- `treeHead` of a leaf is its symbol (no unfolding of the whole definition). -/
private theorem treeHead_leaf {α β loc : Type} (sym : Flapjack.Misc.Grammar.Symbol α β)
    (l : loc) :
    Flapjack.Misc.Grammar.treeHead
      (Flapjack.Misc.Grammar.ParseTree.leaf (sym, l)) = sym := rfl

/-- `treeHead` of a node is its nonterminal (no unfolding of the whole definition). -/
private theorem treeHead_node {α β loc : Type} (n : Sum β Nat) (l : loc)
    (a : List (Flapjack.Misc.Grammar.ParseTree α β loc)) :
    Flapjack.Misc.Grammar.treeHead (Flapjack.Misc.Grammar.ParseTree.node (n, l) a) = .nt n :=
  rfl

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
      some (pegStructName (ε := List HolChar)) := by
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
      some (pegUQConstructorName (ε := List HolChar)) := by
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
    {eo : Option (Locs × List HolChar)}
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
    {i0 i : List (Token × Locs)} {pts : List PT} {eo : Option (Locs × List HolChar)}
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
    {i0 i : List (Token × Locs)} {r0 : List PT} {eo : Option (Locs × List HolChar)}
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
    {i0 i : List (Token × Locs)} {r0 : List PT} {eo : Option (Locs × List HolChar)}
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
    {i0 i : List (Token × Locs)} {pts : List PT} {eo : Option (Locs × List HolChar)}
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
    {i0 i : List (Token × Locs)} {pts : List PT} {eo : Option (Locs × List HolChar)}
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

/-! ## The induction measure -/

private theorem ntRank_le (N : Sum Nonterminal Nat) : ntRank N ≤ 16 := by
  cases N with
  | inr _ => simp [ntRank]
  | inl n =>
    cases n
    all_goals simp [ntRank]

private theorem measure_lt_of_lt {N N' : Sum Nonterminal Nat} {i0 i1 : List (Token × Locs)}
    (hlt : i1.length < i0.length) :
    i1.length * 100 + ntRank N' < i0.length * 100 + ntRank N := by
  have hN' := ntRank_le N'
  have h : i1.length * 100 < i0.length * 100 := Nat.mul_lt_mul_of_pos_right hlt (by decide)
  omega

private theorem measure_lt_of_le {N N' : Sum Nonterminal Nat} {i0 i1 : List (Token × Locs)}
    (hN : ntRank N' < ntRank N) (hle : i1.length ≤ i0.length) :
    i1.length * 100 + ntRank N' < i0.length * 100 + ntRank N := by
  have h : i1.length * 100 ≤ i0.length * 100 := Nat.mul_le_mul_right 100 hle
  omega

/-- The induction hypothesis applied to a sub-nonterminal of strictly smaller rank. -/
private theorem subNtRank {n n' : Nonterminal} {i0 i2 : List (Token × Locs)} {rh : List PT}
    {eo : Option (Locs × List HolChar)}
    (ih : PegSoundBelow (mkNT n) i0)
    (hrank : ntRank (mkNT n') < ntRank (mkNT n))
    (h : PegEval cmlPEG (i0, .nt (mkNT n') id) (.success i2 rh eo)) :
    ∃ pt : PT, rh = [pt] ∧ Flapjack.Misc.Grammar.treeHead pt = .nt (mkNT n') ∧
      Flapjack.Misc.Grammar.validLptree cmlG pt ∧
      i0.map (Prod.map .tok id) = Flapjack.Misc.Grammar.realFringe pt ++
        i2.map (Prod.map .tok id) := by
  exact ih (mkNT n') i0 (measure_lt_of_le hrank (Nat.le_refl _)) i2 rh eo h

/-- The induction hypothesis applied to a sub-nonterminal that starts after some
    input has already been consumed. -/
private theorem subNtShort {n n' : Nonterminal} {i0 i1 i2 : List (Token × Locs)}
    {rh : List PT} {eo : Option (Locs × List HolChar)}
    (ih : PegSoundBelow (mkNT n) i0)
    (hstart : i1.length < i0.length)
    (h : PegEval cmlPEG (i1, .nt (mkNT n') id) (.success i2 rh eo)) :
    ∃ pt : PT, rh = [pt] ∧ Flapjack.Misc.Grammar.treeHead pt = .nt (mkNT n') ∧
      Flapjack.Misc.Grammar.validLptree cmlG pt ∧
      i1.map (Prod.map .tok id) = Flapjack.Misc.Grammar.realFringe pt ++
        i2.map (Prod.map .tok id) := by
  exact ih (mkNT n') i1 (measure_lt_of_lt hstart) i2 rh eo h

/-- The empty tail of a `seqlCml` consumes nothing. -/
private theorem seqlCml_nil_id {i0 i : List (Token × Locs)} {r : List PT}
    {eo : Option (Locs × List HolChar)}
    (h : PegEval cmlPEG (i0, seqlCml [] id) (.success i r eo)) :
    i = i0 ∧ r = [] := by
  rw [pegEval_seql_nil cmlPEG i0 id (.success i r eo)] at h
  simp only [PegResult.success.injEq, id_eq] at h
  obtain ⟨rfl, rfl, -⟩ := h
  exact ⟨rfl, rfl⟩

/-- Assembling a `mkNd` node from its children's heads, validity and fringe. -/
private theorem mkNd_sound {n : Nonterminal} {ts : List PT}
    {prods : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) → Prop}
    {i0 i : List (Token × Locs)}
    (hlookG : cmlG.rules.lookup (mkNT n) = some prods)
    (hprod : prods (ts.map Flapjack.Misc.Grammar.treeHead))
    (hvalid : ∀ t, t ∈ ts → Flapjack.Misc.Grammar.validLptree cmlG t)
    (hfringe : i0.map (Prod.map .tok id) =
      (ts.map Flapjack.Misc.Grammar.realFringe).flatten ++ i.map (Prod.map .tok id)) :
    ∃ pt : PT, [mkNd (mkNT n) ts] = [pt] ∧
      Flapjack.Misc.Grammar.treeHead pt = .nt (mkNT n) ∧
      Flapjack.Misc.Grammar.validLptree cmlG pt ∧
      i0.map (Prod.map .tok id) = Flapjack.Misc.Grammar.realFringe pt ++
        i.map (Prod.map .tok id) := by
  refine ⟨mkNd (mkNT n) ts, rfl, ?_, ?_, ?_⟩
  · rw [treeHead_mkNd]
  · rw [validLptree_mkNd]
    exact ⟨⟨prods, hlookG, hprod⟩, hvalid⟩
  · rw [realFringe_mkNd]
    exact hfringe

private theorem cmlG_lookup_SignatureValue :
    cmlG.rules.lookup (mkNT .nSignatureValue) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.tok .sigT, .nt (mkNT .nSpecLineList), .tok .endT]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `peg_sound` case `nSignatureValue`. -/
private theorem pegSound_nSignatureValue (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nSignatureValue) i0) :
    PegSoundAt (mkNT .nSignatureValue) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nSignatureValue) =
      some (seqlCml [tokeq .sigT, pnt .nSpecLineList, tokeq .endT]
        (bindNT .nSignatureValue)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo).mp hrule
  obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo).mp h2
  obtain ⟨i3, r3, t3, eo3, h5, h6, hpts3⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo).mp h4
  obtain ⟨hi3, ht3⟩ := seqlCml_nil_id h6
  obtain ⟨l0, hi0, hr1⟩ := tokeqResult h1
  have hshort : i1.length < i0.length := by
    rw [hi0]
    simp
  subst hi0
  subst hr1
  subst hi3
  subst ht3
  simp only [id_eq] at hpts2 hpts3
  subst hpts3
  subst hpts2
  subst hpts1
  obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort h3
  subst hr2
  obtain ⟨l3, hi2, hr5⟩ := tokeqResult h5
  subst hi2
  subst hr5
  simp only [List.append_nil, List.singleton_append]
  refine mkNd_sound cmlG_lookup_SignatureValue ?_ ?_ ?_
  · simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
        Flapjack.Misc.Grammar.validPtree]
    · exact hvalid2
    · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
        Flapjack.Misc.Grammar.validPtree]
  · simp_all [Flapjack.Misc.Grammar.realFringe]

private theorem cmlG_lookup_TypeAbbrevDec :
    cmlG.rules.lookup (mkNT .nTypeAbbrevDec) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.tok .typeT, .nt (mkNT .nTypeName), .tok .equalsT, .nt (mkNT .nType)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `peg_sound` case `nTypeAbbrevDec`. -/
private theorem pegSound_nTypeAbbrevDec (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nTypeAbbrevDec) i0) :
    PegSoundAt (mkNT .nTypeAbbrevDec) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nTypeAbbrevDec) =
      some (seqlCml [tokeq .typeT, pnt .nTypeName, tokeq .equalsT, pnt .nType]
        (bindNT .nTypeAbbrevDec)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo).mp hrule
  obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo).mp h2
  obtain ⟨i3, r3, t3, eo3, h5, h6, hpts3⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo).mp h4
  obtain ⟨i4, r4, t4, eo4, h7, h8, hpts4⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i3 _ _ id i t3 eo).mp h6
  obtain ⟨hi4, ht4⟩ := seqlCml_nil_id h8
  obtain ⟨l0, hi0, hr1⟩ := tokeqResult h1
  have hshort1 : i1.length < i0.length := by
    rw [hi0]
    simp
  have hshort2 : i2.length < i0.length :=
    Nat.lt_of_le_of_lt
      (length_no_greater cmlPEG i1 (.nt (mkNT .nTypeName) id) i2 r2 eo2 h3) hshort1
  have hshort3 : i3.length < i0.length :=
    Nat.lt_of_le_of_lt (length_no_greater cmlPEG i2 (tokeq .equalsT) i3 r3 eo3 h5) hshort2
  subst hi0
  subst hr1
  subst hi4
  subst ht4
  simp only [id_eq] at hpts2 hpts3 hpts4
  subst hpts4
  subst hpts3
  subst hpts2
  subst hpts1
  obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort1 h3
  subst hr2
  obtain ⟨l3, hi2, hr3⟩ := tokeqResult h5
  subst hi2
  subst hr3
  obtain ⟨pt4, hr4, hhead4, hvalid4, hfringe4⟩ := subNtShort ih hshort3 h7
  subst hr4
  simp only [List.append_nil, List.singleton_append]
  refine mkNd_sound cmlG_lookup_TypeAbbrevDec ?_ ?_ ?_
  · simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2, hhead4]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
        Flapjack.Misc.Grammar.validPtree]
    · exact hvalid2
    · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
        Flapjack.Misc.Grammar.validPtree]
    · exact hvalid4
  · simp_all [Flapjack.Misc.Grammar.realFringe]

private theorem cmlG_lookup_Structure :
    cmlG.rules.lookup (mkNT .nStructure) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.tok .structureT, .nt (mkNT .nStructName),
          .nt (mkNT .nOptionalSignatureAscription), .tok .equalsT, .tok .structT,
          .nt (mkNT .nDecls), .tok .endT]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `peg_sound` case `nStructure`. -/
private theorem pegSound_nStructure (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nStructure) i0) : PegSoundAt (mkNT .nStructure) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nStructure) =
      some (seqlCml [tokeq .structureT, pnt .nStructName, pnt .nOptionalSignatureAscription,
        tokeq .equalsT, tokeq .structT, pnt .nDecls, tokeq .endT]
        (bindNT .nStructure)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo).mp hrule
  obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo).mp h2
  obtain ⟨i3, r3, t3, eo3, h5, h6, hpts3⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo).mp h4
  obtain ⟨i4, r4, t4, eo4, h7, h8, hpts4⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i3 _ _ id i t3 eo).mp h6
  obtain ⟨i5, r5, t5, eo5, h9, h10, hpts5⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i4 _ _ id i t4 eo).mp h8
  obtain ⟨i6, r6, t6, eo6, h11, h12, hpts6⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i5 _ _ id i t5 eo).mp h10
  obtain ⟨i7, r7, t7, eo7, h13, h14, hpts7⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i6 _ _ id i t6 eo).mp h12
  obtain ⟨hi7, ht7⟩ := seqlCml_nil_id h14
  obtain ⟨l0, hi0, hr1⟩ := tokeqResult h1
  have hshort1 : i1.length < i0.length := by
    rw [hi0]
    simp
  have hshort2 : i2.length < i0.length :=
    Nat.lt_of_le_of_lt
      (length_no_greater cmlPEG i1 (.nt (mkNT .nStructName) id) i2 r2 eo2 h3) hshort1
  have hshort3 : i3.length < i0.length :=
    Nat.lt_of_le_of_lt
      (length_no_greater cmlPEG i2 (.nt (mkNT .nOptionalSignatureAscription) id) i3 r3 eo3 h5)
      hshort2
  have hshort4 : i4.length < i0.length :=
    Nat.lt_of_le_of_lt (length_no_greater cmlPEG i3 (tokeq .equalsT) i4 r4 eo4 h7) hshort3
  have hshort5 : i5.length < i0.length :=
    Nat.lt_of_le_of_lt (length_no_greater cmlPEG i4 (tokeq .structT) i5 r5 eo5 h9) hshort4
  subst hi0
  subst hr1
  subst hi7
  subst ht7
  simp only [id_eq] at hpts2 hpts3 hpts4 hpts5 hpts6 hpts7
  subst hpts7
  subst hpts6
  subst hpts5
  subst hpts4
  subst hpts3
  subst hpts2
  subst hpts1
  obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort1 h3
  subst hr2
  obtain ⟨pt3, hr3, hhead3, hvalid3, hfringe3⟩ := subNtShort ih hshort2 h5
  subst hr3
  obtain ⟨l4, hi3, hr4⟩ := tokeqResult h7
  subst hi3
  subst hr4
  obtain ⟨l5, hi4, hr5⟩ := tokeqResult h9
  subst hi4
  subst hr5
  obtain ⟨pt6, hr6, hhead6, hvalid6, hfringe6⟩ := subNtShort ih hshort5 h11
  subst hr6
  obtain ⟨l7, hi6, hr7⟩ := tokeqResult h13
  subst hi6
  subst hr7
  simp only [List.append_nil, List.singleton_append]
  refine mkNd_sound cmlG_lookup_Structure ?_ ?_ ?_
  · simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2, hhead3, hhead6]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
        Flapjack.Misc.Grammar.validPtree]
    · exact hvalid2
    · exact hvalid3
    · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
        Flapjack.Misc.Grammar.validPtree]
    · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
        Flapjack.Misc.Grammar.validPtree]
    · exact hvalid6
    · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
        Flapjack.Misc.Grammar.validPtree]
  · simp_all [Flapjack.Misc.Grammar.realFringe]

private theorem cmlG_lookup_OptionalSignatureAscription :
    cmlG.rules.lookup (mkNT .nOptionalSignatureAscription) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.tok .sealT, .nt (mkNT .nSignatureValue)] ∨ rhs = []) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `peg_sound` case `nOptionalSignatureAscription`. -/
private theorem pegSound_nOptionalSignatureAscription (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nOptionalSignatureAscription) i0) :
    PegSoundAt (mkNT .nOptionalSignatureAscription) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nOptionalSignatureAscription) =
      some (pegfCml (tryCml (seqlCml [tokeq .sealT, pnt .nSignatureValue] id))
        (bindNT .nOptionalSignatureAscription)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨r0, eo0, h0, hpts⟩ :=
    pegfCml_success cmlPEG _ (bindNT .nOptionalSignatureAscription) i0 i pts eo hrule
  simp only [tryCml] at h0
  obtain ⟨a, ha, eo1, h1⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i r0 eo0 h0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  subst hpts
  rcases ha with rfl | rfl
  · obtain ⟨i1, r1, t1, eo2, h2, h3, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ id i r0 eo1).mp h1
    obtain ⟨i2, r2, t2, eo3, h4, h5, hpts3⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo1).mp h3
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h5
    obtain ⟨l0, hi0, hr1⟩ := tokeqResult h2
    have hshort : i1.length < i0.length := by
      rw [hi0]
      simp
    subst hi0
    subst hr1
    subst hi2
    subst ht2
    simp only [id_eq] at hpts2 hpts3
    subst hpts3
    subst hpts2
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort h4
    subst hr2
    simp only [List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_OptionalSignatureAscription ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2]
      exact Or.inl trivial
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · rw [peg_eval_empty] at h1
    simp only [PegResult.success.injEq] at h1
    obtain ⟨rfl, rfl, -⟩ := h1
    refine mkNd_sound cmlG_lookup_OptionalSignatureAscription ?_ ?_ ?_
    · exact Or.inr rfl
    · intro t ht
      simp at ht
    · simp

private theorem cmlG_lookup_Decls :
    cmlG.rules.lookup (mkNT .nDecls) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nDecl), .nt (mkNT .nDecls)] ∨
          rhs = [.tok .semicolonT, .nt (mkNT .nDecls)] ∨ rhs = []) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_SpecLineList :
    cmlG.rules.lookup (mkNT .nSpecLineList) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nSpecLine), .nt (mkNT .nSpecLineList)] ∨
          rhs = [.tok .semicolonT, .nt (mkNT .nSpecLineList)] ∨ rhs = []) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `peg_sound` case `nDecls`. -/
private theorem pegSound_nDecls (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nDecls) i0) : PegSoundAt (mkNT .nDecls) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nDecls) = some (choicelCml [
      seqlCml [pnt .nDecl, pnt .nDecls] (bindNT .nDecls),
      seqlCml [tokeq .semicolonT, pnt .nDecls] (bindNT .nDecls),
      pegfCml (.empty []) (bindNT .nDecls)]) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨a, ha, eo0, h0⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i pts eo hrule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo0).mp h0
    obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo0).mp h2
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h4
    obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ :=
      subNtRank ih (by decide) h1
    have hshort : i1.length < i0.length :=
      not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nDecl) id) i0 i1 r1 eo1 notPeg0_nDecl h1
    subst hr1
    subst hi2
    subst ht2
    simp only [id_eq] at hpts2
    subst hpts2
    subst hpts1
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort h3
    subst hr2
    simp only [List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_Decls ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, hhead1, hhead2]
      exact Or.inl trivial
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact hvalid1
      · exact hvalid2
    · simp_all
  · obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo0).mp h0
    obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo0).mp h2
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h4
    obtain ⟨l0, hi0, hr1⟩ := tokeqResult h1
    have hshort : i1.length < i0.length := by
      rw [hi0]
      simp
    subst hi0
    subst hr1
    subst hi2
    subst ht2
    simp only [id_eq] at hpts2
    subst hpts2
    subst hpts1
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort h3
    subst hr2
    simp only [List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_Decls ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2]
      exact Or.inr (Or.inl trivial)
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨r0, _, h0', hpts⟩ := pegfCml_success cmlPEG _ (bindNT .nDecls) i0 i pts eo0 h0
    rw [peg_eval_empty] at h0'
    simp only [PegResult.success.injEq] at h0'
    obtain ⟨rfl, rfl, -⟩ := h0'
    subst hpts
    refine mkNd_sound cmlG_lookup_Decls ?_ ?_ ?_
    · exact Or.inr (Or.inr rfl)
    · intro t ht
      simp at ht
    · simp

/-- Original `peg_sound` case `nSpecLineList`. -/
private theorem pegSound_nSpecLineList (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nSpecLineList) i0) :
    PegSoundAt (mkNT .nSpecLineList) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nSpecLineList) = some (choicelCml [
      seqlCml [pnt .nSpecLine, pnt .nSpecLineList] (bindNT .nSpecLineList),
      seqlCml [tokeq .semicolonT, pnt .nSpecLineList] (bindNT .nSpecLineList),
      pegfCml (.empty []) (bindNT .nSpecLineList)]) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨a, ha, eo0, h0⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i pts eo hrule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo0).mp h0
    obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo0).mp h2
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h4
    obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h1
    have hshort : i1.length < i0.length :=
      not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nSpecLine) id) i0 i1 r1 eo1
        notPeg0_nSpecLine h1
    subst hr1
    subst hi2
    subst ht2
    simp only [id_eq] at hpts2
    subst hpts2
    subst hpts1
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort h3
    subst hr2
    simp only [List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_SpecLineList ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, hhead1, hhead2]
      exact Or.inl trivial
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact hvalid1
      · exact hvalid2
    · simp_all
  · obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo0).mp h0
    obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo0).mp h2
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h4
    obtain ⟨l0, hi0, hr1⟩ := tokeqResult h1
    have hshort : i1.length < i0.length := by
      rw [hi0]
      simp
    subst hi0
    subst hr1
    subst hi2
    subst ht2
    simp only [id_eq] at hpts2
    subst hpts2
    subst hpts1
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort h3
    subst hr2
    simp only [List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_SpecLineList ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2]
      exact Or.inr (Or.inl trivial)
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨r0, _, h0', hpts⟩ :=
      pegfCml_success cmlPEG _ (bindNT .nSpecLineList) i0 i pts eo0 h0
    rw [peg_eval_empty] at h0'
    simp only [PegResult.success.injEq] at h0'
    obtain ⟨rfl, rfl, -⟩ := h0'
    subst hpts
    refine mkNd_sound cmlG_lookup_SpecLineList ?_ ?_ ?_
    · exact Or.inr (Or.inr rfl)
    · intro t ht
      simp at ht
    · simp

private theorem cmlG_lookup_Dconstructor :
    cmlG.rules.lookup (mkNT .nDconstructor) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nUQConstructorName), .nt (mkNT .nTbaseList)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_TypeList2 :
    cmlG.rules.lookup (mkNT .nTypeList2) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nType), .tok .commaT, .nt (mkNT .nTypeList1)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_PEs :
    cmlG.rules.lookup (mkNT .nPEs) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nPattern), .tok .darrowT, .nt (mkNT .nPE)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_FDecl :
    cmlG.rules.lookup (mkNT .nFDecl) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nV), .nt (mkNT .nPbaseList1), .tok .equalsT,
          .nt (mkNT .nE)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `peg_sound` case `nDconstructor`. -/
private theorem pegSound_nDconstructor (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nDconstructor) i0) : PegSoundAt (mkNT .nDconstructor) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nDconstructor) =
      some (seqlCml [pnt .nUQConstructorName, pnt .nTbaseList]
        (bindNT .nDconstructor)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo).mp hrule
  obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo).mp h2
  obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h4
  obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h1
  have hshort : i1.length < i0.length :=
    not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nUQConstructorName) id) i0 i1 r1 eo1
      notPeg0_nUQConstructorName h1
  subst hr1
  subst hi2
  subst ht2
  simp only [id_eq] at hpts2
  subst hpts2
  subst hpts1
  obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort h3
  subst hr2
  simp only [List.append_nil, List.singleton_append]
  refine mkNd_sound cmlG_lookup_Dconstructor ?_ ?_ ?_
  · simp only [List.map_cons, List.map_nil, hhead1, hhead2]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact hvalid1
    · exact hvalid2
  · simp_all

/-- Original `peg_sound` case `nTypeList2`. -/
private theorem pegSound_nTypeList2 (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nTypeList2) i0) : PegSoundAt (mkNT .nTypeList2) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nTypeList2) =
      some (seqlCml [pnt .nType, tokeq .commaT, pnt .nTypeList1]
        (bindNT .nTypeList2)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo).mp hrule
  obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo).mp h2
  obtain ⟨i3, r3, t3, eo3, h5, h6, hpts3⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo).mp h4
  obtain ⟨hi3, ht3⟩ := seqlCml_nil_id h6
  obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h1
  have hshort1 : i1.length < i0.length :=
    not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nType) id) i0 i1 r1 eo1 notPeg0_nType h1
  have hshort2 : i2.length < i0.length :=
    Nat.lt_of_le_of_lt (length_no_greater cmlPEG i1 (tokeq .commaT) i2 r2 eo2 h3) hshort1
  subst hr1
  subst hi3
  subst ht3
  simp only [id_eq] at hpts2 hpts3
  subst hpts3
  subst hpts2
  subst hpts1
  obtain ⟨l2, hi2, hr2⟩ := tokeqResult h3
  subst hi2
  subst hr2
  obtain ⟨pt3, hr3, hhead3, hvalid3, hfringe3⟩ := subNtShort ih hshort2 h5
  subst hr3
  simp only [List.append_nil, List.singleton_append]
  refine mkNd_sound cmlG_lookup_TypeList2 ?_ ?_ ?_
  · simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead1, hhead3]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact hvalid1
    · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
        Flapjack.Misc.Grammar.validPtree]
    · exact hvalid3
  · simp_all [Flapjack.Misc.Grammar.realFringe]

/-- Original `peg_sound` case `nPEs`. -/
private theorem pegSound_nPEs (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nPEs) i0) : PegSoundAt (mkNT .nPEs) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nPEs) =
      some (seqlCml [pnt .nPattern, tokeq .darrowT, pnt .nPE] (bindNT .nPEs)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo).mp hrule
  obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo).mp h2
  obtain ⟨i3, r3, t3, eo3, h5, h6, hpts3⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo).mp h4
  obtain ⟨hi3, ht3⟩ := seqlCml_nil_id h6
  obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h1
  have hshort1 : i1.length < i0.length :=
    not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nPattern) id) i0 i1 r1 eo1
      notPeg0_nPattern h1
  have hshort2 : i2.length < i0.length :=
    Nat.lt_of_le_of_lt (length_no_greater cmlPEG i1 (tokeq .darrowT) i2 r2 eo2 h3) hshort1
  subst hr1
  subst hi3
  subst ht3
  simp only [id_eq] at hpts2 hpts3
  subst hpts3
  subst hpts2
  subst hpts1
  obtain ⟨l2, hi2, hr2⟩ := tokeqResult h3
  subst hi2
  subst hr2
  obtain ⟨pt3, hr3, hhead3, hvalid3, hfringe3⟩ := subNtShort ih hshort2 h5
  subst hr3
  simp only [List.append_nil, List.singleton_append]
  refine mkNd_sound cmlG_lookup_PEs ?_ ?_ ?_
  · simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead1, hhead3]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact hvalid1
    · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
        Flapjack.Misc.Grammar.validPtree]
    · exact hvalid3
  · simp_all [Flapjack.Misc.Grammar.realFringe]

/-- Original `peg_sound` case `nFDecl`. -/
private theorem pegSound_nFDecl (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nFDecl) i0) : PegSoundAt (mkNT .nFDecl) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nFDecl) =
      some (seqlCml [pnt .nV, pnt .nPbaseList1, tokeq .equalsT, pnt .nE]
        (bindNT .nFDecl)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo).mp hrule
  obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo).mp h2
  obtain ⟨i3, r3, t3, eo3, h5, h6, hpts3⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo).mp h4
  obtain ⟨i4, r4, t4, eo4, h7, h8, hpts4⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i3 _ _ id i t3 eo).mp h6
  obtain ⟨hi4, ht4⟩ := seqlCml_nil_id h8
  obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h1
  have hshort1 : i1.length < i0.length :=
    not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nV) id) i0 i1 r1 eo1 notPeg0_nV h1
  have hshort2 : i2.length < i0.length :=
    Nat.lt_of_le_of_lt
      (length_no_greater cmlPEG i1 (.nt (mkNT .nPbaseList1) id) i2 r2 eo2 h3) hshort1
  have hshort3 : i3.length < i0.length :=
    Nat.lt_of_le_of_lt (length_no_greater cmlPEG i2 (tokeq .equalsT) i3 r3 eo3 h5) hshort2
  subst hr1
  subst hi4
  subst ht4
  simp only [id_eq] at hpts2 hpts3 hpts4
  subst hpts4
  subst hpts3
  subst hpts2
  subst hpts1
  obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort1 h3
  subst hr2
  obtain ⟨l3, hi2, hr3⟩ := tokeqResult h5
  subst hi2
  subst hr3
  obtain ⟨pt4, hr4, hhead4, hvalid4, hfringe4⟩ := subNtShort ih hshort3 h7
  subst hr4
  simp only [List.append_nil, List.singleton_append]
  refine mkNd_sound cmlG_lookup_FDecl ?_ ?_ ?_
  · simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead1, hhead2, hhead4]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hvalid1
    · exact hvalid2
    · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
        Flapjack.Misc.Grammar.validPtree]
    · exact hvalid4
  · simp_all [Flapjack.Misc.Grammar.realFringe]

/-- A successful `.empty` consumes nothing and returns the empty list. -/
private theorem emptyResult {i0 i : List (Token × Locs)} {r : List PT}
    {eo : Option (Locs × List HolChar)}
    (h : PegEval cmlPEG (i0, .empty []) (.success i r eo)) :
    i = i0 ∧ r = [] := by
  rw [peg_eval_empty] at h
  simp only [PegResult.success.injEq] at h
  obtain ⟨rfl, rfl, -⟩ := h
  exact ⟨rfl, rfl⟩

/-- A nonterminal whose rule is
    `seqlCml [pnt nX, tryCml (seqlCml [tokeq t, pnt nY] id)]`. -/
private theorem pegSound_trySeq {n nX nY : Nonterminal} {t : Token}
    {prods : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) → Prop}
    (hlookP : cmlPEG.rules.lookup (mkNT n) =
      some (seqlCml [pnt nX, tryCml (seqlCml [tokeq t, pnt nY] id)] (bindNT n)))
    (hlookG : cmlG.rules.lookup (mkNT n) = some prods)
    (hprod1 : prods [.nt (mkNT nX)])
    (hprod2 : prods [.nt (mkNT nX), .tok t, .nt (mkNT nY)])
    (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT n) i0)
    (hrankX : ntRank (mkNT nX) < ntRank (mkNT n))
    (hnotpeg0X : ¬ Peg0 cmlPEG (.nt (mkNT nX) id)) :
    PegSoundAt (mkNT n) i0 := by
  intro i pts eo h
  have hrule := pegSound_rule_split h hlookP
  obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo).mp hrule
  obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo).mp h2
  obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h4
  obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih hrankX h1
  have hshort1 : i1.length < i0.length :=
    not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT nX) id) i0 i1 r1 eo1 hnotpeg0X h1
  subst hr1
  subst hi2
  subst ht2
  simp only [id_eq] at hpts2
  subst hpts2
  subst hpts1
  simp only [tryCml] at h3
  obtain ⟨a, ha, eo3, h5⟩ := pegEval_choicelCml_success_result cmlPEG _ i1 i r2 eo2 h3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · obtain ⟨i3, r3, t3, eo4, h6, h7, hpts3⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i r2 eo3).mp h5
    obtain ⟨i4, r4, t4, eo5, h8, h9, hpts4⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i3 _ _ id i t3 eo3).mp h7
    obtain ⟨hi4, ht4⟩ := seqlCml_nil_id h9
    obtain ⟨l3, hi3, hr3⟩ := tokeqResult h6
    have hlen : i3.length < i1.length := by
      rw [hi3]
      simp
    have hshort2 : i3.length < i0.length := Nat.lt_trans hlen hshort1
    subst hi3
    subst hr3
    subst hi4
    subst ht4
    simp only [id_eq] at hpts3 hpts4
    subst hpts4
    subst hpts3
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort2 h8
    subst hr2
    simp only [List.append_nil, List.singleton_append]
    refine mkNd_sound hlookG ?_ ?_ ?_
    · have hmap : [pt1, .leaf (.tok t, l3), pt2].map Flapjack.Misc.Grammar.treeHead =
          [.nt (mkNT nX), .tok t, .nt (mkNT nY)] := by
        simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead1, hhead2]
      rw [hmap]
      exact hprod2
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · exact hvalid1
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨hi, hr⟩ := emptyResult h5
    subst hi
    subst hr
    simp only [List.append_nil]
    refine mkNd_sound hlookG ?_ ?_ ?_
    · have hmap : [pt1].map Flapjack.Misc.Grammar.treeHead = [.nt (mkNT nX)] := by
        simp only [List.map_cons, List.map_nil, hhead1]
      rw [hmap]
      exact hprod1
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu
      exact hvalid1
    · simp_all

private theorem cmlG_lookup_TypeList1 :
    cmlG.rules.lookup (mkNT .nTypeList1) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nType)] ∨
          rhs = [.nt (mkNT .nType), .tok .commaT, .nt (mkNT .nTypeList1)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_PatternList :
    cmlG.rules.lookup (mkNT .nPatternList) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nPattern)] ∨
          rhs = [.nt (mkNT .nPattern), .tok .commaT, .nt (mkNT .nPatternList)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_Eseq :
    cmlG.rules.lookup (mkNT .nEseq) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nE), .tok .semicolonT, .nt (mkNT .nEseq)] ∨
          rhs = [.nt (mkNT .nE)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_Elist1 :
    cmlG.rules.lookup (mkNT .nElist1) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nE)] ∨
          rhs = [.nt (mkNT .nE), .tok .commaT, .nt (mkNT .nElist1)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_Pcons :
    cmlG.rules.lookup (mkNT .nPcons) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nPapp), .tok (.symbolT (ofString "::")), .nt (mkNT .nPcons)] ∨
          rhs = [.nt (mkNT .nPapp)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_Type :
    cmlG.rules.lookup (mkNT .nType) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nPType)] ∨
          rhs = [.nt (mkNT .nPType), .tok .arrowT, .nt (mkNT .nType)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_Etyped :
    cmlG.rules.lookup (mkNT .nEtyped) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nEbefore)] ∨
          rhs = [.nt (mkNT .nEbefore), .tok .colonT, .nt (mkNT .nType)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_Ehandle :
    cmlG.rules.lookup (mkNT .nEhandle) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nElogicOR)] ∨
          rhs = [.nt (mkNT .nElogicOR), .tok .handleT, .nt (mkNT .nPEs)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_Pattern :
    cmlG.rules.lookup (mkNT .nPattern) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nPas)] ∨
          rhs = [.nt (mkNT .nPas), .tok .colonT, .nt (mkNT .nType)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `peg_sound` case `nTypeList1`. -/
private theorem pegSound_nTypeList1 (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nTypeList1) i0) : PegSoundAt (mkNT .nTypeList1) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nTypeList1) =
      some (seqlCml [pnt .nType, tryCml (seqlCml [tokeq .commaT, pnt .nTypeList1] id)]
        (bindNT .nTypeList1)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  exact pegSound_trySeq hlook cmlG_lookup_TypeList1 (Or.inl rfl) (Or.inr rfl) i0 ih
    (by decide) notPeg0_nType

/-- Original `peg_sound` case `nPatternList`. -/
private theorem pegSound_nPatternList (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nPatternList) i0) : PegSoundAt (mkNT .nPatternList) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nPatternList) =
      some (seqlCml [pnt .nPattern, tryCml (seqlCml [tokeq .commaT, pnt .nPatternList] id)]
        (bindNT .nPatternList)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  exact pegSound_trySeq hlook cmlG_lookup_PatternList (Or.inl rfl) (Or.inr rfl) i0 ih
    (by decide) notPeg0_nPattern

/-- Original `peg_sound` case `nEseq`. -/
private theorem pegSound_nEseq (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nEseq) i0) : PegSoundAt (mkNT .nEseq) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nEseq) =
      some (seqlCml [pnt .nE, tryCml (seqlCml [tokeq .semicolonT, pnt .nEseq] id)]
        (bindNT .nEseq)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  exact pegSound_trySeq hlook cmlG_lookup_Eseq (Or.inr rfl) (Or.inl rfl) i0 ih
    (by decide) notPeg0_nE

/-- Original `peg_sound` case `nElist1`. -/
private theorem pegSound_nElist1 (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nElist1) i0) : PegSoundAt (mkNT .nElist1) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nElist1) =
      some (seqlCml [pnt .nE, tryCml (seqlCml [tokeq .commaT, pnt .nElist1] id)]
        (bindNT .nElist1)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  exact pegSound_trySeq hlook cmlG_lookup_Elist1 (Or.inl rfl) (Or.inr rfl) i0 ih
    (by decide) notPeg0_nE

/-- Original `peg_sound` case `nPcons`. -/
private theorem pegSound_nPcons (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nPcons) i0) : PegSoundAt (mkNT .nPcons) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nPcons) =
      some (seqlCml [pnt .nPapp,
        tryCml (seqlCml [tokeq (.symbolT (ofString "::")), pnt .nPcons] id)]
        (bindNT .nPcons)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  exact pegSound_trySeq hlook cmlG_lookup_Pcons (Or.inr rfl) (Or.inl rfl) i0 ih
    (by decide) notPeg0_nPapp

/-- Original `peg_sound` case `nType`. -/
private theorem pegSound_nType (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nType) i0) : PegSoundAt (mkNT .nType) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nType) =
      some (seqlCml [pnt .nPType, tryCml (seqlCml [tokeq .arrowT, pnt .nType] id)]
        (bindNT .nType)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  exact pegSound_trySeq hlook cmlG_lookup_Type (Or.inl rfl) (Or.inr rfl) i0 ih
    (by decide) notPeg0_nPType

/-- Original `peg_sound` case `nEtyped`. -/
private theorem pegSound_nEtyped (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nEtyped) i0) : PegSoundAt (mkNT .nEtyped) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nEtyped) =
      some (seqlCml [pnt .nEbefore, tryCml (seqlCml [tokeq .colonT, pnt .nType] id)]
        (bindNT .nEtyped)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  exact pegSound_trySeq hlook cmlG_lookup_Etyped (Or.inl rfl) (Or.inr rfl) i0 ih
    (by decide) notPeg0_nEbefore

/-- Original `peg_sound` case `nEhandle`. -/
private theorem pegSound_nEhandle (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nEhandle) i0) : PegSoundAt (mkNT .nEhandle) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nEhandle) =
      some (seqlCml [pnt .nElogicOR, tryCml (seqlCml [tokeq .handleT, pnt .nPEs] id)]
        (bindNT .nEhandle)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  exact pegSound_trySeq hlook cmlG_lookup_Ehandle (Or.inl rfl) (Or.inr rfl) i0 ih
    (by decide) notPeg0_nElogicOR

/-- Original `peg_sound` case `nPattern`. -/
private theorem pegSound_nPattern (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nPattern) i0) : PegSoundAt (mkNT .nPattern) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nPattern) =
      some (seqlCml [pnt .nPas, tryCml (seqlCml [tokeq .colonT, pnt .nType] id)]
        (bindNT .nPattern)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  exact pegSound_trySeq hlook cmlG_lookup_Pattern (Or.inl rfl) (Or.inr rfl) i0 ih
    (by decide) notPeg0_nPas

/-- The induction hypothesis for a sub-nonterminal whose start input is only
    known to be no longer than the original input. -/
private theorem subNtRankFrom {n n' : Nonterminal} {i0 i1 i2 : List (Token × Locs)}
    {rh : List PT} {eo : Option (Locs × List HolChar)}
    (ih : PegSoundBelow (mkNT n) i0)
    (hrank : ntRank (mkNT n') < ntRank (mkNT n))
    (hle : i1.length ≤ i0.length)
    (h : PegEval cmlPEG (i1, .nt (mkNT n') id) (.success i2 rh eo)) :
    ∃ pt : PT, rh = [pt] ∧ Flapjack.Misc.Grammar.treeHead pt = .nt (mkNT n') ∧
      Flapjack.Misc.Grammar.validLptree cmlG pt ∧
      i1.map (Prod.map .tok id) = Flapjack.Misc.Grammar.realFringe pt ++
        i2.map (Prod.map .tok id) :=
  ih (mkNT n') i1 (measure_lt_of_le hrank hle) i2 rh eo h

private theorem cmlG_lookup_OptTypEqn :
    cmlG.rules.lookup (mkNT .nOptTypEqn) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.tok .equalsT, .nt (mkNT .nType)] ∨ rhs = []) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_PEsfx :
    cmlG.rules.lookup (mkNT .nPEsfx) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [] ∨ rhs = [.tok .handleT, .nt (mkNT .nPEs)] ∨
          rhs = [.tok .barT, .nt (mkNT .nPEs)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_Ptuple :
    cmlG.rules.lookup (mkNT .nPtuple) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.tok .lparT, .tok .rparT] ∨
          rhs = [.tok .lparT, .nt (mkNT .nPatternList), .tok .rparT]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_LetDec :
    cmlG.rules.lookup (mkNT .nLetDec) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.tok .valT, .nt (mkNT .nPattern), .tok .equalsT, .nt (mkNT .nE)] ∨
          rhs = [.tok .funT, .nt (mkNT .nAndFDecls)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_LetDecs :
    cmlG.rules.lookup (mkNT .nLetDecs) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nLetDec), .nt (mkNT .nLetDecs)] ∨
          rhs = [.tok .semicolonT, .nt (mkNT .nLetDecs)] ∨ rhs = []) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_TyOp :
    cmlG.rules.lookup (mkNT .nTyOp) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nUQTyOp)] ∨ (∃ p m, rhs = [.tok (.longidT p m)])) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_PType :
    cmlG.rules.lookup (mkNT .nPType) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nDType), .tok .starT, .nt (mkNT .nPType)] ∨
          rhs = [.nt (mkNT .nDType)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem isLongidT_eq {t : Token} (h : isLongidT t = true) :
    ∃ p m, t = Token.longidT p m := by
  cases t
  all_goals simp [isLongidT] at h ⊢

/-- Original `peg_sound` case `nOptTypEqn`. -/
private theorem pegSound_nOptTypEqn (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nOptTypEqn) i0) : PegSoundAt (mkNT .nOptTypEqn) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nOptTypEqn) = some (choicelCml [
      seqlCml [tokeq .equalsT, pnt .nType] (bindNT .nOptTypEqn),
      pegfCml (.empty []) (bindNT .nOptTypEqn)]) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨a, ha, eo0, h0⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i pts eo hrule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo0).mp h0
    obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo0).mp h2
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h4
    obtain ⟨l0, hi0, hr1⟩ := tokeqResult h1
    have hshort : i1.length < i0.length := by
      rw [hi0]
      simp
    subst hi0
    subst hr1
    subst hi2
    subst ht2
    simp only [id_eq] at hpts2
    subst hpts2
    subst hpts1
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort h3
    subst hr2
    simp only [List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_OptTypEqn ?_ ?_ ?_
    · have hmap : [.leaf (.tok .equalsT, l0), pt2].map Flapjack.Misc.Grammar.treeHead =
          [.tok .equalsT, .nt (mkNT .nType)] := by
        simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2]
      rw [hmap]
      exact Or.inl rfl
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨r0, _, h0', hpts⟩ :=
      pegfCml_success cmlPEG _ (bindNT .nOptTypEqn) i0 i pts eo0 h0
    obtain ⟨hi, hr⟩ := emptyResult h0'
    subst hi
    subst hr
    subst hpts
    refine mkNd_sound cmlG_lookup_OptTypEqn ?_ ?_ ?_
    · exact Or.inr rfl
    · intro u hu
      simp at hu
    · simp

/-- Original `peg_sound` case `nPEsfx`. -/
private theorem pegSound_nPEsfx (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nPEsfx) i0) : PegSoundAt (mkNT .nPEsfx) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nPEsfx) = some (choicelCml [
      seqlCml [tokeq .handleT, pnt .nPEs] (bindNT .nPEsfx),
      seqlCml [tokeq .barT, pnt .nPEs] (bindNT .nPEsfx),
      pegfCml (.empty []) (bindNT .nPEsfx)]) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨a, ha, eo0, h0⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i pts eo hrule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo0).mp h0
    obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo0).mp h2
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h4
    obtain ⟨l0, hi0, hr1⟩ := tokeqResult h1
    have hshort : i1.length < i0.length := by
      rw [hi0]
      simp
    subst hi0
    subst hr1
    subst hi2
    subst ht2
    simp only [id_eq] at hpts2
    subst hpts2
    subst hpts1
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort h3
    subst hr2
    simp only [List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_PEsfx ?_ ?_ ?_
    · have hmap : [.leaf (.tok .handleT, l0), pt2].map Flapjack.Misc.Grammar.treeHead =
          [.tok .handleT, .nt (mkNT .nPEs)] := by
        simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2]
      rw [hmap]
      exact Or.inr (Or.inl rfl)
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo0).mp h0
    obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo0).mp h2
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h4
    obtain ⟨l0, hi0, hr1⟩ := tokeqResult h1
    have hshort : i1.length < i0.length := by
      rw [hi0]
      simp
    subst hi0
    subst hr1
    subst hi2
    subst ht2
    simp only [id_eq] at hpts2
    subst hpts2
    subst hpts1
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort h3
    subst hr2
    simp only [List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_PEsfx ?_ ?_ ?_
    · have hmap : [.leaf (.tok .barT, l0), pt2].map Flapjack.Misc.Grammar.treeHead =
          [.tok .barT, .nt (mkNT .nPEs)] := by
        simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2]
      rw [hmap]
      exact Or.inr (Or.inr rfl)
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨r0, _, h0', hpts⟩ :=
      pegfCml_success cmlPEG _ (bindNT .nPEsfx) i0 i pts eo0 h0
    obtain ⟨hi, hr⟩ := emptyResult h0'
    subst hi
    subst hr
    subst hpts
    refine mkNd_sound cmlG_lookup_PEsfx ?_ ?_ ?_
    · exact Or.inl rfl
    · intro u hu
      simp at hu
    · simp

/-- Original `peg_sound` case `nPtuple`. -/
private theorem pegSound_nPtuple (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nPtuple) i0) : PegSoundAt (mkNT .nPtuple) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nPtuple) = some (choicelCml [
      seqlCml [tokeq .lparT, tokeq .rparT] (bindNT .nPtuple),
      seqlCml [tokeq .lparT, pnt .nPatternList, tokeq .rparT] (bindNT .nPtuple)]) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨a, ha, eo0, h0⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i pts eo hrule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo0).mp h0
    obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo0).mp h2
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h4
    obtain ⟨l0, hi0, hr1⟩ := tokeqResult h1
    obtain ⟨l2, hi1, hr2⟩ := tokeqResult h3
    subst hi0
    subst hr1
    subst hi1
    subst hr2
    subst hi2
    subst ht2
    simp only [id_eq] at hpts2
    subst hpts2
    subst hpts1
    simp only [List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_Ptuple ?_ ?_ ?_
    · have hmap : [.leaf (.tok .lparT, l0), .leaf (.tok .rparT, l2)].map
          Flapjack.Misc.Grammar.treeHead =
          ([.tok .lparT, .tok .rparT] :
            List (Flapjack.Misc.Grammar.Symbol Token Nonterminal)) := by
        simp only [List.map_cons, List.map_nil, treeHead_leaf]
      rw [hmap]
      exact Or.inl rfl
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo0).mp h0
    obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo0).mp h2
    obtain ⟨i3, r3, t3, eo3, h5, h6, hpts3⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo0).mp h4
    obtain ⟨hi3, ht3⟩ := seqlCml_nil_id h6
    obtain ⟨l0, hi0, hr1⟩ := tokeqResult h1
    have hshort1 : i1.length < i0.length := by
      rw [hi0]
      simp
    have hshort2 : i2.length < i0.length :=
      Nat.lt_of_le_of_lt
        (length_no_greater cmlPEG i1 (.nt (mkNT .nPatternList) id) i2 r2 eo2 h3) hshort1
    subst hi0
    subst hr1
    subst hi3
    subst ht3
    simp only [id_eq] at hpts2 hpts3
    subst hpts3
    subst hpts2
    subst hpts1
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort1 h3
    subst hr2
    obtain ⟨l3, hi2, hr3⟩ := tokeqResult h5
    subst hi2
    subst hr3
    simp only [List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_Ptuple ?_ ?_ ?_
    · have hmap : [.leaf (.tok .lparT, l0), pt2, .leaf (.tok .rparT, l3)].map
          Flapjack.Misc.Grammar.treeHead =
          [.tok .lparT, .nt (mkNT .nPatternList), .tok .rparT] := by
        simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2]
      rw [hmap]
      exact Or.inr rfl
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
    · simp_all [Flapjack.Misc.Grammar.realFringe]

/-- Original `peg_sound` case `nPType`. -/
private theorem pegSound_nPType (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nPType) i0) : PegSoundAt (mkNT .nPType) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nPType) =
      some (seqlCml [pnt .nDType, tryCml (seqlCml [tokeq .starT, pnt .nPType] id)]
        (bindNT .nPType)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  exact pegSound_trySeq hlook cmlG_lookup_PType (Or.inr rfl) (Or.inl rfl) i0 ih
    (by decide) notPeg0_nDType

/-- Original `peg_sound` case `nTyOp`. -/
private theorem pegSound_nTyOp (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nTyOp) i0) : PegSoundAt (mkNT .nTyOp) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nTyOp) =
      some (pegfCml (choicelCml [pnt .nUQTyOp, .tok isLongidT (fun t => mktokLf t)])
        (bindNT .nTyOp)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨r0, eo0, h0, hpts⟩ := pegfCml_success cmlPEG _ (bindNT .nTyOp) i0 i pts eo hrule
  obtain ⟨a, ha, eo1, h1⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i r0 eo0 h0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  subst hpts
  rcases ha with rfl | rfl
  · obtain ⟨pt, hr, hhead, hvalid, hfringe⟩ := subNtRank ih (by decide) h1
    subst hr
    refine mkNd_sound cmlG_lookup_TyOp ?_ ?_ ?_
    · have hmap : [pt].map Flapjack.Misc.Grammar.treeHead = [.nt (mkNT .nUQTyOp)] := by
        simp only [List.map_cons, List.map_nil, hhead]
      rw [hmap]
      exact Or.inl rfl
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu
      exact hvalid
    · simp_all
  · rw [peg_eval_tok_SOME] at h1
    obtain ⟨tk, l0, hP, hi0, hr0, -⟩ := h1
    obtain ⟨p, m, hm⟩ := isLongidT_eq hP
    subst hm
    subst hi0
    subst hr0
    exact tokNode_finish cmlG_lookup_TyOp (Or.inr ⟨p, m, rfl⟩) i

/-- The `nConstructorName` longid guard. -/
private theorem destLongidTCons_head {t : Token} :
    (decide (((destLongidT t).bind (fun p =>
        if p.2 ≠ ofString "" ∧ isAlphaChar (strsub p.2 0) = true ∧
          isUpperChar (strsub p.2 0) = true then some () else none)) = some ()) = true) ↔
      ∃ str s, t = Token.longidT str s ∧ s ≠ ofString "" ∧
        isAlphaChar (strsub s 0) = true ∧ isUpperChar (strsub s 0) = true := by
  rw [decide_eq_true_eq]
  cases t
  all_goals simp [destLongidT]

private theorem cmlG_lookup_ConstructorName :
    cmlG.rules.lookup (mkNT .nConstructorName) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nUQConstructorName)] ∨
          (∃ str s, s ≠ ofString "" ∧ isAlphaChar (strsub s 0) = true ∧
            isUpperChar (strsub s 0) = true ∧ rhs = [.tok (.longidT str s)])) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_PbaseList1 :
    cmlG.rules.lookup (mkNT .nPbaseList1) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nPbase)] ∨
          rhs = [.nt (mkNT .nPbase), .nt (mkNT .nPbaseList1)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `peg_sound` case `nConstructorName`. -/
private theorem pegSound_nConstructorName (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nConstructorName) i0) :
    PegSoundAt (mkNT .nConstructorName) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nConstructorName) = some (choicelCml [
      pegfCml (pnt .nUQConstructorName) (bindNT .nConstructorName),
      .tok (fun t => (destLongidT t).bind (fun p =>
          if p.2 ≠ ofString "" ∧ isAlphaChar (strsub p.2 0) = true ∧
            isUpperChar (strsub p.2 0) = true then some () else none) = some ())
        (fun t => bindNT .nConstructorName (mktokLf t))]) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨a, ha, eo0, h0⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i pts eo hrule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · obtain ⟨r0, _, h0', hpts⟩ :=
      pegfCml_success cmlPEG _ (bindNT .nConstructorName) i0 i pts eo0 h0
    obtain ⟨pt, hr, hhead, hvalid, hfringe⟩ := subNtRank ih (by decide) h0'
    subst hr
    subst hpts
    refine mkNd_sound cmlG_lookup_ConstructorName ?_ ?_ ?_
    · have hmap : [pt].map Flapjack.Misc.Grammar.treeHead = [.nt (mkNT .nUQConstructorName)] :=
        by simp only [List.map_cons, List.map_nil, hhead]
      rw [hmap]
      exact Or.inl rfl
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu
      exact hvalid
    · simp_all
  · exact tokBranch cmlG_lookup_ConstructorName (fun tk hP => by
      obtain ⟨str, s, hs, hne, halpha, hupper⟩ := destLongidTCons_head.mp hP
      subst hs
      exact Or.inr ⟨str, s, hne, halpha, hupper, rfl⟩) h0

/-- Original `peg_sound` case `nPbaseList1`. -/
private theorem pegSound_nPbaseList1 (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nPbaseList1) i0) : PegSoundAt (mkNT .nPbaseList1) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nPbaseList1) =
      some (seqlCml [pnt .nPbase, tryCml (pnt .nPbaseList1)] (bindNT .nPbaseList1)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo).mp hrule
  obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo).mp h2
  obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h4
  obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h1
  have hshort : i1.length < i0.length :=
    not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nPbase) id) i0 i1 r1 eo1 notPeg0_nPbase h1
  subst hr1
  subst hi2
  subst ht2
  simp only [id_eq] at hpts2
  subst hpts2
  subst hpts1
  simp only [tryCml] at h3
  obtain ⟨a, ha, eo3, h5⟩ := pegEval_choicelCml_success_result cmlPEG _ i1 i r2 eo2 h3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort h5
    subst hr2
    simp only [List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_PbaseList1 ?_ ?_ ?_
    · have hmap : [pt1, pt2].map Flapjack.Misc.Grammar.treeHead =
          [.nt (mkNT .nPbase), .nt (mkNT .nPbaseList1)] := by
        simp only [List.map_cons, List.map_nil, hhead1, hhead2]
      rw [hmap]
      exact Or.inr rfl
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hvalid1
      · exact hvalid2
    · simp_all
  · obtain ⟨hi, hr⟩ := emptyResult h5
    subst hi
    subst hr
    simp only [List.append_nil]
    refine mkNd_sound cmlG_lookup_PbaseList1 ?_ ?_ ?_
    · have hmap : [pt1].map Flapjack.Misc.Grammar.treeHead = [.nt (mkNT .nPbase)] := by
        simp only [List.map_cons, List.map_nil, hhead1]
      rw [hmap]
      exact Or.inl rfl
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu
      exact hvalid1
    · simp_all

/-- Original `peg_sound` case `nLetDec`. -/
private theorem pegSound_nLetDec (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nLetDec) i0) : PegSoundAt (mkNT .nLetDec) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nLetDec) = some (choicelCml [
      seqlCml [tokeq .valT, pnt .nPattern, tokeq .equalsT, pnt .nE] (bindNT .nLetDec),
      seqlCml [tokeq .funT, pnt .nAndFDecls] (bindNT .nLetDec)]) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨a, ha, eo0, h0⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i pts eo hrule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo0).mp h0
    obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo0).mp h2
    obtain ⟨i3, r3, t3, eo3, h5, h6, hpts3⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo0).mp h4
    obtain ⟨i4, r4, t4, eo4, h7, h8, hpts4⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i3 _ _ id i t3 eo0).mp h6
    obtain ⟨hi4, ht4⟩ := seqlCml_nil_id h8
    obtain ⟨l0, hi0, hr1⟩ := tokeqResult h1
    have hshort1 : i1.length < i0.length := by
      rw [hi0]
      simp
    have hshort2 : i2.length < i0.length :=
      Nat.lt_of_le_of_lt
        (length_no_greater cmlPEG i1 (.nt (mkNT .nPattern) id) i2 r2 eo2 h3) hshort1
    have hshort3 : i3.length < i0.length :=
      Nat.lt_of_le_of_lt (length_no_greater cmlPEG i2 (tokeq .equalsT) i3 r3 eo3 h5) hshort2
    subst hi0
    subst hr1
    subst hi4
    subst ht4
    simp only [id_eq] at hpts2 hpts3 hpts4
    subst hpts4
    subst hpts3
    subst hpts2
    subst hpts1
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort1 h3
    subst hr2
    obtain ⟨l3, hi2, hr3⟩ := tokeqResult h5
    subst hi2
    subst hr3
    obtain ⟨pt4, hr4, hhead4, hvalid4, hfringe4⟩ := subNtShort ih hshort3 h7
    subst hr4
    simp only [List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_LetDec ?_ ?_ ?_
    · have hmap : [.leaf (.tok .valT, l0), pt2, .leaf (.tok .equalsT, l3), pt4].map
          Flapjack.Misc.Grammar.treeHead =
          [.tok .valT, .nt (mkNT .nPattern), .tok .equalsT, .nt (mkNT .nE)] := by
        simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2, hhead4]
      rw [hmap]
      exact Or.inl rfl
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid4
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo0).mp h0
    obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo0).mp h2
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h4
    obtain ⟨l0, hi0, hr1⟩ := tokeqResult h1
    have hshort : i1.length < i0.length := by
      rw [hi0]
      simp
    subst hi0
    subst hr1
    subst hi2
    subst ht2
    simp only [id_eq] at hpts2
    subst hpts2
    subst hpts1
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort h3
    subst hr2
    simp only [List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_LetDec ?_ ?_ ?_
    · have hmap : [.leaf (.tok .funT, l0), pt2].map Flapjack.Misc.Grammar.treeHead =
          [.tok .funT, .nt (mkNT .nAndFDecls)] := by
        simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2]
      rw [hmap]
      exact Or.inr rfl
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
    · simp_all [Flapjack.Misc.Grammar.realFringe]

/-- Original `peg_sound` case `nLetDecs`. -/
private theorem pegSound_nLetDecs (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nLetDecs) i0) : PegSoundAt (mkNT .nLetDecs) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nLetDecs) = some (choicelCml [
      seqlCml [pnt .nLetDec, pnt .nLetDecs] (bindNT .nLetDecs),
      seqlCml [tokeq .semicolonT, pnt .nLetDecs] (bindNT .nLetDecs),
      pegfCml (.empty []) (bindNT .nLetDecs)]) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨a, ha, eo0, h0⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i pts eo hrule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo0).mp h0
    obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo0).mp h2
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h4
    obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h1
    have hshort : i1.length < i0.length :=
      not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nLetDec) id) i0 i1 r1 eo1
        notPeg0_nLetDec h1
    subst hr1
    subst hi2
    subst ht2
    simp only [id_eq] at hpts2
    subst hpts2
    subst hpts1
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort h3
    subst hr2
    simp only [List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_LetDecs ?_ ?_ ?_
    · have hmap : [pt1, pt2].map Flapjack.Misc.Grammar.treeHead =
          [.nt (mkNT .nLetDec), .nt (mkNT .nLetDecs)] := by
        simp only [List.map_cons, List.map_nil, hhead1, hhead2]
      rw [hmap]
      exact Or.inl rfl
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hvalid1
      · exact hvalid2
    · simp_all
  · obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo0).mp h0
    obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo0).mp h2
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h4
    obtain ⟨l0, hi0, hr1⟩ := tokeqResult h1
    have hshort : i1.length < i0.length := by
      rw [hi0]
      simp
    subst hi0
    subst hr1
    subst hi2
    subst ht2
    simp only [id_eq] at hpts2
    subst hpts2
    subst hpts1
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort h3
    subst hr2
    simp only [List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_LetDecs ?_ ?_ ?_
    · have hmap : [.leaf (.tok .semicolonT, l0), pt2].map Flapjack.Misc.Grammar.treeHead =
          [.tok .semicolonT, .nt (mkNT .nLetDecs)] := by
        simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2]
      rw [hmap]
      exact Or.inr (Or.inl rfl)
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨r0, _, h0', hpts⟩ :=
      pegfCml_success cmlPEG _ (bindNT .nLetDecs) i0 i pts eo0 h0
    obtain ⟨hi, hr⟩ := emptyResult h0'
    subst hi
    subst hr
    subst hpts
    refine mkNd_sound cmlG_lookup_LetDecs ?_ ?_ ?_
    · exact Or.inr (Or.inr rfl)
    · intro u hu
      simp at hu
    · simp

private theorem cmlG_lookup_NonETopLevelDecs :
    cmlG.rules.lookup (mkNT .nNonETopLevelDecs) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nDecl), .nt (mkNT .nNonETopLevelDecs)] ∨
          rhs = [.tok .semicolonT, .nt (mkNT .nTopLevelDecs)] ∨ rhs = []) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_TopLevelDecs :
    cmlG.rules.lookup (mkNT .nTopLevelDecs) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nE), .tok .semicolonT, .nt (mkNT .nTopLevelDecs)] ∨
          rhs = [.nt (mkNT .nDecl), .nt (mkNT .nNonETopLevelDecs)] ∨
          rhs = [.tok .semicolonT, .nt (mkNT .nTopLevelDecs)] ∨ rhs = []) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `peg_sound` case `nNonETopLevelDecs`. -/
private theorem pegSound_nNonETopLevelDecs (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nNonETopLevelDecs) i0) :
    PegSoundAt (mkNT .nNonETopLevelDecs) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nNonETopLevelDecs) = some (choicelCml [
      seqlCml [pnt .nDecl, pnt .nNonETopLevelDecs] (bindNT .nNonETopLevelDecs),
      seqlCml [tokeq .semicolonT, pnt .nTopLevelDecs] (bindNT .nNonETopLevelDecs),
      pegfCml (.empty []) (bindNT .nNonETopLevelDecs)]) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨a, ha, eo0, h0⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i pts eo hrule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo0).mp h0
    obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo0).mp h2
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h4
    obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h1
    have hshort : i1.length < i0.length :=
      not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nDecl) id) i0 i1 r1 eo1 notPeg0_nDecl h1
    subst hr1
    subst hi2
    subst ht2
    simp only [id_eq] at hpts2
    subst hpts2
    subst hpts1
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort h3
    subst hr2
    simp only [List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_NonETopLevelDecs ?_ ?_ ?_
    · have hmap : [pt1, pt2].map Flapjack.Misc.Grammar.treeHead =
          [.nt (mkNT .nDecl), .nt (mkNT .nNonETopLevelDecs)] := by
        simp only [List.map_cons, List.map_nil, hhead1, hhead2]
      rw [hmap]
      exact Or.inl rfl
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hvalid1
      · exact hvalid2
    · simp_all
  · obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo0).mp h0
    obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo0).mp h2
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h4
    obtain ⟨l0, hi0, hr1⟩ := tokeqResult h1
    have hshort : i1.length < i0.length := by
      rw [hi0]
      simp
    subst hi0
    subst hr1
    subst hi2
    subst ht2
    simp only [id_eq] at hpts2
    subst hpts2
    subst hpts1
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort h3
    subst hr2
    simp only [List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_NonETopLevelDecs ?_ ?_ ?_
    · have hmap : [.leaf (.tok .semicolonT, l0), pt2].map Flapjack.Misc.Grammar.treeHead =
          [.tok .semicolonT, .nt (mkNT .nTopLevelDecs)] := by
        simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2]
      rw [hmap]
      exact Or.inr (Or.inl rfl)
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨r0, _, h0', hpts⟩ :=
      pegfCml_success cmlPEG _ (bindNT .nNonETopLevelDecs) i0 i pts eo0 h0
    obtain ⟨hi, hr⟩ := emptyResult h0'
    subst hi
    subst hr
    subst hpts
    refine mkNd_sound cmlG_lookup_NonETopLevelDecs ?_ ?_ ?_
    · exact Or.inr (Or.inr rfl)
    · intro u hu
      simp at hu
    · simp

/-- Original `peg_sound` case `nTopLevelDecs`. -/
private theorem pegSound_nTopLevelDecs (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nTopLevelDecs) i0) : PegSoundAt (mkNT .nTopLevelDecs) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nTopLevelDecs) = some (choicelCml [
      seqlCml [pnt .nE, tokeq .semicolonT, pnt .nTopLevelDecs] (bindNT .nTopLevelDecs),
      seqlCml [pnt .nDecl, pnt .nNonETopLevelDecs] (bindNT .nTopLevelDecs),
      seqlCml [tokeq .semicolonT, pnt .nTopLevelDecs] (bindNT .nTopLevelDecs),
      pegfCml (.empty []) (bindNT .nTopLevelDecs)]) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨a, ha, eo0, h0⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i pts eo hrule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo0).mp h0
    obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo0).mp h2
    obtain ⟨i3, r3, t3, eo3, h5, h6, hpts3⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo0).mp h4
    obtain ⟨hi3, ht3⟩ := seqlCml_nil_id h6
    obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h1
    have hshort1 : i1.length < i0.length :=
      not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nE) id) i0 i1 r1 eo1 notPeg0_nE h1
    have hshort2 : i2.length < i0.length :=
      Nat.lt_of_le_of_lt (length_no_greater cmlPEG i1 (tokeq .semicolonT) i2 r2 eo2 h3) hshort1
    subst hr1
    subst hi3
    subst ht3
    simp only [id_eq] at hpts2 hpts3
    subst hpts3
    subst hpts2
    subst hpts1
    obtain ⟨l2, hi2, hr2⟩ := tokeqResult h3
    subst hi2
    subst hr2
    obtain ⟨pt3, hr3, hhead3, hvalid3, hfringe3⟩ := subNtShort ih hshort2 h5
    subst hr3
    simp only [List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_TopLevelDecs ?_ ?_ ?_
    · have hmap : [pt1, .leaf (.tok .semicolonT, l2), pt3].map
          Flapjack.Misc.Grammar.treeHead =
          [.nt (mkNT .nE), .tok .semicolonT, .nt (mkNT .nTopLevelDecs)] := by
        simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead1, hhead3]
      rw [hmap]
      exact Or.inl rfl
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · exact hvalid1
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid3
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo0).mp h0
    obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo0).mp h2
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h4
    obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h1
    have hshort : i1.length < i0.length :=
      not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nDecl) id) i0 i1 r1 eo1 notPeg0_nDecl h1
    subst hr1
    subst hi2
    subst ht2
    simp only [id_eq] at hpts2
    subst hpts2
    subst hpts1
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ :=
      subNtRankFrom ih (by decide) (Nat.le_of_lt hshort) h3
    subst hr2
    simp only [List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_TopLevelDecs ?_ ?_ ?_
    · have hmap : [pt1, pt2].map Flapjack.Misc.Grammar.treeHead =
          [.nt (mkNT .nDecl), .nt (mkNT .nNonETopLevelDecs)] := by
        simp only [List.map_cons, List.map_nil, hhead1, hhead2]
      rw [hmap]
      exact Or.inr (Or.inl rfl)
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hvalid1
      · exact hvalid2
    · simp_all
  · obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo0).mp h0
    obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo0).mp h2
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h4
    obtain ⟨l0, hi0, hr1⟩ := tokeqResult h1
    have hshort : i1.length < i0.length := by
      rw [hi0]
      simp
    subst hi0
    subst hr1
    subst hi2
    subst ht2
    simp only [id_eq] at hpts2
    subst hpts2
    subst hpts1
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort h3
    subst hr2
    simp only [List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_TopLevelDecs ?_ ?_ ?_
    · have hmap : [.leaf (.tok .semicolonT, l0), pt2].map Flapjack.Misc.Grammar.treeHead =
          [.tok .semicolonT, .nt (mkNT .nTopLevelDecs)] := by
        simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2]
      rw [hmap]
      exact Or.inr (Or.inr (Or.inl rfl))
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨r0, _, h0', hpts⟩ :=
      pegfCml_success cmlPEG _ (bindNT .nTopLevelDecs) i0 i pts eo0 h0
    obtain ⟨hi, hr⟩ := emptyResult h0'
    subst hi
    subst hr
    subst hpts
    refine mkNd_sound cmlG_lookup_TopLevelDecs ?_ ?_ ?_
    · exact Or.inr (Or.inr (Or.inr rfl))
    · intro u hu
      simp at hu
    · simp

private theorem cmlG_lookup_SpecLine :
    cmlG.rules.lookup (mkNT .nSpecLine) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.tok .valT, .nt (mkNT .nV), .tok .colonT, .nt (mkNT .nType)] ∨
          rhs = [.tok .typeT, .nt (mkNT .nTypeName), .nt (mkNT .nOptTypEqn)] ∨
          rhs = [.tok .exceptionT, .nt (mkNT .nDconstructor)] ∨
          rhs = [.nt (mkNT .nTypeDec)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_Decl :
    cmlG.rules.lookup (mkNT .nDecl) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.tok .valT, .nt (mkNT .nPattern), .tok .equalsT, .nt (mkNT .nE)] ∨
          rhs = [.tok .funT, .nt (mkNT .nAndFDecls)] ∨
          rhs = [.nt (mkNT .nTypeDec)] ∨
          rhs = [.tok .exceptionT, .nt (mkNT .nDconstructor)] ∨
          rhs = [.nt (mkNT .nTypeAbbrevDec)] ∨
          rhs = [.tok .localT, .nt (mkNT .nDecls), .tok .inT, .nt (mkNT .nDecls),
            .tok .endT] ∨
          rhs = [.nt (mkNT .nStructure)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `peg_sound` case `nSpecLine`. -/
private theorem pegSound_nSpecLine (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nSpecLine) i0) : PegSoundAt (mkNT .nSpecLine) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nSpecLine) = some (choicelCml [
      seqlCml [tokeq .valT, pnt .nV, tokeq .colonT, pnt .nType] (bindNT .nSpecLine),
      seqlCml [tokeq .typeT, pnt .nTypeName, pnt .nOptTypEqn] (bindNT .nSpecLine),
      seqlCml [tokeq .exceptionT, pnt .nDconstructor] (bindNT .nSpecLine),
      pegfCml (pnt .nTypeDec) (bindNT .nSpecLine)]) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨a, ha, eo0, h0⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i pts eo hrule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo0).mp h0
    obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo0).mp h2
    obtain ⟨i3, r3, t3, eo3, h5, h6, hpts3⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo0).mp h4
    obtain ⟨i4, r4, t4, eo4, h7, h8, hpts4⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i3 _ _ id i t3 eo0).mp h6
    obtain ⟨hi4, ht4⟩ := seqlCml_nil_id h8
    obtain ⟨l0, hi0, hr1⟩ := tokeqResult h1
    have hshort1 : i1.length < i0.length := by
      rw [hi0]
      simp
    have hshort2 : i2.length < i0.length :=
      Nat.lt_of_le_of_lt
        (length_no_greater cmlPEG i1 (.nt (mkNT .nV) id) i2 r2 eo2 h3) hshort1
    have hshort3 : i3.length < i0.length :=
      Nat.lt_of_le_of_lt (length_no_greater cmlPEG i2 (tokeq .colonT) i3 r3 eo3 h5) hshort2
    subst hi0
    subst hr1
    subst hi4
    subst ht4
    simp only [id_eq] at hpts2 hpts3 hpts4
    subst hpts4
    subst hpts3
    subst hpts2
    subst hpts1
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort1 h3
    subst hr2
    obtain ⟨l3, hi2, hr3⟩ := tokeqResult h5
    subst hi2
    subst hr3
    obtain ⟨pt4, hr4, hhead4, hvalid4, hfringe4⟩ := subNtShort ih hshort3 h7
    subst hr4
    simp only [List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_SpecLine ?_ ?_ ?_
    · have hmap : [.leaf (.tok .valT, l0), pt2, .leaf (.tok .colonT, l3), pt4].map
          Flapjack.Misc.Grammar.treeHead =
          [.tok .valT, .nt (mkNT .nV), .tok .colonT, .nt (mkNT .nType)] := by
        simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2, hhead4]
      rw [hmap]
      exact Or.inl rfl
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid4
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo0).mp h0
    obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo0).mp h2
    obtain ⟨i3, r3, t3, eo3, h5, h6, hpts3⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo0).mp h4
    obtain ⟨hi3, ht3⟩ := seqlCml_nil_id h6
    obtain ⟨l0, hi0, hr1⟩ := tokeqResult h1
    have hshort1 : i1.length < i0.length := by
      rw [hi0]
      simp
    have hshort2 : i2.length < i0.length :=
      Nat.lt_of_le_of_lt
        (length_no_greater cmlPEG i1 (.nt (mkNT .nTypeName) id) i2 r2 eo2 h3) hshort1
    subst hi0
    subst hr1
    subst hi3
    subst ht3
    simp only [id_eq] at hpts2 hpts3
    subst hpts3
    subst hpts2
    subst hpts1
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort1 h3
    subst hr2
    obtain ⟨pt3, hr3, hhead3, hvalid3, hfringe3⟩ :=
      subNtRankFrom ih (by decide) (Nat.le_of_lt hshort2) h5
    subst hr3
    simp only [List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_SpecLine ?_ ?_ ?_
    · have hmap : [.leaf (.tok .typeT, l0), pt2, pt3].map
          Flapjack.Misc.Grammar.treeHead =
          [.tok .typeT, .nt (mkNT .nTypeName), .nt (mkNT .nOptTypEqn)] := by
        simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2, hhead3]
      rw [hmap]
      exact Or.inr (Or.inl rfl)
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
      · exact hvalid3
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo0).mp h0
    obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo0).mp h2
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h4
    obtain ⟨l0, hi0, hr1⟩ := tokeqResult h1
    have hshort : i1.length < i0.length := by
      rw [hi0]
      simp
    subst hi0
    subst hr1
    subst hi2
    subst ht2
    simp only [id_eq] at hpts2
    subst hpts2
    subst hpts1
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort h3
    subst hr2
    simp only [List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_SpecLine ?_ ?_ ?_
    · have hmap : [.leaf (.tok .exceptionT, l0), pt2].map
          Flapjack.Misc.Grammar.treeHead =
          [.tok .exceptionT, .nt (mkNT .nDconstructor)] := by
        simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2]
      rw [hmap]
      exact Or.inr (Or.inr (Or.inl rfl))
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨r0, _, h0', hpts⟩ :=
      pegfCml_success cmlPEG _ (bindNT .nSpecLine) i0 i pts eo0 h0
    obtain ⟨pt, hr, hhead, hvalid, hfringe⟩ := subNtRank ih (by decide) h0'
    subst hr
    subst hpts
    refine mkNd_sound cmlG_lookup_SpecLine ?_ ?_ ?_
    · have hmap : [pt].map Flapjack.Misc.Grammar.treeHead = [.nt (mkNT .nTypeDec)] := by
        simp only [List.map_cons, List.map_nil, hhead]
      rw [hmap]
      exact Or.inr (Or.inr (Or.inr rfl))
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu
      exact hvalid
    · simp_all

/-- Original `peg_sound` case `nDecl`. -/
private theorem pegSound_nDecl (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nDecl) i0) : PegSoundAt (mkNT .nDecl) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nDecl) = some (choicelCml [
      seqlCml [tokeq .valT, pnt .nPattern, tokeq .equalsT, pnt .nE] (bindNT .nDecl),
      seqlCml [tokeq .funT, pnt .nAndFDecls] (bindNT .nDecl),
      seqlCml [tokeq .exceptionT, pnt .nDconstructor] (bindNT .nDecl),
      seqlCml [tokeq .localT, pnt .nDecls, tokeq .inT, pnt .nDecls, tokeq .endT]
        (bindNT .nDecl),
      seqlCml [pnt .nTypeDec] (bindNT .nDecl),
      seqlCml [pnt .nTypeAbbrevDec] (bindNT .nDecl),
      seqlCml [pnt .nStructure] (bindNT .nDecl)]) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨a, ha, eo0, h0⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i pts eo hrule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo0).mp h0
    obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo0).mp h2
    obtain ⟨i3, r3, t3, eo3, h5, h6, hpts3⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo0).mp h4
    obtain ⟨i4, r4, t4, eo4, h7, h8, hpts4⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i3 _ _ id i t3 eo0).mp h6
    obtain ⟨hi4, ht4⟩ := seqlCml_nil_id h8
    obtain ⟨l0, hi0, hr1⟩ := tokeqResult h1
    have hshort1 : i1.length < i0.length := by
      rw [hi0]
      simp
    have hshort2 : i2.length < i0.length :=
      Nat.lt_of_le_of_lt
        (length_no_greater cmlPEG i1 (.nt (mkNT .nPattern) id) i2 r2 eo2 h3) hshort1
    have hshort3 : i3.length < i0.length :=
      Nat.lt_of_le_of_lt (length_no_greater cmlPEG i2 (tokeq .equalsT) i3 r3 eo3 h5) hshort2
    subst hi0
    subst hr1
    subst hi4
    subst ht4
    simp only [id_eq] at hpts2 hpts3 hpts4
    subst hpts4
    subst hpts3
    subst hpts2
    subst hpts1
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort1 h3
    subst hr2
    obtain ⟨l3, hi2, hr3⟩ := tokeqResult h5
    subst hi2
    subst hr3
    obtain ⟨pt4, hr4, hhead4, hvalid4, hfringe4⟩ := subNtShort ih hshort3 h7
    subst hr4
    simp only [List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_Decl ?_ ?_ ?_
    · have hmap : [.leaf (.tok .valT, l0), pt2, .leaf (.tok .equalsT, l3), pt4].map
          Flapjack.Misc.Grammar.treeHead =
          [.tok .valT, .nt (mkNT .nPattern), .tok .equalsT, .nt (mkNT .nE)] := by
        simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2, hhead4]
      rw [hmap]
      exact Or.inl rfl
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid4
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo0).mp h0
    obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo0).mp h2
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h4
    obtain ⟨l0, hi0, hr1⟩ := tokeqResult h1
    have hshort : i1.length < i0.length := by
      rw [hi0]
      simp
    subst hi0
    subst hr1
    subst hi2
    subst ht2
    simp only [id_eq] at hpts2
    subst hpts2
    subst hpts1
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort h3
    subst hr2
    simp only [List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_Decl ?_ ?_ ?_
    · have hmap : [.leaf (.tok .funT, l0), pt2].map Flapjack.Misc.Grammar.treeHead =
          [.tok .funT, .nt (mkNT .nAndFDecls)] := by
        simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2]
      rw [hmap]
      exact Or.inr (Or.inl rfl)
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo0).mp h0
    obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo0).mp h2
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h4
    obtain ⟨l0, hi0, hr1⟩ := tokeqResult h1
    have hshort : i1.length < i0.length := by
      rw [hi0]
      simp
    subst hi0
    subst hr1
    subst hi2
    subst ht2
    simp only [id_eq] at hpts2
    subst hpts2
    subst hpts1
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort h3
    subst hr2
    simp only [List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_Decl ?_ ?_ ?_
    · have hmap : [.leaf (.tok .exceptionT, l0), pt2].map
          Flapjack.Misc.Grammar.treeHead =
          [.tok .exceptionT, .nt (mkNT .nDconstructor)] := by
        simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2]
      rw [hmap]
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo0).mp h0
    obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo0).mp h2
    obtain ⟨i3, r3, t3, eo3, h5, h6, hpts3⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo0).mp h4
    obtain ⟨i4, r4, t4, eo4, h7, h8, hpts4⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i3 _ _ id i t3 eo0).mp h6
    obtain ⟨i5, r5, t5, eo5, h9, h10, hpts5⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i4 _ _ id i t4 eo0).mp h8
    obtain ⟨hi5, ht5⟩ := seqlCml_nil_id h10
    obtain ⟨l0, hi0, hr1⟩ := tokeqResult h1
    have hshort1 : i1.length < i0.length := by
      rw [hi0]
      simp
    have hshort2 : i2.length < i0.length :=
      Nat.lt_of_le_of_lt
        (length_no_greater cmlPEG i1 (.nt (mkNT .nDecls) id) i2 r2 eo2 h3) hshort1
    have hshort3 : i3.length < i0.length :=
      Nat.lt_of_le_of_lt (length_no_greater cmlPEG i2 (tokeq .inT) i3 r3 eo3 h5) hshort2
    have hshort4 : i4.length < i0.length :=
      Nat.lt_of_le_of_lt
        (length_no_greater cmlPEG i3 (.nt (mkNT .nDecls) id) i4 r4 eo4 h7) hshort3
    subst hi0
    subst hr1
    subst hi5
    subst ht5
    simp only [id_eq] at hpts2 hpts3 hpts4 hpts5
    subst hpts5
    subst hpts4
    subst hpts3
    subst hpts2
    subst hpts1
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort1 h3
    subst hr2
    obtain ⟨l3, hi2, hr3⟩ := tokeqResult h5
    subst hi2
    subst hr3
    obtain ⟨pt4, hr4, hhead4, hvalid4, hfringe4⟩ := subNtShort ih hshort3 h7
    subst hr4
    obtain ⟨l5, hi4, hr5⟩ := tokeqResult h9
    subst hi4
    subst hr5
    simp only [List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_Decl ?_ ?_ ?_
    · have hmap : [.leaf (.tok .localT, l0), pt2, .leaf (.tok .inT, l3), pt4,
          .leaf (.tok .endT, l5)].map Flapjack.Misc.Grammar.treeHead =
          [.tok .localT, .nt (mkNT .nDecls), .tok .inT, .nt (mkNT .nDecls),
            .tok .endT] := by
        simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2, hhead4]
      rw [hmap]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid4
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo0).mp h0
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h2
    obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h1
    subst hr1
    subst hi2
    subst ht2
    simp only [List.append_nil] at hpts1
    subst hpts1
    refine mkNd_sound cmlG_lookup_Decl ?_ ?_ ?_
    · have hmap : [pt1].map Flapjack.Misc.Grammar.treeHead = [.nt (mkNT .nTypeDec)] := by
        simp only [List.map_cons, List.map_nil, hhead1]
      rw [hmap]
      exact Or.inr (Or.inr (Or.inl rfl))
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu
      exact hvalid1
    · simp_all
  · obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo0).mp h0
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h2
    obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h1
    subst hr1
    subst hi2
    subst ht2
    simp only [List.append_nil] at hpts1
    subst hpts1
    refine mkNd_sound cmlG_lookup_Decl ?_ ?_ ?_
    · have hmap : [pt1].map Flapjack.Misc.Grammar.treeHead = [.nt (mkNT .nTypeAbbrevDec)] :=
        by simp only [List.map_cons, List.map_nil, hhead1]
      rw [hmap]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu
      exact hvalid1
    · simp_all
  · obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo0).mp h0
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h2
    obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h1
    subst hr1
    subst hi2
    subst ht2
    simp only [List.append_nil] at hpts1
    subst hpts1
    refine mkNd_sound cmlG_lookup_Decl ?_ ?_ ?_
    · have hmap : [pt1].map Flapjack.Misc.Grammar.treeHead = [.nt (mkNT .nStructure)] := by
        simp only [List.map_cons, List.map_nil, hhead1]
      rw [hmap]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu
      exact hvalid1
    · simp_all

/-! ## The `pegLinfix` cases -/

private theorem cmlG_lookup_Emult :
    cmlG.rules.lookup (mkNT .nEmult) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nEmult), .nt (mkNT .nMultOps), .nt (mkNT .nEapp)] ∨
          rhs = [.nt (mkNT .nEapp)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_Eadd :
    cmlG.rules.lookup (mkNT .nEadd) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nEadd), .nt (mkNT .nAddOps), .nt (mkNT .nEmult)] ∨
          rhs = [.nt (mkNT .nEmult)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_Erel :
    cmlG.rules.lookup (mkNT .nErel) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nErel), .nt (mkNT .nRelOps), .nt (mkNT .nElistop)] ∨
          rhs = [.nt (mkNT .nElistop)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_Ecomp :
    cmlG.rules.lookup (mkNT .nEcomp) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nEcomp), .nt (mkNT .nCompOps), .nt (mkNT .nErel)] ∨
          rhs = [.nt (mkNT .nErel)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_Ebefore :
    cmlG.rules.lookup (mkNT .nEbefore) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nEbefore), .tok (.alphaT (ofString "before")), .nt (mkNT .nEcomp)] ∨
          rhs = [.nt (mkNT .nEcomp)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_ElogicAND :
    cmlG.rules.lookup (mkNT .nElogicAND) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nElogicAND), .tok .andalsoT, .nt (mkNT .nEtyped)] ∨
          rhs = [.nt (mkNT .nEtyped)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_ElogicOR :
    cmlG.rules.lookup (mkNT .nElogicOR) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nElogicOR), .tok .orelseT, .nt (mkNT .nElogicAND)] ∨
          rhs = [.nt (mkNT .nElogicAND)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_TyVarList :
    cmlG.rules.lookup (mkNT .nTyVarList) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nTyvarN)] ∨
          rhs = [.nt (mkNT .nTyVarList), .tok .commaT, .nt (mkNT .nTyvarN)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_AndFDecls :
    cmlG.rules.lookup (mkNT .nAndFDecls) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nFDecl)] ∨
          rhs = [.nt (mkNT .nAndFDecls), .tok .andT, .nt (mkNT .nFDecl)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- A `pnt` sub-symbol parsed from strictly shorter input, stated with HOL's
    `pegsym_to_sym` membership form. -/
private theorem pegSoundAt_pnt_short {n n' : Nonterminal} {i1 i2 : List (Token × Locs)}
    {i0 : List (Token × Locs)} {rh : List PT} {eo : Option (Locs × List HolChar)}
    (ih : PegSoundBelow (mkNT n) i0) (hlt : i1.length < i0.length)
    (h : PegEval cmlPEG (i1, .nt (mkNT n') id) (.success i2 rh eo)) :
    ∃ pt : PT, rh = [pt] ∧
      Flapjack.Misc.Grammar.treeHead pt ∈ pegsymToSym (.nt (mkNT n') id : PSym) ∧
      Flapjack.Misc.Grammar.validLptree cmlG pt ∧
      i1.map (Prod.map .tok id) = Flapjack.Misc.Grammar.realFringe pt ++
        i2.map (Prod.map .tok id) := by
  obtain ⟨pt, hr, hhead, hvalid, hfringe⟩ := subNtShort ih hlt h
  refine ⟨pt, hr, ?_, hvalid, hfringe⟩
  rw [hhead]
  simp [pegsymToSym]

/-- A `pnt` sub-symbol parsed from the same input, at strictly smaller rank. -/
private theorem pegSoundAt_pnt_same {n n' : Nonterminal} {i0 i2 : List (Token × Locs)}
    {rh : List PT} {eo : Option (Locs × List HolChar)}
    (ih : PegSoundBelow (mkNT n) i0) (hrank : ntRank (mkNT n') < ntRank (mkNT n))
    (h : PegEval cmlPEG (i0, .nt (mkNT n') id) (.success i2 rh eo)) :
    ∃ pt : PT, rh = [pt] ∧
      Flapjack.Misc.Grammar.treeHead pt ∈ pegsymToSym (.nt (mkNT n') id : PSym) ∧
      Flapjack.Misc.Grammar.validLptree cmlG pt ∧
      i0.map (Prod.map .tok id) = Flapjack.Misc.Grammar.realFringe pt ++
        i2.map (Prod.map .tok id) := by
  obtain ⟨pt, hr, hhead, hvalid, hfringe⟩ := subNtRank ih hrank h
  refine ⟨pt, hr, ?_, hvalid, hfringe⟩
  rw [hhead]
  simp [pegsymToSym]

/-- A `tokeq` sub-symbol, in the same membership form. -/
private theorem pegSoundAt_tokeq {t : Token} {i0 i : List (Token × Locs)} {rh : List PT}
    {eo : Option (Locs × List HolChar)}
    (h : PegEval cmlPEG (i0, tokeq t) (.success i rh eo)) :
    ∃ pt : PT, rh = [pt] ∧
      Flapjack.Misc.Grammar.treeHead pt ∈ pegsymToSym (tokeq t : PSym) ∧
      Flapjack.Misc.Grammar.validLptree cmlG pt ∧
      i0.map (Prod.map .tok id) = Flapjack.Misc.Grammar.realFringe pt ++
        i.map (Prod.map .tok id) := by
  obtain ⟨l0, hi0, hr0⟩ := tokeqResult h
  subst hi0
  subst hr0
  refine ⟨.leaf (.tok t, l0), rfl, ?_, ?_, ?_⟩
  · rw [treeHead_leaf]
    simp [pegsymToSym, tokeq]
  · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
      Flapjack.Misc.Grammar.validPtree]
  · simp [Flapjack.Misc.Grammar.realFringe]

/-- The `pegLinfix` case where both the operand and the separator are
    nonterminals, via HOL's `peg_linfix_correct_lemma`. -/
private theorem pegSound_linfix_nt {n nS nP : Nonterminal} {i0 : List (Token × Locs)}
    (ih : PegSoundBelow (mkNT n) i0)
    {prods : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) → Prop}
    (hlook : cmlPEG.rules.lookup (mkNT n) =
      some (pegLinfix (mkNT n) (.nt (mkNT nS) id) (.nt (mkNT nP) id)))
    (hlookG : cmlG.rules.lookup (mkNT n) = some prods)
    (hprod1 : ∀ gsym, gsym ∈ pegsymToSym (.nt (mkNT nS) id : PSym) → prods [gsym])
    (hprod3 : ∀ gsep gsym, gsep ∈ pegsymToSym (.nt (mkNT nP) id : PSym) →
      gsym ∈ pegsymToSym (.nt (mkNT nS) id : PSym) → prods [.nt (mkNT n), gsep, gsym])
    (hnotpeg0 : ¬ Peg0 cmlPEG (.nt (mkNT nS) id))
    (hrankS : ntRank (mkNT nS) < ntRank (mkNT n))
    (hrankP : ntRank (mkNT nP) < ntRank (mkNT n)) :
    PegSoundAt (mkNT n) i0 := by
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  exact pegLinfix_correct_lemma (mkNT n) _ _ i0 i pts eo hrule
    (fun i0' i' pts' s eo' hs hlt h' => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl
      · exact pegSoundAt_pnt_short ih hlt h'
      · exact pegSoundAt_pnt_short ih hlt h')
    (fun i' pts' s eo' hs h' => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl
      · exact pegSoundAt_pnt_same ih hrankS h'
      · exact pegSoundAt_pnt_same ih hrankP h')
    hnotpeg0 ⟨prods, hlookG⟩
    (fun gsym hg => ⟨prods, hlookG, hprod1 gsym hg⟩)
    (fun gsep gsym h1 h2 => ⟨prods, hlookG, hprod3 gsep gsym h1 h2⟩)

/-- The `pegLinfix` case whose separator is a single token. -/
private theorem pegSound_linfix_tok {n nS : Nonterminal} {t : Token} {i0 : List (Token × Locs)}
    (ih : PegSoundBelow (mkNT n) i0)
    {prods : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) → Prop}
    (hlook : cmlPEG.rules.lookup (mkNT n) =
      some (pegLinfix (mkNT n) (.nt (mkNT nS) id) (tokeq t)))
    (hlookG : cmlG.rules.lookup (mkNT n) = some prods)
    (hprod1 : ∀ gsym, gsym ∈ pegsymToSym (.nt (mkNT nS) id : PSym) → prods [gsym])
    (hprod3 : ∀ gsep gsym, gsep ∈ pegsymToSym (tokeq t : PSym) →
      gsym ∈ pegsymToSym (.nt (mkNT nS) id : PSym) → prods [.nt (mkNT n), gsep, gsym])
    (hnotpeg0 : ¬ Peg0 cmlPEG (.nt (mkNT nS) id))
    (hrankS : ntRank (mkNT nS) < ntRank (mkNT n)) :
    PegSoundAt (mkNT n) i0 := by
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  exact pegLinfix_correct_lemma (mkNT n) _ _ i0 i pts eo hrule
    (fun i0' i' pts' s eo' hs hlt h' => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl
      · exact pegSoundAt_pnt_short ih hlt h'
      · exact pegSoundAt_tokeq h')
    (fun i' pts' s eo' hs h' => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl
      · exact pegSoundAt_pnt_same ih hrankS h'
      · exact pegSoundAt_tokeq h')
    hnotpeg0 ⟨prods, hlookG⟩
    (fun gsym hg => ⟨prods, hlookG, hprod1 gsym hg⟩)
    (fun gsep gsym h1 h2 => ⟨prods, hlookG, hprod3 gsep gsym h1 h2⟩)

/-- Original `peg_sound` case `nEmult`. -/
private theorem pegSound_nEmult (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nEmult) i0) : PegSoundAt (mkNT .nEmult) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nEmult) =
      some (pegLinfix (mkNT .nEmult) (.nt (mkNT .nEapp) id) (.nt (mkNT .nMultOps) id)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT, pnt]
    simp
  refine pegSound_linfix_nt ih hlook cmlG_lookup_Emult ?_ ?_ notPeg0_nEapp
    (by decide) (by decide)
  · intro gsym hg
    simp only [pegsymToSym, Set.mem_singleton_iff] at hg
    subst hg
    exact Or.inr rfl
  · intro gsep gsym h1 h2
    simp only [pegsymToSym, Set.mem_singleton_iff] at h1 h2
    subst h1
    subst h2
    exact Or.inl rfl

/-- Original `peg_sound` case `nEadd`. -/
private theorem pegSound_nEadd (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nEadd) i0) : PegSoundAt (mkNT .nEadd) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nEadd) =
      some (pegLinfix (mkNT .nEadd) (.nt (mkNT .nEmult) id) (.nt (mkNT .nAddOps) id)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT, pnt]
    simp
  refine pegSound_linfix_nt ih hlook cmlG_lookup_Eadd ?_ ?_ notPeg0_nEmult
    (by decide) (by decide)
  · intro gsym hg
    simp only [pegsymToSym, Set.mem_singleton_iff] at hg
    subst hg
    exact Or.inr rfl
  · intro gsep gsym h1 h2
    simp only [pegsymToSym, Set.mem_singleton_iff] at h1 h2
    subst h1
    subst h2
    exact Or.inl rfl

/-- Original `peg_sound` case `nErel`. -/
private theorem pegSound_nErel (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nErel) i0) : PegSoundAt (mkNT .nErel) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nErel) =
      some (pegLinfix (mkNT .nErel) (.nt (mkNT .nElistop) id) (.nt (mkNT .nRelOps) id)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT, pnt]
    simp
  refine pegSound_linfix_nt ih hlook cmlG_lookup_Erel ?_ ?_ notPeg0_nElistop
    (by decide) (by decide)
  · intro gsym hg
    simp only [pegsymToSym, Set.mem_singleton_iff] at hg
    subst hg
    exact Or.inr rfl
  · intro gsep gsym h1 h2
    simp only [pegsymToSym, Set.mem_singleton_iff] at h1 h2
    subst h1
    subst h2
    exact Or.inl rfl

/-- Original `peg_sound` case `nEcomp`. -/
private theorem pegSound_nEcomp (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nEcomp) i0) : PegSoundAt (mkNT .nEcomp) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nEcomp) =
      some (pegLinfix (mkNT .nEcomp) (.nt (mkNT .nErel) id) (.nt (mkNT .nCompOps) id)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT, pnt]
    simp
  refine pegSound_linfix_nt ih hlook cmlG_lookup_Ecomp ?_ ?_ notPeg0_nErel
    (by decide) (by decide)
  · intro gsym hg
    simp only [pegsymToSym, Set.mem_singleton_iff] at hg
    subst hg
    exact Or.inr rfl
  · intro gsep gsym h1 h2
    simp only [pegsymToSym, Set.mem_singleton_iff] at h1 h2
    subst h1
    subst h2
    exact Or.inl rfl

/-- Original `peg_sound` case `nEbefore`. -/
private theorem pegSound_nEbefore (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nEbefore) i0) : PegSoundAt (mkNT .nEbefore) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nEbefore) =
      some (pegLinfix (mkNT .nEbefore) (.nt (mkNT .nEcomp) id)
        (tokeq (.alphaT (ofString "before")))) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT, pnt, tokeq]
    simp
  refine pegSound_linfix_tok ih hlook cmlG_lookup_Ebefore ?_ ?_ notPeg0_nEcomp
    (by decide)
  · intro gsym hg
    simp only [pegsymToSym, Set.mem_singleton_iff] at hg
    subst hg
    exact Or.inr rfl
  · intro gsep gsym h1 h2
    simp only [pegsymToSym, Set.mem_singleton_iff] at h2
    subst h2
    simp [pegsymToSym, tokeq] at h1
    simp [h1]

/-- Original `peg_sound` case `nElogicAND`. -/
private theorem pegSound_nElogicAND (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nElogicAND) i0) : PegSoundAt (mkNT .nElogicAND) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nElogicAND) =
      some (pegLinfix (mkNT .nElogicAND) (.nt (mkNT .nEtyped) id) (tokeq .andalsoT)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT, pnt, tokeq]
    simp
  refine pegSound_linfix_tok ih hlook cmlG_lookup_ElogicAND ?_ ?_ notPeg0_nEtyped
    (by decide)
  · intro gsym hg
    simp only [pegsymToSym, Set.mem_singleton_iff] at hg
    subst hg
    exact Or.inr rfl
  · intro gsep gsym h1 h2
    simp only [pegsymToSym, Set.mem_singleton_iff] at h2
    subst h2
    simp [pegsymToSym, tokeq] at h1
    simp [h1]

/-- Original `peg_sound` case `nElogicOR`. -/
private theorem pegSound_nElogicOR (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nElogicOR) i0) : PegSoundAt (mkNT .nElogicOR) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nElogicOR) =
      some (pegLinfix (mkNT .nElogicOR) (.nt (mkNT .nElogicAND) id) (tokeq .orelseT)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT, pnt, tokeq]
    simp
  refine pegSound_linfix_tok ih hlook cmlG_lookup_ElogicOR ?_ ?_ notPeg0_nElogicAND
    (by decide)
  · intro gsym hg
    simp only [pegsymToSym, Set.mem_singleton_iff] at hg
    subst hg
    exact Or.inr rfl
  · intro gsep gsym h1 h2
    simp only [pegsymToSym, Set.mem_singleton_iff] at h2
    subst h2
    simp [pegsymToSym, tokeq] at h1
    simp [h1]

/-- Original `peg_sound` case `nTyVarList`. -/
private theorem pegSound_nTyVarList (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nTyVarList) i0) : PegSoundAt (mkNT .nTyVarList) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nTyVarList) =
      some (pegLinfix (mkNT .nTyVarList) (.nt (mkNT .nTyvarN) id) (tokeq .commaT)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT, pnt, tokeq]
    simp
  refine pegSound_linfix_tok ih hlook cmlG_lookup_TyVarList ?_ ?_ notPeg0_nTyvarN
    (by decide)
  · intro gsym hg
    simp only [pegsymToSym, Set.mem_singleton_iff] at hg
    subst hg
    exact Or.inl rfl
  · intro gsep gsym h1 h2
    simp only [pegsymToSym, Set.mem_singleton_iff] at h2
    subst h2
    simp [pegsymToSym, tokeq] at h1
    simp [h1]

/-- Original `peg_sound` case `nAndFDecls`. -/
private theorem pegSound_nAndFDecls (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nAndFDecls) i0) : PegSoundAt (mkNT .nAndFDecls) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nAndFDecls) =
      some (pegLinfix (mkNT .nAndFDecls) (.nt (mkNT .nFDecl) id) (tokeq .andT)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT, pnt, tokeq]
    simp
  refine pegSound_linfix_tok ih hlook cmlG_lookup_AndFDecls ?_ ?_ notPeg0_nFDecl
    (by decide)
  · intro gsym hg
    simp only [pegsymToSym, Set.mem_singleton_iff] at hg
    subst hg
    exact Or.inl rfl
  · intro gsep gsym h1 h2
    simp only [pegsymToSym, Set.mem_singleton_iff] at h2
    subst h2
    simp [pegsymToSym, tokeq] at h1
    simp [h1]

/-! ## `nV`, `nFQV` and `nTbaseList` -/

/-- A `pegfCml (tokSymP P) (bindNT n)` branch. -/
private theorem pegfTokSymPBranch {n : Nonterminal} {P : MlStr → Bool}
    {prods : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) → Prop}
    (hlookG : cmlG.rules.lookup (mkNT n) = some prods)
    (hbridge : ∀ s : MlStr, P s = true → prods [.tok (.symbolT s)])
    {i0 i : List (Token × Locs)} {pts : List PT} {eo : Option (Locs × List HolChar)}
    (h : PegEval cmlPEG (i0, pegfCml (tokSymP P) (bindNT n)) (.success i pts eo)) :
    ∃ pt : PT, pts = [pt] ∧ Flapjack.Misc.Grammar.treeHead pt = .nt (mkNT n) ∧
      Flapjack.Misc.Grammar.validLptree cmlG pt ∧
      i0.map (Prod.map .tok id) = Flapjack.Misc.Grammar.realFringe pt ++
        i.map (Prod.map .tok id) := by
  obtain ⟨r0, _, h0, hpts⟩ := pegfCml_success cmlPEG _ (bindNT n) i0 i pts eo h
  rw [tokSymP, peg_eval_tok_SOME] at h0
  obtain ⟨tk, l0, hP, hi0, hr0, -⟩ := h0
  obtain ⟨s, hs, hvalid⟩ := tokSymP_head.mp (decide_eq_true_eq.mp hP)
  subst hs
  subst hi0
  subst hr0
  subst hpts
  exact tokNode_finish hlookG (hbridge s hvalid) i

private theorem cmlG_lookup_V :
    cmlG.rules.lookup (mkNT .nV) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        (∃ s, s ∉ ({(ofString "before"), (ofString "div"), (ofString "mod"),
          (ofString "o")} : Set MlStr) ∧ s ≠ ofString "" ∧
          isUpperChar (strsub s 0) = false ∧ rhs = [.tok (.alphaT s)]) ∨
        (∃ s, Grammar.validPrefixSym (MlString.explode s) = true ∧
          rhs = [.tok (.symbolT s)])) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- The `pegV` alphabetic branch's guard. -/
private theorem pegV_head {t : Token} :
    (decide (((destAlphaT t).bind (fun s =>
        if s ∉ ({(ofString "before"), (ofString "div"), (ofString "mod"),
          (ofString "o")} : Set MlStr) ∧ s ≠ ofString "" ∧
          !isUpperChar (strsub s 0) then some () else none)) = some ()) = true) ↔
      ∃ s, t = Token.alphaT s ∧
        s ∉ ({(ofString "before"), (ofString "div"), (ofString "mod"),
          (ofString "o")} : Set MlStr) ∧ s ≠ ofString "" ∧
        isUpperChar (strsub s 0) = false := by
  rw [decide_eq_true_eq]
  cases t
  all_goals simp [destAlphaT, and_assoc]

/-- Original `peg_sound` case `nV`. -/
private theorem pegSound_nV (i0 : List (Token × Locs))
    (_ih : PegSoundBelow (mkNT .nV) i0) : PegSoundAt (mkNT .nV) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nV) = some (pegV (ε := List HolChar)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨a, ha, eo1, h1⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i pts eo hrule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact tokBranch cmlG_lookup_V (fun tk hP => by
      obtain ⟨s, hs, hmem, hne, hupper⟩ := pegV_head.mp hP
      subst hs
      exact Or.inl ⟨s, hmem, hne, hupper, rfl⟩) h1
  · exact pegfTokSymPBranch cmlG_lookup_V (fun s hs => Or.inr ⟨s, hs, rfl⟩) h1

private theorem cmlG_lookup_FQV :
    cmlG.rules.lookup (mkNT .nFQV) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nV)] ∨
          (∃ str s, s ≠ ofString "" ∧
            (isAlphaChar (strsub s 0) = false ∨ isUpperChar (strsub s 0) = false) ∧
            rhs = [.tok (.longidT str s)])) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- The `pegLongV` guard. -/
private theorem pegLongV_head {t : Token} :
    (decide (((destLongidT t).bind (fun p =>
        if p.2 ≠ ofString "" ∧
          (!isAlphaChar (strsub p.2 0) || !isUpperChar (strsub p.2 0)) then some ()
        else none)) = some ()) = true) ↔
      ∃ str s, t = Token.longidT str s ∧ s ≠ ofString "" ∧
        (isAlphaChar (strsub s 0) = false ∨ isUpperChar (strsub s 0) = false) := by
  rw [decide_eq_true_eq]
  cases t with
  | longidT str s =>
    simp only [destLongidT, Option.bind_some]
    by_cases hne : s ≠ ofString ""
    · by_cases hA : isAlphaChar (strsub s 0) = true
      · by_cases hB : isUpperChar (strsub s 0) = true
        · simp [hne, hA, hB]
        · simp [hne, hA, hB]
      · by_cases hB : isUpperChar (strsub s 0) = true
        · simp [hne, hA, hB]
        · simp [hne, hA, hB]
    · simp [hne]
  | _ => simp [destLongidT]

/-- Original `peg_sound` case `nFQV`. -/
private theorem pegSound_nFQV (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nFQV) i0) : PegSoundAt (mkNT .nFQV) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nFQV) =
      some (choicelCml [pegfCml (pnt .nV) (bindNT .nFQV), pegLongV (ε := List HolChar)]) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨a, ha, eo1, h1⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i pts eo hrule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · obtain ⟨r0, _, h0, hpts⟩ := pegfCml_success cmlPEG _ (bindNT .nFQV) i0 i pts eo1 h1
    obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h0
    subst hr1
    subst hpts
    refine mkNd_sound cmlG_lookup_FQV ?_ ?_ ?_
    · have hmap : [pt1].map Flapjack.Misc.Grammar.treeHead = [.nt (mkNT .nV)] := by
        simp only [List.map_cons, List.map_nil, hhead1]
      rw [hmap]
      exact Or.inl rfl
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu
      exact hvalid1
    · simp_all
  · exact tokBranch cmlG_lookup_FQV (fun tk hP => by
      obtain ⟨str, s, hs, hne, hg⟩ := pegLongV_head.mp hP
      subst hs
      exact Or.inr ⟨str, s, hne, hg, rfl⟩) h1

private theorem cmlG_lookup_TbaseList :
    cmlG.rules.lookup (mkNT .nTbaseList) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [] ∨ rhs = [.nt (mkNT .nPTbase), .nt (mkNT .nTbaseList)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `peg_sound` case `nTbaseList`. -/
private theorem pegSound_nTbaseList (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nTbaseList) i0) : PegSoundAt (mkNT .nTbaseList) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nTbaseList) =
      some (pegfCml (tryCml (seqlCml [pnt .nPTbase, pnt .nTbaseList] id))
        (bindNT .nTbaseList)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨r0, eo0, h0, hpts⟩ := pegfCml_success cmlPEG _ (bindNT .nTbaseList) i0 i pts eo hrule
  simp only [tryCml] at h0
  obtain ⟨a, ha, eo1, h1⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i r0 eo0 h0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · obtain ⟨i1, r1, t1, eo2, h2, h3, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ id i r0 eo1).mp h1
    obtain ⟨i2, r2, t2, eo3, h4, h5, hpts3⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo1).mp h3
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h5
    obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h2
    have hshort : i1.length < i0.length :=
      not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nPTbase) id) i0 i1 r1 eo2
        notPeg0_nPTbase h2
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort h4
    subst hr1
    subst hr2
    subst hi2
    subst ht2
    simp only [id_eq] at hpts3
    subst hpts3
    subst hpts2
    subst hpts
    simp only [id_eq, bindNT, bindNT0, List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_TbaseList ?_ ?_ ?_
    · have hmap : [pt1, pt2].map Flapjack.Misc.Grammar.treeHead =
          [.nt (mkNT .nPTbase), .nt (mkNT .nTbaseList)] := by
        simp only [List.map_cons, List.map_nil, hhead1, hhead2]
      rw [hmap]
      exact Or.inr rfl
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hvalid1
      · exact hvalid2
    · simp_all
  · obtain ⟨hi, hr⟩ := emptyResult h1
    subst hi
    subst hr
    subst hpts
    simp only [bindNT, bindNT0]
    refine mkNd_sound cmlG_lookup_TbaseList ?_ ?_ ?_
    · exact Or.inl rfl
    · intro u hu
      simp at hu
    · simp

/-! ## Nested `pegLinfix` rules -/

private theorem cmlG_lookup_TypeDec :
    cmlG.rules.lookup (mkNT .nTypeDec) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.tok .datatypeT, .nt (mkNT .nDtypeDecls)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_DtypeDecls :
    cmlG.rules.lookup (mkNT .nDtypeDecls) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nDtypeDecl)] ∨
          rhs = [.nt (mkNT .nDtypeDecls), .tok .andT, .nt (mkNT .nDtypeDecl)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_DtypeDecl :
    cmlG.rules.lookup (mkNT .nDtypeDecl) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nTypeName), .tok .equalsT, .nt (mkNT .nDtypeCons)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_DtypeCons :
    cmlG.rules.lookup (mkNT .nDtypeCons) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nDconstructor)] ∨
          rhs = [.nt (mkNT .nDtypeCons), .tok .barT, .nt (mkNT .nDconstructor)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- A `pegLinfix` nested inside a longer rule: both of its induction hypotheses
    come from the enclosing case's strictly shorter input, so no rank comparison
    against the linfix's own (unranked) nonterminal is needed. -/
private theorem pegLinfixResult_tok_short {nCase nU nS : Nonterminal} {t : Token}
    {i0 i1 i : List (Token × Locs)} {pts : List PT} {eo : Option (Locs × List HolChar)}
    (ih : PegSoundBelow (mkNT nCase) i0) (hlt : i1.length < i0.length)
    {prods : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) → Prop}
    (hlookG : cmlG.rules.lookup (mkNT nU) = some prods)
    (hprod1 : ∀ gsym, gsym ∈ pegsymToSym (.nt (mkNT nS) id : PSym) → prods [gsym])
    (hprod3 : ∀ gsep gsym, gsep ∈ pegsymToSym (tokeq t : PSym) →
      gsym ∈ pegsymToSym (.nt (mkNT nS) id : PSym) → prods [.nt (mkNT nU), gsep, gsym])
    (hnotpeg0 : ¬ Peg0 cmlPEG (.nt (mkNT nS) id))
    (h : PegEval cmlPEG (i1, pegLinfix (mkNT nU) (.nt (mkNT nS) id) (tokeq t))
      (.success i pts eo)) :
    ∃ pt : PT, pts = [pt] ∧ Flapjack.Misc.Grammar.treeHead pt = .nt (mkNT nU) ∧
      Flapjack.Misc.Grammar.validLptree cmlG pt ∧
      i1.map (Prod.map .tok id) = Flapjack.Misc.Grammar.realFringe pt ++
        i.map (Prod.map .tok id) := by
  exact pegLinfix_correct_lemma (mkNT nU) _ _ i1 i pts eo h
    (fun i0' i' pts' s eo' hs hlt' h' => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl
      · exact pegSoundAt_pnt_short ih (Nat.lt_trans hlt' hlt) h'
      · exact pegSoundAt_tokeq h')
    (fun i' pts' s eo' hs h' => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl
      · exact pegSoundAt_pnt_short ih hlt h'
      · exact pegSoundAt_tokeq h')
    hnotpeg0 ⟨prods, hlookG⟩
    (fun gsym hg => ⟨prods, hlookG, hprod1 gsym hg⟩)
    (fun gsep gsym h1 h2 => ⟨prods, hlookG, hprod3 gsep gsym h1 h2⟩)

/-- Original `peg_sound` case `nTypeDec`. -/
private theorem pegSound_nTypeDec (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nTypeDec) i0) : PegSoundAt (mkNT .nTypeDec) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nTypeDec) = some (pegTypeDec (ε := List HolChar)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨i1, r1, r2, eo1, h1, h2, hpts1⟩ :=
    (peg_eval_seq_SOME cmlPEG i0 _ _ _ i pts eo).mp hrule
  obtain ⟨l0, hi0, hr1⟩ := tokeqResult h1
  have hlt : i1.length < i0.length := by
    rw [hi0]
    simp
  subst hi0
  subst hr1
  obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ :=
    pegLinfixResult_tok_short ih hlt cmlG_lookup_DtypeDecls
      (fun gsym hg => by
        simp only [pegsymToSym, Set.mem_singleton_iff] at hg
        subst hg
        exact Or.inl rfl)
      (fun gsep gsym hg1 hg2 => by
        simp only [pegsymToSym, Set.mem_singleton_iff] at hg2
        subst hg2
        simp [pegsymToSym, tokeq] at hg1
        subst hg1
        exact Or.inr rfl)
      notPeg0_nDtypeDecl h2
  subst hr2
  subst hpts1
  simp only [bindNT, bindNT0, List.singleton_append]
  refine mkNd_sound cmlG_lookup_TypeDec ?_ ?_ ?_
  · have hmap : [.leaf (.tok .datatypeT, l0), pt2].map
        Flapjack.Misc.Grammar.treeHead =
        [.tok .datatypeT, .nt (mkNT .nDtypeDecls)] := by
      simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2]
    rw [hmap]
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
        Flapjack.Misc.Grammar.validPtree]
    · exact hvalid2
  · simp_all [Flapjack.Misc.Grammar.realFringe]

/-- Original `peg_sound` case `nDtypeDecl`. -/
private theorem pegSound_nDtypeDecl (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nDtypeDecl) i0) : PegSoundAt (mkNT .nDtypeDecl) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nDtypeDecl) =
      some (seqlCml [pnt .nTypeName, tokeq .equalsT,
        pegLinfix (mkNT .nDtypeCons) (pnt .nDconstructor) (tokeq .barT)]
        (bindNT .nDtypeDecl)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo).mp hrule
  obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h1
  have hshort1 : i1.length < i0.length :=
    not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nTypeName) id) i0 i1 r1 eo1
      notPeg0_nTypeName h1
  obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo).mp h2
  obtain ⟨l2, hi2, hr2⟩ := tokeqResult h3
  subst hi2
  subst hr2
  have hshort2 : i2.length < i0.length := by
    simp at hshort1 ⊢
    omega
  obtain ⟨i3, r3, t3, eo3, h5, h6, hpts3⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo).mp h4
  obtain ⟨hi3, ht3⟩ := seqlCml_nil_id h6
  obtain ⟨pt3, hr3, hhead3, hvalid3, hfringe3⟩ :=
    pegLinfixResult_tok_short ih hshort2 cmlG_lookup_DtypeCons
      (fun gsym hg => by
        simp only [pegsymToSym, Set.mem_singleton_iff] at hg
        subst hg
        exact Or.inl rfl)
      (fun gsep gsym hg1 hg2 => by
        simp only [pegsymToSym, Set.mem_singleton_iff] at hg2
        subst hg2
        simp [pegsymToSym, tokeq] at hg1
        subst hg1
        exact Or.inr rfl)
      notPeg0_nDconstructor h5
  subst hr1
  subst hr3
  subst hi3
  subst ht3
  simp only [id_eq] at hpts2 hpts3
  subst hpts3
  subst hpts2
  subst hpts1
  simp only [bindNT, bindNT0, List.append_nil, List.singleton_append]
  refine mkNd_sound cmlG_lookup_DtypeDecl ?_ ?_ ?_
  · have hmap : [pt1, .leaf (.tok .equalsT, l2), pt3].map
        Flapjack.Misc.Grammar.treeHead =
        [.nt (mkNT .nTypeName), .tok .equalsT, .nt (mkNT .nDtypeCons)] := by
      simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead1, hhead3]
    rw [hmap]
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact hvalid1
    · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
        Flapjack.Misc.Grammar.validPtree]
    · exact hvalid3
  · simp_all [Flapjack.Misc.Grammar.realFringe]

private theorem cmlG_lookup_Elistop :
    cmlG.rules.lookup (mkNT .nElistop) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nEadd), .nt (mkNT .nListOps), .nt (mkNT .nElistop)] ∨
          rhs = [.nt (mkNT .nEadd)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `peg_sound` case `nElistop`. -/
private theorem pegSound_nElistop (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nElistop) i0) : PegSoundAt (mkNT .nElistop) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nElistop) =
      some (seqlCml [pnt .nEadd,
        tryCml (seqlCml [pnt .nListOps, pnt .nElistop] id)] (bindNT .nElistop)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo).mp hrule
  obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h1
  have hshort1 : i1.length < i0.length :=
    not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nEadd) id) i0 i1 r1 eo1 notPeg0_nEadd h1
  obtain ⟨i2, r2, t2, eo2, h3, h4, hpts2⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo).mp h2
  obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h4
  subst hr1
  subst hi2
  subst ht2
  simp only [id_eq] at hpts2
  subst hpts2
  subst hpts1
  simp only [tryCml] at h3
  obtain ⟨a, ha, eo3, h5⟩ := pegEval_choicelCml_success_result cmlPEG _ i1 i r2 eo2 h3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · obtain ⟨i3, r3, t3, eo4, h6, h7, hpts3⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i r2 eo3).mp h5
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort1 h6
    have hshort2 : i3.length < i0.length :=
      Nat.lt_trans (not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nListOps) id) i1 i3 r3 eo4
        notPeg0_nListOps h6) hshort1
    obtain ⟨i4, r4, t4, eo5, h8, h9, hpts4⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i3 _ _ id i t3 eo3).mp h7
    obtain ⟨hi4, ht4⟩ := seqlCml_nil_id h9
    obtain ⟨pt3, hr3, hhead3, hvalid3, hfringe3⟩ := subNtShort ih hshort2 h8
    subst hr2
    subst hr3
    subst hi4
    subst ht4
    simp only [id_eq] at hpts4 hpts3
    subst hpts4
    subst hpts3
    simp only [bindNT, bindNT0, List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_Elistop ?_ ?_ ?_
    · have hmap : [pt1, pt2, pt3].map Flapjack.Misc.Grammar.treeHead =
          [.nt (mkNT .nEadd), .nt (mkNT .nListOps), .nt (mkNT .nElistop)] := by
        simp only [List.map_cons, List.map_nil, hhead1, hhead2, hhead3]
      rw [hmap]
      exact Or.inl rfl
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · exact hvalid1
      · exact hvalid2
      · exact hvalid3
    · simp_all
  · obtain ⟨hi, hr⟩ := emptyResult h5
    subst hi
    subst hr
    simp only [bindNT, bindNT0, List.append_nil]
    refine mkNd_sound cmlG_lookup_Elistop ?_ ?_ ?_
    · have hmap : [pt1].map Flapjack.Misc.Grammar.treeHead = [.nt (mkNT .nEadd)] := by
        simp only [List.map_cons, List.map_nil, hhead1]
      rw [hmap]
      exact Or.inr rfl
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu
      exact hvalid1
    · simp_all

private theorem cmlG_lookup_TypeName :
    cmlG.rules.lookup (mkNT .nTypeName) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nUQTyOp)] ∨
          rhs = [.tok .lparT, .nt (mkNT .nTyVarList), .tok .rparT,
            .nt (mkNT .nUQTyOp)] ∨
          (∃ m, rhs = [.tok (.tyvarT m), .nt (mkNT .nUQTyOp)])) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `peg_sound` case `nTypeName`. -/
private theorem pegSound_nTypeName (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nTypeName) i0) : PegSoundAt (mkNT .nTypeName) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nTypeName) =
      some (choicelCml [
        pegfCml (pnt .nUQTyOp) (bindNT .nTypeName),
        seqlCml [tokeq .lparT, pnt .nTyVarList, tokeq .rparT, pnt .nUQTyOp]
          (bindNT .nTypeName),
        seqlCml [.tok isTyvarT mktokLf, pnt .nUQTyOp] (bindNT .nTypeName)]) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨a, ha, eo1, h1⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i pts eo hrule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · obtain ⟨r0, _, h0, hpts⟩ := pegfCml_success cmlPEG _ (bindNT .nTypeName) i0 i pts eo1 h1
    obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h0
    subst hr1
    subst hpts
    simp only [bindNT, bindNT0]
    refine mkNd_sound cmlG_lookup_TypeName ?_ ?_ ?_
    · have hmap : [pt1].map Flapjack.Misc.Grammar.treeHead = [.nt (mkNT .nUQTyOp)] := by
        simp only [List.map_cons, List.map_nil, hhead1]
      rw [hmap]
      exact Or.inl rfl
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu
      exact hvalid1
    · simp_all
  · obtain ⟨i1, r1, t1, eo2, h2, h3, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo1).mp h1
    obtain ⟨l1, hi1, hr1⟩ := tokeqResult h2
    have hlt1 : i1.length < i0.length := by
      rw [hi1]
      simp
    subst hi1
    subst hr1
    obtain ⟨i2, r2, t2, eo3, h4, h5, hpts3⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo1).mp h3
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hlt1 h4
    subst hr2
    obtain ⟨i3, r3, t3, eo4, h6, h7, hpts4⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo1).mp h5
    obtain ⟨l2, hi2, hr3⟩ := tokeqResult h6
    have hle : i2.length ≤ i1.length :=
      length_no_greater cmlPEG i1 (.nt (mkNT .nTyVarList) id) i2 [pt2] eo3 h4
    have h3lt : i3.length < i2.length := by
      rw [hi2]
      simp
    have hlt2 : i3.length < ((.lparT, l1) :: i1).length := by
      simp only [List.length_cons]
      omega
    subst hi2
    subst hr3
    obtain ⟨i4, r4, t4, eo5, h8, h9, hpts5⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i3 _ _ id i t3 eo1).mp h7
    obtain ⟨hi4, ht4⟩ := seqlCml_nil_id h9
    obtain ⟨pt4, hr4, hhead4, hvalid4, hfringe4⟩ := subNtShort ih hlt2 h8
    subst hr4
    subst hi4
    subst ht4
    simp only [id_eq] at hpts2 hpts3 hpts4 hpts5
    subst hpts5
    subst hpts4
    subst hpts3
    subst hpts2
    simp only [bindNT, bindNT0, List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_TypeName ?_ ?_ ?_
    · have hmap : [.leaf (.tok .lparT, l1), pt2, .leaf (.tok .rparT, l2), pt4].map
          Flapjack.Misc.Grammar.treeHead =
          [.tok .lparT, .nt (mkNT .nTyVarList), .tok .rparT, .nt (mkNT .nUQTyOp)] := by
        simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2, hhead4]
      rw [hmap]
      exact Or.inr (Or.inl rfl)
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid4
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨i1, r1, t1, eo2, h2, h3, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo1).mp h1
    rw [peg_eval_tok_SOME] at h2
    obtain ⟨tk, l0, hP, hi1, hr1, -⟩ := h2
    obtain ⟨m, hm⟩ := isTyvarT_eq hP
    subst hm
    have hlt1 : i1.length < i0.length := by
      rw [hi1]
      simp
    subst hi1
    subst hr1
    obtain ⟨i2, r2, t2, eo3, h4, h5, hpts3⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo1).mp h3
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h5
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hlt1 h4
    subst hr2
    subst hi2
    subst ht2
    simp only [id_eq] at hpts3
    subst hpts3
    subst hpts2
    simp only [bindNT, bindNT0, List.append_nil, List.singleton_append, mktokLf]
    refine mkNd_sound cmlG_lookup_TypeName ?_ ?_ ?_
    · have hmap : [.leaf (.tok (.tyvarT m), l0), pt2].map
          Flapjack.Misc.Grammar.treeHead =
          [.tok (.tyvarT m), .nt (mkNT .nUQTyOp)] := by
        simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2]
      rw [hmap]
      exact Or.inr (Or.inr ⟨m, rfl⟩)
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
    · simp_all [Flapjack.Misc.Grammar.realFringe]

private theorem cmlG_lookup_Pas :
    cmlG.rules.lookup (mkNT .nPas) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nV), .tok .asT, .nt (mkNT .nPcons)] ∨
          rhs = [.nt (mkNT .nPcons)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `peg_sound` case `nPas`. -/
private theorem pegSound_nPas (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nPas) i0) : PegSoundAt (mkNT .nPas) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nPas) =
      some (seqlCml [tryCml (seqlCml [pnt .nV, tokeq .asT] id), pnt .nPcons]
        (bindNT .nPas)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨i1, r1, t1, eo1, h1, h2, hpts1⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo).mp hrule
  simp only [tryCml] at h1
  obtain ⟨a, ha, eo2, h3⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i1 r1 eo1 h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · obtain ⟨i2, r2, t2, eo3, h4, h5, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ id i1 r1 eo2).mp h3
    obtain ⟨pt1, hr2, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h4
    have hshort : i2.length < i0.length :=
      not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nV) id) i0 i2 r2 eo3 notPeg0_nV h4
    subst hr2
    obtain ⟨i3, r3, t3, eo4, h6, h7, hpts3⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i1 t2 eo2).mp h5
    obtain ⟨hi3, ht3⟩ := seqlCml_nil_id h7
    obtain ⟨l3, hi2, hr3⟩ := tokeqResult h6
    subst hi3
    subst hi2
    subst hr3
    subst ht3
    have h2lt : i1.length < i0.length := by
      simp at hshort
      omega
    obtain ⟨i4, r4, t4, eo5, h8, h9, hpts4⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo).mp h2
    obtain ⟨hi4, ht4⟩ := seqlCml_nil_id h9
    obtain ⟨pt2, hr4, hhead2, hvalid2, hfringe2⟩ := subNtShort ih h2lt h8
    subst hr4
    subst hi4
    subst ht4
    simp only [id_eq] at hpts2 hpts3 hpts4
    subst hpts4
    subst hpts3
    subst hpts2
    subst hpts1
    simp only [bindNT, bindNT0, List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_Pas ?_ ?_ ?_
    · simp only [List.map_append, List.map_cons, List.map_nil, treeHead_leaf, hhead1,
        hhead2]
      exact Or.inl rfl
    · intro u hu
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with (rfl | rfl) | rfl
      · exact hvalid1
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨hi, hr⟩ := emptyResult h3
    subst hi
    subst hr
    obtain ⟨i4, r4, t4, eo5, h8, h9, hpts4⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo).mp h2
    obtain ⟨hi4, ht4⟩ := seqlCml_nil_id h9
    obtain ⟨pt2, hr4, hhead2, hvalid2, hfringe2⟩ :=
      subNtRank (n := .nPas) (n' := .nPcons) ih (by decide) h8
    subst hr4
    subst hi4
    subst ht4
    simp only [id_eq] at hpts4
    subst hpts4
    subst hpts1
    simp only [bindNT, bindNT0, List.append_nil, List.nil_append]
    refine mkNd_sound cmlG_lookup_Pas ?_ ?_ ?_
    · have hmap : [pt2].map Flapjack.Misc.Grammar.treeHead = [.nt (mkNT .nPcons)] := by
        simp only [List.map_cons, List.map_nil, hhead2]
      rw [hmap]
      exact Or.inr rfl
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu
      exact hvalid2
    · simp_all

private theorem cmlG_lookup_PTbase :
    cmlG.rules.lookup (mkNT .nPTbase) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        (∃ m, rhs = [.tok (.tyvarT m)]) ∨ rhs = [.nt (mkNT .nTyOp)] ∨
          rhs = [.tok .lparT, .nt (mkNT .nType), .tok .rparT]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `peg_sound` case `nPTbase`. -/
private theorem pegSound_nPTbase (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nPTbase) i0) : PegSoundAt (mkNT .nPTbase) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nPTbase) =
      some (choicelCml [
        seqlCml [tokeq .lparT, pnt .nType, tokeq .rparT] (bindNT .nPTbase),
        .tok isTyvarT (fun t => bindNT .nPTbase (mktokLf t)),
        pegfCml (pnt .nTyOp) (bindNT .nPTbase)]) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨a, ha, eo1, h1⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i pts eo hrule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · obtain ⟨i1, r1, t1, eo2, h2, h3, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo1).mp h1
    obtain ⟨l1, hi1, hr1⟩ := tokeqResult h2
    have hlt1 : i1.length < i0.length := by
      rw [hi1]
      simp
    subst hi1
    subst hr1
    obtain ⟨i2, r2, t2, eo3, h4, h5, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo1).mp h3
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hlt1 h4
    subst hr2
    obtain ⟨i3, r3, t3, eo4, h6, h7, hpts3⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo1).mp h5
    obtain ⟨l2, hi2, hr3⟩ := tokeqResult h6
    subst hi2
    subst hr3
    obtain ⟨hi3, ht3⟩ := seqlCml_nil_id h7
    subst hi3
    subst ht3
    simp only [id_eq] at hpts2 hpts3
    subst hpts3
    subst hpts2
    subst hpts1
    simp only [bindNT, bindNT0, List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_PTbase ?_ ?_ ?_
    · have hmap : [.leaf (.tok .lparT, l1), pt2, .leaf (.tok .rparT, l2)].map
          Flapjack.Misc.Grammar.treeHead =
          [.tok .lparT, .nt (mkNT .nType), .tok .rparT] := by
        simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2]
      rw [hmap]
      exact Or.inr (Or.inr rfl)
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · rw [peg_eval_tok_SOME] at h1
    obtain ⟨tk, l0, hP, hi0, hr0, -⟩ := h1
    obtain ⟨m, hm⟩ := isTyvarT_eq hP
    subst hm
    subst hi0
    subst hr0
    exact tokNode_finish cmlG_lookup_PTbase (Or.inl ⟨m, rfl⟩) i
  · obtain ⟨r0, _, h0, hpts⟩ := pegfCml_success cmlPEG _ (bindNT .nPTbase) i0 i pts eo1 h1
    obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h0
    subst hr1
    subst hpts
    simp only [bindNT, bindNT0]
    refine mkNd_sound cmlG_lookup_PTbase ?_ ?_ ?_
    · have hmap : [pt1].map Flapjack.Misc.Grammar.treeHead = [.nt (mkNT .nTyOp)] := by
        simp only [List.map_cons, List.map_nil, hhead1]
      rw [hmap]
      exact Or.inr (Or.inl rfl)
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu
      exact hvalid1
    · simp_all

private theorem cmlG_lookup_Tbase :
    cmlG.rules.lookup (mkNT .nTbase) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        (∃ m, rhs = [.tok (.tyvarT m)]) ∨ rhs = [.nt (mkNT .nTyOp)] ∨
          rhs = [.tok .lparT, .nt (mkNT .nTypeList2), .tok .rparT,
            .nt (mkNT .nTyOp)] ∨
          rhs = [.tok .lparT, .nt (mkNT .nType), .tok .rparT]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `peg_sound` case `nTbase`. -/
private theorem pegSound_nTbase (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nTbase) i0) : PegSoundAt (mkNT .nTbase) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nTbase) =
      some (choicelCml [
        seqlCml [tokeq .lparT, pnt .nType, tokeq .rparT] (bindNT .nTbase),
        seqlCml [tokeq .lparT, pnt .nTypeList2, tokeq .rparT, pnt .nTyOp]
          (bindNT .nTbase),
        .tok isTyvarT (fun t => bindNT .nTbase (mktokLf t)),
        pegfCml (pnt .nTyOp) (bindNT .nTbase)]) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨a, ha, eo1, h1⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i pts eo hrule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · obtain ⟨i1, r1, t1, eo2, h2, h3, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo1).mp h1
    obtain ⟨l1, hi1, hr1⟩ := tokeqResult h2
    have hlt1 : i1.length < i0.length := by
      rw [hi1]
      simp
    subst hi1
    subst hr1
    obtain ⟨i2, r2, t2, eo3, h4, h5, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo1).mp h3
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hlt1 h4
    subst hr2
    obtain ⟨i3, r3, t3, eo4, h6, h7, hpts3⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo1).mp h5
    obtain ⟨l2, hi2, hr3⟩ := tokeqResult h6
    subst hi2
    subst hr3
    obtain ⟨hi3, ht3⟩ := seqlCml_nil_id h7
    subst hi3
    subst ht3
    simp only [id_eq] at hpts2 hpts3
    subst hpts3
    subst hpts2
    subst hpts1
    simp only [bindNT, bindNT0, List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_Tbase ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2]
      simp
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨i1, r1, t1, eo2, h2, h3, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo1).mp h1
    obtain ⟨l1, hi1, hr1⟩ := tokeqResult h2
    have hlt1 : i1.length < i0.length := by
      rw [hi1]
      simp
    subst hi1
    subst hr1
    obtain ⟨i2, r2, t2, eo3, h4, h5, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo1).mp h3
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hlt1 h4
    have hle : i2.length ≤ i1.length :=
      length_no_greater cmlPEG i1 (.nt (mkNT .nTypeList2) id) i2 r2 eo3 h4
    subst hr2
    obtain ⟨i3, r3, t3, eo4, h6, h7, hpts3⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo1).mp h5
    obtain ⟨l2, hi2, hr3⟩ := tokeqResult h6
    have h3lt : i3.length < i2.length := by
      rw [hi2]
      simp
    have hlt3 : i3.length < ((.lparT, l1) :: i1).length := by
      simp only [List.length_cons]
      omega
    subst hi2
    subst hr3
    obtain ⟨i4, r4, t4, eo5, h8, h9, hpts4⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i3 _ _ id i t3 eo1).mp h7
    obtain ⟨hi4, ht4⟩ := seqlCml_nil_id h9
    obtain ⟨pt4, hr4, hhead4, hvalid4, hfringe4⟩ := subNtShort ih hlt3 h8
    subst hr4
    subst hi4
    subst ht4
    simp only [id_eq] at hpts2 hpts3 hpts4
    subst hpts4
    subst hpts3
    subst hpts2
    subst hpts1
    simp only [bindNT, bindNT0, List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_Tbase ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2, hhead4]
      simp
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid4
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · rw [peg_eval_tok_SOME] at h1
    obtain ⟨tk, l0, hP, hi0, hr0, -⟩ := h1
    obtain ⟨m, hm⟩ := isTyvarT_eq hP
    subst hm
    subst hi0
    subst hr0
    exact tokNode_finish cmlG_lookup_Tbase (Or.inl ⟨m, rfl⟩) i
  · obtain ⟨r0, _, h0, hpts⟩ := pegfCml_success cmlPEG _ (bindNT .nTbase) i0 i pts eo1 h1
    obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h0
    subst hr1
    subst hpts
    simp only [bindNT, bindNT0]
    refine mkNd_sound cmlG_lookup_Tbase ?_ ?_ ?_
    · have hmap : [pt1].map Flapjack.Misc.Grammar.treeHead = [.nt (mkNT .nTyOp)] := by
        simp only [List.map_cons, List.map_nil, hhead1]
      rw [hmap]
      exact Or.inr (Or.inl rfl)
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu
      exact hvalid1
    · simp_all

private theorem cmlG_lookup_E :
    cmlG.rules.lookup (mkNT .nE) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.tok .ifT, .nt (mkNT .nE), .tok .thenT, .nt (mkNT .nE), .tok .elseT,
          .nt (mkNT .nE)] ∨
          rhs = [.tok .caseT, .nt (mkNT .nE), .tok .ofT, .nt (mkNT .nPEs)] ∨
          rhs = [.tok .fnT, .nt (mkNT .nPattern), .tok .darrowT, .nt (mkNT .nE)] ∨
          rhs = [.tok .raiseT, .nt (mkNT .nE)] ∨
          rhs = [.nt (mkNT .nEhandle)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `peg_sound` case `nE`. -/
private theorem pegSound_nE (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nE) i0) : PegSoundAt (mkNT .nE) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nE) =
      some (choicelCml [
        seqlCml [tokeq .raiseT, pnt .nE] (bindNT .nE),
        pegfCml (pnt .nEhandle) (bindNT .nE),
        seqlCml [tokeq .ifT, pnt .nE, tokeq .thenT, pnt .nE, tokeq .elseT, pnt .nE]
          (bindNT .nE),
        seqlCml [tokeq .fnT, pnt .nPattern, tokeq .darrowT, pnt .nE] (bindNT .nE),
        seqlCml [tokeq .caseT, pnt .nE, tokeq .ofT, pnt .nPEs] (bindNT .nE)]) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨a, ha, eo1, h1⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i pts eo hrule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨i1, r1, t1, eo2, h2, h3, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo1).mp h1
    obtain ⟨l1, hi1, hr1⟩ := tokeqResult h2
    have hlt1 : i1.length < i0.length := by
      rw [hi1]
      simp
    subst hi1
    subst hr1
    obtain ⟨i2, r2, t2, eo3, h4, h5, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo1).mp h3
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h5
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hlt1 h4
    subst hr2
    subst hi2
    subst ht2
    simp only [id_eq] at hpts2
    subst hpts2
    subst hpts1
    simp only [bindNT, bindNT0, List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_E ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2]
      simp
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨r0, _, h0, hpts⟩ := pegfCml_success cmlPEG _ (bindNT .nE) i0 i pts eo1 h1
    obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h0
    subst hr1
    subst hpts
    simp only [bindNT, bindNT0]
    refine mkNd_sound cmlG_lookup_E ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, hhead1]
      simp
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu
      exact hvalid1
    · simp_all
  · obtain ⟨i1, r1, t1, eo2, h2, h3, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo1).mp h1
    obtain ⟨l1, hi1, hr1⟩ := tokeqResult h2
    have hlt1 : i1.length < i0.length := by
      rw [hi1]
      simp
    subst hi1
    subst hr1
    obtain ⟨i2, r2, t2, eo3, h4, h5, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo1).mp h3
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hlt1 h4
    have hle1 : i2.length ≤ i1.length :=
      length_no_greater cmlPEG i1 (.nt (mkNT .nE) id) i2 r2 eo3 h4
    subst hr2
    obtain ⟨i3, r3, t3, eo4, h6, h7, hpts3⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo1).mp h5
    obtain ⟨l2, hi2, hr3⟩ := tokeqResult h6
    have h3lt : i3.length < i2.length := by
      rw [hi2]
      simp
    have hlt2 : i3.length < ((.ifT, l1) :: i1).length := by
      simp only [List.length_cons]
      omega
    subst hi2
    subst hr3
    obtain ⟨i4, r4, t4, eo5, h8, h9, hpts4⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i3 _ _ id i t3 eo1).mp h7
    obtain ⟨pt4, hr4, hhead4, hvalid4, hfringe4⟩ := subNtShort ih hlt2 h8
    have hle2 : i4.length ≤ i3.length :=
      length_no_greater cmlPEG i3 (.nt (mkNT .nE) id) i4 r4 eo5 h8
    subst hr4
    obtain ⟨i5, r5, t5, eo6, h10, h11, hpts5⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i4 _ _ id i t4 eo1).mp h9
    obtain ⟨l3, hi3, hr5⟩ := tokeqResult h10
    have h5lt : i5.length < i4.length := by
      rw [hi3]
      simp
    have hlt3 : i5.length < ((.ifT, l1) :: i1).length := by
      simp only [List.length_cons]
      omega
    subst hi3
    subst hr5
    obtain ⟨i6, r6, t6, eo7, h12, h13, hpts6⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i5 _ _ id i t5 eo1).mp h11
    obtain ⟨hi4, ht4⟩ := seqlCml_nil_id h13
    obtain ⟨pt6, hr6, hhead6, hvalid6, hfringe6⟩ := subNtShort ih hlt3 h12
    subst hr6
    subst hi4
    subst ht4
    simp only [id_eq] at hpts2 hpts3 hpts4 hpts5 hpts6
    subst hpts6
    subst hpts5
    subst hpts4
    subst hpts3
    subst hpts2
    subst hpts1
    simp only [bindNT, bindNT0, List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_E ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2, hhead4, hhead6]
      simp
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid4
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid6
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨i1, r1, t1, eo2, h2, h3, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo1).mp h1
    obtain ⟨l1, hi1, hr1⟩ := tokeqResult h2
    have hlt1 : i1.length < i0.length := by
      rw [hi1]
      simp
    subst hi1
    subst hr1
    obtain ⟨i2, r2, t2, eo3, h4, h5, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo1).mp h3
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hlt1 h4
    have hle1 : i2.length ≤ i1.length :=
      length_no_greater cmlPEG i1 (.nt (mkNT .nPattern) id) i2 r2 eo3 h4
    subst hr2
    obtain ⟨i3, r3, t3, eo4, h6, h7, hpts3⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo1).mp h5
    obtain ⟨l2, hi2, hr3⟩ := tokeqResult h6
    have h3lt : i3.length < i2.length := by
      rw [hi2]
      simp
    have hlt2 : i3.length < ((.fnT, l1) :: i1).length := by
      simp only [List.length_cons]
      omega
    subst hi2
    subst hr3
    obtain ⟨i4, r4, t4, eo5, h8, h9, hpts4⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i3 _ _ id i t3 eo1).mp h7
    obtain ⟨hi4, ht4⟩ := seqlCml_nil_id h9
    obtain ⟨pt4, hr4, hhead4, hvalid4, hfringe4⟩ := subNtShort ih hlt2 h8
    subst hr4
    subst hi4
    subst ht4
    simp only [id_eq] at hpts2 hpts3 hpts4
    subst hpts4
    subst hpts3
    subst hpts2
    subst hpts1
    simp only [bindNT, bindNT0, List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_E ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2, hhead4]
      simp
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid4
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨i1, r1, t1, eo2, h2, h3, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo1).mp h1
    obtain ⟨l1, hi1, hr1⟩ := tokeqResult h2
    have hlt1 : i1.length < i0.length := by
      rw [hi1]
      simp
    subst hi1
    subst hr1
    obtain ⟨i2, r2, t2, eo3, h4, h5, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo1).mp h3
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hlt1 h4
    have hle1 : i2.length ≤ i1.length :=
      length_no_greater cmlPEG i1 (.nt (mkNT .nE) id) i2 r2 eo3 h4
    subst hr2
    obtain ⟨i3, r3, t3, eo4, h6, h7, hpts3⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo1).mp h5
    obtain ⟨l2, hi2, hr3⟩ := tokeqResult h6
    have h3lt : i3.length < i2.length := by
      rw [hi2]
      simp
    have hlt2 : i3.length < ((.caseT, l1) :: i1).length := by
      simp only [List.length_cons]
      omega
    subst hi2
    subst hr3
    obtain ⟨i4, r4, t4, eo5, h8, h9, hpts4⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i3 _ _ id i t3 eo1).mp h7
    obtain ⟨hi4, ht4⟩ := seqlCml_nil_id h9
    obtain ⟨pt4, hr4, hhead4, hvalid4, hfringe4⟩ := subNtShort ih hlt2 h8
    subst hr4
    subst hi4
    subst ht4
    simp only [id_eq] at hpts2 hpts3 hpts4
    subst hpts4
    subst hpts3
    subst hpts2
    subst hpts1
    simp only [bindNT, bindNT0, List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_E ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2, hhead4]
      simp
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid4
    · simp_all [Flapjack.Misc.Grammar.realFringe]

private theorem cmlG_lookup_PE :
    cmlG.rules.lookup (mkNT .nPE) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.tok .caseT, .nt (mkNT .nE), .tok .ofT, .nt (mkNT .nPEs)] ∨
          rhs = [.tok .ifT, .nt (mkNT .nE), .tok .thenT, .nt (mkNT .nE), .tok .elseT,
            .nt (mkNT .nPE)] ∨
          rhs = [.tok .fnT, .nt (mkNT .nPattern), .tok .darrowT, .nt (mkNT .nE)] ∨
          rhs = [.tok .raiseT, .nt (mkNT .nPE)] ∨
          rhs = [.nt (mkNT .nElogicOR), .nt (mkNT .nPEsfx)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `peg_sound` case `nPE`. -/
private theorem pegSound_nPE (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nPE) i0) : PegSoundAt (mkNT .nPE) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nPE) =
      some (choicelCml [
        seqlCml [tokeq .ifT, pnt .nE, tokeq .thenT, pnt .nE, tokeq .elseT, pnt .nPE]
          (bindNT .nPE),
        seqlCml [tokeq .caseT, pnt .nE, tokeq .ofT, pnt .nPEs] (bindNT .nPE),
        seqlCml [tokeq .fnT, pnt .nPattern, tokeq .darrowT, pnt .nE] (bindNT .nPE),
        seqlCml [tokeq .raiseT, pnt .nPE] (bindNT .nPE),
        seqlCml [pnt .nElogicOR, pnt .nPEsfx] (bindNT .nPE)]) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨a, ha, eo1, h1⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i pts eo hrule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨i1, r1, t1, eo2, h2, h3, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo1).mp h1
    obtain ⟨l1, hi1, hr1⟩ := tokeqResult h2
    have hlt1 : i1.length < i0.length := by
      rw [hi1]
      simp
    subst hi1
    subst hr1
    obtain ⟨i2, r2, t2, eo3, h4, h5, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo1).mp h3
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hlt1 h4
    have hle1 : i2.length ≤ i1.length :=
      length_no_greater cmlPEG i1 (.nt (mkNT .nE) id) i2 r2 eo3 h4
    subst hr2
    obtain ⟨i3, r3, t3, eo4, h6, h7, hpts3⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo1).mp h5
    obtain ⟨l2, hi2, hr3⟩ := tokeqResult h6
    have h3lt : i3.length < i2.length := by
      rw [hi2]
      simp
    have hlt2 : i3.length < ((.ifT, l1) :: i1).length := by
      simp only [List.length_cons]
      omega
    subst hi2
    subst hr3
    obtain ⟨i4, r4, t4, eo5, h8, h9, hpts4⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i3 _ _ id i t3 eo1).mp h7
    obtain ⟨pt4, hr4, hhead4, hvalid4, hfringe4⟩ := subNtShort ih hlt2 h8
    have hle2 : i4.length ≤ i3.length :=
      length_no_greater cmlPEG i3 (.nt (mkNT .nE) id) i4 r4 eo5 h8
    subst hr4
    obtain ⟨i5, r5, t5, eo6, h10, h11, hpts5⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i4 _ _ id i t4 eo1).mp h9
    obtain ⟨l3, hi3, hr5⟩ := tokeqResult h10
    have h5lt : i5.length < i4.length := by
      rw [hi3]
      simp
    have hlt3 : i5.length < ((.ifT, l1) :: i1).length := by
      simp only [List.length_cons]
      omega
    subst hi3
    subst hr5
    obtain ⟨i6, r6, t6, eo7, h12, h13, hpts6⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i5 _ _ id i t5 eo1).mp h11
    obtain ⟨hi4, ht4⟩ := seqlCml_nil_id h13
    obtain ⟨pt6, hr6, hhead6, hvalid6, hfringe6⟩ := subNtShort ih hlt3 h12
    subst hr6
    subst hi4
    subst ht4
    simp only [id_eq] at hpts2 hpts3 hpts4 hpts5 hpts6
    subst hpts6
    subst hpts5
    subst hpts4
    subst hpts3
    subst hpts2
    subst hpts1
    simp only [bindNT, bindNT0, List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_PE ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2, hhead4, hhead6]
      simp
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid4
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid6
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨i1, r1, t1, eo2, h2, h3, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo1).mp h1
    obtain ⟨l1, hi1, hr1⟩ := tokeqResult h2
    have hlt1 : i1.length < i0.length := by
      rw [hi1]
      simp
    subst hi1
    subst hr1
    obtain ⟨i2, r2, t2, eo3, h4, h5, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo1).mp h3
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hlt1 h4
    have hle1 : i2.length ≤ i1.length :=
      length_no_greater cmlPEG i1 (.nt (mkNT .nE) id) i2 r2 eo3 h4
    subst hr2
    obtain ⟨i3, r3, t3, eo4, h6, h7, hpts3⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo1).mp h5
    obtain ⟨l2, hi2, hr3⟩ := tokeqResult h6
    have h3lt : i3.length < i2.length := by
      rw [hi2]
      simp
    have hlt2 : i3.length < ((.caseT, l1) :: i1).length := by
      simp only [List.length_cons]
      omega
    subst hi2
    subst hr3
    obtain ⟨i4, r4, t4, eo5, h8, h9, hpts4⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i3 _ _ id i t3 eo1).mp h7
    obtain ⟨hi4, ht4⟩ := seqlCml_nil_id h9
    obtain ⟨pt4, hr4, hhead4, hvalid4, hfringe4⟩ := subNtShort ih hlt2 h8
    subst hr4
    subst hi4
    subst ht4
    simp only [id_eq] at hpts2 hpts3 hpts4
    subst hpts4
    subst hpts3
    subst hpts2
    subst hpts1
    simp only [bindNT, bindNT0, List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_PE ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2, hhead4]
      simp
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid4
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨i1, r1, t1, eo2, h2, h3, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo1).mp h1
    obtain ⟨l1, hi1, hr1⟩ := tokeqResult h2
    have hlt1 : i1.length < i0.length := by
      rw [hi1]
      simp
    subst hi1
    subst hr1
    obtain ⟨i2, r2, t2, eo3, h4, h5, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo1).mp h3
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hlt1 h4
    have hle1 : i2.length ≤ i1.length :=
      length_no_greater cmlPEG i1 (.nt (mkNT .nPattern) id) i2 r2 eo3 h4
    subst hr2
    obtain ⟨i3, r3, t3, eo4, h6, h7, hpts3⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo1).mp h5
    obtain ⟨l2, hi2, hr3⟩ := tokeqResult h6
    have h3lt : i3.length < i2.length := by
      rw [hi2]
      simp
    have hlt2 : i3.length < ((.fnT, l1) :: i1).length := by
      simp only [List.length_cons]
      omega
    subst hi2
    subst hr3
    obtain ⟨i4, r4, t4, eo5, h8, h9, hpts4⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i3 _ _ id i t3 eo1).mp h7
    obtain ⟨hi4, ht4⟩ := seqlCml_nil_id h9
    obtain ⟨pt4, hr4, hhead4, hvalid4, hfringe4⟩ := subNtShort ih hlt2 h8
    subst hr4
    subst hi4
    subst ht4
    simp only [id_eq] at hpts2 hpts3 hpts4
    subst hpts4
    subst hpts3
    subst hpts2
    subst hpts1
    simp only [bindNT, bindNT0, List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_PE ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2, hhead4]
      simp
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid4
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨i1, r1, t1, eo2, h2, h3, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo1).mp h1
    obtain ⟨l1, hi1, hr1⟩ := tokeqResult h2
    have hlt1 : i1.length < i0.length := by
      rw [hi1]
      simp
    subst hi1
    subst hr1
    obtain ⟨i2, r2, t2, eo3, h4, h5, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo1).mp h3
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h5
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hlt1 h4
    subst hr2
    subst hi2
    subst ht2
    simp only [id_eq] at hpts2
    subst hpts2
    subst hpts1
    simp only [bindNT, bindNT0, List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_PE ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2]
      simp
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨i1, r1, t1, eo2, h2, h3, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo1).mp h1
    obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h2
    have hshort1 : i1.length < i0.length :=
      not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nElogicOR) id) i0 i1 r1 eo2
        notPeg0_nElogicOR h2
    subst hr1
    obtain ⟨i2, r2, t2, eo3, h4, h5, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo1).mp h3
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h5
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hshort1 h4
    subst hr2
    subst hi2
    subst ht2
    simp only [id_eq] at hpts2
    subst hpts2
    subst hpts1
    simp only [bindNT, bindNT0, List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_PE ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, hhead1, hhead2]
      simp
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hvalid1
      · exact hvalid2
    · simp_all

private theorem cmlG_lookup_Pbase :
    cmlG.rules.lookup (mkNT .nPbase) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nV)] ∨
          rhs = [.nt (mkNT .nConstructorName)] ∨
          (∃ i, rhs = [.tok (.intT i)]) ∨
          (∃ m, rhs = [.tok (.stringT m)]) ∨
          (∃ c, rhs = [.tok (.charT c)]) ∨
          rhs = [.nt (mkNT .nPtuple)] ∨
          rhs = [.tok .underbarT] ∨
          rhs = [.tok .lbrackT, .tok .rbrackT] ∨
          rhs = [.tok .lbrackT, .nt (mkNT .nPatternList), .tok .rbrackT] ∨
          rhs = [.tok .opT, .nt (mkNT .nOpID)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `peg_sound` case `nPbase`. -/
private theorem pegSound_nPbase (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nPbase) i0) : PegSoundAt (mkNT .nPbase) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nPbase) =
      some (pegfCml
        (choicelCml [pnt .nV, pnt .nConstructorName, .tok isInt mktokLf,
          .tok isString mktokLf, .tok isCharT mktokLf, pnt .nPtuple,
          tokeq .underbarT,
          seqlCml [tokeq .lbrackT, tryCml (pnt .nPatternList), tokeq .rbrackT] id,
          seqlCml [tokeq .opT, pnt .nOpID] id])
        (bindNT .nPbase)) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨r0, eo0, h0, hpts⟩ := pegfCml_success cmlPEG _ (bindNT .nPbase) i0 i pts eo hrule
  obtain ⟨a, ha, eo1, h1⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i r0 eo0 h0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h1
    subst hr1
    subst hpts
    simp only [bindNT, bindNT0]
    refine mkNd_sound cmlG_lookup_Pbase ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, hhead1]
      simp
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu
      exact hvalid1
    · simp_all
  · obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h1
    subst hr1
    subst hpts
    simp only [bindNT, bindNT0]
    refine mkNd_sound cmlG_lookup_Pbase ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, hhead1]
      simp
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu
      exact hvalid1
    · simp_all
  · rw [peg_eval_tok_SOME] at h1
    obtain ⟨tk, l0, hP, hi0, hr0, -⟩ := h1
    obtain ⟨n, hn⟩ := isInt_eq hP
    subst hn
    subst hi0
    subst hr0
    subst hpts
    exact tokNode_finish cmlG_lookup_Pbase (Or.inr (Or.inr (Or.inl ⟨n, rfl⟩))) i
  · rw [peg_eval_tok_SOME] at h1
    obtain ⟨tk, l0, hP, hi0, hr0, -⟩ := h1
    obtain ⟨m, hm⟩ := isString_eq hP
    subst hm
    subst hi0
    subst hr0
    subst hpts
    exact tokNode_finish cmlG_lookup_Pbase (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩)))) i
  · rw [peg_eval_tok_SOME] at h1
    obtain ⟨tk, l0, hP, hi0, hr0, -⟩ := h1
    obtain ⟨c, hc⟩ := isCharT_eq hP
    subst hc
    subst hi0
    subst hr0
    subst hpts
    exact tokNode_finish cmlG_lookup_Pbase
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩))))) i
  · obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h1
    subst hr1
    subst hpts
    simp only [bindNT, bindNT0]
    refine mkNd_sound cmlG_lookup_Pbase ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, hhead1]
      simp
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu
      exact hvalid1
    · simp_all
  · obtain ⟨l0, hi0, hr0⟩ := tokeqResult h1
    subst hi0
    subst hr0
    subst hpts
    exact tokNode_finish cmlG_lookup_Pbase
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) i
  · obtain ⟨i1, r1, t1, eo2, h2, h3, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i r0 eo1).mp h1
    obtain ⟨l1, hi1, hr1⟩ := tokeqResult h2
    have hlt1 : i1.length < i0.length := by
      rw [hi1]
      simp
    subst hi1
    subst hr1
    obtain ⟨i2, r2, t2, eo3, h4, h5, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo1).mp h3
    simp only [tryCml] at h4
    obtain ⟨b, hb, eo4, h6⟩ := pegEval_choicelCml_success_result cmlPEG _ i1 i2 r2 eo3 h4
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := pegSoundAt_pnt_short ih hlt1 h6
      have hle : i2.length ≤ i1.length :=
        length_no_greater cmlPEG i1 (.nt (mkNT .nPatternList) id) i2 r2 eo4 h6
      subst hr2
      obtain ⟨i4, r4, t4, eo6, h9, h10, hpts4⟩ :=
        (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo1).mp h5
      obtain ⟨l2, hi4, hr4⟩ := tokeqResult h9
      have h4lt : i4.length < i2.length := by
        rw [hi4]
        simp
      have hlt2 : i4.length < ((.lbrackT, l1) :: i1).length := by
        simp only [List.length_cons]
        omega
      subst hi4
      subst hr4
      obtain ⟨hi5, ht5⟩ := seqlCml_nil_id h10
      subst hi5
      subst ht5
      simp only [id_eq] at hpts2 hpts4 hpts1
      subst hpts1
      subst hpts
      subst hpts4
      subst hpts2
      simp only [bindNT, bindNT0, List.append_nil, List.singleton_append]
      refine mkNd_sound cmlG_lookup_Pbase ?_ ?_ ?_
      · simp only [List.map_cons, List.map_nil, treeHead_leaf]
        simpa [pegsymToSym] using hhead2
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
            Flapjack.Misc.Grammar.validPtree]
        · exact hvalid2
        · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
            Flapjack.Misc.Grammar.validPtree]
      · simp_all [Flapjack.Misc.Grammar.realFringe]
    · obtain ⟨hi, hr⟩ := emptyResult h6
      subst hi
      subst hr
      obtain ⟨i4, r4, t4, eo5, h7, h8, hpts4⟩ :=
        (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo1).mp h5
      obtain ⟨l2, hi4, hr4⟩ := tokeqResult h7
      have h4lt : i4.length < i2.length := by
        rw [hi4]
        simp
      have hlt2 : i4.length < ((.lbrackT, l1) :: i2).length := by
        simp only [List.length_cons]
        omega
      subst hi4
      subst hr4
      obtain ⟨hi5, ht5⟩ := seqlCml_nil_id h8
      subst hi5
      subst ht5
      simp only [id_eq] at hpts2 hpts4 hpts1
      subst hpts1
      subst hpts
      subst hpts4
      subst hpts2
      simp only [bindNT, bindNT0, List.append_nil, List.nil_append, List.singleton_append]
      refine mkNd_sound cmlG_lookup_Pbase ?_ ?_ ?_
      · simp only [List.map_cons, List.map_nil, treeHead_leaf]
        simp
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
            Flapjack.Misc.Grammar.validPtree]
        · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
            Flapjack.Misc.Grammar.validPtree]
      · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨i1, r1, t1, eo2, h2, h3, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i r0 eo1).mp h1
    obtain ⟨l1, hi1, hr1⟩ := tokeqResult h2
    have hlt1 : i1.length < i0.length := by
      rw [hi1]
      simp
    subst hi1
    subst hr1
    obtain ⟨i2, r2, t2, eo3, h4, h5, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo1).mp h3
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h5
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hlt1 h4
    subst hr2
    subst hi2
    subst ht2
    simp only [id_eq] at hpts2 hpts1
    subst hpts1
    subst hpts
    subst hpts2
    simp only [bindNT, bindNT0, List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_Pbase ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2]
      simp
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
    · simp_all [Flapjack.Misc.Grammar.realFringe]

private theorem cmlG_lookup_Ebase :
    cmlG.rules.lookup (mkNT .nEbase) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.tok .lparT, .nt (mkNT .nEseq), .tok .rparT] ∨
          rhs = [.nt (mkNT .nEtuple)] ∨
          rhs = [.tok .lparT, .tok .rparT] ∨
          rhs = [.nt (mkNT .nFQV)] ∨
          rhs = [.nt (mkNT .nConstructorName)] ∨
          rhs = [.nt (mkNT .nEliteral)] ∨
          rhs = [.tok .letT, .nt (mkNT .nLetDecs), .tok .inT, .nt (mkNT .nEseq),
            .tok .endT] ∨
          rhs = [.tok .lbrackT, .tok .rbrackT] ∨
          rhs = [.tok .lbrackT, .nt (mkNT .nElist1), .tok .rbrackT] ∨
          rhs = [.tok .opT, .nt (mkNT .nOpID)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `peg_sound` case `nEbase`. -/
private theorem pegSound_nEbase (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nEbase) i0) : PegSoundAt (mkNT .nEbase) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nEbase) =
      some (choicelCml [
        pegfCml (pnt .nEliteral) (bindNT .nEbase),
        seqlCml [tokeq .lparT, tokeq .rparT] (bindNT .nEbase),
        pegEbaseParen,
        seqlCml [tokeq .lbrackT, tryCml (pnt .nElist1), tokeq .rbrackT]
          (bindNT .nEbase),
        seqlCml [tokeq .letT, pnt .nLetDecs, tokeq .inT, pnt .nEseq, tokeq .endT]
          (bindNT .nEbase),
        pegfCml (pnt .nFQV) (bindNT .nEbase),
        pegfCml (pnt .nConstructorName) (bindNT .nEbase),
        seqlCml [tokeq .opT, pnt .nOpID] (bindNT .nEbase)]) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
  have hih : ∀ (i0' : List (Token × Locs)) (N : Nonterminal) (i' : List (Token × Locs))
      (pts' : List PT) (eo' : Option (Locs × List HolChar)),
      i0'.length < i0.length →
      PegEval cmlPEG (i0', .nt (mkNT N) id) (.success i' pts' eo') →
      ∃ pt : PT, pts' = [pt] ∧ Flapjack.Misc.Grammar.treeHead pt = .nt (mkNT N) ∧
        Flapjack.Misc.Grammar.validLptree cmlG pt ∧
        i0'.map (Prod.map .tok id) = Flapjack.Misc.Grammar.realFringe pt ++
          i'.map (Prod.map .tok id) := by
    intro i0' N i' pts' eo' hlt hpe
    exact ih (mkNT N) i0' (by
      have := ntRank_le (mkNT N)
      omega) i' pts' eo' hpe
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨a, ha, eo1, h1⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i pts eo hrule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨r0, _, h0, hpts⟩ := pegfCml_success cmlPEG _ (bindNT .nEbase) i0 i pts eo1 h1
    obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h0
    have hhead1' : Flapjack.Misc.Grammar.treeHead pt1 = .nt (mkNT .nEliteral) := by
      simpa [pegsymToSym] using hhead1
    subst hr1
    subst hpts
    simp only [bindNT, bindNT0]
    refine mkNd_sound cmlG_lookup_Ebase ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, hhead1']
      simp
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu
      exact hvalid1
    · simp_all
  · obtain ⟨i1, r1, t1, eo2, h2, h3, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo1).mp h1
    obtain ⟨l1, hi1, hr1⟩ := tokeqResult h2
    have hlt1 : i1.length < i0.length := by
      rw [hi1]
      simp
    subst hi1
    subst hr1
    obtain ⟨i2, r2, t2, eo3, h4, h5, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo1).mp h3
    obtain ⟨l2, hi2, hr2⟩ := tokeqResult h4
    have hlt2 : i2.length < i1.length := by
      rw [hi2]
      simp
    subst hi2
    subst hr2
    obtain ⟨hi3, ht3⟩ := seqlCml_nil_id h5
    subst hi3
    subst ht3
    simp only [id_eq] at hpts1 hpts2
    subst hpts2
    subst hpts1
    simp only [bindNT, bindNT0, List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_Ebase ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, treeHead_leaf]
      simp
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · exact pegEbaseParen_sound i0 i pts eo1 h1 hih
  · obtain ⟨i1, r1, t1, eo2, h2, h3, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo1).mp h1
    obtain ⟨l1, hi1, hr1⟩ := tokeqResult h2
    have hlt1 : i1.length < i0.length := by
      rw [hi1]
      simp
    subst hi1
    subst hr1
    obtain ⟨i2, r2, t2, eo3, h4, h5, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo1).mp h3
    simp only [tryCml] at h4
    obtain ⟨b, hb, eo4, h6⟩ := pegEval_choicelCml_success_result cmlPEG _ i1 i2 r2 eo3 h4
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := pegSoundAt_pnt_short ih hlt1 h6
      have hhead2' : Flapjack.Misc.Grammar.treeHead pt2 = .nt (mkNT .nElist1) := by
        simpa [pegsymToSym] using hhead2
      subst hr2
      obtain ⟨i4, r4, t4, eo6, h9, h10, hpts4⟩ :=
        (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo1).mp h5
      obtain ⟨l2, hi4, hr4⟩ := tokeqResult h9
      have h4lt : i4.length < i2.length := by
        rw [hi4]
        simp
      subst hi4
      subst hr4
      obtain ⟨hi5, ht5⟩ := seqlCml_nil_id h10
      subst hi5
      subst ht5
      simp only [id_eq] at hpts2 hpts4 hpts1
      subst hpts1
      subst hpts4
      subst hpts2
      simp only [bindNT, bindNT0, List.append_nil, List.singleton_append]
      refine mkNd_sound cmlG_lookup_Ebase ?_ ?_ ?_
      · simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2']
        simp
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
            Flapjack.Misc.Grammar.validPtree]
        · exact hvalid2
        · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
            Flapjack.Misc.Grammar.validPtree]
      · simp_all [Flapjack.Misc.Grammar.realFringe]
    · obtain ⟨hi, hr⟩ := emptyResult h6
      subst hi
      subst hr
      obtain ⟨i4, r4, t4, eo5, h7, h8, hpts4⟩ :=
        (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo1).mp h5
      obtain ⟨l2, hi4, hr4⟩ := tokeqResult h7
      have h4lt : i4.length < i2.length := by
        rw [hi4]
        simp
      subst hi4
      subst hr4
      obtain ⟨hi5, ht5⟩ := seqlCml_nil_id h8
      subst hi5
      subst ht5
      simp only [id_eq] at hpts2 hpts4 hpts1
      subst hpts1
      subst hpts4
      subst hpts2
      simp only [bindNT, bindNT0, List.append_nil, List.nil_append, List.singleton_append]
      refine mkNd_sound cmlG_lookup_Ebase ?_ ?_ ?_
      · simp only [List.map_cons, List.map_nil, treeHead_leaf]
        simp
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
            Flapjack.Misc.Grammar.validPtree]
        · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
            Flapjack.Misc.Grammar.validPtree]
      · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨i1, r1, t1, eo2, h2, h3, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo1).mp h1
    obtain ⟨l1, hi1, hr1⟩ := tokeqResult h2
    have hlt1 : i1.length < i0.length := by
      rw [hi1]
      simp
    subst hi1
    subst hr1
    obtain ⟨i2, r2, t2, eo3, h4, h5, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo1).mp h3
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hlt1 h4
    have hhead2' : Flapjack.Misc.Grammar.treeHead pt2 = .nt (mkNT .nLetDecs) := by
      simpa [pegsymToSym] using hhead2
    have hle2 : i2.length ≤ i1.length :=
      length_no_greater cmlPEG i1 (.nt (mkNT .nLetDecs) id) i2 r2 eo3 h4
    subst hr2
    obtain ⟨i3, r3, t3, eo4, h6, h7, hpts3⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i2 _ _ id i t2 eo1).mp h5
    obtain ⟨l2, hi2, hr3⟩ := tokeqResult h6
    have hlt3 : i3.length < i2.length := by
      rw [hi2]
      simp
    subst hi2
    subst hr3
    obtain ⟨i4, r4, t4, eo5, h8, h9, hpts4⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i3 _ _ id i t3 eo1).mp h7
    have hlt3' : i3.length < ((Token.letT, l1) :: i1).length := by omega
    obtain ⟨pt3, hr4, hhead3, hvalid3, hfringe3⟩ := subNtShort ih hlt3' h8
    have hhead3' : Flapjack.Misc.Grammar.treeHead pt3 = .nt (mkNT .nEseq) := by
      simpa [pegsymToSym] using hhead3
    subst hr4
    obtain ⟨i5, r5, t5, eo6, h10, h11, hpts5⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i4 _ _ id i t4 eo1).mp h9
    obtain ⟨l3, hi4, hr5⟩ := tokeqResult h10
    subst hi4
    subst hr5
    obtain ⟨hi6, ht6⟩ := seqlCml_nil_id h11
    subst hi6
    subst ht6
    simp only [id_eq] at hpts1 hpts2 hpts3 hpts4 hpts5
    subst hpts5
    subst hpts4
    subst hpts3
    subst hpts2
    subst hpts1
    simp only [bindNT, bindNT0, List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_Ebase ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2', hhead3']
      simp
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid3
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
    · simp_all [Flapjack.Misc.Grammar.realFringe]
  · obtain ⟨r0, _, h0, hpts⟩ := pegfCml_success cmlPEG _ (bindNT .nEbase) i0 i pts eo1 h1
    obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h0
    have hhead1' : Flapjack.Misc.Grammar.treeHead pt1 = .nt (mkNT .nFQV) := by
      simpa [pegsymToSym] using hhead1
    subst hr1
    subst hpts
    simp only [bindNT, bindNT0]
    refine mkNd_sound cmlG_lookup_Ebase ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, hhead1']
      simp
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu
      exact hvalid1
    · simp_all
  · obtain ⟨r0, _, h0, hpts⟩ := pegfCml_success cmlPEG _ (bindNT .nEbase) i0 i pts eo1 h1
    obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h0
    have hhead1' : Flapjack.Misc.Grammar.treeHead pt1 = .nt (mkNT .nConstructorName) := by
      simpa [pegsymToSym] using hhead1
    subst hr1
    subst hpts
    simp only [bindNT, bindNT0]
    refine mkNd_sound cmlG_lookup_Ebase ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, hhead1']
      simp
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu
      exact hvalid1
    · simp_all
  · obtain ⟨i1, r1, t1, eo2, h2, h3, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo1).mp h1
    obtain ⟨l1, hi1, hr1⟩ := tokeqResult h2
    have hlt1 : i1.length < i0.length := by
      rw [hi1]
      simp
    subst hi1
    subst hr1
    obtain ⟨i2, r2, t2, eo3, h4, h5, hpts2⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i1 _ _ id i t1 eo1).mp h3
    obtain ⟨hi2, ht2⟩ := seqlCml_nil_id h5
    obtain ⟨pt2, hr2, hhead2, hvalid2, hfringe2⟩ := subNtShort ih hlt1 h4
    have hhead2' : Flapjack.Misc.Grammar.treeHead pt2 = .nt (mkNT .nOpID) := by
      simpa [pegsymToSym] using hhead2
    subst hr2
    subst hi2
    subst ht2
    simp only [id_eq] at hpts2 hpts1
    subst hpts1
    subst hpts2
    simp only [bindNT, bindNT0, List.append_nil, List.singleton_append]
    refine mkNd_sound cmlG_lookup_Ebase ?_ ?_ ?_
    · simp only [List.map_cons, List.map_nil, treeHead_leaf, hhead2']
      simp
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · simp [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs,
          Flapjack.Misc.Grammar.validPtree]
      · exact hvalid2
    · simp_all [Flapjack.Misc.Grammar.realFringe]

/-- Repetition soundness: every element of a successful `rpt (pnt n)` parse is
    a valid `n` subtree, the input only shrinks, and the fringes concatenate.
    This is HOL's `peg_eval_list` induction (`pegSoundScript.sml:1355`), carried
    here by strong induction on the input length because Lean's `PegEvalList`
    is mutually inductive with `PegEval` and so admits no `induction` principle.
    It is the shared prerequisite of the `rpt` cases `nPapp`, `nEapp` and
    `nDType`. -/
private theorem pegSound_rpt {n outer : Nonterminal} {i0 : List (Token × Locs)}
    (ihb : PegSoundBelow (mkNT outer) i0)
    (hnotpeg0 : ¬ Peg0 cmlPEG (.nt (mkNT n) id)) :
    ∀ (s : List (Token × Locs)) (css : List (List PT)) (s' : List (Token × Locs))
      (err : Locs × List HolChar),
      s.length * 100 + ntRank (mkNT n) < i0.length * 100 + ntRank (mkNT outer) →
      PegEvalList cmlPEG (s, .nt (mkNT n) id) (s', css, err) →
      (∀ c ∈ css, ∃ pt : PT, c = [pt] ∧
        Flapjack.Misc.Grammar.treeHead pt = .nt (mkNT n) ∧
        Flapjack.Misc.Grammar.validLptree cmlG pt) ∧
      s'.length ≤ s.length ∧
      s.map (Prod.map .tok id) =
        (css.map (fun c => (c.map Flapjack.Misc.Grammar.realFringe).flatten)).flatten ++
          s'.map (Prod.map .tok id) := by
  have key : ∀ (m : Nat) (s : List (Token × Locs)), s.length = m →
      ∀ (css : List (List PT)) (s' : List (Token × Locs)) (err : Locs × List HolChar),
      s.length * 100 + ntRank (mkNT n) < i0.length * 100 + ntRank (mkNT outer) →
      PegEvalList cmlPEG (s, .nt (mkNT n) id) (s', css, err) →
      (∀ c ∈ css, ∃ pt : PT, c = [pt] ∧
        Flapjack.Misc.Grammar.treeHead pt = .nt (mkNT n) ∧
        Flapjack.Misc.Grammar.validLptree cmlG pt) ∧
      s'.length ≤ s.length ∧
      s.map (Prod.map .tok id) =
        (css.map (fun c => (c.map Flapjack.Misc.Grammar.realFringe).flatten)).flatten ++
          s'.map (Prod.map .tok id) := by
    intro m
    induction m using Nat.strong_induction_on with
| ind m ih =>
      intro s hlen css s' err hbelow h
      cases h with
      | listNil e s0 fl fe hfail =>
          exact ⟨by
            intro c hc
            simp at hc, by simp, by simp⟩
      | listCons e eo0 eo s0 s1 s2 c cs hstep htail =>
          obtain ⟨pt, hc, hhead, hvalid, hfringe⟩ :=
            ihb (mkNT n) s hbelow s1 c eo0 hstep
          have hlt : s1.length < s.length :=
            not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT n) id) s s1 c eo0 hnotpeg0 hstep
          have hltm : s1.length < m := by omega
          have hbelow' : s1.length * 100 + ntRank (mkNT n) <
              i0.length * 100 + ntRank (mkNT outer) := by omega
          obtain ⟨hcss, hle2, hfringe2⟩ :=
            ih s1.length hltm s1 rfl cs s' err hbelow' htail
          refine ⟨?_, ?_, ?_⟩
          · intro c' hc'
            simp only [List.mem_cons] at hc'
            rcases hc' with rfl | hc'
            · exact ⟨pt, hc, hhead, hvalid⟩
            · exact hcss c' hc'
          · omega
          · rw [hc, hfringe, hfringe2]
            simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
              List.nil_append, List.append_assoc]
  intro s css s' err hbelow h
  exact key s.length s rfl css s' err hbelow h

private theorem cmlG_lookup_Papp :
    cmlG.rules.lookup (mkNT .nPapp) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nPConApp), .nt (mkNT .nPbase)] ∨
          rhs = [.nt (mkNT .nPbase)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem cmlG_lookup_PConApp :
    cmlG.rules.lookup (mkNT .nPConApp) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nConstructorName)] ∨
          rhs = [.nt (mkNT .nPConApp), .nt (mkNT .nPbase)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `peg_sound` case `nPapp`: a constructor name applied to a
    repetition of base patterns, folded by `ptPapply`. -/
private theorem pegSound_nPapp (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nPapp) i0) : PegSoundAt (mkNT .nPapp) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nPapp) =
      some (choicelCml [
        seqlCml [pnt .nConstructorName, .rpt (pnt .nPbase) List.flatten]
          (fun pts => if pts.length = 1 then bindNT .nPapp (bindNT .nPbase pts)
            else match pts with
              | [] => []
              | [_] => []
              | _ => ptPapply pts),
        pegfCml (pnt .nPbase) (bindNT .nPapp)]) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
    rfl
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨a, ha, eo1, h1⟩ := pegEval_choicelCml_success_result cmlPEG _ i0 i pts eo hrule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · obtain ⟨i1, r1, t1, eo2, h2, h3, hpts1⟩ :=
      (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo1).mp h1
    obtain ⟨pt_c, hr1, hhead_c, hvalid_c, hfringe_c⟩ := subNtRank ih (by decide) h2
    have hhead_c' : Flapjack.Misc.Grammar.treeHead pt_c = .nt (mkNT .nConstructorName) := by
      simpa [pegsymToSym] using hhead_c
    subst hr1
    have hlt1 : i1.length < i0.length :=
      not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nConstructorName) id) i0 i1 [pt_c] eo2
        notPeg0_nConstructorName h2
    have hex : ∃ (list : List (List PT)) (err : Locs × List HolChar),
        PegEvalList cmlPEG (i1, .nt (mkNT .nPbase) id) (i, list, err) ∧
          t1 = List.flatten list := by
      simp only [seqlCml, pegfCml, List.foldr_cons, List.foldr_nil] at h3
      obtain ⟨r0, h0, hcase1⟩ :=
        (peg_eval_seqempty cmlPEG i1 _ _ (.success i t1 eo1)).mp h3
      rcases hcase1 with ⟨fl, fe, hfail, hr⟩ | ⟨i', r00, eo', hr0, hr⟩
      · rw [hfail] at hr
        cases hr
      · rw [hr0] at h0
        simp only [PegResult.success.injEq] at hr
        obtain ⟨hi1, ht1a, -⟩ := hr
        simp only [id_eq] at ht1a
        obtain ⟨r1', h1', hcase2⟩ :=
          (peg_eval_seqempty cmlPEG i1 _ _ (.success i' r00 eo')).mp h0
        rcases hcase2 with ⟨fl', fe', hfail', hr'⟩ | ⟨i'', r1v, eo'', hr1', hr2⟩
        · rw [hfail'] at hr'
          cases hr'
        · rw [hr1'] at h1'
          simp only [PegResult.success.injEq] at hr2
          obtain ⟨hi2, hr00, -⟩ := hr2
          obtain ⟨i''', list, err, hlist, heq⟩ :=
            (peg_eval_rpt cmlPEG i1 (.nt (mkNT .nPbase) id) List.flatten
              (.success i'' r1v eo'')).mp h1'
          simp only [PegResult.success.injEq] at heq
          obtain ⟨hi3, hr1v, -⟩ := heq
          rw [← hi3, ← hi2, ← hi1] at hlist
          exact ⟨list, err, hlist, by
            rw [ht1a, hr00, hr1v]
            simp only [List.append_nil]⟩
    obtain ⟨list, err, hlist, ht1⟩ := hex
    rw [ht1] at hpts1
    have hacc_eq : bindNT0 .nPConApp [pt_c] = mkNd (mkNT .nPConApp) [pt_c] := rfl
    have hacc_head : Flapjack.Misc.Grammar.treeHead (bindNT0 .nPConApp [pt_c]) =
        .nt (mkNT .nPConApp) := by
      rw [hacc_eq, treeHead_mkNd]
    have hacc_valid : Flapjack.Misc.Grammar.validLptree cmlG (bindNT0 .nPConApp [pt_c]) := by
      rw [hacc_eq, validLptree_mkNd]
      refine ⟨⟨_, cmlG_lookup_PConApp, ?_⟩, ?_⟩
      · simp only [List.map_cons, List.map_nil, hhead_c']
        simp
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        subst hu
        exact hvalid_c
    have hacc_fringe : Flapjack.Misc.Grammar.realFringe (bindNT0 .nPConApp [pt_c]) =
        Flapjack.Misc.Grammar.realFringe pt_c := by
      rw [hacc_eq, realFringe_mkNd]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil]
    have hbase : ∀ (j : List (Token × Locs)) (j' : List (Token × Locs))
        (ps : List PT) (e : Option (Locs × List HolChar)),
        j.length < i0.length →
        PegEval cmlPEG (j, .nt (mkNT .nPbase) id) (.success j' ps e) →
        ∃ pt : PT, ps = [pt] ∧
          Flapjack.Misc.Grammar.treeHead pt = .nt (mkNT .nPbase) ∧
          Flapjack.Misc.Grammar.validLptree cmlG pt ∧
          j.map (Prod.map .tok id) = Flapjack.Misc.Grammar.realFringe pt ++
            j'.map (Prod.map .tok id) := by
      intro j j' ps e hlt hpe
      exact ih (mkNT .nPbase) j (by
        have := ntRank_le (mkNT .nPbase)
        omega) j' ps e hpe
    cases hlist with
    | listNil e0 s0 fl fe hfail =>
        simp only [List.flatten_nil, List.append_nil] at hpts1
        have hpts_nil : pts = [mkNd (mkNT .nPapp) [mkNd (mkNT .nPbase) [pt_c]]] := by
          rw [hpts1]
          simp only [List.length_cons, List.length_nil]
          rw [ite_eq_left trivial]
          rfl
        rw [hpts_nil]
        refine ⟨mkNd (mkNT .nPapp) [mkNd (mkNT .nPbase) [pt_c]], rfl, ?_, ?_, ?_⟩
        · rw [treeHead_mkNd]
        · rw [validLptree_mkNd]
          refine ⟨⟨_, cmlG_lookup_Papp, ?_⟩, ?_⟩
          · simp only [List.map_cons, List.map_nil, treeHead_mkNd]
            simp
          · intro u hu
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            subst hu
            rw [validLptree_mkNd]
            refine ⟨⟨_, cmlG_lookup_Pbase, ?_⟩, ?_⟩
            · simp only [List.map_cons, List.map_nil, hhead_c']
              simp
            · intro u' hu'
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
              subst hu'
              exact hvalid_c
        · simp only [realFringe_mkNd, List.map_cons, List.map_nil, List.flatten_cons,
            List.flatten_nil, List.append_nil]
          exact hfringe_c
    | listCons e0 eo0 eo0' s0 s1 s2 c cs hstep htail =>
        have hbelow1 : i1.length * 100 + ntRank (mkNT .nPbase) <
            i0.length * 100 + ntRank (mkNT .nPapp) := by
          have := ntRank_le (mkNT .nPbase)
          omega
        obtain ⟨pt0, hc, hhead0, hvalid0, hfringe0⟩ :=
          ih (mkNT .nPbase) i1 hbelow1 s1 c eo0 hstep
        have hhead0' : Flapjack.Misc.Grammar.treeHead pt0 = .nt (mkNT .nPbase) := by
          simpa [pegsymToSym] using hhead0
        have hle1 : s1.length ≤ i1.length :=
          length_no_greater cmlPEG i1 (.nt (mkNT .nPbase) id) s1 c eo0 hstep
        have hlen1 : s1.length < i0.length := by omega
        obtain ⟨pt, hpt, hhead_p, hvalid_p, hfringe_p⟩ :=
          ptPapply_lemma i0.length hbase cs pt0 (bindNT0 .nPConApp [pt_c]) s1 err i
            ⟨htail, hhead0', hvalid0, hacc_head, hacc_valid, hlen1⟩
        have hpts_cons : pts =
            ptPapply0 (bindNT0 .nPConApp [pt_c]) (pt0 :: cs.flatten) := by
          rw [hpts1, hc]
          simp only [List.flatten_cons, List.singleton_append, List.length_cons]
          rw [ite_eq_right (by simp)]
          rfl
        rw [hpts_cons]
        refine ⟨pt, hpt, hhead_p, hvalid_p, ?_⟩
        have hchain : i0.map (Prod.map .tok id) =
            Flapjack.Misc.Grammar.realFringe (bindNT0 .nPConApp [pt_c]) ++
              Flapjack.Misc.Grammar.realFringe pt0 ++ s1.map (Prod.map .tok id) := by
          rw [hfringe_c, hfringe0, ← hacc_fringe, List.append_assoc]
        exact hchain.trans hfringe_p
  · obtain ⟨r0, eo0x, h0, hpts⟩ := pegfCml_success cmlPEG _ (bindNT .nPapp) i0 i pts eo1 h1
    obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h0
    have hhead1' : Flapjack.Misc.Grammar.treeHead pt1 = .nt (mkNT .nPbase) := by
      simpa [pegsymToSym] using hhead1
    subst hr1
    subst hpts
    refine ⟨mkNd (mkNT .nPapp) [pt1], rfl, ?_, ?_, ?_⟩
    · rw [treeHead_mkNd]
    · rw [validLptree_mkNd]
      refine ⟨⟨_, cmlG_lookup_Papp, ?_⟩, ?_⟩
      · simp only [List.map_cons, List.map_nil, hhead1']
        simp
      · intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        subst hu
        exact hvalid1
    · rw [realFringe_mkNd]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      exact hfringe1

private theorem cmlG_lookup_Eapp :
    cmlG.rules.lookup (mkNT .nEapp) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nEapp), .nt (mkNT .nEbase)] ∨
          rhs = [.nt (mkNT .nEbase)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

private theorem mem_flatten_singletons {n : Nonterminal} :
    ∀ (css : List (List PT)),
      (∀ c ∈ css, ∃ pt : PT, c = [pt] ∧
        Flapjack.Misc.Grammar.treeHead pt = .nt (mkNT n) ∧
        Flapjack.Misc.Grammar.validLptree cmlG pt) →
      ∀ b ∈ css.flatten,
        Flapjack.Misc.Grammar.treeHead b = .nt (mkNT n) ∧
          Flapjack.Misc.Grammar.validLptree cmlG b := by
  intro css
  induction css with
  | nil =>
      intro h b hb
      simp at hb
  | cons c cs ih =>
      intro h b hb
      simp only [List.flatten_cons, List.mem_append] at hb
      rcases hb with hb | hb
      · obtain ⟨pt, hc, hhead, hvalid⟩ := h c (by simp)
        rw [hc] at hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        subst hb
        exact ⟨hhead, hvalid⟩
      · exact ih (by
          intro c' hc'
          exact h c' (List.mem_cons_of_mem c hc')) b hb

private theorem flatten_fringe_singletons {n : Nonterminal} :
    ∀ (css : List (List PT)),
      (∀ c ∈ css, ∃ pt : PT, c = [pt] ∧
        Flapjack.Misc.Grammar.treeHead pt = .nt (mkNT n) ∧
        Flapjack.Misc.Grammar.validLptree cmlG pt) →
      (css.map (fun c => (c.map Flapjack.Misc.Grammar.realFringe).flatten)).flatten =
        ((css.flatten).map Flapjack.Misc.Grammar.realFringe).flatten := by
  intro css
  induction css with
  | nil =>
      intro h
      simp
  | cons c cs ih =>
      intro h
      obtain ⟨pt, hc, -, -⟩ := h c (by simp)
      rw [hc]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.map_append, List.flatten_append]
      rw [ih (by
        intro c' hc'
        exact h c' (List.mem_cons_of_mem c hc'))]

private theorem foldl_mkNd (n inner : Nonterminal) :
    ∀ (t : List PT) (acc : PT),
      (∀ a b : PT, Flapjack.Misc.Grammar.treeHead a = .nt (mkNT n) →
        Flapjack.Misc.Grammar.validLptree cmlG a →
        Flapjack.Misc.Grammar.treeHead b = .nt (mkNT inner) →
        Flapjack.Misc.Grammar.validLptree cmlG b →
        Flapjack.Misc.Grammar.validLptree cmlG (mkNd (mkNT n) [a, b])) →
      Flapjack.Misc.Grammar.treeHead acc = .nt (mkNT n) →
      Flapjack.Misc.Grammar.validLptree cmlG acc →
      (∀ b ∈ t, Flapjack.Misc.Grammar.treeHead b = .nt (mkNT inner) ∧
        Flapjack.Misc.Grammar.validLptree cmlG b) →
      Flapjack.Misc.Grammar.treeHead
          (List.foldl (fun a b => mkNd (mkNT n) [a, b]) acc t) = .nt (mkNT n) ∧
      Flapjack.Misc.Grammar.validLptree cmlG
          (List.foldl (fun a b => mkNd (mkNT n) [a, b]) acc t) ∧
      Flapjack.Misc.Grammar.realFringe
          (List.foldl (fun a b => mkNd (mkNT n) [a, b]) acc t) =
        Flapjack.Misc.Grammar.realFringe acc ++
          (t.map Flapjack.Misc.Grammar.realFringe).flatten := by
  intro t
  induction t with
  | nil =>
      intro acc hstep hacc_head hacc_valid ht
      simp only [List.foldl_nil, List.map_nil, List.flatten_nil, List.append_nil]
      exact ⟨hacc_head, hacc_valid, trivial⟩
  | cons b bs ih =>
      intro acc hstep hacc_head hacc_valid ht
      obtain ⟨hb_head, hb_valid⟩ := ht b (by simp)
      have ht' : ∀ b' ∈ bs, Flapjack.Misc.Grammar.treeHead b' = .nt (mkNT inner) ∧
          Flapjack.Misc.Grammar.validLptree cmlG b' := by
        intro b' hb'
        exact ht b' (List.mem_cons_of_mem b hb')
      have hstep_head : Flapjack.Misc.Grammar.treeHead (mkNd (mkNT n) [acc, b]) =
          .nt (mkNT n) := by
        rw [treeHead_mkNd]
      have hstep_valid : Flapjack.Misc.Grammar.validLptree cmlG (mkNd (mkNT n) [acc, b]) :=
        hstep acc b hacc_head hacc_valid hb_head hb_valid
      have hstep_fringe : Flapjack.Misc.Grammar.realFringe (mkNd (mkNT n) [acc, b]) =
          Flapjack.Misc.Grammar.realFringe acc ++
            Flapjack.Misc.Grammar.realFringe b := by
        rw [realFringe_mkNd]
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil]
      obtain ⟨hhead, hvalid, hfringe⟩ :=
        ih (mkNd (mkNT n) [acc, b]) hstep hstep_head hstep_valid ht'
      simp only [List.foldl_cons]
      refine ⟨hhead, hvalid, ?_⟩
      rw [hfringe, hstep_fringe, List.map_cons, List.flatten_cons, List.append_assoc]

/-- Original `peg_sound` case `nEapp`: a base expression applied to a
    repetition of base expressions, folded left into `nEapp` nodes. -/
private theorem pegSound_nEapp (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nEapp) i0) : PegSoundAt (mkNT .nEapp) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nEapp) =
      some (seqlCml [pnt .nEbase, .rpt (pnt .nEbase) List.flatten]
        (fun l => match l with
          | [] => []
          | h :: t => [List.foldl (fun a b => mkNd (mkNT .nEapp) [a, b])
              (mkNd (mkNT .nEapp) [h]) t])) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
    rfl
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨i1, r1, t1, eo2, h2, h3, hpts1⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo).mp hrule
  obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h2
  have hhead1' : Flapjack.Misc.Grammar.treeHead pt1 = .nt (mkNT .nEbase) := by
    simpa [pegsymToSym] using hhead1
  subst hr1
  have hlt1 : i1.length < i0.length :=
    not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nEbase) id) i0 i1 [pt1] eo2
      notPeg0_nEbase h2
  have hex : ∃ (list : List (List PT)) (err : Locs × List HolChar),
      PegEvalList cmlPEG (i1, .nt (mkNT .nEbase) id) (i, list, err) ∧
        t1 = List.flatten list := by
    simp only [seqlCml, pegfCml, List.foldr_cons, List.foldr_nil] at h3
    obtain ⟨r0, h0, hcase1⟩ :=
      (peg_eval_seqempty cmlPEG i1 _ _ (.success i t1 eo)).mp h3
    rcases hcase1 with ⟨fl, fe, hfail, hr⟩ | ⟨i', r00, eo', hr0, hr⟩
    · rw [hfail] at hr
      cases hr
    · rw [hr0] at h0
      simp only [PegResult.success.injEq] at hr
      obtain ⟨hi1, ht1a, -⟩ := hr
      simp only [id_eq] at ht1a
      obtain ⟨r1', h1', hcase2⟩ :=
        (peg_eval_seqempty cmlPEG i1 _ _ (.success i' r00 eo')).mp h0
      rcases hcase2 with ⟨fl', fe', hfail', hr'⟩ | ⟨i'', r1v, eo'', hr1', hr2⟩
      · rw [hfail'] at hr'
        cases hr'
      · rw [hr1'] at h1'
        simp only [PegResult.success.injEq] at hr2
        obtain ⟨hi2, hr00, -⟩ := hr2
        obtain ⟨i''', list, err, hlist, heq⟩ :=
          (peg_eval_rpt cmlPEG i1 (.nt (mkNT .nEbase) id) List.flatten
            (.success i'' r1v eo'')).mp h1'
        simp only [PegResult.success.injEq] at heq
        obtain ⟨hi3, hr1v, -⟩ := heq
        rw [← hi3, ← hi2, ← hi1] at hlist
        exact ⟨list, err, hlist, by
          rw [ht1a, hr00, hr1v]
          simp only [List.append_nil]⟩
  obtain ⟨list, err, hlist, ht1⟩ := hex
  rw [ht1] at hpts1
  have hbelow : i1.length * 100 + ntRank (mkNT .nEbase) <
      i0.length * 100 + ntRank (mkNT .nEapp) := by
    have := ntRank_le (mkNT .nEbase)
    omega
  obtain ⟨hcss, -, hfringe_cs⟩ :=
    pegSound_rpt (n := .nEbase) (outer := .nEapp) ih notPeg0_nEbase
      i1 list i err hbelow hlist
  have hfringe_cs' : i1.map (Prod.map .tok id) =
      ((list.flatten).map Flapjack.Misc.Grammar.realFringe).flatten ++
        i.map (Prod.map .tok id) := by
    rw [hfringe_cs, flatten_fringe_singletons list hcss]
  have hreal : Flapjack.Misc.Grammar.realFringe (mkNd (mkNT .nEapp) [pt1]) =
      Flapjack.Misc.Grammar.realFringe pt1 := by
    rw [realFringe_mkNd]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil]
  have hacc_head : Flapjack.Misc.Grammar.treeHead (mkNd (mkNT .nEapp) [pt1]) =
      .nt (mkNT .nEapp) := by
    rw [treeHead_mkNd]
  have hacc_valid : Flapjack.Misc.Grammar.validLptree cmlG (mkNd (mkNT .nEapp) [pt1]) := by
    rw [validLptree_mkNd]
    refine ⟨⟨_, cmlG_lookup_Eapp, ?_⟩, ?_⟩
    · simp only [List.map_cons, List.map_nil, hhead1']
      simp
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu
      exact hvalid1
  cases hlist with
  | listNil e0 s0 fl fe hfail =>
      simp only [List.flatten_nil, List.append_nil] at hpts1
      have hpts_nil : pts = [mkNd (mkNT .nEapp) [pt1]] := by
        rw [hpts1]
        rfl
      rw [hpts_nil]
      refine ⟨mkNd (mkNT .nEapp) [pt1], rfl, hacc_head, hacc_valid, ?_⟩
      rw [hreal]
      exact hfringe1
  | listCons e0 eo0 eo0' s0 s1 s2 c cs hstep htail =>
      obtain ⟨pt0, hc, hhead0, hvalid0⟩ := hcss c (by simp)
      have hhead0' : Flapjack.Misc.Grammar.treeHead pt0 = .nt (mkNT .nEbase) := by
        simpa [pegsymToSym] using hhead0
      have hcs : ∀ c' ∈ cs, ∃ pt : PT, c' = [pt] ∧
          Flapjack.Misc.Grammar.treeHead pt = .nt (mkNT .nEbase) ∧
          Flapjack.Misc.Grammar.validLptree cmlG pt := by
        intro c' hc'
        exact hcss c' (List.mem_cons_of_mem c hc')
      have ht : ∀ b ∈ pt0 :: cs.flatten,
          Flapjack.Misc.Grammar.treeHead b = .nt (mkNT .nEbase) ∧
            Flapjack.Misc.Grammar.validLptree cmlG b := by
        intro b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact ⟨hhead0', hvalid0⟩
        · exact mem_flatten_singletons cs hcs b hb
      obtain ⟨hfold_head, hfold_valid, hfold_fringe⟩ :=
        foldl_mkNd .nEapp .nEbase (pt0 :: cs.flatten) (mkNd (mkNT .nEapp) [pt1])
          (by
            intro a b ha hva hb hvb
            rw [validLptree_mkNd]
            refine ⟨⟨_, cmlG_lookup_Eapp, ?_⟩, ?_⟩
            · simp only [List.map_cons, List.map_nil, ha, hb]
              simp
            · intro u hu
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl
              · exact hva
              · exact hvb)
          hacc_head hacc_valid ht
      have hpts_cons : pts = [List.foldl (fun a b => mkNd (mkNT .nEapp) [a, b])
          (mkNd (mkNT .nEapp) [pt1]) (pt0 :: cs.flatten)] := by
        rw [hpts1, hc]
        simp only [List.flatten_cons, List.singleton_append]
      have hfl : (c :: cs).flatten = pt0 :: cs.flatten := by
        rw [hc]
        simp only [List.flatten_cons, List.singleton_append]
      rw [hpts_cons]
      refine ⟨List.foldl (fun a b => mkNd (mkNT .nEapp) [a, b])
        (mkNd (mkNT .nEapp) [pt1]) (pt0 :: cs.flatten), rfl, hfold_head, hfold_valid, ?_⟩
      rw [hfold_fringe, hreal, hfringe1, hfringe_cs', hfl, List.append_assoc]

private theorem cmlG_lookup_DType :
    cmlG.rules.lookup (mkNT .nDType) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nDType), .nt (mkNT .nTyOp)] ∨
          rhs = [.nt (mkNT .nTbase)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- Original `peg_sound` case `nDType`: a type base applied to a repetition of
    type operators, folded left into `nDType` nodes. -/
private theorem pegSound_nDType (i0 : List (Token × Locs))
    (ih : PegSoundBelow (mkNT .nDType) i0) : PegSoundAt (mkNT .nDType) i0 := by
  have hlook : cmlPEG.rules.lookup (mkNT .nDType) =
      some (seqlCml [pnt .nTbase, .rpt (pnt .nTyOp) List.flatten]
        (fun l => match l with
          | [] => []
          | h :: t => [List.foldl (fun a b => mkNd (mkNT .nDType) [a, b])
              (mkNd (mkNT .nDType) [h]) t])) := by
    simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
      FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
    simp
    rfl
  intro i pts eo h
  have hrule := pegSound_rule_split h hlook
  obtain ⟨i1, r1, t1, eo2, h2, h3, hpts1⟩ :=
    (pegEval_seqlCml_cons_some cmlPEG i0 _ _ _ i pts eo).mp hrule
  obtain ⟨pt1, hr1, hhead1, hvalid1, hfringe1⟩ := subNtRank ih (by decide) h2
  have hhead1' : Flapjack.Misc.Grammar.treeHead pt1 = .nt (mkNT .nTbase) := by
    simpa [pegsymToSym] using hhead1
  subst hr1
  have hlt1 : i1.length < i0.length :=
    not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nTbase) id) i0 i1 [pt1] eo2
      notPeg0_nTbase h2
  have hex : ∃ (list : List (List PT)) (err : Locs × List HolChar),
      PegEvalList cmlPEG (i1, .nt (mkNT .nTyOp) id) (i, list, err) ∧
        t1 = List.flatten list := by
    simp only [seqlCml, pegfCml, List.foldr_cons, List.foldr_nil] at h3
    obtain ⟨r0, h0, hcase1⟩ :=
      (peg_eval_seqempty cmlPEG i1 _ _ (.success i t1 eo)).mp h3
    rcases hcase1 with ⟨fl, fe, hfail, hr⟩ | ⟨i', r00, eo', hr0, hr⟩
    · rw [hfail] at hr
      cases hr
    · rw [hr0] at h0
      simp only [PegResult.success.injEq] at hr
      obtain ⟨hi1, ht1a, -⟩ := hr
      simp only [id_eq] at ht1a
      obtain ⟨r1', h1', hcase2⟩ :=
        (peg_eval_seqempty cmlPEG i1 _ _ (.success i' r00 eo')).mp h0
      rcases hcase2 with ⟨fl', fe', hfail', hr'⟩ | ⟨i'', r1v, eo'', hr1', hr2⟩
      · rw [hfail'] at hr'
        cases hr'
      · rw [hr1'] at h1'
        simp only [PegResult.success.injEq] at hr2
        obtain ⟨hi2, hr00, -⟩ := hr2
        obtain ⟨i''', list, err, hlist, heq⟩ :=
          (peg_eval_rpt cmlPEG i1 (.nt (mkNT .nTyOp) id) List.flatten
            (.success i'' r1v eo'')).mp h1'
        simp only [PegResult.success.injEq] at heq
        obtain ⟨hi3, hr1v, -⟩ := heq
        rw [← hi3, ← hi2, ← hi1] at hlist
        exact ⟨list, err, hlist, by
          rw [ht1a, hr00, hr1v]
          simp only [List.append_nil]⟩
  obtain ⟨list, err, hlist, ht1⟩ := hex
  rw [ht1] at hpts1
  have hbelow : i1.length * 100 + ntRank (mkNT .nTyOp) <
      i0.length * 100 + ntRank (mkNT .nDType) := by
    have := ntRank_le (mkNT .nTyOp)
    omega
  obtain ⟨hcss, -, hfringe_cs⟩ :=
    pegSound_rpt (n := .nTyOp) (outer := .nDType) ih notPeg0_nTyOp
      i1 list i err hbelow hlist
  have hfringe_cs' : i1.map (Prod.map .tok id) =
      ((list.flatten).map Flapjack.Misc.Grammar.realFringe).flatten ++
        i.map (Prod.map .tok id) := by
    rw [hfringe_cs, flatten_fringe_singletons list hcss]
  have hreal : Flapjack.Misc.Grammar.realFringe (mkNd (mkNT .nDType) [pt1]) =
      Flapjack.Misc.Grammar.realFringe pt1 := by
    rw [realFringe_mkNd]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil]
  have hacc_head : Flapjack.Misc.Grammar.treeHead (mkNd (mkNT .nDType) [pt1]) =
      .nt (mkNT .nDType) := by
    rw [treeHead_mkNd]
  have hacc_valid : Flapjack.Misc.Grammar.validLptree cmlG (mkNd (mkNT .nDType) [pt1]) := by
    rw [validLptree_mkNd]
    refine ⟨⟨_, cmlG_lookup_DType, ?_⟩, ?_⟩
    · simp only [List.map_cons, List.map_nil, hhead1']
      simp
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      subst hu
      exact hvalid1
  cases hlist with
  | listNil e0 s0 fl fe hfail =>
      simp only [List.flatten_nil, List.append_nil] at hpts1
      have hpts_nil : pts = [mkNd (mkNT .nDType) [pt1]] := by
        rw [hpts1]
        rfl
      rw [hpts_nil]
      refine ⟨mkNd (mkNT .nDType) [pt1], rfl, hacc_head, hacc_valid, ?_⟩
      rw [hreal]
      exact hfringe1
  | listCons e0 eo0 eo0' s0 s1 s2 c cs hstep htail =>
      obtain ⟨pt0, hc, hhead0, hvalid0⟩ := hcss c (by simp)
      have hhead0' : Flapjack.Misc.Grammar.treeHead pt0 = .nt (mkNT .nTyOp) := by
        simpa [pegsymToSym] using hhead0
      have hcs : ∀ c' ∈ cs, ∃ pt : PT, c' = [pt] ∧
          Flapjack.Misc.Grammar.treeHead pt = .nt (mkNT .nTyOp) ∧
          Flapjack.Misc.Grammar.validLptree cmlG pt := by
        intro c' hc'
        exact hcss c' (List.mem_cons_of_mem c hc')
      have ht : ∀ b ∈ pt0 :: cs.flatten,
          Flapjack.Misc.Grammar.treeHead b = .nt (mkNT .nTyOp) ∧
            Flapjack.Misc.Grammar.validLptree cmlG b := by
        intro b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact ⟨hhead0', hvalid0⟩
        · exact mem_flatten_singletons cs hcs b hb
      obtain ⟨hfold_head, hfold_valid, hfold_fringe⟩ :=
        foldl_mkNd .nDType .nTyOp (pt0 :: cs.flatten) (mkNd (mkNT .nDType) [pt1])
          (by
            intro a b ha hva hb hvb
            rw [validLptree_mkNd]
            refine ⟨⟨_, cmlG_lookup_DType, ?_⟩, ?_⟩
            · simp only [List.map_cons, List.map_nil, ha, hb]
              simp
            · intro u hu
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl
              · exact hva
              · exact hvb)
          hacc_head hacc_valid ht
      have hpts_cons : pts = [List.foldl (fun a b => mkNd (mkNT .nDType) [a, b])
          (mkNd (mkNT .nDType) [pt1]) (pt0 :: cs.flatten)] := by
        rw [hpts1, hc]
        simp only [List.flatten_cons, List.singleton_append]
      have hfl : (c :: cs).flatten = pt0 :: cs.flatten := by
        rw [hc]
        simp only [List.flatten_cons, List.singleton_append]
      rw [hpts_cons]
      refine ⟨List.foldl (fun a b => mkNd (mkNT .nDType) [a, b])
        (mkNd (mkNT .nDType) [pt1]) (pt0 :: cs.flatten), rfl, hfold_head, hfold_valid, ?_⟩
      rw [hfold_fringe, hreal, hfringe1, hfringe_cs', hfl, List.append_assoc]
/-- Original `peg_sound` (`pegSoundScript.sml:499`): every successful `cmlPEG`
    parse of a nonterminal is a valid `cmlG` tree whose fringe is the input.

    Q27 disclosure: the Lean proof is a strong induction on the encoded measure
    `i0.length * 100 + ntRank N` that dispatches on the nonterminal, one line per
    case, against HOL's `cmlpeg_rules_applied`/`cmlG_applied` bundles. -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "peg_sound"]
theorem peg_sound (N : Sum Nonterminal Nat) (i0 : List (Token × Locs))
    (i : List (Token × Locs))
    (pts : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (eo : Option (Locs × List HolChar))
    (h : PegEval cmlPEG (i0, .nt N id) (.success i pts eo)) :
    ∃ pt : Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs,
      pts = [pt] ∧ Flapjack.Misc.Grammar.treeHead pt = .nt N ∧
      Flapjack.Misc.Grammar.validLptree cmlG pt ∧
      i0.map (Prod.map .tok id) = Flapjack.Misc.Grammar.realFringe pt ++
        i.map (Prod.map .tok id) := by
  have key : ∀ (m : Nat), ∀ (i0 : List (Token × Locs)) (N : Sum Nonterminal Nat),
      i0.length * 100 + ntRank N ≤ m → PegSoundAt N i0 := by
    intro m
    induction m using Nat.strong_induction_on with
| ind m ih =>
        intro i0 N hle i pts eo h
        cases N with
        | inl n =>
            have hbelow : PegSoundBelow (mkNT n) i0 := by
              intro N' i0' hlt
              exact ih (i0'.length * 100 + ntRank N') (Nat.lt_of_lt_of_le hlt hle) i0' N' le_rfl
            cases n with
          | nAddOps => exact pegSound_nAddOps i0 hbelow i pts eo h
          | nAndFDecls => exact pegSound_nAndFDecls i0 hbelow i pts eo h
          | nCompOps => exact pegSound_nCompOps i0 hbelow i pts eo h
          | nConstructorName => exact pegSound_nConstructorName i0 hbelow i pts eo h
          | nDType => exact pegSound_nDType i0 hbelow i pts eo h
          | nDconstructor => exact pegSound_nDconstructor i0 hbelow i pts eo h
          | nDecl => exact pegSound_nDecl i0 hbelow i pts eo h
          | nDecls => exact pegSound_nDecls i0 hbelow i pts eo h
          | nDtypeCons =>
              obtain ⟨r0, rule, -, hlook, -⟩ :=
                (peg_eval_NT_SOME cmlPEG i0 (mkNT .nDtypeCons) id i pts eo).mp h
              have hnone : cmlPEG.rules.lookup (mkNT .nDtypeCons) = none := by
                simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
                  FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
                simp
              rw [hnone] at hlook
              cases hlook
          | nDtypeDecl => exact pegSound_nDtypeDecl i0 hbelow i pts eo h
          | nDtypeDecls =>
              obtain ⟨r0, rule, -, hlook, -⟩ :=
                (peg_eval_NT_SOME cmlPEG i0 (mkNT .nDtypeDecls) id i pts eo).mp h
              have hnone : cmlPEG.rules.lookup (mkNT .nDtypeDecls) = none := by
                simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
                  FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
                simp
              rw [hnone] at hlook
              cases hlook
          | nE => exact pegSound_nE i0 hbelow i pts eo h
          | nEadd => exact pegSound_nEadd i0 hbelow i pts eo h
          | nEapp => exact pegSound_nEapp i0 hbelow i pts eo h
          | nEbase => exact pegSound_nEbase i0 hbelow i pts eo h
          | nEbefore => exact pegSound_nEbefore i0 hbelow i pts eo h
          | nEcomp => exact pegSound_nEcomp i0 hbelow i pts eo h
          | nEhandle => exact pegSound_nEhandle i0 hbelow i pts eo h
          | nElist1 => exact pegSound_nElist1 i0 hbelow i pts eo h
          | nElist2 =>
              obtain ⟨r0, rule, -, hlook, -⟩ :=
                (peg_eval_NT_SOME cmlPEG i0 (mkNT .nElist2) id i pts eo).mp h
              have hnone : cmlPEG.rules.lookup (mkNT .nElist2) = none := by
                simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
                  FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
                simp
              rw [hnone] at hlook
              cases hlook
          | nElistop => exact pegSound_nElistop i0 hbelow i pts eo h
          | nEliteral => exact pegSound_nEliteral i0 hbelow i pts eo h
          | nElogicAND => exact pegSound_nElogicAND i0 hbelow i pts eo h
          | nElogicOR => exact pegSound_nElogicOR i0 hbelow i pts eo h
          | nEmult => exact pegSound_nEmult i0 hbelow i pts eo h
          | nErel => exact pegSound_nErel i0 hbelow i pts eo h
          | nEseq => exact pegSound_nEseq i0 hbelow i pts eo h
          | nEtuple =>
              obtain ⟨r0, rule, -, hlook, -⟩ :=
                (peg_eval_NT_SOME cmlPEG i0 (mkNT .nEtuple) id i pts eo).mp h
              have hnone : cmlPEG.rules.lookup (mkNT .nEtuple) = none := by
                simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
                  FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
                simp
              rw [hnone] at hlook
              cases hlook
          | nEtyped => exact pegSound_nEtyped i0 hbelow i pts eo h
          | nFDecl => exact pegSound_nFDecl i0 hbelow i pts eo h
          | nFQV => exact pegSound_nFQV i0 hbelow i pts eo h
          | nLetDec => exact pegSound_nLetDec i0 hbelow i pts eo h
          | nLetDecs => exact pegSound_nLetDecs i0 hbelow i pts eo h
          | nListOps => exact pegSound_nListOps i0 hbelow i pts eo h
          | nMultOps => exact pegSound_nMultOps i0 hbelow i pts eo h
          | nNonETopLevelDecs => exact pegSound_nNonETopLevelDecs i0 hbelow i pts eo h
          | nOpID => exact pegSound_nOpID i0 hbelow i pts eo h
          | nOptTypEqn => exact pegSound_nOptTypEqn i0 hbelow i pts eo h
          | nOptionalSignatureAscription =>
              exact pegSound_nOptionalSignatureAscription i0 hbelow i pts eo h
          | nPConApp =>
              obtain ⟨r0, rule, -, hlook, -⟩ :=
                (peg_eval_NT_SOME cmlPEG i0 (mkNT .nPConApp) id i pts eo).mp h
              have hnone : cmlPEG.rules.lookup (mkNT .nPConApp) = none := by
                simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
                  FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
                simp
              rw [hnone] at hlook
              cases hlook
          | nPE => exact pegSound_nPE i0 hbelow i pts eo h
          | nPEs => exact pegSound_nPEs i0 hbelow i pts eo h
          | nPEsfx => exact pegSound_nPEsfx i0 hbelow i pts eo h
          | nPTbase => exact pegSound_nPTbase i0 hbelow i pts eo h
          | nPType => exact pegSound_nPType i0 hbelow i pts eo h
          | nPapp => exact pegSound_nPapp i0 hbelow i pts eo h
          | nPas => exact pegSound_nPas i0 hbelow i pts eo h
          | nPattern => exact pegSound_nPattern i0 hbelow i pts eo h
          | nPatternList => exact pegSound_nPatternList i0 hbelow i pts eo h
          | nPbase => exact pegSound_nPbase i0 hbelow i pts eo h
          | nPbaseList1 => exact pegSound_nPbaseList1 i0 hbelow i pts eo h
          | nPcons => exact pegSound_nPcons i0 hbelow i pts eo h
          | nPtuple => exact pegSound_nPtuple i0 hbelow i pts eo h
          | nRelOps => exact pegSound_nRelOps i0 hbelow i pts eo h
          | nSignatureValue => exact pegSound_nSignatureValue i0 hbelow i pts eo h
          | nSpecLine => exact pegSound_nSpecLine i0 hbelow i pts eo h
          | nSpecLineList => exact pegSound_nSpecLineList i0 hbelow i pts eo h
          | nStructName => exact pegSound_nStructName i0 hbelow i pts eo h
          | nStructure => exact pegSound_nStructure i0 hbelow i pts eo h
          | nTbase => exact pegSound_nTbase i0 hbelow i pts eo h
          | nTbaseList => exact pegSound_nTbaseList i0 hbelow i pts eo h
          | nTopLevelDecs => exact pegSound_nTopLevelDecs i0 hbelow i pts eo h
          | nTyOp => exact pegSound_nTyOp i0 hbelow i pts eo h
          | nTyVarList => exact pegSound_nTyVarList i0 hbelow i pts eo h
          | nType => exact pegSound_nType i0 hbelow i pts eo h
          | nTypeAbbrevDec => exact pegSound_nTypeAbbrevDec i0 hbelow i pts eo h
          | nTypeDec => exact pegSound_nTypeDec i0 hbelow i pts eo h
          | nTypeList1 => exact pegSound_nTypeList1 i0 hbelow i pts eo h
          | nTypeList2 => exact pegSound_nTypeList2 i0 hbelow i pts eo h
          | nTypeName => exact pegSound_nTypeName i0 hbelow i pts eo h
          | nTyvarN => exact pegSound_nTyvarN i0 hbelow i pts eo h
          | nUQConstructorName => exact pegSound_nUQConstructorName i0 hbelow i pts eo h
          | nUQTyOp => exact pegSound_nUQTyOp i0 hbelow i pts eo h
          | nV => exact pegSound_nV i0 hbelow i pts eo h
        | inr k =>
            obtain ⟨r0, rule, -, hlook, -⟩ :=
              (peg_eval_NT_SOME cmlPEG i0 (.inr k) id i pts eo).mp h
            have hnone : cmlPEG.rules.lookup (.inr k) = none := by
              simp only [cmlPEG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
                FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
              simp
            rw [hnone] at hlook
            cases hlook
  exact key (i0.length * 100 + ntRank N) i0 N le_rfl i pts eo h

end Flapjack.CakeParser
