module

public import Flapjack.CakeParser.PegCml
public import Flapjack.Misc.PegLaws
public import Flapjack.Misc.GrammarTheory
public import Flapjack.CakeParser.CmlGrammar

@[expose] public section

/-! Counterpart for the pinned original
`cakeml/compiler/parsing/proofs/pegSoundScript.sml`: the `mkNd` tree laws the
PEG soundness proof builds on.  The trees are the reviewed grammar carrier
`Flapjack.Misc.Grammar.ParseTree` at `Locs` locations, `mkNd` is the reviewed
`cakeml/compiler/parsing/cmlPEGScript.sml` definition, and HOL's
`MAP ptree_head subs ∈ G.rules ' N` premise is the reviewed
`∃ productions, G.rules.lookup N = some productions ∧ productions (subs.map treeHead)`
form. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Location
open Flapjack.Misc.Peg

/-- The fringe helper `treesFringe` is `List.flatten` of the children's fringes. -/
theorem treesFringe_eq_flatten {α β loc : Type}
    (trees : List (Flapjack.Misc.Grammar.ParseTree α β loc)) :
    Flapjack.Misc.Grammar.treesFringe trees =
      (trees.map Flapjack.Misc.Grammar.treeFringe).flatten := by
  induction trees with
  | nil => simp [Flapjack.Misc.Grammar.treesFringe]
  | cons tree rest ih => simp [Flapjack.Misc.Grammar.treesFringe, ih]

/-- The location-bearing fringe helper is `List.flatten` of the children's fringes. -/
theorem treesRealFringe_eq_flatten {α β loc : Type}
    (trees : List (Flapjack.Misc.Grammar.ParseTree α β loc)) :
    Flapjack.Misc.Grammar.treesRealFringe trees =
      (trees.map Flapjack.Misc.Grammar.realFringe).flatten := by
  induction trees with
  | nil => simp [Flapjack.Misc.Grammar.treesRealFringe]
  | cons tree rest ih => simp [Flapjack.Misc.Grammar.treesRealFringe, ih]

/-- Original `valid_ptree_mkNd[simp]` (`pegSoundScript.sml:219`). -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "valid_ptree_mkNd"]
theorem validPtree_mkNd {α β : Type} (G : Flapjack.Misc.Grammar.Grammar α β)
    (N : Sum β Nat) (subs : List (Flapjack.Misc.Grammar.ParseTree α β Locs)) :
    Flapjack.Misc.Grammar.validPtree G (mkNd N subs) ↔
      (∃ productions,
          G.rules.lookup N = some productions ∧
            productions (subs.map Flapjack.Misc.Grammar.treeHead)) ∧
        ∀ pt, pt ∈ subs → Flapjack.Misc.Grammar.validPtree G pt := by
  simp [mkNd, Flapjack.Misc.Grammar.validPtree]

/-- Original `ptree_head_mkNd[simp]` (`pegSoundScript.sml:227`). -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "ptree_head_mkNd"]
theorem treeHead_mkNd {α β : Type} (N : Sum β Nat)
    (subs : List (Flapjack.Misc.Grammar.ParseTree α β Locs)) :
    Flapjack.Misc.Grammar.treeHead (mkNd N subs) = .nt N := by
  simp [mkNd, Flapjack.Misc.Grammar.treeHead]

/-- Original `ptree_list_loc_SING[simp]` (`pegSoundScript.sml:234`). -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "ptree_list_loc_SING"]
theorem treeListLoc_singleton {α β : Type} (pt : Flapjack.Misc.Grammar.ParseTree α β Locs) :
    Flapjack.Misc.Grammar.treeListLoc [pt] = Flapjack.Misc.Grammar.treeLoc pt := by
  simp [Flapjack.Misc.Grammar.treeListLoc, Flapjack.Misc.Location.mergeListLocs]

/-- Original `ptree_fringemkNd[simp]` (`pegSoundScript.sml:240`). -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "ptree_fringemkNd"]
theorem treeFringe_mkNd {α β : Type} (N : Sum β Nat)
    (subs : List (Flapjack.Misc.Grammar.ParseTree α β Locs)) :
    Flapjack.Misc.Grammar.treeFringe (mkNd N subs) =
      (subs.map Flapjack.Misc.Grammar.treeFringe).flatten := by
  simp [mkNd, Flapjack.Misc.Grammar.treeFringe, treesFringe_eq_flatten]

/-- Original `valid_locs_mkNd[simp]` (`pegSoundScript.sml:246`). -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "valid_locs_mkNd"]
theorem validLocs_mkNd {α β : Type} (N : Sum β Nat)
    (subs : List (Flapjack.Misc.Grammar.ParseTree α β Locs)) :
    Flapjack.Misc.Grammar.validLocs (mkNd N subs) ↔
      ∀ pt, pt ∈ subs → Flapjack.Misc.Grammar.validLocs pt := by
  simp [mkNd, Flapjack.Misc.Grammar.validLocs]

/-- Original `valid_lptree_mkNd[simp]` (`pegSoundScript.sml:260`). -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "valid_lptree_mkNd"]
theorem validLptree_mkNd {α β : Type} (G : Flapjack.Misc.Grammar.Grammar α β)
    (n : Sum β Nat) (children : List (Flapjack.Misc.Grammar.ParseTree α β Locs)) :
    Flapjack.Misc.Grammar.validLptree G (mkNd n children) ↔
      (∃ productions,
          G.rules.lookup n = some productions ∧
            productions (children.map Flapjack.Misc.Grammar.treeHead)) ∧
        ∀ pt, pt ∈ children → Flapjack.Misc.Grammar.validLptree G pt := by
  simp [Flapjack.Misc.Grammar.validLptree, mkNd, Flapjack.Misc.Grammar.validLocs,
    Flapjack.Misc.Grammar.validPtree]
  constructor
  · rintro ⟨hlocs, hprod, hvalid⟩
    exact ⟨hprod, fun pt hpt => ⟨hlocs pt hpt, hvalid pt hpt⟩⟩
  · rintro ⟨hprod, hall⟩
    exact ⟨fun pt hpt => (hall pt hpt).1, hprod, fun pt hpt => (hall pt hpt).2⟩

/-- Original `real_fringe_mkNd[simp]` (`pegSoundScript.sml:268`). -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "real_fringe_mkNd"]
theorem realFringe_mkNd {α β : Type} (n : Sum β Nat)
    (subs : List (Flapjack.Misc.Grammar.ParseTree α β Locs)) :
    Flapjack.Misc.Grammar.realFringe (mkNd n subs) =
      (subs.map Flapjack.Misc.Grammar.realFringe).flatten := by
  simp [mkNd, Flapjack.Misc.Grammar.realFringe, treesRealFringe_eq_flatten]

/-- Original `mkNd_11[simp]` (`pegSoundScript.sml:288`). -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "mkNd_11"]
theorem mkNd_inj {α β : Type} {n1 n2 : Sum β Nat}
    {sub1 sub2 : List (Flapjack.Misc.Grammar.ParseTree α β Locs)} :
    mkNd n1 sub1 = mkNd n2 sub2 ↔ n1 = n2 ∧ sub1 = sub2 := by
  simp [mkNd]
  rintro rfl _
  rfl

/-- Original `Success_COND_Failure[simp]` (`pegSoundScript.sml:21`): a success
    result never equals either branch of a conditional failure. -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "Success_COND_Failure"]
theorem success_ne_cond_failure {α γ ε : Type} (i : List α) (r : γ) (opt : Option (Locs × ε))
    (P : Bool) (fl1 : Locs) (fe1 : ε) (fl2 : Locs) (fe2 : ε) :
    PegResult.success i r opt ≠ if P then .failure fl1 fe1 else .failure fl2 fe2 := by
  cases P
  all_goals simp

/-- Original `peg_TF` (`pegSoundScript.sml:33`): a successful parse excludes
    every failing parse of the same expression and input. -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "peg_TF"]
theorem peg_tf {α β γ ε : Type} (G : Peg α β γ ε) (i : List (α × Locs))
    (e : PegSym α β γ ε) (fl : Locs) (fe : ε) :
    (∃ i' r eopt, PegEval G (i, e) (.success i' r eopt)) →
      ¬ PegEval G (i, e) (.failure fl fe) := by
  rintro ⟨i', r, eopt, hs⟩ hf
  have hiff := (peg_deterministic G).1 i e (.failure fl fe) hf (.success i' r eopt)
  have heq := hiff.mp hs
  simp at heq

/-- Original `peg_FT` (`pegSoundScript.sml:40`): a failing parse excludes
    every successful parse of the same expression and input. -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "peg_FT"]
theorem peg_ft {α β γ ε : Type} (G : Peg α β γ ε) (i : List (α × Locs))
    (e : PegSym α β γ ε) (i' : List (α × Locs)) (r : γ) (eopt : Option (Locs × ε)) :
    (∃ fl fe, PegEval G (i, e) (.failure fl fe)) →
      ¬ PegEval G (i, e) (.success i' r eopt) := by
  rintro ⟨fl, fe, hf⟩ hs
  have hiff := (peg_deterministic G).1 i e (.failure fl fe) hf (.success i' r eopt)
  have heq := hiff.mp hs
  simp at heq

/-- Original `peg_eval_rpt_never_NONE[simp]` (`pegSoundScript.sml:207`): a
    repetition always succeeds, so it never has a failing result. -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "peg_eval_rpt_never_NONE"]
theorem pegEval_rpt_never_none {α β γ ε : Type} (G : Peg α β γ ε)
    (i : List (α × Locs)) (sym : PegSym α β γ ε) (f : List γ → γ) (fl : Locs) (fe : ε) :
    ¬ PegEval G (i, .rpt sym f) (.failure fl fe) := by
  intro h
  cases h

/-- Original `peg_eval_seql_NIL[simp]` (`pegSoundScript.sml:66`): sequencing an
    empty list of expressions matches nothing and succeeds with `f []`. -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "peg_eval_seql_NIL"]
theorem pegEval_seql_nil {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (i0 : List (α × Locs)) (f : List δ → List δ)
    (x : PegResult (List (α × Locs)) (List δ) ε) :
    PegEval G (i0, seqlCml ([] : List (PegSym α β (List δ) ε)) f) x ↔
      x = .success i0 (f []) none := by
  simp only [seqlCml, pegfCml, List.foldr_nil]
  constructor
  · rintro h
    cases h with
    | seqSuccess e1 e2 s0 s1 s2 c1 c2 g eo1 eo2 h1 h2 =>
      rw [peg_eval_empty] at h1 h2
      cases h1
      cases h2
      rfl
    | seqFail1 e1 e2 s0 g fl fe h1 =>
      rw [peg_eval_empty] at h1
      simp at h1
    | seqFail2 e1 e2 g s0 eo s1 c1 fl fe h1 h2 =>
      rw [peg_eval_empty] at h1 h2
      simp at h2
  · rintro rfl
    exact PegEval.seqSuccess (.empty []) (.empty []) i0 i0 i0 [] [] (fun l1 _ => f l1)
      none none (PegEval.empty i0 []) (PegEval.empty i0 [])

/-- Original `MAP_TK_11[simp]` (`pegSoundScript.sml:376`): pairing a terminal
    list with `TOK` is injective at the `token`/`MMLnonT` instance. -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "MAP_TK_11"]
theorem map_tok_inj (x y : List Token) :
    (x.map (Flapjack.Misc.Grammar.Symbol.tok (β := Nonterminal))) =
        (y.map (Flapjack.Misc.Grammar.Symbol.tok (β := Nonterminal))) ↔ x = y := by
  revert y
  induction x with
  | nil =>
    intro y
    cases y
    all_goals simp
  | cons a x ih =>
    intro y
    cases y with
    | nil => simp
    | cons b y =>
      simp only [List.map_cons] at *
      constructor
      · intro h
        simp only [List.cons.injEq] at h
        obtain ⟨h1, h2⟩ := h
        have hab : a = b := (Flapjack.Misc.Grammar.Symbol.tok.injEq a b).mp h1
        subst hab
        rw [ih] at h2
        subst h2
        rfl
      · intro h
        cases h
        simp

/-- Original `peg_eval_choicel_SING` (`pegSoundScript.sml:100`): HOL states the
    conjunction of the two `SIMP_CONV`-normalised `choicel [sym]` laws. -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "peg_eval_choicel_SING"]
theorem peg_eval_choicel_SING {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (i0 : List (α × Locs)) (sym : PegSym α β (List δ) ε) (i : List (α × Locs))
    (r : List δ) (eo : Option (Locs × ε)) (fl : Locs) (fe : ε) :
    (PegEval G (i0, choicel [sym]) (.success i r eo) ↔
        PegEval G (i0, sym) (.success i r eo)) ∧
      (PegEval G (i0, choicel [sym]) (.failure fl fe) ↔
        ∃ fl1 fe1, PegEval G (i0, sym) (.failure fl1 fe1) ∧
          (.failure fl fe : PegResult (List (α × Locs)) (List δ) ε) =
            (fun p => .failure p.1 p.2) (maxErr (fl1, fe1) (sloc i0, G.notFail))) := by
  constructor
  · simp [peg_eval_choicel_CONS, peg_eval_choicel_NIL]
    constructor
    · rintro ⟨y, hy, h⟩
      cases y with
      | success i' r' eo' =>
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact hy
      | failure fl1 fe1 => simp at h
    · intro h
      exact ⟨.success i r eo, h, by simp⟩
  · simp [peg_eval_choicel_CONS, peg_eval_choicel_NIL]
    constructor
    · rintro ⟨y, hy, h⟩
      cases y with
      | success i' r' eo' => simp at h
      | failure fl1 fe1 => exact ⟨fl1, fe1, hy, h⟩
    · rintro ⟨fl1, fe1, h1, h2⟩
      exact ⟨.failure fl1 fe1, h1, h2⟩

/-- The `tokSymP` guard decomposes into a `SymbolT` head satisfying `P`. -/
theorem tokSymP_head {P : Flapjack.Basis.Pure.MlString.MlString → Bool} {t : Token} :
    ((destSymbolT t).bind (fun s => if P s = true then some () else none) = some ()) ↔
      ∃ s, t = Token.symbolT s ∧ P s = true := by
  cases t
  all_goals simp [destSymbolT]

/-- Original `peg_eval_tokSymP[simp]` (`pegSoundScript.sml:120`): a `tokSymP`
    match succeeds exactly on a `SymbolT s` head satisfying `P`.  HOL's
    `tokSymP` is polymorphic in the grammar nonterminal and the parsetree
    nonterminal separately; the reviewed `tokSymP` shares one `β`, so this is
    stated at that shared instance, as `peg0_tokSymP` is. -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "peg_eval_tokSymP"]
theorem peg_eval_tokSymP {β ε : Type}
    (G : Peg Token β (List (Flapjack.Misc.Grammar.ParseTree Token β Locs)) ε)
    (i0 : List (Token × Locs)) (P : Flapjack.Basis.Pure.MlString.MlString → Bool)
    (i : List (Token × Locs)) (r : List (Flapjack.Misc.Grammar.ParseTree Token β Locs))
    (eo : Option (Locs × ε)) :
    PegEval G (i0, tokSymP P) (.success i r eo) ↔
      ∃ h s, h.1 = Token.symbolT s ∧ P s = true ∧ i0 = h :: i ∧
        r = mktokLf h ∧ eo = none := by
  constructor
  · intro h
    cases h with
    | tokSuccess e t P' f hP =>
      rw [decide_eq_true_eq] at hP
      obtain ⟨s, h1, hP'⟩ := tokSymP_head.mp hP
      exact ⟨e, s, h1, hP', rfl, rfl, rfl⟩
  · rintro ⟨⟨t1, t2⟩, s, h1, hP, h2, h3, h4⟩
    subst h1 h2 h3 h4
    exact PegEval.tokSuccess (Token.symbolT s, t2) i _ _
      (by simp [destSymbolT, hP])

open Classical in
/-- Original `pegsym_to_sym_def` (`pegSoundScript.sml:213`): the first-set
    contribution of a single PEG expression.  HOL's `f = mktokLf` compares
    functions extensionally, so the definition is `noncomputable` with the
    classical decidability instance. -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "pegsym_to_sym_def"]
noncomputable def pegsymToSym {ε : Type} :
    PegSym Token Nonterminal
        (List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs)) ε →
      Set (Flapjack.Misc.Grammar.Symbol Token Nonterminal)
  | .tok P f =>
      if f = mktokLf then Flapjack.Misc.Grammar.Symbol.tok '' {t | P t = true} else ∅
  | .nt N _ => {.nt N}
  | _ => ∅

/-- Original `length_no_greater` (`pegSoundScript.sml:369`): a successful parse
    never lengthens its input. -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "length_no_greater"]
theorem length_no_greater {α β γ ε : Type} (G : Peg α β γ ε)
    (i0 : List (α × Locs)) (sym : PegSym α β γ ε) (i : List (α × Locs)) (r : γ)
    (eo : Option (Locs × ε)) (h : PegEval G (i0, sym) (.success i r eo)) :
    i.length ≤ i0.length := by
  rcases peg_eval_suffix_cons G i0 sym i r eo h with rfl | ⟨_, hlt⟩
  · exact Nat.le_refl _
  · exact Nat.le_of_lt hlt

/-- Original `not_peg0_LENGTH_decreases` (`pegSoundScript.sml:109`): a
    non-nullable expression cannot succeed without consuming input. -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "not_peg0_LENGTH_decreases"]
theorem not_peg0_LENGTH_decreases {α β γ ε : Type} (G : Peg α β γ ε)
    (s : PegSym α β γ ε) (i0 : List (α × Locs)) (i : List (α × Locs)) (r : γ)
    (eo : Option (Locs × ε)) (h0 : ¬ Peg0 G s)
    (h : PegEval G (i0, s) (.success i r eo)) :
    i.length < i0.length := by
  rcases peg_eval_suffix_cons G i0 s i r eo h with rfl | ⟨_, hlt⟩
  · exact absurd ((lemma4_1a G).1.1 i0 s r eo h) h0
  · exact hlt

/-- Original `ptree_head_NT_mkNd` (`pegSoundScript.sml:275`): a valid tree whose
    head is the nonterminal `n` is a `mkNd` node at `n`. HOL keeps the unused
    `real_fringe pt = MAP (TK ## I) pf` premise, which this port retains; `TK ## I`
    is `Prod.map Symbol.tok id` and `NN n` is `.nt (mkNT n)`. -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "ptree_head_NT_mkNd"]
theorem treeHead_nt_mkNode (pt : Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs)
    (n : Nonterminal) (pf : List (Token × Locs))
    (h : Flapjack.Misc.Grammar.treeHead pt = .nt (mkNT n) ∧
      Flapjack.Misc.Grammar.validLptree cmlG pt ∧
      Flapjack.Misc.Grammar.realFringe pt = pf.map (Prod.map .tok id)) :
    ∃ subs, pt = mkNd (mkNT n) subs := by
  obtain ⟨hhead, hlocs, hfringe⟩ := h
  cases pt with
  | leaf p =>
    obtain ⟨sym, loc⟩ := p
    cases sym with
    | tok tk => simp [Flapjack.Misc.Grammar.treeHead] at hhead
    | nt aux =>
      have hlen : pf.length = 1 := by
        have hl := congrArg List.length hfringe
        simpa [Flapjack.Misc.Grammar.realFringe] using hl.symm
      obtain ⟨q, hq⟩ : ∃ q, pf = [q] := by
        cases pf with
        | nil => simp at hlen
        | cons a as =>
          cases as with
          | nil => exact ⟨a, rfl⟩
          | cons b bs => simp at hlen
      rw [hq] at hfringe
      simp [Flapjack.Misc.Grammar.realFringe, Prod.map] at hfringe
  | node p subs =>
    obtain ⟨n', l⟩ := p
    simp only [Flapjack.Misc.Grammar.validLptree, Flapjack.Misc.Grammar.validLocs] at hlocs
    obtain ⟨hl, -⟩ := hlocs.1
    have hn : n' = mkNT n := by
      simpa [Flapjack.Misc.Grammar.treeHead] using hhead
    exact ⟨subs, by simp [mkNd, hn, hl]⟩

/-- Original `FADISJ_EQ_IMP'[simp,local]` (`pegSoundScript.sml:127`): moving a
    universal disjunct across the disjunction yields the same implication. -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "FADISJ_EQ_IMP'"]
theorem fadisjEqImp {α : Type} (P : α → Prop) (Q : Prop) :
    ((∀ x, P x) ∨ Q ↔ ∀ x, ¬ P x → Q) ∧
      (Q ∨ (∀ x, P x) ↔ ∀ x, ¬ P x → Q) := by
  constructor
  · constructor
    · rintro (h | hq)
      · intro x hpx
        exact absurd (h x) hpx
      · intro _ hq'; exact hq
    · intro h
      by_cases hP : ∀ x, P x
      · exact Or.inl hP
      · push Not at hP
        obtain ⟨x, hx⟩ := hP
        exact Or.inr (h x hx)
  · constructor
    · rintro (hq | h)
      · intro _ hq'; exact hq
      · intro x hpx
        exact absurd (h x) hpx
    · intro h
      by_cases hP : ∀ x, P x
      · exact Or.inr hP
      · push Not at hP
        obtain ⟨x, hx⟩ := hP
        exact Or.inl (h x hx)

/-- Original `pmap_EQ_pair[simp,local]` (`pegSoundScript.sml:484`): inverting
    the pair map on a result pair. -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "pmap_EQ_pair"]
theorem pmapEqPair {α β γ δ : Type} (f : α → γ) (g : β → δ) (p : α × β)
    (a : γ) (b : δ) :
    Prod.map f g p = (a, b) ↔ ∃ c d, p = (c, d) ∧ f c = a ∧ g d = b := by
  cases p with
  | mk c d =>
    constructor
    · intro h
      injection h with h1 h2
      exact ⟨c, d, rfl, h1, h2⟩
    · rintro ⟨c', d', h, h1, h2⟩
      cases h
      exact Prod.ext h1 h2

/-- Original `pair_EQ_components[simp,local]` (`pegSoundScript.sml:490`):
    reconstructing a pair from one component and the other projection. -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "pair_EQ_components"]
theorem pairEqComponents {α β : Type} (p : α × β) (x : α) (y : β) :
    (p = (x, p.2) ↔ p.1 = x) ∧
      ((x, p.2) = p ↔ p.1 = x) ∧
      (p = (p.1, y) ↔ p.2 = y) ∧
      ((p.1, y) = p ↔ p.2 = y) := by
  cases p with
  | mk a b =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · constructor
      · intro h
        exact (Prod.mk.inj h).1
      · intro h
        exact Prod.ext h rfl
    · constructor
      · intro h
        exact (Prod.mk.inj h).1.symm
      · intro h
        exact Prod.ext h.symm rfl
    · constructor
      · intro h
        exact (Prod.mk.inj h).2
      · intro h
        exact Prod.ext rfl h
    · constructor
      · intro h
        exact (Prod.mk.inj h).2.symm
      · intro h
        exact Prod.ext rfl h.symm

end Flapjack.CakeParser
