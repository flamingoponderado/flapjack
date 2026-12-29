module

public import Flapjack.CakeParser.PegCmlGrammar
public import Flapjack.CakeParser.PegCmlRules
public import Flapjack.Misc.PegLaws

@[expose] public section

/-! Counterpart for the wrong-token lemmas of the pinned original
`cakeml/compiler/parsing/proofs/pegSoundScript.sml`: each rule of `cmlPEG`
accepts only inputs whose head token is in a fixed set, so a head token outside
that set cannot start a successful parse of the nonterminal.  HOL proves them by
`simp[Once peg_eval_cases, cmlpeg_rules_applied, …]`; here the `cmlPEG` rule
table is read with per-nonterminal lookup lemmas and the `seqlCml`/`choicelCml`
chains are walked with the reviewed `peg_eval_*` laws.  The `seql` decomposition
laws (`peg_eval_seql_CONS`, `seql_cons`, `seql_cons_SOME`) and the `try` law live
here too, built from the raw `FOLDR` chain behind `seqlCml`.  HOL's `tk : token # locs`
head token is kept as one pair variable. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Location
open Flapjack.Misc.Peg

/-! ## Generic helpers -/

/-- A successful `seqlCml` needs its head expression to succeed. -/
theorem pegEval_seqlCml_head {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (a : PegSym α β (List δ) ε) (rest : List (PegSym α β (List δ) ε))
    (f : List δ → List δ) (i0 : List (α × Locs)) (i : List (α × Locs)) (r : List δ)
    (eo : Option (Locs × ε))
    (h : PegEval G (i0, seqlCml (a :: rest) f) (.success i r eo)) :
    ∃ i1 r1 eo1, PegEval G (i0, a) (.success i1 r1 eo1) := by
  simp only [seqlCml, pegfCml, List.foldr_cons] at h
  rw [peg_eval_seq_SOME] at h
  obtain ⟨i1, r1, r2, eo1, h1, -⟩ := h
  rw [peg_eval_seq_SOME] at h1
  obtain ⟨i2, r1', r2', eo1', h2, -⟩ := h1
  exact ⟨i2, r1', eo1', h2⟩

/-- A successful `pegfCml` needs its argument expression to succeed. -/
theorem pegEval_pegfCml_head {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (a : PegSym α β (List δ) ε) (f : List δ → List δ)
    (i0 : List (α × Locs)) (i : List (α × Locs)) (r : List δ) (eo : Option (Locs × ε))
    (h : PegEval G (i0, pegfCml a f) (.success i r eo)) :
    ∃ i1 r1 eo1, PegEval G (i0, a) (.success i1 r1 eo1) := by
  simp only [pegfCml] at h
  rw [peg_eval_seq_SOME] at h
  obtain ⟨i1, r1, r2, eo1, h1, -⟩ := h
  exact ⟨i1, r1, eo1, h1⟩

/-- The empty-list branch of `choicelCml` never succeeds. -/
theorem pegEval_notEmpty_fail {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (i0 : List (α × Locs)) (i : List (α × Locs)) (r : List δ) (eo : Option (Locs × ε)) :
    ¬ PegEval G (i0, .not (.empty ([] : List δ)) []) (.success i r eo) := by
  intro h
  cases h with
  | notSuccess e s c fr hpe hf =>
    rw [peg_eval_empty] at hpe
    rw [hpe] at hf
    simp [isFailure] at hf

/-- A successful choice comes from one of its two branches. -/
theorem pegEval_choice_success {α β γ ε : Type} (G : Peg α β γ ε)
    (i0 : List (α × Locs)) (s1 s2 : PegSym α β γ ε) (f : Sum γ γ → γ)
    (i : List (α × Locs)) (r : γ) (eo : Option (Locs × ε))
    (h : PegEval G (i0, .choice s1 s2 f) (.success i r eo)) :
    (∃ i1 r1 eo1, PegEval G (i0, s1) (.success i1 r1 eo1)) ∨
      ∃ i1 r1 eo1, PegEval G (i0, s2) (.success i1 r1 eo1) := by
  cases h with
  | choiceSuccess1 _ _ _ _ _ _ _ h1 => exact Or.inl ⟨_, _, _, h1⟩
  | choiceSuccess2 _ _ _ _ _ _ _ _ _ h1 h2 => exact Or.inr ⟨_, _, _, h2⟩

/-- A successful `choicelCml` comes from one of its listed expressions. -/
theorem pegEval_choicelCml_success {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (l : List (PegSym α β (List δ) ε)) (i0 : List (α × Locs)) (i : List (α × Locs))
    (r : List δ) (eo : Option (Locs × ε))
    (h : PegEval G (i0, choicelCml l) (.success i r eo)) :
    ∃ a ∈ l, ∃ i1 r1 eo1, PegEval G (i0, a) (.success i1 r1 eo1) := by
  revert i0 i r eo
  induction l with
  | nil =>
    intro i0 i r eo h
    simp only [choicelCml] at h
    exact absurd h (pegEval_notEmpty_fail G i0 i r eo)
  | cons a t ih =>
    intro i0 i r eo h
    simp only [choicelCml] at h
    rcases pegEval_choice_success G i0 a (choicelCml t) _ i r eo h with
      ⟨i1, r1, eo1, ha⟩ | ⟨i1, r1, eo1, ht⟩
    · exact ⟨a, List.mem_cons_self .., i1, r1, eo1, ha⟩
    · obtain ⟨b, hb, i2, r2, eo2, hb'⟩ := ih i0 i1 r1 eo1 ht
      exact ⟨b, List.mem_cons_of_mem _ hb, i2, r2, eo2, hb'⟩

/-- A successful `tokeq t` forces the head token to be `t`. -/
theorem pegEval_tokeq_head {β ε : Type}
    (G : Peg Token β (List (Flapjack.Misc.Grammar.ParseTree Token β Locs)) ε)
    (t : Token) (tk : Token × Locs) (i : List (Token × Locs)) (i' : List (Token × Locs))
    (r : List (Flapjack.Misc.Grammar.ParseTree Token β Locs)) (eo : Option (Locs × ε))
    (h : PegEval G (tk :: i, tokeq t) (.success i' r eo)) : tk.1 = t := by
  rw [tokeq, peg_eval_tok_SOME] at h
  obtain ⟨hh, ll, hP, hi0, -, -⟩ := h
  simp at hP
  have htk : tk = (hh, ll) := (List.cons.injEq _ _ _ _).mp hi0 |>.1
  exact congrArg Prod.fst htk |>.trans hP

/-- A successful `.tok P f` needs `P` on the head token. -/
theorem pegEval_tok_head {α β γ ε : Type} (G : Peg α β γ ε)
    (P : α → Bool) (f : α × Locs → γ) (tk : α × Locs) (i : List (α × Locs))
    (i' : List (α × Locs)) (r : γ) (eo : Option (Locs × ε))
    (h : PegEval G (tk :: i, .tok P f) (.success i' r eo)) : P tk.1 = true := by
  rw [peg_eval_tok_SOME] at h
  obtain ⟨hh, ll, hP, hi0, -, -⟩ := h
  have htk : tk = (hh, ll) := (List.cons.injEq _ _ _ _).mp hi0 |>.1
  rw [congrArg Prod.fst htk]
  exact hP

/-! ## Token-destructor characterisations -/

theorem destAlphaT_eq (t : Token) (s : Flapjack.Basis.Pure.MlString.MlString) :
    destAlphaT t = some s ↔ t = .alphaT s := by
  cases t
  all_goals simp [destAlphaT]

theorem destAlphaT_none (t : Token) : destAlphaT t = none ↔ ∀ s, t ≠ .alphaT s := by
  cases t
  all_goals simp [destAlphaT]

theorem destSymbolT_eq (t : Token) (s : Flapjack.Basis.Pure.MlString.MlString) :
    destSymbolT t = some s ↔ t = .symbolT s := by
  cases t
  all_goals simp [destSymbolT]

theorem destSymbolT_none (t : Token) : destSymbolT t = none ↔ ∀ s, t ≠ .symbolT s := by
  cases t
  all_goals simp [destSymbolT]

theorem destLongidT_eq (t : Token) (p : Path × Flapjack.Basis.Pure.MlString.MlString) :
    destLongidT t = some p ↔ t = .longidT p.1 p.2 := by
  cases t
  all_goals simp [destLongidT, Prod.ext_iff]

theorem destLongidT_none (t : Token) :
    destLongidT t = none ↔ ∀ s1 s2, t ≠ .longidT s1 s2 := by
  cases t
  all_goals simp [destLongidT]

theorem isAlphaT_eq_true (t : Token) : isAlphaT t = true ↔ ∃ s, t = .alphaT s := by
  cases t
  all_goals simp [isAlphaT]

theorem isLongidT_eq_true (t : Token) : isLongidT t = true ↔ ∃ s1 s2, t = .longidT s1 s2 := by
  cases t
  all_goals simp [isLongidT]

theorem isAlphaSym_eq_true (t : Token) :
    isAlphaSym t = true ↔ (∃ s, t = .alphaT s) ∨ ∃ s, t = .symbolT s := by
  cases t
  all_goals simp [isAlphaSym]

theorem destAlphaT_bind_some (t : Token)
    (g : Flapjack.Basis.Pure.MlString.MlString → Option Unit) :
    (destAlphaT t).bind g = some () → ∃ s, t = .alphaT s := by
  cases h : destAlphaT t with
  | none =>
    intro hc
    simp at hc
  | some s =>
    intro _
    exact ⟨s, (destAlphaT_eq t s).mp h⟩

theorem destSymbolT_bind_some (t : Token)
    (g : Flapjack.Basis.Pure.MlString.MlString → Option Unit) :
    (destSymbolT t).bind g = some () → ∃ s, t = .symbolT s := by
  cases h : destSymbolT t with
  | none =>
    intro hc
    simp at hc
  | some s =>
    intro _
    exact ⟨s, (destSymbolT_eq t s).mp h⟩

theorem destLongidT_bind_some (t : Token)
    (g : Path × Flapjack.Basis.Pure.MlString.MlString → Option Unit) :
    (destLongidT t).bind g = some () → ∃ s1 s2, t = .longidT s1 s2 := by
  cases h : destLongidT t with
  | none =>
    intro hc
    simp at hc
  | some p =>
    intro _
    exact ⟨p.1, p.2, (destLongidT_eq t p).mp h⟩

/-! ## Rule-body failures -/

/-- The `nUQConstructorName` rule body rejects any non-`AlphaT` head. -/
theorem pegUQConstructorName_fail (tk : Token × Locs) (i : List (Token × Locs))
    (i' : List (Token × Locs)) (r : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (eo : Option (Locs × (List Flapjack.Basis.Pure.MlString.HolChar)))
    (h : ∀ s, tk.1 ≠ Token.alphaT s) :
    ¬ PegEval cmlPEG
        (tk :: i, pegUQConstructorName (ε := (List Flapjack.Basis.Pure.MlString.HolChar)))
      (.success i' r eo) := by
  intro hpe
  rw [pegUQConstructorName, peg_eval_tok_SOME] at hpe
  obtain ⟨hh, ll, hP, hi0, -, -⟩ := hpe
  have htk : tk = (hh, ll) := (List.cons.injEq _ _ _ _).mp hi0 |>.1
  have ht1 : tk.1 = hh := congrArg Prod.fst htk
  have hne : ∀ s, hh ≠ Token.alphaT s := by
    intro s hs
    exact h s (ht1.trans hs)
  have hd : destAlphaT hh = none := (destAlphaT_none hh).mpr hne
  rw [hd] at hP
  simp at hP

/-- The `nV` rule body rejects heads that are neither `AlphaT` nor `SymbolT`. -/
theorem pegV_fail (tk : Token × Locs) (i : List (Token × Locs))
    (i' : List (Token × Locs)) (r : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (eo : Option (Locs × (List Flapjack.Basis.Pure.MlString.HolChar)))
    (h1 : ∀ s, tk.1 ≠ Token.alphaT s) (h2 : ∀ s, tk.1 ≠ Token.symbolT s) :
    ¬ PegEval cmlPEG (tk :: i, pegV (ε := (List Flapjack.Basis.Pure.MlString.HolChar)))
      (.success i' r eo) := by
  intro hpe
  rw [pegV] at hpe
  obtain ⟨a, ha, i1, r1, eo1, hb⟩ := pegEval_choicelCml_success cmlPEG _ _ _ _ _ hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · have hP := pegEval_tok_head cmlPEG _ _ tk i i1 r1 eo1 hb
    obtain ⟨s, hs⟩ := destAlphaT_bind_some tk.1 _ (by simpa using hP)
    exact h1 s hs
  · obtain ⟨i2, r2, eo2, h2'⟩ := pegEval_pegfCml_head cmlPEG _ _ _ _ _ _ hb
    rw [tokSymP, peg_eval_tok_SOME] at h2'
    obtain ⟨hh, ll, hP, hi0, -, -⟩ := h2'
    have htk : tk = (hh, ll) := (List.cons.injEq _ _ _ _).mp hi0 |>.1
    have ht1 : tk.1 = hh := congrArg Prod.fst htk
    obtain ⟨s, hs⟩ := destSymbolT_bind_some hh _ (by simpa using hP)
    exact h2 s (ht1.trans hs)

/-! ## The wrong-token lemmas -/

/-- Original `peg_eval_TypeDec_wrongtok` (`pegSoundScript.sml:134`). -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "peg_eval_TypeDec_wrongtok"]
theorem pegEval_typeDec_wrongtok (tk : Token × Locs) (i : List (Token × Locs))
    (f : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs) →
         List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (i' : List (Token × Locs)) (r : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (eo : Option (Locs × (List Flapjack.Basis.Pure.MlString.HolChar)))
    (h : tk.1 ≠ Token.datatypeT) :
    ¬ PegEval cmlPEG (tk :: i, .nt (mkNT .nTypeDec) f) (.success i' r eo) := by
  intro hE
  rw [peg_eval_NT] at hE
  obtain ⟨r0, hr, rule, hlook, hpe⟩ := hE
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty] at hlook
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL] at hlook
  subst hlook
  obtain ⟨x0, hr0, -⟩ := (resultmap_eq_success f r0 i' r eo).mp hr.symm
  rw [hr0] at hpe
  simp only [pegTypeDec] at hpe
  rw [peg_eval_seq_SOME] at hpe
  obtain ⟨i1, r1, r2, eo1, h1, -⟩ := hpe
  exact h (pegEval_tokeq_head cmlPEG Token.datatypeT tk i i1 r1 eo1 h1)

/-- Original `peg_eval_TypeAbbrevDec_wrongtok` (`pegSoundScript.sml:143`). -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "peg_eval_TypeAbbrevDec_wrongtok"]
theorem pegEval_typeAbbrevDec_wrongtok (tk : Token × Locs) (i : List (Token × Locs))
    (f : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs) →
         List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (i' : List (Token × Locs)) (r : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (eo : Option (Locs × (List Flapjack.Basis.Pure.MlString.HolChar))) (h : tk.1 ≠ Token.typeT) :
    ¬ PegEval cmlPEG (tk :: i, .nt (mkNT .nTypeAbbrevDec) f) (.success i' r eo) := by
  intro hE
  rw [peg_eval_NT] at hE
  obtain ⟨r0, hr, rule, hlook, hpe⟩ := hE
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty] at hlook
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL] at hlook
  subst hlook
  obtain ⟨x0, hr0, -⟩ := (resultmap_eq_success f r0 i' r eo).mp hr.symm
  rw [hr0] at hpe
  obtain ⟨i1, r1, eo1, h1⟩ := pegEval_seqlCml_head cmlPEG _ _ _ _ _ _ _ hpe
  exact h (pegEval_tokeq_head cmlPEG Token.typeT tk i i1 r1 eo1 h1)

/-- Original `peg_eval_Structure_wrongtok` (`pegSoundScript.sml:151`). -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "peg_eval_Structure_wrongtok"]
theorem pegEval_structure_wrongtok (tk : Token × Locs) (i : List (Token × Locs))
    (f : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs) →
         List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (i' : List (Token × Locs)) (r : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (eo : Option (Locs × (List Flapjack.Basis.Pure.MlString.HolChar)))
    (h : tk.1 ≠ Token.structureT) :
    ¬ PegEval cmlPEG (tk :: i, .nt (mkNT .nStructure) f) (.success i' r eo) := by
  intro hE
  rw [peg_eval_NT] at hE
  obtain ⟨r0, hr, rule, hlook, hpe⟩ := hE
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty] at hlook
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL] at hlook
  subst hlook
  obtain ⟨x0, hr0, -⟩ := (resultmap_eq_success f r0 i' r eo).mp hr.symm
  rw [hr0] at hpe
  obtain ⟨i1, r1, eo1, h1⟩ := pegEval_seqlCml_head cmlPEG _ _ _ _ _ _ _ hpe
  exact h (pegEval_tokeq_head cmlPEG Token.structureT tk i i1 r1 eo1 h1)

/-- Original `peg_eval_LetDec_wrongtok` (`pegSoundScript.sml:161`). -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "peg_eval_LetDec_wrongtok"]
theorem pegEval_letDec_wrongtok (tk : Token × Locs) (i : List (Token × Locs))
    (f : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs) →
         List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (i' : List (Token × Locs)) (r : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (eo : Option (Locs × (List Flapjack.Basis.Pure.MlString.HolChar)))
    (h : tk.1 = Token.semicolonT) :
    ¬ PegEval cmlPEG (tk :: i, .nt (mkNT .nLetDec) f) (.success i' r eo) := by
  intro hE
  rw [peg_eval_NT] at hE
  obtain ⟨r0, hr, rule, hlook, hpe⟩ := hE
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty] at hlook
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL] at hlook
  subst hlook
  obtain ⟨x0, hr0, -⟩ := (resultmap_eq_success f r0 i' r eo).mp hr.symm
  rw [hr0] at hpe
  obtain ⟨a, ha, i1, r1, eo1, h1⟩ := pegEval_choicelCml_success cmlPEG _ _ _ _ _ hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · obtain ⟨i2, r2, eo2, h2⟩ := pegEval_seqlCml_head cmlPEG _ _ _ _ _ _ _ h1
    exact absurd (h.symm.trans (pegEval_tokeq_head cmlPEG Token.valT tk i i2 r2 eo2 h2))
      (fun he => by cases he)
  · obtain ⟨i2, r2, eo2, h2⟩ := pegEval_seqlCml_head cmlPEG _ _ _ _ _ _ _ h1
    exact absurd (h.symm.trans (pegEval_tokeq_head cmlPEG Token.funT tk i i2 r2 eo2 h2))
      (fun he => by cases he)

/-- Original `peg_eval_nUQConstructor_wrongtok` (`pegSoundScript.sml:171`). -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "peg_eval_nUQConstructor_wrongtok"]
theorem pegEval_nUQConstructorName_wrongtok (tk : Token × Locs) (i : List (Token × Locs))
    (f : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs) →
         List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (i' : List (Token × Locs)) (r : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (eo : Option (Locs × (List Flapjack.Basis.Pure.MlString.HolChar)))
    (h : ∀ s, tk.1 ≠ Token.alphaT s) :
    ¬ PegEval cmlPEG (tk :: i, .nt (mkNT .nUQConstructorName) f) (.success i' r eo) := by
  intro hE
  rw [peg_eval_NT] at hE
  obtain ⟨r0, hr, rule, hlook, hpe⟩ := hE
  rw [cmlPEG_rules_nUQConstructorName] at hlook
  simp only [Option.some.injEq] at hlook
  subst hlook
  obtain ⟨x0, hr0, -⟩ := (resultmap_eq_success f r0 i' r eo).mp hr.symm
  rw [hr0] at hpe
  exact pegUQConstructorName_fail tk i i' x0 eo h hpe

/-- Original `peg_eval_nConstructor_wrongtok` (`pegSoundScript.sml:179`). -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "peg_eval_nConstructor_wrongtok"]
theorem pegEval_nConstructorName_wrongtok (tk : Token × Locs) (i : List (Token × Locs))
    (f : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs) →
         List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (i' : List (Token × Locs)) (r : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (eo : Option (Locs × (List Flapjack.Basis.Pure.MlString.HolChar)))
    (h : (∀ s, tk.1 ≠ Token.alphaT s) ∧ (∀ s1 s2, tk.1 ≠ Token.longidT s1 s2)) :
    ¬ PegEval cmlPEG (tk :: i, .nt (mkNT .nConstructorName) f) (.success i' r eo) := by
  obtain ⟨h1, h2⟩ := h
  intro hE
  rw [peg_eval_NT] at hE
  obtain ⟨r0, hr, rule, hlook, hpe⟩ := hE
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty] at hlook
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL] at hlook
  subst hlook
  obtain ⟨x0, hr0, -⟩ := (resultmap_eq_success f r0 i' r eo).mp hr.symm
  rw [hr0] at hpe
  obtain ⟨a, ha, i1, r1, eo1, hb⟩ := pegEval_choicelCml_success cmlPEG _ _ _ _ _ hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · obtain ⟨i2, r2, eo2, h2'⟩ := pegEval_pegfCml_head cmlPEG _ _ _ _ _ _ hb
    rw [pnt, peg_eval_NT] at h2'
    obtain ⟨r3, hr3, rule3, hlook3, h3'⟩ := h2'
    rw [cmlPEG_rules_nUQConstructorName] at hlook3
    simp only [Option.some.injEq] at hlook3
    subst hlook3
    obtain ⟨x3, hr3', -⟩ := (resultmap_eq_success id r3 i2 r2 eo2).mp hr3.symm
    rw [hr3'] at h3'
    exact pegUQConstructorName_fail tk i i2 x3 eo2 h1 h3'
  · have hP := pegEval_tok_head cmlPEG _ _ tk i i1 r1 eo1 hb
    obtain ⟨s1, s2, hs⟩ := destLongidT_bind_some tk.1 _ (by simpa using hP)
    exact h2 s1 s2 hs

/-- Original `peg_eval_nV_wrongtok` (`pegSoundScript.sml:189`). -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "peg_eval_nV_wrongtok"]
theorem pegEval_nV_wrongtok (tk : Token × Locs) (i : List (Token × Locs))
    (f : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs) →
         List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (i' : List (Token × Locs)) (r : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (eo : Option (Locs × (List Flapjack.Basis.Pure.MlString.HolChar)))
    (h : (∀ s, tk.1 ≠ Token.alphaT s) ∧ (∀ s, tk.1 ≠ Token.symbolT s)) :
    ¬ PegEval cmlPEG (tk :: i, .nt (mkNT .nV) f) (.success i' r eo) := by
  obtain ⟨h1, h2⟩ := h
  intro hE
  rw [peg_eval_NT] at hE
  obtain ⟨r0, hr, rule, hlook, hpe⟩ := hE
  rw [cmlPEG_rules_nV] at hlook
  simp only [Option.some.injEq] at hlook
  subst hlook
  obtain ⟨x0, hr0, -⟩ := (resultmap_eq_success f r0 i' r eo).mp hr.symm
  rw [hr0] at hpe
  exact pegV_fail tk i i' x0 eo h1 h2 hpe

/-- Original `peg_eval_nFQV_wrongtok` (`pegSoundScript.sml:197`). -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "peg_eval_nFQV_wrongtok"]
theorem pegEval_nFQV_wrongtok (tk : Token × Locs) (i : List (Token × Locs))
    (f : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs) →
         List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (i' : List (Token × Locs)) (r : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (eo : Option (Locs × (List Flapjack.Basis.Pure.MlString.HolChar)))
    (h : (∀ s, tk.1 ≠ Token.alphaT s) ∧ (∀ s, tk.1 ≠ Token.symbolT s) ∧
      (∀ s1 s2, tk.1 ≠ Token.longidT s1 s2)) :
    ¬ PegEval cmlPEG (tk :: i, .nt (mkNT .nFQV) f) (.success i' r eo) := by
  obtain ⟨h1, h2, h3⟩ := h
  intro hE
  rw [peg_eval_NT] at hE
  obtain ⟨r0, hr, rule, hlook, hpe⟩ := hE
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty] at hlook
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL] at hlook
  subst hlook
  obtain ⟨x0, hr0, -⟩ := (resultmap_eq_success f r0 i' r eo).mp hr.symm
  rw [hr0] at hpe
  obtain ⟨a, ha, i1, r1, eo1, hb⟩ := pegEval_choicelCml_success cmlPEG _ _ _ _ _ hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · obtain ⟨i2, r2, eo2, h2'⟩ := pegEval_pegfCml_head cmlPEG _ _ _ _ _ _ hb
    rw [pnt, peg_eval_NT] at h2'
    obtain ⟨r3, hr3, rule3, hlook3, h3'⟩ := h2'
    rw [cmlPEG_rules_nV] at hlook3
    simp only [Option.some.injEq] at hlook3
    subst hlook3
    obtain ⟨x3, hr3', -⟩ := (resultmap_eq_success id r3 i2 r2 eo2).mp hr3.symm
    rw [hr3'] at h3'
    exact pegV_fail tk i i2 x3 eo2 h1 h2 h3'
  · rw [pegLongV, peg_eval_tok_SOME] at hb
    obtain ⟨hh, ll, hP, hi0, -, -⟩ := hb
    have htk : tk = (hh, ll) := (List.cons.injEq _ _ _ _).mp hi0 |>.1
    have ht1 : tk.1 = hh := congrArg Prod.fst htk
    obtain ⟨s1, s2, hs⟩ := destLongidT_bind_some hh _ (by simpa using hP)
    exact h3 s1 s2 (ht1.trans hs)

/-- Original `peg_eval_nTyOp_wrongtok` (`pegSoundScript.sml:387`). -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "peg_eval_nTyOp_wrongtok"]
theorem pegEval_nTyOp_wrongtok (tk : Token × Locs) (i : List (Token × Locs))
    (f : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs) →
         List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (i' : List (Token × Locs)) (r : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (eo : Option (Locs × (List Flapjack.Basis.Pure.MlString.HolChar)))
    (h : tk.1 = Token.lparT) :
    ¬ PegEval cmlPEG (tk :: i, .nt (mkNT .nTyOp) f) (.success i' r eo) := by
  intro hE
  rw [peg_eval_NT] at hE
  obtain ⟨r0, hr, rule, hlook, hpe⟩ := hE
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty] at hlook
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL] at hlook
  subst hlook
  obtain ⟨x0, hr0, -⟩ := (resultmap_eq_success f r0 i' r eo).mp hr.symm
  rw [hr0] at hpe
  obtain ⟨i1, r1, eo1, hb⟩ := pegEval_pegfCml_head cmlPEG _ _ _ _ _ _ hpe
  obtain ⟨a, ha, i2, r2, eo2, hc⟩ := pegEval_choicelCml_success cmlPEG _ _ _ _ _ hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · rw [pnt, peg_eval_NT] at hc
    obtain ⟨r3, hr3, rule3, hlook3, hd⟩ := hc
    rw [cmlPEG_rules_nUQTyOp] at hlook3
    simp only [Option.some.injEq] at hlook3
    subst hlook3
    obtain ⟨x3, hr3', -⟩ := (resultmap_eq_success id r3 i2 r2 eo2).mp hr3.symm
    rw [hr3'] at hd
    obtain ⟨i4, r4, eo4, h4⟩ := pegEval_pegfCml_head cmlPEG _ _ _ _ _ _ hd
    have hP := pegEval_tok_head cmlPEG _ _ tk i i4 r4 eo4 h4
    rw [isAlphaSym_eq_true] at hP
    rcases hP with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact absurd (h.symm.trans hs) (fun he => by cases he)
    · exact absurd (h.symm.trans hs) (fun he => by cases he)
  · have hP := pegEval_tok_head cmlPEG _ _ tk i i2 r2 eo2 hc
    rw [isLongidT_eq_true] at hP
    obtain ⟨s1, s2, hs⟩ := hP
    exact absurd (h.symm.trans hs) (fun he => by cases he)
/-! ## The `try` law -/

/-- The inner choice of `tryCml`: matching the empty expression always succeeds
    with the empty value and no error. -/
theorem pegEval_emptyChoice {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (i0 : List (α × Locs)) (x : PegResult (List (α × Locs)) (List δ) ε) :
    PegEval G (i0, .choice (.empty ([] : List δ)) (.not (.empty ([] : List δ)) []) sumID) x ↔
      x = .success i0 [] none := by
  rw [peg_eval_choice]
  constructor
  · rintro (⟨sr, hsr, his, rfl⟩ | ⟨i, r, eo, fl, fe, h1, h2, rfl⟩ |
      ⟨fl1, fe1, fl2, fe2, h1, h2, rfl⟩)
    · rw [peg_eval_empty] at hsr
      cases hsr
      simp [resultmap, sumID]
    · rw [peg_eval_empty] at h1
      cases h1
    · rw [peg_eval_empty] at h1
      cases h1
  · intro hx
    subst hx
    exact Or.inl ⟨.success i0 [] none, PegEval.empty i0 [], rfl, by simp [resultmap, sumID]⟩

/-- Original `peg_eval_try` (`pegSoundScript.sml:72`): `try s` either returns
    `s`'s failure with the empty parse and the failure's error, or `s`'s own
    success. -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "peg_eval_try"]
theorem pegEval_try {α β δ ε : Type} (x : PegResult (List (α × Locs)) (List δ) ε)
    (G : Peg α β (List δ) ε) (i0 : List (α × Locs)) (s : PegSym α β (List δ) ε) :
    PegEval G (i0, tryCml s) x ↔
      (∃ fl fe, PegEval G (i0, s) (.failure fl fe) ∧
        x = .success i0 [] (optmax maxErr (some (fl, fe)) none)) ∨
      ∃ i r eo, PegEval G (i0, s) (.success i r eo) ∧ x = .success i r eo := by
  simp only [tryCml, choicelCml]
  rw [peg_eval_choice]
  constructor
  · rintro (⟨sr, hsr, his, rfl⟩ | ⟨i, r, eo, fl, fe, h1, h2, rfl⟩ |
      ⟨fl1, fe1, fl2, fe2, h1, h2, rfl⟩)
    · cases sr with
      | success i r eo => exact Or.inr ⟨i, r, eo, hsr, by simp [resultmap, sumID]⟩
      | failure fl fe => simp [isSuccess] at his
    · rw [pegEval_emptyChoice] at h2
      cases h2
      exact Or.inl ⟨fl, fe, h1, by simp [sumID]⟩
    · rw [pegEval_emptyChoice] at h2
      cases h2
  · rintro (⟨fl, fe, h1, rfl⟩ | ⟨i, r, eo, h1, rfl⟩)
    · refine Or.inr (Or.inl ⟨i0, [], none, fl, fe, h1, ?_, ?_⟩)
      · exact (pegEval_emptyChoice G i0 (.success i0 [] none)).mpr rfl
      · simp [sumID]
    · exact Or.inl ⟨.success i r eo, h1, rfl, by simp [resultmap, sumID]⟩

/-- The raw `FOLDR` chain behind `seqlCml`, before the final `pegfCml`. -/
def rawSeql {α β δ ε : Type} (l : List (PegSym α β (List δ) ε)) : PegSym α β (List δ) ε :=
  l.foldr (fun p acc => .seq p acc (· ++ ·)) (.empty [])

theorem seqlCml_eq_rawSeql {α β δ ε : Type} (l : List (PegSym α β (List δ) ε))
    (f : List δ → List δ) : seqlCml l f = pegfCml (rawSeql l) f := rfl

theorem rawSeql_cons {α β δ ε : Type} (h : PegSym α β (List δ) ε)
    (t : List (PegSym α β (List δ) ε)) :
    rawSeql (h :: t) = .seq h (rawSeql t) (· ++ ·) := by
  simp [rawSeql]

theorem pegEval_pegfCml_cases {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (sym : PegSym α β (List δ) ε) (f : List δ → List δ) (i0 : List (α × Locs))
    (x : PegResult (List (α × Locs)) (List δ) ε) :
    PegEval G (i0, pegfCml sym f) x ↔
      ∃ r0, PegEval G (i0, sym) r0 ∧
        ((∃ fl fe, r0 = .failure fl fe ∧ x = r0) ∨
         ∃ i r eo, r0 = .success i r eo ∧ x = .success i (f r) none) := by
  simp only [pegfCml]
  rw [peg_eval_seqempty]

@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "peg_eval_seql_CONS"]
theorem pegEval_seqlCml_cons {α β δ ε : Type} (x : PegResult (List (α × Locs)) (List δ) ε)
    (G : Peg α β (List δ) ε) (i0 : List (α × Locs)) (h : PegSym α β (List δ) ε)
    (t : List (PegSym α β (List δ) ε)) (f : List δ → List δ) :
    PegEval G (i0, seqlCml (h :: t) f) x ↔
      (∃ fl fe, PegEval G (i0, h) (.failure fl fe) ∧ x = .failure fl fe) ∨
      (∃ rh i1 fl fe eopt, PegEval G (i0, h) (.success i1 rh eopt) ∧
        PegEval G (i1, seqlCml t id) (.failure fl fe) ∧ x = .failure fl fe) ∨
      ∃ rh i1 i rt eopt1 eopt2, PegEval G (i0, h) (.success i1 rh eopt1) ∧
        PegEval G (i1, seqlCml t id) (.success i rt eopt2) ∧
        x = .success i (f (rh ++ rt)) eopt2 := by
  rw [seqlCml_eq_rawSeql, rawSeql_cons]
  rw [pegEval_pegfCml_cases]
  constructor
  · rintro ⟨r0, h0, hcase⟩
    rcases hcase with ⟨fl, fe, rfl, rfl⟩ | ⟨i, r, eo, rfl, rfl⟩
    · rw [peg_eval_seq_NONE] at h0
      rcases h0 with h1 | ⟨i1, rh, eo1, h1, h2⟩
      · exact Or.inl ⟨_, _, h1, rfl⟩
      · have h3 : PegEval G (i1, seqlCml t id) (.failure fl fe) := by
          rw [seqlCml_eq_rawSeql]
          exact (pegEval_pegfCml_cases G (rawSeql t) id i1 (.failure fl fe)).mpr
            ⟨.failure fl fe, h2, Or.inl ⟨fl, fe, rfl, rfl⟩⟩
        exact Or.inr (Or.inl ⟨rh, i1, fl, fe, eo1, h1, h3, rfl⟩)
    · rw [peg_eval_seq_SOME] at h0
      obtain ⟨i1, r1, r2, eo1, h1, h2, rfl⟩ := h0
      have h3 : PegEval G (i1, seqlCml t id) (.success i r2 none) := by
        rw [seqlCml_eq_rawSeql]
        exact (pegEval_pegfCml_cases G (rawSeql t) id i1 (.success i r2 none)).mpr
          ⟨.success i r2 eo, h2, Or.inr ⟨i, r2, eo, rfl, by simp⟩⟩
      exact Or.inr (Or.inr ⟨r1, i1, i, r2, eo1, none, h1, h3, by simp⟩)
  · rintro (⟨fl, fe, h1, rfl⟩ | ⟨rh, i1, fl, fe, eopt, h1, h2, rfl⟩ |
      ⟨rh, i1, i, rt, eopt1, eopt2, h1, h2, rfl⟩)
    · refine ⟨.failure fl fe, ?_, Or.inl ⟨fl, fe, rfl, rfl⟩⟩
      rw [peg_eval_seq_NONE]
      exact Or.inl h1
    · rw [seqlCml_eq_rawSeql] at h2
      obtain ⟨r0, h0, hc⟩ := (pegEval_pegfCml_cases G (rawSeql t) id i1 (.failure fl fe)).mp h2
      rcases hc with ⟨fl', fe', rfl, hx⟩ | ⟨i', r', eo', rfl, hx⟩
      · cases hx
        refine ⟨.failure fl fe, ?_, Or.inl ⟨fl, fe, rfl, rfl⟩⟩
        rw [peg_eval_seq_NONE]
        exact Or.inr ⟨i1, rh, eopt, h1, h0⟩
      · simp at hx
    · rw [seqlCml_eq_rawSeql] at h2
      obtain ⟨r0, h0, hc⟩ := (pegEval_pegfCml_cases G (rawSeql t) id i1 (.success i rt eopt2)).mp h2
      rcases hc with ⟨fl', fe', rfl, hx⟩ | ⟨i', r', eo', rfl, hx⟩
      · simp at hx
      · cases hx
        refine ⟨.success i (rh ++ r') eo', ?_, Or.inr ⟨i, rh ++ r', eo', rfl, ?_⟩⟩
        · rw [peg_eval_seq_SOME]
          exact ⟨i1, rh, r', eopt1, h1, h0, rfl⟩
        · simp

@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "seql_cons"]
theorem pegEval_seqlCml_cons_all {α β δ ε : Type} (x : PegResult (List (α × Locs)) (List δ) ε)
    (G : Peg α β (List δ) ε) (i0 : List (α × Locs)) (h : PegSym α β (List δ) ε)
    (t : List (PegSym α β (List δ) ε)) (f : List δ → List δ) :
    PegEval G (i0, seqlCml (h :: t) f) x ↔
      ∃ r, PegEval G (i0, h) r ∧
        ((∃ fl fe, r = .failure fl fe ∧ x = r) ∨
         ∃ i1 rh eo1 r2, r = .success i1 rh eo1 ∧
           PegEval G (i1, seqlCml t id) r2 ∧
           ((∃ fl fe, r2 = .failure fl fe ∧ x = r2) ∨
            ∃ i rt eopt2, r2 = .success i rt eopt2 ∧
              x = .success i (f (rh ++ rt)) eopt2)) := by
  rw [pegEval_seqlCml_cons]
  constructor
  · rintro (⟨fl, fe, h1, rfl⟩ | ⟨rh, i1, fl, fe, eopt, h1, h2, rfl⟩ |
      ⟨rh, i1, i, rt, eopt1, eopt2, h1, h2, rfl⟩)
    · exact ⟨.failure fl fe, h1, Or.inl ⟨fl, fe, rfl, rfl⟩⟩
    · exact ⟨.success i1 rh eopt, h1, Or.inr ⟨i1, rh, eopt, .failure fl fe, rfl, h2,
        Or.inl ⟨fl, fe, rfl, rfl⟩⟩⟩
    · exact ⟨.success i1 rh eopt1, h1, Or.inr ⟨i1, rh, eopt1, .success i rt eopt2, rfl, h2,
        Or.inr ⟨i, rt, eopt2, rfl, rfl⟩⟩⟩
  · rintro ⟨r, hr, (⟨fl, fe, rfl, rfl⟩ |
      ⟨i1, rh, eo1, r2, rfl, h2, (⟨fl, fe, rfl, rfl⟩ | ⟨i, rt, eopt2, rfl, rfl⟩)⟩)⟩
    · exact Or.inl ⟨fl, fe, hr, rfl⟩
    · exact Or.inr (Or.inl ⟨rh, i1, fl, fe, eo1, hr, h2, rfl⟩)
    · exact Or.inr (Or.inr ⟨rh, i1, i, rt, eo1, eopt2, hr, h2, rfl⟩)

@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "seql_cons_SOME"]
theorem pegEval_seqlCml_cons_some {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (i0 : List (α × Locs)) (h : PegSym α β (List δ) ε)
    (t : List (PegSym α β (List δ) ε)) (f : List δ → List δ)
    (i : List (α × Locs)) (r : List δ) (eo : Option (Locs × ε)) :
    PegEval G (i0, seqlCml (h :: t) f) (.success i r eo) ↔
      ∃ i1 rh rt eo1, PegEval G (i0, h) (.success i1 rh eo1) ∧
        PegEval G (i1, seqlCml t id) (.success i rt eo) ∧ r = f (rh ++ rt) := by
  rw [pegEval_seqlCml_cons]
  constructor
  · rintro (⟨fl, fe, -, hx⟩ | ⟨rh, i1, fl, fe, eopt, -, -, hx⟩ |
      ⟨rh, i1, i', rt, eopt1, eopt2, h1, h2, hx⟩)
    · simp at hx
    · simp at hx
    · simp only [PegResult.success.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      exact ⟨i1, rh, rt, eopt1, h1, h2, rfl⟩
  · rintro ⟨i1, rh, rt, eo1, h0, h2, rfl⟩
    exact Or.inr (Or.inr ⟨rh, i1, i, rt, eo1, eo, h0, h2, rfl⟩)

/-- The empty `seqlCml` succeeds exactly with the input unchanged and the
    action applied to the empty list. -/
theorem pegEval_seqlCml_nil {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (i0 i : List (α × Locs)) (r : List δ) (eo : Option (Locs × ε))
    (f : List δ → List δ) :
    PegEval G (i0, seqlCml [] f) (.success i r eo) ↔
      i = i0 ∧ r = f [] ∧ eo = none := by
  rw [seqlCml_eq_rawSeql]
  simp only [rawSeql, List.foldr_nil]
  rw [pegEval_pegfCml_cases]
  constructor
  · rintro ⟨r0, h0, hc⟩
    rw [peg_eval_empty] at h0
    subst h0
    rcases hc with ⟨fl, fe, hx, hres⟩ | ⟨i', r', eo', hx, hres⟩
    · cases hx
    · simp only [PegResult.success.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      simp only [PegResult.success.injEq] at hres
      obtain ⟨rfl, hf, rfl⟩ := hres
      exact ⟨rfl, by simpa using hf, rfl⟩
  · rintro ⟨hi, hr, heo⟩
    rw [hi, hr, heo]
    exact ⟨.success i0 [] none, PegEval.empty i0 [], Or.inr ⟨i0, [], none, rfl, rfl⟩⟩

/-- A successful `tokeq t` consumes one occurrence of `t`. -/
theorem pegEval_tokeq_success {β ε : Type}
    (G : Peg Token β (List (Flapjack.Misc.Grammar.ParseTree Token β Locs)) ε)
    (t : Token) (i0 i : List (Token × Locs))
    (r : List (Flapjack.Misc.Grammar.ParseTree Token β Locs))
    (eo : Option (Locs × ε)) :
    PegEval G (i0, tokeq t) (.success i r eo) ↔
      ∃ l rest, i0 = (t, l) :: rest ∧ i = rest ∧ r = mktokLf (t, l) ∧ eo = none := by
  rw [tokeq, peg_eval_tok_SOME]
  constructor
  · rintro ⟨h, l, hP, hi0, hr, heo⟩
    simp at hP
    subst hP
    exact ⟨l, i, hi0, rfl, hr, heo⟩
  · rintro ⟨l, rest, rfl, rfl, rfl, rfl⟩
    exact ⟨t, l, by simp, rfl, rfl, rfl⟩

/-- A failing `tokeq t` is either a mismatching head token or end of input. -/
theorem pegEval_tokeq_failure {β ε : Type}
    (G : Peg Token β (List (Flapjack.Misc.Grammar.ParseTree Token β Locs)) ε)
    (t : Token) (i0 : List (Token × Locs)) (fl : Locs) (fe : ε) :
    PegEval G (i0, tokeq t) (.failure fl fe) ↔
      (∃ h rest, i0 = h :: rest ∧ h.1 ≠ t ∧ fl = h.2 ∧ fe = G.tokFalse) ∨
        (i0 = [] ∧ fl = eof ∧ fe = G.tokEof) := by
  rw [tokeq, peg_eval_tok_NONE]
  constructor
  · rintro (⟨h, rest, hi, hfl, hfe, hP⟩ | ⟨hi, hfl, hfe⟩)
    · refine Or.inl ⟨h, rest, hi, ?_, hfl, hfe⟩
      simp at hP
      exact hP
    · exact Or.inr ⟨hi, hfl, hfe⟩
  · rintro (⟨h, rest, hi, hne, hfl, hfe⟩ | ⟨hi, hfl, hfe⟩)
    · exact Or.inl ⟨h, rest, hi, hfl, hfe, by simp [hne]⟩
    · exact Or.inr ⟨hi, hfl, hfe⟩

/-- A successful one-element `seqlCml` is a successful evaluation of that
    element, with the action applied to its result list. -/
theorem pegEval_seqlCml_single {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (s : PegSym α β (List δ) ε) (f : List δ → List δ)
    (i0 i : List (α × Locs)) (r : List δ) (eo : Option (Locs × ε)) :
    PegEval G (i0, seqlCml [s] f) (.success i r eo) ↔
      ∃ i1 rh eo1, PegEval G (i0, s) (.success i1 rh eo1) ∧
        i = i1 ∧ r = f rh ∧ eo = none := by
  rw [pegEval_seqlCml_cons_some]
  constructor
  · rintro ⟨i1, rh, rt, eo1, h1, h2, hr⟩
    rw [pegEval_seqlCml_nil] at h2
    obtain ⟨hi1eq, hrt, heo⟩ := h2
    exact ⟨i1, rh, eo1, h1, hi1eq, by simpa [hrt] using hr, heo⟩
  · rintro ⟨i1, rh, eo1, h1, hi, hr, heo⟩
    refine ⟨i1, rh, [], eo1, h1, ?_, by simpa using hr⟩
    rw [hi, heo]
    exact (pegEval_seqlCml_nil G i1 i1 [] none id).mpr ⟨rfl, rfl, rfl⟩

theorem pegEval_seqlCml_none_det_aux {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (i0 : List (α × Locs)) (f : List δ → List δ) (fl : Locs) (fe : ε)
    (syms : List (PegSym α β (List δ) ε))
    (h : PegEval G (i0, seqlCml syms f) (.failure fl fe)) :
    ∀ (f' : List δ → List δ) (r : PegResult (List (α × Locs)) (List δ) ε),
      PegEval G (i0, seqlCml syms f') r ↔ r = .failure fl fe := by
  induction syms generalizing i0 f fl fe with
  | nil =>
    intro f' r
    simp only [seqlCml, pegfCml, List.foldr_nil] at h
    rw [peg_eval_seqempty] at h
    obtain ⟨r0, h0, hc⟩ := h
    rw [peg_eval_empty] at h0
    cases h0
    rcases hc with ⟨fl', fe', hx, -⟩ | ⟨i, rr, eo, hx, hx2⟩
    · simp at hx
    · simp at hx2
  | cons hd tl ih =>
    intro f' r
    rw [pegEval_seqlCml_cons_all] at h
    obtain ⟨r0, h0, hc⟩ := h
    have det : ∀ r1, PegEval G (i0, hd) r1 ↔ r1 = r0 :=
      (peg_deterministic G).1 i0 hd r0 h0
    rcases hc with ⟨fl', fe', rfl, hx⟩ | ⟨i1, rh, eo1, r2, rfl, h2, hc2⟩
    · cases hx
      rw [pegEval_seqlCml_cons_all]
      constructor
      · rintro ⟨r1, h1, hcase⟩
        have hEq : r1 = .failure fl fe := (det r1).mp h1
        subst hEq
        rcases hcase with ⟨fl2, fe2, hx2, hx3⟩ | ⟨i2, rh2, eo2, r2', hx2, -, -⟩
        · cases hx2
          exact hx3
        · simp at hx2
      · rintro rfl
        exact ⟨.failure fl fe, h0, Or.inl ⟨fl, fe, rfl, rfl⟩⟩
    · rcases hc2 with ⟨fl2, fe2, rfl, hx⟩ | ⟨i, rt, eopt2, rfl, hx⟩
      · cases hx
        have htail := ih i1 id fl fe h2
        rw [pegEval_seqlCml_cons_all]
        constructor
        · rintro ⟨r1, h1, hcase⟩
          have hEq : r1 = .success i1 rh eo1 := (det r1).mp h1
          subst hEq
          rcases hcase with ⟨fl3, fe3, hx3, -⟩ | ⟨i3, rh3, eo3, r2', hx3, h3, hc3⟩
          · simp at hx3
          · cases hx3
            rcases hc3 with ⟨fl4, fe4, rfl, hx4⟩ | ⟨i4, rt4, eopt4, rfl, hx4⟩
            · have h4 : (PegResult.failure fl4 fe4) = (PegResult.failure fl fe) :=
                (htail id (.failure fl4 fe4)).mp h3
              cases h4
              exact hx4
            · have h4 := (htail id (.success i4 rt4 eopt4)).mp h3
              simp at h4
        · rintro rfl
          refine ⟨.success i1 rh eo1, h0, Or.inr ⟨i1, rh, eo1, .failure fl fe, rfl, ?_,
            Or.inl ⟨fl, fe, rfl, rfl⟩⟩⟩
          exact (htail id (.failure fl fe)).mpr rfl
      · simp at hx

/-- Original `peg_seql_NONE_det` (`pegCompleteScript.sml:689`): once a
    `seql` fails, every callback produces exactly that failure. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "peg_seql_NONE_det"]
theorem pegEval_seqlCml_none_det {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (i0 : List (α × Locs)) (syms : List (PegSym α β (List δ) ε)) (f : List δ → List δ)
    (fl : Locs) (fe : ε) (h : PegEval G (i0, seqlCml syms f) (.failure fl fe)) :
    ∀ (f' : List δ → List δ) (r : PegResult (List (α × Locs)) (List δ) ε),
      PegEval G (i0, seqlCml syms f') r ↔ r = .failure fl fe :=
  pegEval_seqlCml_none_det_aux G i0 f fl fe syms h

/-- The `tokSymP` predicate fails exactly on tokens that are not `SymbolT`s or
    whose symbol text fails `P`. -/
theorem tokSymP_pred_false (P : Flapjack.Basis.Pure.MlString.MlString → Bool)
    (tk : Token) :
    ((destSymbolT tk).bind (fun s => if P s then some () else none) = some ()) = false ↔
      ∀ s, tk = .symbolT s → P s = false := by
  cases hd : destSymbolT tk with
  | none =>
    constructor
    · intro _ s hs
      have hne : destSymbolT tk ≠ some s := by
        rw [hd]
        simp
      exact absurd ((destSymbolT_eq tk s).mpr hs) hne
    · intro _
      simp
  | some s =>
    have htk : tk = .symbolT s := (destSymbolT_eq tk s).mp hd
    constructor
    · intro h s' hs'
      have h2 : destSymbolT tk = some s' := (destSymbolT_eq tk s').mpr hs'
      rw [hd] at h2
      obtain rfl := Option.some.inj h2
      simpa [hd] using h
    · intro h
      have hs := h s htk
      simp [hs]

/-- Original `peg_eval_tokSymP_NONE[simp]` (`pegCompleteScript.sml:175`): a
    `tokSymP` failure on a non-empty input fixes the failure location to the head
    location and the error to `tokFALSE`, and requires `P` to reject every
    `SymbolT` reading of the head; on the empty input it is the end-of-file
    failure. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "peg_eval_tokSymP_NONE"]
theorem peg_eval_tokSymP_NONE {β ε : Type}
    (G : Peg Token β (List (Flapjack.Misc.Grammar.ParseTree Token β Locs)) ε)
    (i : List (Token × Locs)) (P : Flapjack.Basis.Pure.MlString.MlString → Bool)
    (fl : Locs) (fe : ε) :
    PegEval G (i, tokSymP P) (.failure fl fe) ↔
      (∀ l tk t, i = (tk, l) :: t →
        (∀ s, tk = .symbolT s → P s = false ∧ fl = l ∧ fe = G.tokFalse) ∧
          ((∀ s, tk ≠ .symbolT s) → fl = l ∧ fe = G.tokFalse)) ∧
      (i = [] → fl = eof ∧ fe = G.tokEof) := by
  simp only [tokSymP, peg_eval_tok_NONE]
  constructor
  · rintro (⟨h, t, hi, hfl, hfe, hP⟩ | ⟨hi, hfl, hfe⟩)
    · subst hi
      subst hfl
      subst hfe
      refine ⟨?_, ?_⟩
      · intro l tk t' heq
        obtain ⟨hh, -⟩ := (List.cons.injEq _ _ _ _).mp heq
        obtain ⟨hfst, hsnd⟩ := Prod.ext_iff.mp hh
        have htk : h.1 = tk := hfst
        have hloc : h.2 = l := hsnd
        refine ⟨?_, ?_⟩
        · intro s hs
          refine ⟨?_, ?_, ?_⟩
          · rw [htk, hs] at hP
            exact (tokSymP_pred_false P (.symbolT s)).mp (by simpa using hP) s rfl
          · exact hloc
          · rfl
        · intro _
          exact ⟨hloc, rfl⟩
      · intro heq
        exact absurd heq (by simp)
    · subst hi
      subst hfl
      subst hfe
      refine ⟨?_, ?_⟩
      · intro l tk t' heq
        exact absurd heq (by simp)
      · intro _
        exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    cases i with
    | nil =>
        exact Or.inr ⟨rfl, (h2 rfl).1, (h2 rfl).2⟩
    | cons h t =>
        cases hd : destSymbolT h.1 with
        | none =>
            have hns : ∀ s, h.1 ≠ .symbolT s := by
              intro s hs
              have hne : destSymbolT h.1 ≠ some s := by
                rw [hd]
                simp
              exact absurd ((destSymbolT_eq h.1 s).mpr hs) hne
            obtain ⟨hfl, hfe⟩ := (h1 h.2 h.1 t rfl).2 hns
            exact Or.inl ⟨h, t, rfl, hfl, hfe, by simp [hd]⟩
        | some s =>
            obtain ⟨hP, hfl, hfe⟩ :=
              (h1 h.2 h.1 t rfl).1 s ((destSymbolT_eq h.1 s).mp hd)
            exact Or.inl ⟨h, t, rfl, hfl, hfe, by simp [hd, hP]⟩

end Flapjack.CakeParser
