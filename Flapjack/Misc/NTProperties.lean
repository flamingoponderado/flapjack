module

public import Flapjack.Misc.GrammarTheory
public import Flapjack.Misc.ListEl

@[expose] public section

namespace Flapjack.Misc.Grammar

open Classical

/-- Original `derives_singleTOK` (`gramPropsScript.sml:322`): a single token
    derives only itself. -/
@[hol "cakeml/semantics/proofs/gramPropsScript.sml" "derives_singleTOK"]
theorem derives_singleTOK {α β : Type} (G : Grammar α β) (t : α) (l : List (Symbol α β)) :
    Derives G [Symbol.tok t] l ↔ l = [Symbol.tok t] := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail hab hbc ih =>
      rw [ih] at hbc
      obtain ⟨p, sym, rhs, s, hsf1, -, -⟩ := hbc
      have hmem : Symbol.nt sym ∈ ([Symbol.tok t] : List (Symbol α β)) := by
        rw [hsf1]
        simp
      simp at hmem
  · intro h
    subst h
    exact Relation.ReflTransGen.refl

/-- Original `derives_TOK` (`NTpropertiesScript.sml:34`): a token inside a
    sentential form survives every derivation. -/
@[hol "HOL/examples/formal-languages/context-free/NTpropertiesScript.sml" "derives_TOK"]
theorem derives_TOK {α β : Type} (G : Grammar α β) (p s : List (Symbol α β)) (t : α)
    (sf : List (Symbol α β))
    (h : Derives G (p ++ [Symbol.tok t] ++ s) sf) :
    ∃ ps ss, sf = ps ++ [Symbol.tok t] ++ ss ∧ Derives G p ps ∧ Derives G s ss := by
  obtain ⟨sf1, sf2, hsf, h1, h2⟩ :=
    (derives_split_horizontally (p ++ [Symbol.tok t]) s sf G).1 h
  obtain ⟨ps, ts, hsf1, hp, ht⟩ :=
    (derives_split_horizontally p [Symbol.tok t] sf1 G).1 h1
  have hts : ts = [Symbol.tok t] := (derives_singleTOK G t ts).mp ht
  exact ⟨ps, sf2, by rw [hsf, hsf1, hts], hp, h2⟩

/-- Original `nullable_NIL` (`NTpropertiesScript.sml:70`): the empty word is
    nullable. -/
@[hol "HOL/examples/formal-languages/context-free/NTpropertiesScript.sml" "nullable_NIL"]
theorem nullable_NIL {α β : Type} (G : Grammar α β) : nullable G [] := by
  simp only [nullable]
  exact Relation.ReflTransGen.refl

/-- Original `nullable_CONS_TOK` (`NTpropertiesScript.sml:63`): a word that
    starts with a token is never nullable. -/
@[hol "HOL/examples/formal-languages/context-free/NTpropertiesScript.sml" "nullable_CONS_TOK"]
theorem nullable_CONS_TOK {α β : Type} (G : Grammar α β) (t : α)
    (rest : List (Symbol α β)) : ¬ nullable G (Symbol.tok t :: rest) := by
  intro h
  obtain ⟨ps, ss, hnil, -, -⟩ := derives_TOK G [] rest t [] h
  have hlen := congrArg List.length hnil
  simp at hlen

/-- Original `nullable_CONS_NT` (`NTpropertiesScript.sml:75`): a nonterminal
    followed by a word is nullable exactly when the word is, the nonterminal
    has a production, and one such production is nullable. -/
private theorem nullable_cons_nt_gen {α β : Type} (G : Grammar α β) (n : Sum β Nat)
    (rest : List (Symbol α β)) :
    nullable G (Symbol.nt n :: rest) ↔
      nullable G rest ∧ (∃ prods, G.rules.lookup n = some prods) ∧
        ∃ r, (∃ prods, G.rules.lookup n = some prods ∧ prods r) ∧
          nullable G r := by
  constructor
  · intro h
    obtain ⟨sf1, sf2, hnil, hn1, hrest⟩ :=
      (derives_split_horizontally [Symbol.nt n] rest [] G).1 (by
        simpa only [nullable, List.cons_append, List.nil_append] using h)
    have hlen := congrArg List.length hnil
    simp only [List.length_append, List.length_nil] at hlen
    have hs1 : sf1.length = 0 := by omega
    have hs2 : sf2.length = 0 := by omega
    obtain rfl : sf1 = [] := List.eq_nil_of_length_eq_zero hs1
    obtain rfl : sf2 = [] := List.eq_nil_of_length_eq_zero hs2
    rcases Relation.ReflTransGen.cases_head hn1 with hnil' | ⟨y, hstep, hder⟩
    · simp at hnil'
    · obtain ⟨pfx, sym, rhs, sfx, hsf, hy, hprod⟩ := hstep
      have hlen := congrArg List.length hsf
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      have hp : pfx.length = 0 := by omega
      have hs : sfx.length = 0 := by omega
      obtain rfl : pfx = [] := List.eq_nil_of_length_eq_zero hp
      obtain rfl : sfx = [] := List.eq_nil_of_length_eq_zero hs
      simp only [List.nil_append, List.append_nil, List.cons.injEq] at hsf
      obtain ⟨hsym, -⟩ := hsf
      injection hsym with hsym'
      subst hsym'
      rw [List.nil_append, List.append_nil] at hy
      obtain ⟨prods, hlook, hmem⟩ := hprod
      refine ⟨hrest, ⟨prods, hlook⟩, ⟨rhs, ⟨prods, hlook, hmem⟩, ?_⟩⟩
      rw [← hy]
      exact hder
  · rintro ⟨hrest, ⟨prods, hlook⟩, ⟨r, ⟨prods', hlook', hmem⟩, hr⟩⟩
    have hstep : Derive G (Symbol.nt n :: rest) (r ++ rest) :=
      ⟨[], n, r, rest, by simp, by simp, prods', hlook', hmem⟩
    have hstep2 : Derives G (r ++ rest) [] := by
      have := derives_paste_horizontally G ⟨hr, hrest⟩
      simpa only [List.nil_append] using this
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstep) hstep2

/-- Original `firstSet_NIL` (`NTpropertiesScript.sml:306`): the empty word has
    no first set. -/
@[hol "HOL/examples/formal-languages/context-free/NTpropertiesScript.sml" "firstSet_NIL"]
theorem firstSet_NIL {α β : Type} (G : Grammar α β) : firstSet G [] = ∅ := by
  ext t
  simp only [firstSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨rest, hd⟩ := h
  rcases Relation.ReflTransGen.cases_head hd with hnil | ⟨y, hstep, -⟩
  · simp at hnil
  · obtain ⟨pfx, sym, rhs, sfx, hsf, -, -⟩ := hstep
    have hlen := congrArg List.length hsf
    simp at hlen

/-- The empty word derives only itself. -/
private theorem derives_nil_eq {α β : Type} (G : Grammar α β) (sf : List (Symbol α β))
    (h : Derives G [] sf) : sf = [] := by
  induction h with
  | refl => rfl
  | tail hab hbc ih =>
    rw [ih] at hbc
    obtain ⟨p, sym, rhs, s, hsf1, -, -⟩ := hbc
    have hlen := congrArg List.length hsf1
    simp at hlen

/-- Original `derives_preserves_leading_toks` (`NTpropertiesScript.sml:281`): a
    prefix of tokens is untouched by every derivation. -/
@[hol "HOL/examples/formal-languages/context-free/NTpropertiesScript.sml"
  "derives_preserves_leading_toks"]
theorem derives_preserves_leading_toks {α β : Type} (G : Grammar α β) :
    ∀ (syms : List α) (rest x : List (Symbol α β)),
      Derives G (syms.map Symbol.tok ++ rest) x ↔
        ∃ rest', Derives G rest rest' ∧ x = syms.map Symbol.tok ++ rest' := by
  intro syms
  induction syms with
  | nil =>
    intro rest x
    simp only [List.map_nil, List.nil_append]
    exact ⟨fun h => ⟨x, h, rfl⟩, fun h => by
      obtain ⟨rest', hd, rfl⟩ := h
      exact hd⟩
  | cons t ts ih =>
    intro rest x
    constructor
    · intro h
      obtain ⟨ps, ss, hx, hps, hs⟩ :=
        derives_TOK G [] (ts.map Symbol.tok ++ rest) t x (by simpa using h)
      have hps' : ps = [] := derives_nil_eq G ps hps
      rw [hps', List.nil_append] at hx
      obtain ⟨rest', hd, hss⟩ := (ih rest ss).1 hs
      exact ⟨rest', hd, by
        rw [hx, hss]
        simp only [List.map_cons, List.nil_append, List.cons_append]⟩
    · rintro ⟨rest', hd, rfl⟩
      exact derives_common_prefix G rest rest' ((t :: ts).map Symbol.tok) hd

/-- Original `firstSet_TOK` (`NTpropertiesScript.sml:312`): a word starting with
    a token has that token as its only first set element. -/
@[hol "HOL/examples/formal-languages/context-free/NTpropertiesScript.sml" "firstSet_TOK"]
theorem firstSet_TOK {α β : Type} (G : Grammar α β) (t : α) (rest : List (Symbol α β)) :
    firstSet G (Symbol.tok t :: rest) = {t} := by
  ext t'
  simp only [firstSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rest', hd⟩
    obtain ⟨rest'', -, hx⟩ :=
      (derives_preserves_leading_toks G [t] rest (.tok t' :: rest')).1 (by simpa using hd)
    rw [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hx
    have := congrArg List.head? hx
    simp at this
    exact this
  · intro rfl
    exact ⟨rest, Relation.ReflTransGen.refl⟩

/-- Original `firstSet_NT` (`NTpropertiesScript.sml:321`): the first set of a
    nonterminal-led word is the union of the first sets of its productions,
    plus the rest of the word when the nonterminal is nullable. -/
@[hol "HOL/examples/formal-languages/context-free/NTpropertiesScript.sml" "firstSet_NT"]
theorem firstSet_NT {α β : Type} (G : Grammar α β) (N : Sum β Nat)
    (rest : List (Symbol α β)) :
    firstSet G (Symbol.nt N :: rest) =
      if (∃ prods, G.rules.lookup N = some prods) then
        (⋃ r ∈ {r : List (Symbol α β) | ∃ prods, G.rules.lookup N = some prods ∧ prods r},
          firstSet G r) ∪ (if nullable G [Symbol.nt N] then firstSet G rest else ∅)
      else ∅ := by
  ext t
  by_cases hdom : ∃ prods, G.rules.lookup N = some prods
  · rw [ite_eq_left hdom]
    constructor
    · intro ht
      rw [firstSet, Set.mem_ofPred_eq] at ht
      obtain ⟨rest', hd⟩ := ht
      obtain ⟨Z1, Z2, hsplit, h1, h2⟩ :=
        (derives_split_horizontally [Symbol.nt N] rest (.tok t :: rest') G).1 (by simpa using hd)
      rcases Z1 with - | ⟨z, zs⟩
      · rw [List.nil_append] at hsplit
        refine Set.mem_union_right _ ?_
        rw [ite_eq_left ?_]
        · exact ⟨rest', hsplit ▸ h2⟩
        · rw [nullable]
          exact h1
      · have hz : z = Symbol.tok t := by
          have hhead := congrArg List.head? hsplit
          simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
          exact hhead.symm
        have h1' : Derives G [Symbol.nt N] (Symbol.tok t :: zs) := by
          rw [← hz]
          exact h1
        obtain ⟨y, hstep, hder⟩ :=
          (Relation.ReflTransGen.cases_head h1').resolve_left (by simp)
        obtain ⟨pfx, sym, r, sfx, hsf, hy, hprod⟩ := hstep
        have hlen := congrArg List.length hsf
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have hp : pfx.length = 0 := by omega
        have hs : sfx.length = 0 := by omega
        obtain rfl : pfx = [] := List.eq_nil_of_length_eq_zero hp
        obtain rfl : sfx = [] := List.eq_nil_of_length_eq_zero hs
        simp only [List.nil_append, List.append_nil, List.cons.injEq] at hsf
        obtain ⟨hsym, -⟩ := hsf
        injection hsym with hsym'
        subst hsym'
        rw [List.nil_append, List.append_nil] at hy
        obtain ⟨prods, hlook, hmem⟩ := hprod
        refine Set.mem_union_left _ (Set.mem_iUnion₂.2 ⟨r, ⟨prods, hlook, hmem⟩, ?_⟩)
        subst hy
        exact ⟨zs, hder⟩
    · intro ht
      rw [Set.mem_union] at ht
      rcases ht with ht | ht
      · rw [Set.mem_iUnion₂] at ht
        obtain ⟨r, ⟨prods, hlook, hmem⟩, hr⟩ := ht
        rw [firstSet, Set.mem_ofPred_eq] at hr
        obtain ⟨rest0, hdr⟩ := hr
        refine ⟨rest0 ++ rest, ?_⟩
        have hstep : Derive G (Symbol.nt N :: rest) (r ++ rest) :=
          ⟨[], N, r, rest, by simp, by simp, prods, hlook, hmem⟩
        refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstep) ?_
        have := derives_paste_horizontally G (sf11 := r) (sf12 := Symbol.tok t :: rest0)
          (sf21 := rest) (sf22 := rest) ⟨hdr, Relation.ReflTransGen.refl⟩
        simpa only [List.cons_append] using this
      · by_cases hnull : nullable G [Symbol.nt N]
        · rw [ite_eq_left hnull] at ht
          rw [firstSet, Set.mem_ofPred_eq] at ht
          obtain ⟨rest0, hdr⟩ := ht
          refine ⟨rest0, ?_⟩
          have hnil : Derives G [Symbol.nt N] [] := hnull
          have hpaste := derives_paste_horizontally G (sf11 := [Symbol.nt N])
            (sf12 := []) (sf21 := rest) (sf22 := Symbol.tok t :: rest0) ⟨hnil, hdr⟩
          simpa only [List.singleton_append, List.nil_append] using hpaste
        · rw [ite_eq_right hnull] at ht
          exact absurd ht (by simp)
  · rw [ite_eq_right hdom]
    constructor
    · intro ht
      rw [firstSet, Set.mem_ofPred_eq] at ht
      obtain ⟨rest', hd⟩ := ht
      obtain ⟨Z1, Z2, hsplit, h1, h2⟩ :=
        (derives_split_horizontally [Symbol.nt N] rest (.tok t :: rest') G).1 (by simpa using hd)
      rcases Z1 with - | ⟨z, zs⟩
      · obtain ⟨y, hstep, -⟩ :=
          (Relation.ReflTransGen.cases_head h1).resolve_left (by simp)
        obtain ⟨pfx, sym, r, sfx, hsf, -, hprod⟩ := hstep
        have hlen := congrArg List.length hsf
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have hp : pfx.length = 0 := by omega
        have hs : sfx.length = 0 := by omega
        obtain rfl : pfx = [] := List.eq_nil_of_length_eq_zero hp
        obtain rfl : sfx = [] := List.eq_nil_of_length_eq_zero hs
        simp only [List.nil_append, List.append_nil, List.cons.injEq] at hsf
        obtain ⟨hsym, -⟩ := hsf
        injection hsym with hsym'
        subst hsym'
        obtain ⟨prods, hlook, -⟩ := hprod
        exact absurd ⟨prods, hlook⟩ hdom
      · have hz : z = Symbol.tok t := by
          have hhead := congrArg List.head? hsplit
          simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
          exact hhead.symm
        have h1' : Derives G [Symbol.nt N] (Symbol.tok t :: zs) := by
          rw [← hz]
          exact h1
        obtain ⟨y, hstep, -⟩ :=
          (Relation.ReflTransGen.cases_head h1').resolve_left (by simp)
        obtain ⟨pfx, sym, r, sfx, hsf, -, hprod⟩ := hstep
        have hlen := congrArg List.length hsf
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have hp : pfx.length = 0 := by omega
        have hs : sfx.length = 0 := by omega
        obtain rfl : pfx = [] := List.eq_nil_of_length_eq_zero hp
        obtain rfl : sfx = [] := List.eq_nil_of_length_eq_zero hs
        simp only [List.nil_append, List.append_nil, List.cons.injEq] at hsf
        obtain ⟨hsym, -⟩ := hsf
        injection hsym with hsym'
        subst hsym'
        obtain ⟨prods, hlook, -⟩ := hprod
        exact absurd ⟨prods, hlook⟩ hdom
    · intro ht
      exact absurd ht (by simp)

/-- Original `nullable_CONS_NT` (`NTpropertiesScript.sml:75`): a nonterminal
    followed by a word is nullable exactly when the word is, the nonterminal
    has a production, and one such production is nullable. -/
@[hol "HOL/examples/formal-languages/context-free/NTpropertiesScript.sml" "nullable_CONS_NT"]
theorem nullable_CONS_NT {α β : Type} (G : Grammar α β) (n : β) (rest : List (Symbol α β)) :
    nullable G (Symbol.nt (Sum.inl n) :: rest) ↔
      nullable G rest ∧ (∃ prods, G.rules.lookup (Sum.inl n) = some prods) ∧
        ∃ r, (∃ prods, G.rules.lookup (Sum.inl n) = some prods ∧ prods r) ∧
          nullable G r :=
  nullable_cons_nt_gen G (Sum.inl n) rest

/-- Original `nullable_by_singletons` (`NTpropertiesScript.sml:161`): a word is
    nullable exactly when each of its symbols is. -/
@[hol "HOL/examples/formal-languages/context-free/NTpropertiesScript.sml"
  "nullable_by_singletons"]
theorem nullable_by_singletons {α β : Type} (G : Grammar α β) (sf : List (Symbol α β)) :
    nullable G sf ↔ ∀ a, a ∈ sf → nullable G [a] := by
  induction sf with
  | nil =>
    constructor
    · intro _
      simp
    · intro _
      exact nullable_NIL G
  | cons hd tl ih =>
    cases hd with
    | tok t =>
      constructor
      · intro h
        exact absurd h (nullable_CONS_TOK G t tl)
      · intro h
        exact absurd (h (Symbol.tok t) (by simp)) (nullable_CONS_TOK G t [])
    | nt N =>
      rw [nullable_cons_nt_gen, ih]
      constructor
      · rintro ⟨hrest, hdom, hr⟩ a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact (nullable_cons_nt_gen G N []).2 ⟨nullable_NIL G, hdom, hr⟩
        · exact hrest a ha
      · intro h
        have hself : nullable G (Symbol.nt N :: []) := h _ (by simp)
        obtain ⟨-, hdom, hr⟩ := (nullable_cons_nt_gen G N []).1 hself
        exact ⟨fun a ha => h a (by simp [ha]), hdom, hr⟩

/-- Original `nullable_alltrees` (`NTpropertiesScript.sml:472`): a word is
    nullable exactly when each of its symbols heads a valid tree with an empty
    fringe.  HOL's `lfptree` is the Lean `ParseTree α β Unit`. -/
@[hol "HOL/examples/formal-languages/context-free/NTpropertiesScript.sml" "nullable_alltrees"]
theorem nullable_alltrees {α β : Type} (G : Grammar α β) (sf : List (Symbol α β)) :
    nullable G sf ↔ ∀ sym ∈ sf, ∃ pt : ParseTree α β Unit,
      validPtree G pt ∧ treeHead pt = sym ∧ treeFringe pt = [] := by
  constructor
  · intro hn sym hmem
    exact singleton_derives_ptree G sym [] ((nullable_by_singletons G sf).1 hn sym hmem)
  · intro h
    rw [nullable_by_singletons]
    intro sym hmem
    obtain ⟨pt, hv, hh, hf⟩ := h sym hmem
    have hder := valid_ptree_derive pt G hv
    rw [hh, hf] at hder
    exact hder

/-- Original `firstSet_CONS_I` (`NTpropertiesScript.sml:433`): the first set of
    a one-symbol word is contained in that of the word it heads. -/
@[hol "HOL/examples/formal-languages/context-free/NTpropertiesScript.sml" "firstSet_CONS_I"]
theorem firstSet_CONS_I {α β : Type} (tk : α) (G : Grammar α β) (h : Symbol α β)
    (tl : List (Symbol α β)) (htk : tk ∈ firstSet G [h]) :
    tk ∈ firstSet G (h :: tl) := by
  cases h with
  | tok t =>
    rw [firstSet_TOK] at htk ⊢
    exact htk
  | nt N =>
    rw [firstSet_NT] at htk ⊢
    by_cases hdom : ∃ prods, G.rules.lookup N = some prods
    · rw [ite_eq_left hdom, firstSet_NIL] at htk
      rw [ite_eq_left hdom]
      by_cases hnull : nullable G [Symbol.nt N]
      · rw [ite_eq_left hnull, Set.union_empty] at htk
        exact Set.mem_union_left _ htk
      · rw [ite_eq_right hnull, Set.union_empty] at htk
        exact Set.mem_union_left _ htk
    · rw [ite_eq_right hdom] at htk
      exact absurd htk (by simp)

/-- Original `firstSet_singleton` (`NTpropertiesScript.sml:519`): a token is in
    a word's first set exactly when it starts the first set of some symbol
    whose nullable prefix precedes it. -/
@[hol "HOL/examples/formal-languages/context-free/NTpropertiesScript.sml" "firstSet_singleton"]
theorem firstSet_singleton {α β : Type} (tk : α) (G : Grammar α β) (sf : List (Symbol α β)) :
    tk ∈ firstSet G sf ↔
      ∃ p e s, sf = p ++ [e] ++ s ∧ nullable G p ∧ tk ∈ firstSet G [e] := by
  induction sf with
  | nil =>
    constructor
    · intro h
      rw [firstSet_NIL] at h
      exact absurd h (by simp)
    · rintro ⟨p, e, s, hs, -, -⟩
      have hlen := congrArg List.length hs
      simp at hlen
  | cons hd tl ih =>
    cases hd with
    | tok t =>
      rw [firstSet_TOK]
      constructor
      · intro htk
        refine ⟨[], Symbol.tok t, tl, by simp, nullable_NIL G, ?_⟩
        rw [firstSet_TOK]
        exact htk
      · rintro ⟨p, e, s, hs, hnull, htk'⟩
        cases p with
        | nil =>
          rw [List.nil_append, List.singleton_append] at hs
          have he : e = Symbol.tok t := by
            injection hs with h1 _
            exact h1.symm
          rw [he, firstSet_TOK] at htk'
          exact htk'
        | cons p0 p' =>
          rw [List.cons_append] at hs
          injection hs with hp0 _
          rw [← hp0] at hnull
          exact absurd hnull (nullable_CONS_TOK G t p')
    | nt N =>
      rw [firstSet_NT]
      constructor
      · intro htk
        by_cases hdom : ∃ prods, G.rules.lookup N = some prods
        · rw [ite_eq_left hdom] at htk
          rw [Set.mem_union] at htk
          rcases htk with htk | htk
          · rw [Set.mem_iUnion₂] at htk
            obtain ⟨r, ⟨prods, hlook, hmem⟩, hr⟩ := htk
            refine ⟨[], Symbol.nt N, tl, by simp, nullable_NIL G, ?_⟩
            rw [firstSet_NT, ite_eq_left ⟨prods, hlook⟩]
            exact Set.mem_union_left _ (Set.mem_iUnion₂.2 ⟨r, ⟨prods, hlook, hmem⟩, hr⟩)
          · by_cases hnull : nullable G [Symbol.nt N]
            · rw [ite_eq_left hnull] at htk
              obtain ⟨p, e, s, hs, hpn, hte⟩ := ih.1 htk
              refine ⟨Symbol.nt N :: p, e, s, ?_, ?_, hte⟩
              · simp only [List.cons_append]
                rw [hs]
              · rw [nullable_by_singletons]
                intro a ha
                rcases List.mem_cons.mp ha with rfl | ha
                · exact hnull
                · exact (nullable_by_singletons G p).1 hpn a ha
            · rw [ite_eq_right hnull] at htk
              exact absurd htk (by simp)
        · rw [ite_eq_right hdom] at htk
          exact absurd htk (by simp)
      · rintro ⟨p, e, s, hs, hnull, htk'⟩
        cases p with
        | nil =>
          rw [List.nil_append, List.singleton_append] at hs
          injection hs with he _
          rw [← he, firstSet_NT] at htk'
          by_cases hdom : ∃ prods, G.rules.lookup N = some prods
          · rw [ite_eq_left hdom] at htk' ⊢
            rw [firstSet_NIL] at htk'
            by_cases hnull : nullable G [Symbol.nt N]
            · rw [ite_eq_left hnull, Set.union_empty] at htk'
              exact Set.mem_union_left _ htk'
            · rw [ite_eq_right hnull, Set.union_empty] at htk'
              exact Set.mem_union_left _ htk'
          · rw [ite_eq_right hdom] at htk'
            exact absurd htk' (by simp)
        | cons p0 p' =>
          rw [List.cons_append] at hs
          injection hs with hp0 hs'
          rw [← hp0] at hnull
          obtain ⟨hpn, ⟨prods, hlook⟩, hr⟩ := (nullable_cons_nt_gen G N p').1 hnull
          have htl : tk ∈ firstSet G tl := ih.2 ⟨p', e, s, hs', hpn, htk'⟩
          rw [ite_eq_left ⟨prods, hlook⟩]
          refine Set.mem_union_right _ ?_
          rw [ite_eq_left ?_]
          · exact htl
          · simp only [nullable_cons_nt_gen, nullable_NIL, true_and]
            exact ⟨⟨prods, hlook⟩, hr⟩

/-- Original `nts_derive_def` (`NTpropertiesScript.sml:399`): the chain of
    nonterminals whose productions lead, through nullable prefixes, to the
    token.  HOL's chain is a `(β + num) list`; Lean keeps that carrier, so the
    chain can follow numeric keys as well as `mkNT`-style ones. -/
@[hol "HOL/examples/formal-languages/context-free/NTpropertiesScript.sml" "nts_derive_def"]
def ntsDerive {α β : Type} (G : Grammar α β) : List (Sum β Nat) → α → Prop
  | [], _ => False
  | [N], tok =>
    (∃ prods, G.rules.lookup N = some prods) ∧
      ∃ p s, (∃ prods, G.rules.lookup N = some prods ∧
        prods (p ++ [Symbol.tok tok] ++ s)) ∧ nullable G p
  | N1 :: N2 :: NS, tok =>
    (∃ prods, G.rules.lookup N1 = some prods) ∧
      ∃ p s, (∃ prods, G.rules.lookup N1 = some prods ∧
        prods (p ++ [Symbol.nt N2] ++ s)) ∧ nullable G p ∧
        ntsDerive G (N2 :: NS) tok

/-- A non-nullable nonterminal prefix contributes only its own first set:
    nothing after it can reach the head of the derived word. -/
theorem firstSet_nt_cons_of_not_nullable {α β : Type} (G : Grammar α β) {N : Sum β Nat}
    (rest : List (Symbol α β)) (h : ¬ nullable G [Symbol.nt N]) :
    firstSet G (Symbol.nt N :: rest) = firstSet G [Symbol.nt N] := by
  rw [firstSet_NT (rest := rest)]
  rw [firstSet_NT (rest := [])]
  simp only [ite_eq_right h, Set.union_empty]

/-- Along a left-recursive chain whose productions all start with `N` itself or
    with the non-nullable `M`, every derivation from `N` must eventually switch
    to `M`, so the first set of `N` is contained in that of `M`.  This is the
    least-fixed-point step that unfolding `firstSet_NT` alone cannot supply. -/
theorem firstSet_nt_chain_subset {α β : Type} (G : Grammar α β) {N M : Sum β Nat}
    (hM : ¬ nullable G [Symbol.nt M])
    (hprods : ∀ r, (∃ prods, G.rules.lookup N = some prods ∧ prods r) →
      (∃ a, r = Symbol.nt N :: a) ∨ (∃ b, r = Symbol.nt M :: b)) :
    firstSet G [Symbol.nt N] ⊆ firstSet G [Symbol.nt M] := by
  intro tk ht
  obtain ⟨rest, hd⟩ := ht
  have key : ∀ (w : List (Symbol α β)), Derives G [Symbol.nt N] w →
      ∀ (tk : α) (rest : List (Symbol α β)), Derives G w (Symbol.tok tk :: rest) →
        tk ∈ firstSet G [Symbol.nt M] ∨ ∃ tail, w = Symbol.nt N :: tail := by
    intro w hw
    induction hw with
    | refl =>
      intro tk rest _
      exact Or.inr ⟨[], rfl⟩
    | tail hab hbc ih =>
      intro tk rest hder
      have hb : Derives G _ (Symbol.tok tk :: rest) :=
        Relation.ReflTransGen.head hbc hder
      rcases ih tk rest hb with h | ⟨tail', htail'⟩
      · exact Or.inl h
      · obtain ⟨p, sym, rhs, s, hb_eq, hc_eq, prods, hlook, hmem⟩ := hbc
        cases p with
        | nil =>
          rw [htail'] at hb_eq
          simp only [List.nil_append, List.cons_append, List.cons.injEq,
            Symbol.nt.injEq] at hb_eq
          obtain ⟨hsym, hs⟩ := hb_eq
          subst hsym
          subst hs
          rcases hprods rhs ⟨prods, hlook, hmem⟩ with ⟨a, rfl⟩ | ⟨b0, rfl⟩
          · refine Or.inr ⟨a ++ tail', ?_⟩
            rw [hc_eq]
            simp only [List.nil_append, List.cons_append]
          · refine Or.inl ?_
            rw [← firstSet_nt_cons_of_not_nullable G (b0 ++ tail') hM]
            rw [hc_eq] at hder
            simp only [List.nil_append, List.cons_append] at hder
            exact ⟨rest, hder⟩
        | cons p0 ps =>
          rw [htail'] at hb_eq
          simp only [List.cons_append, List.cons.injEq] at hb_eq
          obtain ⟨hp0, -⟩ := hb_eq
          subst hp0
          refine Or.inr ⟨ps ++ rhs ++ s, ?_⟩
          rw [hc_eq]
          simp only [List.cons_append]
  rcases key _ hd tk rest (Relation.ReflTransGen.refl) with h | ⟨tail, htail⟩
  · exact h
  · simp at htail

/-- If every production of the non-nullable `N` has its first set inside that
    of `M`, then so does the first set of `N` itself.  This generalises
    `firstSet_nt_chain_subset` to productions headed by intermediate
    nonterminals whose first sets are already known to sit inside `M`'s. -/
theorem firstSet_nt_subset_of_prods {α β : Type} (G : Grammar α β) {N M : Sum β Nat}
    (hne : ¬ nullable G [Symbol.nt N])
    (hdom : ∃ prods, G.rules.lookup N = some prods)
    (hsub : ∀ r, (∃ prods, G.rules.lookup N = some prods ∧ prods r) →
      firstSet G r ⊆ firstSet G [Symbol.nt M]) :
    firstSet G [Symbol.nt N] ⊆ firstSet G [Symbol.nt M] := by
  intro tk ht
  obtain ⟨prods, hlook⟩ := hdom
  rw [firstSet_NT, ite_eq_left ⟨prods, hlook⟩, ite_eq_right hne, Set.union_empty] at ht
  obtain ⟨r, hr, htk⟩ := Set.mem_iUnion₂.mp ht
  rw [Set.mem_ofPred_eq] at hr
  exact hsub r hr htk

/-- A production's first set sits inside its own nonterminal's first set. -/
theorem firstSet_mem_prod_subset {α β : Type} (G : Grammar α β) {N : Sum β Nat}
    {r : List (Symbol α β)}
    (h : ∃ prods, G.rules.lookup N = some prods ∧ prods r) :
    firstSet G r ⊆ firstSet G [Symbol.nt N] := by
  intro tk ht
  obtain ⟨prods, hlook, hmem⟩ := h
  rw [firstSet_NT, ite_eq_left ⟨prods, hlook⟩, Set.mem_union]
  exact Or.inl (Set.mem_iUnion₂.mpr ⟨r, by
    rw [Set.mem_ofPred_eq]
    exact ⟨prods, hlook, hmem⟩, ht⟩)

/-- A canonical finite list of the rule map's keys, taken from its support
    certificate.  Used only to measure the well-founded recursion of
    `firstSetML` (HOL's `FDOM G.rules`). -/
noncomputable def ruleKeys {α β : Type} (G : Grammar α β) : List (Sum β Nat) :=
  Classical.choose G.rules.finiteSupport

/-- Every key with a rule is in `ruleKeys`. -/
theorem ruleKeys_mem {α β : Type} (G : Grammar α β) {key : Sum β Nat}
    (h : G.rules.lookup key ≠ none) : key ∈ ruleKeys G :=
  Classical.choose_spec G.rules.finiteSupport key h

/-- Boolean test for set non-membership, with its decidability instance fixed
    once so that `simp`/`rw` can match it syntactically. -/
noncomputable def notInSet {γ : Type} (s : Set γ) : γ → Bool := fun k => decide (k ∉ s)

/-- The rule keys not yet unfolded: HOL's `CARD (FDOM G.rules DIFF seen)` as a
    list length. -/
noncomputable def unseenKeys {α β : Type} (G : Grammar α β) (seen : Set (Sum β Nat)) :
    List (Sum β Nat) :=
  (ruleKeys G).filter (notInSet seen)

/-- Filtering out a member strictly shortens a list. -/
private theorem length_filter_lt_of_mem {γ : Type} {l : List γ} {p : γ → Bool} {x : γ}
    (hx : x ∈ l) (hp : p x = false) : (l.filter p).length < l.length := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.filter_cons]
    by_cases hy : p y = true
    · rw [ite_eq_left hy]
      simp only [List.length_cons]
      have hx' : x ∈ ys := by
        rcases List.mem_cons.mp hx with rfl | h
        · exact absurd hp (by simp [hy])
        · exact h
      have := ih hx'
      omega
    · rw [ite_eq_right hy]
      simp only [List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le p ys)

/-- Filtering by "not in `insert x s`" is filtering by "not in `s`" and then
    dropping `x`. -/
private theorem filter_notMem_insert_eq {γ : Type} (l : List γ) (s : Set γ) (x : γ) :
    l.filter (notInSet (insert x s)) =
      (l.filter (notInSet s)).filter (fun k => decide (k ≠ x)) := by
  rw [List.filter_filter]
  congr 1
  funext k
  simp only [notInSet]
  by_cases h1 : k ∈ s
  · have h3 : k ∈ insert x s := by
      rw [Set.mem_insert_iff]
      exact Or.inr h1
    simp [h3, h1]
  · by_cases h2 : k = x
    · subst h2
      simp [h1]
    · have h3 : k ∉ insert x s := by
        rw [Set.mem_insert_iff]
        exact not_or.mpr ⟨h2, h1⟩
      simp [h3, h1, h2]

/-- Unfolding a not-yet-seen key strictly shrinks the unseen set. -/
theorem unseenKeys_insert_length_lt {α β : Type} (G : Grammar α β)
    (seen : Set (Sum β Nat)) {n : Sum β Nat}
    (hlook : G.rules.lookup n ≠ none) (hnotin : n ∉ seen) :
    (unseenKeys G (insert n seen)).length < (unseenKeys G seen).length := by
  have hmem : n ∈ unseenKeys G seen := by
    simp only [unseenKeys, List.mem_filter]
    exact ⟨ruleKeys_mem G hlook, by simpa [notInSet] using hnotin⟩
  simp only [unseenKeys]
  rw [filter_notMem_insert_eq (ruleKeys G) seen n]
  exact length_filter_lt_of_mem hmem (by simp)

/-- Original `firstSetML_def` (`NTpropertiesScript.sml:356`): a computable
    approximation of `firstSet` that records which nonterminals have already
    been unfolded.  The recursion is well founded on the pair
    `(|unseenKeys G seen|, |sf|)`. -/
@[hol "HOL/examples/formal-languages/context-free/NTpropertiesScript.sml" "firstSetML_def"]
noncomputable def firstSetML {α β : Type} (G : Grammar α β) (seen : Set (Sum β Nat)) :
    List (Symbol α β) → Set α
  | [] => ∅
  | Symbol.tok t :: _ => {t}
  | Symbol.nt n :: rest =>
      if h : ∃ prods, G.rules.lookup n = some prods then
        (if n ∈ seen then ∅
         else ⋃ r ∈ {r | h.choose r}, firstSetML G (insert n seen) r) ∪
        (if nullable G [Symbol.nt n] then firstSetML G seen rest else ∅)
      else ∅
termination_by sf => ((unseenKeys G seen).length, sf.length)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ (unseenKeys_insert_length_lt G seen (by
        obtain ⟨prods, hlook⟩ := h
        rw [hlook]
        simp) (by assumption))
    | exact Prod.Lex.right _ (by simp)

/-- `firstSet G [nt N]` sits inside `firstSet G (nt N :: rest)`. -/
private theorem firstSet_nt_subset_cons {α β : Type} (G : Grammar α β) {N : Sum β Nat}
    (hdom : ∃ prods, G.rules.lookup N = some prods) (rest : List (Symbol α β)) :
    firstSet G [Symbol.nt N] ⊆ firstSet G (Symbol.nt N :: rest) := by
  intro tk ht
  obtain ⟨prods, hlook⟩ := hdom
  rw [firstSet_NT (rest := [])] at ht
  rw [ite_eq_left ⟨prods, hlook⟩] at ht
  rw [firstSet_NT]
  rw [ite_eq_left ⟨prods, hlook⟩]
  rw [Set.mem_union] at ht
  rw [Set.mem_union]
  rcases ht with ht | ht
  · exact Or.inl ht
  · by_cases hnull : nullable G [Symbol.nt N]
    · rw [ite_eq_left hnull, firstSet_NIL] at ht
      simp at ht
    · rw [ite_eq_right hnull] at ht
      simp at ht

/-- When `N` is nullable, `firstSet G rest` sits inside `firstSet G (nt N :: rest)`. -/
private theorem firstSet_rest_subset_cons {α β : Type} (G : Grammar α β) {N : Sum β Nat}
    (hdom : ∃ prods, G.rules.lookup N = some prods)
    (hnull : nullable G [Symbol.nt N]) (rest : List (Symbol α β)) :
    firstSet G rest ⊆ firstSet G (Symbol.nt N :: rest) := by
  intro tk ht
  obtain ⟨prods, hlook⟩ := hdom
  rw [firstSet_NT]
  rw [ite_eq_left ⟨prods, hlook⟩]
  rw [ite_eq_left hnull, Set.mem_union]
  exact Or.inr ht

/-- The index set of `firstSetML`'s union, read through `Classical.choose`, is
    exactly the production predicate the grammar supplies. -/
theorem firstSetML_choose_mem {α β : Type} (G : Grammar α β) {N : Sum β Nat}
    {prods : List (Symbol α β) → Prop} (hlook : G.rules.lookup N = some prods)
    (hh : ∃ p, G.rules.lookup N = some p) (r : List (Symbol α β)) :
    hh.choose r ↔ prods r := by
  have hs := hh.choose_spec
  have heq : hh.choose = prods := Option.some.inj (hs.symm.trans hlook)
  rw [heq]

/-- When every production of the head nonterminal is token-headed, the
    approximate first set of the head's word does not depend on the seen set
    (the head itself being unseen), because a token-headed production
    contributes its token whatever has already been unfolded. -/
theorem firstSetML_nt_token {α β : Type} (G : Grammar α β) {N : Sum β Nat}
    {prods : List (Symbol α β) → Prop} (hlook : G.rules.lookup N = some prods)
    (hnull : ¬ nullable G [Symbol.nt N])
    (htok : ∀ r, prods r → ∃ t rest', r = Symbol.tok t :: rest')
    (sn : Set (Sum β Nat)) (rest : List (Symbol α β)) (hN : N ∉ sn) :
    firstSetML G sn (Symbol.nt N :: rest) = firstSetML G ∅ [Symbol.nt N] := by
  have hL : firstSetML G sn (Symbol.nt N :: rest)
      = ⋃ r ∈ {r | (⟨prods, hlook⟩ : ∃ p, G.rules.lookup N = some p).choose r},
          firstSetML G (insert N sn) r := by
    simp only [firstSetML]
    rw [dite_eq_left (⟨prods, hlook⟩ : ∃ p, G.rules.lookup N = some p)]
    rw [ite_eq_right hN]
    rw [ite_eq_right hnull]
    rw [Set.union_empty]
  have hR : firstSetML G ∅ [Symbol.nt N]
      = ⋃ r ∈ {r | (⟨prods, hlook⟩ : ∃ p, G.rules.lookup N = some p).choose r},
          firstSetML G (insert N ∅) r := by
    simp only [firstSetML]
    rw [dite_eq_left (⟨prods, hlook⟩ : ∃ p, G.rules.lookup N = some p)]
    rw [ite_eq_right (by simp)]
    rw [ite_eq_right hnull]
    rw [Set.union_empty]
  rw [hL, hR]
  apply Set.iUnion₂_congr
  intro r hr
  rw [Set.mem_ofPred_eq] at hr
  rw [firstSetML_choose_mem G hlook _ r] at hr
  obtain ⟨t, rest', rfl⟩ := htok r hr
  simp only [firstSetML]

/-- A non-nullable nonterminal head ignores the rest of the word. -/
theorem firstSetML_nt_nonnull_rest {α β : Type} (G : Grammar α β) {M : Sum β Nat}
    (hnull : ¬ nullable G [Symbol.nt M]) (seen : Set (Sum β Nat))
    (rest : List (Symbol α β)) :
    firstSetML G seen (Symbol.nt M :: rest) = firstSetML G seen [Symbol.nt M] := by
  simp only [firstSetML]
  rw [ite_eq_right hnull]
  rw [ite_eq_right hnull]

/-- A nonterminal head already in the seen set contributes nothing. -/
theorem firstSetML_nt_seen {α β : Type} (G : Grammar α β) {N : Sum β Nat}
    (hnull : ¬ nullable G [Symbol.nt N]) (seen : Set (Sum β Nat)) (h : N ∈ seen)
    (rest : List (Symbol α β)) :
    firstSetML G seen (Symbol.nt N :: rest) = ∅ := by
  simp only [firstSetML]
  by_cases hd : ∃ prods, G.rules.lookup N = some prods
  · rw [dite_eq_left hd]
    rw [ite_eq_left h]
    rw [ite_eq_right hnull]
    rw [Set.empty_union]
  · rw [dite_eq_right hd]

/-- The head's own contribution is empty on both sides of the `firstSetML` comparison. -/
theorem firstSetML_nt_self_eq {α β : Type} (G : Grammar α β) {N : Sum β Nat}
    (sn : Set (Sum β Nat)) (hnull : ¬ nullable G [Symbol.nt N])
    (rest' : List (Symbol α β)) :
    firstSetML G (insert N sn) (Symbol.nt N :: rest') =
      firstSetML G (insert N (∅ : Set (Sum β Nat))) (Symbol.nt N :: rest') := by
  rw [firstSetML_nt_seen G hnull (insert N sn) (by simp) rest']
  rw [firstSetML_nt_seen G hnull (insert N (∅ : Set (Sum β Nat))) (by simp) rest']

/-- An unseen nonterminal with token-headed productions contributes the same set
    on both sides of the `firstSetML` comparison. -/
theorem firstSetML_nt_token_eq {α β : Type} (G : Grammar α β) {N M : Sum β Nat}
    (sn : Set (Sum β Nat)) {prodsM : List (Symbol α β) → Prop}
    (hlookM : G.rules.lookup M = some prodsM) (hnullM : ¬ nullable G [Symbol.nt M])
    (htokM : ∀ r', prodsM r' → ∃ t rest'', r' = Symbol.tok t :: rest'')
    (hMN : M ≠ N) (hMsn : M ∉ sn) (rest' : List (Symbol α β)) :
    firstSetML G (insert N sn) (Symbol.nt M :: rest') =
      firstSetML G (insert N (∅ : Set (Sum β Nat))) (Symbol.nt M :: rest') := by
  have hMins : M ∉ insert N sn := by
    rw [Set.mem_insert_iff]
    rintro (rfl | h)
    · exact hMN rfl
    · exact hMsn h
  have hMins0 : M ∉ insert N (∅ : Set (Sum β Nat)) := by
    rw [Set.mem_insert_iff]
    rintro (rfl | h)
    · exact hMN rfl
    · exact h
  rw [firstSetML_nt_nonnull_rest G hnullM (insert N sn) rest']
  rw [firstSetML_nt_nonnull_rest G hnullM (insert N (∅ : Set (Sum β Nat))) rest']
  rw [firstSetML_nt_token G hlookM hnullM htokM (insert N sn) [] hMins]
  rw [firstSetML_nt_token G hlookM hnullM htokM (insert N (∅ : Set (Sum β Nat))) [] hMins0]

/-- When each production of an unseen, non-nullable head contributes the same
    set with and without the extra seen elements, the approximate first set of
    the head's word does not depend on the seen set. -/
theorem firstSetML_nt_flat {α β : Type} (G : Grammar α β) {N : Sum β Nat}
    {prods : List (Symbol α β) → Prop} (hlook : G.rules.lookup N = some prods)
    (hnull : ¬ nullable G [Symbol.nt N])
    (sn : Set (Sum β Nat)) (rest : List (Symbol α β)) (hN : N ∉ sn)
    (hflat : ∀ r, prods r →
      firstSetML G (insert N sn) r =
        firstSetML G (insert N (∅ : Set (Sum β Nat))) r) :
    firstSetML G sn (Symbol.nt N :: rest) = firstSetML G ∅ [Symbol.nt N] := by
  have hL : firstSetML G sn (Symbol.nt N :: rest)
      = ⋃ r ∈ {r | (⟨prods, hlook⟩ : ∃ p, G.rules.lookup N = some p).choose r},
          firstSetML G (insert N sn) r := by
    simp only [firstSetML]
    rw [dite_eq_left (⟨prods, hlook⟩ : ∃ p, G.rules.lookup N = some p)]
    rw [ite_eq_right hN]
    rw [ite_eq_right hnull]
    rw [Set.union_empty]
  have hR : firstSetML G ∅ [Symbol.nt N]
      = ⋃ r ∈ {r | (⟨prods, hlook⟩ : ∃ p, G.rules.lookup N = some p).choose r},
          firstSetML G (insert N (∅ : Set (Sum β Nat))) r := by
    simp only [firstSetML]
    rw [dite_eq_left (⟨prods, hlook⟩ : ∃ p, G.rules.lookup N = some p)]
    rw [ite_eq_right (by simp)]
    rw [ite_eq_right hnull]
    rw [Set.union_empty]
  rw [hL, hR]
  apply Set.iUnion₂_congr
  intro r hr
  rw [Set.mem_ofPred_eq] at hr
  rw [firstSetML_choose_mem G hlook _ r] at hr
  exact hflat r hr

/-- Two unions over the same index set coincide when each left part sits inside
    the corresponding right part and each right part sits inside the whole left
    union. -/
theorem iUnion₂_eq_of {α ι : Type} {S : Set ι} {f g : ι → Set α}
    (hfg : ∀ i ∈ S, f i ⊆ g i) (hgf : ∀ i ∈ S, g i ⊆ ⋃ j ∈ S, f j) :
    (⋃ i ∈ S, f i) = ⋃ i ∈ S, g i := by
  apply Set.Subset.antisymm
  · apply Set.iUnion₂_subset
    intro i hi x hx
    exact Set.mem_iUnion₂.mpr ⟨i, hi, hfg i hi hx⟩
  · intro x hx
    rw [Set.mem_iUnion₂] at hx ⊢
    obtain ⟨i, hi, hmem⟩ := hx
    exact Set.mem_iUnion₂.mp (hgf i hi hmem)

/-- A production that the grammar's rule table contains is in `firstSetML`'s
    union index set. -/
theorem mem_prod_set {α β : Type} (G : Grammar α β) {N : Sum β Nat}
    {prods : List (Symbol α β) → Prop} (hlook : G.rules.lookup N = some prods)
    (hh : ∃ p, G.rules.lookup N = some p) {r : List (Symbol α β)} (hr : prods r) :
    r ∈ {r | hh.choose r} := by
  rw [Set.mem_ofPred_eq]
  exact (firstSetML_choose_mem G hlook hh r).mpr hr

/-- `a` is not in `insert b s` when it differs from `b` and is not in `s`. -/
theorem notMem_insert_of_ne {α : Type} {a b : α} {s : Set α} (h : a ≠ b) (hs : a ∉ s) :
    a ∉ insert b s := by
  rw [Set.mem_insert_iff]
  rintro (rfl | h')
  · exact h rfl
  · exact hs h'

/-- `a` is not in `insert b ∅` when it differs from `b`. -/
theorem notMem_insert_empty {α : Type} {a b : α} (h : a ≠ b) :
    a ∉ insert b (∅ : Set α) := by
  rw [Set.mem_insert_iff]
  rintro (rfl | h')
  · exact h rfl
  · exact h'

/-- Original `firstSetML_firstSet` (`NTpropertiesScript.sml:399`): the
    approximation never exceeds the real first set. -/
@[hol "HOL/examples/formal-languages/context-free/NTpropertiesScript.sml" "firstSetML_firstSet"]
theorem firstSetML_firstSet {α β : Type} (G : Grammar α β) :
    ∀ (seen : Set (Sum β Nat)) (sf : List (Symbol α β)),
      firstSetML G seen sf ⊆ firstSet G sf := by
  refine firstSetML.induct G (fun seen sf => firstSetML G seen sf ⊆ firstSet G sf)
    ?_ ?_ ?_ ?_
  · intro seen tk ht
    simp only [firstSetML] at ht
    simp at ht
  · intro seen t tail tk ht
    rw [firstSet_TOK]
    simp only [firstSetML, Set.mem_singleton_iff] at ht
    exact ht
  · intro seen n rest h ih ihRest tk ht
    have hdom : ∃ prods, G.rules.lookup n = some prods := ⟨h.choose, h.choose_spec⟩
    simp only [firstSetML] at ht
    rw [dite_eq_left h] at ht
    by_cases hseen : n ∈ seen
    · rw [ite_eq_left hseen, Set.empty_union] at ht
      by_cases hnull : nullable G [Symbol.nt n]
      · rw [ite_eq_left hnull] at ht
        exact firstSet_rest_subset_cons G hdom hnull rest (ihRest ht)
      · rw [ite_eq_right hnull] at ht
        simp at ht
    · rw [ite_eq_right hseen, Set.mem_union] at ht
      rcases ht with ht | ht
      · obtain ⟨r, hr, htk⟩ := Set.mem_iUnion₂.mp ht
        exact firstSet_nt_subset_cons G hdom rest
          (firstSet_mem_prod_subset G ⟨h.choose, h.choose_spec, hr⟩ (ih hseen r hr htk))
      · by_cases hnull : nullable G [Symbol.nt n]
        · rw [ite_eq_left hnull] at ht
          exact firstSet_rest_subset_cons G hdom hnull rest (ihRest ht)
        · rw [ite_eq_right hnull] at ht
          simp at ht
  · intro seen n rest hdom tk ht
    simp only [firstSetML] at ht
    rw [dite_eq_right hdom] at ht
    simp at ht

/-- Original `firstSetML_nullable_prefix` (`NTpropertiesScript.sml:420`): a
    nullable prefix contributes only its own first set. -/
@[hol "HOL/examples/formal-languages/context-free/NTpropertiesScript.sml"
  "firstSetML_nullable_prefix"]
theorem firstSetML_nullable_prefix {α β : Type} (x : α) (G : Grammar α β)
    (sn : Set (Sum β Nat)) (sf : List (Symbol α β)) (p : List (Symbol α β))
    (h : x ∈ firstSetML G sn sf ∧ nullable G p) :
    x ∈ firstSetML G sn (p ++ sf) := by
  induction p generalizing sf with
  | nil => simpa using h.1
  | cons hd tl ih =>
    cases hd with
    | tok t => exact absurd h.2 (nullable_CONS_TOK G t tl)
    | nt n =>
      obtain ⟨hrest, hdom, r, hrule, hrnull⟩ := (nullable_cons_nt_gen G n tl).mp h.2
      have ihx : x ∈ firstSetML G sn (tl ++ sf) := ih sf ⟨h.1, hrest⟩
      have hnullnt : nullable G [Symbol.nt n] :=
        (nullable_cons_nt_gen G n []).mpr ⟨nullable_NIL G, hdom, r, hrule, hrnull⟩
      simp only [List.cons_append]
      simp only [firstSetML]
      rw [dite_eq_left hdom]
      rw [ite_eq_left hnullnt, Set.mem_union]
      exact Or.inr ihx

/-- Original `firstSetML_CONS_I` (`NTpropertiesScript.sml:428`): a one-symbol
    word's first set is inside the longer word's. -/
@[hol "HOL/examples/formal-languages/context-free/NTpropertiesScript.sml"
  "firstSetML_CONS_I"]
theorem firstSetML_CONS_I {α β : Type} (tk : α) (G : Grammar α β) (sn : Set (Sum β Nat))
    (h : Symbol α β) (t : List (Symbol α β))
    (hx : tk ∈ firstSetML G sn [h]) : tk ∈ firstSetML G sn (h :: t) := by
  cases h with
  | tok a =>
    simp only [firstSetML, Set.mem_singleton_iff] at hx ⊢
    exact hx
  | nt n =>
    simp only [firstSetML] at hx ⊢
    by_cases hdom : ∃ prods, G.rules.lookup n = some prods
    · rw [dite_eq_left hdom] at hx ⊢
      rw [Set.mem_union] at hx
      rw [Set.mem_union]
      rcases hx with hx | hx
      · exact Or.inl hx
      · by_cases hnull : nullable G [Symbol.nt n]
        · rw [ite_eq_left hnull] at hx
          simp at hx
        · rw [ite_eq_right hnull] at hx
          simp at hx
    · rw [dite_eq_right hdom] at hx ⊢
      simp at hx

/-- Original `distinct_nts_derive_firstSetML` (`NTpropertiesScript.sml:438`):
    a chain of distinct nonterminals that derives the token puts the token in
    the approximate first set of the chain's head, provided the already-seen
    set is disjoint from the chain.  The chain keeps HOL's `(β + num) list`
    carrier, `HD` is the reviewed `holHd`, `ALL_DISTINCT` is `Nodup`, and
    HOL's `set ns ∩ sn = ∅` is `∀ n ∈ ns, n ∉ sn`. -/
@[hol "HOL/examples/formal-languages/context-free/NTpropertiesScript.sml"
  "distinct_nts_derive_firstSetML"]
theorem distinct_nts_derive_firstSetML {α β : Type} (G : Grammar α β)
    (ns : List (Sum β Nat)) (tok : α) :
    ∀ sn : Set (Sum β Nat),
      ntsDerive G ns tok ∧ ns.Nodup ∧ (∀ n ∈ ns, n ∉ sn) →
        tok ∈ firstSetML G sn [Symbol.nt (holHd ns)] := by
  induction ns with
  | nil =>
    intro sn h
    obtain ⟨hder, _, _⟩ := h
    simp only [ntsDerive] at hder
  | cons N ns ih =>
    intro sn h
    obtain ⟨hder, hnodup, hdisj⟩ := h
    have hN : N ∉ sn := hdisj N (by simp)
    cases ns with
    | nil =>
      obtain ⟨hdom, p, s, ⟨prods, hlook, hmem⟩, hpnull⟩ := hder
      have hmem' : hdom.choose (p ++ [Symbol.tok tok] ++ s) := by
        have hs := hdom.choose_spec
        exact (Option.some.inj (hs.symm.trans hlook)).symm ▸ hmem
      simp only [holHd, firstSetML]
      rw [dite_eq_left hdom, ite_eq_right hN, Set.mem_union]
      refine Or.inl ?_
      rw [Set.mem_iUnion₂]
      refine ⟨p ++ [Symbol.tok tok] ++ s, hmem', ?_⟩
      have hbase : tok ∈ firstSetML G (insert N sn) (Symbol.tok tok :: s) := by
        simp only [firstSetML, Set.mem_singleton_iff]
      rw [List.append_assoc]
      exact firstSetML_nullable_prefix tok G (insert N sn)
        (Symbol.tok tok :: s) p ⟨hbase, hpnull⟩
    | cons N2 NS =>
      obtain ⟨hdom, p, s, ⟨prods, hlook, hmem⟩, hpnull, hderTail⟩ := hder
      have hmem' : hdom.choose (p ++ [Symbol.nt N2] ++ s) := by
        have hs := hdom.choose_spec
        exact (Option.some.inj (hs.symm.trans hlook)).symm ▸ hmem
      have hNnot : N ∉ N2 :: NS := (List.nodup_cons.mp hnodup).1
      have hnodupTail : (N2 :: NS).Nodup := (List.nodup_cons.mp hnodup).2
      have hdisjTail : ∀ n ∈ N2 :: NS, n ∉ insert N sn := by
        intro n hn
        rw [Set.mem_insert_iff]
        rintro (h | h)
        · exact hNnot (h ▸ hn)
        · exact hdisj n (List.mem_cons_of_mem N hn) h
      simp only [holHd, firstSetML]
      rw [dite_eq_left hdom, ite_eq_right hN, Set.mem_union]
      refine Or.inl ?_
      rw [Set.mem_iUnion₂]
      refine ⟨p ++ [Symbol.nt N2] ++ s, hmem', ?_⟩
      have htail : tok ∈ firstSetML G (insert N sn)
          [Symbol.nt N2] := by
        simpa only [holHd] using ih (insert N sn) ⟨hderTail, hnodupTail, hdisjTail⟩
      have hstep : tok ∈ firstSetML G (insert N sn)
          (Symbol.nt N2 :: s) :=
        firstSetML_CONS_I tok G (insert N sn) (Symbol.nt N2) s htail
      rw [List.append_assoc]
      exact firstSetML_nullable_prefix tok G (insert N sn)
        (Symbol.nt N2 :: s) p ⟨hstep, hpnull⟩

/-- Original `nts_derive_APPEND_E` (`NTpropertiesScript.sml:406`): a derivation
    chain that ends in a non-empty suffix already derives from that suffix.  The
    chain keeps HOL's `(β + num) list` carrier. -/
@[hol "HOL/examples/formal-languages/context-free/NTpropertiesScript.sml"
  "nts_derive_APPEND_E"]
theorem ntsDerive_append_E {α β : Type} (G : Grammar α β) (n1 n2 : List (Sum β Nat)) (t : α)
    (h : ntsDerive G (n1 ++ n2) t ∧ n2 ≠ []) : ntsDerive G n2 t := by
  induction n1 with
  | nil => simpa using h.1
  | cons N n1 ih =>
    cases n1 with
    | nil =>
      cases n2 with
      | nil => exact absurd rfl h.2
      | cons N2 NS =>
        simp only [List.cons_append, List.nil_append, ntsDerive] at h
        obtain ⟨_, _, _, _, _, hderTail⟩ := h.1
        exact hderTail
    | cons N2 NS =>
      simp only [List.cons_append, ntsDerive] at h
      obtain ⟨_, _, _, _, _, hderTail⟩ := h.1
      exact ih ⟨hderTail, h.2⟩

/-- If the flattened fringe of a list of trees is empty, every tree's own
    fringe is empty. -/
private theorem treeFringe_eq_nil_of_treesFringe {α β loc : Type}
    (ts : List (ParseTree α β loc)) (h : treesFringe ts = []) :
    ∀ t ∈ ts, treeFringe t = [] := by
  induction ts with
  | nil => simp
  | cons c cs ih =>
    rw [treesFringe] at h
    simp only [List.append_eq_nil_iff] at h
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h.1
    · exact ih h.2 t ht

/-- Original `MEM_last_strip` (`NTpropertiesScript.sml:485`, local): a member of
    a list splits the list at its last occurrence. -/
private theorem mem_last_strip {β : Type} (e : β) :
    ∀ l : List β, e ∈ l → ∃ p s, l = p ++ [e] ++ s ∧ e ∉ s := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    intro hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · subst hEq
      by_cases het : e ∈ t
      · obtain ⟨p, s, ht, hs⟩ := ih het
        refine ⟨e :: p, s, ?_, hs⟩
        rw [ht]
        simp
      · exact ⟨[], t, by simp, het⟩
    · obtain ⟨p, s, ht, hs⟩ := ih hmem
      refine ⟨a :: p, s, ?_, hs⟩
      rw [ht]
      simp

/-- Original `heads_give_first` (`NTpropertiesScript.sml:452`, local): the first
    tree with a non-empty fringe contributes the leading token, and every tree
    before it has an empty fringe. -/
private theorem heads_give_first {α β : Type} (subs : List (ParseTree α β Unit)) (tk : α)
    (rest : List (Symbol α β)) (h : treesFringe subs = Symbol.tok tk :: rest) :
    ∃ p sym s r0, p ++ [sym] ++ s = subs ∧ treeFringe sym = Symbol.tok tk :: r0 ∧
      treesFringe p = [] := by
  induction subs with
  | nil => simp [treesFringe] at h
  | cons c cs ih =>
    rw [treesFringe] at h
    cases hc : treeFringe c with
    | nil =>
      rw [hc] at h
      simp only [List.nil_append] at h
      obtain ⟨p, sym, s, r0, hsplit, hfr, hflat⟩ := ih h
      refine ⟨c :: p, sym, s, r0, by simp [hsplit], hfr, ?_⟩
      rw [treesFringe]
      simp [hc, hflat]
    | cons x xs =>
      rw [hc] at h
      simp only [List.cons_append] at h
      obtain ⟨hx, -⟩ := List.cons.inj h
      refine ⟨[], c, cs, xs, by simp, ?_, by simp [treesFringe]⟩
      rw [hc, hx]

/-- The induction step behind `firstSet_nts_derive`, generalised over the
    nonterminal so that the child trees can be fed different heads. -/
private theorem firstSet_nts_derive_aux {α β : Type} (G : Grammar α β) (tk : α)
    (pt : ParseTree α β Unit) (rest : List (Symbol α β)) (N : Sum β Nat)
    (hhead : treeHead pt = Symbol.nt N) (hvalid : validPtree G pt)
    (hfringe : treeFringe pt = Symbol.tok tk :: rest) :
    ∃ Ns : List (Sum β Nat), Ns.Nodup ∧ ntsDerive G Ns tk ∧ holHd Ns = N := by
  revert rest N hhead hvalid hfringe
  refine ParseTree.rec
    (motive_1 := fun pt => ∀ (rest : List (Symbol α β)) (N : Sum β Nat),
      treeHead pt = Symbol.nt N → validPtree G pt → treeFringe pt = Symbol.tok tk :: rest →
        ∃ Ns : List (Sum β Nat), Ns.Nodup ∧ ntsDerive G Ns tk ∧ holHd Ns = N)
    (motive_2 := fun ts => ∀ t ∈ ts,
      ∀ (rest : List (Symbol α β)) (N : Sum β Nat),
        treeHead t = Symbol.nt N → validPtree G t → treeFringe t = Symbol.tok tk :: rest →
          ∃ Ns : List (Sum β Nat), Ns.Nodup ∧ ntsDerive G Ns tk ∧ holHd Ns = N)
    ?_ ?_ ?_ ?_ pt
  · intro ⟨sym, _⟩ rest N hhead _ hfringe
    simp only [treeHead, treeFringe] at hhead hfringe
    obtain ⟨hsym, -⟩ := List.cons.inj hfringe
    rw [hsym] at hhead
    exact absurd hhead (by simp)
  · intro ⟨rule, _⟩ children ihAll rest N hhead hvalid hfringe
    simp only [treeHead] at hhead
    have hrule : rule = N := by simpa using hhead
    simp only [validPtree] at hvalid
    obtain ⟨⟨prods, hlook, hprod⟩, hvalidChildren⟩ := hvalid
    have hfringe' : treesFringe children = Symbol.tok tk :: rest := by
      simpa only [treeFringe] using hfringe
    obtain ⟨p, sym, s, r0, hsplit, hfr, hflat⟩ := heads_give_first children tk rest hfringe'
    have hnullable : nullable G (p.map treeHead) := by
      rw [nullable_alltrees]
      intro sym' hmem
      obtain ⟨c, hc, hc2⟩ := List.mem_map.mp hmem
      refine ⟨c, hvalidChildren c ?_, hc2, ?_⟩
      · rw [← hsplit]
        exact List.mem_append_left _ (List.mem_append_left _ hc)
      · exact treeFringe_eq_nil_of_treesFringe p hflat c hc
    have hlook' : G.rules.lookup N = some prods := by
      rw [← hrule]
      exact hlook
    cases sym with
    | leaf p2 =>
      obtain ⟨s0, _⟩ := p2
      simp only [treeFringe] at hfr
      obtain ⟨hs0, -⟩ := List.cons.inj hfr
      have hmap : children.map treeHead =
          (p.map treeHead) ++ [Symbol.tok tk] ++ (s.map treeHead) := by
        rw [← hsplit, List.map_append, List.map_append]
        simp [treeHead, hs0]
      have hprod' : prods ((p.map treeHead) ++ [Symbol.tok tk] ++ (s.map treeHead)) := by
        rw [← hmap]
        exact hprod
      refine ⟨[N], by simp, ?_, by simp [holHd]⟩
      simp only [ntsDerive]
      exact ⟨⟨prods, hlook'⟩, p.map treeHead, s.map treeHead,
        ⟨prods, hlook', hprod'⟩, hnullable⟩
    | node rn cs2 =>
      have hsymMem : (ParseTree.node rn cs2 : ParseTree α β Unit) ∈ children := by
        rw [← hsplit]
        exact List.mem_append_left s
          (List.mem_append_right p (List.mem_singleton_self (ParseTree.node rn cs2)))
      obtain ⟨Ns, hnodup, hder, hhd⟩ :=
        ihAll (.node rn cs2) hsymMem r0 rn.1 rfl (hvalidChildren _ hsymMem) hfr
      have hNsNe : Ns ≠ [] := by
        intro hnil
        rw [hnil] at hder
        simp only [ntsDerive] at hder
      obtain ⟨N2, NS, rfl⟩ : ∃ N2 NS, Ns = N2 :: NS := by
        cases hNs : Ns with
        | nil => exact absurd hNs hNsNe
        | cons N2 NS => exact ⟨N2, NS, rfl⟩
      simp only [holHd] at hhd
      have hmap : children.map treeHead =
          (p.map treeHead) ++ [Symbol.nt N2] ++ (s.map treeHead) := by
        rw [← hsplit, List.map_append, List.map_append]
        simp [treeHead, hhd]
      have hprod' : prods ((p.map treeHead) ++ [Symbol.nt N2] ++ (s.map treeHead)) := by
        rw [← hmap]
        exact hprod
      by_cases hmem : N ∈ N2 :: NS
      · obtain ⟨Ns0, Ns1, hNsSplit, hnotin⟩ := mem_last_strip N (N2 :: NS) hmem
        have hnodupSplit : (Ns0 ++ [N] ++ Ns1).Nodup := hNsSplit ▸ hnodup
        obtain ⟨-, hnodupNs1, -⟩ := List.nodup_append.mp hnodupSplit
        have hderNs' : ntsDerive G (Ns0 ++ N :: Ns1) tk := by
          have h' : ntsDerive G (Ns0 ++ [N] ++ Ns1) tk := hNsSplit ▸ hder
          simpa [List.append_assoc] using h'
        have hder1 : ntsDerive G (N :: Ns1) tk :=
          ntsDerive_append_E G Ns0 (N :: Ns1) tk ⟨hderNs', by simp⟩
        exact ⟨N :: Ns1, List.nodup_cons.mpr ⟨hnotin, hnodupNs1⟩, hder1, by simp [holHd]⟩
      · refine ⟨N :: N2 :: NS, List.nodup_cons.mpr ⟨hmem, hnodup⟩, ?_, by simp [holHd]⟩
        simp only [ntsDerive]
        exact ⟨⟨prods, hlook'⟩, p.map treeHead, s.map treeHead,
          ⟨prods, hlook', hprod'⟩, hnullable, hder⟩
  · intro t ht
    simp at ht
  · intro head tail ihHead ihTail t ht rest N hhead hvalid hfringe
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ihHead rest N hhead hvalid hfringe
    · exact ihTail t ht rest N hhead hvalid hfringe

/-- Original `firstSet_nts_derive` (`NTpropertiesScript.sml:491`): a token in
    the first set of a nonterminal begins a chain of distinct nonterminals that
    derives it.  The chain keeps HOL's `(β + num) list` carrier and `HD` is the
    reviewed `holHd`. -/
@[hol "HOL/examples/formal-languages/context-free/NTpropertiesScript.sml"
  "firstSet_nts_derive"]
theorem firstSet_nts_derive {α β : Type} (tk : α) (G : Grammar α β) (N : Sum β Nat)
    (h : tk ∈ firstSet G [Symbol.nt N]) :
    ∃ Ns : List (Sum β Nat), Ns.Nodup ∧ ntsDerive G Ns tk ∧ holHd Ns = N := by
  obtain ⟨pt, rest, hhead, hvalid, hfringe⟩ := IN_firstSet tk G (Symbol.nt N) h
  exact firstSet_nts_derive_aux G tk pt rest N hhead hvalid hfringe

/-- Original `firstSet_firstSetML` (`NTpropertiesScript.sml:543`): every token
    in the first set is in the approximate first set. -/
@[hol "HOL/examples/formal-languages/context-free/NTpropertiesScript.sml"
  "firstSet_firstSetML"]
theorem firstSet_firstSetML {α β : Type} (tk : α) (G : Grammar α β)
    (sf : List (Symbol α β)) (h : tk ∈ firstSet G sf) : tk ∈ firstSetML G ∅ sf := by
  rw [firstSet_singleton] at h
  obtain ⟨p, e, s, hsf, hpnull, hfirst⟩ := h
  rw [hsf, List.append_assoc]
  have hstep : tk ∈ firstSetML G ∅ ([e] ++ s) := by
    refine firstSetML_CONS_I tk G ∅ e s ?_
    cases e with
    | tok t =>
      rw [firstSet_TOK G t []] at hfirst
      rw [Set.mem_singleton_iff] at hfirst
      rw [hfirst]
      simp only [firstSetML, Set.mem_singleton_iff]
    | nt N =>
      obtain ⟨Ns, hnodup, hder, hhd⟩ := firstSet_nts_derive tk G N hfirst
      have hmem := distinct_nts_derive_firstSetML G Ns tk ∅ ⟨hder, hnodup, by simp⟩
      simpa [hhd] using hmem
  exact firstSetML_nullable_prefix tk G ∅ ([e] ++ s) p ⟨hstep, hpnull⟩

/-- Original `firstSetML_eqn` (`NTpropertiesScript.sml:555`): the approximation
    started from the empty seen set is the first set itself. -/
@[hol "HOL/examples/formal-languages/context-free/NTpropertiesScript.sml" "firstSetML_eqn"]
theorem firstSetML_eqn {α β : Type} (G : Grammar α β) (sf : List (Symbol α β)) :
    firstSet G sf = firstSetML G ∅ sf := by
  ext tk
  exact ⟨fun h => firstSet_firstSetML tk G sf h,
    fun h => firstSetML_firstSet G ∅ sf h⟩

end Flapjack.Misc.Grammar
