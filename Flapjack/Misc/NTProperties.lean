module

public import Flapjack.Misc.GrammarTheory

@[expose] public section

namespace Flapjack.Misc.Grammar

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
@[hol "HOL/examples/formal-languages/context-free/NTpropertiesScript.sml" "nullable_CONS_NT"]
theorem nullable_CONS_NT {α β : Type} (G : Grammar α β) (n : β) (rest : List (Symbol α β)) :
    nullable G (Symbol.nt (Sum.inl n) :: rest) ↔
      nullable G rest ∧ (∃ prods, G.rules.lookup (Sum.inl n) = some prods) ∧
        ∃ r, (∃ prods, G.rules.lookup (Sum.inl n) = some prods ∧ prods r) ∧
          nullable G r := by
  constructor
  · intro h
    obtain ⟨sf1, sf2, hnil, hn1, hrest⟩ :=
      (derives_split_horizontally [Symbol.nt (Sum.inl n)] rest [] G).1 (by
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
    have hstep : Derive G (Symbol.nt (Sum.inl n) :: rest) (r ++ rest) :=
      ⟨[], Sum.inl n, r, rest, by simp, by simp, prods', hlook', hmem⟩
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

end Flapjack.Misc.Grammar
