module

public import Flapjack.Misc.Grammar
public import Mathlib.Data.Set.Lattice

@[expose] public section

/-! `grammarScript.sml`'s language theory: the fringe/location observations of
parse trees, the `language` of a grammar, the single-step `derive` relation and
its reflexive-transitive closure `derives`.  HOL's `derives` overload is the
Lean abbreviation `Derives`, definitionally `Relation.ReflTransGen (Derive G)`;
HOL's `sym ∈ FDOM G.rules ∧ rhs ∈ G.rules ' sym` is the reviewed
`G.rules.lookup sym = some rhs` form and `MAP TOK ts` is `ts.map Symbol.tok`. -/
namespace Flapjack.Misc.Grammar

open Flapjack.Misc.Location


/-- Original `MAP_TKI_11` (`grammarScript.sml:84`): pairing tokens with their
    locations is injective on lists. -/
@[hol "HOL/examples/formal-languages/context-free/grammarScript.sml" "MAP_TKI_11"]
theorem MAP_TKI_11 {α β γ : Type} (l1 l2 : List (α × γ)) :
    l1.map (fun p => ((Symbol.tok p.1 : Symbol α β), p.2)) =
        l2.map (fun p => ((Symbol.tok p.1 : Symbol α β), p.2)) ↔ l1 = l2 := by
  constructor
  · intro h
    induction l1 generalizing l2 with
    | nil =>
      cases l2 with
      | nil => rfl
      | cons y ys => simp at h
    | cons x xs ih =>
      cases l2 with
      | nil => simp at h
      | cons y ys =>
        simp only [List.map_cons, List.cons.injEq] at h
        obtain ⟨hhead, htail⟩ := h
        simp only [Prod.mk.injEq, Symbol.tok.injEq] at hhead
        obtain ⟨hx, hl⟩ := hhead
        have hxy : x = y := Prod.ext hx hl
        rw [hxy, ih ys htail]
  · rintro rfl
    rfl

/-- Internal helper for `ptree_fringe_real_fringe`: the flattened fringe of a
    list of trees is the mapped location-bearing fringe. -/
theorem treesFringe_realFringe {α β loc : Type} :
    ∀ ts : List (ParseTree α β loc),
      (∀ t, t ∈ ts → treeFringe t = (realFringe t).map Prod.fst) →
      treesFringe ts = (treesRealFringe ts).map Prod.fst := by
  intro ts
  induction ts with
  | nil =>
    intro _
    simp [treesFringe, treesRealFringe]
  | cons t rest ih =>
    intro h
    simp only [treesFringe, treesRealFringe, List.map_append]
    rw [h t (by simp)]
    rw [ih (fun u hu => h u (by simp [hu]))]

/-- Original `ptree_fringe_real_fringe` (`grammarScript.sml:88`): the token
    fringe is the location-bearing fringe with its locations dropped. -/
@[hol "HOL/examples/formal-languages/context-free/grammarScript.sml" "ptree_fringe_real_fringe"]
theorem ptree_fringe_real_fringe {α β loc : Type} (pt : ParseTree α β loc) :
    treeFringe pt = (realFringe pt).map Prod.fst :=
  ParseTree.rec
    (motive_1 := fun tree => treeFringe tree = (realFringe tree).map Prod.fst)
    (motive_2 := fun ts => ∀ t, t ∈ ts → treeFringe t = (realFringe t).map Prod.fst)
    (fun p => by
      obtain ⟨sym, l⟩ := p
      simp only [treeFringe.eq_1, realFringe.eq_1, List.map_cons, List.map_nil])
    (fun n children ih => by
      simp only [treeFringe.eq_2, realFringe.eq_2]
      exact treesFringe_realFringe children ih)
    (fun _ => by simp)
    (fun head tail ihhead ihtail => by
      intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ihhead
      · exact ihtail t ht)
    pt

/-- Original `LENGTH_real_fringe` (`grammarScript.sml:96`): the two fringes have
    the same length. -/
@[hol "HOL/examples/formal-languages/context-free/grammarScript.sml" "LENGTH_real_fringe"]
theorem LENGTH_real_fringe {α β loc : Type} (pt : ParseTree α β loc) :
    (realFringe pt).length = (treeFringe pt).length := by
  rw [ptree_fringe_real_fringe]
  simp

/-- Original `valid_lptree_thm` (`grammarScript.sml:118`): a location-bearing
    tree is valid when its node locations are the merge of its children's and
    every node is a production of the grammar. -/
@[hol "HOL/examples/formal-languages/context-free/grammarScript.sml" "valid_lptree_thm"
  (fmap_as_finite_support := [rules])]
theorem valid_lptree_thm {α β : Type} (G : Grammar α β) :
    (∀ (p : Symbol α β × Locs), validLptree G (.leaf p) ↔ True) ∧
      ∀ (n : Sum β Nat) (l : Locs) (children : List (ParseTree α β Locs)),
        validLptree G (.node (n, l) children) ↔
          l = treeListLoc children ∧
            (∃ productions, G.rules.lookup n = some productions ∧
              productions (children.map treeHead)) ∧
            ∀ child, child ∈ children → validLptree G child := by
  constructor
  · intro p
    simp [validLptree, validLocs, validPtree]
  · intro n l children
    simp only [validLptree, validLocs, validPtree]
    constructor
    · rintro ⟨⟨hl, hloc⟩, ⟨⟨prods, hlook, hmem⟩, hvalid⟩⟩
      exact ⟨hl, ⟨⟨prods, hlook, hmem⟩, fun c hc => ⟨hloc c hc, hvalid c hc⟩⟩⟩
    · rintro ⟨hl, ⟨⟨prods, hlook, hmem⟩, hvalid⟩⟩
      exact ⟨⟨hl, fun c hc => (hvalid c hc).1⟩, ⟨⟨prods, hlook, hmem⟩,
        fun c hc => (hvalid c hc).2⟩⟩

/-- Original `language_def` (`grammarScript.sml:127`): the language of a grammar
    is the set of token lists whose trees are complete. -/
@[hol "HOL/examples/formal-languages/context-free/grammarScript.sml" "language_def"
  (fmap_as_finite_support := [rules])]
noncomputable def Language {α β : Type} (G : Grammar α β) : Set (List α) :=
  {ts | ∃ pt : ParseTree α β Unit, completePtree G pt ∧ treeFringe pt = ts.map Symbol.tok}

/-- Original `derive_def` (`grammarScript.sml:134`): one rewriting step replaces
    a nonterminal by one of its productions. -/
@[hol "HOL/examples/formal-languages/context-free/grammarScript.sml" "derive_def"]
def Derive {α β : Type} (G : Grammar α β) (sf1 sf2 : List (Symbol α β)) : Prop :=
  ∃ (p : List (Symbol α β)) (sym : Sum β Nat) (rhs : List (Symbol α β))
    (s : List (Symbol α β)),
    sf1 = p ++ [Symbol.nt sym] ++ s ∧ sf2 = p ++ rhs ++ s ∧
      ∃ productions, G.rules.lookup sym = some productions ∧ productions rhs

/-- HOL's `derives` overload: the reflexive-transitive closure of `derive`. -/
abbrev Derives {α β : Type} (G : Grammar α β) : List (Symbol α β) → List (Symbol α β) → Prop :=
  Relation.ReflTransGen (Derive G)

/-- Original `derive_common_prefix` (`grammarScript.sml:142`): a rewrite step is
    preserved by a common prefix. -/
@[hol "HOL/examples/formal-languages/context-free/grammarScript.sml" "derive_common_prefix"]
theorem derive_common_prefix {α β : Type} (G : Grammar α β) {sf1 sf2 : List (Symbol α β)}
    (p : List (Symbol α β)) (h : Derive G sf1 sf2) : Derive G (p ++ sf1) (p ++ sf2) := by
  obtain ⟨pre, sym, rhs, s, hsf1, hsf2, hlook⟩ := h
  refine ⟨p ++ pre, sym, rhs, s, ?_, ?_, hlook⟩
  · simp only [hsf1, List.append_assoc]
  · simp only [hsf2, List.append_assoc]

/-- Original `derive_common_suffix` (`grammarScript.sml:147`): a rewrite step is
    preserved by a common suffix. -/
@[hol "HOL/examples/formal-languages/context-free/grammarScript.sml" "derive_common_suffix"]
theorem derive_common_suffix {α β : Type} (G : Grammar α β) {sf1 sf2 : List (Symbol α β)}
    (s : List (Symbol α β)) (h : Derive G sf1 sf2) : Derive G (sf1 ++ s) (sf2 ++ s) := by
  obtain ⟨pre, sym, rhs, tail, hsf1, hsf2, hlook⟩ := h
  refine ⟨pre, sym, rhs, tail ++ s, ?_, ?_, hlook⟩
  · simp only [hsf1, List.append_assoc]
  · simp only [hsf2, List.append_assoc]

/-- Original `derive_paste_horizontally` (`grammarScript.sml:152`): two rewrite
    steps on adjacent words compose. -/
@[hol "HOL/examples/formal-languages/context-free/grammarScript.sml" "derive_paste_horizontally"]
theorem derive_paste_horizontally {α β : Type} (G : Grammar α β)
    {sf11 sf12 sf21 sf22 : List (Symbol α β)}
    (h : Derive G sf11 sf12 ∧ Derive G sf21 sf22) :
    Derives G (sf11 ++ sf21) (sf12 ++ sf22) := by
  obtain ⟨h1, h2⟩ := h
  exact Relation.ReflTransGen.trans
    (Relation.ReflTransGen.single (derive_common_suffix G sf21 h1))
    (Relation.ReflTransGen.single (derive_common_prefix G sf12 h2))

/-- Original `FLAT_EQ_NIL` (`grammarScript.sml:230`): a flattened list is
    empty exactly when every element is empty. -/
@[hol "HOL/examples/formal-languages/context-free/grammarScript.sml" "FLAT_EQ_NIL"]
theorem FLAT_EQ_NIL {α : Type} (l : List (List α)) :
    l.flatten = [] ↔ ∀ e, e ∈ l → e = [] := by
  induction l with
  | nil => simp
  | cons e rest ih =>
    simp only [List.flatten_cons, List.append_eq_nil_iff, List.mem_cons]
    constructor
    · rintro ⟨he, hrest⟩ x (rfl | hx)
      · exact he
      · exact ih.mp hrest x hx
    · intro h
      exact ⟨h e (Or.inl rfl), ih.mpr (fun x hx => h x (Or.inr hx))⟩

/-- Original `derive_1NT` (`grammarScript.sml:158`): a one-symbol word rewrites
    exactly to one of the symbol's productions. -/
@[hol "HOL/examples/formal-languages/context-free/grammarScript.sml" "derive_1NT"]
theorem derive_1NT {α β : Type} (G : Grammar α β) (sym : Sum β Nat)
    (l : List (Symbol α β)) :
    Derive G [Symbol.nt sym] l ↔
      ∃ productions, G.rules.lookup sym = some productions ∧ productions l := by
  constructor
  · rintro ⟨p, sym', rhs, s, hsf1, hsf2, hlook⟩
    have hlen := congrArg List.length hsf1
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hp : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hp, hs, List.nil_append, List.append_nil] at hsf1
    simp only [List.cons.injEq, Symbol.nt.injEq] at hsf1
    obtain ⟨hsym, _⟩ := hsf1
    rw [← hsym] at hlook
    rw [hp, hs, List.nil_append, List.append_nil] at hsf2
    rw [← hsf2] at hlook
    exact hlook
  · rintro ⟨productions, hlook, hmem⟩
    exact ⟨[], sym, l, [], by simp, by simp, productions, hlook, hmem⟩

/-- Original `derives_common_prefix` (`grammarScript.sml:163`): every rewrite
    sequence is preserved by a common prefix. -/
@[hol "HOL/examples/formal-languages/context-free/grammarScript.sml" "derives_common_prefix"]
theorem derives_common_prefix {α β : Type} (G : Grammar α β)
    (sf1 sf2 p : List (Symbol α β)) (h : Derives G sf1 sf2) :
    Derives G (p ++ sf1) (p ++ sf2) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hbc ih => exact Relation.ReflTransGen.tail ih (derive_common_prefix G p hbc)

/-- Original `derives_common_suffix` (`grammarScript.sml:171`): every rewrite
    sequence is preserved by a common suffix. -/
@[hol "HOL/examples/formal-languages/context-free/grammarScript.sml" "derives_common_suffix"]
theorem derives_common_suffix {α β : Type} (G : Grammar α β)
    (sf1 sf2 s : List (Symbol α β)) (h : Derives G sf1 sf2) :
    Derives G (sf1 ++ s) (sf2 ++ s) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hbc ih => exact Relation.ReflTransGen.tail ih (derive_common_suffix G s hbc)

/-- Original `derives_paste_horizontally` (`grammarScript.sml:179`): two rewrite
    sequences on adjacent words compose. -/
@[hol "HOL/examples/formal-languages/context-free/grammarScript.sml" "derives_paste_horizontally"]
theorem derives_paste_horizontally {α β : Type} (G : Grammar α β)
    {sf11 sf12 sf21 sf22 : List (Symbol α β)}
    (h : Derives G sf11 sf12 ∧ Derives G sf21 sf22) :
    Derives G (sf11 ++ sf21) (sf12 ++ sf22) := by
  obtain ⟨h1, h2⟩ := h
  exact Relation.ReflTransGen.trans
    (derives_common_suffix G sf11 sf12 sf21 h1)
    (derives_common_prefix G sf21 sf22 sf12 h2)
/-- Original `derives_leading_nonNT_E` (`grammarScript.sml:399`): a rewrite
    sequence that starts with a nonterminal outside the grammar keeps that
    nonterminal at the front. -/
@[hol "HOL/examples/formal-languages/context-free/grammarScript.sml" "derives_leading_nonNT_E"]
theorem derives_leading_nonNT_E {α β : Type} (N : Sum β Nat) (G : Grammar α β)
    (rest Y : List (Symbol α β))
    (h : G.rules.lookup N = none ∧ Derives G (Symbol.nt N :: rest) Y) :
    ∃ rest', Y = Symbol.nt N :: rest' ∧ Derives G rest rest' := by
  obtain ⟨hnone, h⟩ := h
  have key : ∀ (X Y : List (Symbol α β)), Derives G X Y →
      ∀ (M : Sum β Nat) (r : List (Symbol α β)),
        G.rules.lookup M = none → X = Symbol.nt M :: r →
        ∃ r', Y = Symbol.nt M :: r' ∧ Derives G r r' := by
    intro X Y hXY
    induction hXY with
    | refl =>
      intro M r _ hX
      exact ⟨r, hX, Relation.ReflTransGen.refl⟩
    | tail hab hbc ih =>
      intro M r hnone' hX
      obtain ⟨r', hZ, hd⟩ := ih M r hnone' hX
      obtain ⟨p, sym, rhs, s, hsf1, hsf2, hlook⟩ := hbc
      rw [hZ] at hsf1
      cases p with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq, Symbol.nt.injEq] at hsf1
        obtain ⟨hsym, _⟩ := hsf1
        rw [← hsym, hnone'] at hlook
        exact absurd hlook (by simp)
      | cons x xs =>
        simp only [List.cons_append, List.cons.injEq] at hsf1
        obtain ⟨hNx, hrest⟩ := hsf1
        refine ⟨xs ++ rhs ++ s, ?_, ?_⟩
        · simp only [hsf2, ← hNx, List.cons_append]
        · have hstep : Derive G r' (xs ++ rhs ++ s) := by
            exact ⟨xs, sym, rhs, s, hrest, rfl, hlook⟩
          exact Relation.ReflTransGen.tail hd hstep
  exact key _ _ h N rest hnone rfl

/-- Original `derives_leading_nonNT` (`grammarScript.sml:415`): the same for
    the reflexive-transitive closure, both directions. -/
@[hol "HOL/examples/formal-languages/context-free/grammarScript.sml" "derives_leading_nonNT"]
theorem derives_leading_nonNT {α β : Type} (N : Sum β Nat) (G : Grammar α β)
    (rest Y : List (Symbol α β)) (hnone : G.rules.lookup N = none) :
    Derives G (Symbol.nt N :: rest) Y ↔
      ∃ rest', Y = Symbol.nt N :: rest' ∧ Derives G rest rest' := by
  constructor
  · intro h
    exact derives_leading_nonNT_E N G rest Y ⟨hnone, h⟩
  · rintro ⟨rest', rfl, hd⟩
    have hpaste := derives_paste_horizontally G
      (sf11 := [Symbol.nt N]) (sf12 := [Symbol.nt N]) (sf21 := rest) (sf22 := rest')
      ⟨Relation.ReflTransGen.refl, hd⟩
    simpa using hpaste


/-- Original `valid_ptree_derive` (`grammarScript.sml:193`): a valid tree
    derives its fringe from its head. -/
@[hol "HOL/examples/formal-languages/context-free/grammarScript.sml" "valid_ptree_derive"]
theorem valid_ptree_derive {α β loc : Type} (pt : ParseTree α β loc) (G : Grammar α β) :
    validPtree G pt → Derives G [treeHead pt] (treeFringe pt) := by
  refine ParseTree.rec
    (motive_1 := fun tree => validPtree G tree → Derives G [treeHead tree] (treeFringe tree))
    (motive_2 := fun ts => (∀ t, t ∈ ts → validPtree G t) →
      Derives G (ts.map treeHead) (treesFringe ts))
    ?_ ?_ ?_ ?_ pt
  · intro p _
    obtain ⟨sym, l⟩ := p
    simp only [treeHead, treeFringe.eq_1]
    exact Relation.ReflTransGen.refl
  · intro n children ih hv
    rcases n with ⟨rule, l⟩
    simp only [validPtree, treeHead, treeFringe] at hv ⊢
    obtain ⟨⟨prods, hlook, hmem⟩, hvalid⟩ := hv
    refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single ?_) (ih hvalid)
    exact ⟨[], rule, children.map treeHead, [], by simp, by simp, prods, hlook, hmem⟩
  · intro _
    simp only [List.map_nil, treesFringe]
    exact Relation.ReflTransGen.refl
  · intro head tail ihhead ihtail hall
    have hhead : Derives G [treeHead head] (treeFringe head) := ihhead (hall head (by simp))
    have htail : Derives G (tail.map treeHead) (treesFringe tail) :=
      ihtail (fun t ht => hall t (by simp [ht]))
    simpa [treesFringe] using
      derives_paste_horizontally G (sf11 := [treeHead head]) (sf12 := treeFringe head)
        (sf21 := tail.map treeHead) (sf22 := treesFringe tail) ⟨hhead, htail⟩

/-- Original `FLAT_EQ_APPEND` (`grammarScript.sml:203`): a flattened list is a
    concatenation exactly in the two ways HOL describes. -/
@[hol "HOL/examples/formal-languages/context-free/grammarScript.sml" "FLAT_EQ_APPEND"]
theorem FLAT_EQ_APPEND {α : Type} (l : List (List α)) (x y : List α) :
    l.flatten = x ++ y ↔
      (∃ p s, l = p ++ s ∧ x = p.flatten ∧ y = s.flatten) ∨
      (∃ p s ip is, l = p ++ [ip ++ is] ++ s ∧ ip ≠ [] ∧ is ≠ [] ∧
        x = p.flatten ++ ip ∧ y = is ++ s.flatten) := by
  constructor
  · intro h
    induction l generalizing x y with
    | nil =>
      simp only [List.flatten_nil] at h
      obtain ⟨hx, hy⟩ := List.append_eq_nil_iff.1 h.symm
      exact Or.inl ⟨[], [], by simp [hx, hy]⟩
    | cons e rest ih =>
      simp only [List.flatten_cons] at h
      rcases List.append_eq_append_iff.1 h with ⟨as, hx, hr⟩ | ⟨bs, he, hy⟩
      · rcases ih as y hr with ⟨p, s, hl, has, hyf⟩ | ⟨p, s, ip, is, hl, hip, his, has, hyf⟩
        · exact Or.inl ⟨e :: p, s, by simp [hl], by simp [hx, has], hyf⟩
        · exact Or.inr ⟨e :: p, s, ip, is, by simp [hl], hip, his, by simp [hx, has], hyf⟩
      · by_cases hx0 : x = []
        · have hbs : bs = e := by
            rw [hx0] at he
            simpa using he.symm
          exact Or.inl ⟨[], e :: rest, by simp, by simp [hx0], by simp [hy, hbs]⟩
        · by_cases hb0 : bs = []
          · have hxe : x = e := by
              rw [hb0] at he
              simpa using he.symm
            exact Or.inl ⟨[e], rest, by simp, by simp [hxe], by simp [hy, hb0]⟩
          · exact Or.inr ⟨[], rest, x, bs, by simp [he], hx0, hb0, by simp, by simp [hy]⟩
  · rintro (⟨p, s, hl, hx, hy⟩ | ⟨p, s, ip, is, hl, _, _, hx, hy⟩)
    · simp [hl, hx, hy]
    · simp [hl, hx, hy]

/-- Original `FLAT_EQ_SING` (`grammarScript.sml:235`): a flattened list is a
    singleton exactly when one element is that singleton and the rest are
    empty. -/
@[hol "HOL/examples/formal-languages/context-free/grammarScript.sml" "FLAT_EQ_SING"]
theorem FLAT_EQ_SING {α : Type} (l : List (List α)) (x : α) :
    l.flatten = [x] ↔ ∃ p s, l = p ++ [[x]] ++ s ∧ p.flatten = [] ∧ s.flatten = [] := by
  constructor
  · intro h
    induction l with
    | nil =>
      simp only [List.flatten_nil] at h
      exact absurd h.symm (by simp)
    | cons e rest ih =>
      simp only [List.flatten_cons] at h
      rcases List.append_eq_singleton_iff.1 h with ⟨he, hr⟩ | ⟨he, hr⟩
      · obtain ⟨p, s, hl, hp, hs⟩ := ih hr
        exact ⟨[] :: p, s, by simp [he, hl], by simp [hp], hs⟩
      · exact ⟨[], rest, by simp [he], by simp, hr⟩
  · rintro ⟨p, s, hl, hp, hs⟩
    simp [hl, hp, hs]


end Flapjack.Misc.Grammar

/- Canonical finite-map codec witness for the reviewed `Grammar` carrier, in
   this module, for the `fmap_as_finite_support` qualifier of `valid_lptree_thm`
   and `Language`. -/
namespace Flapjack.Misc.GrammarTheory

open Flapjack.Misc.Grammar

theorem holFmapAsFiniteSupportWitness {α β : Type} :
    (∀ g : GrammarBroad α β, GrammarBroad.toBroad (GrammarBroad.ofBroad g) = g) ∧
      (∀ g : Grammar α β, GrammarBroad.ofBroad (GrammarBroad.toBroad g) = g) := by
  constructor
  · intro g
    cases g
    rfl
  · intro g
    cases g
    rfl

end Flapjack.Misc.GrammarTheory
