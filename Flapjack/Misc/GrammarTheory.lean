module

public import Flapjack.Misc.Grammar
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order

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

/-- Original `nullable_def` (`NTpropertiesScript.sml:29`): a sentential form is
    nullable when it derives the empty string. -/
@[hol "HOL/examples/formal-languages/context-free/NTpropertiesScript.sml" "nullable_def"]
def nullable {α β : Type} (G : Grammar α β) (sf : List (Symbol α β)) : Prop :=
  Derives G sf []

/-- HOL's `nullableNT` overload: a nonterminal derives the empty string. HOL
    overloads this both at a bare nonterminal and at the grammar's
    `num + nonterminal` symbol encoding, so the Lean rendering takes the
    grammar's own symbol key (a `Sum`); the bare nonterminal is `Sum.inl n`. -/
abbrev nullableNT {α β : Type} (G : Grammar α β) (n : Sum β Nat) : Prop :=
  nullable G [Symbol.nt n]

/-- Original `firstSet_def` (`NTpropertiesScript.sml:259`): the terminals that
    can begin a derivation of the given symbol sequence. -/
@[hol "HOL/examples/formal-languages/context-free/NTpropertiesScript.sml" "firstSet_def"]
def firstSet {α β : Type} (G : Grammar α β) (sf : List (Symbol α β)) : Set α :=
  {t | ∃ rest : List (Symbol α β), Derives G sf (Symbol.tok t :: rest)}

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

/-- Original `fringe_length_not_nullable` (`gramPropsScript.sml:310`): a
    non-nullable symbol has a non-empty fringe in every valid tree. HOL proves
    it by contradicting the derivation of the empty fringe that a zero-length
    fringe gives. -/
@[hol "cakeml/semantics/proofs/gramPropsScript.sml" "fringe_length_not_nullable"]
theorem fringe_length_not_nullable {α β loc : Type} (G : Grammar α β) (s : Symbol α β)
    (pt : ParseTree α β loc) (hnot : ¬nullable G [s]) (hhead : treeHead pt = s)
    (hv : validPtree G pt) : 0 < (treeFringe pt).length := by
  by_contra hlen
  have h0 : (treeFringe pt).length = 0 := by omega
  have hempty : treeFringe pt = [] := List.eq_nil_of_length_eq_zero h0
  have hder := valid_ptree_derive pt G hv
  rw [hhead, hempty] at hder
  exact hnot hder

/-- Original `rfringe_length_not_nullable` (`pegSoundScript.sml:252`): a
    non-nullable symbol has a non-empty real fringe in every valid
    location-bearing tree. HOL derives it by `metis_tac` from
    `fringe_length_not_nullable`, `LENGTH_real_fringe` and `valid_lptree_def`. -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "rfringe_length_not_nullable"]
theorem rfringe_length_not_nullable {α β : Type} (G : Grammar α β) (s : Symbol α β)
    (pt : ParseTree α β Locs) (hnot : ¬nullable G [s]) (hhead : treeHead pt = s)
    (hv : validLptree G pt) : 0 < (realFringe pt).length := by
  rw [LENGTH_real_fringe]
  exact fringe_length_not_nullable G s pt hnot hhead hv.2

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


/-- Internal helper: the concatenated fringe of a list of trees. -/
theorem treesFringe_append {α β loc : Type} (a b : List (ParseTree α β loc)) :
    treesFringe (a ++ b) = treesFringe a ++ treesFringe b := by
  induction a with
  | nil => simp [treesFringe]
  | cons t rest ih =>
    simp only [List.cons_append, treesFringe]
    rw [ih, List.append_assoc]

/-- Internal helper for `fringe_element`: in a list of trees, an element of the
    concatenated fringe comes from one of the trees, with the surrounding
    pieces split between that tree's fringe and the other trees. -/
theorem fringeElementList {α β : Type} (ts : List (ParseTree α β Unit))
    (p : List (Symbol α β)) (x : Symbol α β) (s : List (Symbol α β)) :
    treesFringe ts = p ++ [x] ++ s →
      ∃ ts1 ip is ts2 xpt, ts = ts1 ++ [xpt] ++ ts2 ∧
        p = treesFringe ts1 ++ ip ∧ s = is ++ treesFringe ts2 ∧
        treeFringe xpt = ip ++ [x] ++ is := by
  induction ts generalizing p x s with
  | nil =>
    intro h
    rw [treesFringe.eq_1] at h
    obtain ⟨hp, -⟩ := List.append_eq_nil_iff.1 h.symm
    obtain ⟨-, hx⟩ := List.append_eq_nil_iff.1 hp
    exact absurd hx (by simp)
  | cons head tail ih =>
    intro h
    simp only [treesFringe] at h
    rw [List.append_assoc] at h
    rcases List.append_eq_append_iff.1 h with ⟨a, hp, ht⟩ | ⟨b, hh, hb⟩
    · rw [← List.append_assoc] at ht
      obtain ⟨ts1, ip, is, ts2, xpt, hsplit, hp', hs', hfringe⟩ := ih a x s ht
      refine ⟨head :: ts1, ip, is, ts2, xpt, ?_, ?_, hs', hfringe⟩
      · simp only [hsplit, List.cons_append]
      · simp only [hp, hp', treesFringe, List.append_assoc]
    · have hb' : b ++ treesFringe tail = x :: s := by
        rw [← hb]
        simp
      rcases List.append_eq_cons_iff.1 hb' with ⟨hbnil, htail⟩ | ⟨b', hbcons, hstail⟩
      · obtain rfl : b = [] := hbnil
        rw [List.append_nil] at hh
        have ht2 : treesFringe tail = [] ++ [x] ++ s := by
          rw [htail]
          simp
        obtain ⟨ts1, ip, is, ts2, xpt, hsplit, hp', hs', hfringe⟩ := ih [] x s ht2
        obtain ⟨hfs, hip⟩ := List.append_eq_nil_iff.1 hp'.symm
        refine ⟨head :: ts1, [], is, ts2, xpt, ?_, ?_, hs', ?_⟩
        · simp only [hsplit, List.cons_append]
        · simp only [hh, hfs, treesFringe, List.append_nil]
        · simpa [hip] using hfringe
      · obtain rfl : b = x :: b' := hbcons
        have hh' : treeFringe head = p ++ [x] ++ b' := by
          rw [hh]
          simp
        refine ⟨[], p, b', tail, head, ?_, ?_, ?_, hh'⟩
        · simp
        · simp [treesFringe]
        · exact hstail

/-- Original `fringe_element` (`grammarScript.sml:243`): an element of a tree's
    fringe is either the whole fringe of a leaf, or comes from a child whose
    own fringe has it in the middle. -/
@[hol "HOL/examples/formal-languages/context-free/grammarScript.sml" "fringe_element"]
theorem fringe_element {α β : Type} (pt : ParseTree α β Unit) (p : List (Symbol α β))
    (x : Symbol α β) (s : List (Symbol α β)) :
    treeFringe pt = p ++ [x] ++ s →
      (pt = .leaf (x, ()) ∧ p = [] ∧ s = []) ∨
      ∃ nt ip is ts1 xpt ts2,
        pt = .node (nt, ()) (ts1 ++ [xpt] ++ ts2) ∧
        p = treesFringe ts1 ++ ip ∧ s = is ++ treesFringe ts2 ∧
        treeFringe xpt = ip ++ [x] ++ is := by
  refine ParseTree.rec
    (motive_1 := fun t => treeFringe t = p ++ [x] ++ s →
      (t = .leaf (x, ()) ∧ p = [] ∧ s = []) ∨
      ∃ nt ip is ts1 xpt ts2,
        t = .node (nt, ()) (ts1 ++ [xpt] ++ ts2) ∧
        p = treesFringe ts1 ++ ip ∧ s = is ++ treesFringe ts2 ∧
        treeFringe xpt = ip ++ [x] ++ is)
    (motive_2 := fun _ => True)
    ?_ ?_ trivial (fun _ _ _ _ => trivial) pt
  · intro entry h
    obtain ⟨sym, l⟩ := entry
    simp only [treeFringe.eq_1] at h
    rcases List.append_eq_singleton_iff.1 h.symm with ⟨hp, hs⟩ | ⟨hp, hs⟩
    · simp at hp
    · rcases List.append_eq_singleton_iff.1 hp with ⟨hp', hx⟩ | ⟨hp', hx⟩
      · have hx' : sym = x := by
          simpa using hx.symm
        exact Or.inl ⟨by simp [hx'], hp', hs⟩
      · simp at hx
  · intro n children ih h
    obtain ⟨nt, l⟩ := n
    simp only [treeFringe.eq_2] at h
    obtain ⟨ts1, ip, is, ts2, xpt, hsplit, hp, hs, hfringe⟩ :=
      fringeElementList children p x s h
    refine Or.inr ⟨nt, ip, is, ts1, xpt, ts2, ?_, hp, hs, hfringe⟩
    simp [hsplit]


/-- Internal helper: splice one tree into the middle of a list's fringe. -/
theorem treesFringe_splice {α β loc : Type} (ts1 ts2 : List (ParseTree α β loc))
    (t : ParseTree α β loc) :
    treesFringe (ts1 ++ [t] ++ ts2) = treesFringe ts1 ++ treeFringe t ++ treesFringe ts2 := by
  rw [treesFringe_append (ts1 ++ [t]) ts2, treesFringe_append ts1 [t], treesFringe.eq_2,
    treesFringe.eq_1, List.append_nil]

/-- Internal helper: reading the heads of a list of leaf children. -/
theorem map_treeHead_leaf {α β : Type} (sf : List (Symbol α β)) :
    (sf.map (fun s => (ParseTree.leaf (s, ()) : ParseTree α β Unit))).map treeHead = sf := by
  induction sf with
  | nil => simp
  | cons s rest ih =>
    simp only [List.map_cons, treeHead]
    rw [ih]

/-- Internal helper: the fringe of a list of leaf children is the symbol list. -/
theorem treesFringe_map_leaf {α β : Type} (sf : List (Symbol α β)) :
    treesFringe (sf.map (fun s => (ParseTree.leaf (s, ()) : ParseTree α β Unit))) = sf := by
  induction sf with
  | nil => simp [treesFringe]
  | cons s rest ih =>
    simp only [List.map_cons, treesFringe]
    rw [treeFringe.eq_1, ih]
    simp

/-- Original `derive_fringe` (`grammarScript.sml:336`): a valid tree whose fringe
    rewrites in one step can be rebuilt with the same head, still valid, and the
    rewritten fringe. -/
@[hol "HOL/examples/formal-languages/context-free/grammarScript.sml" "derive_fringe"]
theorem derive_fringe {α β : Type} (pt : ParseTree α β Unit) (sf : List (Symbol α β))
    (G : Grammar α β) :
    Derive G (treeFringe pt) sf ∧ validPtree G pt →
      ∃ pt' : ParseTree α β Unit,
        treeHead pt' = treeHead pt ∧ validPtree G pt' ∧ treeFringe pt' = sf := by
  refine (ParseTree.rec
    (motive_1 := fun t => ∀ sf, Derive G (treeFringe t) sf ∧ validPtree G t →
      ∃ pt' : ParseTree α β Unit,
        treeHead pt' = treeHead t ∧ validPtree G pt' ∧ treeFringe pt' = sf)
    (motive_2 := fun ts => ∀ t, t ∈ ts → ∀ sf, Derive G (treeFringe t) sf ∧ validPtree G t →
      ∃ pt' : ParseTree α β Unit,
        treeHead pt' = treeHead t ∧ validPtree G pt' ∧ treeFringe pt' = sf)
    ?_ ?_ ?_ ?_ pt) sf
  · intro entry sf h
    obtain ⟨tok, l⟩ := entry
    obtain ⟨hderive, -⟩ := h
    obtain ⟨p, sym, rhs, s, hsf1, hsf2, hprod⟩ := hderive
    rcases fringe_element (.leaf (tok, l)) p (.nt sym) s hsf1 with
      ⟨hleaf, hp, hs⟩ | ⟨nt, ip, is, ts1, xpt, ts2, hnode, -, -, -⟩
    · simp only [ParseTree.leaf.injEq, Prod.mk.injEq] at hleaf
      obtain ⟨htok, -⟩ := hleaf
      obtain ⟨prods, hlook, hprodmem⟩ := hprod
      refine ⟨.node (sym, ()) (sf.map (fun t => .leaf (t, ()))), ?_, ?_, ?_⟩
      · rw [htok]
        simp [treeHead]
      · simp only [validPtree]
        constructor
        · refine ⟨prods, hlook, ?_⟩
          rw [hsf2, hp, hs]
          simp only [List.nil_append, List.append_nil]
          rw [map_treeHead_leaf]
          exact hprodmem
        · intro c hc
          obtain ⟨t, -, rfl⟩ := List.mem_map.1 hc
          simp [validPtree]
      · rw [treeFringe.eq_2, treesFringe_map_leaf]
    · simp at hnode
  · intro n children ih sf h
    obtain ⟨nt, l⟩ := n
    obtain ⟨hderive, hvalid⟩ := h
    obtain ⟨p, sym, rhs, s, hsf1, hsf2, hprod⟩ := hderive
    simp only [validPtree] at hvalid
    obtain ⟨⟨prods, hlook, hmem⟩, hvalidChildren⟩ := hvalid
    rcases fringe_element (.node (nt, l) children) p (.nt sym) s hsf1 with
      ⟨hleaf, -, -⟩ | ⟨nt', ip, is, ts1, xpt, ts2, hnode, hp, hs, hfx⟩
    · simp at hleaf
    · simp only [ParseTree.node.injEq, Prod.mk.injEq] at hnode
      obtain ⟨⟨-, -⟩, hchildren⟩ := hnode
      have hxmem : xpt ∈ children := by
        rw [hchildren]
        simp
      have hstep : Derive G (treeFringe xpt) (ip ++ rhs ++ is) := by
        rw [hfx]
        exact ⟨ip, sym, rhs, is, by simp, by simp, hprod⟩
      obtain ⟨pt', hhead, hvalid', hfringe'⟩ :=
        ih xpt hxmem (ip ++ rhs ++ is) ⟨hstep, hvalidChildren xpt hxmem⟩
      refine ⟨.node (nt, ()) (ts1 ++ [pt'] ++ ts2), ?_, ?_, ?_⟩
      · simp [treeHead]
      · simp only [validPtree]
        constructor
        · refine ⟨prods, hlook, ?_⟩
          have hmap : (ts1 ++ [pt'] ++ ts2).map treeHead = children.map treeHead := by
            rw [hchildren]
            simp [hhead]
          rw [hmap]
          exact hmem
        · intro c hc
          rcases List.mem_append.1 hc with hc | hc
          · rcases List.mem_append.1 hc with hc | hc
            · exact hvalidChildren c (by
                rw [hchildren]
                simp only [List.mem_append, List.mem_singleton]
                exact Or.inl (Or.inl hc))
            · rw [List.mem_singleton] at hc
              subst hc
              exact hvalid'
          · exact hvalidChildren c (by
              rw [hchildren]
              simp only [List.mem_append, List.mem_singleton]
              exact Or.inr hc)
      · rw [treeFringe.eq_2, treesFringe_splice, hfringe', hsf2, hp, hs]
        simp only [List.append_assoc]
  · intro t ht
    simp at ht
  · intro head tail ihhead ihtail t ht sf h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ihhead sf h
    · exact ihtail t ht sf h

/-- Original `ptrees_derive_extensible` (`grammarScript.sml:366`): a valid tree
    can be extended along any rewrite sequence of its fringe. -/
@[hol "HOL/examples/formal-languages/context-free/grammarScript.sml" "ptrees_derive_extensible"]
theorem ptrees_derive_extensible {α β : Type} (pt : ParseTree α β Unit)
    (sf : List (Symbol α β)) (G : Grammar α β) :
    validPtree G pt ∧ Derives G (treeFringe pt) sf →
      ∃ pt' : ParseTree α β Unit,
        validPtree G pt' ∧ treeHead pt' = treeHead pt ∧ treeFringe pt' = sf := by
  intro h
  obtain ⟨hvalid, hderives⟩ := h
  have key : ∀ (sf2 : List (Symbol α β)), Derives G (treeFringe pt) sf2 →
      ∃ pt' : ParseTree α β Unit,
        validPtree G pt' ∧ treeHead pt' = treeHead pt ∧ treeFringe pt' = sf2 := by
    intro sf2 hd
    induction hd with
    | refl => exact ⟨pt, hvalid, rfl, rfl⟩
    | tail hab hbc ih =>
      obtain ⟨pfx, sym, rhs, sfx, hsplit, hsf, hprod⟩ := hbc
      rw [hsf] at *
      obtain ⟨pt', hv', hh', hf'⟩ := ih
      have hstep : Derive G (treeFringe pt') (pfx ++ rhs ++ sfx) := by
        rw [hf']
        exact ⟨pfx, sym, rhs, sfx, hsplit, rfl, hprod⟩
      obtain ⟨pt'', hh'', hv'', hf''⟩ := derive_fringe pt' (pfx ++ rhs ++ sfx) G ⟨hstep, hv'⟩
      exact ⟨pt'', hv'', hh''.trans hh', hf''⟩
  exact key sf hderives

/-- Original `firstSet_nonempty_fringe` (`NTpropertiesScript.sml:267`): a valid
    tree whose fringe starts with `TOK t` has `t` in the first set of its head. -/
@[hol "HOL/examples/formal-languages/context-free/NTpropertiesScript.sml"
  "firstSet_nonempty_fringe"]
theorem firstSet_nonempty_fringe {α β loc : Type} (pt : ParseTree α β loc) (t : α)
    (rest : List (Symbol α β)) (G : Grammar α β)
    (h : treeFringe pt = Symbol.tok t :: rest ∧ validPtree G pt) :
    t ∈ firstSet G [treeHead pt] := by
  obtain ⟨hfr, hv⟩ := h
  rw [firstSet, Set.mem_ofPred_eq]
  exact ⟨rest, hfr ▸ valid_ptree_derive pt G hv⟩

/-- Original `rfirstSet_nonempty_fringe` (`pegCompleteScript.sml:222`): a
    valid location-bearing tree whose real fringe starts with `(t, l)` has `t`
    in the first set of its head. HOL derives it by dropping the locations with
    `ptree_fringe_real_fringe` and applying `firstSet_nonempty_fringe`. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "rfirstSet_nonempty_fringe"]
theorem rfirstSet_nonempty_fringe {α β : Type} (pt : ParseTree α β Locs) (t : α)
    (l : Locs) (rest : List (Symbol α β × Locs)) (G : Grammar α β)
    (h : realFringe pt = (Symbol.tok t, l) :: rest ∧ validLptree G pt) :
    t ∈ firstSet G [treeHead pt] := by
  obtain ⟨hfr, hv⟩ := h
  have hfr' : treeFringe pt = Symbol.tok t :: rest.map Prod.fst := by
    rw [ptree_fringe_real_fringe, hfr]
    rfl
  exact firstSet_nonempty_fringe pt t (rest.map Prod.fst) G ⟨hfr', hv.2⟩

/-- Original `IN_firstSet` (`NTpropertiesScript.sml:274`): a terminal in the
    first set of a one-symbol word begins the fringe of a valid tree whose head
    is that symbol. -/
@[hol "HOL/examples/formal-languages/context-free/NTpropertiesScript.sml" "IN_firstSet"]
theorem IN_firstSet {α β : Type} (t : α) (G : Grammar α β) (sym : Symbol α β)
    (h : t ∈ firstSet G [sym]) :
    ∃ (pt : ParseTree α β Unit) (rest : List (Symbol α β)),
      treeHead pt = sym ∧ validPtree G pt ∧ treeFringe pt = Symbol.tok t :: rest := by
  rw [firstSet, Set.mem_ofPred_eq] at h
  obtain ⟨rest, hd⟩ := h
  have hvleaf : validPtree G (.leaf (sym, ())) := by simp [validPtree]
  have hd' : Derives G (treeFringe (.leaf (sym, ()))) (Symbol.tok t :: rest) := by
    simpa [treeFringe] using hd
  obtain ⟨pt', hv, hhead, hfringe⟩ :=
    ptrees_derive_extensible (.leaf (sym, ())) (Symbol.tok t :: rest) G ⟨hvleaf, hd'⟩
  exact ⟨pt', rest, by simpa [treeHead] using hhead, hv, hfringe⟩

/-- Original `singleton_derives_ptree` (`grammarScript.sml:386`): a one-symbol
    word that rewrites to `sf` is the fringe of a valid tree with that head. -/
@[hol "HOL/examples/formal-languages/context-free/grammarScript.sml" "singleton_derives_ptree"]
theorem singleton_derives_ptree {α β : Type} (G : Grammar α β) (h : Symbol α β)
    (sf : List (Symbol α β)) :
    Derives G [h] sf →
      ∃ pt : ParseTree α β Unit, validPtree G pt ∧ treeHead pt = h ∧ treeFringe pt = sf := by
  intro hd
  have hv : validPtree G (.leaf (h, ())) ∧ treeFringe (.leaf (h, ())) = [h] := by
    simp [validPtree, treeFringe]
  have hd' : Derives G (treeFringe (.leaf (h, ()))) sf := by
    rw [hv.2]
    exact hd
  obtain ⟨pt, hv', hh, hf⟩ := ptrees_derive_extensible (.leaf (h, ())) sf G ⟨hv.1, hd'⟩
  refine ⟨pt, hv', ?_, hf⟩
  rw [hh]
  simp [treeHead]

/-- Original `derives_language` (`grammarScript.sml:394`): the language is
    exactly the set of token lists the start symbol derives. -/
@[hol "HOL/examples/formal-languages/context-free/grammarScript.sml" "derives_language"]
theorem derives_language {α β : Type} (G : Grammar α β) :
    Language G = {ts | Derives G [Symbol.nt G.start] (ts.map Symbol.tok)} := by
  ext ts
  constructor
  · intro hm
    obtain ⟨pt, hcomp, hf⟩ := hm
    obtain ⟨hv, hh, htok⟩ := hcomp
    have h := valid_ptree_derive pt G hv
    rwa [hh, hf] at h
  · intro hd
    obtain ⟨pt, hv, hh, hf⟩ := singleton_derives_ptree G (.nt G.start) (ts.map Symbol.tok) hd
    refine ⟨pt, ⟨hv, hh, ?_⟩, hf⟩
    rw [hf]
    intro s hs
    rw [List.mem_map] at hs
    obtain ⟨t, -, rfl⟩ := hs
    simp [isTok]

/-- Original `derives_split_horizontally` (`grammarScript.sml:432`): a rewrite
    sequence from a concatenation splits into independent sequences. -/
@[hol "HOL/examples/formal-languages/context-free/grammarScript.sml" "derives_split_horizontally"]
theorem derives_split_horizontally {α β : Type} (p s sf : List (Symbol α β))
    (G : Grammar α β) :
    Derives G (p ++ s) sf ↔
      ∃ sf1 sf2, sf = sf1 ++ sf2 ∧ Derives G p sf1 ∧ Derives G s sf2 := by
  constructor
  · intro hd
    have key : ∀ (sf0 sf : List (Symbol α β)), Derives G sf0 sf →
        ∀ (p s : List (Symbol α β)), sf0 = p ++ s →
        ∃ sf1 sf2, sf = sf1 ++ sf2 ∧ Derives G p sf1 ∧ Derives G s sf2 := by
      intro sf0 sf h
      induction h with
      | refl =>
        intro p s hps
        exact ⟨p, s, hps, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      | tail hab hbc ih =>
        intro p s hps
        obtain ⟨sf1, sf2, hmid, hp1, hs2⟩ := ih p s hps
        obtain ⟨pfx, sym, rhs, sfx, hsplit, hsf, hprod⟩ := hbc
        rw [hmid] at hsplit
        rw [List.append_assoc] at hsplit
        rcases List.append_eq_append_iff.1 hsplit with ⟨a, hpfx, hsf2⟩ | ⟨b, hsf1, hb⟩
        · rw [← List.append_assoc] at hsf2
          refine ⟨sf1, a ++ rhs ++ sfx, ?_, hp1, ?_⟩
          · rw [hsf, hpfx]
            simp only [List.append_assoc]
          · refine Relation.ReflTransGen.tail hs2 ⟨a, sym, rhs, sfx, hsf2, rfl, hprod⟩
        · have hb' : b ++ sf2 = Symbol.nt sym :: sfx := by
            rw [← hb]
            simp
          rcases List.append_eq_cons_iff.1 hb' with ⟨hbnil, hsf2⟩ | ⟨b', hbcons, hsfx⟩
          · obtain rfl : b = [] := hbnil
            rw [List.append_nil] at hsf1
            refine ⟨sf1, rhs ++ sfx, ?_, hp1, ?_⟩
            · rw [hsf, hsf1]
              simp only [List.append_assoc]
            · refine Relation.ReflTransGen.tail hs2 ⟨[], sym, rhs, sfx, ?_, rfl, hprod⟩
              rw [hsf2]
              simp
          · obtain rfl : b = Symbol.nt sym :: b' := hbcons
            have hsf1' : sf1 = pfx ++ [Symbol.nt sym] ++ b' := by
              rw [hsf1]
              simp
            refine ⟨pfx ++ rhs ++ b', sf2, ?_, ?_, hs2⟩
            · rw [hsf, hsfx]
              simp only [List.append_assoc]
            · refine Relation.ReflTransGen.tail hp1 ⟨pfx, sym, rhs, b', ?_, rfl, hprod⟩
              rw [hsf1']
    exact key _ _ hd p s rfl
  · rintro ⟨sf1, sf2, rfl, hp1, hs2⟩
    exact derives_paste_horizontally G ⟨hp1, hs2⟩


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
