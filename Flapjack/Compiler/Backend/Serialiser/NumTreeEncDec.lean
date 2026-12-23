module

public import Flapjack.Compiler.Backend.Serialiser.NumListEncDec
public import Flapjack.Misc.AppList
public import Flapjack.Misc.List.Size
public import Flapjack.Basis.Pure.MlString

@[expose] public section

/-!
# Encoders and decoders for natural-number trees

Counterpart of `cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml`:
HOL's `num_tree` datatype, the encoder `num_tree_enc'`/`num_tree_enc` and the
decoder `num_tree_dec'`/`num_tree_dec` over the `app_list` prefix trees, with
their round-trip correctness, plus the per-type encoders (`num`, `int`,
`bool`, `char`, `list`, `string`, `pair`, `option`, `word64`, `mlstring`).

HOL's `fix_res`/`dec_ok` predicates and their lemmas come from
`num_list_enc_dec` (`decOk`, `fixRes`, `fixRes_bound`).
-/

namespace Flapjack.Compiler.Backend.Serialiser

open Flapjack
open Flapjack.Basis.Pure.MlString

/-- HOL `Datatype num_tree = Tree num (num_tree list)`. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "num_tree"]
inductive NumTree where
  /-- HOL `Tree num (num_tree list)`. -/
  | tree (value : Nat) (children : List NumTree)
  deriving Repr

/-- HOL `num_tree_enc'_def`: encode a forest as the preorder list of
    `(value, arity)` pairs. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "num_tree_enc'_def"]
def numTreeEnc' : List NumTree → AppList Nat
  | [] => .list []
  | .tree k xs :: ts =>
      .append (.append (.list [k, xs.length]) (numTreeEnc' xs)) (numTreeEnc' ts)

/-- HOL `dec_ok_fix_res`: a bounded decoder is unchanged by `fix_res`. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "dec_ok_fix_res"]
theorem decOk_fixRes {α : Type} (ns : List Nat) (dec : List Nat → α × List Nat)
    (hd : decOk dec) : fixRes ns (dec ns) = dec ns := by
  have h : (dec ns).2.length ≤ ns.length := hd ns
  rw [fixRes]
  split
  · rename_i hlt
    exact absurd hlt (by omega)
  · rfl

/-- HOL `num_tree_dec'_def`: decode a preorder `(value, arity)` forest, using
    `fix_res` to keep the input that the nested decoders did not consume. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "num_tree_dec'_def" 38]
def numTreeDec' : Nat → List Nat → List NumTree × List Nat
  | 0, ns => ([], ns)
  | _n + 1, [] => ([], [])
  | _n + 1, [t] => ([], [t])
  | c + 1, t :: l :: ns =>
      let r1 := numTreeDec' l ns
      let ns1 := (fixRes ns r1).2
      let r2 := numTreeDec' c ns1
      let ts1 := (fixRes ns r1).1
      let ts2 := (fixRes ns1 r2).1
      let ns2 := (fixRes ns1 r2).2
      (.tree t ts1 :: ts2, ns2)
termination_by _ ns => ns.length
decreasing_by
  · simp only [List.length_cons]
    omega
  · have hb := fixRes_bound (fixRes ns r1).1 (fixRes ns r1).2 ns r1 rfl
    change (fixRes ns r1).snd.length < (t :: l :: ns).length
    simp only [List.length_cons] at hb ⊢
    omega

/-- HOL `dec_ok_num_tree_dec'`: the forest decoder never returns more input than
    it consumed. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "dec_ok_num_tree_dec'"]
theorem decOk_numTreeDec' (l : Nat) : decOk (numTreeDec' l) := by
  intro i
  by_cases hc : l = 0
  · subst hc
    rw [numTreeDec'.eq_1]
    simp
  · obtain ⟨c, rfl⟩ : ∃ c, l = c + 1 := ⟨l - 1, by omega⟩
    cases i with
    | nil =>
      rw [numTreeDec'.eq_2]
      simp
    | cons t rest =>
      cases rest with
      | nil =>
        rw [numTreeDec'.eq_3]
        simp
      | cons l ns =>
        rw [numTreeDec'.eq_4]
        have hb1 := fixRes_bound (fixRes ns (numTreeDec' l ns)).1
          (fixRes ns (numTreeDec' l ns)).2 ns (numTreeDec' l ns) rfl
        have hb2 := fixRes_bound
          (fixRes (fixRes ns (numTreeDec' l ns)).2
            (numTreeDec' c (fixRes ns (numTreeDec' l ns)).2)).1
          (fixRes (fixRes ns (numTreeDec' l ns)).2
            (numTreeDec' c (fixRes ns (numTreeDec' l ns)).2)).2
          (fixRes ns (numTreeDec' l ns)).2
          (numTreeDec' c (fixRes ns (numTreeDec' l ns)).2) rfl
        simp only [List.length_cons]
        omega

/-- HOL `num_tree_enc_def`: encode a single tree. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "num_tree_enc_def"]
def numTreeEnc (t : NumTree) : AppList Nat := numTreeEnc' [t]

/-- HOL `num_tree_dec_def`: decode a single tree, defaulting to `Tree 0 []`. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "num_tree_dec_def"]
def numTreeDec (ns : List Nat) : NumTree × List Nat :=
  match numTreeDec' 1 ns with
  | ([], ns) => (.tree 0 [], ns)
  | (t :: _ts, ns) => (t, ns)

/-- HOL `dec_ok_num_tree_dec`: the single-tree decoder is bounded. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "dec_ok_num_tree_dec"]
theorem decOk_numTreeDec : decOk numTreeDec := by
  intro i
  have h := decOk_numTreeDec' 1 i
  have h2 : (numTreeDec i).2 = (numTreeDec' 1 i).2 := by
    generalize hp : numTreeDec' 1 i = p
    obtain ⟨v, ns⟩ := p
    cases v with
    | nil =>
      rw [numTreeDec, hp]
    | cons _ _ =>
      rw [numTreeDec, hp]
  rw [h2]
  exact h

/-- HOL `num_tree_enc_dec_ok`: the forest encoder and decoder are inverses. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "num_tree_enc_dec_ok"]
theorem numTreeEncDecOk : encDecOk numTreeEnc numTreeDec := by
  refine ⟨decOk_numTreeDec, ?_⟩
  have key : ∀ ts (xs : List Nat),
      numTreeDec' ts.length (appendAux (numTreeEnc' ts) xs) = (ts, xs) := by
    intro ts
    induction ts using numTreeEnc'.induct with
    | case1 =>
      intro xs
      simp only [numTreeEnc', appendAux, List.length_nil, List.nil_append,
        numTreeDec'.eq_1]
    | case2 k ch tl ihch ihtl =>
      intro xs
      simp only [numTreeEnc', appendAux, List.length_cons, List.cons_append,
        List.nil_append]
      rw [← Nat.succ_eq_add_one]
      rw [numTreeDec'.eq_4]
      dsimp only
      rw [decOk_fixRes _ (numTreeDec' ch.length) (decOk_numTreeDec' ch.length)]
      rw [ihch (appendAux (numTreeEnc' tl) xs)]
      rw [decOk_fixRes _ (numTreeDec' tl.length) (decOk_numTreeDec' tl.length)]
      rw [ihtl xs]
  intro x xs
  rw [numTreeDec, numTreeEnc, appListAppend, ← appendAux_thm]
  rw [show (1 : Nat) = ([x] : List NumTree).length from rfl]
  rw [key [x] xs]

/-- HOL `imp_enc_dec_ok`: a left inverse of the encoder transports the round trip. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "imp_enc_dec_ok"]
theorem encDecOk_compNumTree {α : Type} (e : α → NumTree) (d : NumTree → α)
    (h : ∀ x, d (e x) = x) :
    encDecOk (fun x => numTreeEnc (e x)) (fun i => Prod.map d id (numTreeDec i)) :=
  encDecOk_comp numTreeEnc numTreeDec d e ⟨numTreeEncDecOk, h⟩

/-- HOL `nth_def`: the `n`-th tree of a forest, defaulting to `Tree 0 []`. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "nth_def"]
def numTreeNth : Nat → List NumTree → NumTree
  | _, [] => .tree 0 []
  | 0, x :: _ => x
  | n + 1, _ :: xs => numTreeNth n xs

/-! ## Size bounds -/

mutual
  /-- HOL's generated `num_tree_size`: one per constructor plus the payload. -/
  @[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "num_tree_size_def" 14]
  def numTreeSize : NumTree → Nat
    | .tree a b => 1 + (a + numTree1Size b)

  /-- HOL's generated `num_tree1_size`: the forest size. -/
  @[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "num_tree_size_def" 14]
  def numTree1Size : List NumTree → Nat
    | [] => 0
    | x :: xs => 1 + (numTreeSize x + numTree1Size xs)
end

/-- HOL `MEM_num_tree_size`: a member is no larger than the forest. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "MEM_num_tree_size"]
theorem memNumTreeSize (xs : List NumTree) (x : NumTree) :
    x ∈ xs → numTreeSize x ≤ numTree1Size xs := by
  intro hx
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [numTree1Size]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := ih hx
      omega

/-! ## Number, integer, Boolean and character encoders -/

/-- HOL `num_enc'_def`: a number is a leaf. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "num_enc'_def"]
def numEnc' (n : Nat) : NumTree := .tree n []

/-- HOL `num_dec'_def`: the leaf's value. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "num_dec'_def"]
def numDec' : NumTree → Nat
  | .tree n _ => n

/-- HOL `num_dec_enc'`. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "num_dec_enc'"]
theorem numDec'_numEnc' (n : Nat) : numDec' (numEnc' n) = n := rfl

/-- HOL `int_enc'_def`: zig-zag as a leaf, or a negative value under a zero. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "int_enc'_def"]
def intEnc' (n : Int) : NumTree :=
  if n < 0 then .tree (Int.toNat (0 - n)) [.tree 0 []]
  else .tree (Int.toNat n) []

/-- HOL `int_dec'_def`: a childless node is nonnegative, anything else is the
    negation of its value. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "int_dec'_def"]
def intDec' : NumTree → Int
  | .tree n [] => Int.ofNat n
  | .tree n _ => -(Int.ofNat n)

/-- HOL `int_dec_enc'`. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "int_dec_enc'"]
theorem intDec'_intEnc' (n : Int) : intDec' (intEnc' n) = n := by
  by_cases h : n < 0
  · have hpos : 0 ≤ 0 - n := by omega
    have hcast : ((Int.toNat (0 - n) : Nat) : Int) = 0 - n := Int.toNat_of_nonneg hpos
    simp only [intEnc', ite_eq_left h, intDec']
    show -(((Int.toNat (0 - n) : Nat) : Int)) = n
    rw [hcast]
    omega
  · have hnn : 0 ≤ n := by omega
    have hcast : ((Int.toNat n : Nat) : Int) = n := Int.toNat_of_nonneg hnn
    simp only [intEnc', ite_eq_right h, intDec']
    show ((Int.toNat n : Nat) : Int) = n
    rw [hcast]

/-- HOL `bool_enc'_def`: `F` is zero and `T` is one. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "bool_enc'_def"]
def boolEnc' : Bool → NumTree
  | false => .tree 0 []
  | true => .tree 1 []

/-- HOL `bool_dec'_def`: one means `T`. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "bool_dec'_def"]
def boolDec' : NumTree → Bool
  | .tree n _ => decide (n = 1)

/-- HOL `bool_dec_enc'`; HOL prints its Boolean equality as `⇔`. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "bool_dec_enc'"]
theorem boolDec'_boolEnc' (b : Bool) : boolDec' (boolEnc' b) = b := by
  cases b with
  | false => rfl
  | true => rfl

/-- HOL `chr_enc'_def`: a character is its code. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "chr_enc'_def"]
def chrEnc' (c : HolChar) : NumTree := .tree c.toNat []

/-- HOL `chr_dec'_def`: out-of-range codes decode to the space character. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "chr_dec'_def"]
def chrDec' : NumTree → HolChar
  | .tree n _ => if n < 256 then BitVec.ofNat 8 n else BitVec.ofNat 8 32

/-- HOL `chr_enc'_thm`: decoding an encoded character returns it. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "chr_enc'_thm"]
theorem chrDec'_chrEnc' (c : HolChar) : chrDec' (chrEnc' c) = c := by
  simp only [chrEnc', chrDec']
  rw [ite_eq_left (holOrd_bound c)]
  exact holChr_ord c

/-! ## List, string, pair and option encoders -/

/-- HOL `list_enc'_def`: a zero node over the mapped elements. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "list_enc'_def"]
def listEncTree {α : Type} (f : α → NumTree) (xs : List α) : NumTree :=
  .tree 0 (xs.map f)

/-- HOL `list_dec'_def`: map the element decoder over the children. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "list_dec'_def"]
def listDecTree {α : Type} (f : NumTree → α) : NumTree → List α
  | .tree _ xs => xs.map f

/-- HOL `list_enc'_mem`: the round trip when the inverse holds on members. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "list_enc'_mem"]
theorem listDecTree_listEncTree_mem {α : Type} (xs : List α) (g : NumTree → α)
    (f : α → NumTree) (h : ∀ x, x ∈ xs → g (f x) = x) :
    listDecTree g (listEncTree f xs) = xs := by
  have hm : (xs.map f).map g = xs := by
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      have hy : g (f y) = y := h y List.mem_cons_self
      have hys : ∀ x, x ∈ ys → g (f x) = x := fun x hx => h x (List.mem_cons_of_mem y hx)
      simp only [List.map_cons]
      rw [hy, ih hys]
  exact hm

/-- HOL `list_enc'_thm`: the unconditional round trip. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "list_enc'_thm"]
theorem listDecTree_listEncTree {α : Type} (g : NumTree → α) (f : α → NumTree)
    (xs : List α) (h : ∀ y, g (f y) = y) :
    listDecTree g (listEncTree f xs) = xs :=
  listDecTree_listEncTree_mem xs g f fun x _ => h x

/-- HOL `list_enc'_cong`: encoding respects an equality and pointwise agreement. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "list_enc'_cong"]
theorem listEncTree_cong {α : Type} (l1 l2 : List α) (f f' : α → NumTree)
    (h : l1 = l2 ∧ ∀ x, x ∈ l2 → f x = f' x) :
    listEncTree f l1 = listEncTree f' l2 := by
  obtain ⟨heq, h⟩ := h
  subst heq
  have hm : l1.map f = l1.map f' := by
    induction l1 with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons]
      rw [h y List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem y hx))]
  simp only [listEncTree]
  rw [hm]

/-- HOL `list_dec'_cong`: decoding respects the same agreement. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "list_dec'_cong"]
theorem listDecTree_cong {α : Type} (l1 l2 : NumTree) (f f' : NumTree → α)
    (h : l1 = l2 ∧ ∀ x, x ∈ listDecTree id l2 → f x = f' x) :
    listDecTree f l1 = listDecTree f' l2 := by
  obtain ⟨heq, h⟩ := h
  subst heq
  cases l1 with
  | tree v xs =>
    simp only [listDecTree, List.map_id] at h ⊢
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons]
      rw [h y List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem y hx))]

/-- HOL `list_chr_dec'_def`: decode a list of characters. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "list_chr_dec'_def"]
def listChrDec : List NumTree → List HolChar
  | [] => []
  | x :: xs => chrDec' x :: listChrDec xs

/-- HOL `string_dec'_def`: a string is the decoded children. HOL's `IMPLODE`
    is the identity on `string = char list`, so it is not restated here. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "string_dec'_def"]
def stringDec' : NumTree → List HolChar
  | .tree _ xs => listChrDec xs

/-- HOL `string_dec'_intro`: the string decoder is the character-list decoder. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "string_dec'_intro"]
theorem listDecTree_chrDec : listDecTree chrDec' = stringDec' := by
  funext t
  cases t with
  | tree v xs =>
    simp only [listDecTree, stringDec']
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons, listChrDec]
      rw [ih]

/-- HOL `pair_enc'_def`: a zero node with the two encoded components. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "pair_enc'_def"]
def pairEnc' {α β : Type} (f : α → NumTree) (f' : β → NumTree) : α × β → NumTree
  | (x, y) => .tree 0 [f x, f' y]

/-- HOL `pair_dec'_def`: decode the first two children. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "pair_dec'_def"]
def pairDec' {α β : Type} (f : NumTree → α) (f' : NumTree → β) : NumTree → α × β
  | .tree _ xs => (f (numTreeNth 0 xs), f' (numTreeNth 1 xs))

/-- HOL `pair_enc'_fst_snd`: the round trip when the inverses hold on the
    components. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "pair_enc'_fst_snd"]
theorem pairDec'_pairEnc'_fst_snd {α β : Type} (g : NumTree → α) (f : α → NumTree)
    (x : α × β) (g' : NumTree → β) (f' : β → NumTree)
    (h : g (f x.1) = x.1 ∧ g' (f' x.2) = x.2) :
    pairDec' g g' (pairEnc' f f' x) = x := by
  obtain ⟨ha, hb⟩ := h
  obtain ⟨a, b⟩ := x
  simp only [pairEnc', pairDec', numTreeNth]
  rw [ha, hb]

/-- HOL `pair_enc'_thm`: the unconditional pair round trip. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "pair_enc'_thm"]
theorem pairDec'_pairEnc' {α β : Type} (g : NumTree → α) (f : α → NumTree)
    (g' : NumTree → β) (f' : β → NumTree) (x : α × β)
    (h : (∀ y, g (f y) = y) ∧ ∀ y, g' (f' y) = y) :
    pairDec' g g' (pairEnc' f f' x) = x := by
  obtain ⟨ha, hb⟩ := h
  obtain ⟨a, b⟩ := x
  simp only [pairEnc', pairDec', numTreeNth]
  rw [ha, hb]

/-- HOL `pair_enc'_cong`: encoding respects componentwise agreement. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "pair_enc'_cong"]
theorem pairEnc'_cong {α β : Type} (l1 l2 : α × β) (f f' : α → NumTree)
    (g g' : β → NumTree)
    (h : l1 = l2 ∧ (∀ x, x = l1.1 → f x = f' x) ∧ (∀ x, x = l1.2 → g x = g' x)) :
    pairEnc' f g l1 = pairEnc' f' g' l2 := by
  obtain ⟨heq, hf, hg⟩ := h
  subst heq
  obtain ⟨a, b⟩ := l1
  have ha : f a = f' a := hf a rfl
  have hb : g b = g' b := hg b rfl
  simp only [pairEnc']
  rw [ha, hb]

/-- HOL `pair_dec'_cong`: decoding respects agreement on the two lookups. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "pair_dec'_cong"]
theorem pairDec'_cong {α β : Type} (l1 l2 : NumTree) (f f' : NumTree → α)
    (g g' : NumTree → β)
    (h : l1 = l2 ∧ (∀ x, x = numTreeNth 0 (listDecTree id l1) → f x = f' x) ∧
      (∀ x, x = numTreeNth 1 (listDecTree id l1) → g x = g' x)) :
    pairDec' f g l1 = pairDec' f' g' l2 := by
  obtain ⟨heq, hf, hg⟩ := h
  subst heq
  cases l1 with
  | tree v xs =>
    simp only [pairDec', listDecTree, List.map_id] at hf hg ⊢
    have h0 : f (numTreeNth 0 xs) = f' (numTreeNth 0 xs) := hf _ rfl
    have h1 : g (numTreeNth 1 xs) = g' (numTreeNth 1 xs) := hg _ rfl
    rw [h0, h1]

/-- HOL `option_enc'_def`: `NONE` is zero and `SOME x` is one over `f x`. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "option_enc'_def"]
def optionEnc' {α : Type} (f : α → NumTree) : Option α → NumTree
  | none => .tree 0 []
  | some x => .tree 1 [f x]

/-- HOL `option_dec'_def`: zero is `NONE`, anything else decodes child zero. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "option_dec'_def"]
def optionDec' {α : Type} (f : NumTree → α) : NumTree → Option α
  | .tree n xs => if n = 0 then none else some (f (numTreeNth 0 xs))

/-- HOL `option_enc'_thm`: the unconditional option round trip. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "option_enc'_thm"]
theorem optionDec'_optionEnc' {α : Type} (x : Option α) (g : NumTree → α)
    (f : α → NumTree) (h : ∀ y, g (f y) = y) :
    optionDec' g (optionEnc' f x) = x := by
  cases x with
  | none => rfl
  | some y =>
    simp only [optionEnc', optionDec', numTreeNth]
    rw [ite_eq_right (by decide : ¬ (1 = 0)), h y]

/-- HOL `option_enc'_some`: the round trip when the inverse is known only for
    the value inside the option. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "option_enc'_some"]
theorem optionDec'_optionEnc'_some {α : Type} (x : Option α) (g : NumTree → α)
    (f : α → NumTree) (h : ∀ y, x = some y → g (f y) = y) :
    optionDec' g (optionEnc' f x) = x := by
  cases x with
  | none => rfl
  | some y =>
    simp only [optionEnc', optionDec', numTreeNth]
    rw [ite_eq_right (by decide : ¬ (1 = 0)), h y rfl]

/-- HOL `option_enc'_cong`: encoding respects agreement on the payload. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "option_enc'_cong"]
theorem optionEnc'_cong {α : Type} (l1 l2 : Option α) (f f' : α → NumTree)
    (h : l1 = l2 ∧ ∀ x, l2 = some x → f x = f' x) :
    optionEnc' f l1 = optionEnc' f' l2 := by
  obtain ⟨heq, h⟩ := h
  subst heq
  cases l1 with
  | none => rfl
  | some y =>
    have hy := h y rfl
    simp only [optionEnc']
    rw [hy]

/-- HOL `option_dec'_cong`: decoding respects agreement on the payload lookup. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "option_dec'_cong"]
theorem optionDec'_cong {α : Type} (l1 l2 : NumTree) (f f' : NumTree → α)
    (h : l1 = l2 ∧ ∀ x, x = numTreeNth 0 (listDecTree id l1) → f x = f' x) :
    optionDec' f l1 = optionDec' f' l2 := by
  obtain ⟨heq, h⟩ := h
  subst heq
  cases l1 with
  | tree v xs =>
    simp only [listDecTree, List.map_id] at h
    have h0 : f (numTreeNth 0 xs) = f' (numTreeNth 0 xs) := h _ rfl
    simp only [optionDec']
    by_cases hv : v = 0
    · rw [ite_eq_left hv, ite_eq_left hv]
    · rw [ite_eq_right hv, ite_eq_right hv, h0]

/-! ## Size bounds for the decoder side -/

/-- HOL `num_tree1_size_eq`: the forest size is the generated list size. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "num_tree1_size_eq"]
theorem numTree1Size_eq (l : List NumTree) :
    numTree1Size l = listSizeHOL numTreeSize l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [numTree1Size, listSizeHOL]
    rw [ih]
    omega

/-- HOL `num_tree_size_nth`: the `i`-th tree is bounded by the forest size. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "num_tree_size_nth"]
theorem numTreeSize_nth (xs : List NumTree) (i : Nat) :
    numTreeSize (numTreeNth i xs) ≤ listSizeHOL numTreeSize xs + 1 := by
  induction xs generalizing i with
  | nil =>
    simp only [numTreeNth, listSizeHOL, numTreeSize, numTree1Size]
    omega
  | cons y ys ih =>
    cases i with
    | zero =>
      simp only [numTreeNth, listSizeHOL]
      omega
    | succ i =>
      simp only [numTreeNth, listSizeHOL]
      have := ih i
      omega

/-- HOL `num_tree_size_nth_nth`: one more decoder level keeps the same bound. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "num_tree_size_nth_nth"]
theorem numTreeSize_nth_nth (xs : List NumTree) (i j : Nat) :
    numTreeSize (numTreeNth i (listDecTree id (numTreeNth j xs)))
      ≤ listSizeHOL numTreeSize xs + 1 := by
  have h1 := numTreeSize_nth xs j
  have h2 : numTreeSize (numTreeNth i (listDecTree id (numTreeNth j xs)))
      ≤ numTreeSize (numTreeNth j xs) := by
    cases numTreeNth j xs with
    | tree v l =>
      simp only [listDecTree, List.map_id, numTreeSize]
      have h3 := numTreeSize_nth l i
      have h4 := numTree1Size_eq l
      rw [← h4] at h3
      omega
  omega

/-! ## Word64 and mlstring encoders -/

/-- HOL `word64_enc'_def`: a word is its value. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "word64_enc'_def"]
def word64Enc' (n : BitVec 64) : NumTree := .tree n.toNat []

/-- HOL `word64_dec'_def`: the value as a word. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "word64_dec'_def"]
def word64Dec' : NumTree → BitVec 64
  | .tree n _ => BitVec.ofNat 64 n

/-- HOL `word64_dec_enc'`. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "word64_dec_enc'"]
theorem word64Dec'_word64Enc' (n : BitVec 64) : word64Dec' (word64Enc' n) = n := by
  simp only [word64Enc', word64Dec']
  exact BitVec.ofNat_toNat 64 n

/-- HOL `mlstring_enc'_def`: encode the exploded character list. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "mlstring_enc'_def"]
def mlstringEnc' : MlString → NumTree
  | .implode s => listEncTree chrEnc' s

/-- HOL `mlstring_dec'_def`: decode the character list and implode it. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "mlstring_dec'_def"]
def mlstringDec' (t : NumTree) : MlString :=
  .implode (listDecTree chrDec' t)

/-- HOL `mlstring_dec_enc'`. -/
@[hol "cakeml/compiler/backend/serialiser/num_tree_enc_decScript.sml" "mlstring_dec_enc'"]
theorem mlstringDec'_mlstringEnc' (s : MlString) : mlstringDec' (mlstringEnc' s) = s := by
  cases s with
  | implode l =>
    simp only [mlstringEnc', mlstringDec', listEncTree, listDecTree]
    have hm : (l.map chrEnc').map chrDec' = l := by
      induction l with
      | nil => rfl
      | cons y ys ih =>
        simp only [List.map_cons]
        rw [chrDec'_chrEnc', ih]
    rw [hm]

end Flapjack.Compiler.Backend.Serialiser

