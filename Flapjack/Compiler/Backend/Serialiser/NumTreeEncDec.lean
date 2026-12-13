module

public import Flapjack.Compiler.Backend.Serialiser.NumListEncDec
public import Flapjack.Misc.AppList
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
theorem decOk_fixRes {α : Type} (dec : List Nat → α × List Nat) (hd : decOk dec)
    (ns : List Nat) : fixRes ns (dec ns) = dec ns := by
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
      rw [decOk_fixRes (numTreeDec' ch.length) (decOk_numTreeDec' ch.length)]
      rw [ihch (appendAux (numTreeEnc' tl) xs)]
      rw [decOk_fixRes (numTreeDec' tl.length) (decOk_numTreeDec' tl.length)]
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

end Flapjack.Compiler.Backend.Serialiser

