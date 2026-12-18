module

public import Flapjack.Misc.PredSet
public import Flapjack.Misc.Sptree.ToAList

@[expose] public section

/-!
# HOL misc `EVEN_fromList2_lemma`

`cakeml/misc/miscScript.sml:355` (a `[local]` theorem) says that folding a list
into an `sptree` with step `(i + 2, insert i a t)` preserves evenness of the key
domain, when the starting offset and the starting domain are even:

```
Theorem EVEN_fromList2_lemma[local]:
  !l n t. EVEN n /\ (!x. x IN domain t ==> EVEN x) ==>
    !x. x IN domain (SND (FOLDL (\(i,t) a. (i + 2,insert i a t)) (n,t) l)) ==> EVEN x
```

`EVEN` is the tagged `holEven`, `domain` the tagged `sptDomain` and `insert` the
tagged `sptInsert`, all over the exact `Spt` carrier. HOL sets are predicates, so
`x IN domain t` is the application `sptDomain t x` rather than set membership;
`SND` is `.2` and `FOLDL f a l` is `l.foldl f a`. The element type stays generic,
exactly as in the capture (`l : α list`, `t : α sptree$num_map`).
-/

namespace Flapjack

/-- Original `EVEN_fromList2_lemma`: folding a list into the tree with offset
    step `(i + 2, insert i a t)` keeps every key of the resulting domain even.
    HOL proves it by `Induct` on the list and `full_simp_tac`; the Lean proof
    inducts on the list, rewrites the fold's cons equation, and uses the tagged
    `sptDomainInsert` to split the new domain into the fresh key `n` (even by
    the hypothesis) and the old domain (even by the other hypothesis). -/
@[hol "cakeml/misc/miscScript.sml" "EVEN_fromList2_lemma"]
theorem evenFromList2Lemma {α : Type} (l : List α) (n : Nat) (t : Spt α)
    (h : holEven n ∧ ∀ x, sptDomain t x → holEven x) :
    ∀ x, sptDomain
      (l.foldl (fun (p : Nat × Spt α) a => (p.1 + 2, sptInsert p.1 a p.2)) (n, t)).2 x →
      holEven x := by
  obtain ⟨hn, ht⟩ := h
  induction l generalizing n t with
  | nil =>
    intro x hx
    exact ht x hx
  | cons a l ih =>
    intro x hx
    simp only [List.foldl_cons] at hx
    apply ih (n + 2) (sptInsert n a t) _ _ x hx
    · unfold holEven at hn ⊢
      omega
    · intro y hy
      rw [sptDomainInsert] at hy
      rcases hy with rfl | hy
      · exact hn
      · exact ht y hy

end Flapjack
