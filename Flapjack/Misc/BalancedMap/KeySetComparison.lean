module

public import Flapjack.Misc.BalancedMap.Semantics
public import Flapjack.FiniteMap.Comparison

@[expose] public section

namespace Flapjack.Misc.BalancedMap
open FiniteMap.Comparison

@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "key_set_cmp_def"]
def keySetCmp {κ ι ρ : Type} (cmp : κ → ι → ρ) (key : κ) (keys : Set ι)
    (result : ρ) : Prop :=
  ∀ query, query ∈ keys → cmp key query = result

@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "key_set_cmp_thm"]
theorem keySetCmpThm {κ : Type} (cmp : κ → κ → Ordering) (key key' : κ)
    (result : Ordering) (h : goodCmp cmp) :
    keySetCmp cmp key (keySet cmp key') result ↔ cmp key key' = result := by
  rcases h with ⟨hrefl, hsym, hswap, heqLt, hltEq, heqEq, _⟩
  constructor
  · intro hclass
    exact hclass key' (hrefl key')
  · intro hresult query hmem
    cases result with
    | lt => exact hltEq key key' query ⟨hresult, hmem⟩
    | eq => exact heqEq key key' query ⟨hresult, hmem⟩
    | gt =>
      apply (hswap key query).mpr
      exact heqLt query key' key ⟨hsym key' query hmem, (hswap key key').mp hresult⟩

@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "key_set_cmp2_def"]
def keySetCmp2 {κ ι ρ : Type} (cmp : κ → ι → ρ) (left : Set κ) (right : Set ι)
    (result : ρ) : Prop :=
  ∀ k1 k2, k1 ∈ left ∧ k2 ∈ right → cmp k1 k2 = result

@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "key_set_cmp2_thm"]
theorem keySetCmp2Thm {κ : Type} (cmp : κ → κ → Ordering) (key key' : κ)
    (result : Ordering) (h : goodCmp cmp) :
    keySetCmp2 cmp (keySet cmp key) (keySet cmp key') result ↔ cmp key key' = result := by
  rcases h with ⟨hrefl, hsym, hswap, heqLt, hltEq, heqEq, _⟩
  constructor
  · intro hclass
    exact hclass key key' ⟨hrefl key, hrefl key'⟩
  · intro hcmp k1 k2 hmem
    have hk1 : cmp key k1 = .eq := hmem.1
    have hk2 : cmp key' k2 = .eq := hmem.2
    have h1 : cmp k1 key = .eq := hsym key k1 hk1
    cases result with
    | lt =>
      exact hltEq k1 key' k2 ⟨heqLt k1 key key' ⟨h1, hcmp⟩, hk2⟩
    | gt =>
      have hkey' : cmp key' key = .lt := (hswap key key').mp hcmp
      have hk2' : cmp k2 key' = .eq := hsym key' k2 hk2
      have hk2key : cmp k2 key = .lt := heqLt k2 key' key ⟨hk2', hkey'⟩
      have hk2k1 : cmp k2 k1 = .lt := hltEq k2 key k1 ⟨hk2key, hk1⟩
      exact (hswap k1 k2).mpr hk2k1
    | eq =>
      exact heqEq k1 key' k2 ⟨heqEq k1 key key' ⟨h1, hcmp⟩, hk2⟩

end Flapjack.Misc.BalancedMap
