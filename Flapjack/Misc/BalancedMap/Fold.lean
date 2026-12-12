module

public import Flapjack.Misc.BalancedMap.Core

@[expose] public section

/-!
# Balanced-map folds, maps and quantifiers

The structural recursions over the balanced-map tree that `mlmapScript.sml`
(CakeML's `map` wrapper) is defined through: `foldrWithKey`, `toAscList`,
`mapWithKey`, `map`, `every` and `exists`. Each clause is HOL's, with `Bin`'s
cached size kept as the constructor field, exactly as `Core.lean` does.
-/

namespace Flapjack.Misc.BalancedMap

/-- Exact HOL `foldrWithKey_def`. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "foldrWithKey_def"]
def foldrWithKey {κ ν ρ : Type} (f : κ → ν → ρ → ρ) (z : ρ) : Map κ ν → ρ
  | .tip => z
  | .bin _ kx x l r => foldrWithKey f (f kx x (foldrWithKey f z r)) l

/-- Exact HOL `toAscList_def`. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "toAscList_def"]
def toAscList {κ ν : Type} : Map κ ν → List (κ × ν) :=
  foldrWithKey (fun k x xs => (k, x) :: xs) []

/-- Exact HOL `mapWithKey_def`. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "mapWithKey_def"]
def mapWithKey {κ ν ρ : Type} (f : κ → ν → ρ) : Map κ ν → Map κ ρ
  | .tip => .tip
  | .bin s kx x l r => .bin s kx (f kx x) (mapWithKey f l) (mapWithKey f r)

/-- Exact HOL `map_def`. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "map_def"]
def map {κ ν ρ : Type} (f : ν → ρ) (t : Map κ ν) : Map κ ρ :=
  mapWithKey (fun _ x => f x) t

/-- Exact HOL `every_def`. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "every_def"]
def every {κ ν : Type} (f : κ → ν → Bool) : Map κ ν → Bool
  | .tip => true
  | .bin _ kx x l r =>
    if f kx x then (if every f l then every f r else false) else false

/-- Exact HOL `exists_def`. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "exists_def"]
def «exists» {κ ν : Type} (f : κ → ν → Bool) : Map κ ν → Bool
  | .tip => false
  | .bin _ kx x l r =>
    if f kx x then true else (if «exists» f l then true else «exists» f r)

end Flapjack.Misc.BalancedMap
