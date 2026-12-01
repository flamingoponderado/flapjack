import Flapjack.Misc.Sptree.Wf
import Flapjack.Misc.Sptree.ToAList
import Mathlib.Data.Set.Basic

@[expose] public section

namespace Flapjack

theorem wfNatSetFromList {α : Type} (ls : List Nat) (ns : Spt α) (z : α)
    (hwf : sptWf ns = true) :
    sptWf (ls.foldl (fun s n => sptInsert n z s) ns) = true := by
  induction ls generalizing ns with
  | nil => exact hwf
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact ih (sptInsert a z ns) (sptWfInsert a z ns hwf)

theorem domainNatSetFromList (ls : List Nat) (ns : NumSet) :
    sptDomain (ls.foldl (fun s n => sptInsert n () s) ns) =
      fun k => sptDomain ns k ∨ k ∈ ls := by
  induction ls generalizing ns with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rw [ih (sptInsert a () ns), sptDomainInsert]
    ext k
    simp only [List.mem_cons]
    rw [or_assoc]
    constructor
    · intro h
      rcases h with a | (b | c)
      · exact Or.inr (Or.inl a)
      · exact Or.inl b
      · exact Or.inr (Or.inr c)
    · intro h
      rcases h with b | (a | c)
      · exact Or.inr (Or.inl b)
      · exact Or.inl a
      · exact Or.inr (Or.inr c)

end Flapjack
