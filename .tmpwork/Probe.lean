import Flapjack.Compiler.Backend.Semantics.ClosProps.AppCallDests

namespace Flapjack.Compiler.Backend.ClosProps
open ClosLang

theorem probe_mem (xs : List Exp) (n : Nat) :
    n ∈ appCallDests none xs ↔ n ∈ appCallDests (some true) xs ∨ n ∈ appCallDests (some false) xs := by
  fun_induction appCallDests none xs
  all_goals unfold appCallDests
  all_goals simp_all (config := { failIfUnchanged := false }) [Set.mem_union, Set.mem_empty_iff_false,
    Set.mem_insert_iff, Set.mem_singleton_iff, List.map_attach_eq_pmap, List.pmap_eq_map]
  all_goals tauto

end Flapjack.Compiler.Backend.ClosProps
