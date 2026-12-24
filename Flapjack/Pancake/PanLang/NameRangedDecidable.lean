module

public import Flapjack.Pancake.PanLang.Prog

@[expose] public section

/-! List-bounded decidability for the `NameRanged` predicate.  The
`PresLang` display modules use this decider when checking printed identifiers;
keeping it in one module avoids duplicating the local instance in each
printer. -/
namespace Flapjack.Pancake.PanLang

instance (s : String) : Decidable (NameRanged s) :=
  List.decidableBAll (fun c : Char => c.toNat < 256) s.toList

end Flapjack.Pancake.PanLang
