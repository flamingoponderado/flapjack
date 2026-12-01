import Flapjack.FfiHOL
open Flapjack
def test1 : HolFinalEvent :=
  { name := HolFfiName.extCall "x", configuration := [], bytes := [], outcome := HolFfiOutcome.failed }
def test2 : Option (HolFinalEvent) := some ({ name := HolFfiName.extCall "x", configuration := [], bytes := [], outcome := HolFfiOutcome.failed })
