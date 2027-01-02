module

public import Flapjack.Misc.BalancedMap.Union
public meta import Flapjack.Misc.BalancedMap.Core
public meta import Flapjack.Misc.BalancedMap.Union

@[expose] public section
namespace Flapjack.Test.BalancedMapDefinitionFixtures
open Flapjack.Misc.BalancedMap

private def cmp (x y : Nat) : Ordering :=
  if x < y then .lt else if x = y then .eq else .gt

private def balanced7 : Map Nat Nat :=
  .bin 7 4 40
    (.bin 3 2 20 (.bin 1 1 10 .tip .tip) (.bin 1 3 30 .tip .tip))
    (.bin 3 6 60 (.bin 1 5 50 .tip .tip) (.bin 1 7 70 .tip .tip))

private def balanced3 : Map Nat Nat :=
  .bin 3 2 20 (.bin 1 1 10 .tip .tip) (.bin 1 3 30 .tip .tip)

private def alt3 : Map Nat Nat :=
  .bin 3 2 200 (.bin 1 1 100 .tip .tip) (.bin 1 3 300 .tip .tip)

#guard decide (insertR cmp 3 77 (.bin 1 3 30 .tip .tip) =
  .bin 1 3 30 .tip .tip)

#guard decide (insertR cmp 2 20 (.bin 2 3 30 (.bin 1 1 10 .tip .tip) .tip) =
  .bin 3 2 20 (.bin 1 1 10 .tip .tip) (.bin 1 3 30 .tip .tip))

#guard decide (insertR cmp 4 40 (.bin 2 3 30 .tip (.bin 1 5 50 .tip .tip)) =
  .bin 3 4 40 (.bin 1 3 30 .tip .tip) (.bin 1 5 50 .tip .tip))

#guard decide (insertR cmp 4 40
    (.bin 3 2 20 (.bin 1 1 10 .tip .tip) (.bin 1 3 30 .tip .tip)) =
  .bin 4 2 20 (.bin 1 1 10 .tip .tip)
    (.bin 2 3 30 .tip (.bin 1 4 40 .tip .tip)))

#guard decide (link 3 30 (.tip : Map Nat Nat) (.bin 1 5 50 .tip .tip) =
  .bin 2 5 50 (.bin 1 3 30 .tip .tip) .tip)

#guard decide (link 4 40 (.bin 1 3 30 .tip .tip) (.tip : Map Nat Nat) =
  .bin 2 3 30 .tip (.bin 1 4 40 .tip .tip))

#guard decide (link 2 20 (.bin 1 1 10 .tip .tip)
    (.bin 5 10 100
      (.bin 3 5 50 (.bin 1 4 40 .tip .tip) (.bin 1 6 60 .tip .tip))
      (.bin 1 11 110 .tip .tip)) =
  .bin 7 5 50
    (.bin 3 2 20 (.bin 1 1 10 .tip .tip) (.bin 1 4 40 .tip .tip))
    (.bin 3 10 100 (.bin 1 6 60 .tip .tip) (.bin 1 11 110 .tip .tip)))

#guard decide (link 8 80
    (.bin 5 4 40 (.bin 1 2 20 .tip .tip)
      (.bin 3 6 60 (.bin 1 5 50 .tip .tip) (.bin 1 7 70 .tip .tip)))
    (.bin 1 10 100 .tip .tip) =
  .bin 7 6 60
    (.bin 3 4 40 (.bin 1 2 20 .tip .tip) (.bin 1 5 50 .tip .tip))
    (.bin 3 8 80 (.bin 1 7 70 .tip .tip) (.bin 1 10 100 .tip .tip)))

#guard decide (filterLt cmp (some 4) balanced7 =
  .bin 3 2 20 (.bin 1 1 10 .tip .tip) (.bin 1 3 30 .tip .tip))

#guard decide (filterLt cmp (some 5) balanced7 =
  .bin 4 2 20 (.bin 1 1 10 .tip .tip)
    (.bin 2 3 30 .tip (.bin 1 4 40 .tip .tip)))

#guard decide (filterLt cmp none balanced3 = balanced3)

#guard decide (filterGt cmp (some 4) balanced7 =
  .bin 3 6 60 (.bin 1 5 50 .tip .tip) (.bin 1 7 70 .tip .tip))

#guard decide (filterGt cmp (some 3) balanced7 =
  .bin 4 6 60 (.bin 2 5 50 (.bin 1 4 40 .tip .tip) .tip)
    (.bin 1 7 70 .tip .tip))

#guard decide (filterGt cmp none balanced3 = balanced3)

#guard decide (trim cmp (some 5) none balanced7 =
  .bin 3 6 60 (.bin 1 5 50 .tip .tip) (.bin 1 7 70 .tip .tip))

#guard decide (trim cmp none (some 3) balanced7 = balanced3)

#guard decide (trim cmp (some 4) (some 6) balanced7 =
  .bin 1 5 50 .tip .tip)

#guard decide (trim cmp none none balanced3 = balanced3)

#guard decide (hedgeUnion cmp none none balanced3 balanced3 = balanced3)

#guard decide (hedgeUnion cmp none none balanced3 alt3 = balanced3)

#guard decide (hedgeUnion cmp (some 2) (some 3) balanced7 alt3 = balanced7)

#guard decide (union cmp balanced3 alt3 = balanced3)

#guard decide (union cmp alt3 balanced3 = alt3)

#guard decide (union cmp (.tip : Map Nat Nat) balanced3 = balanced3)

#guard decide (union cmp balanced3 (.tip : Map Nat Nat) = balanced3)

#guard decide (union cmp balanced7 alt3 = balanced7)

#guard decide (unionWithKey cmp (fun _ x y => x * 1000 + y) balanced3 alt3 =
  .bin 3 2 20200 (.bin 1 1 10100 .tip .tip) (.bin 1 3 30300 .tip .tip))

#guard decide (unionWithKey cmp (fun _ x y => x + y) balanced3
    (.bin 2 4 400 (.bin 1 5 500 .tip .tip) .tip) =
  .bin 5 2 20 (.bin 1 1 10 .tip .tip)
    (.bin 3 5 500 (.bin 1 3 30 .tip .tip) (.bin 1 4 400 .tip .tip)))

def runChecks : IO Bool := do
  IO.println "BalancedMapDefinitionFixtures: 28 HOL EVAL fixture rows checked"
  return true

end Flapjack.Test.BalancedMapDefinitionFixtures
