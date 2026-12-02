import Flapjack.Compiler.Backend.PresLang.Hex
import Flapjack.Basis.Pure.MlString.Ops
namespace Flapjack.Compiler.Backend.PresLang.Hex
open Flapjack.Basis.Pure.MlString

def jsonConcatWith : List MlString → MlString → MlString
  | [], _ => .implode []
  | [s], _ => s
  | s :: ss, c => strcat s (strcat c (jsonConcatWith ss c))

def printable (c : HolChar) : Bool :=
  32 ≤ c.toNat && c.toNat < 127 && c ≠ BitVec.ofNat 8 34 && c ≠ BitVec.ofNat 8 92

def nRevHexDigs : Nat → Nat → List HolChar
  | 0, _ => []
  | n + 1, x => numToHexDigit (x % 16) ++ nRevHexDigs n (x / 16)
end Flapjack.Compiler.Backend.PresLang.Hex
