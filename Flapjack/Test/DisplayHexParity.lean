module

public import Flapjack.Display
public import Flapjack.Compiler.Backend.PresLang.Stack

import all Flapjack.Display
public meta import Flapjack.Display
public meta import Flapjack.Compiler.Backend.PresLang.Hex
public meta import Flapjack.Basis.Pure.MlString

@[expose] public section

/-!
Regression checks for the byte-observable hexadecimal rendering used by the
explorer: `word_to_display` and the StackLang store/load cases render
`num_to_hex_mlstring` through `toStringOfBytes`, so the rendered bytes are
compared here with pinned values.
-/

namespace Flapjack

open Flapjack.Basis.Pure.MlString
open Flapjack.Compiler.Backend.PresLang.Hex

#guard toStringOfBytes (numToHexMlstring 0) = "0x0"

#guard toStringOfBytes (numToHexMlstring 16) = "0x10"

#guard toStringOfBytes (numToHexMlstring 255) = "0xFF"

#guard toStringOfBytes (numToHexMlstring 48879) = "0xBEEF"

#guard toStringOfBytes (numToHexMlstring 4294967295) = "0xFFFFFFFF"

end Flapjack
