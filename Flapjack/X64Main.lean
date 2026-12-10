import Flapjack.X64.NativeCLIAdapter

/-- Scratch entry point: Pancake on stdin, x86-64 assembly frame on stdout. -/
def main : IO UInt32 := do
  let source ← (← IO.getStdin).readToEnd
  match Flapjack.X64.NativeCLI.output .assembly source with
  | .error message =>
      IO.eprintln s!"x64main: {message}"
      return 1
  | .ok (warnings, text) =>
      for warning in warnings do
        IO.eprintln s!"warning: {warning}"
      IO.print text
      return 0
