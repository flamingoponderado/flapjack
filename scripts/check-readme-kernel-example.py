#!/usr/bin/env python3
"""Check the README's "Compile in the Lean kernel" example.

Follows the README's instructions on its own two Lean snippets: runs the first
to get the syntax tree and the bytes, fills the bytes into the second in place
of the abbreviated `[179, 224, …]`, and runs that. The check passes when the
second snippet elaborates, its syntax tree is the one the parser printed, and
its theorem states the expected equation and depends on no axioms beyond the
three the README names. The program size given in the text must match too.

Needs a completed `lake build`. It takes about half a minute and 5.5 GB of
memory, so it is a separate CI step rather than part of `lake test`.
"""

import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
HEADING = "### Compile in the Lean kernel"
THEOREM = "program_compiles"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# Appended to the second snippet: the theorem must prove this equation. The
# heartbeat limit stops a mismatch from evaluating the compiler in the unifier.
STATEMENT = f"""
set_option maxHeartbeats 200000 in
example :
    (Flapjack.RiscV.NativeSource.compileDeclarations program).map (fun artifact => artifact.1) =
      some (%s : List (BitVec 8)) :=
  {THEOREM}
"""


def fail(message: str) -> None:
    sys.exit(f"FAIL README kernel example: {message}")


def snippets(readme: str) -> tuple[str, str, int]:
    parts = readme.split(f"\n{HEADING}\n")
    if len(parts) != 2:
        fail(f"expected one {HEADING!r} section, found {len(parts) - 1}")
    section = re.split(r"^#{1,3} ", parts[1], maxsplit=1, flags=re.M)[0]
    blocks = re.findall(r"^```lean\n(.*?)^```$", section, flags=re.M | re.S)
    if len(blocks) != 2:
        fail(f"expected two Lean snippets, found {len(blocks)}")
    sizes = re.findall(r"this\s+program\s+\(([\d,]+)\s+bytes\)", section)
    if len(sizes) != 1:
        fail(f"expected one 'this program (N bytes)' in the text, found {len(sizes)}")
    return blocks[0], blocks[1], int(sizes[0].replace(",", ""))


def run_lean(path: Path, text: str) -> str:
    path.write_text(text, encoding="utf-8")
    result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                            capture_output=True, text=True, encoding="utf-8")
    if result.returncode != 0:
        fail(f"{path.name} exited {result.returncode}:\n"
             f"{result.stdout[:4000]}{result.stderr[:4000]}")
    return result.stdout


def main() -> None:
    propose, program, size = snippets((ROOT / "README.md").read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory() as directory:
        output = run_lean(Path(directory) / "Propose.lean", propose)
        printed = re.fullmatch(r"\s*Except\.ok (.*)\nsome \[([\d,\s]+)\]\s*", output, flags=re.S)
        if printed is None:
            fail(f"unexpected output from Propose.lean:\n{output[:4000]}")
        tree = printed[1]
        data = [int(byte) for byte in printed[2].split(",")]

        abbreviated = re.findall(r"\[([\d, ]+), …\]", program)
        if len(abbreviated) != 1:
            fail(f"expected one abbreviated byte list, found {len(abbreviated)}")
        shown = [int(byte) for byte in abbreviated[0].split(",")]
        if data[:len(shown)] != shown:
            fail(f"the README shows first bytes {shown}, "
                 f"but the compiler emits {data[:len(shown)]}")
        if len(data) != size:
            fail(f"the README says the program is {size:,} bytes, "
                 f"but the compiler emits {len(data):,}")
        program = program.replace(f"[{abbreviated[0]}, …]", str(data))

        # Printed after the README's own output, to compare with the parser's tree.
        output = run_lean(Path(directory) / "Program.lean",
                          program + STATEMENT % data + "\n#eval IO.println (repr program)\n")

    # Lean wraps long messages, so compare with whitespace collapsed.
    output = " ".join(output.split())
    printed = re.fullmatch(rf"'{THEOREM}' depends on axioms: \[([^\]]*)\] (.*)", output)
    if printed is None:
        fail(f"unexpected output from Program.lean:\n{output[:4000]}")
    extra = set(printed[1].split(", ")) - AXIOMS
    if extra:
        fail(f"{THEOREM} depends on unexpected axioms: {', '.join(sorted(extra))}")
    if printed[2] != " ".join(tree.split()):
        fail(f"the README's syntax tree differs from the parser's:\n{tree}")
    print(f"PASS README kernel example ({len(data)} bytes)")


if __name__ == "__main__":
    main()
