#!/usr/bin/env bash
# Fail if `lake build` emits a warning outside Flapjack/Test/.
#
# Run this after lean-action has already built: Lake replays diagnostics from
# its cache, so this second build is close to free and still reports every
# non-test warning, not just the modules that happened to rebuild.
set -uo pipefail

cd "$(dirname "$0")/.." || exit 1

log=$(mktemp)
trap 'rm -f "$log"' EXIT

lake build >"$log" 2>&1
build_status=$?

if [ "$build_status" -ne 0 ]; then
  echo "error: lake build failed" >&2
  grep -E '^error' "$log" >&2 | head -50
  exit "$build_status"
fi

count=$(awk '/^warning:/ && !/^warning: Flapjack\/Test\// { n++ }
             END { print n+0 }' "$log")

if [ "$count" -ne 0 ]; then
  echo "FAIL: lake build emitted $count non-test warning(s)" >&2
  echo >&2
  awk '/^warning:/ { remaining = ($0 !~ /^warning: Flapjack\/Test\// ? 4 : 0) }
       remaining > 0 { print; remaining-- }' "$log" >&2 | head -120
  cat >&2 <<'MSG'

The build is expected to be warning-free outside Flapjack/Test/. Lean's linters print the exact
correction for most of these -- apply that rather than inventing a fix, and
note that removing one unused simp argument can expose the next, so re-run
until the count stops changing.

Please do not silence a warning with `set_option linter.… false`. If a fix
needs a judgement call that isn't yours to make -- a signature change, or
dropping a hypothesis that callers pass by name -- say so on the PR instead.
MSG
  exit 1
fi

# A module restored from the artifact cache has a synthetic trace with an empty
# log, so its warnings do not appear in the build output. Do not report a clean
# result while any non-test module in the source tree is in that state. Traces
# left behind by deleted modules are stale and do not count.
synthetic_traces=()
while IFS= read -r trace; do
  rel=${trace#.lake/build/lib/lean/}
  source=${rel%.trace}.lean
  if [ -f "$source" ]; then
    synthetic_traces+=("$trace")
  fi
done < <(find .lake/build/lib/lean -name '*.trace' ! -path '*/Test/*' \
  -exec grep -El '"synthetic"[[:space:]]*:[[:space:]]*true' {} + 2>/dev/null | sort)

synthetic=${#synthetic_traces[@]}
if [ "$synthetic" -ne 0 ]; then
  echo "$synthetic modules were restored from the artifact cache; their warnings are unknown" >&2
  shown=("${synthetic_traces[@]:0:20}")
  printf '%s\n' "${shown[@]}" | sed 's/^/  /' >&2
  if [ "$synthetic" -gt 20 ]; then
    echo "  ... and $((synthetic - 20)) more" >&2
  fi
  echo "Delete those .trace files, then rebuild with LAKE_ARTIFACT_CACHE=false lake build." >&2
  exit 1
fi

echo "lake build: 0 non-test warnings"
