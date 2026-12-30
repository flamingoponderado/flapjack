#!/usr/bin/env bash
set -euo pipefail

# Compile throwaway declarations so syntax tests do not create false HOL ports
# in the repository's declaration inventory.
root_dir=$(cd "$(dirname "$0")/.." && pwd)
cd "$root_dir"

mktemp_cmd=mktemp
if [[ $(uname -s) == Darwin ]]; then
  if command -v gmktemp >/dev/null 2>&1; then
    mktemp_cmd=gmktemp
  elif [[ $(mktemp --version 2>/dev/null) == *"GNU coreutils"* ]]; then
    mktemp_cmd=mktemp
  else
    echo 'error: this script requires GNU mktemp on macOS; install it with: brew install coreutils' >&2
    exit 1
  fi
fi

lake build Flapjack.HolRef >/dev/null
test_file=$("$mktemp_cmd" --suffix=.lean)
trap 'rm -f "$test_file"' EXIT

printf '%s\n' \
  'import Flapjack.HolRef' \
  'open Flapjack' \
  '@[hol "cakeml/compiler/backend/reg_alloc/reg_allocScript.sml" "dec_deg_def"]' \
  'theorem exactSyntax : True := trivial' \
  '@[hol "cakeml/compiler/backend/reg_alloc/reg_allocScript.sml" "dec_deg_def" (list_as_array := [degrees])]' \
  'theorem qualifiedSyntax : True := trivial' \
  '@[hol "cakeml/compiler/backend/reg_alloc/reg_allocScript.sml" "dec_deg_def" 252 (list_as_array := [degrees, moves])]' \
  'theorem qualifiedLineSyntax : True := trivial' \
  '@[hol "cakeml/compiler/backend/reg_alloc/reg_allocScript.sml" "dec_deg_def" (words_as_type_indexed_bitvec)]' \
  'theorem wordsQualifierSyntax : True := trivial' \
  '@[hol "hol4/examples/pl-semantics/lprefix_lub/lprefix_lubScript.sml" "IMP_build_lprefix_lub_EQ"]' \
  'theorem pinnedExternalSyntax : True := trivial' \
  '@[hol "hol4/src/coalgebras/llistScript.sml" "LPREFIX_TRANS"]' \
  'theorem pinnedLlistSyntax : True := trivial' \
  '@[hol "hol4/src/n-bit/fcpScript.sml" "dimindex_def"]' \
  'theorem pinnedFcpSyntax : True := trivial' \
  '@[hol "HOL/src/list/src/listScript.sml" "EL_def"]' \
  'theorem submoduleSyntax : True := trivial' \
  '@[hol "HOL/src/floating-point/machine_ieeeScript.sml" "fp64_to_float_def" 16]' \
  'theorem generatedFp64Syntax : True := trivial' \
  '#hol_refs' > "$test_file"
output=$(lake lean "$test_file")
[[ "$output" == *'qualifiedSyntax  cakeml/compiler/backend/reg_alloc/reg_allocScript.sml  dec_deg_def (list_as_array := [degrees])'* ]]
[[ "$output" == *'qualifiedLineSyntax  cakeml/compiler/backend/reg_alloc/reg_allocScript.sml  dec_deg_def :252 (list_as_array := [degrees, moves])'* ]]
[[ "$output" == *'exactSyntax  cakeml/compiler/backend/reg_alloc/reg_allocScript.sml  dec_deg_def'* ]]
[[ "$output" == *'wordsQualifierSyntax  cakeml/compiler/backend/reg_alloc/reg_allocScript.sml  dec_deg_def (words_as_type_indexed_bitvec)'* ]]
[[ "$output" == *'pinnedExternalSyntax  hol4/examples/pl-semantics/lprefix_lub/lprefix_lubScript.sml  IMP_build_lprefix_lub_EQ'* ]]
[[ "$output" == *'pinnedLlistSyntax  hol4/src/coalgebras/llistScript.sml  LPREFIX_TRANS'* ]]
[[ "$output" == *'pinnedFcpSyntax  hol4/src/n-bit/fcpScript.sml  dimindex_def'* ]]
[[ "$output" == *'submoduleSyntax  HOL/src/list/src/listScript.sml  EL_def'* ]]
[[ "$output" == *'generatedFp64Syntax  HOL/src/floating-point/machine_ieeeScript.sml  fp64_to_float_def :16'* ]]

printf '%s\n' \
  'import Flapjack.HolRef' \
  '@[hol "hol4/examples/pl-semantics/otherScript.sml" "not_pinned"]' \
  'theorem unpinnedExternal : True := trivial' > "$test_file"
if output=$(lake lean "$test_file" 2>&1); then
  echo 'unpinned external HOL path was accepted' >&2
  printf '%s\n' "$output" >&2
  exit 1
fi
printf '%s\n' "$output"
[[ "$output" == *'path must be a safe'* ]] || { echo 'expected qualifier diagnostic absent' >&2; exit 1; }

printf '%s\n' \
  'import Flapjack.HolRef' \
  '@[hol "cakeml/compiler/backend/reg_alloc/reg_allocScript.sml" "dec_deg_def" (list_as_array := [])]' \
  'theorem emptyQualifier : True := trivial' > "$test_file"
if output=$(lake lean "$test_file" 2>&1); then
  echo 'empty list_as_array qualifier was accepted' >&2
  printf '%s\n' "$output" >&2
  exit 1
fi
printf '%s\n' "$output"
[[ "$output" == *'unexpected token'* ]] || { echo 'expected qualifier diagnostic absent' >&2; exit 1; }

printf '%s\n' \
  'import Flapjack.HolRef' \
  '@[hol "cakeml/compiler/backend/reg_alloc/reg_allocScript.sml" "dec_deg_def" (list_as_array := [degrees, degrees])]' \
  'theorem duplicateFields : True := trivial' > "$test_file"
if output=$(lake lean "$test_file" 2>&1); then
  echo 'duplicate list_as_array fields were accepted' >&2
  printf '%s\n' "$output" >&2
  exit 1
fi
printf '%s\n' "$output"
[[ "$output" == *'list_as_array fields must be distinct'* ]] || { echo 'expected qualifier diagnostic absent' >&2; exit 1; }

# A literal or compound `NeZero` argument is never a valid positivity
# discharge, a reducible zero-width abbreviation must be unfolded, and nested
# binders must be resolved in their own de Bruijn context.
printf '%s\n' \
  'import Flapjack.HolRef' \
  '@[hol "cakeml/pancake/semantics/panSemScript.sml" "state" (words_as_type_indexed_bitvec)]' \
  'theorem literalNeZero [NeZero 5] (x : BitVec 5) : True := trivial' > "$test_file"
if output=$(lake lean "$test_file" 2>&1); then
  echo 'literal NeZero binder under the words qualifier was accepted' >&2
  printf '%s\n' "$output" >&2
  exit 1
fi
printf '%s\n' "$output"
[[ "$output" == *'NeZero must discharge a local width variable'* ]] || { echo 'expected qualifier diagnostic absent' >&2; exit 1; }

printf '%s\n' \
  'import Flapjack.HolRef' \
  '@[hol "cakeml/pancake/semantics/panSemScript.sml" "state" (words_as_type_indexed_bitvec)]' \
  'theorem compoundNeZero {w : Nat} [NeZero (w - w)] (x : BitVec w) : True := trivial' > "$test_file"
if output=$(lake lean "$test_file" 2>&1); then
  echo 'compound NeZero binder under the words qualifier was accepted' >&2
  printf '%s\n' "$output" >&2
  exit 1
fi
printf '%s\n' "$output"
[[ "$output" == *'NeZero must discharge a local width variable'* ]] || { echo 'expected qualifier diagnostic absent' >&2; exit 1; }

printf '%s\n' \
  'import Flapjack.HolRef' \
  'abbrev ZeroWord (w : Nat) := BitVec w' \
  '@[hol "cakeml/pancake/semantics/panSemScript.sml" "state" (words_as_type_indexed_bitvec)]' \
  'theorem zeroWidthAbbrev (x : ZeroWord 0) : True := trivial' > "$test_file"
if output=$(lake lean "$test_file" 2>&1); then
  echo 'zero-width reducible abbreviation under the words qualifier was accepted' >&2
  printf '%s\n' "$output" >&2
  exit 1
fi
printf '%s\n' "$output"
[[ "$output" == *'word dimension is the literal 0'* ]] || { echo 'expected qualifier diagnostic absent' >&2; exit 1; }

# A nullary reducible abbreviation used as a type is a bare `.const`, not an
# application, so it must be unfolded before the `.app` default is applied;
# otherwise `abbrev ZeroWord := BitVec 0` hides a zero-width word.
printf '%s\n' \
  'import Flapjack.HolRef' \
  'abbrev ZeroWord := BitVec 0' \
  '@[hol "cakeml/pancake/semantics/panSemScript.sml" "state" (words_as_type_indexed_bitvec)]' \
  'theorem nullaryZeroWidthAbbrev (x : ZeroWord) : True := trivial' > "$test_file"
if output=$(lake lean "$test_file" 2>&1); then
  echo 'nullary zero-width abbreviation under the words qualifier was accepted' >&2
  printf '%s\n' "$output" >&2
  exit 1
fi
printf '%s\n' "$output"
[[ "$output" == *'word dimension is the literal 0'* ]] || { echo 'expected qualifier diagnostic absent' >&2; exit 1; }

printf '%s\n' \
  'import Flapjack.HolRef' \
  'abbrev W (w : Nat) := BitVec w' \
  '@[hol "cakeml/pancake/semantics/panSemScript.sml" "state" (words_as_type_indexed_bitvec)]' \
  'theorem parameterizedZeroWidthAbbrev (x : W 0) : True := trivial' > "$test_file"
if output=$(lake lean "$test_file" 2>&1); then
  echo 'parameterized zero-width abbreviation under the words qualifier was accepted' >&2
  printf '%s\n' "$output" >&2
  exit 1
fi
printf '%s\n' "$output"
[[ "$output" == *'word dimension is the literal 0'* ]] || { echo 'expected qualifier diagnostic absent' >&2; exit 1; }

printf '%s\n' \
  'import Flapjack.HolRef' \
  'abbrev W (w : Nat) := BitVec w' \
  '@[hol "cakeml/pancake/semantics/panSemScript.sml" "state" (words_as_type_indexed_bitvec)]' \
  'theorem parameterizedPositiveWidthAbbrev {w : Nat} [NeZero w] (x : W w) : True := trivial' > "$test_file"
if ! output=$(lake lean "$test_file" 2>&1); then
  echo 'parameterized positive-width abbreviation under the words qualifier was rejected' >&2
  printf '%s\n' "$output" >&2
  exit 1
fi
printf '%s\n' "$output"

# A declaration type containing a structure projection must be traversed
# (`Expr.proj`), not skipped or crashed on.
printf '%s\n' \
  'import Flapjack.HolRef' \
  'structure Box where' \
  '  n : Nat' \
  '@[hol "cakeml/pancake/semantics/panSemScript.sml" "state" (words_as_type_indexed_bitvec)]' \
  'theorem projectionTraversal {w : Nat} [NeZero w] (x : BitVec w) (b : Box)' \
  '    (h : b.n = 0) : True := trivial' > "$test_file"
if ! output=$(lake lean "$test_file" 2>&1); then
  echo 'a structure projection in the declaration type was rejected or crashed' >&2
  printf '%s\n' "$output" >&2
  exit 1
fi
printf '%s\n' "$output"

printf '%s\n' \
  'import Flapjack.HolRef' \
  '@[hol "cakeml/pancake/semantics/panSemScript.sml" "state" (words_as_type_indexed_bitvec)]' \
  'theorem nestedMissingNeZero (f : (u : Unit) → (m : Nat) → BitVec m) : True := trivial' > "$test_file"
if output=$(lake lean "$test_file" 2>&1); then
  echo 'nested forall with an undischarged width under the words qualifier was accepted' >&2
  printf '%s\n' "$output" >&2
  exit 1
fi
printf '%s\n' "$output"
[[ "$output" == *'has no NeZero binder'* ]] || { echo 'expected qualifier diagnostic absent' >&2; exit 1; }

printf '%s\n' \
  'import Flapjack.HolRef' \
  '@[hol "cakeml/pancake/semantics/panSemScript.sml" "state" (words_as_type_indexed_bitvec)]' \
  'theorem nestedBoundNeZero (a : ∀ {w : Nat} [NeZero w], BitVec w) : True := trivial' > "$test_file"
if ! output=$(lake lean "$test_file" 2>&1); then
  echo 'nested forall with its own NeZero binder was rejected' >&2
  printf '%s\n' "$output" >&2
  exit 1
fi
printf '%s\n' "$output"

printf '%s\n' \
  'import Flapjack.HolRef' \
  '@[hol "cakeml/compiler/inference/inferScript.sml" "add_constraint_def"' \
  '  (fmap_as_finite_support := [subst]) (equal_on_wfs_substitutions)]' \
  'theorem wfsQualifierOnTheorem : True := trivial' > "$test_file"
if output=$(lake lean "$test_file" 2>&1); then
  echo 'equal_on_wfs_substitutions was accepted on a theorem' >&2
  exit 1
fi
printf '%s\n' "$output"
[[ "$output" == *'is for definitions, not theorems'* ]] || { echo 'expected theorem diagnostic absent' >&2; exit 1; }

lake lean scripts/tests/fixtures/NestedRelationDependencies.lean
echo 'HOL reference attribute syntax: exact and qualified forms pass; invalid qualifiers rejected'
