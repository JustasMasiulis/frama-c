#!/bin/sh
# Run with FRAMAC pointing at the build being tested. The default uses PATH.
set -eu
src=$1
log=$(mktemp)
trap 'rm -f "$log"' EXIT
run() {
  # The ptests FRAMAC macro can include driver options.
  ${FRAMAC:-frama-c} "$src" -wp -wp-model Typed -wp-par 1 -wp-prover tip \
    -wp-prop kept,wrong,twice,local,large -wp-script dry -wp-cache none \
    "$@" >"$log" 2>&1
}
fail() { cat "$log" >&2; echo "exact_vc: $*" >&2; exit 1; }
require() { grep -Eq "$1" "$log" || fail "missing: $1"; }
# Shell reporting treats a deliberately untargeted VC with no external prover
# result as an error. Permit precisely this missing verdict, never a tactic error.
if ! run -wp-msg-key shell,tactical; then
  require 'Missing Test Results \(1\)'
  if grep 'User Error:' "$log" | grep -v 'Missing Test Results' >/dev/null; then
    fail 'positive scenario reported an unexpected error'
  fi
fi
require '\[Valid\] typed_walk_loop_invariant_kept_established \(Tactics 2\)'
require '\[(Unsuccess|NoResult)\] typed_walk_loop_invariant_kept_preserved \(Qed\)'
require '\[Unsuccess\] typed_negative_ensures_wrong \(Tactics 2\)'
require '\[Valid\] typed_repeated_ensures_twice \(Tactics 2\)'
require '\[Valid\] typed_separate_ensures_local \(Tactics 2\)'
# Without shell reporting, an undecided VC is not an error. First ensure
# this profile exits successfully on the same obligations without a bad step.
negative_run() { run -wp-msg-key=-shell,tactical "$@"; }
negative_run || fail 'control failed without shell reporting'
for scenario in STALE_ID NO_MATCH AMBIGUOUS MISSING_PARAM OVERSIZE_SHIFT; do
  status=0
  negative_run "-cpp-extra-args=-D$scenario" || status=$?
  [ "$status" = 1 ] || fail "$scenario: expected user error (1), got $status"
  case $scenario in
    STALE_ID) reason="No generated VC 'typed_walk_loop_invariant_kept_old'";;
    NO_MATCH) reason="required 'Wp.unfold' failed:.*no match";;
    AMBIGUOUS) reason="required 'Wp.instance' failed:.*ambiguous match";;
    MISSING_PARAM) reason="required 'Wp.instance' failed:.*not configured";;
    OVERSIZE_SHIFT) reason="required 'Wp.shift' failed: Too large shift";;
  esac
  # Join wrapped lines of each WP User Error, but never warnings or the
  # deferred-error summary. A warning and an unrelated error must not pass.
  awk '/^\[/ { if (err) print msg; err=($0 ~ /^\[wp\].*User Error:/); msg=$0; next }
       err { sub(/^[[:space:]]+/, ""); msg=msg " " $0 }
       END { if (err) print msg }' "$log" | grep -Eq "$reason" ||
    fail "$scenario: expected a WP User Error matching $reason"
done
