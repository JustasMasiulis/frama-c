#!/usr/bin/env bash
# Frama-C build/test driver for WSL (user jm).
#
#   fc.sh <windows-checkout> sync      mirror sources to the native WSL filesystem
#   fc.sh <windows-checkout> build     sync + dune build
#   fc.sh <windows-checkout> test ...  sync + build + dev/test.sh ... (WP qualif via local cache)
#   fc.sh <windows-checkout> run ...   sync + build + arbitrary command in the mirror
#   fc.sh <windows-checkout> pull      copy test oracles back to the Windows checkout
#   fc.sh <windows-checkout> install   sync + build + install into the opam switch
#                                      (the WSL default, see setup-default.sh)
#
# The mirror lives under ~/src/<checkout-name>; the 9p mount is too slow to build on.
set -euo pipefail

SRC=$(realpath "${1:?checkout}")
CMD=${2:?command}
shift 2
DST="$HOME/src/$(basename "$SRC")"

# WSL appends the Windows PATH; keep Windows tools (git, python, ...) out.
export PATH=/usr/local/bin:/usr/bin:/bin
eval "$(opam env --switch=frama-c --set-switch)"

# z3 and cvc5; alt-ergo comes from the opam switch.
export PATH="$PATH:/opt/cep-frama-wsl-provers/bin"

# Local WP cache, filled by the provers above. Not the upstream wp-cache
# repository, which is private: prover results are recomputed on cache misses.
export FRAMAC_WP_QUALIF="$HOME/wp-cache"
export FRAMAC_WP_CACHE=update
mkdir -p "$FRAMAC_WP_QUALIF"

sync() {
  mkdir -p "$DST"
  # Test result dirs are generated per checkout (and some Windows-side ones are
  # root-owned by older builds): skip them on the sender only, so --delete
  # still removes the mirror's stale ones.
  rsync -a --delete \
    --exclude /.git --exclude _build --exclude /.tmp --exclude /.wp-cache \
    --filter '-s result/' --filter '-s result_*/' \
    "$SRC/" "$DST/"
}

build() {
  sync
  (cd "$DST" && make -s)
}

case "$CMD" in
  sync) sync ;;
  build) build ;;
  test)
    build
    (cd "$DST" && ./dev/test.sh "$@")
    ;;
  run)
    build
    (cd "$DST" && "$@")
    ;;
  install)
    build
    (cd "$DST" && make -s install PREFIX="$OPAM_SWITCH_PREFIX")
    ;;
  pull)
    # Oracle files only (oracle dirs also hold generated dune files); sources
    # are owned by the Windows checkout. drvfs refuses owners, modes and
    # times: compare by content instead.
    rsync -r --checksum --prune-empty-dirs --exclude /_build \
      --include '*/' --include '/**/oracle*/*.oracle' --exclude '*' \
      "$DST/" "$SRC/"
    ;;
  *) echo "unknown command: $CMD" >&2; exit 2 ;;
esac
