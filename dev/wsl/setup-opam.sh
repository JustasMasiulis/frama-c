#!/usr/bin/env bash
# opam root and switch for Frama-C development, run as user jm.
#   setup-opam.sh <frama-c checkout>
set -euo pipefail

SRC=${1:?frama-c checkout}

if [ ! -d "$HOME/.opam" ]; then
  opam init --bare --disable-sandboxing --no-setup -y
fi

if ! opam switch list --short | grep -qx frama-c; then
  opam switch create frama-c ocaml-base-compiler.5.4.1 -y
fi

eval "$(opam env --switch=frama-c --set-switch)"
opam update -y

# The checkout may be a Windows git worktree that WSL git cannot read:
# resolve dependencies from a copy of its opam file only.
deps=$(mktemp -d)
cp "$SRC/opam" "$deps/frama-c.opam"
opam install -y --deps-only --with-test "$deps"
rm -r "$deps"

# Prover pinned by the opam file's dev setup.
opam install -y alt-ergo.2.6.4
