#!/usr/bin/env bash
# System packages for building and testing Frama-C as user jm.
set -euo pipefail
pacman -Syu --noconfirm --needed \
  base-devel git opam m4 bubblewrap unzip rsync patch diffutils which time \
  autoconf pkgconf gmp zlib graphviz python

# Tests run perl/python under LANG=en_US.UTF-8, which Arch does not generate.
sed -i 's/^#\(en_US.UTF-8 UTF-8\)/\1/' /etc/locale.gen
locale-gen
