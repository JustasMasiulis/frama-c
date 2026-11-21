# Frama-C fork on WSL

Build, test and install this fork in WSL (tested on Arch Linux WSL2), with no
Docker. The Windows checkout stays the source of truth; builds run on a copy in
the native Linux filesystem, because building on `/mnt/<drive>` is too slow.

## Fork contents

Branch `fix/wp-right-shift-comparisons`, rebased on upstream `master`
(`3dff90fc7`). WP soundness/precision fixes (shifts, bitwise masks, tactics,
initialization, Bytes-model Booleans, substitutions), exact GCC bit-count libc
contracts, and Why3 driver reuse. Each commit has its regression tests and a
Changelog entry; every commit builds on its own.

Upstream still proves a false left-shift property, e.g.
`((x|1) << p) <= ((x|1) << q) <==> p <= q` (fails for x = -1); this fork fixes
it (`left_shift_comparison.i`, `signed_nonzero_base`). Worth reporting upstream.

## One-time setup

Paths below assume the checkout is `D:\oss\frama-c` (`/mnt/d/oss/frama-c`) and
the build user is `jm`; adjust `SWITCH` in `setup-default.sh` for another user.

```sh
# 1. System packages and the en_US.UTF-8 locale (as root).
wsl -d archlinux -u root -- bash /mnt/d/oss/frama-c/dev/wsl/setup-root.sh

# 2. opam switch `frama-c`: OCaml 5.4.1, Frama-C deps, Why3 1.8.2, Alt-Ergo 2.6.4.
wsl -d archlinux -u jm -- bash /mnt/d/oss/frama-c/dev/wsl/setup-opam.sh /mnt/d/oss/frama-c

# 3. Build and install into the switch.
wsl -d archlinux -u jm -- bash /mnt/d/oss/frama-c/dev/wsl/fc.sh /mnt/d/oss/frama-c install

# 4. Make it the default `frama-c` for all WSL users (as root).
wsl -d archlinux -u root -- bash /mnt/d/oss/frama-c/dev/wsl/setup-default.sh
```

z3 and cvc5 are not installed by these scripts: `fc.sh` and the wrappers expect
them in `/opt/cep-frama-wsl-provers/bin` (change `PROVERS`/`PATH` otherwise).

## Daily use: `fc.sh <checkout> <command>`

Every command first mirrors the checkout to `~/src/<checkout-name>` (skipping
`.git`, `_build`, `.tmp`, test results), then builds with `make`.

| Command | Effect |
|---|---|
| `build` | Sync and build. |
| `test <args>` | `dev/test.sh <args>`, e.g. `test -c qualif plugins/wp/tests`, `test -a -u <file>`. |
| `run <cmd...>` | Any command in the mirror, e.g. `run make default-tests`. |
| `pull` | Copy `*.oracle` files back to the checkout (after `test -u`). |
| `install` | Install into the opam switch; the default `frama-c` follows. |

WP qualif tests use a local cache in `~/wp-cache` (`FRAMAC_WP_CACHE=update`):
upstream's wp-cache repository is private, so misses run the provers.

## Known baseline failures

They also fail on plain upstream in this environment:

- `tests/libc/c2y.t`, `tests/fc_script/estimate-difficulty.t`: plugins fail to
  load in these cram tests.
- `wp_plugin/compound_assigns.{2,5}` (qualif): local Alt-Ergo proves
  `bytes_swap_ensures_P` only through a tactic.

## Updating from upstream

```sh
git fetch --depth=400 origin refs/heads/master:refs/remotes/origin/master
git rebase origin/master
```

The clone is shallow and `origin` is configured to fetch only tag 33.0, hence
the explicit refspec. Then run `fc.sh ... run make default-tests` and
`fc.sh ... test -c qualif plugins/wp/tests`, and `install`.
