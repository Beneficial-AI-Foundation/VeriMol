#!/bin/sh
# Builds, checks and packs the Linux release of VeriMol, offline and reproducibly.
#   SRC/packaging/linux/build-release.sh LEAN_PREFIX DEPS_DIR OUT_ARCHIVE
# DEPS_DIR is unused: VeriMol has no Lake dependencies and no other third-party sources.
set -eu
[ $# -eq 3 ] || { echo "usage: $0 LEAN_PREFIX DEPS_DIR OUT_ARCHIVE" >&2; exit 2; }
lean=$1 out=$3
: "${SOURCE_DATE_EPOCH:?SOURCE_DATE_EPOCH must be set}"
export PATH="$lean/bin:$PATH" TZ=UTC LC_ALL=C.UTF-8
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# 1. Build everything: the three libraries, the audit (Audit.lean runs while it is built and
#    fails the build if a rule of the project is broken, an axiom beyond the three standard ones
#    is used, or a theorem of the ledger has changed), the program and the tests. Lean reports
#    every sorry as "declaration uses 'sorry'"; fail on it (comments that mention sorry are fine).
cd "$root/SRC/LEAN"
lake build > "$work/build.log" 2>&1 || { cat "$work/build.log"; exit 1; }
cat "$work/build.log"
lake build app
if grep -q "declaration uses 'sorry'" "$work/build.log"; then echo "sorry in the build" >&2; exit 1; fi

# 2. Checks: the axiom audit of specs.csv, then the tests (lake test runs the audit again, every
#    test of Tests.lean, and leanchecker on every file of CODE, SPEC and PROOF).
python3 "$root/SRC/packaging/check_axioms.py" "$root/specs.csv" VeriMolProofs PROOF.VeriMolProofs
lake test

# 3. Stage. The program is the executable "app" of the lakefile; it is shipped as bin/verimol.
dist="$work/dist/VeriMol"
mkdir -p "$dist/bin"
cp .lake/build/bin/app "$dist/bin/verimol"
cp "$root/LICENSE" "$root/NOTICE" "$dist/"
strip "$dist/bin/verimol"

# 4. Pack deterministically.
(cd "$work/dist" && tar --sort=name --mtime="@$SOURCE_DATE_EPOCH" --owner=0 --group=0 --numeric-owner \
  --mode=a+rX,u+w,go-w --pax-option=exthdr.name=%d/PaxHeaders/%f,delete=atime,delete=ctime \
  -cf - VeriMol) | gzip -n -9 > "$out"
echo "wrote $out"; sha256sum "$out"
