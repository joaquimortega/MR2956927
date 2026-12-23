#!/usr/bin/env bash
# Quick check before `run_comparator.sh`: compare every constant of the challenge file (type, height,
# value, and the proofs inside the definitions) with the one of the same name in the paper. It lists all
# the differences at once. It does NOT look at the proofs of the main theorems nor at the axioms that they
# use: a main theorem proved with `sorry` passes here, and only the comparator refuses it.
# Usage, from the root of the paper: scripts/check_constants.sh [comparator/challenge.json]
# One environment at a time, 7 GB each. The last line starts with `OK` or is `FAILED`, and the exit code
# says the same.
set -uo pipefail
cfg="${1:-comparator/challenge.json}"; here="$(cd "$(dirname "$0")" && pwd)"
trap 'echo FAILED' ERR; set -eE
read -r challenge solution < <(python3 -c 'import json,sys; c=json.load(open(sys.argv[1])); print(c["challenge"], c["solution"])' "$cfg")
[ -n "$solution" ]
# No build of this project may start during the check.
PROJECT="${PROJECT:-$(basename "$(git rev-parse --path-format=absolute --git-common-dir | xargs dirname)")}"
exec 9>"/tmp/$PROJECT-lean-build.lock"; flock 9
# The comparison reads the compiled modules: they must be those of the present sources.
lake build --no-build "$challenge" "$solution" > /dev/null 2>&1 ||
  { echo "$challenge or $solution is not up to date: run scripts/lbuild $challenge $solution"; false; }
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
dump() {  # output file, arguments of DumpConstants
  local out="$1"; shift
  until [ "$(awk '/MemAvailable/{print int($2/1048576)}' /proc/meminfo)" -ge 9 ]; do sleep 5; done
  systemd-run --user --scope -q -p MemoryMax="${LEAN_MEM:-7G}" -p MemorySwapMax=0 nice -n 19 \
    env LEAN_NUM_THREADS=2 lake env lean --run "$here/DumpConstants.lean" "$@" > "$out" ||
    { echo "DumpConstants $1 stopped with an error (code $?; 137 means out of memory)"; return 1; }
  [ -s "$out" ] || { echo "DumpConstants $1: no output"; return 1; }
}
dump "$t/c" "$challenge"
dump "$t/s" "$solution" "$t/c"
python3 - "$t" "$cfg" <<'P'
import json, os, sys
rd = lambda f: {l.split("\t")[1]: l.rstrip("\n").split("\t")[2:] for l in open(f)}
c, s = rd(sys.argv[1] + "/c"), rd(sys.argv[1] + "/s")
cfg = json.load(open(sys.argv[2]))
main = set(cfg["theorems"])
bad = 0
if not main:
    sys.exit("the list of theorems is empty")
comp = cfg.get("config", "comparator/config.json")
if not os.path.exists(comp) or set(json.load(open(comp))["theorem_names"]) != main:
    sys.exit(f"{comp} does not have the same theorems as {sys.argv[2]}: run make_challenge.py")
for n in sorted(c):
    if n.startswith("_private.") and "_run_cmd" in n:
        continue
    what = []
    if n not in s:
        what = ["is not in the paper"]
    elif "axiom" in (c[n][0], s[n][0]):
        what = ["is an axiom"]
    else:
        # In the challenge the proofs of the main theorems are `sorry`.
        cols = ["kind or height", "type"] + ([] if n in main else ["value or proof"])
        what = [f"{k} ({a} ≠ {b})" if k.startswith("kind") else k
                for k, a, b in zip(cols, c[n], s[n]) if a != b]
    if what:
        bad += 1
        print(f"{n}: {', '.join(what)}")
missing = main - set(c)
for n in sorted(missing):
    print(f"{n}: main theorem that is not in the challenge file")
print(f"{len(c)} constants, {len(main)} main theorems, {bad + len(missing)} different")
sys.exit(1 if bad or missing else 0)
P
echo "OK (the proofs of the main theorems and the axioms are not checked: run_comparator.sh does it)"
