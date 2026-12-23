#!/usr/bin/env bash
# Run the comparator from the root of the paper, with a memory cap, under the lock common to all
# projects of the machine and the build lock of the paper.
#   scripts/run_comparator.sh                 all the theorems in one run (log: comparator/last_run.log)
#   scripts/run_comparator.sh PART…           one run for each PART, a list of theorems separated by
#                                             commas (without the prefix WeightedFekete.); the logs are joined
# The exported files (about 1 GB) go to .lake/comparator-tmp, on disk: /tmp is often in memory. They are
# deleted at the end, also when the run is killed.
# COMPARATOR_MEM is the memory cap (default 12G), COMPARATOR_FREE the GB that must be available.
set -uo pipefail
PROJECT="${PROJECT:-$(basename "$(git rev-parse --path-format=absolute --git-common-dir | xargs dirname)")}"
dir="$(cd "$(dirname "$0")" && pwd)"; log=comparator/last_run.log
tmp="$PWD/.lake/comparator-tmp/$$"; mkdir -p "$tmp"; trap 'rm -rf "$tmp"' EXIT; trap 'exit 130' INT TERM HUP
run() {  # run CONFIG
  ( exec 8>/tmp/papers-lean-comparator.lock 9>"/tmp/$PROJECT-lean-build.lock"
    while :; do  # the locks are released while there is not enough memory
      flock 8; flock 9
      [ "$(awk '/MemAvailable/{print int($2/1048576)}' /proc/meminfo)" -ge "${COMPARATOR_FREE:-14}" ] && break
      flock -u 9; flock -u 8; sleep 30
    done
    systemd-run --user --scope -q -p MemoryMax="${COMPARATOR_MEM:-12G}" -p MemorySwapMax=0 nice -n 19 \
      env TMPDIR="$tmp" LEAN_NUM_THREADS=2 COMPARATOR_BWRAP="$dir/bwrap-pkgs" lake comparator --config "$1" ) 2>&1
}
if [ $# -eq 0 ]; then run comparator/config.json > "$log"; code=$?; tail -2 "$log"; echo "exit $code"; exit $code; fi
all=0; : > "$log"
for part in "$@"; do
  python3 - "$part" "$tmp/config.json" <<'P'
import json, sys
c = json.load(open("comparator/config.json"))
names = ["WeightedFekete." + t for t in sys.argv[1].split(",")]
assert set(names) <= set(c["theorem_names"]), names
c["theorem_names"] = names
json.dump(c, open(sys.argv[2], "w"))
P
  echo "=== part: $part" >> "$log"
  run "$tmp/config.json" >> "$log"; code=$?; echo "=== exit $code" >> "$log"
  tail -2 "$log" | cut -c1-200; [ $code -eq 0 ] || all=1
done
echo "exit $all"; exit $all
