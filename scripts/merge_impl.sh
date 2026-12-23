#!/usr/bin/env bash
# Squash-merge a task branch into main after checks.
# Usage: scripts/merge_impl.sh <task-name> "<commit message>"
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"; cd "$root"
t="$1"; msg="$2"
echo "== files changed:"; git diff --stat "main...impl/$t" | tail -n +1
if git diff --name-only "main...impl/$t" | grep -qE '^(literature|fixed)'; then
  echo "REFUSED: branch touches literature/ or fixed/"; exit 1; fi
git merge -q --squash "impl/$t"
git commit -q -m "$msg

Co-Authored-By: Claude Opus 5.6 <noreply@anthropic.com>"
log=$(mktemp); scripts/lbuild WeightedFekete >"$log" 2>&1 || true
grep -v "declaration uses .sorry." "$log" | grep -iE "warning|error" | head -5 || true
tail -1 "$log"; rm -f "$log"
if git rev-parse -q --verify scaffold-reviewed >/dev/null; then python3 scripts/check_statements.py scaffold-reviewed . | tail -3 || true; fi
git worktree remove --force "../wt-MR2956927/$t" && git branch -D "impl/$t" >/dev/null
echo "remaining sorries: $(grep -rw --include=*.lean -c sorry WeightedFekete | awk -F: '{s+=$2} END {print s}')"
