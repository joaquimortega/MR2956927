#!/usr/bin/env bash
# Create a git worktree for a task, with its own `.lake/packages` and a copy of the main build.
# Usage: scripts/new_worktree.sh <name> [base-ref]
#   creates ../wt-MR2956927/<name> on branch impl/<name>
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
name="$1"; base="${2:-HEAD}"
wt="$(dirname "$root")/wt-MR2956927/$name"
mkdir -p "$(dirname "$wt")"
git -C "$root" worktree add -q -b "impl/$name" "$wt" "$base"
(cd "$wt" && scripts/setup_packages.sh v0.3.0 >/dev/null)
if [ -d "$root/.lake/build" ]; then cp -r "$root/.lake/build" "$wt/.lake/build"; fi
ln -s "$root/literature" "$wt/literature"; mkdir -p "$wt/scratch"
echo "$wt"
