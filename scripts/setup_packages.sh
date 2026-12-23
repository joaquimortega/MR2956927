#!/usr/bin/env bash
# Prepare `.lake/packages` of a paper that depends on AnalysisToolkit: a real folder with one symlink
# per package of the shared store and one to the built checkout of the release.  Nothing is cloned.
# Usage, from the root of the paper: setup_packages.sh <tag>      (run it again to change the tag)
set -euo pipefail
tag="${1:?usage: setup_packages.sh <tag>}"
store="${TOOLKIT_STORE:-/data/lean/lean-packages/v4.37.0-rc2-mathlib-a7bad5ae-tauceti-b1f62893}"
rel="${TOOLKIT_RELEASES:-/data/lean/papers-lean/toolkit-releases}/$tag"
[ -f lakefile.toml ] || [ -f lakefile.lean ] || { echo "run it from the root of the paper"; exit 1; }
[ -d "$rel/.lake/build/lib/lean/AnalysisToolkit" ] || { echo "release $tag is not built in $rel"; exit 1; }
mkdir -p .lake
# An old project has a symlink to the store itself: replace the link (the store is not touched).
if [ -L .lake/packages ]; then rm .lake/packages; fi
mkdir -p .lake/packages
for p in "$store"/*/; do ln -sfnT "${p%/}" ".lake/packages/$(basename "$p")"; done
ln -sfnT "$rel" .lake/packages/AnalysisToolkit
rev="$(git -C "$rel" rev-parse HEAD)"
echo "AnalysisToolkit $tag = $rev"
python3 - "$tag" "$rev" "$rel/lake-manifest.json" <<'P'
import json, pathlib, sys
tag, rev, src = sys.argv[1:]
# The manifest of the paper is the one of the library plus the library itself: the same pins, and
# `lake update`, which would write in the store, is not needed.
m = json.load(open(src))
out = pathlib.Path("lake-manifest.json")
name = json.load(open(out))["name"] if out.exists() else None
if name is None:
    import tomllib
    name = tomllib.load(open("lakefile.toml", "rb"))["name"]
m["name"] = name
m["packages"].insert(0, {
    "url": "https://github.com/joaquimortega/AnalysisToolkit", "type": "git", "subDir": None, "scope": "",
    "rev": rev, "name": "AnalysisToolkit", "manifestFile": "lake-manifest.json", "inputRev": tag,
    "inherited": False, "configFile": "lakefile.toml"})
out.write_text(json.dumps(m, indent=1, ensure_ascii=False) + "\n")
P
