#!/usr/bin/env bash
# Export one revision of this repository, plus its built PDF, as the contents
# of the public artifact repository.
#
#   tools/export-public.sh DEST [REV]     (REV defaults to HEAD)
#
# DEST is an existing, clean git clone of the public repository. Its tracked
# files are replaced by those of REV and the change is staged. The script
# never commits, tags or pushes: review `git -C DEST status`, then commit.
set -euo pipefail
[ $# -ge 1 ] || { sed -n '2,10p' "$0"; exit 2; }
src="$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
rev="$(git -C "$src" rev-parse --verify "${2:-HEAD}^{tree}")"
dest="$(cd "$1" && pwd -P)"
[ "$(git -C "$dest" rev-parse --show-toplevel)" = "$dest" ] || { echo "export-public: $dest is not the top of a git repository" >&2; exit 1; }
[ "$dest" != "$(cd "$src" && pwd -P)" ] || { echo "export-public: DEST is the source repository" >&2; exit 1; }
[ -z "$(git -C "$dest" status --porcelain)" ] || { echo "export-public: $dest has uncommitted changes" >&2; exit 1; }
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
git -C "$src" archive "$rev" | tar -x -C "$tmp"
make -C "$tmp" >"$tmp.log" 2>&1 || { tail -20 "$tmp.log" >&2; echo "export-public: the document build failed (log: $tmp.log)" >&2; exit 1; }
rm -f "$tmp.log"
git -C "$dest" rm -rq --ignore-unmatch .
git -C "$src" archive "$rev" | tar -x -C "$dest"
cp "$tmp/build/socal-design.pdf" "$dest/socal-design.pdf"
git -C "$dest" add -A
echo "export-public: staged tree $rev and socal-design.pdf in $dest"
