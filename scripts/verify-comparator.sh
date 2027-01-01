#!/usr/bin/env bash
set -euo pipefail
# Lean v4.37.1 bundles Comparator, the exporter and independent checkers.
# Historical standalone-tool pins remain in the preceding 4.33.0 source.
repository_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$repository_root"
project_toolchain=$(tr -d '[:space:]' < lean-toolchain)
[[ "$project_toolchain" == leanprover/lean4:v4.37.1 ]]
prefix=$(lean --print-prefix)
export PATH="$prefix/bin:$PATH"
version=$("$prefix/bin/lean" --version)
echo "$version"
[[ "$version" == *"version 4.37.1"* && "$version" == *"6be762c"* ]]
for name in lake leanexport leanchecker leanchecker-paranoid lean4lean nanoda_bin con-leche con-ron; do
  test -x "$prefix/bin/$name"
done
# No unsandboxed fallback. This release's verifier uses patched Bubblewrap.
[[ "$(bwrap --version)" == "bubblewrap 0.12.0" ]]
bwrap --unshare-user --unshare-pid --ro-bind / / true
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
report=${COMPARATOR_REPORT_PATH:-"$work/report.json"}
python3 scripts/check-comparator-report.py prepare comparator.json "$work/config.json"
scripts/fetch-mathlib-cache.sh
if ! "$prefix/bin/lake" comparator --config "$work/config.json" --paranoid --json > "$report"; then
  cat "$report" >&2
  exit 1
fi
python3 scripts/check-comparator-report.py verify comparator.json "$report"
sha256sum comparator.json "$report"
