#!/usr/bin/env bash
set -euo pipefail
# Lean v4.37.1 bundles Comparator, the exporter and independent checkers.
# Historical standalone-tool pins remain in the preceding 4.33.0 source.
repository_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$repository_root"
project_toolchain=$(tr -d '[:space:]' < lean-toolchain)
[[ "$project_toolchain" == leanprover/lean4:v4.37.1 ]]
# Lake can otherwise resolve Lean from an ambient override even when its own
# executable is in the pinned distribution. Use Elan's exact toolchain and
# the co-located Lake/exporter/checkers, not externally redirected binaries.
unset LAKE_OVERRIDE_LEAN LEAN LEAN_SYSROOT LAKE_HOME LAKE LEAN_PATH LEAN_SRC_PATH \
  LAKE_CHECK_EXPORT COMPARATOR_LEAN4EXPORT COMPARATOR_NANODA COMPARATOR_LANDRUN \
  LD_PRELOAD LD_LIBRARY_PATH
prefix=$(elan run "$project_toolchain" lean --print-prefix)
export PATH="$prefix/bin:/usr/bin:/bin:/usr/local/bin"
version=$("$prefix/bin/lean" --version)
echo "$version"
[[ "$version" == *"version 4.37.1"* && "$version" == *"6be762c4573d467cf3159beda61a8e74cc269a36"* ]]
for name in lake leanexport leanchecker leanchecker-paranoid lean4lean nanoda_bin con-leche con-ron; do
  test -x "$prefix/bin/$name"
done
# No unsandboxed fallback. This release's verifier uses patched Bubblewrap.
# Do not let an ambient COMPARATOR_BWRAP override Lake's sandbox executable.
# On the hosted runner use exactly the binary installed from the pinned release.
COMPARATOR_BWRAP=$(python3 scripts/check-comparator-report.py sandbox-path)
export COMPARATOR_BWRAP
[[ "$("$COMPARATOR_BWRAP" --version)" == "bubblewrap 0.12.0" ]]
"$COMPARATOR_BWRAP" --unshare-user --unshare-pid --ro-bind / / true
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
