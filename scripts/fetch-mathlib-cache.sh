#!/usr/bin/env bash
# Download the prebuilt Mathlib files that this repository imports, directly or
# indirectly, instead of all of Mathlib as a plain `lake exe cache get` does.
set -euo pipefail

repository_root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$repository_root"

mapfile -t modules < <(
  git ls-files '*.lean' | xargs grep -hoE '^import Mathlib(\.[^[:space:]]+)?' \
    | cut -d' ' -f2 | sort -u
)
if [[ ${#modules[@]} -eq 0 ]]; then
  echo "No Mathlib imports found" >&2
  exit 1
fi
echo "Fetching Mathlib for ${#modules[@]} imported modules"
lake exe cache get "${modules[@]}"
