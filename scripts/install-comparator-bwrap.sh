#!/usr/bin/env bash
# Adapted from PalomarRegistry/PalomarSubmission at e6254aed82dfc3bace3b4a7109c2c29a1cca56e8.
# MIT License
#
# Copyright (c) 2026 Kim Morrison
#
# Permission is hereby granted, free of charge, to any person obtaining a copy
# of this software and associated documentation files (the "Software"), to deal
# in the Software without restriction, including without limitation the rights
# to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
# copies of the Software, and to permit persons to whom the Software is
# furnished to do so, subject to the following conditions:
#
# The above copyright notice and this permission notice shall be included in all
# copies or substantial portions of the Software.
#
# THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
# IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
# FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
# AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
# LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
# OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
# SOFTWARE.
# Build bubblewrap from the pinned upstream release tarball, in the trusted phase, and
# print the path of the resulting binary. Palomar binds into candidate-written trees on
# every phase after the first, which is the pattern GHSA-pxhw-h44j-8pfx (fixed in 0.12.0)
# concerns, so the distribution's older package is not used.
#
# On kernels where unprivileged user namespaces are AppArmor-restricted (Ubuntu 24.04:
# kernel.apparmor_restrict_unprivileged_userns=1) a profile naming this binary is loaded;
# it grants nothing but the `userns` permission, and only to this path. Where that
# profile is already in force the binary can create a user namespace and nothing
# is loaded.
set -euo pipefail

BWRAP_VERSION="0.12.0"
BWRAP_SHA256="9760d007363e3abba7c747489910f9f82d9fca53ba3bd3282e396fa3c97a3314"
PREFIX="${1:?usage: install_bwrap.sh <install-dir>}"
case "$PREFIX" in
  /*) ;;
  *) echo "install_bwrap: the install directory must be an absolute path" >&2; exit 2 ;;
esac
if [[ "$PREFIX" =~ [[:space:]] ]]; then
  # The path is written into an AppArmor profile attachment, where a space
  # would need quoting that the profile syntax and this script do not share.
  echo "install_bwrap: the install directory must not contain whitespace" >&2
  exit 2
fi

mkdir -p "$PREFIX"
PREFIX="$(cd "$PREFIX" && pwd -P)"
if [[ ! "$PREFIX" =~ ^[A-Za-z0-9_./-]+$ ]]; then
  echo "install_bwrap: canonical path contains unsupported profile syntax" >&2
  exit 2
fi
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
curl --fail --location --silent --show-error --proto '=https' --tlsv1.2 \
  --output "$work/bubblewrap.tar.xz" \
  "https://github.com/containers/bubblewrap/releases/download/v${BWRAP_VERSION}/bubblewrap-${BWRAP_VERSION}.tar.xz"
echo "${BWRAP_SHA256}  $work/bubblewrap.tar.xz" | sha256sum --check --quiet
tar -xJf "$work/bubblewrap.tar.xz" -C "$work"
(
  cd "$work/bubblewrap-${BWRAP_VERSION}"
  meson setup build -Dselinux=disabled -Dman=disabled -Dbash_completion=disabled \
    -Dzsh_completion=disabled -Dtests=false >/dev/null
  ninja -C build >/dev/null
)
install -m 0755 "$work/bubblewrap-${BWRAP_VERSION}/build/bwrap" "$PREFIX/bwrap"

# A host whose administrator already loaded that profile for this exact path
# (ops/baif-runner, where the job user has no sudo) passes this probe as is.
userns_works() {
  "$PREFIX/bwrap" --unshare-user --unshare-pid --ro-bind / / true >/dev/null 2>&1
}
if [ "$(sysctl -n kernel.apparmor_restrict_unprivileged_userns 2>/dev/null || echo 0)" = 1 ] \
    && ! userns_works; then
  if [[ "${GITHUB_ACTIONS:-}" != true || "${RUNNER_ENVIRONMENT:-}" != github-hosted ||
        "$PREFIX" != "${RUNNER_TEMP:-}/cpaths-bwrap" ]]; then
    echo "Refusing to change host AppArmor outside a disposable GitHub Actions runner" >&2
    exit 1
  fi
  if ! command -v apparmor_parser >/dev/null; then
    echo "install_bwrap: user namespaces are AppArmor-restricted and apparmor_parser is missing" >&2
    exit 1
  fi
  profile="/etc/apparmor.d/cpaths-bwrap"
  printf '%s\n' 'abi <abi/4.0>,' 'include <tunables/global>' \
    "profile cpaths-bwrap $PREFIX/bwrap flags=(unconfined) {" '  userns,' '}' \
    | sudo tee "$profile" >/dev/null
  sudo apparmor_parser -r "$profile"
fi
userns_works || { echo "Bubblewrap namespace probe failed" >&2; exit 1; }
"$PREFIX/bwrap" --version >&2
echo "$PREFIX/bwrap"
