# Optional generated API documentation

The library's default Lake project does not require a documentation generator.
The nested project in [docbuild](../docbuild/lakefile.toml) pins
[doc-gen4 v4.33.0](https://github.com/leanprover/doc-gen4/tree/aceca4eeb5a79092eabefaa75fcb72b701d02205)
to an immutable commit, matching Lean 4.33.0. Its independent lock uses the
same package directory and exact Mathlib and transitive dependency revisions
as the parent project; the shared CLI package has the same revision in both
upstream manifests. It does not replace the library's manifest.

## Core preview

From the root of a clean checkout:

```bash
python3 scripts/check-api-docs-lock.py --self-test
cd docbuild
lake build @computational_paths/+ComputationalPaths.Basic:docs
cd ..
python3 scripts/check-api-docs-lock.py --materialized --site core
git diff --exit-code -- lean-toolchain lakefile.lean lake-manifest.json docbuild/lakefile.toml docbuild/lake-manifest.json
```

The check tests lock parity before building. After building, it compares the
actual Git checkouts to every pinned package, verifies the generated index and
all local modules reached by the core entry point, and checks that the Basic
source links use the exact source revision. The source manifest must remain
unchanged.

Serve the resulting static files over HTTP, rather than opening HTML files
directly (the search feature uses browser fetch requests):

```bash
cd docbuild/.lake/build/doc
python3 -m http.server 8000 --bind 127.0.0.1
```

Then visit `http://127.0.0.1:8000` in your local browser.

## Full library

The full target is larger: doc-gen4 generates the imported modules'
documentation as well. Allow additional disk space and build time.

```bash
scripts/fetch-mathlib-cache.sh
cd docbuild
lake build @computational_paths/ComputationalPaths:docs
cd ..
python3 scripts/check-api-docs-lock.py --materialized --site library
```

The full-site check requires a nonempty generated page for every source
module in the default library, including its root.

## CI and publication

The [API documentation workflow](../.github/workflows/api-docs.yml) runs
the core preview when its configuration changes. Its manual full-library
option is explicitly opt-in. A successful run archives the generated site
with a source revision, dependency-lock hashes and archive checksum.
There is no Pages deployment, and generated files are never committed.
A source version is not a claim that the full docs have been generated;
use the corresponding successful workflow receipt to identify the verified
scope.

When updating Lean or Mathlib, check the compatible generator's own
manifest and reconcile the nested lock with the parent lock. The current
generator is pinned to v4.33.0 and the lock check intentionally fails on
version drift, a mismatched shared package or an altered parent path.
Do not run an unbounded dependency upgrade as part of a documentation
build. The documentation-only dependencies should remain outside the
normal library package.
