# Release checklist

The source version marker (Lake package, library version and citation metadata)
is currently 0.5.0. At the time of writing, the newest version tag is
[v0.4.2](https://github.com/Arthur742Ramos/ComputationalPathsLean/tree/v0.4.2),
using Lean 4.24.0. The current source uses Lean and Mathlib 4.37.1.
A source version marker or changelog heading alone is not evidence that a
release tag or archive exists.

Until a new 4.37.1 source revision has a verified downstream Git consumer receipt,
users who need the earlier 4.33 API can
pin the exact [tested development snapshot](https://github.com/Arthur742Ramos/ComputationalPathsLean/commit/7cde7280b5b54c54e4ca2e0a36ebac535258dc61)
listed in the README. The historical [Zenodo archive DOI 10.5281/zenodo.21779801](https://doi.org/10.5281/zenodo.21779801)
is specifically for version 0.4.2, not for the current source. It is kept out
of the current-version [citation metadata](../CITATION.cff) so automated
citations do not accidentally identify the earlier artifact. No release date
or DOI is assigned there until the corresponding new release exists.

## Source and proof gates

On a clean checkout of the candidate revision, with the toolchain and
dependencies from that checkout:

```bash
git rev-parse HEAD
lean --version
lake --version
lake exe cache get
lake build
lake build ComputationalPaths.Examples.GettingStarted
python3 scripts/check_invariants.py
python3 scripts/check_library_coverage.py
python3 scripts/check_docstrings.py
python3 scripts/check_docs.py
python3 scripts/generate_main_results.py --check
python3 scripts/test_main_results_index.py
lake env lean scripts/LibraryAxiomAudit.lean
lake env lean scripts/FullOmegaAudit.lean
lake env lean scripts/AssocHigherAudit.lean
scripts/check-palomar-associativity.sh
git diff --check
```

Use the repository's [theorem audit guide](../.agents/skills/lean-theorem-audit/SKILL.md)
for changed mathematical claims; it requires more than a green build. The
eight intentional holes in the challenge file are not library proof holes.
The Palomar readiness workflow separately exercises the pinned sandboxed
Comparator and six named kernels (Lean default, Lean paranoid, lean4lean,
NanoDa, con-leche, con-ron). Check the exact-head GitHub Actions jobs and the
JSON report for the candidate; an older successful run is not a release receipt
for new source. For a future toolchain upgrade, check the actual named kernel
outcomes rather than assuming `--paranoid` still selects the same checkers.
The [Lean 4.38 RC release notes](https://lean-lang.org/doc/reference/latest/releases/v4.38.0/)
record a temporary removal of lean4lean and NanoDa from that flag. Do not silently weaken the current replay gate. Keep axiom
collection fail-closed on unresolved declarations; do not switch to ignoring
missing proof dependencies to accommodate an upstream API change.

## Reproducible solver fixtures

The finite-torus preimage development provides deterministic positive,
negative, edge-case and benchmark fixtures.

```bash
python3 -m pip install -r scripts/requirements-torus-preimage.txt
scripts/check-torus-preimage.sh
```

See [the certificate guide](CERTIFIED_TORUS_PREIMAGES.md) for the solver's
semantics, fixture regeneration and proof boundary. Record the machine,
toolchain, revision, workload and cold or warm cache when reporting timing.
Passing the fixtures is not a performance claim.

## Documentation and packaging

Before publishing a version:

- Update the Lake version, library version, changelog and citation metadata
  together. Only assign the actual release date and any archive identifier
  when they correspond to the version being released.
- Check the main result index, Getting started examples, imported module
  paths, public dependencies and scope limitations against the candidate.
  [The generated source index](MAIN_RESULTS.md) is durable repository
  documentation, linked from the README. The separate [HTML API reference](API_DOCS.md)
  uses a compatible pinned generator. A successful core-preview receipt
  does not establish full-library coverage. For a release, require the
  full-library artifact and its source/dependency/archive checksum receipt
  for the exact candidate. Serve the extracted site over HTTP and inspect
  the landing page, search, and a non-core headline theorem's declaration
  and source link at that commit. The CI artifacts require GitHub access
  and expire after three days; neither a core nor full artifact is a
  durable public API site. The source index and the local serving instructions
  remain available after the artifact expires. Do not present an unbuilt
  or unpublished site as a verified public reference.
- Confirm the release notes clearly distinguish new mathematics, changes of
  interface, corrections, legacy interfaces and conditional results.
- Test a small downstream Lake project using the exact candidate commit and
  narrow public imports, including the raw, typed, dependent and genuine
  geometric examples represented in the guide. From a clean, already-built
  checkout on Linux or macOS, run:

  ```bash
  python3 scripts/check-consumer-smoke.py --mode local
  python3 scripts/check-consumer-smoke.py --mode git
  ```

  The local mode tests representative narrow imports and the full library
  entry point. The Git mode fetches the exact checkout revision from the
  public repository without credentials and builds a core-import smoke
  test. It requires that the commit already be available publicly. Both
  modes use the same pinned package checkouts, verify the toolchain and
  dependency locks, and clean up their own temporary consumer directories.
  CI runs the local mode on pull requests and the Git mode on actual pushes
  or explicit workflow dispatches. Verify the successful Git receipt for
  the final commit before publishing a release.
- Confirm the candidate checkout is clean and the tag will identify exactly
  the reviewed and tested commit. Do not move an existing version tag.
- After authorized publication, verify the public tag, any archive checksum,
  citation link and downstream install. The README should then recommend
  the actual new version tag.

Preserve the historical changelog and errata. A versioned release does not
remove the distinction between raw paths, presented paths, typed calculi,
continuous paths and conditional models.
