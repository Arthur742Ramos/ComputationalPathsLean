# Contributing

[`AGENTS.md`](AGENTS.md) holds the full rules. In short:

- No `sorry`, `admit` or custom `axiom`. If a result needs an assumption, make it
  a hypothesis. The `sorry`s in `Challenge.lean` are deliberate.
- State equalities with `Path`, and give each file at least one result that would
  be false for wrong data. An `RwEq` between two paths with the same endpoints
  does not count.
- If a proof breaks, do not weaken the statement. Leave it and report it.
- Open each file with the copyright header (copy it from any file of the library),
  then the imports, then a `/-! # Title ... -/` description that says what the
  file proves and what it doesn't.
- Give every public definition a docstring that says what it is in a sentence or two.
- Import a new file from the index of its folder.

Before opening a pull request:

```bash
lake exe cache get
lake build
python3 scripts/check_invariants.py
python3 scripts/check_library_coverage.py
python3 scripts/check_docstrings.py
python3 scripts/check_docs.py
git diff --check
```

## Citing

See [`CITATION.cff`](CITATION.cff).
