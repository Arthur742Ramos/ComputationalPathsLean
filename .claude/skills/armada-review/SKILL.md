---
name: armada-review
description: Launch or review an armada (a copex fleet batch of generated Lean files), checking ComputationalPaths invariants, duplicate modules, shallow Path usage, and scaffold-heavy theorem stubs.
---

# Armada Review

Use this skill when reviewing generated batches, fleet output, or "armada"
modules before merging or during a cleanup pass.

## Launching

An armada is a batch of 5 Lean files on one mathematical topic:

```bash
copex fleet "prompt with {topic}" -m gpt-5.3-codex -r xhigh
```

Ask for these in the prompt:

- the invariants in `AGENTS.md`
- imports from `ComputationalPaths.Path.Basic` and `ComputationalPaths.Path.Rewrite.RwEq`
- files in the matching subdirectory, imported from that area's hub
- at least 150 lines of substantive content per file

## Review Priorities

1. Build the touched modules first.
2. Check project invariants:
   - no `sorry`
   - no custom `axiom`
   - genuine `Path` usage
   - at least one result that would be false for wrong data
   - domain-specific `Step` types where appropriate
3. Find shallow scaffolds:
   - `True` fields with no certificate counterpart
   - `trivial` as the main proof payload
   - theorem stubs proving only `x = x`
   - unused imported theory
4. Check for duplicates or near-duplicates before adding new modules.
5. Run `python3 scripts/check_library_coverage.py`. A module no root imports is
   never built, so its errors stay hidden.

## Fix First, Nuke Last

Do not delete broken or shallow files as the first response. Prefer:

1. repair imports and build failures
2. add meaningful certificates or theorem statements
3. consolidate duplicates only when a better module already exists
4. delete only with clear evidence and user approval

## Suggested Commands

```bash
lake build ComputationalPaths.Path.Some.Module
rg "\bsorry\b|^axiom |: True|:= trivial|:= rfl" ComputationalPaths
git diff --check
```

The `rfl` alternative is intentionally broad: use it to find candidates, then
inspect the theorem statement to distinguish legitimate definitional proofs from
reflexive-only stubs.

## PR Guidance

Keep armada review PRs focused:

- one theme or directory at a time
- list modules touched
- report targeted builds
- explicitly name deferred files
