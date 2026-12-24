# ComputationalPaths — Axiom & Typeclass Inventory

> Last corrected 2026-12-24, against the source tree.

---

## §1  Lean `axiom` declarations — **none**

The project is **axiom-free**: there are **zero** custom `axiom` declarations in
the source tree.  You can verify this at any time:

```bash
python3 scripts/check_invariants.py
```

It reports any `sorry`, `admit` or custom `axiom` under `ComputationalPaths/`.
A plain `grep "^axiom "` also matches a few docstring lines that happen to start
with that word.

An earlier revision of this document listed 30 `axiom` declarations (HoTT higher
inductive-type constructors, univalence, propositional/n-truncation, and SKI
combinator equations).  **Those axioms and the files that declared them have been
removed** (`Path/Algebra/HigherInductiveDeep.lean`, `Path/HoTT/UnivalenceDeep.lean`,
`Path/HoTT/UnivalencePaths.lean`, `Path/Homotopy/HigherInductiveTypes.lean`,
`Path/Homotopy/TruncationTheory.lean`, `Path/Homotopy/UnivalenceApplications.lean`,
`Path/Rewriting/CombinatorReductionDeep.lean`).  Removing them is a rigor
improvement: the library now stands on Lean's kernel axioms alone.

### Kernel-axiom footprint

Definitions and theorems depend only on the standard Lean/Mathlib kernel axioms:

| Axiom | When it appears |
|-------|-----------------|
| `propext` | Propositional extensionality — used pervasively (e.g. via `Eq`/`Quot`). |
| `Quot.sound` | Quotient soundness — `RwEq`/`Quot`-based constructions. |
| `Classical.choice` | Only where classical/noncomputable Mathlib machinery is invoked. A **choice-free core** exists and is verified: e.g. `ContractibilityIrrelevance` and `compPathOmegaGroupoidIrrel` depend on `propext`/`Quot.sound` only. |

Many core results are fully choice-free.  Check any declaration with:

```lean
#print axioms <declarationName>
```

---

## §2  Instantiated typeclasses (proved) ✅

These classes have concrete, `sorry`-free instances.

| Class | Instance | File | Technique |
|-------|----------|------|-----------|
| `HasTerminationProp` | `instHasTerminationProp` | `Path/Rewrite/ConfluenceProof.lean:590` | Polynomial weight function on `Expr` |
| `HasConfluencePropExpr` | `instHasConfluencePropExpr` | `Path/Rewrite/ConfluenceProof.lean:637` | Free group interpretation (`toRW`) of groupoid TRS |
| `HasCirclePiOneEncode` | `instHasCirclePiOneEncode` | `Path/CompPath/CircleStep.lean:42` | Winding number (`windingNumber`) |
| `HasTorusPiOneEncode` | `instHasTorusPiOneEncode_ofCircle` | `Path/CompPath/TorusStep.lean:97` | Delegates to circle via projection |
| `HasGlueNaturalLoopRwEq` | `instHasGlueNaturalLoopRwEq_Wedge` | `Path/CompPath/PushoutCompPath.lean:458` | Wedge specialisation (`C = PUnit'`) |
| `HasWedgeProvenanceEncode` | `instHasWedgeProvenanceEncode_FigureEight` | `Path/CompPath/FigureEight.lean:135` | Provenance tagging for figure-eight |
| `HasDifferentialSquaredZero` | `(trivialPage r)` | `Path/Homotopy/AdamsSpectralSequence.lean` | Trivial spectral sequence page |
| `HasVcompAssoc` | every `StrictTwoCategory`, and `instHasVcompAssoc_EqTwoCat` | `Path/Category/TwoCategories.lean`, `TwoCategoryInstances.lean` | The law is a field of `StrictTwoCategory` |
| `HasHcompFunctorial` | every `StrictTwoCategory`, and `instHasHcompFunctorial_EqTwoCat` | `Path/Category/TwoCategories.lean`, `TwoCategoryInstances.lean` | The law is a field of `StrictTwoCategory` |
| `HasInterchange` | every `StrictTwoCategory`, and `instHasInterchange_EqTwoCat` | `Path/Category/TwoCategories.lean`, `TwoCategoryInstances.lean` | The law is a field of `StrictTwoCategory` |

> Honesty note: `HasCirclePiOneEncode`/`HasTorusPiOneEncode` establish that
> explicitly **synthetic winding-expression quotients** are `≃ ℤ` (resp.
> `ℤ×ℤ`).  They do not compute the framework's genuine `PathRwQuot`
> fundamental groups.  For the current one-constructor `Circle` and product
> `Torus`, `MetadataRepair.lean` proves the genuine loop quotients contractible,
> the synthetic quotients noncontractible, and the corresponding `SimpleEquiv`
> bridges impossible.

---

## §3  Impossible typeclasses ⛔ (formally proved unsatisfiable)

These classes have **formal impossibility proofs** showing no instance can
exist.  They are retained for documentation but marked `-- DEPRECATED`.  Any
theorem that assumes one of them is vacuous.

The proofs are in `Path/CompPath/PushoutSVKInstances.lean`, namespace
`PushoutSVKInstances.AmalgamationOnlyObstruction`, and hold for all pointed
types (for the pushout classes, all spans and basepoints).

| Class | Obstruction | Theorem |
|-------|-------------|---------|
| `HasWedgeSVKEncodeDecode` | `nil` and `consLeft 0 nil` both decode to the identity loop but are different words, so no `encodeQuot` can round-trip both. | `hasWedgeSVKEncodeDecode_impossible` |
| `HasWedgeSVKEncodeData` | Contains the `encode_decode` field of `HasWedgeSVKEncodeDecode`. | `hasWedgeSVKEncodeData_impossible` |
| `HasWedgeSVKDecodeBijective` | The same two words show that `wedgeFreeProductDecode` is not injective. | `hasWedgeSVKDecodeBijective_impossible` |
| `HasPushoutSVKEncodeDecode` | `AmalgEquiv` preserves word length while `pushoutDecode` maps words of different lengths to the same π₁ element. | `hasPushoutSVKEncodeDecode_impossible` |
| `HasPushoutSVKDecodeAmalgBijective` | Same word-length obstruction as `HasPushoutSVKEncodeDecode`. | `hasPushoutSVKDecodeAmalgBijective_impossible` |

Declarations that are vacuous for this reason include `seifertVanKampenEquiv`,
`circlePushoutPiOneEquiv`, `gluedToriPiOneEquiv` (through
`HasPushoutSVKEncodeDecode`), and `wedgePiOneEquivFreeProduct`,
`figureEightPiOneEquiv`, `figureEightPiOneEquivFreeGroup` (through
`HasWedgeSVKDecodeBijective`).

The formerly “open” circle bridge
`SimpleEquiv (π₁(Circle, circleBase)) circlePiOne` is also impossible under the
current definitions; see
`MetadataRepair.no_circle_genuine_synthetic_bridge`.  The analogous torus
bridge is ruled out by `no_torus_genuine_synthetic_bridge`.  These are
no-bridge theorems rather than missing encode/decode instances.

**Replacement**: use the presented theorems in
`Path/CompPath/PresentedSeifertVanKampen.lean`, which need no such class:
`presentedSeifertVanKampenEquiv` and `figureEightPresentedPiOneEquiv`.

---

## §4  Path-level confluence classes: hold only by collapse 🟡

An earlier revision said these classes cannot be instantiated for `Path`
values.  They can.  `Rw` relates every two parallel raw paths
(`QuotientPathInduction.rw_any`), so each has a proof for every universe.  None
is registered as an instance.  Because the proofs use only that fact, the
classes say nothing about the rewrite rules.

| Class | Theorem or definition | File | For the rules themselves |
|-------|-----------------------|------|--------------------------|
| `HasJoinOfRw` | `hasJoinOfRw` | `Path/Rewrite/Confluence.lean` | `GroupoidConfluence.confluence` on `Expr` |
| `HasLocalConfluenceProp` | `hasLocalConfluenceProp` | `Path/Rewrite/ConfluenceConstructive.lean` | `GroupoidConfluence.confluence` on `Expr` |
| `HasConfluenceProp` | `hasConfluenceProp` | `Path/Rewrite/ConfluenceProof.lean` | `HasConfluencePropExpr` |

---

## §5  SVK interfaces that hold only by collapse 🟡

An earlier revision listed these classes as open problems that need a universal
cover.  They are not open.  `RwEq` relates all parallel paths, so every genuine
loop quotient has one element, and the constant encoder at the empty word
satisfies each class.  The proofs are in `Path/CompPath/PushoutSVKInstances.lean`,
namespace `PushoutSVKInstances.CollapsedFullTarget`.  They are not registered as
instances.

| Class | Theorem or definition |
|-------|-----------------------|
| `HasWedgeSVKEncodeQuot` | `hasWedgeSVKEncodeQuot_collapsed` |
| `HasWedgeSVKDecodeEncode` | `hasWedgeSVKDecodeEncode_collapsed` |
| `HasPushoutSVKEncodeQuot` | `hasPushoutSVKEncodeQuot_collapsed` |
| `HasPushoutSVKDecodeEncode` | `hasPushoutSVKDecodeEncode_collapsed` |
| `HasPushoutSVKEncodeDecodeFull` | `hasPushoutSVKEncodeDecodeFull_collapsed` |
| `HasPushoutSVKDecodeFullAmalgBijective` | `hasPushoutSVKDecodeFullAmalgBijective_collapsed` |

The resulting equivalence, `seifertVanKampenFullEquiv_collapsed`, is between two
one-element types.  It says nothing about classical fundamental groups; for
those, see the presented theorems named in §3.

---

## §6  Structural 2-category classes

| Class | Status | Notes |
|-------|--------|-------|
| `HasDifferentialSquaredZero` | ✅ | Instances for the trivial page, for `alternatingPage` and for `eightTower` in `AdamsSpectralSequence.lean`. `identityPage` is proved to have none. |
| `HasVcompAssoc` | ✅ | Instantiated on `EqTwoCat` (see §2). |
| `HasHcompFunctorial` | ✅ | Instantiated on `EqTwoCat` (see §2). |
| `HasInterchange` | ✅ | Instantiated on `EqTwoCat` (see §2). |

---

## Summary

| Category | Count |
|----------|-------|
| custom `axiom` declarations | **0** (axiom-free) |
| Instantiated typeclasses ✅ | **10** |
| Impossible typeclasses ⛔ | **5** |
| Path-level confluence classes that hold only by collapse 🟡 | **3** |
| SVK interfaces that hold only by collapse 🟡 | **6** |
| Structural (mixed) | **1** (`HasDifferentialSquaredZero`) |
