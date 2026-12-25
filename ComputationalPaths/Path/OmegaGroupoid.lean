/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.OmegaGroupoid.Derivation
import ComputationalPaths.Path.OmegaGroupoid.DerivationNormalForm
import ComputationalPaths.Path.OmegaGroupoid.DerivationIrreducible
import ComputationalPaths.Path.OmegaGroupoid.DerivationLoop
import ComputationalPaths.Path.OmegaGroupoid.DerivationContractibility
import ComputationalPaths.Path.OmegaGroupoid.HigherDerivation
import ComputationalPaths.Path.OmegaGroupoid.DerivationTower

/-!
# The derivation tower on computational paths, up to dimension five

This module builds the cells of a weak ω-groupoid of computational paths in the
first five dimensions, with their coherence cells, in the spirit of Lumsdaine (2010)
and van den Berg-Garner (2011).

## The tower

Each level is indexed by the previous one:
- Level 0: Points (elements of A)
- Level 1: Paths between points
- Level 2: 2-cells between paths (Derivation₂)
- Level 3: 3-cells between 2-cells (Derivation₃)
- Level 4: 4-cells between 3-cells (Derivation₄)
- Level 5: 5-cells between 4-cells (DerivationHigh)

**It stops at dimension five.**  `DerivationHigh n` carries a number `n`, but for
every `n` it joins two 4-cells, and the number is not used: `DerivationHigh.relabel`
changes it freely.  So `CellType A 6` is another copy of the 5-cells, not a type of
cells between 5-cells.

The tower in all dimensions, where each cell joins two cells of the dimension below,
is `OmegaFoundations.NativeTower` in `OmegaGroupoid/NativeGlobularTower.lean`.  The
weak ω-groupoid itself, an algebra for a normalized contractible globular operad in
which every positive cell is weakly invertible, is
`OmegaFoundations.NativeWeakOmega.fullWeakOmegaGroupoid` in
`OmegaGroupoid/NativeWeakOmegaGroupoid.lean`.
`OmegaGroupoid/TowerComparison.lean` maps the cells of this module to that tower.

## Contractibility (Batanin-style)

The KEY property for weak ω-groupoids is **contractibility at dimension k**:
> For any two parallel (k-1)-cells c₁, c₂ (same source and target),
> there exists a k-cell FROM c₁ TO c₂.

**Important terminology note**: This is the *Batanin-style* contractibility condition
for higher coherence structures, meaning that higher hom-spaces are contractible.
This is **not** the same as global homotopy contractibility (being equivalent to
a point). Rather, it says that at sufficiently high dimensions, all parallel cells
are connected.

**Every level from 2 to 5, where the tower ends, is contractible here.**
- Level 2: `contractibility₂` gives a derivation between any two parallel paths,
  because the primitive rules make `RwEq` total (`TraceCollapse.lean`).  This is
  a theorem about the rules, not a design choice.  It is why the genuine loop
  quotient `PathRwQuot A a a` has one element for every carrier.
- Levels 3 to 5: contractibility comes from constructors, as listed below.

Nontrivial fundamental groups belong to presented paths, where only the listed
relators and the groupoid laws relate loops.  See `CirclePresented.lean`.

## Where contractibility comes from

1. **Level 2**: `contractibility₂`, from `QuotientPathInduction.rweqAny`.
2. **Level 3**: `contractibility₃`.  A normalizer handles many cases by
   structural 3-cells, and the rest end in the constructor
   `MetaStep₃.rweq_transport` (through `strict_transport₃`).  That constructor
   connects any two parallel derivations whose induced equalities agree, and by
   proof irrelevance they always agree.
3. **Level 4**: `contractibility₄` is one use of the constructor
   `MetaStep₄.diamond_filler`, which connects any two parallel 3-cells.
4. **Level 5**: `contractibilityHigh` is one use of
   `MetaStepHigh.diamond_filler`.

So contractibility at levels 3 to 5 is built into the definition of the
cells; it is not derived from the groupoid laws alone.

## References

- Lumsdaine, "Weak ω-categories from intensional type theory" (2010)
- van den Berg & Garner, "Types are weak ω-groupoids" (2011)
- de Queiroz et al., "Propositional equality, identity types, and computational paths"

## Parts

- `Derivation`: derivations between paths
- `DerivationNormalForm`: normal forms of derivations
- `DerivationIrreducible`: irreducible derivations
- `DerivationLoop`: contracting loops of steps
- `DerivationContractibility`: contractibility in dimension three
- `HigherDerivation`: cells of dimension four and five
- `DerivationTower`: the derivation tower and its laws
-/
