import ComputationalPaths.Path.OmegaGroupoid
import ComputationalPaths.Path.OmegaGroupoid.HigherCellPaths
import ComputationalPaths.Path.Rewrite.RwEq
import Batteries.Tactic.Alias

/-!
# Parallel cells of the derivation tower are connected

This module collects the contractibility results of `OmegaGroupoid.lean` into one
record, `StabilizationData`, and packages them with `WeakOmegaGroupoid`.

## The tower

| Level | Cells | Type | Are parallel cells joined by a cell one level up? |
|-------|-------|------|-------------|
| 0 | Terms | `A` | only when they are equal in Lean |
| 1 | Paths | `Path a b` | yes: `contractibility₂` |
| 2 | 2-cells | `Derivation₂ p q` | yes: `contractibility₃` |
| 3 | 3-cells | `Derivation₃ d₁ d₂` | yes: `contractibility₄` |
| 4 | 4-cells | `Derivation₄ m₁ m₂` | yes: `contractibilityHigh` |
| 5 | 5-cells | `DerivationHigh n c₁ c₂`, for any label `n` | no level 6 is defined |

## What this says, and what it doesn't

- Contractibility starts at level 2, not at level 4: any two parallel paths are joined
  by a derivation, because `RwEq` is total (`QuotientPathInduction.rweqAny`).  Up to
  higher cells there is at most one path between two points, so the tower has no more
  homotopy than the set `A`.  So `parallel_threeCells_connected` says less than what
  holds; see `contractible_from_level_two`.
- As syntax the cells are not unique.  For example `Path.refl a` and
  `Path.stepChain rfl` are different paths, and the two routes of the pentagon are
  different derivations.
- The tower ends at level 5.  The number `n` in `DerivationHigh n` is an unused label
  (`DerivationHigh.relabel_relabel`), so nothing here concerns level 6 or above.
- From level 3 up the connecting cells come from constructors of the tower
  (`rweq_transport` and `diamond_filler`), as `OmegaGroupoid.lean` explains.

The result in all dimensions is
`OmegaFoundations.NativeWeakOmega.fullWeakOmegaGroupoid` in
`NativeWeakOmegaGroupoid.lean`.
-/

namespace ComputationalPaths.Path.OmegaGroupoid

open ComputationalPaths.Path

universe u

variable {A : Type u}

/-! ## §1 Contractibility at Each Level

We recall the contractibility results that are proved in `OmegaGroupoid.lean`.  Each
joins two parallel cells by a cell one level up.
-/

section ContractibilityRecap

/-- At level 2, any two parallel paths are connected by a `Derivation₂`.  This is where
    contractibility starts. -/
noncomputable def stabilize₂ {a b : A} (p q : Path a b) : Derivation₂ p q :=
  contractibility₂ p q

/-- At level 3, any two parallel `Derivation₂` witnesses are connected by a `Derivation₃`.
    Level 2 is contractible already, by `stabilize₂`. -/
noncomputable def stabilize₃ {a b : A} {p q : Path a b}
    (d₁ d₂ : Derivation₂ p q) : Derivation₃ d₁ d₂ :=
  contractibility₃ d₁ d₂

/-- At level 4, any two parallel `Derivation₃` witnesses are connected by a `Derivation₄`. -/
noncomputable def stabilize₄ {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (m₁ m₂ : Derivation₃ d₁ d₂) : Derivation₄ m₁ m₂ :=
  contractibility₄ m₁ m₂

/-- At level 5, any two parallel `Derivation₄` witnesses are connected by a
    `DerivationHigh n`, for every value of the unused label `n`. -/
noncomputable def stabilize_high {a b : A} {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} {m₁ m₂ : Derivation₃ d₁ d₂}
    (n : Nat) (c₁ c₂ : Derivation₄ m₁ m₂) : DerivationHigh n c₁ c₂ :=
  contractibilityHigh n c₁ c₂

end ContractibilityRecap

/-! ## §2 The record of connecting cells -/

/-- Connecting cells at levels 3, 4 and 5 of the derivation tower:
1. any two parallel 2-cells are joined by a 3-cell;
2. any two parallel 3-cells are joined by a 4-cell;
3. any two parallel 4-cells are joined by a 5-cell, once for each label `n`.

The third field covers level 5 only.  The record has no operad and nothing above
level 5, so it is not the contractibility of Batanin and Leinster, which is a condition
on a globular operad in every dimension.  That notion is
`OmegaFoundations.NormalizedContractibleOperad`. -/
structure StabilizationData (A : Type u) where
  /-- Level 3: any two parallel 2-cells are connected -/
  contract₃ :
    ∀ {a b : A} {p q : Path a b} (d₁ d₂ : Derivation₂ p q),
      Derivation₃ d₁ d₂
  /-- Level 4: any two parallel 3-cells are connected -/
  contract₄ :
    ∀ {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      (m₁ m₂ : Derivation₃ d₁ d₂),
      Derivation₄ m₁ m₂
  /-- Level 5: any two parallel 4-cells are connected, for every label `n` -/
  contract_high :
    ∀ {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂} (n : Nat)
      (c₁ c₂ : Derivation₄ m₁ m₂),
      DerivationHigh n c₁ c₂

/-- The connecting cells of the derivation tower on `A`, at levels 3, 4 and 5:
- `contractibility₃`: a loop contraction that can end in the constructor
  `MetaStep₃.rweq_transport`;
- `contractibility₄`: the constructor `MetaStep₄.diamond_filler`;
- `contractibilityHigh`: the constructor `MetaStepHigh.diamond_filler`.

Parallel paths are connected too, at level 2; see `contractible_from_level_two`. -/
noncomputable def stabilization_theorem (A : Type u) : StabilizationData A where
  contract₃ := contractibility₃
  contract₄ := contractibility₄
  contract_high := fun n c₁ c₂ => contractibilityHigh n c₁ c₂

/-! ## §3 Consequences of Stabilization -/

/-- Loop contraction at level 3: any self-derivation contracts to refl. -/
noncomputable def loop_stabilize₃ {a b : A} {p : Path a b}
    (d : Derivation₂ p p) : Derivation₃ d (.refl p) :=
  (stabilization_theorem A).contract₃ d (.refl p)

/-- Loop contraction at level 4: any self-3-cell contracts to refl. -/
noncomputable def loop_stabilize₄ {a b : A} {p q : Path a b}
    {d : Derivation₂ p q} (m : Derivation₃ d d) : Derivation₄ m (.refl d) :=
  (stabilization_theorem A).contract₄ m (.refl d)

/-- The stabilization data agrees with `levelThreeFourFillers` at levels 3 and 4. -/
noncomputable def stabilization_eq_levelThreeFourFillers (A : Type u) :
    let s := stabilization_theorem A
    let bl := ComputationalPaths.Path.OmegaGroupoidCompPaths.levelThreeFourFillers A
    (∀ {a b : A} {p q : Path (A := A) a b} (d₁ d₂ : Derivation₂ p q),
      s.contract₃ d₁ d₂ = bl.contract₃ d₁ d₂) ∧
    (∀ {a b : A} {p q : Path (A := A) a b} {d₁ d₂ : Derivation₂ p q}
      (m₁ m₂ : Derivation₃ d₁ d₂),
      s.contract₄ m₁ m₂ = bl.contract₄ m₁ m₂) := by
  constructor
  · intro a b p q d₁ d₂; rfl
  · intro a b p q d₁ d₂ m₁ m₂; rfl

/-! ## §4 The packaged record -/

/-- A `WeakOmegaGroupoid` record, a family of types, and `StabilizationData`.

The record does not define a weak ω-groupoid.  Its `cells` may be any family of types,
since no other field mentions them (`StabilizedOmegaGroupoid.withConstantCells`), and
its connecting cells stop at level 5.  `HasTowerCells` ties the types to the
derivation tower.  The notion in all dimensions is `OmegaFoundations.GlobularWeakCategory`,
with the instance `OmegaFoundations.NativeWeakOmega.category`. -/
structure StabilizedOmegaGroupoid (A : Type u) where
  /-- The record from OmegaGroupoid.lean -/
  weak_omega : WeakOmegaGroupoid A
  /-- A family of types; not tied to the other fields -/
  cells : (n : Nat) → Type (u + 2)
  /-- Connecting cells of the derivation tower at levels 3, 4 and 5 -/
  stabilization : StabilizationData A

/-- The record `StabilizedOmegaGroupoid` for computational paths, with the cells of the
derivation tower. -/
noncomputable def compPathStabilizedOmegaGroupoid (A : Type u) :
    StabilizedOmegaGroupoid A where
  weak_omega := compPathOmegaGroupoid A
  cells := CellType A
  stabilization := stabilization_theorem A

/-- The types stored in the record, and those stored in its first field, are the cells
of the derivation tower. -/
structure StabilizedOmegaGroupoid.HasTowerCells (G : StabilizedOmegaGroupoid A) : Prop where
  cells_eq : G.cells = CellType A
  weak_cells_eq : G.weak_omega.HasTowerCells

/-- The record of computational paths has the cells of the tower. -/
theorem compPathStabilizedOmegaGroupoid_hasTowerCells (A : Type u) :
    (compPathStabilizedOmegaGroupoid A).HasTowerCells :=
  ⟨rfl, rfl⟩

/-- A `StabilizedOmegaGroupoid` whose `cells` have nothing to do with the tower. -/
noncomputable def StabilizedOmegaGroupoid.withConstantCells (A : Type u) :
    StabilizedOmegaGroupoid A :=
  { compPathStabilizedOmegaGroupoid A with cells := fun _ => PUnit }

/-- `HasTowerCells` rejects the record with constant cells. -/
theorem StabilizedOmegaGroupoid.withConstantCells_not_hasTowerCells (A : Type u) :
    ¬ (StabilizedOmegaGroupoid.withConstantCells A).HasTowerCells :=
  fun h => CellType_ne_const A h.cells_eq

/-! ## §5 Where contractibility starts -/

/-- **Parallel cells are connected from level 2 on**: any two parallel paths by a
derivation, any two parallel derivations by a 3-cell, and any two parallel 3-cells by a
4-cell. -/
theorem contractible_from_level_two {a b : A} :
    (∀ p q : Path a b, Nonempty (Derivation₂ p q)) ∧
      (∀ {p q : Path a b} (d₁ d₂ : Derivation₂ p q), Nonempty (Derivation₃ d₁ d₂)) ∧
        ∀ {p q : Path a b} {d₁ d₂ : Derivation₂ p q} (m₁ m₂ : Derivation₃ d₁ d₂),
          Nonempty (Derivation₄ m₁ m₂) :=
  ⟨fun p q => ⟨stabilize₂ p q⟩, fun d₁ d₂ => ⟨stabilize₃ d₁ d₂⟩,
    fun m₁ m₂ => ⟨stabilize₄ m₁ m₂⟩⟩

/-- The paths themselves are not unique: from any point to itself there are two
different ones.  So `contractible_from_level_two` connects cells and does not identify
them. -/
theorem parallel_paths_not_unique (a : A) : ∃ p q : Path a a, p ≠ q := by
  refine ⟨Path.refl a, Path.stepChain rfl, fun h => ?_⟩
  have h' := _root_.congrArg (fun p : Path a a => p.steps.length) h
  simp [Path.refl, Path.stepChain] at h'

/-- Any two parallel 3-cells are connected.  Parallel paths and parallel 2-cells are
connected as well, by `contractible_from_level_two`. -/
theorem parallel_threeCells_connected {a b : A} {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} (m₁ m₂ : Derivation₃ d₁ d₂) :
    Nonempty (Derivation₄ m₁ m₂) :=
  ⟨(stabilization_theorem A).contract₄ m₁ m₂⟩

/-- The chosen 4-cell between two parallel 3-cells. -/
noncomputable def parallelThreeCellsFiller {a b : A} {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} (m₁ m₂ : Derivation₃ d₁ d₂) :
    Derivation₄ m₁ m₂ :=
  (stabilization_theorem A).contract₄ m₁ m₂

/-- Any two parallel 4-cells are connected by a 5-cell, for every value of the unused
label `n`.  This is one statement about level 5, not one for each level above 4. -/
theorem parallel_fourCells_connected {a b : A} {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} {m₁ m₂ : Derivation₃ d₁ d₂}
    (n : Nat) (c₁ c₂ : Derivation₄ m₁ m₂) :
    Nonempty (DerivationHigh n c₁ c₂) :=
  ⟨(stabilization_theorem A).contract_high n c₁ c₂⟩

@[deprecated parallel_threeCells_connected (since := "2026-12-23")]
alias is_3_truncated := parallel_threeCells_connected
@[deprecated parallelThreeCellsFiller (since := "2026-12-23"), reducible]
alias is_3_truncated_explicit := parallelThreeCellsFiller
@[deprecated parallel_fourCells_connected (since := "2026-12-23")]
alias is_n_truncated_for_n_ge_4 := parallel_fourCells_connected
@[deprecated stabilization_eq_levelThreeFourFillers (since := "2026-12-23"), reducible]
alias stabilization_is_batanin_leinster := stabilization_eq_levelThreeFourFillers

/-! ## §6 Agreement with WeakOmegaGroupoid -/

/-- The packaged record agrees with the `WeakOmegaGroupoid` packaging at level 3. -/
theorem stabilized_agrees_with_weak_omega (A : Type u)
    {a b : A} {p q : Path a b} (d₁ d₂ : Derivation₂ p q) :
    (compPathStabilizedOmegaGroupoid A).stabilization.contract₃ d₁ d₂ =
      (compPathOmegaGroupoid A).contract₃ d₁ d₂ :=
  rfl

/-- The packaged record agrees with the `WeakOmegaGroupoid` packaging at level 4. -/
theorem stabilized_agrees_with_weak_omega₄ (A : Type u)
    {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (m₁ m₂ : Derivation₃ d₁ d₂) :
    (compPathStabilizedOmegaGroupoid A).stabilization.contract₄ m₁ m₂ =
      (compPathOmegaGroupoid A).contract₄ m₁ m₂ :=
  rfl


/-! ## §7 Example paths between sums

Paths between sums of natural numbers, and two `RwEq`s between paths.  They are
examples of path composition and are not used by the results above. -/

/-- Associativity rewrite `(a + b) + c ⤳ a + (b + c)`: one step. -/
noncomputable def omegaGroupoidStabilizationAssoc (a b c : Nat) : Path ((a + b) + c) (a + (b + c)) :=
  Path.ofEq (Nat.add_assoc a b c)

/-- Commutativity rewrite `a + b ⤳ b + a`: one step. -/
noncomputable def omegaGroupoidStabilizationComm (a b : Nat) : Path (a + b) (b + a) :=
  Path.ofEq (Nat.add_comm a b)

/-- Inner commutativity `a + (b + c) ⤳ a + (c + b)` via congruence in the
    right argument (`_root_.congrArg`, since `congrArg` here is `Path.congrArg`). -/
noncomputable def omegaGroupoidStabilizationInner (a b c : Nat) : Path (a + (b + c)) (a + (c + b)) :=
  Path.ofEq (_root_.congrArg (fun t => a + t) (Nat.add_comm b c))

/-- A two-step path: reassociate, then commute the inner pair. -/
noncomputable def omegaGroupoidStabilizationTwoStep (a b c : Nat) : Path ((a + b) + c) (a + (c + b)) :=
  Path.trans (omegaGroupoidStabilizationAssoc a b c) (omegaGroupoidStabilizationInner a b c)

/-- The two-step path composed with its inverse cancels to the reflexive path, by the
    `trans_symm` rule. -/
noncomputable def omegaGroupoidStabilizationCancel (a b c : Nat) :
    Path.RwEq (Path.trans (omegaGroupoidStabilizationTwoStep a b c) (Path.symm (omegaGroupoidStabilizationTwoStep a b c)))
      (Path.refl ((a + b) + c)) :=
  Path.rweq_cmpA_inv_right (omegaGroupoidStabilizationTwoStep a b c)

/-- Associativity of composition (`trans_assoc`, the `tt` rewrite) on any three
    composable paths. -/
noncomputable def omegaGroupoidStabilizationAssocCoh {α : Type} {a b c d : α}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    Path.RwEq (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r)) :=
  Path.rweq_tt p q r
end ComputationalPaths.Path.OmegaGroupoid
