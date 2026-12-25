/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.OmegaGroupoid.HigherDerivation

/-!
# The derivation tower and its laws

The associator, the unitors and their coherence, the record `WeakOmegaGroupoid`, and results
derived from it.
-/

namespace ComputationalPaths
namespace Path
namespace OmegaGroupoid

universe u
variable {A : Type u}

/-! ## Coherences

The structural 2-cells (associator, unitors) and their coherence laws (pentagon, triangle)
form the bicategorical structure that underlies the weak ω-groupoid.
-/

section Coherences

variable {a b c d e : A}

/-- The associator 2-cell: witnesses that path composition is associative up to a 2-cell.
    `associator f g h : (f · g) · h ⟹ f · (g · h)` -/
noncomputable def associator (f : Path a b) (g : Path b c) (h : Path c d) :
    Derivation₂ (Path.trans (Path.trans f g) h) (Path.trans f (Path.trans g h)) :=
  .step (Step.trans_assoc f g h)

/-- The left unitor 2-cell: witnesses that `refl` is a left identity up to a 2-cell.
    `leftUnitor f : refl · f ⟹ f` -/
noncomputable def leftUnitor (f : Path a b) : Derivation₂ (Path.trans (Path.refl a) f) f :=
  .step (Step.trans_refl_left f)

/-- The right unitor 2-cell: witnesses that `refl` is a right identity up to a 2-cell.
    `rightUnitor f : f · refl ⟹ f` -/
noncomputable def rightUnitor (f : Path a b) : Derivation₂ (Path.trans f (Path.refl b)) f :=
  .step (Step.trans_refl_right f)

/-- Left side of the pentagon: `((f·g)·h)·k ⟹ f·(g·(h·k))` via two associators. -/
noncomputable def pentagonLeft (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e) :
    Derivation₂ (Path.trans (Path.trans (Path.trans f g) h) k)
                (Path.trans f (Path.trans g (Path.trans h k))) :=
  .vcomp (associator (Path.trans f g) h k) (associator f g (Path.trans h k))

/-- Right side of the pentagon: `((f·g)·h)·k ⟹ f·(g·(h·k))` via three associators. -/
noncomputable def pentagonRight (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e) :
    Derivation₂ (Path.trans (Path.trans (Path.trans f g) h) k)
                (Path.trans f (Path.trans g (Path.trans h k))) :=
  .vcomp (.vcomp (whiskerRight (associator f g h) k)
                 (associator f (Path.trans g h) k))
         (whiskerLeft f (associator g h k))

/-- **Pentagon coherence** (Mac Lane): The two ways of re-associating four paths
    `((f·g)·h)·k ⟹ f·(g·(h·k))` are joined by a 3-cell.

    This coherence arises from the critical pair when two `trans_assoc` rules overlap
    on `((f·g)·h)·k`. One application gives `(f·g)·(h·k)`, the other gives `(f·(g·h))·k`.
    Both paths lead to the normal form `f·(g·(h·k))`. The `MetaStep₃.pentagon` constructor
    encapsulates this critical pair resolution as a primitive 3-cell generator.

    **Alternative derivation**: One could derive this using `contractibility₃` which
    constructs 3-cells between any parallel 2-cells via normalization and diamond fillers.
    However, having pentagon as a primitive generator makes the categorical structure
    more explicit and mirrors the classical bicategorical axioms. -/
noncomputable def pentagonCoherence (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e) :
    Derivation₃ (pentagonLeft f g h k) (pentagonRight f g h k) :=
  .step (.pentagon f g h k)

/-- Left side of the triangle: `(f·refl)·g ⟹ f·g` via associator then left unitor. -/
noncomputable def triangleLeft (f : Path a b) (g : Path b c) :
    Derivation₂ (Path.trans (Path.trans f (Path.refl b)) g) (Path.trans f g) :=
  .vcomp (associator f (Path.refl b) g) (whiskerLeft f (leftUnitor g))

/-- Right side of the triangle: `(f·refl)·g ⟹ f·g` via right unitor on f. -/
noncomputable def triangleRight (f : Path a b) (g : Path b c) :
    Derivation₂ (Path.trans (Path.trans f (Path.refl b)) g) (Path.trans f g) :=
  whiskerRight (rightUnitor f) g

/-- **Triangle coherence**: The two ways of simplifying `(f·refl)·g ⟹ f·g`
    (via associator+left-unitor vs. via right-unitor) are joined by a 3-cell.

    This coherence arises from the critical pair when `trans_assoc` and `trans_refl_right`
    overlap on `(f·refl)·g`. The `MetaStep₃.triangle` constructor encapsulates this
    critical pair resolution as a primitive 3-cell generator.

    Like the pentagon, this could alternatively be derived via `contractibility₃`,
    but having it as a primitive makes the monoidal coherence structure explicit. -/
noncomputable def triangleCoherence (f : Path a b) (g : Path b c) :
    Derivation₃ (triangleLeft f g) (triangleRight f g) :=
  .step (.triangle f g)

end Coherences

/-! ## The Full ω-Groupoid Structure -/

/-- The cells of this tower, by dimension up to 5.

For `n + 5` the type is that of 5-cells with the label `n`.  So `CellType A 6` and
above are copies of `CellType A 5`, not cells of higher dimension; see
`CellType.relabel_relabel`.  `OmegaFoundations.NativeTower.Cell` has cells in every
dimension. -/
noncomputable def CellType (A : Type u) : Nat → Type (u + 2)
  | 0 => ULift.{u + 2, u} A
  | 1 => ULift.{u + 2, u} (Σ (a b : A), Path a b)
  | 2 => Σ (a b : A) (p q : Path a b), Derivation₂ p q
  | 3 => Σ (a b : A) (p q : Path a b) (d₁ d₂ : Derivation₂ p q), Derivation₃ d₁ d₂
  | 4 => Σ (a b : A) (p q : Path a b) (d₁ d₂ : Derivation₂ p q)
           (m₁ m₂ : Derivation₃ d₁ d₂), Derivation₄ m₁ m₂
  | n + 5 => Σ (a b : A) (p q : Path a b) (d₁ d₂ : Derivation₂ p q)
               (m₁ m₂ : Derivation₃ d₁ d₂) (c₁ c₂ : Derivation₄ m₁ m₂),
               DerivationHigh n c₁ c₂

/-- Relabelling `CellType A (n + 5)` as `CellType A (m + 5)`. -/
noncomputable def CellType.relabel {n : Nat} (m : Nat) :
    CellType A (n + 5) → CellType A (m + 5)
  | ⟨a, b, p, q, d₁, d₂, m₁, m₂, c₁, c₂, h⟩ =>
      ⟨a, b, p, q, d₁, d₂, m₁, m₂, c₁, c₂, h.relabel m⟩

/-- All the types `CellType A (n + 5)` are in bijection by relabelling. -/
theorem CellType.relabel_relabel {n : Nat} (m : Nat) (c : CellType A (n + 5)) :
    CellType.relabel n (CellType.relabel m c) = c := by
  obtain ⟨a, b, p, q, d₁, d₂, m₁, m₂, c₁, c₂, h⟩ := c
  simp only [CellType.relabel, DerivationHigh.relabel_relabel]
  rfl

/-- Four facts about the derivation tower on `A`, with a family of types `cells`.

The name is historical.  This is a record of facts, not a definition of weak
ω-groupoids:
- `cells` may be any family of types, since no other field mentions it; see
  `WeakOmegaGroupoid.withConstantCells`.  `HasTowerCells` ties it to the tower.
- `contract₃`, `contract₄`, `pentagon` and `triangle` are about the fixed types
  `Derivation₂`, `Derivation₃` and `Derivation₄`.
- No boundaries, composition or level above 4 is required.

The definition by an algebra for a contractible globular operad, in all dimensions, is
`OmegaFoundations.GlobularWeakCategory`, and computational paths are an instance in
which all positive cells are weakly invertible, by
`OmegaFoundations.NativeWeakOmega.fullWeakOmegaGroupoid`. -/
structure WeakOmegaGroupoid (A : Type u) where
  cells : (n : Nat) → Type (u + 2) := CellType A
  contract₃ : ∀ {a b : A} {p q : Path a b} (d₁ d₂ : Derivation₂ p q),
    Derivation₃ d₁ d₂
  contract₄ : ∀ {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (m₁ m₂ : Derivation₃ d₁ d₂), Derivation₄ m₁ m₂
  pentagon : ∀ {a b c d e : A} (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e),
    Derivation₃ (pentagonLeft f g h k) (pentagonRight f g h k)
  triangle : ∀ {a b c : A} (f : Path a b) (g : Path b c),
    Derivation₃ (triangleLeft f g) (triangleRight f g)

/-- The record `WeakOmegaGroupoid` for computational paths, with the cells of the
derivation tower. -/
noncomputable def compPathOmegaGroupoid (A : Type u) : WeakOmegaGroupoid A where
  cells := CellType A
  contract₃ := contractibility₃
  contract₄ := contractibility₄
  pentagon := pentagonCoherence
  triangle := triangleCoherence

/-- The cells of the record are those of the derivation tower. -/
def WeakOmegaGroupoid.HasTowerCells (G : WeakOmegaGroupoid A) : Prop :=
  G.cells = CellType A

/-- The record of computational paths has the cells of the tower. -/
theorem compPathOmegaGroupoid_hasTowerCells (A : Type u) :
    (compPathOmegaGroupoid A).HasTowerCells :=
  rfl

/-- A `WeakOmegaGroupoid` whose `cells` have nothing to do with the tower. -/
noncomputable def WeakOmegaGroupoid.withConstantCells (A : Type u) : WeakOmegaGroupoid A :=
  { compPathOmegaGroupoid A with cells := fun _ => PUnit }

/-- No type has a derivation tower with one cell in each dimension. -/
theorem CellType_ne_const (A : Type u) : (fun _ : Nat => PUnit.{u + 3}) ≠ CellType A := by
  intro h
  have h₀ : PUnit.{u + 3} = ULift.{u + 2, u} A := congrFun h 0
  have h₁ : PUnit.{u + 3} = ULift.{u + 2, u} (Σ (a b : A), Path a b) := congrFun h 1
  have sub : ∀ {T : Type (u + 2)}, PUnit.{u + 3} = T → ∀ x y : T, x = y := by
    intro T hT x y
    cases hT
    rfl
  let a : A := (_root_.cast h₀ PUnit.unit).down
  have e : (⟨⟨a, a, Path.refl a⟩⟩ : ULift.{u + 2, u} (Σ (a b : A), Path a b)) =
      ⟨⟨a, a, Path.stepChain rfl⟩⟩ := sub h₁ _ _
  have e' := _root_.congrArg (fun x => x.down.2.2.steps.length) e
  simp [Path.refl, Path.stepChain] at e'

/-- `HasTowerCells` rejects the record with constant cells, which `WeakOmegaGroupoid`
accepts. -/
theorem WeakOmegaGroupoid.withConstantCells_not_hasTowerCells (A : Type u) :
    ¬ (WeakOmegaGroupoid.withConstantCells A).HasTowerCells :=
  CellType_ne_const A

/-! ## Additional Derived Theorems -/

section DerivedTheorems

variable {a b c d e : A}

/-! ### Functoriality of the Cell Tower -/

theorem cell_tower_functor_refl (p : Path a b) :
    Derivation₂.toRwEq (.refl p) = RwEq.refl p := rfl

theorem cell_tower_functor_inv {p q : Path a b} (d : Derivation₂ p q) :
    Derivation₂.toRwEq (.inv d) = RwEq.symm (Derivation₂.toRwEq d) := rfl

theorem cell_tower_functor_vcomp {p q r : Path a b}
    (d₁ : Derivation₂ p q) (d₂ : Derivation₂ q r) :
    Derivation₂.toRwEq (.vcomp d₁ d₂) =
      RwEq.trans (Derivation₂.toRwEq d₁) (Derivation₂.toRwEq d₂) := rfl

theorem cell_tower_functor_whiskerLeft (f : Path a b) {p q : Path b c}
    (α : Derivation₂ p q) :
    Derivation₂.toRwEq (whiskerLeft f α) =
      rweq_trans_congr_right f (Derivation₂.toRwEq α) := by
  induction α with
  | refl _ => rfl
  | step _ => rfl
  | inv _ ih =>
      exact _root_.congrArg RwEq.symm ih
  | vcomp _ _ ih₁ ih₂ =>
      exact (_root_.congrArg (fun d => RwEq.trans d _) ih₁).trans
        (_root_.congrArg (fun d => RwEq.trans _ d) ih₂)

theorem cell_tower_functor_whiskerRight {p q : Path a b}
    (α : Derivation₂ p q) (g : Path b c) :
    Derivation₂.toRwEq (whiskerRight α g) =
      rweq_trans_congr_left g (Derivation₂.toRwEq α) := by
  induction α with
  | refl _ => rfl
  | step _ => rfl
  | inv _ ih =>
      exact _root_.congrArg RwEq.symm ih
  | vcomp _ _ ih₁ ih₂ =>
      exact (_root_.congrArg (fun d => RwEq.trans d _) ih₁).trans
        (_root_.congrArg (fun d => RwEq.trans _ d) ih₂)

theorem cell_tower_functor_hcomp {p p' : Path a b} {q q' : Path b c}
    (α : Derivation₂ p p') (β : Derivation₂ q q') :
    Derivation₂.toRwEq (hcomp α β) =
      RwEq.trans
        (rweq_trans_congr_left q (Derivation₂.toRwEq α))
        (rweq_trans_congr_right p' (Derivation₂.toRwEq β)) := by
  exact (_root_.congrArg (fun d => RwEq.trans d _) (cell_tower_functor_whiskerRight α q)).trans
    (_root_.congrArg (fun d => RwEq.trans _ d) (cell_tower_functor_whiskerLeft p' β))

/-! ### Truncation to propositions

`trunc₃` and `trunc₄` send a cell to a proof of an equality between proofs.  Such a
proof is unique, so any two parallel cells have the same truncation.  The theorems
below hold by proof irrelevance for every pair of parallel cells; they do not single
out the pentagon, the triangle or the interchange. -/

/-- The proof of equality carried by a 3-cell. -/
theorem trunc₃ {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (m : Derivation₃ d₁ d₂) : rweq_toEq d₁.toRwEq = rweq_toEq d₂.toRwEq :=
  Derivation₃.toRwEqEq m

/-- The proof of equality carried by a 4-cell. -/
theorem trunc₄ {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    {m₁ m₂ : Derivation₃ d₁ d₂}
    (c : Derivation₄ m₁ m₂) :
    Derivation₃.toRwEqEq (d₁ := d₁) (d₂ := d₂) m₁ =
      Derivation₃.toRwEqEq (d₁ := d₁) (d₂ := d₂) m₂ :=
  Derivation₄.toRwEqEq c

/-- Any two parallel 3-cells have the same truncation, by proof irrelevance. -/
theorem trunc₃_preserves_coherence {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (m₁ m₂ : Derivation₃ d₁ d₂) :
    trunc₃ m₁ = trunc₃ m₂ :=
  rfl

/-- Any two parallel 4-cells have the same truncation, by proof irrelevance. -/
theorem trunc₄_preserves_coherence {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    {m₁ m₂ : Derivation₃ d₁ d₂}
    (c₁ c₂ : Derivation₄ m₁ m₂) :
    trunc₄ c₁ = trunc₄ c₂ :=
  rfl

/-- `trunc₃_preserves_coherence` for the pentagon 3-cell.  It holds for any other 3-cell
between the same routes. -/
theorem truncation_preserves_pentagon
    (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e) :
    trunc₃ (pentagonCoherence f g h k) =
      trunc₃ (contractibility₃ (pentagonLeft f g h k) (pentagonRight f g h k)) :=
  trunc₃_preserves_coherence
    (m₁ := pentagonCoherence f g h k)
    (m₂ := contractibility₃ (pentagonLeft f g h k) (pentagonRight f g h k))

/-- `trunc₃_preserves_coherence` for the triangle 3-cell.  It holds for any other 3-cell
between the same routes. -/
theorem truncation_preserves_triangle
    (f : Path a b) (g : Path b c) :
    trunc₃ (triangleCoherence f g) =
      trunc₃ (contractibility₃ (triangleLeft f g) (triangleRight f g)) :=
  trunc₃_preserves_coherence
    (m₁ := triangleCoherence f g)
    (m₂ := contractibility₃ (triangleLeft f g) (triangleRight f g))

/-! ### Constructive Batanin Contractibility -/

theorem batanin_contractible₃_constructive {p q : Path a b}
    (d₁ d₂ : Derivation₂ p q) :
    Nonempty (Derivation₃ d₁ d₂) :=
  ⟨contractibility₃ d₁ d₂⟩

theorem batanin_contractible₄_constructive {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (m₁ m₂ : Derivation₃ d₁ d₂) :
    Nonempty (Derivation₄ m₁ m₂) :=
  ⟨contractibility₄ m₁ m₂⟩

theorem batanin_contractible_high_constructive {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} {m₁ m₂ : Derivation₃ d₁ d₂}
    (n : Nat) (c₁ c₂ : Derivation₄ m₁ m₂) :
    Nonempty (DerivationHigh n c₁ c₂) :=
  ⟨contractibilityHigh n c₁ c₂⟩

/-! ### Exchange Laws -/

theorem exchange_law {f f' : Path a b} {g g' : Path b c}
    (α : Derivation₂ f f') (β : Derivation₂ g g') :
    Nonempty (Derivation₃ (hcomp α β)
      (.vcomp (whiskerLeft f β) (whiskerRight α g'))) :=
  ⟨.step (.interchange α β)⟩

theorem exchange_law_symm {f f' : Path a b} {g g' : Path b c}
    (α : Derivation₂ f f') (β : Derivation₂ g g') :
    Nonempty (Derivation₃ (.vcomp (whiskerLeft f β) (whiskerRight α g')) (hcomp α β)) := by
  rcases exchange_law α β with ⟨h⟩
  exact ⟨.inv h⟩

theorem exchange_law_coherence {f f' : Path a b} {g g' : Path b c}
    (α : Derivation₂ f f') (β : Derivation₂ g g') :
    Nonempty (Sigma (fun ex : Derivation₃ (hcomp α β)
      (.vcomp (whiskerLeft f β) (whiskerRight α g')) =>
        Derivation₄ ex
          (contractibility₃ (hcomp α β)
            (.vcomp (whiskerLeft f β) (whiskerRight α g'))))) := by
  refine ⟨⟨.step (.interchange α β), ?_⟩⟩
  exact contractibility₄ _ _

/-! ### Additional Functoriality Laws -/

@[simp] theorem cell_tower_functor_whiskerLeft_identity
    (f : Path a b) (p : Path b c) :
    whiskerLeft f (Derivation₂.refl p) = Derivation₂.refl (Path.trans f p) := rfl

@[simp] theorem cell_tower_functor_whiskerRight_identity
    (p : Path a b) (g : Path b c) :
    whiskerRight (Derivation₂.refl p) g = Derivation₂.refl (Path.trans p g) := rfl

@[simp] theorem cell_tower_functor_whiskerLeft_vcomp
    (f : Path a b) {p q r : Path b c}
    (α : Derivation₂ p q) (β : Derivation₂ q r) :
    whiskerLeft f (Derivation₂.vcomp α β) =
      Derivation₂.vcomp (whiskerLeft f α) (whiskerLeft f β) := rfl

@[simp] theorem cell_tower_functor_whiskerRight_vcomp
    {p q r : Path a b} (α : Derivation₂ p q) (β : Derivation₂ q r) (g : Path b c) :
    whiskerRight (Derivation₂.vcomp α β) g =
      Derivation₂.vcomp (whiskerRight α g) (whiskerRight β g) := rfl

theorem cell_tower_functor_hcomp_identity_contractible
    (p : Path a b) (q : Path b c) :
    Nonempty (Derivation₃ (hcomp (Derivation₂.refl p) (Derivation₂.refl q))
      (Derivation₂.refl (Path.trans p q))) := by
  refine ⟨?_⟩
  dsimp [hcomp, whiskerLeft, whiskerRight]
  exact Derivation₃.step (MetaStep₃.vcomp_refl_left (Derivation₂.refl (Path.trans p q)))

/-! ### Additional Truncation and Contractibility Results -/

@[simp] theorem trunc₃_contractibility₃ {p q : Path a b}
    (d₁ d₂ : Derivation₂ p q) :
    trunc₃ (contractibility₃ d₁ d₂) =
      Derivation₃.toRwEqEq (contractibility₃ d₁ d₂) := rfl

@[simp] theorem trunc₄_contractibility₄ {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (m₁ m₂ : Derivation₃ d₁ d₂) :
    trunc₄ (contractibility₄ m₁ m₂) =
      Derivation₄.toRwEqEq (contractibility₄ m₁ m₂) := rfl

theorem batanin_contractible₃_loop_constructive {p : Path a b} (d : Derivation₂ p p) :
    Nonempty (Derivation₃ d (Derivation₂.refl p)) :=
  ⟨loop_contract d⟩

theorem batanin_contractible₄_loop_constructive {p q : Path a b}
    {d : Derivation₂ p q} (m : Derivation₃ d d) :
    Nonempty (Derivation₄ m (Derivation₃.refl d)) :=
  ⟨loop_contract₄ m⟩

theorem batanin_contractible_high_loop_constructive {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} {m : Derivation₃ d₁ d₂}
    (n : Nat) (c : Derivation₄ m m) :
    Nonempty (DerivationHigh n c (Derivation₄.refl m)) :=
  ⟨loop_contract_high n c⟩

/-! ### Additional Exchange-Law Consequences -/

theorem trunc₃_preserves_exchange {f f' : Path a b} {g g' : Path b c}
    (α : Derivation₂ f f') (β : Derivation₂ g g') :
    Nonempty (rweq_toEq (hcomp α β).toRwEq =
      rweq_toEq (Derivation₂.vcomp (whiskerLeft f β) (whiskerRight α g')).toRwEq) := by
  refine ⟨?_⟩
  exact trunc₃ (Derivation₃.step (MetaStep₃.interchange α β))

theorem exchange_law_two_sided_witness {f f' : Path a b} {g g' : Path b c}
    (α : Derivation₂ f f') (β : Derivation₂ g g') :
    Nonempty (Sigma (fun _ : Derivation₃ (hcomp α β)
      (Derivation₂.vcomp (whiskerLeft f β) (whiskerRight α g')) =>
        Derivation₃
          (Derivation₂.vcomp (whiskerLeft f β) (whiskerRight α g')) (hcomp α β))) := by
  refine ⟨⟨Derivation₃.step (MetaStep₃.interchange α β), ?_⟩⟩
  exact Derivation₃.inv (Derivation₃.step (MetaStep₃.interchange α β))

theorem exchange_law_roundtrip_contractible₄ {f f' : Path a b} {g g' : Path b c}
    (α : Derivation₂ f f') (β : Derivation₂ g g') :
    Nonempty (Derivation₄
      (Derivation₃.vcomp
        (Derivation₃.step (MetaStep₃.interchange α β))
        (Derivation₃.inv (Derivation₃.step (MetaStep₃.interchange α β))))
      (Derivation₃.refl (hcomp α β))) := by
  exact ⟨contractibility₄ _ _⟩

/-! ### Further Deepening Results -/

@[simp] theorem cell_tower_functor_whiskerLeft_inv
    (f : Path a b) {p q : Path b c} (α : Derivation₂ p q) :
    whiskerLeft f (Derivation₂.inv α) = Derivation₂.inv (whiskerLeft f α) := rfl

@[simp] theorem cell_tower_functor_whiskerRight_inv
    {p q : Path a b} (α : Derivation₂ p q) (g : Path b c) :
    whiskerRight (Derivation₂.inv α) g = Derivation₂.inv (whiskerRight α g) := rfl

theorem cell_tower_functor_hcomp_refl_left (f : Path a b) {g g' : Path b c}
    (β : Derivation₂ g g') :
    Nonempty (Derivation₃ (hcomp (Derivation₂.refl f) β) (whiskerLeft f β)) := by
  refine ⟨?_⟩
  simpa [hcomp, whiskerRight] using
    (Derivation₃.step (MetaStep₃.vcomp_refl_left (whiskerLeft f β)))

theorem cell_tower_functor_hcomp_refl_right {f f' : Path a b}
    (α : Derivation₂ f f') (g : Path b c) :
    Nonempty (Derivation₃ (hcomp α (Derivation₂.refl g)) (whiskerRight α g)) := by
  refine ⟨?_⟩
  simpa [hcomp, whiskerLeft] using
    (Derivation₃.step (MetaStep₃.vcomp_refl_right (whiskerRight α g)))

theorem trunc₃_contractibility_inv_preserved {p q : Path a b}
    (d₁ d₂ : Derivation₂ p q) :
    trunc₃ (contractibility₃ d₁ d₂) =
      trunc₃ (Derivation₃.inv (contractibility₃ d₂ d₁)) :=
  trunc₃_preserves_coherence
    (m₁ := contractibility₃ d₁ d₂)
    (m₂ := Derivation₃.inv (contractibility₃ d₂ d₁))

theorem trunc₄_contractibility_inv_preserved {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} (m₁ m₂ : Derivation₃ d₁ d₂) :
    trunc₄ (contractibility₄ m₁ m₂) =
      trunc₄ (Derivation₄.inv (contractibility₄ m₂ m₁)) :=
  trunc₄_preserves_coherence
    (c₁ := contractibility₄ m₁ m₂)
    (c₂ := Derivation₄.inv (contractibility₄ m₂ m₁))

theorem truncation_preserves_exchange_contractibility {f f' : Path a b} {g g' : Path b c}
    (α : Derivation₂ f f') (β : Derivation₂ g g') :
    trunc₃ (Derivation₃.step (MetaStep₃.interchange α β)) =
      trunc₃ (contractibility₃ (hcomp α β)
        (Derivation₂.vcomp (whiskerLeft f β) (whiskerRight α g'))) :=
  trunc₃_preserves_coherence
    (m₁ := Derivation₃.step (MetaStep₃.interchange α β))
    (m₂ := contractibility₃ (hcomp α β)
      (Derivation₂.vcomp (whiskerLeft f β) (whiskerRight α g')))

theorem batanin_contractible₃_with_center {p q : Path a b}
    (center : Derivation₂ p q) (d : Derivation₂ p q) :
    Nonempty (Derivation₃ center d) :=
  ⟨contractibility₃ center d⟩

theorem batanin_contractible₄_with_center {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} (center : Derivation₃ d₁ d₂) (m : Derivation₃ d₁ d₂) :
    Nonempty (Derivation₄ center m) :=
  ⟨contractibility₄ center m⟩

theorem batanin_contractible_high_with_center {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} {m₁ m₂ : Derivation₃ d₁ d₂}
    (n : Nat) (center : Derivation₄ m₁ m₂) (c : Derivation₄ m₁ m₂) :
    Nonempty (DerivationHigh n center c) :=
  ⟨contractibilityHigh n center c⟩

theorem exchange_law_contractible_to_canonical {f f' : Path a b} {g g' : Path b c}
    (α : Derivation₂ f f') (β : Derivation₂ g g') :
    Nonempty (Derivation₄
      (Derivation₃.step (MetaStep₃.interchange α β))
      (contractibility₃ (hcomp α β)
        (Derivation₂.vcomp (whiskerLeft f β) (whiskerRight α g')))) :=
  ⟨contractibility₄ _ _⟩

theorem exchange_law_symm_contractible_to_canonical {f f' : Path a b} {g g' : Path b c}
    (α : Derivation₂ f f') (β : Derivation₂ g g') :
    Nonempty (Derivation₄
      (Derivation₃.inv (Derivation₃.step (MetaStep₃.interchange α β)))
      (contractibility₃
        (Derivation₂.vcomp (whiskerLeft f β) (whiskerRight α g')) (hcomp α β))) :=
  ⟨contractibility₄ _ _⟩

/-! ### Cell-Tower Functoriality Deepening -/

theorem cell_tower_functor_whiskerLeft_toRwEq_refl
    (f : Path a b) (p : Path b c) :
    Derivation₂.toRwEq (whiskerLeft f (Derivation₂.refl p)) =
      RwEq.refl (Path.trans f p) := rfl

theorem cell_tower_functor_whiskerRight_toRwEq_refl
    (p : Path a b) (g : Path b c) :
    Derivation₂.toRwEq (whiskerRight (Derivation₂.refl p) g) =
      RwEq.refl (Path.trans p g) := rfl

theorem cell_tower_functor_hcomp_toRwEq_via_whiskers
    {p p' : Path a b} {q q' : Path b c}
    (α : Derivation₂ p p') (β : Derivation₂ q q') :
    Derivation₂.toRwEq (hcomp α β) =
      RwEq.trans
        (Derivation₂.toRwEq (whiskerRight α q))
        (Derivation₂.toRwEq (whiskerLeft p' β)) := rfl

/-! ### Truncation-Coherence Deepening -/

theorem trunc₃_inv_preserves_coherence {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (m : Derivation₃ d₁ d₂) :
    trunc₃ (Derivation₃.inv m) = (trunc₃ m).symm :=
  rfl

theorem trunc₄_inv_preserves_coherence {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    {m₁ m₂ : Derivation₃ d₁ d₂} (c : Derivation₄ m₁ m₂) :
    trunc₄ (Derivation₄.inv c) = trunc₄ c :=
  rfl

theorem trunc₃_vcomp_to_contractible {p q : Path a b}
    {d₁ d₂ d₃ : Derivation₂ p q}
    (m₁ : Derivation₃ d₁ d₂) (m₂ : Derivation₃ d₂ d₃) :
    trunc₃ (Derivation₃.vcomp m₁ m₂) = trunc₃ (contractibility₃ d₁ d₃) :=
  trunc₃_preserves_coherence
    (m₁ := Derivation₃.vcomp m₁ m₂)
    (m₂ := contractibility₃ d₁ d₃)

theorem trunc₄_to_contractible {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (m₁ m₂ : Derivation₃ d₁ d₂) (c : Derivation₄ m₁ m₂) :
    trunc₄ c = trunc₄ (contractibility₄ m₁ m₂) :=
  trunc₄_preserves_coherence
    (c₁ := c)
    (c₂ := contractibility₄ m₁ m₂)

/-! ### Constructive Batanin Contractibility Deepening -/

theorem batanin_contractible₃_to_canonical_center {p q : Path a b}
    (d₁ d₂ : Derivation₂ p q) (m : Derivation₃ d₁ d₂) :
    Nonempty (Derivation₄ m (contractibility₃ d₁ d₂)) :=
  ⟨contractibility₄ m (contractibility₃ d₁ d₂)⟩

theorem batanin_contractible₄_to_canonical_center {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} (m₁ m₂ : Derivation₃ d₁ d₂)
    (c : Derivation₄ m₁ m₂) (n : Nat) :
    Nonempty (DerivationHigh n c (contractibility₄ m₁ m₂)) :=
  ⟨contractibilityHigh n c (contractibility₄ m₁ m₂)⟩

theorem batanin_contractible_high_roundtrip_constructive {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} {m₁ m₂ : Derivation₃ d₁ d₂}
    (n : Nat) (c₁ c₂ : Derivation₄ m₁ m₂) :
    Nonempty (Sigma (fun _ : DerivationHigh n c₁ c₂ => DerivationHigh n c₂ c₁)) := by
  refine ⟨contractibilityHigh n c₁ c₂, ?_⟩
  exact DerivationHigh.inv (contractibilityHigh n c₁ c₂)

/-! ### Exchange-Law Deepening -/

theorem exchange_law_forward_backward_contractible₄ {f f' : Path a b} {g g' : Path b c}
    (α : Derivation₂ f f') (β : Derivation₂ g g') :
    Nonempty (Derivation₄
      (Derivation₃.vcomp
        (Derivation₃.step (MetaStep₃.interchange α β))
        (Derivation₃.inv (Derivation₃.step (MetaStep₃.interchange α β))))
      (contractibility₃ (hcomp α β) (hcomp α β))) :=
  ⟨contractibility₄ _ _⟩

theorem exchange_law_truncation_forward_backward {f f' : Path a b} {g g' : Path b c}
    (α : Derivation₂ f f') (β : Derivation₂ g g') :
    trunc₃
      (Derivation₃.vcomp
        (Derivation₃.step (MetaStep₃.interchange α β))
        (Derivation₃.inv (Derivation₃.step (MetaStep₃.interchange α β)))) =
      trunc₃ (contractibility₃ (hcomp α β) (hcomp α β)) :=
  trunc₃_preserves_coherence
    (m₁ := Derivation₃.vcomp
      (Derivation₃.step (MetaStep₃.interchange α β))
      (Derivation₃.inv (Derivation₃.step (MetaStep₃.interchange α β))))
    (m₂ := contractibility₃ (hcomp α β) (hcomp α β))

theorem exchange_law_high_contractible_to_canonical {f f' : Path a b} {g g' : Path b c}
    (α : Derivation₂ f f') (β : Derivation₂ g g') (n : Nat)
    (c₁ c₂ : Derivation₄
      (Derivation₃.step (MetaStep₃.interchange α β))
      (contractibility₃ (hcomp α β)
        (Derivation₂.vcomp (whiskerLeft f β) (whiskerRight α g')))) :
    Nonempty (DerivationHigh n c₁ c₂) :=
  ⟨contractibilityHigh n c₁ c₂⟩

end DerivedTheorems

/-! ## Summary

This module builds the derivation tower up to dimension five:

- Level 3: `Derivation₃ d₁ d₂` where d₁, d₂ : Derivation₂
- Level 4: `Derivation₄ m₁ m₂` where m₁, m₂ : Derivation₃
- Level 5: `DerivationHigh n c₁ c₂` where c₁, c₂ : Derivation₄, for any label `n`

**Contractibility**

Parallel cells are connected at every level from 2 to 5:

| Level | Lemma | Connects | Source |
|-------|-------|----------|--------|
| 2 | `contractibility₂ p q` | parallel paths | totality of `RwEq` (`rweqAny`) |
| 3 | `contractibility₃ d₁ d₂` | parallel derivations | structural cells and the constructor `MetaStep₃.rweq_transport` |
| 4 | `contractibility₄ m₁ m₂` | parallel 3-cells | the constructor `MetaStep₄.diamond_filler` |
| 5 | `contractibilityHigh n c₁ c₂` | parallel 4-cells | the constructor `MetaStepHigh.diamond_filler` |

**Consequence for fundamental groups**

The genuine quotient of loops by `RwEq` has one element for every carrier.  The
group `ℤ` of the circle belongs to presented loops
(`CompPath.CirclePresented.OneGenerator.piOneEquivInt`), and no equivalence
connects the two.

**Normal forms**

`normalizeDeriv` right-associates, distributes inverses and removes units.  It does
not cancel steps against their inverses, so its output need not be irreducible
(`normalizeDeriv_not_coreIrreducible`).  The output of `strict_normalize` is
(`strict_normalize_coreIrreducible`).

**Coherences** (included as generating 3-cells, that is, as constructors of
`MetaStep₃`; they are not derived from other laws):
- Pentagon: `MetaStep₃.pentagon` (Mac Lane's pentagon for associators)
- Triangle: `MetaStep₃.triangle` (compatibility of associator and unitors)
- Interchange: `MetaStep₃.interchange` (vertical/horizontal composition compatibility)
- Anti-homomorphism: `MetaStep₃.inv_vcomp` (inverse distributes over composition)
- Step coherence: `MetaStep₃.step_eq` (an explicit higher constructor; `Step`
  is Type-valued)

The weak ω-groupoid in all dimensions, in the sense of van den Berg and Garner, is in
`OmegaGroupoid/NativeWeakOmegaGroupoid.lean`.
-/

end OmegaGroupoid
end Path
end ComputationalPaths
