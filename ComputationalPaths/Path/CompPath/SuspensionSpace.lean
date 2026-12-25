/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.CompPath.PushoutCompPath
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Suspension space

Defines the suspension Σ X as a computational-path pushout of two unit points
along a type X, together with the canonical north/south poles and meridian
paths.

## Key Results

| Definition/Theorem | Description |
|-------------------|-------------|
| `SuspensionCompPath` | Suspension of a type X |
| `north`, `south` | Poles of ΣX |
| `merid` | Meridian path for each x : X |
| `suspFunctor` | Functoriality of suspension |
| `suspMeridCompose` | Meridian composition |
| `DoubleSuspension` | Iterated suspension |
| `suspEulerChar` | `2 - χ`, the Euler characteristic of a suspension |
| `suspCW_euler` | `suspEulerChar` agrees with the alternating sum of the cell counts |
| `IsConnectedAt` | `n`-connected types, with `n` counted from `-2` |
| `susp_isConnectedAt` | Suspension raises connectivity by one |

The suspension here is a quotient type without higher paths.  It has one point if `X` is
inhabited, and its loops are trivial, so connectivity above level `0` says no more than
level `0` for these types.

## References

- Hatcher, *Algebraic Topology*, §0.3
- HoTT Book, Chapter 6.5
-/

set_option linter.unusedSimpArgs false

namespace ComputationalPaths
namespace Path
namespace CompPath

universe u

/-! ## Suspension space -/

/-- Suspension as a pushout of two unit points along X. -/
noncomputable def SuspensionCompPath (X : Type u) : Type u :=
  Pushout PUnit' PUnit' X (fun _ => PUnit'.unit) (fun _ => PUnit'.unit)

namespace SuspensionCompPath

variable {X : Type u}

/-- North pole of the suspension. -/
noncomputable def north : SuspensionCompPath X :=
  Pushout.inl (A := PUnit') (B := PUnit') (C := X)
    (f := fun _ => PUnit'.unit) (g := fun _ => PUnit'.unit) PUnit'.unit

/-- South pole of the suspension. -/
noncomputable def south : SuspensionCompPath X :=
  Pushout.inr (A := PUnit') (B := PUnit') (C := X)
    (f := fun _ => PUnit'.unit) (g := fun _ => PUnit'.unit) PUnit'.unit

/-- Meridian from the north pole to the south pole through x. -/
noncomputable def merid (x : X) : Path (north (X := X)) (south (X := X)) :=
  Pushout.glue (A := PUnit') (B := PUnit') (C := X)
    (f := fun _ => PUnit'.unit) (g := fun _ => PUnit'.unit) x

end SuspensionCompPath

/-! ## Suspension Aliases -/

/-- Alias for the suspension type. -/
abbrev Susp (X : Type u) : Type u := SuspensionCompPath X

/-- Alias for the north pole. -/
noncomputable abbrev suspNorth (X : Type u) : Susp X := SuspensionCompPath.north

/-- Alias for the south pole. -/
noncomputable abbrev suspSouth (X : Type u) : Susp X := SuspensionCompPath.south

/-- Alias for the meridian. -/
noncomputable abbrev suspMerid {X : Type u} (x : X) :
    Path (suspNorth X) (suspSouth X) :=
  SuspensionCompPath.merid x

/-! ## Meridian Path Algebra -/

/-- Two meridians compose via the south pole to a loop at north.  It is `RwEq` to the
constant path, as every loop of this quotient type is. -/
noncomputable def suspMeridLoop {X : Type u} (x y : X) :
    Path (suspNorth X) (suspNorth X) :=
  Path.trans (suspMerid x) (Path.symm (suspMerid y))

/-- The trivial loop at the north pole. -/
noncomputable def suspNorthRefl (X : Type u) : Path (suspNorth X) (suspNorth X) :=
  Path.refl (suspNorth X)

/-- RwEq-first cancellation: `merid(x) ⬝ merid(x)⁻¹` rewrites to `refl`. -/
noncomputable def suspMeridLoop_self_rweq {X : Type u} (x : X) :
    RwEq (suspMeridLoop x x) (Path.refl (suspNorth X)) := by
  simpa [suspMeridLoop] using
    (rweq_cmpA_inv_right (suspMerid x))

/-- The loop `merid(x) ⬝ merid(x)⁻¹` has trivial `toEq`. -/
theorem suspMeridLoop_self_toEq {X : Type u} (x : X) :
    (suspMeridLoop x x).toEq = (rfl : suspNorth X = suspNorth X) := by
  exact rweq_toEq (suspMeridLoop_self_rweq (X := X) x)

/-- Two meridian loops have the same `toEq` by proof irrelevance. -/
theorem suspMeridLoop_toEq_eq {X : Type u} (x y x' y' : X) :
    (suspMeridLoop x y).toEq = (suspMeridLoop x' y').toEq := by
  simp [suspMeridLoop]

/-- The meridian from south back to north. -/
noncomputable def suspMeridInv {X : Type u} (x : X) :
    Path (suspSouth X) (suspNorth X) :=
  Path.symm (suspMerid x)

/-- RwEq-first cancellation: `merid(x)⁻¹ ⬝ merid(x)` rewrites to `refl`. -/
noncomputable def suspMeridInv_cancel_rweq {X : Type u} (x : X) :
    RwEq (Path.trans (suspMeridInv x) (suspMerid x)) (Path.refl (suspSouth X)) := by
  simpa [suspMeridInv] using
    (rweq_cmpA_inv_left (suspMerid x))

/-- RwEq-first symmetry: reversing a meridian loop swaps its endpoints. -/
noncomputable def suspMeridLoop_symm_rweq {X : Type u} (x y : X) :
    RwEq (Path.symm (suspMeridLoop x y)) (suspMeridLoop y x) := by
  have hSymmTrans :
      RwEq (Path.symm (suspMeridLoop x y))
        (Path.trans (Path.symm (Path.symm (suspMerid y))) (Path.symm (suspMerid x))) := by
    simpa [suspMeridLoop] using
      (rweq_symm_trans_congr (p := suspMerid x) (q := Path.symm (suspMerid y)))
  have hCancelSymm :
      RwEq (Path.trans (Path.symm (Path.symm (suspMerid y))) (Path.symm (suspMerid x)))
        (Path.trans (suspMerid y) (Path.symm (suspMerid x))) := by
    simpa using
      (rweq_trans_congr_left (Path.symm (suspMerid x)) (rweq_ss (suspMerid y)))
  exact rweq_trans hSymmTrans hCancelSymm

/-- RwEq-first simplification: `(merid x ⬝ merid y⁻¹) ⬝ merid y` rewrites to `merid x`. -/
noncomputable def suspMeridLoop_simplify_right_rweq {X : Type u} (x y : X) :
    RwEq (Path.trans (suspMeridLoop x y) (suspMerid y)) (suspMerid x) := by
  have hAssoc :
      RwEq (Path.trans (suspMeridLoop x y) (suspMerid y))
        (Path.trans (suspMerid x)
          (Path.trans (Path.symm (suspMerid y)) (suspMerid y))) := by
    simpa [suspMeridLoop] using
      (rweq_tt (suspMerid x) (Path.symm (suspMerid y)) (suspMerid y))
  have hCancel :
      RwEq (Path.trans (suspMerid x)
          (Path.trans (Path.symm (suspMerid y)) (suspMerid y)))
        (Path.trans (suspMerid x) (Path.refl (suspSouth X))) :=
    rweq_trans_congr_right (suspMerid x) (rweq_cmpA_inv_left (suspMerid y))
  have hUnit :
      RwEq (Path.trans (suspMerid x) (Path.refl (suspSouth X))) (suspMerid x) :=
    rweq_cmpA_refl_right (suspMerid x)
  exact rweq_trans (rweq_trans hAssoc hCancel) hUnit

/-- Eq wrapper derived from `suspMeridLoop_simplify_right_rweq`. -/
theorem suspMeridLoop_simplify_right_toEq {X : Type u} (x y : X) :
    (Path.trans (suspMeridLoop x y) (suspMerid y)).toEq = (suspMerid x).toEq := by
  exact rweq_toEq (suspMeridLoop_simplify_right_rweq (X := X) x y)

/-- RwEq-first simplification: `merid x⁻¹ ⬝ (merid x ⬝ merid y⁻¹)` rewrites to `merid y⁻¹`. -/
noncomputable def suspMeridLoop_simplify_left_rweq {X : Type u} (x y : X) :
    RwEq (Path.trans (suspMeridInv x) (suspMeridLoop x y)) (Path.symm (suspMerid y)) := by
  have hAssoc :
      RwEq (Path.trans (suspMeridInv x) (suspMeridLoop x y))
        (Path.trans (Path.trans (suspMeridInv x) (suspMerid x)) (Path.symm (suspMerid y))) := by
    simpa [suspMeridInv, suspMeridLoop] using
      (rweq_symm (rweq_tt (Path.symm (suspMerid x)) (suspMerid x) (Path.symm (suspMerid y))))
  have hCancel :
      RwEq (Path.trans (Path.trans (suspMeridInv x) (suspMerid x)) (Path.symm (suspMerid y)))
        (Path.trans (Path.refl (suspSouth X)) (Path.symm (suspMerid y))) := by
    simpa [suspMeridInv] using
      (rweq_trans_congr_left (Path.symm (suspMerid y)) (suspMeridInv_cancel_rweq (X := X) x))
  have hUnit :
      RwEq (Path.trans (Path.refl (suspSouth X)) (Path.symm (suspMerid y)))
        (Path.symm (suspMerid y)) :=
    rweq_cmpA_refl_left (Path.symm (suspMerid y))
  exact rweq_trans (rweq_trans hAssoc hCancel) hUnit

/-- Eq wrapper derived from `suspMeridLoop_simplify_left_rweq`. -/
theorem suspMeridLoop_simplify_left_toEq {X : Type u} (x y : X) :
    (Path.trans (suspMeridInv x) (suspMeridLoop x y)).toEq = (Path.symm (suspMerid y)).toEq := by
  exact rweq_toEq (suspMeridLoop_simplify_left_rweq (X := X) x y)

/-- Round-trip: `merid(x) ⬝ merid(x)⁻¹` has trivial proof. -/
theorem suspMerid_cancel {X : Type u} (x : X) :
    (Path.trans (suspMerid x) (suspMeridInv x)).proof =
    (rfl : suspNorth X = suspNorth X) := by
  exact rweq_toEq (suspMeridLoop_self_rweq (X := X) x)

/-- Round-trip: `merid(x)⁻¹ ⬝ merid(x)` has trivial proof. -/
theorem suspMeridInv_cancel {X : Type u} (x : X) :
    (Path.trans (suspMeridInv x) (suspMerid x)).proof =
    (rfl : suspSouth X = suspSouth X) := by
  exact rweq_toEq (suspMeridInv_cancel_rweq (X := X) x)

/-! ## Functoriality of Suspension -/

/-- Suspension is functorial: a map `f : X → Y` induces `Σf : ΣX → ΣY`.
    On the pushout quotient, poles go to poles and meridians are re-glued
    through `f`. -/
noncomputable def suspFunctor {X Y : Type u} (f : X → Y) : Susp X → Susp Y :=
  Quot.lift
    (fun s => match s with
      | Sum.inl _ => suspNorth Y
      | Sum.inr _ => suspSouth Y)
    (fun a b r => by
      cases r with
      | glue c =>
        show suspNorth Y = suspSouth Y
        exact (suspMerid (f c)).proof)

/-- The suspension functor preserves the north pole. -/
theorem suspFunctor_north {X Y : Type u} (f : X → Y) :
    suspFunctor f (suspNorth X) = suspNorth Y := rfl

/-- The suspension functor preserves the south pole. -/
theorem suspFunctor_south {X Y : Type u} (f : X → Y) :
    suspFunctor f (suspSouth X) = suspSouth Y := rfl

/-! ## Transport on Suspension -/

/-- Transport along a meridian is trivial for constant families. -/
theorem susp_transport_merid_const {X : Type u} (D : Type u) (x : X) (d : D) :
    Path.transport (D := fun _ : Susp X => D) (suspMerid x) d = d := by
  simp [Path.transport_const]

/-- Transport along a meridian loop is trivial for constant families. -/
theorem susp_transport_meridLoop_const {X : Type u} (D : Type u) (x y : X) (d : D) :
    Path.transport (D := fun _ : Susp X => D) (suspMeridLoop x y) d = d := by
  simp [Path.transport_const]

/-! ## Double Suspension -/

/-- Double suspension ΣΣX. -/
abbrev DoubleSusp (X : Type u) : Type u := Susp (Susp X)

/-- Triple suspension ΣΣΣ X. -/
abbrev TripleSusp (X : Type u) : Type u := Susp (DoubleSusp X)

/-- Iterated suspension Σⁿ X. -/
noncomputable def iterSusp : Nat → Type u → Type u
  | 0 => id
  | Nat.succ n => fun X => Susp (iterSusp n X)

/-- Σ⁰ X = X. -/
theorem iterSusp_zero (X : Type u) : iterSusp 0 X = X := rfl

/-- Σ¹ X = Susp X. -/
theorem iterSusp_one (X : Type u) : iterSusp 1 X = Susp X := rfl

/-- Σ² X = DoubleSusp X. -/
theorem iterSusp_two (X : Type u) : iterSusp 2 X = DoubleSusp X := rfl

/-- Iterated suspension is functorial: `Σⁿ f`. -/
noncomputable def iterSuspFunctor {X Y : Type u} : (n : Nat) → (X → Y) → iterSusp n X → iterSusp n Y
  | 0 => fun f => f
  | Nat.succ n => fun f => suspFunctor (iterSuspFunctor n f)

/-! ## Euler Characteristic of Suspension -/

/-- The numbers of cells of a finite-dimensional CW complex. -/
@[ext] structure SuspCWData where
  /-- Number of cells of the original space X (by dimension). -/
  baseCells : Nat → Nat
  /-- A bound on the dimensions of the cells. -/
  baseDim : Nat
  /-- There are no cells above `baseDim`, so the sums over dimensions up to `baseDim` contain
  all cells. -/
  cells_above : ∀ k, baseDim < k → baseCells k = 0

/-- The suspension adds two 0-cells (poles) and shifts all other cells up by 1. -/
noncomputable def suspCWCellCount (base : SuspCWData) : Nat → Nat
  | 0 => 2  -- north and south poles
  | Nat.succ k => base.baseCells k

/-- Cell data of the suspension: the cells of `suspCWCellCount`, one dimension higher. -/
noncomputable def suspCW (base : SuspCWData) : SuspCWData where
  baseCells := suspCWCellCount base
  baseDim := base.baseDim + 1
  cells_above := fun k hk => by
    cases k with
    | zero => omega
    | succ k => exact base.cells_above k (by omega)

/-- Cell data of a point, the base of Σ(point): one vertex and no other cells.  The
suspension has two vertices and one edge, so it is an interval.  The circle is the
suspension of two points. -/
noncomputable def suspPointCW : SuspCWData where
  baseCells := fun k => if k = 0 then 1 else 0
  baseDim := 0
  cells_above := fun _ hk => if_neg (by omega)

/-- Alternating sum of the numbers of cells of dimension at most `n`. -/
def cellEuler (cells : Nat → Nat) : Nat → Int
  | 0 => cells 0
  | n + 1 => cellEuler cells n + (-1) ^ (n + 1) * cells (n + 1)

/-- The Euler characteristic of cell data, the alternating sum of all cells. -/
def SuspCWData.euler (c : SuspCWData) : Int := cellEuler c.baseCells c.baseDim

/-- The Euler characteristic doesn't depend on the bound `baseDim`: every larger bound gives
the same sum. -/
theorem SuspCWData.cellEuler_eq_euler (c : SuspCWData) {n : Nat} (hn : c.baseDim ≤ n) :
    cellEuler c.baseCells n = c.euler := by
  induction hn with
  | refl => rfl
  | @step n hn ih =>
      rw [cellEuler, ih, c.cells_above (n + 1) (Nat.lt_succ_of_le hn)]
      simp

/-- Euler characteristic of the suspension: χ(ΣX) = 2 - χ(X).  That this is the alternating
sum of the cells of the suspension is `suspCW_euler`. -/
noncomputable def suspEulerChar (baseEuler : Int) : Int := 2 - baseEuler

theorem cellEuler_susp (c : SuspCWData) (n : Nat) :
    cellEuler (suspCWCellCount c) (n + 1) = 2 - cellEuler c.baseCells n := by
  induction n with
  | zero => simp [cellEuler, suspCWCellCount]; omega
  | succ n ih =>
      rw [cellEuler, ih, cellEuler, suspCWCellCount, Int.pow_succ (-1) (n + 1),
        Int.mul_neg_one, Int.neg_mul]
      omega

/-- **χ(ΣX) = 2 - χ(X)** for cell counts: `suspCW` has two vertices and, for each cell of `c`,
one cell of the next dimension.  This is about the numbers only.  No connection between cell data
and the quotient type `Susp` is proved, and there is none in general: `Susp Bool` has one
element, while the cells of `suspCW (sphereCW 0)` have the alternating sum 0. -/
theorem suspCW_euler (c : SuspCWData) : (suspCW c).euler = suspEulerChar c.euler :=
  cellEuler_susp c c.baseDim

/-- χ(Σ(point)) = 1: the suspension of a point is an interval. -/
theorem susp_point_euler : suspEulerChar 1 = 1 := rfl

/-- χ(Σ(two points)) = χ(S¹) = 0. -/
theorem susp_twoPoints_euler : suspEulerChar 2 = 0 := rfl

/-- χ(Σ(S¹)) = χ(S²) = 2. -/
theorem susp_circle_euler : suspEulerChar 0 = 2 := rfl

/-! ## Connectivity of Suspension -/

/-- `IsConnectedAt k X` says that `X` is `(k-2)`-connected.  Every type is
`(-2)`-connected, and a type is `(n+1)`-connected if it is inhabited and its identity types
are `n`-connected (HoTT Book, Exercise 7.6).  So `IsConnectedAt 1` means inhabited, and
`IsConnectedAt 2` inhabited with all points equal. -/
def IsConnectedAt : Nat → Type u → Prop
  | 0, _ => True
  | k + 1, X => Nonempty X ∧ ∀ x y : X, IsConnectedAt k (ULift.{u} (PLift (x = y)))

/-- An inhabited type with all points equal is connected at every level, because its
identity types are again of this kind. -/
theorem isConnectedAt_of_eq (k : Nat) :
    ∀ {X : Type u} (x : X), (∀ y, y = x) → IsConnectedAt k X := by
  induction k with
  | zero => exact fun _ _ => trivial
  | succ k ih =>
      exact fun x h => ⟨⟨x⟩, fun y z =>
        ih ⟨⟨(h y).trans (h z).symm⟩⟩ fun _ => rfl⟩

/-- A 0-connected type is inhabited with all points equal, and conversely. -/
theorem isConnectedAt_two_iff (X : Type u) :
    IsConnectedAt 2 X ↔ ∃ x : X, ∀ y, y = x := by
  refine ⟨fun ⟨⟨x⟩, h⟩ => ⟨x, fun y => ?_⟩, fun ⟨x, h⟩ => isConnectedAt_of_eq 2 x h⟩
  obtain ⟨⟨⟨e⟩⟩, _⟩ := h y x
  exact e.down

/-- The suspension of an inhabited type has one point. -/
theorem susp_eq_north {X : Type u} (x : X) (s : Susp X) : s = suspNorth X := by
  induction s using Quot.ind with
  | mk s =>
    cases s with
    | inl _ => rfl
    | inr _ => exact (suspMerid x).proof.symm

/-- **If `X` is `n`-connected, then `ΣX` is `(n+1)`-connected**, for `n ≥ -2`.

The theorem is weaker than the topological one.  For these types without higher paths,
the suspension of any inhabited `X` is connected at every level. -/
theorem susp_isConnectedAt {k : Nat} {X : Type u} (h : IsConnectedAt k X) :
    IsConnectedAt (k + 1) (Susp X) := by
  cases k with
  | zero => exact ⟨⟨suspNorth X⟩, fun _ _ => trivial⟩
  | succ k => exact h.1.elim fun x => isConnectedAt_of_eq _ (suspNorth X) (susp_eq_north x)

/-- The suspension of the empty type is not 0-connected: its poles differ. -/
theorem susp_empty_not_connected : ¬ IsConnectedAt 2 (Susp PEmpty.{u + 1}) := by
  rw [isConnectedAt_two_iff]
  rintro ⟨s, h⟩
  let side : Susp PEmpty.{u + 1} → Bool :=
    Quot.lift (fun s => match s with | Sum.inl _ => true | Sum.inr _ => false)
      (fun a b r => by cases r with | glue c => exact c.elim)
  exact Bool.noConfusion
    (_root_.congrArg side ((h (suspNorth PEmpty)).trans (h (suspSouth PEmpty)).symm))

/-- A number `n ≥ 0` for which `X` is `n`-connected. -/
structure SuspConnectivity (X : Type u) where
  /-- The number `n`. -/
  baseConnectivity : Nat
  /-- `X` is `n`-connected. -/
  base_isConnected : IsConnectedAt (baseConnectivity + 2) X

/-- The connectivity of ΣX is one more. -/
def SuspConnectivity.suspConnectivity {X : Type u} (c : SuspConnectivity X) : Nat :=
  c.baseConnectivity + 1

/-- ΣX has the connectivity `suspConnectivity`. -/
theorem SuspConnectivity.susp_isConnected {X : Type u} (c : SuspConnectivity X) :
    IsConnectedAt (c.suspConnectivity + 2) (Susp X) :=
  susp_isConnectedAt c.base_isConnected

/-- The connectivity `0` of a 0-connected type. -/
def susp0Connected (X : Type u) (h : IsConnectedAt 2 X) : SuspConnectivity X where
  baseConnectivity := 0
  base_isConnected := h

/-- The suspension of a 0-connected type is 1-connected, by
`SuspConnectivity.susp_isConnected`. -/
theorem suspConnectivity_value (X : Type u) (h : IsConnectedAt 2 X) :
    (susp0Connected X h).suspConnectivity = 1 := rfl

/-! ## Path Coherence Witnesses -/

/-- Path coherence: north pole is in the suspension. -/
noncomputable def suspNorth_ofEq (X : Type u) :
    Path (suspNorth X) (suspNorth X) :=
  Path.stepChain rfl

/-- Path coherence: south pole is in the suspension. -/
noncomputable def suspSouth_ofEq (X : Type u) :
    Path (suspSouth X) (suspSouth X) :=
  Path.stepChain rfl

/-- Path coherence: two meridians through the same point are equal. -/
noncomputable def suspMerid_eq (x : X) :
    Path (suspMerid x) (suspMerid x) :=
  Path.refl (suspMerid x)

/-- The meridian symm-trans cancellation at the proof level. -/
theorem suspMerid_symm_trans_proof (x : X) :
    (Path.trans (Path.symm (suspMerid x)) (suspMerid x)).proof =
    (rfl : suspSouth X = suspSouth X) := by
  exact rweq_toEq (suspMeridInv_cancel_rweq (X := X) x)

/-- Eq wrapper derived from `suspMeridLoop_symm_rweq`. -/
theorem suspMeridLoop_symm_toEq (x y : X) :
    (Path.symm (suspMeridLoop x y)).toEq = (suspMeridLoop y x).toEq := by
  exact rweq_toEq (suspMeridLoop_symm_rweq (X := X) x y)

/-! ## Cells of products and spheres -/

/-- The dimension of the product of a cell of dimension `dimX` and one of dimension
`dimY`.  These are the cells of the smash product away from the base point; the smash
product itself is not constructed here. -/
noncomputable def productCellDim (dimX dimY : Nat) : Nat := dimX + dimY

/-- The cell structure of the sphere `Sⁿ` with two cells in each dimension up to `n`. -/
noncomputable def sphereCW (n : Nat) : SuspCWData where
  baseCells := fun k => if k ≤ n then 2 else 0
  baseDim := n
  cells_above := fun _ hk => if_neg (by omega)

/-- `Σ(Sⁿ)` has the cells and the dimension of `Sⁿ⁺¹`.  For the quotient types, the iterated
suspensions of two points are compared in `SuspensionDeep.sigmaPowS0_eq_sphereN`. -/
theorem susp_sphere_dim (n : Nat) : suspCW (sphereCW n) = sphereCW (n + 1) := by
  have h : suspCWCellCount (sphereCW n) = fun k => if k ≤ n + 1 then 2 else 0 := by
    funext k
    cases k with
    | zero => rfl
    | succ k => simp [suspCWCellCount, sphereCW]
  exact SuspCWData.ext h rfl

end CompPath
end Path
end ComputationalPaths
