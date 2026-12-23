/-
# Derived Sheaves via Computational Paths

This module sketches derived categories of sheaves in the computational paths
style. We introduce sheaves of abelian groups with restriction along paths, sheaf complexes,
resolutions, derived pushforward/pullback functors, Grothendieck
duality data, proper base change structures, and the projection formula.

## Main results

- `mul_diff_sq_iff`: when multiplications by integers form a complex
- `Resolution.augmentation_eq_iff`: the homology in degree 0 of a resolution of `F` is `F`
- `parityResolution`: a resolution of the integers modulo 2
- `doubling_not_resolution`: a complex with the same homology in degree 0 that isn't a
  resolution
- `SheafComplexIso.cycle_iff`: isomorphisms preserve and reflect cycles

The derived functors are only recorded as data.

## References

- Hartshorne, "Residues and Duality"
- Kashiwara–Schapira, "Sheaves on Manifolds"
-/

import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Path.Algebra.GroupStructures
import ComputationalPaths.Path.Algebra.GrothendieckDuality
import ComputationalPaths.Path.Topology.EilenbergMacLanePostnikov

namespace ComputationalPaths
namespace Path
namespace Topology
namespace DerivedSheaves

open ComputationalPaths.GrothendieckDuality
open EilenbergMacLanePostnikov (AbelianGroupData)

universe u

/-! ## Spaces and Sheaves -/

/-- A topological space with a chosen base point for global sections. -/
structure SheafSpace where
  carrier : Type u
  base : carrier

/-- A map of spaces preserving the base point up to a path. -/
structure SpaceMap (X Y : SheafSpace.{u}) where
  map : X.carrier → Y.carrier
  map_base : Path (map X.base) Y.base

/-! ### Abelian groups -/

/-- Cancellation in an abelian group. -/
theorem add_left_cancel {A : Type u} (G : AbelianGroupData A) {a b c : A}
    (h : G.add a b = G.add a c) : b = c := by
  have h1 := _root_.congrArg (G.add (G.neg a)) h
  rwa [← G.add_assoc, ← G.add_assoc, G.neg_add, G.zero_add, G.zero_add] at h1

/-- An additive map preserves zero. -/
theorem additive_zero {A : Type u} {B : Type u} (G : AbelianGroupData A)
    (H : AbelianGroupData B) (f : A → B) (hf : ∀ a b, f (G.add a b) = H.add (f a) (f b)) :
    f G.zero = H.zero := by
  apply add_left_cancel H (a := f G.zero)
  rw [← hf, G.add_zero, H.add_zero]

/-- The integers. -/
def intGroup : AbelianGroupData Int where
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_neg := Int.add_right_neg
  neg_add := Int.add_left_neg

/-- The integers modulo 2. -/
def parityGroup : AbelianGroupData Bool where
  zero := false
  add := xor
  neg := fun a => a
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_zero := by decide
  add_neg := by decide
  neg_add := by decide

/-! ### Sheaves -/

/-- A sheaf of abelian groups with restriction along computational paths. -/
structure DSheaf (X : SheafSpace.{u}) where
  sections : X.carrier → Type u
  /-- The sections form an abelian group. -/
  group : (x : X.carrier) → AbelianGroupData (sections x)
  res : {x y : X.carrier} → Path x y → sections x → sections y
  res_refl : ∀ (x : X.carrier) (s : sections x), Path (res (Path.refl x) s) s
  res_trans :
    ∀ {x y z : X.carrier} (p : Path x y) (q : Path y z) (s : sections x),
      Path (res (Path.trans p q) s) (res q (res p s))
  /-- Restriction is additive. -/
  res_add : ∀ {x y : X.carrier} (p : Path x y) (s t : sections x),
    Path (res p ((group x).add s t)) ((group y).add (res p s) (res p t))

/-- The zero section. -/
def DSheaf.zero {X : SheafSpace.{u}} (F : DSheaf X) (x : X.carrier) : F.sections x :=
  (F.group x).zero

/-- The sum of two sections. -/
def DSheaf.add {X : SheafSpace.{u}} (F : DSheaf X) {x : X.carrier} (s t : F.sections x) :
    F.sections x :=
  (F.group x).add s t

/-- Restriction preserves zero. -/
noncomputable def DSheaf.res_zero {X : SheafSpace.{u}} (F : DSheaf X) {x y : X.carrier}
    (p : Path x y) : Path (F.res p (F.zero x)) (F.zero y) :=
  Path.stepChain (additive_zero (F.group x) (F.group y) (F.res p)
    (fun s t => (F.res_add p s t).toEq))

/-- A morphism of sheaves. -/
structure DSheafMorphism {X : SheafSpace.{u}} (F G : DSheaf X) where
  map : (x : X.carrier) → F.sections x → G.sections x
  /-- It is additive. -/
  map_add : ∀ (x : X.carrier) (s t : F.sections x),
    Path (map x (F.add s t)) (G.add (map x s) (map x t))
  naturality :
    ∀ {x y : X.carrier} (p : Path x y) (s : F.sections x),
      Path (G.res p (map x s)) (map y (F.res p s))

/-- A morphism preserves zero. -/
noncomputable def DSheafMorphism.map_zero {X : SheafSpace.{u}} {F G : DSheaf X}
    (f : DSheafMorphism F G) (x : X.carrier) : Path (f.map x (F.zero x)) (G.zero x) :=
  Path.stepChain (additive_zero (F.group x) (G.group x) (f.map x)
    (fun s t => (f.map_add x s t).toEq))

/-- Identity morphism of a sheaf. -/
noncomputable def DSheafMorphism.id {X : SheafSpace.{u}} (F : DSheaf X) : DSheafMorphism F F where
  map := fun _ s => s
  map_add := fun _ _ _ => Path.refl _
  naturality := fun _ _ => Path.refl _

/-! ## Sheaf Complexes -/

/-- A chain complex of sheaves, with equations on global sections. -/
structure SheafComplex (X : SheafSpace.{u}) where
  obj : Nat → DSheaf X
  diff : (n : Nat) → DSheafMorphism (obj (n + 1)) (obj n)
  diff_sq :
    ∀ (n : Nat) (s : (obj (n + 2)).sections X.base),
      (diff n).map X.base ((diff (n + 1)).map X.base s) = (obj n).zero X.base
  diff_zero :
    ∀ (n : Nat),
      (diff n).map X.base ((obj (n + 1)).zero X.base) = (obj n).zero X.base

/-- The same group, as an instance of `AddCommGroup`. -/
abbrev toAddCommGroup {A : Type u} (G : AbelianGroupData A) : AddCommGroup A where
  zero := G.zero
  add := G.add
  neg := G.neg
  add_assoc := G.add_assoc
  add_comm := G.add_comm
  zero_add := G.zero_add
  add_zero := G.add_zero
  neg_add_cancel := G.neg_add
  nsmul := @nsmulRec A ⟨G.zero⟩ ⟨G.add⟩
  zsmul := @zsmulRec A ⟨G.zero⟩ ⟨G.add⟩ ⟨G.neg⟩ (@nsmulRec A ⟨G.zero⟩ ⟨G.add⟩)

/-- The underlying chain complex of global sections. -/
noncomputable def SheafComplex.toChainComplex {X : SheafSpace.{u}} (C : SheafComplex X) :
    GrothendieckDuality.ChainComplex.{u} :=
  letI := fun n => toAddCommGroup ((C.obj n).group X.base)
  { obj := fun n => (C.obj n).sections X.base
    diff := fun n => AddMonoidHom.mk' ((C.diff n).map X.base)
      (fun s t => ((C.diff n).map_add X.base s t).toEq)
    diff_sq := fun n s => C.diff_sq n s }

/-- A map of sheaf complexes. -/
structure SheafComplexMap {X : SheafSpace.{u}} (C D : SheafComplex X) where
  map : (n : Nat) → DSheafMorphism (C.obj n) (D.obj n)
  comm :
    ∀ (n : Nat) (s : (C.obj (n + 1)).sections X.base),
      (D.diff n).map X.base ((map (n + 1)).map X.base s) =
        (map n).map X.base ((C.diff n).map X.base s)

/-- Identity map of a sheaf complex. -/
noncomputable def SheafComplexMap.id {X : SheafSpace.{u}} (C : SheafComplex X) :
    SheafComplexMap C C where
  map := fun n => DSheafMorphism.id (C.obj n)
  comm := fun _ _ => rfl

/-! ## Resolutions -/

/-- A resolution of a sheaf: a complex that is exact, except that its homology in degree
0 is the sheaf.  All conditions are about global sections. -/
structure Resolution {X : SheafSpace.{u}} (F : DSheaf X) where
  /-- The complex. -/
  complex : SheafComplex X
  /-- The augmentation. -/
  augmentation : DSheafMorphism (complex.obj 0) F
  /-- The augmentation is surjective. -/
  surjective : ∀ s : F.sections X.base, ∃ t, augmentation.map X.base t = s
  /-- Its kernel consists of the boundaries. -/
  exact_zero : ∀ s, augmentation.map X.base s = F.zero X.base ↔
    ∃ t, (complex.diff 0).map X.base t = s
  /-- In higher degrees every cycle is a boundary. -/
  exact_succ : ∀ n s, (complex.diff n).map X.base s = (complex.obj n).zero X.base →
    ∃ t, (complex.diff (n + 1)).map X.base t = s

/-- The homology of a resolution in degree 0 is the sheaf: two chains have the same
augmentation exactly when they differ by a boundary, and by `surjective` every section
is an augmentation. -/
theorem Resolution.augmentation_eq_iff {X : SheafSpace.{u}} {F : DSheaf X}
    (R : Resolution F) (s t : (R.complex.obj 0).sections X.base) :
    R.augmentation.map X.base s = R.augmentation.map X.base t ↔
      ∃ b, s = (R.complex.obj 0).add t ((R.complex.diff 0).map X.base b) := by
  constructor
  · intro h
    let G := (R.complex.obj 0).group X.base
    have h1 : s = G.add t (G.add (G.neg t) s) := by
      rw [← G.add_assoc, G.add_neg, G.zero_add]
    have h2 : R.augmentation.map X.base (G.add (G.neg t) s) = F.zero X.base := by
      apply add_left_cancel (F.group X.base) (a := R.augmentation.map X.base t)
      have h3 := (R.augmentation.map_add X.base t (G.add (G.neg t) s)).toEq
      have h4 : (R.complex.obj 0).add t (G.add (G.neg t) s) = s := h1.symm
      rw [h4, h] at h3
      exact h3.symm.trans ((F.group X.base).add_zero _).symm
    obtain ⟨b, hb⟩ := (R.exact_zero _).1 h2
    exact ⟨b, by rw [hb]; exact h1⟩
  · rintro ⟨b, rfl⟩
    rw [(R.augmentation.map_add X.base t _).toEq, (R.exact_zero _).2 ⟨b, rfl⟩]
    exact (F.group X.base).add_zero _

/-! ## Complexes on a point -/

/-- The point. -/
noncomputable def pointSpace : SheafSpace.{0} where
  carrier := Unit
  base := ()

/-- A constant sheaf. -/
noncomputable def constantSheaf (X : SheafSpace.{0}) (A : Type) (G : AbelianGroupData A) :
    DSheaf X where
  sections := fun _ => A
  group := fun _ => G
  res := fun _ s => s
  res_refl := fun _ _ => Path.refl _
  res_trans := fun _ _ _ => Path.refl _
  res_add := fun _ _ _ => Path.refl _

/-- Multiplication by an integer, on the constant sheaf of integers. -/
noncomputable def mulMorphism (X : SheafSpace.{0}) (c : Int) :
    DSheafMorphism (constantSheaf X Int intGroup) (constantSheaf X Int intGroup) where
  map := fun _ (s : Int) => c * s
  map_add := fun _ (s t : Int) => Path.stepChain (Int.mul_add c s t)
  naturality := fun _ _ => Path.refl _

/-- The complex of integers whose differentials are multiplications by `c n`. -/
noncomputable def mulComplex (c : Nat → Int) (h : ∀ n, c n * c (n + 1) = 0) :
    SheafComplex pointSpace where
  obj := fun _ => constantSheaf pointSpace Int intGroup
  diff := fun n => mulMorphism pointSpace (c n)
  diff_sq := fun n (s : Int) => by
    show c n * (c (n + 1) * s) = 0
    rw [← Int.mul_assoc, h, Int.zero_mul]
  diff_zero := fun n => Int.mul_zero (c n)

/-- The condition is necessary: the square of the differential is zero only if the
products of consecutive factors are. -/
theorem mul_diff_sq_iff (c : Nat → Int) :
    (∀ (n : Nat) (s : Int), c n * (c (n + 1) * s) = 0) ↔ ∀ n, c n * c (n + 1) = 0 := by
  constructor
  · intro h n
    have h1 := h n 1
    rwa [Int.mul_one] at h1
  · intro h n s
    rw [← Int.mul_assoc, h, Int.zero_mul]

/-- The factors `2, 0, 2, 0, …`. -/
def doubling (n : Nat) : Int :=
  if n % 2 = 0 then 2 else 0

/-- The factors `2, 0, 1, 0, 1, 0, …`. -/
def resolving (n : Nat) : Int :=
  if n = 0 then 2 else if n % 2 = 0 then 1 else 0

/-- Consecutive factors `2, 0, 2, 0, …` have product 0. -/
theorem doubling_sq (n : Nat) : doubling n * doubling (n + 1) = 0 := by
  unfold doubling
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [if_neg (show ¬ (n + 1) % 2 = 0 by omega), Int.mul_zero]
  · rw [if_neg (show ¬ n % 2 = 0 by omega), Int.zero_mul]

/-- Consecutive factors `2, 0, 1, 0, …` have product 0. -/
theorem resolving_sq (n : Nat) : resolving n * resolving (n + 1) = 0 := by
  unfold resolving
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [if_neg (show ¬ (n + 1) = 0 by omega), if_neg (show ¬ (n + 1) % 2 = 0 by omega),
      Int.mul_zero]
  · rw [if_neg (show ¬ n = 0 by omega), if_neg (show ¬ n % 2 = 0 by omega), Int.zero_mul]

/-- In the complex `2, 0, 2, 0, …` the boundaries of degree 0 are the even integers. -/
theorem doubling_boundary_iff (x : Int) :
    (∃ t, ((mulComplex doubling doubling_sq).toChainComplex.diff 0 t : Int) = x) ↔
      x % 2 = 0 := by
  constructor
  · rintro ⟨t, h⟩
    change Int at t
    have h1 : 2 * t = x := h
    omega
  · intro h
    refine ⟨(x / 2 : Int), ?_⟩
    have h1 : 2 * (x / 2) = x := by omega
    exact h1

/-- Reduction modulo 2. -/
noncomputable def parityMorphism :
    DSheafMorphism (constantSheaf pointSpace Int intGroup)
      (constantSheaf pointSpace Bool parityGroup) where
  map := fun _ (s : Int) => decide (s % 2 = 1)
  map_add := fun _ (s t : Int) => Path.stepChain (by
    show decide ((s + t) % 2 = 1) = xor (decide (s % 2 = 1)) (decide (t % 2 = 1))
    rcases (show s % 2 = 0 ∨ s % 2 = 1 by omega) with hs | hs <;>
      rcases (show t % 2 = 0 ∨ t % 2 = 1 by omega) with ht | ht <;>
      rw [Int.add_emod, hs, ht] <;> decide)
  naturality := fun _ _ => Path.refl _

/-- The complex `2, 0, 1, 0, 1, …` resolves the integers modulo 2. -/
noncomputable def parityResolution : Resolution (constantSheaf pointSpace Bool parityGroup) where
  complex := mulComplex resolving resolving_sq
  augmentation := parityMorphism
  surjective := by
    intro s
    cases s with
    | false => exact ⟨(0 : Int), rfl⟩
    | true => exact ⟨(1 : Int), rfl⟩
  exact_zero := by
    intro s
    change Int at s
    show decide (s % 2 = 1) = false ↔ ∃ t : Int, 2 * t = s
    rw [decide_eq_false_iff_not]
    constructor
    · intro h
      exact ⟨s / 2, by omega⟩
    · rintro ⟨t, h⟩
      omega
  exact_succ := by
    intro n s h
    change Int at s
    have h1 : resolving n * s = 0 := h
    show ∃ t : Int, resolving (n + 1) * t = s
    unfold resolving at h1 ⊢
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · refine ⟨0, ?_⟩
      by_cases h0 : n = 0
      · rw [if_pos h0] at h1
        omega
      · rw [if_neg h0, if_pos hn] at h1
        omega
    · refine ⟨s, ?_⟩
      rw [if_neg (show ¬ n + 1 = 0 by omega), if_pos (show (n + 1) % 2 = 0 by omega)]
      omega

/-- The complex `2, 0, 2, 0, …` has the same homology in degree 0, but it is not a
resolution: 1 is a cycle of degree 2 and not a boundary. -/
theorem doubling_not_resolution (F : DSheaf pointSpace) :
    ¬ ∃ R : Resolution F, R.complex = mulComplex doubling doubling_sq := by
  rintro ⟨R, h⟩
  have hs := R.exact_succ
  rw [h] at hs
  obtain ⟨t, ht⟩ := hs 1 (1 : Int) (show (0 : Int) * 1 = 0 by decide)
  change Int at t
  have h1 : 2 * t = 1 := ht
  omega

/-! ## Derived Functors -/

/-- Functorial data on sheaf complexes. -/
structure DerivedFunctorData (X Y : SheafSpace.{u}) where
  mapObj : SheafComplex X → SheafComplex Y
  mapMor :
    {C D : SheafComplex X} → SheafComplexMap C D → SheafComplexMap (mapObj C) (mapObj D)
  map_id : ∀ (C : SheafComplex X), mapMor (SheafComplexMap.id C) = SheafComplexMap.id (mapObj C)

/-- A derived pushforward functor. -/
structure DerivedPushforward {X Y : SheafSpace.{u}} (f : SpaceMap X Y) where
  functor : DerivedFunctorData X Y

/-- A derived pullback functor. -/
structure DerivedPullback {X Y : SheafSpace.{u}} (f : SpaceMap X Y) where
  functor : DerivedFunctorData Y X

/-! ## Grothendieck Duality for Sheaves -/

/-- Grothendieck duality data for sheaves along a map of spaces: an adjunction. -/
structure GrothendieckDualitySheaves {X Y : SheafSpace.{u}} (f : SpaceMap X Y) where
  pushforward : DerivedPushforward f
  pullback : DerivedPullback f
  dualizing : SheafComplex Y
  unit :
    ∀ (C : SheafComplex X),
      SheafComplexMap C (pullback.functor.mapObj (pushforward.functor.mapObj C))
  counit :
    ∀ (D : SheafComplex Y),
      SheafComplexMap (pushforward.functor.mapObj (pullback.functor.mapObj D)) D
  /-- The first triangle identity. -/
  triangle_left :
    ∀ (C : SheafComplex X) (n : Nat) (s),
      ((counit (pushforward.functor.mapObj C)).map n).map Y.base
        (((pushforward.functor.mapMor (unit C)).map n).map Y.base s) = s
  /-- The second triangle identity. -/
  triangle_right :
    ∀ (D : SheafComplex Y) (n : Nat) (s),
      ((pullback.functor.mapMor (counit D)).map n).map X.base
        (((unit (pullback.functor.mapObj D)).map n).map X.base s) = s

/-! ## Isomorphisms -/

/-- An isomorphism of complexes on global sections. -/
structure SheafComplexIso {X : SheafSpace.{u}} (C D : SheafComplex X) where
  /-- The map. -/
  hom : SheafComplexMap C D
  /-- Its inverse. -/
  inv : SheafComplexMap D C
  /-- The inverse is a left inverse. -/
  hom_inv : ∀ n s, Path ((inv.map n).map X.base ((hom.map n).map X.base s)) s
  /-- The inverse is a right inverse. -/
  inv_hom : ∀ n s, Path ((hom.map n).map X.base ((inv.map n).map X.base s)) s

/-- Isomorphisms preserve and reflect cycles. -/
theorem SheafComplexIso.cycle_iff {X : SheafSpace.{u}} {C D : SheafComplex X}
    (e : SheafComplexIso C D) (n : Nat) (s : (C.obj (n + 1)).sections X.base) :
    (C.diff n).map X.base s = (C.obj n).zero X.base ↔
      (D.diff n).map X.base ((e.hom.map (n + 1)).map X.base s) = (D.obj n).zero X.base := by
  constructor
  · intro h
    rw [e.hom.comm, h]
    exact ((e.hom.map n).map_zero X.base).toEq
  · intro h
    have h1 := e.inv.comm n ((e.hom.map (n + 1)).map X.base s)
    rw [(e.hom_inv (n + 1) s).toEq, h, ((e.inv.map n).map_zero X.base).toEq] at h1
    exact h1

/-- The integer complexes with factors `2, 0, 2, 0, …` and `2, 0, 1, 0, …` are not
isomorphic. -/
theorem doubling_not_iso_resolving :
    ¬ Nonempty (SheafComplexIso (mulComplex doubling doubling_sq)
      (mulComplex resolving resolving_sq)) := by
  rintro ⟨e⟩
  let f : Int → Int := (e.hom.map 2).map pointSpace.base
  let g : Int → Int := (e.inv.map 2).map pointSpace.base
  let g' : Int → Int := (e.inv.map 3).map pointSpace.base
  have h1 : ∀ s : Int, 2 * g' s = g (1 * s) := e.inv.comm 2
  have h2 : g (f 1) = 1 := (e.hom_inv 2 (1 : Int)).toEq
  have h3 := h1 (f 1)
  rw [Int.one_mul, h2] at h3
  omega

/-! ## Proper Base Change -/

/-- A commutative square of spaces. -/
structure BaseChangeSquare (X Y X' Y' : SheafSpace.{u}) where
  f : SpaceMap X Y
  g : SpaceMap X' Y'
  p : SpaceMap X' X
  q : SpaceMap Y' Y
  /-- The square commutes. -/
  comm : ∀ x, Path (f.map (p.map x)) (q.map (g.map x))

/-- Proper base change structure for derived functors. -/
structure ProperBaseChange {X Y X' Y' : SheafSpace.{u}}
    (sq : BaseChangeSquare X Y X' Y') where
  pushforward_f : DerivedPushforward sq.f
  pullback_q : DerivedPullback sq.q
  pushforward_g : DerivedPushforward sq.g
  pullback_p : DerivedPullback sq.p
  /-- The base change isomorphism `q^* f_* C ≅ g_* p^* C`. -/
  iso : ∀ C : SheafComplex X,
    SheafComplexIso (pullback_q.functor.mapObj (pushforward_f.functor.mapObj C))
      (pushforward_g.functor.mapObj (pullback_p.functor.mapObj C))

/-! ## Projection Formula -/

/-- Tensor structure on sheaf complexes. -/
structure TensorStructure (X : SheafSpace.{u}) where
  tensor : SheafComplex X → SheafComplex X → SheafComplex X
  unit : SheafComplex X
  /-- The unit law. -/
  unit_left : ∀ C, SheafComplexIso (tensor unit C) C

/-- Projection formula for derived pushforward. -/
structure ProjectionFormula {X Y : SheafSpace.{u}} (f : SpaceMap X Y) where
  pushforward : DerivedPushforward f
  pullback : DerivedPullback f
  tensorX : TensorStructure X
  tensorY : TensorStructure Y
  /-- The isomorphism `f_* (C ⊗ f^* D) ≅ f_* C ⊗ D`. -/
  iso : ∀ (C : SheafComplex X) (D : SheafComplex Y),
    SheafComplexIso (pushforward.functor.mapObj (tensorX.tensor C (pullback.functor.mapObj D)))
      (tensorY.tensor (pushforward.functor.mapObj C) D)

end DerivedSheaves
end Topology
end Path
end ComputationalPaths
