/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.FundamentalGroup
import ComputationalPaths.Path.Algebra.GroupStructures
import Mathlib.Data.ZMod.Basic

/-!
# Quotient Constructions on Path Algebras

This module formalizes quotient constructions on fundamental groups: group
homomorphisms, kernel, and the first isomorphism theorem.

The genuine loop quotient `π₁(A, a)` has one element for every `A`, so for those
groups each statement is about one-element groups.  The same constructions are
therefore given for any `StrictGroup`, with the fundamental groups as a special
case, and worked out for reduction of the integers mod 3.

## Key Results

- `PiOneHom`: group homomorphisms of π₁
- `PiOneHom.map_id`: preserves identity
- `PiOneHom.map_inv`: preserves inverses
- `PiOneHom.kernelNormal`: kernel is a normal subgroup
- `KernelQuot`: quotient by the kernel
- `firstIsoTheorem`: injectivity of the first iso map
- `GroupKernelQuot.group`: the quotient of any strict group by a kernel is a group
- `GroupKernelQuot.isoMap_injective`, `GroupKernelQuot.isoMap_range`: the first
  isomorphism theorem for strict groups
- `mod3_kernel_iff`, `mod3_proj_eq_iff`: the kernel and the cosets of ℤ → ℤ/3

## References

- Lang, "Algebra"
-/

set_option maxHeartbeats 400000

namespace ComputationalPaths
namespace Path
namespace PathAlgebraQuotient

universe u

variable {A B : Type u}

/-! ## Normal subgroups of π₁ -/

/-- A normal subgroup of π₁(A, a). -/
structure NormalSubgroup (A : Type u) (a : A) where
  mem : π₁(A, a) → Prop
  mem_id : mem PiOne.id
  mem_mul : ∀ {x y}, mem x → mem y → mem (PiOne.mul x y)
  mem_inv : ∀ {x}, mem x → mem (PiOne.inv x)
  mem_conj : ∀ (g : π₁(A, a)) {n}, mem n →
    mem (PiOne.mul (PiOne.mul g n) (PiOne.inv g))

/-! ## Group homomorphisms -/

/-- A group homomorphism between fundamental groups. -/
structure PiOneHom (A : Type u) (a : A) (B : Type u) (b : B) where
  toFun : π₁(A, a) → π₁(B, b)
  map_mul : ∀ x y, toFun (PiOne.mul x y) = PiOne.mul (toFun x) (toFun y)

namespace PiOneHom

variable {a : A} {b : B}

/-- A homomorphism preserves the identity. -/
theorem map_id (f : PiOneHom A a B b) : f.toFun PiOne.id = PiOne.id := by
  have h := f.map_mul PiOne.id PiOne.id
  have h2 : PiOne.mul PiOne.id PiOne.id = (PiOne.id : π₁(A, a)) := PiOne.id_mul _
  rw [h2] at h
  -- h : f(id) = f(id) * f(id)
  have h3 : PiOne.mul (f.toFun PiOne.id) (PiOne.inv (f.toFun PiOne.id)) =
    PiOne.mul (PiOne.mul (f.toFun PiOne.id) (f.toFun PiOne.id))
      (PiOne.inv (f.toFun PiOne.id)) := by rw [← h]
  rw [PiOne.mul_right_inv, PiOne.mul_assoc, PiOne.mul_right_inv, PiOne.mul_id] at h3
  exact h3.symm

/-- A homomorphism preserves inverses. -/
theorem map_inv (f : PiOneHom A a B b) (x : π₁(A, a)) :
    f.toFun (PiOne.inv x) = PiOne.inv (f.toFun x) := by
  have h1 : PiOne.mul (PiOne.inv x) x = (PiOne.id : π₁(A, a)) := by simp
  have h2 : f.toFun (PiOne.mul (PiOne.inv x) x) = f.toFun PiOne.id := by
    rw [h1]
  rw [f.map_mul] at h2
  rw [f.map_id] at h2
  -- h2 : f(x⁻¹) * f(x) = id
  calc f.toFun (PiOne.inv x)
      = PiOne.mul (f.toFun (PiOne.inv x)) PiOne.id := by simp
    _ = PiOne.mul (f.toFun (PiOne.inv x))
          (PiOne.mul (f.toFun x) (PiOne.inv (f.toFun x))) := by simp
    _ = PiOne.mul (PiOne.mul (f.toFun (PiOne.inv x)) (f.toFun x))
          (PiOne.inv (f.toFun x)) := by rw [PiOne.mul_assoc]
    _ = PiOne.mul PiOne.id (PiOne.inv (f.toFun x)) := by rw [h2]
    _ = PiOne.inv (f.toFun x) := by simp

/-- The kernel of a homomorphism. -/
noncomputable def kernel (f : PiOneHom A a B b) (x : π₁(A, a)) : Prop :=
  f.toFun x = PiOne.id

theorem kernel_id (f : PiOneHom A a B b) : f.kernel PiOne.id := f.map_id

theorem kernel_mul (f : PiOneHom A a B b) {x y : π₁(A, a)}
    (hx : f.kernel x) (hy : f.kernel y) :
    f.kernel (PiOne.mul x y) := by
  unfold kernel
  rw [f.map_mul, hx, hy]; simp

theorem kernel_inv (f : PiOneHom A a B b) {x : π₁(A, a)}
    (hx : f.kernel x) :
    f.kernel (PiOne.inv x) := by
  unfold kernel
  rw [f.map_inv, hx]
  exact LoopQuot.inv_id

/-- The kernel is a normal subgroup. -/
noncomputable def kernelNormal (f : PiOneHom A a B b) : NormalSubgroup A a where
  mem := f.kernel
  mem_id := f.kernel_id
  mem_mul := fun hx hy => f.kernel_mul hx hy
  mem_inv := fun hx => f.kernel_inv hx
  mem_conj := by
    intro g n hn
    unfold kernel
    rw [f.map_mul, f.map_mul, f.map_inv, hn]; simp

end PiOneHom

/-! ## Quotient by kernel -/

/-- Two elements are in the same kernel coset. -/
noncomputable def kernelCoset {a : A} {b : B} (f : PiOneHom A a B b)
    (x y : π₁(A, a)) : Prop :=
  f.toFun x = f.toFun y

/-- The quotient of π₁ by the kernel. -/
noncomputable def KernelQuot {a : A} {b : B} (f : PiOneHom A a B b) : Type u :=
  Quot (kernelCoset f)

namespace KernelQuot

variable {a : A} {b : B} (f : PiOneHom A a B b)

/-- Projection. -/
noncomputable def proj : π₁(A, a) → KernelQuot f := Quot.mk _

/-- The identity element. -/
noncomputable def id : KernelQuot f := proj f PiOne.id

/-- The first isomorphism map. -/
noncomputable def isoMap : KernelQuot f → π₁(B, b) :=
  Quot.lift f.toFun (fun _ _ h => h)

/-- The iso map is injective. -/
theorem isoMap_injective (x y : KernelQuot f)
    (h : isoMap f x = isoMap f y) : x = y := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q => exact Quot.sound h

/-- The iso map preserves identity. -/
@[simp] theorem isoMap_id : isoMap f (id f) = PiOne.id := f.map_id

/-- The iso map preserves multiplication on projections. -/
theorem isoMap_proj_mul (x y : π₁(A, a)) :
    isoMap f (proj f (PiOne.mul x y)) =
      PiOne.mul (isoMap f (proj f x)) (isoMap f (proj f y)) :=
  f.map_mul x y

end KernelQuot

/-! ## First isomorphism theorem -/

/-- First isomorphism theorem: `π₁/ker(f)` injects into `π₁(B,b)`. -/
theorem firstIsoTheorem {a : A} {b : B} (f : PiOneHom A a B b) :
    ∀ x y : KernelQuot f,
      KernelQuot.isoMap f x = KernelQuot.isoMap f y → x = y :=
  KernelQuot.isoMap_injective f

/-- Surjectivity onto the image. -/
theorem firstIsoTheorem_surj {a : A} {b : B} (f : PiOneHom A a B b)
    (y : π₁(B, b)) (hy : ∃ x : π₁(A, a), f.toFun x = y) :
    ∃ q : KernelQuot f, KernelQuot.isoMap f q = y := by
  obtain ⟨x, hx⟩ := hy
  exact ⟨KernelQuot.proj f x, hx⟩

/-! ## The same constructions for any strict group -/

section StrictGroups

open Algebra

universe v

variable {G : Type u} {H : Type v} {S : StrictGroup G} {T : StrictGroup H}

/-- The kernel of a homomorphism of strict groups, as a subgroup. -/
noncomputable def groupKernel (f : GroupHom G H S T) : Subgroup G S where
  carrier := fun x => f x = T.one
  one_mem := f.map_one
  mul_mem := by
    intro x y hx hy
    show f (S.mul x y) = T.one
    rw [f.map_mul, hx, hy, T.one_mul]
  inv_mem := by
    intro x hx
    show f (S.inv x) = T.one
    rw [f.map_inv, hx]
    exact StrictGroup.inv_one T

/-- The kernel is closed under conjugation. -/
theorem groupKernel_conj (f : GroupHom G H S T) (g : G) {n : G}
    (hn : (groupKernel f).carrier n) :
    (groupKernel f).carrier (S.mul (S.mul g n) (S.inv g)) := by
  show f (S.mul (S.mul g n) (S.inv g)) = T.one
  have hn' : f n = T.one := hn
  rw [f.map_mul, f.map_mul, f.map_inv, hn', T.mul_one, T.mul_right_inv]

/-- Two elements have the same image exactly when their quotient is in the
kernel. -/
theorem map_eq_iff_kernel (f : GroupHom G H S T) (x y : G) :
    f x = f y ↔ (groupKernel f).carrier (S.mul (S.inv x) y) := by
  show f x = f y ↔ f (S.mul (S.inv x) y) = T.one
  rw [f.map_mul, f.map_inv]
  constructor
  · intro h
    rw [h, T.mul_left_inv]
  · intro h
    calc f x = T.mul (f x) T.one := (T.mul_one _).symm
      _ = T.mul (f x) (T.mul (T.inv (f x)) (f y)) := by rw [h]
      _ = T.mul (T.mul (f x) (T.inv (f x))) (f y) := (T.mul_assoc _ _ _).symm
      _ = f y := by rw [T.mul_right_inv, T.one_mul]

/-- The quotient of a strict group by the kernel of a homomorphism: `x` and `y`
are identified when `x⁻¹ y` is in the kernel. -/
def GroupKernelQuot (f : GroupHom G H S T) : Type u :=
  Quot (fun x y : G => (groupKernel f).carrier (S.mul (S.inv x) y))

namespace GroupKernelQuot

/-- The coset of an element. -/
def proj (f : GroupHom G H S T) (x : G) : GroupKernelQuot f :=
  Quot.mk _ x

/-- The first isomorphism map, from the quotient to the target. -/
noncomputable def isoMap (f : GroupHom G H S T) : GroupKernelQuot f → H :=
  Quot.lift f (fun x y h => (map_eq_iff_kernel f x y).2 h)

/-- The first isomorphism map is injective. -/
theorem isoMap_injective (f : GroupHom G H S T) (x y : GroupKernelQuot f)
    (h : isoMap f x = isoMap f y) : x = y := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q => exact Quot.sound ((map_eq_iff_kernel f p q).1 h)

/-- Its image is the image of the homomorphism. -/
theorem isoMap_range (f : GroupHom G H S T) (z : H) :
    (∃ q : GroupKernelQuot f, isoMap f q = z) ↔ ∃ x : G, f x = z := by
  constructor
  · rintro ⟨q, hq⟩
    induction q using Quot.ind with
    | _ x => exact ⟨x, hq⟩
  · rintro ⟨x, hx⟩
    exact ⟨proj f x, hx⟩

/-- Two elements have the same coset exactly when they have the same image. -/
theorem proj_eq_iff (f : GroupHom G H S T) (x y : G) :
    proj f x = proj f y ↔ f x = f y :=
  ⟨fun h => _root_.congrArg (isoMap f) h, fun h => isoMap_injective f _ _ h⟩

/-- Multiplication of cosets. -/
noncomputable def mul (f : GroupHom G H S T) :
    GroupKernelQuot f → GroupKernelQuot f → GroupKernelQuot f :=
  Quot.lift
    (fun x => Quot.lift (fun y => proj f (S.mul x y)) (by
      intro y y' h
      refine (proj_eq_iff f _ _).2 ?_
      rw [f.map_mul, f.map_mul, (map_eq_iff_kernel f y y').2 h]))
    (by
      intro x x' h
      funext q
      induction q using Quot.ind with
      | _ y =>
        refine (proj_eq_iff f _ _).2 ?_
        rw [f.map_mul, f.map_mul, (map_eq_iff_kernel f x x').2 h])

/-- Inversion of cosets. -/
noncomputable def inv (f : GroupHom G H S T) : GroupKernelQuot f → GroupKernelQuot f :=
  Quot.lift (fun x => proj f (S.inv x)) (by
    intro x x' h
    refine (proj_eq_iff f _ _).2 ?_
    rw [f.map_inv, f.map_inv, (map_eq_iff_kernel f x x').2 h])

/-- The cosets of a kernel form a strict group. -/
noncomputable def group (f : GroupHom G H S T) : StrictGroup (GroupKernelQuot f) where
  mul := mul f
  one := proj f S.one
  inv := inv f
  mul_assoc := by
    intro x y z
    induction x using Quot.ind
    induction y using Quot.ind
    induction z using Quot.ind
    exact _root_.congrArg (proj f) (S.mul_assoc _ _ _)
  one_mul := by
    intro x
    induction x using Quot.ind
    exact _root_.congrArg (proj f) (S.one_mul _)
  mul_one := by
    intro x
    induction x using Quot.ind
    exact _root_.congrArg (proj f) (S.mul_one _)
  mul_left_inv := by
    intro x
    induction x using Quot.ind
    exact _root_.congrArg (proj f) (S.mul_left_inv _)
  mul_right_inv := by
    intro x
    induction x using Quot.ind
    exact _root_.congrArg (proj f) (S.mul_right_inv _)

/-- The first isomorphism map as a homomorphism of strict groups. -/
noncomputable def isoHom (f : GroupHom G H S T) :
    GroupHom (GroupKernelQuot f) H (group f) T where
  toFun := isoMap f
  map_one := f.map_one
  map_mul := by
    intro x y
    induction x using Quot.ind
    induction y using Quot.ind
    exact f.map_mul _ _
  map_inv := by
    intro x
    induction x using Quot.ind
    exact f.map_inv _

/-- Elements with the same image have the same coset, as a computational path. -/
noncomputable def cosetPath (f : GroupHom G H S T) {x y : G} (h : f x = f y) :
    Path (proj f x) (proj f y) :=
  Path.stepChain ((proj_eq_iff f x y).2 h)

end GroupKernelQuot

/-- The fundamental group as a strict group. -/
noncomputable def piOneStrictGroup (A : Type u) (a : A) : StrictGroup (π₁(A, a)) where
  mul := PiOne.mul
  one := PiOne.id
  inv := PiOne.inv
  mul_assoc := PiOne.mul_assoc
  one_mul := PiOne.id_mul
  mul_one := PiOne.mul_id
  mul_left_inv := PiOne.mul_left_inv
  mul_right_inv := PiOne.mul_right_inv

/-- A homomorphism of fundamental groups is a homomorphism of strict groups. -/
noncomputable def PiOneHom.toGroupHom {a : A} {b : B} (f : PiOneHom A a B b) :
    GroupHom (π₁(A, a)) (π₁(B, b)) (piOneStrictGroup A a) (piOneStrictGroup B b) where
  toFun := f.toFun
  map_one := f.map_id
  map_mul := f.map_mul
  map_inv := f.map_inv

/-! ### Reduction of the integers mod 3 -/

/-- The integers under addition. -/
def intGroup : StrictGroup Int where
  mul := fun x y => x + y
  one := 0
  inv := fun x => -x
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  mul_one := Int.add_zero
  mul_left_inv := Int.add_left_neg
  mul_right_inv := Int.add_right_neg

/-- The integers mod 3 under addition. -/
def zmod3Group : StrictGroup (ZMod 3) where
  mul := fun x y => x + y
  one := 0
  inv := fun x => -x
  mul_assoc := add_assoc
  one_mul := zero_add
  mul_one := add_zero
  mul_left_inv := neg_add_cancel
  mul_right_inv := add_neg_cancel

/-- Reduction mod 3. -/
def mod3 : GroupHom Int (ZMod 3) intGroup zmod3Group where
  toFun := fun x => (x : ZMod 3)
  map_one := Int.cast_zero
  map_mul := Int.cast_add
  map_inv := Int.cast_neg

/-- The kernel of reduction mod 3 is the set of multiples of 3. -/
theorem mod3_kernel_iff (x : Int) : (groupKernel mod3).carrier x ↔ (3 : Int) ∣ x :=
  ZMod.intCast_zmod_eq_zero_iff_dvd x 3

/-- Two integers have the same coset exactly when they differ by a multiple of
3. -/
theorem mod3_proj_eq_iff (x y : Int) :
    GroupKernelQuot.proj mod3 x = GroupKernelQuot.proj mod3 y ↔ (3 : Int) ∣ y - x := by
  rw [GroupKernelQuot.proj_eq_iff]
  exact ZMod.intCast_eq_intCast_iff_dvd_sub x y 3

/-- The cosets of 1 and 4 agree, by a computational path in the quotient. -/
noncomputable def mod3_one_four :
    Path (GroupKernelQuot.proj mod3 1) (GroupKernelQuot.proj mod3 4) :=
  GroupKernelQuot.cosetPath mod3 (by decide : ((1 : Int) : ZMod 3) = ((4 : Int) : ZMod 3))

/-- The cosets of 0 and 1 do not agree. -/
theorem mod3_zero_ne_one :
    GroupKernelQuot.proj mod3 0 ≠ GroupKernelQuot.proj mod3 1 := by
  rw [Ne, mod3_proj_eq_iff]
  decide

/-- The first isomorphism map is injective here, although reduction mod 3 is
not. -/
theorem mod3_not_injective : mod3 0 = mod3 3 ∧ (0 : Int) ≠ 3 :=
  ⟨by show ((0 : Int) : ZMod 3) = ((3 : Int) : ZMod 3); decide, by decide⟩

end StrictGroups

end PathAlgebraQuotient
end Path
end ComputationalPaths
