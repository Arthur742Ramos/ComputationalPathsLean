/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.Abel

/-!
# Abelian Category Data

This module packages kernels, cokernels and exact sequences using
`Path`-witnessed universal properties, and proves the five lemma and the main
part of the snake lemma for abelian groups.

## Key Definitions

- `CategoryOps`, `KernelData`, `CokernelData`, `ExactSequenceData`
- `abOps`: the category of abelian groups
- `SnakeLemmaData`, `FiveLemmaData`

## Main results

- `KernelData.unique`: two kernels of a morphism are isomorphic
- `exact_iff`: the definition of exactness by universal properties agrees with the usual one
  for abelian groups
- `doubling_not_exact`: a complex that is not exact
- `FiveLemmaData.middle_bijective`: the five lemma
- `SnakeLemmaData.connecting_exists`, `connecting_unique`, `connecting_zero_iff`: the
  connecting homomorphism of the snake lemma, with an example where it isn't zero

## References

- Mac Lane, "Categories for the Working Mathematician"
-/

namespace ComputationalPaths
namespace Path
namespace Algebra

universe u v

/-! ## Core Category Operations -/

/-- A category with zero morphisms. -/
structure CategoryOps (Obj : Type u) (Hom : Obj → Obj → Type v) where
  /-- The identities. -/
  id : (X : Obj) → Hom X X
  /-- Composition. -/
  comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  /-- The zero morphisms. -/
  zero : (X Y : Obj) → Hom X Y
  /-- The identity is neutral on the left. -/
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), Path (comp (id X) f) f
  /-- The identity is neutral on the right. -/
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), Path (comp f (id Y)) f
  /-- Composition is associative. -/
  assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    Path (comp (comp f g) h) (comp f (comp g h))

/-! ## Kernels and Cokernels -/

/-- Kernel data with a Path-witnessed universal property. -/
structure KernelData {Obj : Type u} {Hom : Obj → Obj → Type v}
    (ops : CategoryOps Obj Hom) {X Y : Obj} (f : Hom X Y) where
  /-- The kernel. -/
  obj : Obj
  /-- Its inclusion. -/
  kernelIn : Hom obj X
  /-- The composition with the morphism is zero. -/
  comp_zero : Path (ops.comp kernelIn f) (ops.zero obj Y)
  /-- A morphism with zero composition factors. -/
  lift : ∀ {Z : Obj} (g : Hom Z X), Path (ops.comp g f) (ops.zero Z Y) → Hom Z obj
  /-- It is a factorisation. -/
  lift_comp : ∀ {Z : Obj} (g : Hom Z X) (h : Path (ops.comp g f) (ops.zero Z Y)),
    Path (ops.comp (lift g h) kernelIn) g
  /-- The inclusion can be cancelled. -/
  cancel : ∀ {Z : Obj} (u v : Hom Z obj),
    Path (ops.comp u kernelIn) (ops.comp v kernelIn) → Path u v

/-- Cokernel data with a Path-witnessed universal property. -/
structure CokernelData {Obj : Type u} {Hom : Obj → Obj → Type v}
    (ops : CategoryOps Obj Hom) {X Y : Obj} (f : Hom X Y) where
  /-- The cokernel. -/
  obj : Obj
  /-- Its projection. -/
  cokernelOut : Hom Y obj
  /-- The composition with the morphism is zero. -/
  zero_comp : Path (ops.comp f cokernelOut) (ops.zero X obj)
  /-- A morphism with zero composition factors. -/
  desc : ∀ {Z : Obj} (g : Hom Y Z), Path (ops.comp f g) (ops.zero X Z) → Hom obj Z
  /-- It is a factorisation. -/
  desc_comp : ∀ {Z : Obj} (g : Hom Y Z) (h : Path (ops.comp f g) (ops.zero X Z)),
    Path (ops.comp cokernelOut (desc g h)) g
  /-- The projection can be cancelled. -/
  cancel : ∀ {Z : Obj} (u v : Hom obj Z),
    Path (ops.comp cokernelOut u) (ops.comp cokernelOut v) → Path u v

/-- The comparison between two kernels of a morphism has an inverse. -/
noncomputable def KernelData.unique {Obj : Type u} {Hom : Obj → Obj → Type v}
    {ops : CategoryOps Obj Hom} {X Y : Obj} {f : Hom X Y} (K L : KernelData ops f) :
    Path (ops.comp (L.lift K.kernelIn K.comp_zero) (K.lift L.kernelIn L.comp_zero))
      (ops.id K.obj) :=
  K.cancel _ _ (Path.trans (ops.assoc _ _ _) (Path.trans
    (Path.congrArg (ops.comp _) (K.lift_comp L.kernelIn L.comp_zero))
    (Path.trans (L.lift_comp K.kernelIn K.comp_zero) (Path.symm (ops.id_comp _)))))

/-! ## Exact Sequences -/

/-- A sequence that is exact in the middle: the morphism to the kernel can be cancelled. -/
structure ExactSequenceData {Obj : Type u} {Hom : Obj → Obj → Type v}
    (ops : CategoryOps Obj Hom) {X Y Z : Obj} (f : Hom X Y) (g : Hom Y Z) where
  /-- The composition is zero. -/
  comp_zero : Path (ops.comp f g) (ops.zero X Z)
  /-- The kernel of the second morphism. -/
  kernel : KernelData ops g
  /-- The morphism to the kernel is an epimorphism. -/
  epi : ∀ {W : Obj} (u v : Hom kernel.obj W),
    Path (ops.comp (kernel.lift f comp_zero) u) (ops.comp (kernel.lift f comp_zero) v) →
      Path u v

/-! ## Abelian groups -/

/-- An abelian group with its carrier. -/
structure AbObj where
  /-- The carrier. -/
  carrier : Type u
  /-- The structure. -/
  [grp : AddCommGroup carrier]

attribute [instance] AbObj.grp

/-- The category of abelian groups. -/
noncomputable def abOps :
    CategoryOps AbObj.{u} (fun X Y => X.carrier →+ Y.carrier) where
  id := fun X => AddMonoidHom.id X.carrier
  comp := fun f g => g.comp f
  zero := fun _ _ => 0
  id_comp := fun f => Path.stepChain (AddMonoidHom.comp_id f)
  comp_id := fun f => Path.stepChain (AddMonoidHom.id_comp f)
  assoc := fun _ _ _ => Path.stepChain rfl

/-- The kernel of a homomorphism. -/
noncomputable def abKernel {X Y : AbObj.{u}} (f : X.carrier →+ Y.carrier) :
    KernelData abOps (X := X) (Y := Y) f where
  obj := ⟨f.ker⟩
  kernelIn := f.ker.subtype
  comp_zero := Path.stepChain (AddMonoidHom.ext (fun x => x.2))
  lift := fun g h => g.codRestrict f.ker (fun z => DFunLike.congr_fun h.toEq z)
  lift_comp := fun _ _ => Path.stepChain (AddMonoidHom.ext (fun _ => rfl))
  cancel := fun _ _ h => Path.stepChain (AddMonoidHom.ext (fun z =>
    Subtype.ext (DFunLike.congr_fun h.toEq z)))

/-- The cokernel of a homomorphism. -/
noncomputable def abCokernel {X Y : AbObj.{u}} (f : X.carrier →+ Y.carrier) :
    CokernelData abOps (X := X) (Y := Y) f where
  obj := ⟨Y.carrier ⧸ f.range⟩
  cokernelOut := QuotientAddGroup.mk' f.range
  zero_comp := Path.stepChain (AddMonoidHom.ext (fun x =>
    (QuotientAddGroup.eq_zero_iff (f x)).2 ⟨x, rfl⟩))
  desc := fun g h => QuotientAddGroup.lift f.range g (by
    rintro _ ⟨x, rfl⟩
    exact DFunLike.congr_fun h.toEq x)
  desc_comp := fun _ _ => Path.stepChain (AddMonoidHom.ext (fun _ => rfl))
  cancel := fun _ _ h => Path.stepChain (AddMonoidHom.ext (fun z => by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact DFunLike.congr_fun h.toEq y))

/-- Exactness for abelian groups: the kernel is the image. -/
def ExactAt {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (f : A →+ B)
    (g : B →+ C) : Prop :=
  ∀ b, g b = 0 ↔ ∃ a, f a = b

/-- The definition by universal properties agrees with the usual one. -/
theorem exact_iff {X Y Z : AbObj.{u}} (f : X.carrier →+ Y.carrier) (g : Y.carrier →+ Z.carrier) :
    Nonempty (ExactSequenceData abOps (X := X) (Y := Y) (Z := Z) f g) ↔ ExactAt f g := by
  constructor
  · rintro ⟨E⟩ y
    constructor
    · intro hy
      let k := E.kernel.lift f E.comp_zero
      have hk : ∀ x : E.kernel.obj.carrier, ∃ a, k a = x := by
        intro x
        have h := (E.epi (W := ⟨E.kernel.obj.carrier ⧸ k.range⟩) (QuotientAddGroup.mk' k.range) 0
          (Path.stepChain (AddMonoidHom.ext (fun a =>
            (QuotientAddGroup.eq_zero_iff (k a)).2 ⟨a, rfl⟩)))).toEq
        exact (QuotientAddGroup.eq_zero_iff x).1 (DFunLike.congr_fun h x)
      have hl := (E.kernel.lift_comp (Z := ⟨g.ker⟩) g.ker.subtype
        (Path.stepChain (AddMonoidHom.ext (fun x => x.2)))).toEq
      obtain ⟨a, ha⟩ := hk (E.kernel.lift (Z := ⟨g.ker⟩) g.ker.subtype
        (Path.stepChain (AddMonoidHom.ext (fun x => x.2))) ⟨y, hy⟩)
      refine ⟨a, (DFunLike.congr_fun (E.kernel.lift_comp f E.comp_zero).toEq a).symm.trans ?_⟩
      exact (_root_.congrArg E.kernel.kernelIn ha).trans (DFunLike.congr_fun hl ⟨y, hy⟩)
    · rintro ⟨x, rfl⟩
      exact DFunLike.congr_fun E.comp_zero.toEq x
  · intro h
    refine ⟨⟨Path.stepChain (AddMonoidHom.ext (fun x => (h (f x)).2 ⟨x, rfl⟩)),
      abKernel g, fun u v huv => Path.stepChain (AddMonoidHom.ext (fun x => ?_))⟩⟩
    obtain ⟨a, ha⟩ := (h x.1).1 x.2
    have hx : x = ⟨f a, (h (f a)).2 ⟨a, rfl⟩⟩ := Subtype.ext ha.symm
    rw [hx]
    exact DFunLike.congr_fun huv.toEq a

/-- Multiplication by 2 on the integers. -/
def doubling : Int →+ Int := zmultiplesHom Int 2

/-- Followed by the reduction modulo 2 it is exact. -/
theorem doubling_exact : ExactAt doubling (Int.castAddHom (ZMod 2)) := by
  intro x
  constructor
  · intro h
    obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).1 h
    exact ⟨y, by
      show y • (2 : Int) = x
      rw [smul_eq_mul, hy, mul_comm]
      rfl⟩
  · rintro ⟨y, rfl⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 ⟨y, by
      show y • (2 : Int) = _
      rw [smul_eq_mul, mul_comm]
      rfl⟩

/-- Followed by zero it is a complex that is not exact, because 1 is not even. -/
theorem doubling_not_exact : ¬ ExactAt doubling (0 : Int →+ Int) := by
  intro h
  obtain ⟨y, hy⟩ := (h 1).1 rfl
  have h1 : y • (2 : Int) = 1 := hy
  rw [smul_eq_mul] at h1
  omega

/-! ## Five Lemma -/

/-- An exact row of five abelian groups. -/
structure FiveRow where
  /-- The first group. -/
  X₁ : AbObj.{u}
  /-- The second group. -/
  X₂ : AbObj.{u}
  /-- The third group. -/
  X₃ : AbObj.{u}
  /-- The fourth group. -/
  X₄ : AbObj.{u}
  /-- The fifth group. -/
  X₅ : AbObj.{u}
  /-- The first homomorphism. -/
  d₁ : X₁.carrier →+ X₂.carrier
  /-- The second homomorphism. -/
  d₂ : X₂.carrier →+ X₃.carrier
  /-- The third homomorphism. -/
  d₃ : X₃.carrier →+ X₄.carrier
  /-- The fourth homomorphism. -/
  d₄ : X₄.carrier →+ X₅.carrier
  /-- Exactness at the second group. -/
  exact₂ : ExactAt d₁ d₂
  /-- Exactness at the third group. -/
  exact₃ : ExactAt d₂ d₃
  /-- Exactness at the fourth group. -/
  exact₄ : ExactAt d₃ d₄

/-- A map between two exact rows. -/
structure FiveLemmaData where
  /-- The upper row. -/
  top : FiveRow.{u}
  /-- The lower row. -/
  bot : FiveRow.{u}
  /-- The first vertical map. -/
  v₁ : top.X₁.carrier →+ bot.X₁.carrier
  /-- The second vertical map. -/
  v₂ : top.X₂.carrier →+ bot.X₂.carrier
  /-- The third vertical map. -/
  v₃ : top.X₃.carrier →+ bot.X₃.carrier
  /-- The fourth vertical map. -/
  v₄ : top.X₄.carrier →+ bot.X₄.carrier
  /-- The fifth vertical map. -/
  v₅ : top.X₅.carrier →+ bot.X₅.carrier
  /-- The first square commutes. -/
  comm₁ : ∀ x, Path (v₂ (top.d₁ x)) (bot.d₁ (v₁ x))
  /-- The second square commutes. -/
  comm₂ : ∀ x, Path (v₃ (top.d₂ x)) (bot.d₂ (v₂ x))
  /-- The third square commutes. -/
  comm₃ : ∀ x, Path (v₄ (top.d₃ x)) (bot.d₃ (v₃ x))
  /-- The fourth square commutes. -/
  comm₄ : ∀ x, Path (v₅ (top.d₄ x)) (bot.d₄ (v₄ x))

/-- The first half: the middle map is injective. -/
theorem FiveLemmaData.middle_injective (F : FiveLemmaData.{u}) (h₁ : Function.Surjective F.v₁)
    (h₂ : Function.Injective F.v₂) (h₄ : Function.Injective F.v₄) :
    Function.Injective F.v₃ := by
  refine (injective_iff_map_eq_zero F.v₃).2 (fun c hc => ?_)
  have hd : F.top.d₃ c = 0 := by
    apply h₄
    rw [(F.comm₃ c).toEq, hc, map_zero, map_zero]
  obtain ⟨b, rfl⟩ := (F.top.exact₃ c).1 hd
  obtain ⟨a', ha'⟩ := (F.bot.exact₂ (F.v₂ b)).1 ((F.comm₂ b).toEq.symm.trans hc)
  obtain ⟨a, rfl⟩ := h₁ a'
  have hb : F.top.d₁ a = b := h₂ ((F.comm₁ a).toEq.trans ha')
  exact (F.top.exact₂ b).2 ⟨a, hb⟩

/-- The second half: the middle map is surjective. -/
theorem FiveLemmaData.middle_surjective (F : FiveLemmaData.{u}) (h₂ : Function.Surjective F.v₂)
    (h₄ : Function.Surjective F.v₄) (h₅ : Function.Injective F.v₅) :
    Function.Surjective F.v₃ := by
  intro c'
  obtain ⟨d, hd⟩ := h₄ (F.bot.d₃ c')
  have hd0 : F.top.d₄ d = 0 := by
    apply h₅
    rw [(F.comm₄ d).toEq, hd, map_zero]
    exact (F.bot.exact₄ _).2 ⟨c', rfl⟩
  obtain ⟨c, rfl⟩ := (F.top.exact₄ d).1 hd0
  have h0 : F.bot.d₃ (c' - F.v₃ c) = 0 := by
    rw [map_sub, ← hd, (F.comm₃ c).toEq, sub_self]
  obtain ⟨b', hb'⟩ := (F.bot.exact₃ _).1 h0
  obtain ⟨b, rfl⟩ := h₂ b'
  refine ⟨c + F.top.d₂ b, ?_⟩
  rw [map_add, (F.comm₂ b).toEq, hb']
  abel

/-- The five lemma. -/
theorem FiveLemmaData.middle_bijective (F : FiveLemmaData.{u}) (h₁ : Function.Surjective F.v₁)
    (h₂ : Function.Bijective F.v₂) (h₄ : Function.Bijective F.v₄)
    (h₅ : Function.Injective F.v₅) : Function.Bijective F.v₃ :=
  ⟨F.middle_injective h₁ h₂.1 h₄.1, F.middle_surjective h₂.2 h₄.2 h₅⟩

/-! ## Snake Lemma -/

/-- A map between two short exact sequences, where the upper one needn't be injective on the
left and the lower one needn't be surjective on the right. -/
structure SnakeLemmaData where
  /-- The upper left group. -/
  A₁ : AbObj.{u}
  /-- The upper middle group. -/
  A₂ : AbObj.{u}
  /-- The upper right group. -/
  A₃ : AbObj.{u}
  /-- The lower left group. -/
  B₁ : AbObj.{u}
  /-- The lower middle group. -/
  B₂ : AbObj.{u}
  /-- The lower right group. -/
  B₃ : AbObj.{u}
  /-- The first map of the upper row. -/
  f₁ : A₁.carrier →+ A₂.carrier
  /-- The second map of the upper row. -/
  f₂ : A₂.carrier →+ A₃.carrier
  /-- The first map of the lower row. -/
  g₁ : B₁.carrier →+ B₂.carrier
  /-- The second map of the lower row. -/
  g₂ : B₂.carrier →+ B₃.carrier
  /-- The left vertical map. -/
  α₁ : A₁.carrier →+ B₁.carrier
  /-- The middle vertical map. -/
  α₂ : A₂.carrier →+ B₂.carrier
  /-- The right vertical map. -/
  α₃ : A₃.carrier →+ B₃.carrier
  /-- The left square commutes. -/
  comm_left : ∀ x, Path (α₂ (f₁ x)) (g₁ (α₁ x))
  /-- The right square commutes. -/
  comm_right : ∀ x, Path (α₃ (f₂ x)) (g₂ (α₂ x))
  /-- The upper row is exact. -/
  exact_top : ExactAt f₁ f₂
  /-- It ends with a surjection. -/
  surj : Function.Surjective f₂
  /-- The lower row is exact. -/
  exact_bot : ExactAt g₁ g₂
  /-- It begins with an injection. -/
  inj : Function.Injective g₁

/-- The connecting homomorphism as a relation: `b` represents the image of `a`. -/
def SnakeLemmaData.Connects (S : SnakeLemmaData.{u}) (a : S.A₃.carrier) (b : S.B₁.carrier) :
    Prop :=
  ∃ x, S.f₂ x = a ∧ S.α₂ x = S.g₁ b

/-- Every element of the kernel of the right map has an image. -/
theorem SnakeLemmaData.connecting_exists (S : SnakeLemmaData.{u}) (a : S.A₃.carrier)
    (h : S.α₃ a = 0) : ∃ b, S.Connects a b := by
  obtain ⟨x, rfl⟩ := S.surj a
  obtain ⟨b, hb⟩ := (S.exact_bot (S.α₂ x)).1 ((S.comm_right x).toEq.symm.trans h)
  exact ⟨b, x, rfl, hb.symm⟩

/-- It is unique modulo the image of the left map. -/
theorem SnakeLemmaData.connecting_unique (S : SnakeLemmaData.{u}) {a : S.A₃.carrier}
    {b b' : S.B₁.carrier} (h : S.Connects a b) (h' : S.Connects a b') :
    ∃ y, S.α₁ y = b - b' := by
  obtain ⟨x, hx, hb⟩ := h
  obtain ⟨x', hx', hb'⟩ := h'
  obtain ⟨y, hy⟩ := (S.exact_top (x - x')).1 (by rw [map_sub, hx, hx', sub_self])
  refine ⟨y, S.inj ?_⟩
  rw [← (S.comm_left y).toEq, hy, map_sub, map_sub, hb, hb']

/-- Exactness: the image is zero in the cokernel of the left map exactly if the element comes
from the kernel of the middle map. -/
theorem SnakeLemmaData.connecting_zero_iff (S : SnakeLemmaData.{u}) {a : S.A₃.carrier}
    {b : S.B₁.carrier} (h : S.Connects a b) :
    (∃ y, S.α₁ y = b) ↔ ∃ x, S.f₂ x = a ∧ S.α₂ x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨x, hx, hb⟩ := h
    refine ⟨x - S.f₁ y, ?_, ?_⟩
    · rw [map_sub, hx, (S.exact_top (S.f₁ y)).2 ⟨y, rfl⟩, sub_zero]
    · rw [map_sub, hb, (S.comm_left y).toEq, sub_self]
  · rintro ⟨x, hx, h0⟩
    obtain ⟨y, hy⟩ := S.connecting_unique h ⟨x, hx, by rw [h0, map_zero]⟩
    exact ⟨y, hy.trans (sub_zero b)⟩

/-- Multiplication by 2 on the sequence of the integers and the integers modulo 2. -/
noncomputable def snakeDoubling : SnakeLemmaData.{0} where
  A₁ := ⟨Int⟩
  A₂ := ⟨Int⟩
  A₃ := ⟨ZMod 2⟩
  B₁ := ⟨Int⟩
  B₂ := ⟨Int⟩
  B₃ := ⟨ZMod 2⟩
  f₁ := doubling
  f₂ := Int.castAddHom (ZMod 2)
  g₁ := doubling
  g₂ := Int.castAddHom (ZMod 2)
  α₁ := doubling
  α₂ := doubling
  α₃ := 0
  comm_left := fun _ => Path.stepChain rfl
  comm_right := fun x => Path.stepChain ((doubling_exact (doubling x)).2 ⟨x, rfl⟩).symm
  exact_top := doubling_exact
  surj := fun x => ZMod.intCast_surjective (n := 2) x
  exact_bot := doubling_exact
  inj := fun x y h => by
    have h1 : x • (2 : Int) = y • (2 : Int) := h
    rw [smul_eq_mul, smul_eq_mul] at h1
    exact (show ∀ p q : Int, p * 2 = q * 2 → p = q by omega) x y h1

/-- Its connecting homomorphism is not zero: the class of 1 modulo 2 goes to 1, which is not
in the image of multiplication by 2. -/
theorem snakeDoubling_connects :
    snakeDoubling.Connects (1 : ZMod 2) (1 : Int) ∧ ¬ ∃ y, snakeDoubling.α₁ y = (1 : Int) := by
  refine ⟨⟨(1 : Int), (show ((1 : Int) : ZMod 2) = 1 from Int.cast_one), rfl⟩, ?_⟩
  rintro ⟨y, hy⟩
  have h1 : (show Int from y) * 2 = 1 := hy
  omega

end Algebra
end Path
end ComputationalPaths
