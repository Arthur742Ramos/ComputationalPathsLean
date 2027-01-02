/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.PathCategory
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.CategoryTheory.PUnit
import Mathlib.CategoryTheory.SingleObj
import Mathlib.GroupTheory.Torsion

/-!
# The path category of torsion groupoids

A groupoid is *torsion* if every loop in it has finite order, and *abelian* if loops at the same
object commute.  The small groupoids with both properties, for short the torsion groupoids
(`TorsionGroupoid`), and the functors between them form a path category in the sense of
`PathCategory.lean`: the fibrations are the isofibrations, the weak equivalences are the
equivalences of groupoids, and the paths in `A` are the arrows of `A`
(`TorsionGroupoid.pathObject`).

This is the groupoid model of Hofmann and Streicher, with a condition on the loops.  The condition
passes to products, to pullbacks and to the groupoid of arrows, because these have faithful
functors to products of torsion groupoids (`Torsion.of_faithful`, `Abelian.of_faithful`).  It does
not pass to groupoids of functors: a sequence of loops of finite orders can have infinite order.
`WeakExponential.lean` and `AllExponentials.lean` use this.
-/

namespace ComputationalPaths.PathCategories

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

universe v u v₁ u₁ v₂ u₂ v₃ u₃

/-! ## Groupoids whose loops have finite order -/

/-- A groupoid is *torsion* if every loop in it has finite order. -/
def Torsion (T : Type u) [Groupoid.{v} T] : Prop :=
  ∀ (x : T) (f : End x), IsOfFinOrder f

/-- A groupoid is *abelian* if any two loops at the same object commute. -/
def Abelian (T : Type u) [Groupoid.{v} T] : Prop :=
  ∀ (x : T) (f g : End x), f * g = g * f

section Closure

variable {T : Type u₁} {T' : Type u₂} [Groupoid.{v₁} T] [Groupoid.{v₂} T']

/-- A groupoid with a faithful functor to a torsion groupoid is torsion. -/
theorem Torsion.of_faithful (hT : Torsion T') (F : T ⥤ T') [F.Faithful] : Torsion T := by
  intro x f
  have h := hT _ (F.mapEnd x f)
  exact (Function.Injective.isOfFinOrder_iff (f := F.mapEnd x) fun _ _ e =>
    End.ext (F.map_injective (_root_.congrArg End.asHom e))).1 h

/-- The product of two torsion groupoids is torsion. -/
theorem Torsion.prod (hT : Torsion T) (hT' : Torsion T') : Torsion (T × T') := by
  rintro ⟨x, y⟩ f
  let fst := (CategoryTheory.Prod.fst T T').mapEnd (x, y)
  let snd := (CategoryTheory.Prod.snd T T').mapEnd (x, y)
  obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (hT x (fst f))
  obtain ⟨n, hn, e'⟩ := isOfFinOrder_iff_pow_eq_one.1 (hT' y (snd f))
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  have h₁ : fst (f ^ (m * n)) = 1 :=
    (map_pow fst f _).trans ((pow_mul _ m n).trans
      ((_root_.congrArg (· ^ n) e).trans (one_pow n)))
  have h₂ : snd (f ^ (m * n)) = 1 :=
    (map_pow snd f _).trans ((pow_mul' _ m n).trans
      ((_root_.congrArg (· ^ m) e').trans (one_pow m)))
  apply End.ext
  exact Prod.ext (_root_.congrArg End.asHom h₁) (_root_.congrArg End.asHom h₂)

/-- The groupoid with one object and the loops `K` is torsion if all elements of `K` have finite
order. -/
theorem Torsion.singleObj {K : Type*} [Group K] (h : ∀ k : K, IsOfFinOrder k) :
    Torsion (SingleObj K) := by
  intro x f
  have hx : x = SingleObj.star K := Subsingleton.elim _ _
  subst x
  exact (Function.Injective.isOfFinOrder_iff
    (f := (SingleObj.toEnd K).symm.toMonoidHom)
    (SingleObj.toEnd K).symm.injective).1 (h ((SingleObj.toEnd K).symm f))

/-- A set, as a groupoid, is torsion. -/
theorem Torsion.discrete (X : Type*) : Torsion (Discrete X) := by
  intro x f
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, ?_⟩
  apply End.ext
  exact Subsingleton.elim (α := x ⟶ x) _ _

/-- A groupoid with a faithful functor to an abelian groupoid is abelian. -/
theorem Abelian.of_faithful (hT : Abelian T') (F : T ⥤ T') [F.Faithful] : Abelian T :=
  fun x f g => End.ext (F.map_injective (_root_.congrArg End.asHom
    ((map_mul (F.mapEnd x) f g).trans ((hT _ _ _).trans (map_mul (F.mapEnd x) g f).symm))))

/-- The product of two abelian groupoids is abelian. -/
theorem Abelian.prod (hT : Abelian T) (hT' : Abelian T') : Abelian (T × T') := by
  rintro ⟨x, y⟩ f g
  let fst := (CategoryTheory.Prod.fst T T').mapEnd (x, y)
  let snd := (CategoryTheory.Prod.snd T T').mapEnd (x, y)
  have h₁ : fst (f * g) = fst (g * f) :=
    (map_mul fst f g).trans ((hT x (fst f) (fst g)).trans (map_mul fst g f).symm)
  have h₂ : snd (f * g) = snd (g * f) :=
    (map_mul snd f g).trans ((hT' y (snd f) (snd g)).trans (map_mul snd g f).symm)
  apply End.ext
  exact Prod.ext (_root_.congrArg End.asHom h₁) (_root_.congrArg End.asHom h₂)

/-- The groupoid with one object and the loops `K` is abelian if `K` is. -/
theorem Abelian.singleObj (K : Type*) [CommGroup K] : Abelian (SingleObj K) := by
  intro x f g
  have hx : x = SingleObj.star K := Subsingleton.elim _ _
  subst x
  exact (SingleObj.toEnd K).symm.injective (by rw [map_mul, map_mul, mul_comm])

/-- A set, as a groupoid, is abelian. -/
theorem Abelian.discrete (X : Type*) : Abelian (Discrete X) := by
  intro x f g
  apply End.ext
  exact Subsingleton.elim (α := x ⟶ x) _ _

end Closure

/-! ## Isofibrations -/

section Isofibrations

variable {A : Type u₁} {B : Type u₂} {D : Type u₃} [Groupoid.{v₁} A] [Groupoid.{v₂} B]
  [Groupoid.{v₃} D]

/-- A functor is an *isofibration* if every arrow from the image of `x` is the image of an arrow
from `x`. -/
def IsoFib (F : A ⥤ B) : Prop :=
  ∀ (x : A) {y : B} (g : F.obj x ⟶ y), ∃ (x' : A) (f : x ⟶ x'),
    (⟨F.obj x', F.map f⟩ : Σ y, F.obj x ⟶ y) = ⟨y, g⟩

theorem IsoFib.comp {F : A ⥤ B} {G : B ⥤ D} (hF : IsoFib F) (hG : IsoFib G) : IsoFib (F ⋙ G) := by
  intro x z g
  obtain ⟨y, k, e⟩ := hG (F.obj x) g
  obtain ⟨x', f, e'⟩ := hF x k
  cases e'
  exact ⟨x', f, e⟩

/-- An isofibration that is an equivalence reaches every object. -/
theorem IsoFib.surjective {F : A ⥤ B} (hF : IsoFib F) (h : F.EssSurj) (y : B) :
    ∃ x, F.obj x = y := by
  obtain ⟨x', f, e⟩ := hF (F.objPreimage y) (F.objObjPreimageIso y).hom
  exact ⟨x', congrArg Sigma.fst e⟩

/-- The pairs of objects with the same image. -/
structure Pb (F : A ⥤ D) (G : B ⥤ D) where
  /-- The first object. -/
  fst : A
  /-- The second object. -/
  snd : B
  /-- They have the same image. -/
  eq : F.obj fst = G.obj snd

variable (F : A ⥤ D) (G : B ⥤ D)

/-- The strict pullback of two functors between groupoids. -/
instance : Groupoid (Pb F G) where
  Hom p q := { f : (p.fst ⟶ q.fst) × (p.snd ⟶ q.snd) //
    F.map f.1 ≫ eqToHom q.eq = eqToHom p.eq ≫ G.map f.2 }
  id p := ⟨(𝟙 _, 𝟙 _), by simp⟩
  comp f g := ⟨(f.1.1 ≫ g.1.1, f.1.2 ≫ g.1.2), by
    rw [F.map_comp, Category.assoc, g.2, ← Category.assoc, f.2, G.map_comp, Category.assoc]⟩
  id_comp f := Subtype.ext (Prod.ext (Category.id_comp _) (Category.id_comp _))
  comp_id f := Subtype.ext (Prod.ext (Category.comp_id _) (Category.comp_id _))
  assoc f g h := Subtype.ext (Prod.ext (Category.assoc _ _ _) (Category.assoc _ _ _))
  inv {p q} f := ⟨(Groupoid.inv f.1.1, Groupoid.inv f.1.2), by
    have := f.2
    simp only [Groupoid.inv_eq_inv, Functor.map_inv]
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, this]⟩
  inv_comp f := Subtype.ext (Prod.ext (Groupoid.inv_comp _) (Groupoid.inv_comp _))
  comp_inv f := Subtype.ext (Prod.ext (Groupoid.comp_inv _) (Groupoid.comp_inv _))

/-- The first projection of the pullback. -/
def Pb.π₁ : Pb F G ⥤ A where
  obj p := p.fst
  map f := f.1.1

/-- The second projection of the pullback. -/
def Pb.π₂ : Pb F G ⥤ B where
  obj p := p.snd
  map f := f.1.2

theorem Pb.w : Pb.π₁ F G ⋙ F = Pb.π₂ F G ⋙ G :=
  CategoryTheory.Functor.ext (fun p => p.eq) fun p q f => by
    have := f.2
    change F.map f.1.1 = eqToHom p.eq ≫ G.map f.1.2 ≫ eqToHom q.eq.symm
    rw [← Category.assoc, ← this]; simp

variable {F G} {K : Type*} [Groupoid K]

/-- The functor to the pullback. -/
def Pb.lift (L : K ⥤ A) (M : K ⥤ B) (h : L ⋙ F = M ⋙ G) : K ⥤ Pb F G where
  obj k := ⟨L.obj k, M.obj k, congrArg (fun J : K ⥤ D => J.obj k) h⟩
  map {k l} f := ⟨(L.map f, M.map f), by
    have := Functor.congr_hom h f
    change F.map (L.map f) = _ ≫ G.map (M.map f) ≫ _ at this
    rw [this]; simp⟩
  map_id k := Subtype.ext (Prod.ext (L.map_id k) (M.map_id k))
  map_comp f g := Subtype.ext (Prod.ext (L.map_comp f g) (M.map_comp f g))

theorem Pb.hom_ext {L M : K ⥤ Pb F G} (h₁ : L ⋙ Pb.π₁ F G = M ⋙ Pb.π₁ F G)
    (h₂ : L ⋙ Pb.π₂ F G = M ⋙ Pb.π₂ F G) : L = M := by
  have key : ∀ (a a' : K ⥤ A) (b b' : K ⥤ B) (h : a ⋙ F = b ⋙ G) (h' : a' ⋙ F = b' ⋙ G),
      a = a' → b = b' → Pb.lift a b h = Pb.lift a' b' h' := by
    rintro a _ b _ h h' rfl rfl; rfl
  exact key _ _ _ _ (by rw [Functor.assoc, Pb.w]; rfl) (by rw [Functor.assoc, Pb.w]; rfl) h₁ h₂

theorem Pb.isoFib (hG : IsoFib G) : IsoFib (Pb.π₁ F G) := by
  rintro ⟨x, y, e⟩ x' g
  obtain ⟨y', k, h⟩ := hG y (eqToHom e.symm ≫ F.map g)
  have h₁ : G.obj y' = F.obj x' := congrArg Sigma.fst h
  refine ⟨⟨x', y', h₁.symm⟩, ⟨(g, k), ?_⟩, rfl⟩
  have h₂ : G.map k = eqToHom e.symm ≫ F.map g ≫ eqToHom h₁.symm := by
    rw [Sigma.mk.injEq] at h
    obtain ⟨_, h⟩ := h
    rw [← Category.assoc, ← heq_iff_eq]
    exact h.trans (comp_eqToHom_heq _ _).symm
  have h₃ : F.map g ≫ eqToHom h₁.symm = eqToHom e ≫ G.map k := by rw [h₂]; simp; rfl
  exact h₃

theorem Pb.isEquivalence (hG : IsoFib G) (h : G.IsEquivalence) : (Pb.π₁ F G).IsEquivalence where
  faithful := ⟨fun {p q f g} e => by
    refine Subtype.ext (Prod.ext e (G.map_injective ?_))
    have e : f.1.1 = g.1.1 := e
    have hf := f.2
    have hg := g.2
    rw [e, hg] at hf
    exact (cancel_epi _).1 hf.symm⟩
  full := ⟨fun {p q} f => by
    refine ⟨⟨(f, G.preimage (eqToHom p.eq.symm ≫ F.map f ≫ eqToHom q.eq)), ?_⟩, rfl⟩
    simp; rfl⟩
  essSurj := ⟨fun x => by
    obtain ⟨y, e⟩ := hG.surjective h.essSurj (F.obj x)
    exact ⟨⟨x, y, e.symm⟩, ⟨Iso.refl _⟩⟩⟩

/-- An acyclic isofibration has a section. -/
theorem IsoFib.exists_section {F : A ⥤ B} (hF : IsoFib F) (h : F.IsEquivalence) :
    ∃ s : B ⥤ A, s ⋙ F = 𝟭 B := by
  choose x hx using hF.surjective h.essSurj
  refine ⟨{ obj := x, map := fun {y z} f => F.preimage (eqToHom (hx y) ≫ f ≫ eqToHom (hx z).symm),
            map_id := fun y => F.map_injective (by simp),
            map_comp := fun f g => F.map_injective (by simp) }, ?_⟩
  exact CategoryTheory.Functor.ext hx fun y z f => by simp

/-- An invertible functor is an isofibration and an equivalence. -/
theorem IsoFib.of_inverse {F : A ⥤ B} {G : B ⥤ A} (h₁ : F ⋙ G = 𝟭 A) (h₂ : G ⋙ F = 𝟭 B) :
    IsoFib F ∧ F.IsEquivalence := by
  refine ⟨fun x y g => ?_, (CategoryTheory.Equivalence.mk F G
    (eqToIso h₁.symm) (eqToIso h₂)).isEquivalence_functor⟩
  have e₁ : x = G.obj (F.obj x) := congrArg (fun K : A ⥤ A => K.obj x) h₁.symm
  have e₂ : y = F.obj (G.obj y) := congrArg (fun K : B ⥤ B => K.obj y) h₂.symm
  refine ⟨G.obj y, eqToHom e₁ ≫ G.map g, ?_⟩
  have h : F.map (eqToHom e₁ ≫ G.map g) = g ≫ eqToHom e₂ := by
    have := Functor.congr_hom h₂ g
    change F.map (G.map g) = eqToHom _ ≫ g ≫ eqToHom _ at this
    rw [F.map_comp, this, eqToHom_map]; simp
  rw [h]
  have key : ∀ (y' : B) (e : y = y'), (⟨y', g ≫ eqToHom e⟩ : Σ y, F.obj x ⟶ y) = ⟨y, g⟩ := by
    rintro _ rfl; rw [eqToHom_refl, Category.comp_id]
  exact key _ e₂

/-- Every functor to the groupoid with one object and one arrow is an isofibration. -/
theorem isoFib_punit (F : A ⥤ Discrete PUnit.{u₂ + 1}) : IsoFib F := fun x y g => ⟨x, 𝟙 x, by
  have : ∀ (p q : Discrete PUnit.{u₂ + 1}) (k : p ⟶ p) (g : p ⟶ q),
      (⟨p, k⟩ : Σ q, p ⟶ q) = ⟨q, g⟩ := by
    rintro p q k g
    obtain rfl : p = q := Subsingleton.elim _ _
    exact congrArg (Sigma.mk _) (Subsingleton.elim _ _)
  exact this _ _ _ _⟩

/-- Equivalences satisfy 2-out-of-6. -/
theorem isEquivalence_of_two_of_six {A : Type u₁} {B : Type u₂} {D : Type u₃} {E : Type*}
    [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} D] [Category E]
    (F : A ⥤ B) (G : B ⥤ D) (H : D ⥤ E) (h : (F ⋙ G).IsEquivalence) (h' : (G ⋙ H).IsEquivalence) :
    F.IsEquivalence ∧ G.IsEquivalence ∧ H.IsEquivalence ∧ (F ⋙ G ⋙ H).IsEquivalence := by
  have hG : G.IsEquivalence := by
    let K : D ⥤ B := (F ⋙ G).inv ⋙ F
    let L : D ⥤ B := H ⋙ (G ⋙ H).inv
    let α : K ⋙ G ≅ 𝟭 D := (F ⋙ G).asEquivalence.counitIso
    let β : G ⋙ L ≅ 𝟭 B := (G ⋙ H).asEquivalence.unitIso.symm
    let γ : K ≅ L := (Functor.rightUnitor K).symm ≪≫ Functor.isoWhiskerLeft K β.symm ≪≫
      (Functor.associator K G L).symm ≪≫ Functor.isoWhiskerRight α L ≪≫ Functor.leftUnitor L
    exact (CategoryTheory.Equivalence.mk G K
      (β.symm ≪≫ Functor.isoWhiskerLeft G γ.symm) α).isEquivalence_functor
  have hF := Functor.isEquivalence_of_comp_right F G
  have hH := Functor.isEquivalence_of_comp_left G H
  exact ⟨hF, hG, hH, inferInstance⟩

end Isofibrations

/-! ## The path category -/

/-- The small groupoids whose loops have finite order and commute at each object. -/
structure TorsionGroupoid : Type 1 where
  /-- The underlying type. -/
  of : Type
  /-- The groupoid. -/
  [str : Groupoid.{0} of]
  /-- Every loop has finite order. -/
  torsion : Torsion of
  /-- Loops at the same object commute. -/
  comm : Abelian of

attribute [instance] TorsionGroupoid.str

namespace TorsionGroupoid

/-- The maps are the functors. -/
instance : Category TorsionGroupoid where
  Hom A B := A.of ⥤ B.of
  id A := 𝟭 A.of
  comp F G := F ⋙ G

/-- The groupoid with one object and one arrow. -/
def point : TorsionGroupoid := ⟨Discrete PUnit, .discrete _, .discrete _⟩

/-- The product. -/
def prod (A B : TorsionGroupoid) : TorsionGroupoid :=
  ⟨A.of × B.of, A.torsion.prod B.torsion, A.comm.prod B.comm⟩

/-- The point is terminal, and the products are products. -/
instance : CartesianMonoidalCategory TorsionGroupoid :=
  .ofChosenFiniteProducts
    ⟨asEmptyCone point, IsTerminal.ofUniqueHom (fun A => (Functor.const A.of).obj ⟨⟨⟩⟩)
      fun _ _ => Functor.punit_ext' _ _⟩
    fun A B => ⟨BinaryFan.mk (P := prod A B) (CategoryTheory.Prod.fst A.of B.of)
        (CategoryTheory.Prod.snd A.of B.of),
      BinaryFan.isLimitMk (fun c => Functor.prod' c.fst c.snd) (fun _ => rfl) (fun _ => rfl)
        fun c m h₁ h₂ => by rw [← h₁, ← h₂]; rfl⟩

variable {A B D E : TorsionGroupoid}

/-- The product in the path category is `prod`. -/
theorem tensorObj_eq : (A ⊗ B : TorsionGroupoid) = prod A B := rfl

/-- The product of two maps is the product of functors. -/
theorem tensorHom_eq (F : A ⟶ D) (G : B ⟶ E) : (F ⊗ₘ G) = Functor.prod F G := rfl

/-- The product with an identity is the product of functors. -/
theorem whiskerRight_eq (F : A ⟶ D) : (F ▷ B) = Functor.prod F (𝟭 B.of) := rfl

/-- A map into a product is a pair of functors. -/
theorem lift_eq (F : A ⟶ B) (G : A ⟶ D) : lift F G = Functor.prod' F G := rfl

/-- The strict pullback. -/
def pullback (F : A ⟶ D) (G : B ⟶ D) : TorsionGroupoid :=
  haveI : (Functor.prod' (Pb.π₁ F G) (Pb.π₂ F G)).Faithful :=
    ⟨fun e => Subtype.ext (Prod.ext (congrArg Prod.fst e) (congrArg Prod.snd e))⟩
  ⟨Pb F G, (A.torsion.prod B.torsion).of_faithful (Functor.prod' (Pb.π₁ F G) (Pb.π₂ F G)),
    (A.comm.prod B.comm).of_faithful (Functor.prod' (Pb.π₁ F G) (Pb.π₂ F G))⟩

/-- The strict pullback is a pullback. -/
theorem isPullback (F : A ⟶ D) (G : B ⟶ D) :
    IsPullback (P := pullback F G) (Pb.π₁ F G) (Pb.π₂ F G) F G :=
  ⟨⟨Pb.w F G⟩, ⟨PullbackCone.IsLimit.mk _ (fun c => Pb.lift c.fst c.snd c.condition)
    (fun _ => rfl) (fun _ => rfl) fun _ _ h₁ h₂ => Pb.hom_ext h₁ h₂⟩⟩

/-- The arrows of a torsion groupoid. -/
noncomputable def arrows (A : TorsionGroupoid) : TorsionGroupoid :=
  letI : Groupoid (Arrow A.of) := .ofIsIso fun f => Arrow.isIso_of_isIso_left_of_isIso_right f
  haveI : (Functor.prod' (Arrow.leftFunc (C := A.of)) Arrow.rightFunc).Faithful :=
    ⟨fun e => Arrow.hom_ext _ _ (congrArg Prod.fst e) (congrArg Prod.snd e)⟩
  ⟨Arrow A.of, (A.torsion.prod A.torsion).of_faithful
      (Functor.prod' (Arrow.leftFunc (C := A.of)) Arrow.rightFunc),
    (A.comm.prod A.comm).of_faithful (Functor.prod' (Arrow.leftFunc (C := A.of)) Arrow.rightFunc)⟩

/-- An isomorphism of torsion groupoids is an acyclic isofibration. -/
theorem iso_acyclic (F : A ⟶ B) [IsIso F] : IsoFib F ∧ Functor.IsEquivalence F :=
  IsoFib.of_inverse (F := F) (G := inv F) (IsIso.hom_inv_id F) (IsIso.inv_hom_id F)

/-- The arrows of `A` are a path object of `A`. -/
noncomputable def pathObject (A : TorsionGroupoid) :
    PathObjectFor (fun _ _ F => Functor.IsEquivalence F) (fun _ _ F => IsoFib F) A where
  obj := arrows A
  r := { obj := fun x => Arrow.mk (𝟙 x), map := fun f => Arrow.homMk f f (by simp) }
  s := Arrow.leftFunc
  t := Arrow.rightFunc
  r_s := rfl
  r_t := rfl
  weq :=
    { faithful := ⟨fun e => congrArg CommaMorphism.left e⟩
      full := ⟨fun {x y} f => ⟨f.left,
        Arrow.hom_ext _ _ rfl ((Category.comp_id (X := x) (Y := y) _).symm.trans
          ((show _ = _ from f.w).trans (Category.id_comp (X := x) (Y := y) _)))⟩⟩
      essSurj := ⟨fun k => ⟨k.left, ⟨Arrow.isoMk (Iso.refl _) (asIso k.hom) (by simp)⟩⟩⟩ }
  fib := fun k => by
    rintro ⟨x, y⟩ ⟨f, g⟩
    exact ⟨Arrow.mk (inv f ≫ k.hom ≫ g), Arrow.homMk f g (IsIso.hom_inv_id_assoc f _), rfl⟩

/-- **The small torsion groupoids form a path category.** -/
noncomputable instance : PathCategory TorsionGroupoid where
  Fib A B F := IsoFib F
  Weq A B F := Functor.IsEquivalence F
  fib_comp F G hF hG := IsoFib.comp hF hG
  exists_pullback F G _ := ⟨_, _, _, isPullback F G⟩
  fib_pullback {P X Y Z a b f p} h hp := by
    have e := (h.isoIsPullback X Y (isPullback f p)).hom
    have := h.isoIsPullback_hom_fst X Y (isPullback f p)
    rw [← this]
    exact IsoFib.comp (iso_acyclic _).1 (Pb.isoFib hp)
  acyclic_pullback {P X Y Z a b f p} h hp hw := by
    have := h.isoIsPullback_hom_fst X Y (isPullback f p)
    rw [← this]
    have h₁ := (iso_acyclic (h.isoIsPullback X Y (isPullback f p)).hom).2
    have h₂ := Pb.isEquivalence (F := f) hp hw
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₁ h₂
  two_of_six F G H h h' := isEquivalence_of_two_of_six F G H h h'
  iso F h := iso_acyclic F
  exists_section F hF h := IsoFib.exists_section hF h
  fib_terminal A := isoFib_punit _
  exists_path A := ⟨pathObject A⟩

end TorsionGroupoid

end ComputationalPaths.PathCategories
