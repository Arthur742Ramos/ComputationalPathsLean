/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.StableCategory
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Graded vector spaces form a triangulated category

For a field `K`, the category of `ℤ`-graded vector spaces with finite dimension in each degree has
the shift `(Σ X) i = X (i - 1)`.  A triangle `X ⟶ Y ⟶ Z ⟶ Σ X` is called distinguished here if the
long sequence `⋯ ⟶ X i ⟶ Y i ⟶ Z i ⟶ X (i - 1) ⟶ ⋯` is exact.  All of Verdier's axioms are proved
for these triangles, the octahedral axiom included.

An object in degree `i` is given by its dimension, so that the objects are the functions `ℤ → ℕ`
and the morphisms are families of linear maps between the spaces `Fin (X i) → K`.

## Main results

- `gradedTriangulated`: the triangulated category
- `shear_distinguished`: a distinguished triangle in which no map is zero
- `zero_not_distinguished`: a triangle with composites zero that is not distinguished
- `shift_cone_not_distinguished`: `X ⟶ X ⟶ Σ X ⟶ Σ X` on an identity is not distinguished

Over a field a complex of vector spaces is isomorphic to its homology in the derived category, so
this category is a model of the derived category of complexes whose homology has finite dimension in
each degree.  That comparison is not proved here.

## References

- Verdier, *Des catégories dérivées des catégories abéliennes*, II.1
- Gelfand–Manin, *Methods of Homological Algebra*, IV.1
-/

namespace ComputationalPaths.Path.Homotopy.GradedVectorSpaces

open StableCategory Function

/-! ## Linear algebra of exact sequences -/

section Linear

variable {K : Type*} [Field K]
  {X Y Z X' Y' Z' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup X']
  [AddCommGroup Y'] [AddCommGroup Z'] [Module K X] [Module K Y] [Module K Z] [Module K X']
  [Module K Y'] [Module K Z']

/-- Every linear map `f` over a field has a map `s` back with `f s f = f` and `s f s = s`. -/
theorem exists_quasi_inverse (f : X →ₗ[K] Y) :
    ∃ s : Y →ₗ[K] X, (∀ x, f (s (f x)) = f x) ∧ ∀ y, s (f (s y)) = s y := by
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨s, hs⟩ := LinearMap.exists_extend g
  have h : ∀ x, f (s (f x)) = f x := fun x => by
    have h1 : s (f x) = g (f.rangeRestrict x) := LinearMap.congr_fun hs (f.rangeRestrict x)
    have h2 := _root_.congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict x))
    rw [h1]
    exact h2
  exact ⟨s ∘ₗ f ∘ₗ s, fun x => by simp [h], fun y => by simp [h]⟩

/-- Maps back along an exact sequence `X ⟶ Y ⟶ Z ⟶ X' ⟶ Y'` that split it at `Y` and at `X'`. -/
theorem exists_splitting {f : X →ₗ[K] Y} {g : Y →ₗ[K] Z} {h : Z →ₗ[K] X'} {f' : X' →ₗ[K] Y'}
    (h1 : Exact f g) (h2 : Exact g h) (h3 : Exact h f') :
    ∃ (s : Y →ₗ[K] X) (t : Z →ₗ[K] Y) (w : X' →ₗ[K] Z) (s' : Y' →ₗ[K] X'),
      (∀ y, t (g y) = y - f (s y)) ∧ (∀ x, h (w x) = x - s' (f' x)) ∧ ∀ x, t (w x) = 0 := by
  obtain ⟨s, hs, -⟩ := exists_quasi_inverse f
  obtain ⟨t, ht, ht'⟩ := exists_quasi_inverse g
  obtain ⟨w, hw, -⟩ := exists_quasi_inverse h
  obtain ⟨s', hs', -⟩ := exists_quasi_inverse f'
  refine ⟨s, t - f ∘ₗ s ∘ₗ t, w - g ∘ₗ t ∘ₗ w, s' - h ∘ₗ w ∘ₗ s', fun y => ?_, fun x => ?_,
    fun x => ?_⟩
  · obtain ⟨x, hx⟩ := (h1 (y - t (g y))).1 (by rw [map_sub, ht, sub_self])
    have e : y - t (g y) = f (s y) - f (s (t (g y))) := by
      rw [← map_sub, ← map_sub, ← hx, hs]
    calc t (g y) - f (s (t (g y))) = t (g y) + (f (s y) - f (s (t (g y)))) - f (s y) := by abel
      _ = y - f (s y) := by rw [← e]; abel
  · obtain ⟨z, hz⟩ := (h3 (x - s' (f' x))).1 (by rw [map_sub, hs', sub_self])
    have e : x - s' (f' x) = h (w x) - h (w (s' (f' x))) := by
      rw [← map_sub, ← map_sub, ← hz, hw]
    calc h (w x - g (t (w x))) = h (w x) := by rw [map_sub, h2.apply_apply_eq_zero, sub_zero]
      _ = (h (w x) - h (w (s' (f' x)))) + h (w (s' (f' x))) := by abel
      _ = x - (s' (f' x) - h (w (s' (f' x)))) := by rw [← e]; abel
  · simp [ht']

/-- One degree of the axiom TR3: a map of the third terms of two exact sequences that commutes with
given maps of the other terms. -/
theorem exists_third_map {X₂ Y₂ Z₂ X₂' Y₂' : Type*} [AddCommGroup X₂] [AddCommGroup Y₂]
    [AddCommGroup Z₂] [AddCommGroup X₂'] [AddCommGroup Y₂'] [Module K X₂] [Module K Y₂]
    [Module K Z₂] [Module K X₂'] [Module K Y₂']
    {f : X →ₗ[K] Y} {g : Y →ₗ[K] Z} {h : Z →ₗ[K] X'} {f' : X' →ₗ[K] Y'}
    {f₂ : X₂ →ₗ[K] Y₂} {g₂ : Y₂ →ₗ[K] Z₂} {h₂ : Z₂ →ₗ[K] X₂'} {f₂' : X₂' →ₗ[K] Y₂'}
    (h1 : Exact f g) (h2 : Exact g h) (h3 : Exact h f')
    (k1 : Exact f₂ g₂) (k2 : Exact g₂ h₂) (k3 : Exact h₂ f₂')
    (a : X →ₗ[K] X₂) (b : Y →ₗ[K] Y₂) (a' : X' →ₗ[K] X₂') (b' : Y' →ₗ[K] Y₂')
    (e : ∀ x, b (f x) = f₂ (a x)) (e' : ∀ x, b' (f' x) = f₂' (a' x)) :
    ∃ c : Z →ₗ[K] Z₂, (∀ y, c (g y) = g₂ (b y)) ∧ ∀ z, h₂ (c z) = a' (h z) := by
  obtain ⟨s, t, -, -, ht, -, -⟩ := exists_splitting h1 h2 h3
  obtain ⟨-, -, w, s', -, hw, -⟩ := exists_splitting k1 k2 k3
  refine ⟨g₂ ∘ₗ b ∘ₗ t + w ∘ₗ a' ∘ₗ h, fun y => ?_, fun z => ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.comp_apply]
    rw [ht, h2.apply_apply_eq_zero, map_zero, map_zero, add_zero, map_sub, map_sub, e,
      k1.apply_apply_eq_zero, sub_zero]
  · simp only [LinearMap.add_apply, LinearMap.comp_apply]
    rw [map_add, k2.apply_apply_eq_zero, zero_add, hw, ← e', h3.apply_apply_eq_zero, map_zero,
      map_zero, sub_zero]

/-- One degree of the octahedral axiom, first part: maps between the third terms that commute with
the maps of the three sequences and have composite zero. -/
theorem exists_octahedral_maps {Cf Cg Cfg : Type*} [AddCommGroup Cf] [AddCommGroup Cg]
    [AddCommGroup Cfg] [Module K Cf] [Module K Cg] [Module K Cfg]
    {f : X →ₗ[K] Y} {g : Y →ₗ[K] Z} {f' : X' →ₗ[K] Y'} {g' : Y' →ₗ[K] Z'}
    {i : Y →ₗ[K] Cf} {p : Cf →ₗ[K] X'} {j : Z →ₗ[K] Cg} {q : Cg →ₗ[K] Y'}
    {k : Z →ₗ[K] Cfg} {r : Cfg →ₗ[K] X'}
    (f1 : Exact f i) (f2 : Exact i p) (f3 : Exact p f')
    (g1 : Exact g j) (g2 : Exact j q) (g3 : Exact q g')
    (c1 : Exact (g ∘ₗ f) k) (c2 : Exact k r) (c3 : Exact r (g' ∘ₗ f')) :
    ∃ (u : Cf →ₗ[K] Cfg) (v : Cfg →ₗ[K] Cg),
      (∀ y, u (i y) = k (g y)) ∧ (∀ x, r (u x) = p x) ∧
      (∀ z, v (k z) = j z) ∧ (∀ x, q (v x) = f' (r x)) ∧ ∀ x, v (u x) = 0 := by
  obtain ⟨s, t, -, -, ht, -, -⟩ := exists_splitting f1 f2 f3
  obtain ⟨-, -, w, s', -, hw, -⟩ := exists_splitting g1 g2 g3
  obtain ⟨S, T, W, S', hT, hW, hTW⟩ := exists_splitting c1 c2 c3
  simp only [LinearMap.comp_apply] at hT hW
  have kgf : ∀ x, k (g (f x)) = 0 := c1.apply_apply_eq_zero
  have gfr : ∀ x, g' (f' (r x)) = 0 := c3.apply_apply_eq_zero
  refine ⟨k ∘ₗ g ∘ₗ t + W ∘ₗ p, j ∘ₗ T + w ∘ₗ f' ∘ₗ r, fun y => ?_, fun x => ?_, fun z => ?_,
    fun x => ?_, fun x => ?_⟩ <;> simp only [LinearMap.add_apply, LinearMap.comp_apply]
  · rw [ht, f2.apply_apply_eq_zero, map_zero, add_zero, map_sub, map_sub, kgf, sub_zero]
  · rw [map_add, c2.apply_apply_eq_zero, zero_add, hW, f3.apply_apply_eq_zero, map_zero, map_zero,
      sub_zero]
  · rw [hT, c2.apply_apply_eq_zero, map_zero, map_zero, add_zero, map_sub,
      g1.apply_apply_eq_zero, sub_zero]
  · rw [map_add, g2.apply_apply_eq_zero, zero_add, hw, gfr, map_zero, sub_zero]
  · simp only [map_add, hT, hTW, c2.apply_apply_eq_zero, hW, f3.apply_apply_eq_zero, map_sub,
      map_zero, g1.apply_apply_eq_zero, sub_zero, add_zero]

/-- One degree of the octahedral axiom, second part: the third terms form an exact sequence.  The
maps with a dash are those in the degree below. -/
theorem octahedral_exact {Cf Cg Cfg Cf' Cfg' X'' : Type*} [AddCommGroup Cf] [AddCommGroup Cg]
    [AddCommGroup Cfg] [Module K Cf] [Module K Cg] [Module K Cfg] [AddCommGroup Cf']
    [AddCommGroup Cfg'] [Module K Cf'] [Module K Cfg'] [AddCommGroup X''] [Module K X'']
    {g : Y →ₗ[K] Z} {f' : X' →ₗ[K] Y'} {g' : Y' →ₗ[K] Z'}
    {i : Y →ₗ[K] Cf} {p : Cf →ₗ[K] X'} {j : Z →ₗ[K] Cg} {q : Cg →ₗ[K] Y'}
    {k : Z →ₗ[K] Cfg} {r : Cfg →ₗ[K] X'}
    {i' : Y' →ₗ[K] Cf'} {p' : Cf' →ₗ[K] X''} {k' : Z' →ₗ[K] Cfg'} {r' : Cfg' →ₗ[K] X''}
    {u : Cf →ₗ[K] Cfg} {v : Cfg →ₗ[K] Cg} {u' : Cf' →ₗ[K] Cfg'}
    (f3 : Exact p f') (f1' : Exact f' i') (f2' : Exact i' p')
    (g1 : Exact g j) (g2 : Exact j q) (g3 : Exact q g')
    (c2 : Exact k r) (c3 : Exact r (g' ∘ₗ f')) (c1' : Exact (g' ∘ₗ f') k')
    (iu : ∀ y, u (i y) = k (g y)) (ur : ∀ x, r (u x) = p x)
    (kv : ∀ z, v (k z) = j z) (vq : ∀ x, q (v x) = f' (r x)) (uv : ∀ x, v (u x) = 0)
    (iu' : ∀ y, u' (i' y) = k' (g' y)) (ur' : ∀ x, r' (u' x) = p' x) :
    Exact u v ∧ Exact v (i' ∘ₗ q) ∧ Exact (i' ∘ₗ q) u' := by
  refine ⟨fun c => ⟨fun hc => ?_, ?_⟩, fun x => ⟨fun hx => ?_, ?_⟩, fun e => ⟨fun he => ?_, ?_⟩⟩
  · obtain ⟨e, he⟩ := (f3 (r c)).1 (by rw [← vq, hc, map_zero])
    obtain ⟨z, hz⟩ := (c2 (c - u e)).1 (by rw [map_sub, ur, he, sub_self])
    obtain ⟨y, hy⟩ := (g1 z).1 (by rw [← kv, hz, map_sub, hc, uv, sub_zero])
    exact ⟨e + i y, by rw [map_add, iu, hy, hz, add_sub_cancel]⟩
  · rintro ⟨e, rfl⟩
    exact uv e
  · obtain ⟨a, ha⟩ := (f1' (q x)).1 hx
    obtain ⟨c, hc⟩ := (c3 a).1 (by
      show g' (f' a) = 0
      rw [ha, g3.apply_apply_eq_zero])
    obtain ⟨z, hz⟩ := (g2 (x - v c)).1 (by rw [map_sub, vq, hc, ha, sub_self])
    exact ⟨c + k z, by rw [map_add, kv, hz, add_sub_cancel]⟩
  · rintro ⟨c, rfl⟩
    show i' (q (v c)) = 0
    rw [vq, f1'.apply_apply_eq_zero]
  · obtain ⟨y, rfl⟩ := (f2' e).1 (by rw [← ur', he, map_zero])
    obtain ⟨a, ha⟩ := (c1' (g' y)).1 (by rw [← iu', he])
    obtain ⟨x, hx⟩ := (g3 (y - f' a)).1 (by
      rw [map_sub, ← ha]
      exact sub_self _)
    refine ⟨x, ?_⟩
    show i' (q x) = i' y
    rw [hx, map_sub, f1'.apply_apply_eq_zero, sub_zero]
  · rintro ⟨x, rfl⟩
    show u' (i' (q x)) = 0
    rw [iu', g3.apply_apply_eq_zero, map_zero]

/-- Exactness is kept by an isomorphism of sequences. -/
theorem exact_of_iso {X₂ Y₂ Z₂ : Type*} [AddCommGroup X₂] [AddCommGroup Y₂]
    [AddCommGroup Z₂] [Module K X₂] [Module K Y₂] [Module K Z₂]
    {f : X →ₗ[K] Y} {g : Y →ₗ[K] Z} {f₂ : X₂ →ₗ[K] Y₂} {g₂ : Y₂ →ₗ[K] Z₂}
    (h : Exact f g) {a : X →ₗ[K] X₂} {b : Y →ₗ[K] Y₂} {c : Z →ₗ[K] Z₂}
    (ha : Surjective a) (hb : Bijective b) (hc : Injective c)
    (e : ∀ x, b (f x) = f₂ (a x)) (e' : ∀ y, c (g y) = g₂ (b y)) : Exact f₂ g₂ := by
  intro y₂
  obtain ⟨y, rfl⟩ := hb.2 y₂
  rw [← e', map_eq_zero_iff c hc, h y]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨a x, (e x).symm⟩
  · rintro ⟨x₂, hx⟩
    obtain ⟨x, rfl⟩ := ha x₂
    exact ⟨x, hb.1 ((e x).trans hx)⟩

/-- A finite-dimensional vector space is isomorphic to some `Fin n → K`. -/
theorem exists_coordinates (E : Type*) [AddCommGroup E] [Module K E] [Module.Finite K E] :
    ∃ n : ℕ, Nonempty (E ≃ₗ[K] (Fin n → K)) :=
  ⟨_, ⟨(Module.finBasis K E).equivFun⟩⟩

/-- One degree of the completion of a map to a triangle: the third term is the cokernel of `f` plus
the kernel of the map `f'` in the degree below. -/
theorem exists_cone [Module.Finite K Y] [Module.Finite K X'] (f : X →ₗ[K] Y) (f' : X' →ₗ[K] Y') :
    ∃ (n : ℕ) (g : Y →ₗ[K] (Fin n → K)) (h : (Fin n → K) →ₗ[K] X'),
      Exact f g ∧ Exact g h ∧ Exact h f' := by
  obtain ⟨n, ⟨e⟩⟩ := exists_coordinates (K := K) ((Y ⧸ LinearMap.range f) × LinearMap.ker f')
  refine ⟨n, e.toLinearMap ∘ₗ LinearMap.inl K _ _ ∘ₗ (LinearMap.range f).mkQ,
    (LinearMap.ker f').subtype ∘ₗ LinearMap.snd K _ _ ∘ₗ e.symm.toLinearMap,
    fun y => ?_, fun z => ?_, fun x => ?_⟩
  · simp
  · obtain ⟨⟨y, x⟩, rfl⟩ := e.surjective z
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    constructor
    · intro h
      have hx : x = 0 := by simpa using h
      exact ⟨y, by simp [hx]⟩
    · rintro ⟨y', h⟩
      have h' := e.injective h
      have hx : x = 0 := (_root_.congrArg Prod.snd h').symm
      simp [hx]
  · constructor
    · intro h
      exact ⟨e (0, ⟨x, h⟩), by simp⟩
    · rintro ⟨z, rfl⟩
      exact (e.symm z).2.2

end Linear

/-! ## The categories -/

variable (K : Type) [Field K]

/-- Vector spaces of finite dimension: the object `n` is `Fin n → K`, and a morphism is a linear
map. -/
def vect : PreAdditiveCategory.{0} where
  Obj := ℕ
  Hom m n := (Fin m → K) →ₗ[K] (Fin n → K)
  id _ := LinearMap.id
  comp f g := g ∘ₗ f
  add f g := f + g
  zero _ _ := 0
  neg f := -f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  neg_add_cancel := neg_add_cancel
  add_comp _ _ h := LinearMap.comp_add _ _ h
  comp_add _ _ _ := rfl

/-- The space of dimension zero is a zero object. -/
def vectZero : ZeroObject (vect K) :=
  ZeroObject.ofIdEqZero (0 : ℕ) (LinearMap.ext fun _ => funext fun i => i.elim0)

/-- Graded vector spaces with finite dimension in each degree: the object `X` is `Fin (X i) → K` in
degree `i`, and a morphism is a linear map in each degree. -/
def gradedVect : PreAdditiveCategory.{0} where
  Obj := ℤ → ℕ
  Hom X Y := ∀ i, (Fin (X i) → K) →ₗ[K] (Fin (Y i) → K)
  id _ _ := LinearMap.id
  comp f g i := g i ∘ₗ f i
  add f g i := f i + g i
  zero _ _ _ := 0
  neg f i := -f i
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  add_assoc _ _ _ := funext fun _ => add_assoc _ _ _
  add_comm _ _ := funext fun _ => add_comm _ _
  zero_add _ := funext fun _ => zero_add _
  neg_add_cancel _ := funext fun _ => neg_add_cancel _
  add_comp _ _ _ := funext fun _ => LinearMap.comp_add _ _ _
  comp_add _ _ _ := rfl

/-- The zero object. -/
def gradedZero : ZeroObject (gradedVect K) :=
  ZeroObject.ofIdEqZero (fun _ => 0 : ℤ → ℕ)
    (funext fun _ => LinearMap.ext fun _ => funext fun i => i.elim0)

/-- An object that is zero in the sense of the category has dimension zero in every degree. -/
theorem dim_eq_zero {X : ℤ → ℕ}
    (h : (gradedVect K).id X = (gradedVect K).zero X X) (i : ℤ) : X i = 0 := by
  by_contra hi
  have e := congrFun (LinearMap.congr_fun (congrFun h i) fun _ => 1) ⟨0, Nat.pos_of_ne_zero hi⟩
  exact one_ne_zero (α := K) e

/-- Coordinates on the sum of two spaces. -/
def sumCoordinates (m n : ℕ) : ((Fin m → K) × (Fin n → K)) ≃ₗ[K] (Fin (m + n) → K) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) K K).symm.trans
    (LinearEquiv.funCongrLeft K K finSumFinEquiv.symm)

/-- The biproduct is the sum in each degree. -/
def gradedBiproduct (X Y : (gradedVect K).Obj) : Biproduct (gradedVect K) X Y where
  obj := fun i => X i + Y i
  inl i := (sumCoordinates K (X i) (Y i)).toLinearMap ∘ₗ LinearMap.inl K _ _
  inr i := (sumCoordinates K (X i) (Y i)).toLinearMap ∘ₗ LinearMap.inr K _ _
  fst i := LinearMap.fst K _ _ ∘ₗ (sumCoordinates K (X i) (Y i)).symm.toLinearMap
  snd i := LinearMap.snd K _ _ ∘ₗ (sumCoordinates K (X i) (Y i)).symm.toLinearMap
  inl_fst := funext fun i => LinearMap.ext fun x => by
    show ((sumCoordinates K (X i) (Y i)).symm (sumCoordinates K (X i) (Y i) (x, 0))).1 = x
    rw [LinearEquiv.symm_apply_apply]
  inr_snd := funext fun i => LinearMap.ext fun y => by
    show ((sumCoordinates K (X i) (Y i)).symm (sumCoordinates K (X i) (Y i) (0, y))).2 = y
    rw [LinearEquiv.symm_apply_apply]
  inl_snd := funext fun i => LinearMap.ext fun x => by
    show ((sumCoordinates K (X i) (Y i)).symm (sumCoordinates K (X i) (Y i) (x, 0))).2 = 0
    rw [LinearEquiv.symm_apply_apply]
  inr_fst := funext fun i => LinearMap.ext fun y => by
    show ((sumCoordinates K (X i) (Y i)).symm (sumCoordinates K (X i) (Y i) (0, y))).1 = 0
    rw [LinearEquiv.symm_apply_apply]
  total := funext fun i => LinearMap.ext fun z => by
    obtain ⟨⟨x, y⟩, rfl⟩ := (sumCoordinates K (X i) (Y i)).surjective z
    show sumCoordinates K (X i) (Y i)
          (((sumCoordinates K (X i) (Y i)).symm (sumCoordinates K (X i) (Y i) (x, y))).1, 0) +
        sumCoordinates K (X i) (Y i)
          (0, ((sumCoordinates K (X i) (Y i)).symm (sumCoordinates K (X i) (Y i) (x, y))).2) =
      sumCoordinates K (X i) (Y i) (x, y)
    rw [LinearEquiv.symm_apply_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-! ## The shift -/

/-- A family indexed by `i - 1` comes from a family indexed by `i`. -/
theorem exists_unshift {P : ℤ → Type} (g : ∀ i, P (i - 1)) :
    ∃ f : ∀ i, P i, ∀ i, f (i - 1) = g i := by
  have key : ∀ i j (h : j - 1 = i), ((Int.add_sub_cancel i 1) ▸ g (i + 1) : P i) = h ▸ g j := by
    intro i j h
    obtain rfl : j = i + 1 := by omega
    rfl
  exact ⟨fun i => (Int.add_sub_cancel i 1) ▸ g (i + 1), fun i => key (i - 1) i rfl⟩

/-- The shift moves everything up by one degree: `(Σ X) i = X (i - 1)`. -/
def gradedShift : ShiftFunctor (gradedVect K) where
  shiftObj X i := X (i - 1)
  shiftHom f i := f (i - 1)
  shift_id _ := rfl
  shift_comp _ _ := rfl
  shift_add _ _ := rfl
  shift_faithful {X Y f g} h := funext fun i => by
    have e : f (i + 1 - 1) = g (i + 1 - 1) := congrFun h (i + 1)
    rwa [Int.add_sub_cancel] at e
  shift_full {X Y} g :=
    (exists_unshift (P := fun i => (Fin (X i) → K) →ₗ[K] (Fin (Y i) → K)) g).imp
      fun _ h => funext h
  shift_essSurj Y := by
    obtain ⟨X, hX⟩ := exists_unshift (P := fun _ => ℕ) Y
    obtain rfl : (fun i => X (i - 1)) = Y := funext hX
    exact ⟨X, (gradedVect K).id _, PreAdditiveCategory.isIso_id _⟩

/-! ## The triangulation -/

variable {K}

/-- The distinguished triangles: the long sequence
`⋯ ⟶ X i ⟶ Y i ⟶ Z i ⟶ X (i - 1) ⟶ ⋯` is exact at every place. -/
structure LongExact (S : Triangle (gradedVect K) (gradedShift K)) : Prop where
  /-- Exact at `Y`. -/
  at_Y : ∀ i, Exact (S.f i) (S.g i)
  /-- Exact at `Z`. -/
  at_Z : ∀ i, Exact (S.g i) (S.h i)
  /-- Exact at `X`, in the degree below. -/
  at_X : ∀ i, Exact (S.h i) (S.f (i - 1))

/-- An isomorphism of graded spaces is bijective in each degree. -/
theorem bijective_of_isIso {X Y : (gradedVect K).Obj} {f : (gradedVect K).Hom X Y}
    (h : PreAdditiveCategory.IsIso f) (i : ℤ) : Bijective (f i) := by
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨LeftInverse.injective (g := g i) fun x => LinearMap.congr_fun (congrFun h1 i) x,
    RightInverse.surjective (g := g i) fun y => LinearMap.congr_fun (congrFun h2 i) y⟩

/-- The sign in the rotation doesn't change exactness on the left. -/
theorem exact_neg_left {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module K X] [Module K Y] [Module K Z] {f : X →ₗ[K] Y} {g : Y →ₗ[K] Z} :
    Exact (-f) g ↔ Exact f g := by
  refine forall_congr' fun y => iff_congr Iff.rfl ⟨?_, ?_⟩ <;> rintro ⟨x, rfl⟩ <;>
    exact ⟨-x, by simp⟩

/-- The sign in the rotation doesn't change exactness on the right. -/
theorem exact_neg_right {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module K X] [Module K Y] [Module K Z] {f : X →ₗ[K] Y} {g : Y →ₗ[K] Z} :
    Exact f (-g) ↔ Exact f g :=
  forall_congr' fun y => iff_congr (by simp) Iff.rfl

theorem longExact_iso {S₁ S₂ : Triangle (gradedVect K) (gradedShift K)}
    (m : TriangleMorphism S₁ S₂) (hm : m.IsIso) (h : LongExact S₁) : LongExact S₂ := by
  have ef : ∀ i x, m.g_map i (S₁.f i x) = S₂.f i (m.f_map i x) := fun i x =>
    LinearMap.congr_fun (congrFun m.comm_f i) x
  have eg : ∀ i x, m.h_map i (S₁.g i x) = S₂.g i (m.g_map i x) := fun i x =>
    LinearMap.congr_fun (congrFun m.comm_g i) x
  have eh : ∀ i x, m.f_map (i - 1) (S₁.h i x) = S₂.h i (m.h_map i x) := fun i x =>
    LinearMap.congr_fun (congrFun m.comm_h i) x
  have ba := bijective_of_isIso hm.1
  have bb := bijective_of_isIso hm.2.1
  have bc := bijective_of_isIso hm.2.2
  exact ⟨fun i => exact_of_iso (h.at_Y i) (ba i).2 (bb i) (bc i).1 (ef i) (eg i),
    fun i => exact_of_iso (h.at_Z i) (bb i).2 (bc i) (ba (i - 1)).1 (eg i) (eh i),
    fun i => exact_of_iso (h.at_X i) (bc i).2 (ba (i - 1)) (bb (i - 1)).1 (eh i) (ef (i - 1))⟩

theorem longExact_identity (O : ZeroObject (gradedVect K)) (X : (gradedVect K).Obj) :
    LongExact ⟨X, X, O.zero, (gradedVect K).id X, (gradedVect K).zero _ _,
      (gradedVect K).zero _ _⟩ := by
  have h0 : ∀ i (z : Fin (O.zero i) → K), z = 0 := fun i z =>
    LinearMap.congr_fun (congrFun O.id_eq_zero i) z
  refine ⟨fun i y => ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩,
    fun i z => ⟨fun _ => ⟨0, (h0 i z).symm⟩, fun _ => rfl⟩,
    fun i x => ⟨fun hx => ⟨0, Eq.symm hx⟩, ?_⟩⟩
  rintro ⟨z, rfl⟩
  rfl

theorem longExact_complete {X Y : (gradedVect K).Obj} (f : (gradedVect K).Hom X Y) :
    ∃ (Z : (gradedVect K).Obj) (g : (gradedVect K).Hom Y Z)
      (h : (gradedVect K).Hom Z ((gradedShift K).shiftObj X)), LongExact ⟨X, Y, Z, f, g, h⟩ := by
  choose Z g h h1 h2 h3 using fun i : ℤ => exists_cone (f i) (f (i - 1))
  exact ⟨Z, g, h, h1, h2, h3⟩

theorem longExact_rotate (S : Triangle (gradedVect K) (gradedShift K)) :
    LongExact S ↔ LongExact S.rotate := by
  constructor
  · intro h
    exact ⟨h.at_Z, fun i => exact_neg_right.2 (h.at_X i),
      fun i => exact_neg_left.2 (h.at_Y (i - 1))⟩
  · intro h
    refine ⟨fun i => ?_, h.at_Y, fun i => exact_neg_right.1 (h.at_Z i)⟩
    have e : Exact (S.f (i + 1 - 1)) (S.g (i + 1 - 1)) := exact_neg_left.1 (h.at_X (i + 1))
    rwa [Int.add_sub_cancel] at e

theorem longExact_extend {S₁ S₂ : Triangle (gradedVect K) (gradedShift K)} (h₁ : LongExact S₁)
    (h₂ : LongExact S₂) (a : (gradedVect K).Hom S₁.X S₂.X) (b : (gradedVect K).Hom S₁.Y S₂.Y)
    (e : (gradedVect K).comp S₁.f b = (gradedVect K).comp a S₂.f) :
    ∃ m : TriangleMorphism S₁ S₂, m.f_map = a ∧ m.g_map = b := by
  have e' : ∀ i x, b i (S₁.f i x) = S₂.f i (a i x) := fun i x =>
    LinearMap.congr_fun (congrFun e i) x
  choose c hg hh using fun i : ℤ => exists_third_map (h₁.at_Y i) (h₁.at_Z i) (h₁.at_X i)
    (h₂.at_Y i) (h₂.at_Z i) (h₂.at_X i) (a i) (b i) (a (i - 1)) (b (i - 1)) (e' i) (e' (i - 1))
  exact ⟨⟨a, b, c, e, funext fun i => LinearMap.ext (hg i),
    funext fun i => LinearMap.ext fun z => (hh i z).symm⟩, rfl, rfl⟩

theorem longExact_octahedral : OctahedralAxiom (LongExact (K := K)) := by
  intro X Y Z Cf Cg Cfg f g i p j q k r hf hg hc
  choose u v iu ur kv vq uv using fun n : ℤ =>
    exists_octahedral_maps (hf.at_Y n) (hf.at_Z n) (hf.at_X n) (hg.at_Y n) (hg.at_Z n) (hg.at_X n)
      (hc.at_Y n) (hc.at_Z n) (hc.at_X n)
  have ex := fun n : ℤ => octahedral_exact (hf.at_X n) (hf.at_Y (n - 1)) (hf.at_Z (n - 1))
    (hg.at_Y n) (hg.at_Z n) (hg.at_X n) (hc.at_Z n) (hc.at_X n) (hc.at_Y (n - 1))
    (iu n) (ur n) (kv n) (vq n) (uv n) (iu (n - 1)) (ur (n - 1))
  exact ⟨u, v, ⟨fun n => (ex n).1, fun n => (ex n).2.1, fun n => (ex n).2.2⟩,
    funext fun n => LinearMap.ext (iu n), funext fun n => LinearMap.ext (ur n),
    funext fun n => LinearMap.ext (kv n), funext fun n => LinearMap.ext (vq n)⟩

/-- Verdier's axioms hold for the triangles with an exact long sequence. -/
theorem gradedTriangulation : IsTriangulation (gradedVect K) (gradedShift K) LongExact where
  iso_closed := longExact_iso
  identity := longExact_identity
  complete := longExact_complete
  rotate := longExact_rotate
  extend := longExact_extend
  octahedral := longExact_octahedral

variable (K)

/-- Graded vector spaces of finite dimension in each degree form a triangulated category. -/
def gradedTriangulated : TriangulatedCategory.{0} where
  cat := gradedVect K
  zeroObj := gradedZero K
  biprod := gradedBiproduct K
  shift := gradedShift K
  distinguished := LongExact
  triangulation := gradedTriangulation

/-! ## Triangles that are distinguished, and triangles that are not -/

/-- The object with the dimension `n` in every degree.  It is equal to its shift. -/
def constant (n : ℕ) : (gradedVect K).Obj := fun _ => n

/-- The map `(x, y) ↦ (y, 0)`. -/
def shear : (Fin 2 → K) →ₗ[K] (Fin 2 → K) where
  toFun v := ![v 1, 0]
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

/-- Its kernel is its image. -/
theorem shear_exact : Exact (shear K) (shear K) := by
  intro v
  constructor
  · intro h
    have h1 : v 1 = 0 := congrFun h 0
    refine ⟨![0, v 0], ?_⟩
    ext i
    fin_cases i
    · rfl
    · exact h1.symm
  · rintro ⟨w, rfl⟩
    ext i
    fin_cases i <;> rfl

theorem shear_ne_zero : shear K ≠ 0 := by
  intro h
  exact one_ne_zero (α := K) (congrFun (LinearMap.congr_fun h ![0, 1]) 0)

/-- The triangle with the same linear map in all places and degrees. -/
def constantTriangle {n : ℕ} (f : (Fin n → K) →ₗ[K] (Fin n → K)) :
    Triangle (gradedTriangulated K).cat (gradedTriangulated K).shift where
  X := constant K n
  Y := constant K n
  Z := constant K n
  f _ := f
  g _ := f
  h _ := f

/-- It is distinguished exactly if the kernel of the map is its image. -/
theorem constantTriangle_distinguished {n : ℕ} (f : (Fin n → K) →ₗ[K] (Fin n → K)) :
    (gradedTriangulated K).distinguished (constantTriangle K f) ↔ Exact f f :=
  ⟨fun h => h.at_Y 0, fun h => ⟨fun _ => h, fun _ => h, fun _ => h⟩⟩

/-- A distinguished triangle in which no map is zero. -/
theorem shear_distinguished :
    (gradedTriangulated K).distinguished (constantTriangle K (shear K)) :=
  (constantTriangle_distinguished K _).2 (shear_exact K)

/-- The composite of its first two maps, as a path to zero that comes from the axioms. -/
noncomputable def shear_path :
    Path ((gradedVect K).comp (constantTriangle K (shear K)).f (constantTriangle K (shear K)).g)
      ((gradedVect K).zero (constant K 2) (constant K 2)) :=
  (gradedTriangulated K).compPath (shear_distinguished K)

/-- Three zero maps between lines have composites zero, but they are not a distinguished
triangle. -/
theorem zero_not_distinguished :
    ExactTriangle (constantTriangle K (n := 1) 0) ∧
      ¬ (gradedTriangulated K).distinguished (constantTriangle K (n := 1) 0) := by
  refine ⟨⟨rfl, rfl⟩, fun h => ?_⟩
  obtain ⟨x, hx⟩ := ((constantTriangle_distinguished K 0).1 h fun _ => 1).1 rfl
  exact one_ne_zero (α := K) (congrFun hx 0).symm

/-- The identity, in all three places, is not a distinguished triangle. -/
theorem identities_not_distinguished :
    ¬ (gradedTriangulated K).distinguished (constantTriangle K (n := 1) LinearMap.id) := by
  intro h
  have e : (fun _ => 1 : Fin 1 → K) = 0 :=
    ((constantTriangle_distinguished K _).1 h fun _ => 1).2 ⟨fun _ => 1, rfl⟩
  exact one_ne_zero (α := K) (congrFun e 0)

/-- The third object on an identity is zero, not the shift: `X ⟶ X ⟶ Σ X ⟶ Σ X` with the maps
`id, 0, 0` is not distinguished unless `X` is zero in every degree. -/
theorem shift_cone_not_distinguished {X : (gradedTriangulated K).cat.Obj} {i : ℤ} (hX : X i ≠ 0) :
    ¬ (gradedTriangulated K).distinguished
      ⟨X, X, (gradedTriangulated K).shift.shiftObj X, (gradedTriangulated K).cat.id X,
        (gradedTriangulated K).cat.zero _ _, (gradedTriangulated K).cat.zero _ _⟩ := fun h =>
  hX (dim_eq_zero K
    ((gradedTriangulated K).triangulation.id_eq_zero_of_shift_cone (gradedZero K) h) i)

/-- The distinguished triangles are not closed under all morphisms of triangles: there is one with a
morphism to a triangle that is not distinguished. -/
theorem not_closed_under_morphisms :
    ∃ S₁ S₂ : Triangle (gradedTriangulated K).cat (gradedTriangulated K).shift,
      (gradedTriangulated K).distinguished S₁ ∧ Nonempty (TriangleMorphism S₁ S₂) ∧
        ¬ (gradedTriangulated K).distinguished S₂ :=
  ⟨_, _, shear_distinguished K, ⟨TriangleMorphism.zero _ _⟩, identities_not_distinguished K⟩

end ComputationalPaths.Path.Homotopy.GradedVectorSpaces
