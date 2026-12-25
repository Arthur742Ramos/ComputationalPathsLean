/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.Step
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Homotopy.StableCategory
import ComputationalPaths.Path.Homotopy.GradedVectorSpaces

/-!
# Quasi-isomorphisms, localization, triangulations and t-structures

The notions that go into the derived category of an abelian category, with some of the equations
given as paths: chain complexes and the maps they induce on homology, the localization of a
category at a class of morphisms, triangulated structures, and t-structures.

## Key Results

- `DerivedStep`: rewrite steps for paths: cancellation, and maps on objects applied to composites
- `HomologyAt`, `QuasiIsoData`, `IsQuasiIso`: homology in one degree, and the chain maps that
  induce isomorphisms on it.  `isIso_transfer` says that the choice of the homology objects doesn't
  matter.
- `shear_isQuasiIso`: a quasi-isomorphism that is not an isomorphism.  `zero_not_quasiIso`: the
  zero map of a complex with homology is none.
- `LocalizationData`: localization of a category at a class of morphisms, with the universal
  property.  `arrowLocalization` is the example `0 ⟶ 1`.
- `DerivedCatData`: a triangulated structure on a category, with Verdier's axioms TR1 to TR4
- `TStructureData`: t-structures.  The truncations are proved to have their universal properties in
  `TStructureData.truncation_ge` and `TStructureData.truncation_le`.
- `gradedTStructure`: the standard t-structure on graded vector spaces.  `graded_heart_iff` finds
  its heart, the spaces in degree zero.

## What is not here

The derived category itself is not constructed: `DerivedCatData` doesn't say that the category is
the localization of a category of complexes at the quasi-isomorphisms.  `LeftDerivedFunctor` and
`RightDerivedFunctor` are functors between the underlying categories and don't record the universal
property of a derived functor.

## References

- Verdier, *Des catégories dérivées des catégories abéliennes*
- Gelfand–Manin, *Methods of Homological Algebra*
- Gabriel–Zisman, *Calculus of Fractions and Homotopy Theory*
- Beilinson–Bernstein–Deligne, *Faisceaux pervers*
- Lurie, *Higher Algebra*, 1.2.1
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace DerivedCategories

open Homotopy.StableCategory Homotopy.GradedVectorSpaces
open Homotopy.StableCategory.PreAdditiveCategory (IsIso)

universe u v

/-! ## Derived category step relation -/

/-- Rewrite steps between paths, with the names of the constructions on categories whose object
maps they are used for.  They are laws of paths in any type: they say nothing about homology or
distinguished triangles. -/
inductive DerivedStep : {A : Type u} → {a b : A} → Path a b → Path a b → Type (u + 1)
  /-- The constant path, unchanged. -/
  | qi_refl {A : Type u} (a : A) :
      DerivedStep (Path.refl a) (Path.refl a)
  /-- A path followed by its reverse cancels. -/
  | qi_comp_cancel {A : Type u} {a b : A} (p : Path a b) :
      DerivedStep (Path.trans p (Path.symm p)) (Path.refl a)
  /-- The reverse of a path followed by the path cancels. -/
  | qi_symm_cancel {A : Type u} {a b : A} (p : Path a b) :
      DerivedStep (Path.trans (Path.symm p) p) (Path.refl b)
  /-- A map of objects, such as `LocalizationData.locMap`, takes a composite of paths to the
  composite of the images. -/
  | localize_compose {A B : Type u} (L : A → B) {a b c : A}
      (f : Path a b) (g : Path b c) :
      DerivedStep (Path.congrArg L (Path.trans f g))
        (Path.trans (Path.congrArg L f) (Path.congrArg L g))
  /-- Applying two maps of objects, such as two shifts, one after the other is applying their
  composite. -/
  | shift_compose {A : Type u} (σ τ : A → A) {a b : A} (p : Path a b) :
      DerivedStep (Path.congrArg σ (Path.congrArg τ p)) (Path.congrArg (fun x => σ (τ x)) p)
  /-- In the triangle with sides `p`, `q` and their composite, going back along `p` and then
  along the composite is `q`. -/
  | triangle_rotate {A : Type u} {a b c : A} (p : Path a b) (q : Path b c) :
      DerivedStep (Path.trans (Path.symm p) (Path.trans p q)) q

/-! ## DerivedStep soundness -/

theorem derivedstep_toEq {A : Type u} {a b : A} {p q : Path a b}
    (h : DerivedStep p q) : p.toEq = q.toEq := by
  cases h with
  | qi_refl => rfl
  | qi_comp_cancel p => simp
  | qi_symm_cancel p => simp
  | localize_compose L f g => rfl
  | shift_compose σ τ p => rfl
  | triangle_rotate p q => rfl

/-- A step in the derived category is a rewrite equivalence. -/
noncomputable def derivedstep_rweq {A : Type u} {a b : A} {p q : Path a b}
    (h : DerivedStep p q) : RwEq p q := by
  cases h with
  | qi_refl => exact RwEq.refl _
  | qi_comp_cancel p => exact rweq_of_step (Step.trans_symm p)
  | qi_symm_cancel p => exact rweq_of_step (Step.symm_trans p)
  | localize_compose L f g => exact rweq_of_eq (Path.congrArg_trans L f g)
  | shift_compose σ τ p => exact rweq_of_eq (Path.congrArg_comp σ τ p).symm
  | triangle_rotate p q => exact rweq_of_step (Step.trans_cancel_right p q)

/-! ## Chain complex data -/

/-- A chain complex in a pre-additive category. -/
structure ChainComplex (C : PreAdditiveCategory) where
  /-- Object at each degree. -/
  obj : Int → C.Obj
  /-- Differential d_n : C_n → C_{n-1}. -/
  diff : ∀ n : Int, C.Hom (obj n) (obj (n - 1))
  /-- d² = 0 condition. -/
  diff_sq : ∀ n : Int, C.comp (diff n) (diff (n - 1)) = C.zero (obj n) (obj (n - 1 - 1))

/-- A chain map between chain complexes. -/
structure ChainMap {C : PreAdditiveCategory}
    (X Y : ChainComplex C) where
  /-- Component maps. -/
  component : ∀ n : Int, C.Hom (X.obj n) (Y.obj n)
  /-- Commuting with differentials. -/
  comm : ∀ n : Int,
    C.comp (X.diff n) (component (n - 1)) =
    C.comp (component n) (Y.diff n)

/-- Identity chain map. -/
noncomputable def ChainMap.id {C : PreAdditiveCategory} (X : ChainComplex C) :
    ChainMap X X where
  component := fun n => C.id (X.obj n)
  comm := fun n => by rw [C.comp_id, C.id_comp]

/-- Composition of chain maps. -/
noncomputable def ChainMap.comp {C : PreAdditiveCategory}
    {X Y Z : ChainComplex C}
    (f : ChainMap X Y) (g : ChainMap Y Z) : ChainMap X Z where
  component := fun n => C.comp (f.component n) (g.component n)
  comm := fun n => by
    calc
      C.comp (X.diff n) (C.comp (f.component (n - 1)) (g.component (n - 1)))
          = C.comp (C.comp (X.diff n) (f.component (n - 1))) (g.component (n - 1)) := by
              symm
              exact C.assoc _ _ _
      _ = C.comp (C.comp (f.component n) (Y.diff n)) (g.component (n - 1)) := by
            rw [f.comm n]
      _ = C.comp (f.component n) (C.comp (Y.diff n) (g.component (n - 1))) := by
            exact C.assoc _ _ _
      _ = C.comp (f.component n) (C.comp (g.component n) (Z.diff n)) := by
            rw [g.comm n]
      _ = C.comp (C.comp (f.component n) (g.component n)) (Z.diff n) := by
            symm
            exact C.assoc _ _ _

/-! ## Homology -/

/-- The homology of a chain complex at the object of degree `n - 1`, between `d n` and `d (n - 1)`:
a kernel of `d (n - 1)`, and a cokernel of the map from degree `n` to this kernel.  The degree is
written `n - 1` because both differentials then have the types of `ChainComplex`. -/
structure HomologyAt {C : PreAdditiveCategory} (X : ChainComplex C) (n : Int) where
  /-- The cycles. -/
  cycles : C.Obj
  /-- The inclusion of the cycles. -/
  incl : C.Hom cycles (X.obj (n - 1))
  /-- The differential is zero on cycles. -/
  incl_diff : C.comp incl (X.diff (n - 1)) = C.zero _ _
  /-- A map on which the differential is zero comes from a map to the cycles. -/
  lift : ∀ {A : C.Obj} (a : C.Hom A (X.obj (n - 1))), C.comp a (X.diff (n - 1)) = C.zero _ _ →
    ∃ c : C.Hom A cycles, C.comp c incl = a
  /-- There is only one such map. -/
  lift_unique : ∀ {A : C.Obj} (a b : C.Hom A cycles), C.comp a incl = C.comp b incl → a = b
  /-- The differential from degree `n`, as a map to the cycles. -/
  bound : C.Hom (X.obj n) cycles
  /-- It is the differential. -/
  bound_incl : C.comp bound incl = X.diff n
  /-- The homology. -/
  obj : C.Obj
  /-- The projection from the cycles. -/
  proj : C.Hom cycles obj
  /-- Boundaries are zero in homology. -/
  bound_proj : C.comp bound proj = C.zero _ _
  /-- A map from the cycles that is zero on boundaries comes from a map on homology. -/
  desc : ∀ {A : C.Obj} (a : C.Hom cycles A), C.comp bound a = C.zero _ _ →
    ∃ c : C.Hom obj A, C.comp proj c = a
  /-- There is only one such map. -/
  desc_unique : ∀ {A : C.Obj} (a b : C.Hom obj A), C.comp proj a = C.comp proj b → a = b

/-- `φ` is the map induced on homology by a chain map: some map of the cycles commutes with the
chain map and with `φ`. -/
def InducedOnHomology {C : PreAdditiveCategory} {X Y : ChainComplex C} (f : ChainMap X Y) {n : Int}
    (hX : HomologyAt X n) (hY : HomologyAt Y n) (φ : C.Hom hX.obj hY.obj) : Prop :=
  ∃ z : C.Hom hX.cycles hY.cycles,
    C.comp z hY.incl = C.comp hX.incl (f.component (n - 1)) ∧ C.comp hX.proj φ = C.comp z hY.proj

section Homology

variable {C : PreAdditiveCategory} {X Y Z : ChainComplex C} {n : Int}

/-- A chain map induces a map on homology. -/
theorem exists_induced (f : ChainMap X Y) (hX : HomologyAt X n) (hY : HomologyAt Y n) :
    ∃ φ, InducedOnHomology f hX hY φ := by
  obtain ⟨z, hz⟩ := hY.lift (C.comp hX.incl (f.component (n - 1))) (by
    rw [C.assoc, ← f.comm, ← C.assoc, hX.incl_diff, PreAdditiveCategory.zero_comp])
  obtain ⟨φ, hφ⟩ := hX.desc (C.comp z hY.proj) (by
    have e : C.comp hX.bound z = C.comp (f.component n) hY.bound := hY.lift_unique _ _ (by
      rw [C.assoc, hz, ← C.assoc, hX.bound_incl, f.comm, C.assoc, hY.bound_incl])
    rw [← C.assoc, e, C.assoc, hY.bound_proj, PreAdditiveCategory.comp_zero])
  exact ⟨φ, z, hz, hφ⟩

/-- It induces only one. -/
theorem induced_unique {f : ChainMap X Y} {hX : HomologyAt X n} {hY : HomologyAt Y n}
    {φ ψ : C.Hom hX.obj hY.obj} (h : InducedOnHomology f hX hY φ)
    (k : InducedOnHomology f hX hY ψ) : φ = ψ := by
  obtain ⟨z, hz, h⟩ := h
  obtain ⟨w, hw, k⟩ := k
  obtain rfl := hY.lift_unique z w (hz.trans hw.symm)
  exact hX.desc_unique _ _ (h.trans k.symm)

theorem induced_id (hX : HomologyAt X n) : InducedOnHomology (ChainMap.id X) hX hX (C.id _) :=
  ⟨C.id _, by rw [C.id_comp]; exact (C.comp_id _).symm, by rw [C.comp_id, C.id_comp]⟩

theorem induced_comp {f : ChainMap X Y} {g : ChainMap Y Z} {hX : HomologyAt X n}
    {hY : HomologyAt Y n} {hZ : HomologyAt Z n} {φ : C.Hom hX.obj hY.obj}
    {ψ : C.Hom hY.obj hZ.obj} (h : InducedOnHomology f hX hY φ)
    (k : InducedOnHomology g hY hZ ψ) :
    InducedOnHomology (ChainMap.comp f g) hX hZ (C.comp φ ψ) := by
  obtain ⟨z, hz, h⟩ := h
  obtain ⟨w, hw, k⟩ := k
  refine ⟨C.comp z w, ?_, by rw [← C.assoc, h, C.assoc, k, C.assoc]⟩
  show _ = C.comp hX.incl (C.comp (f.component (n - 1)) (g.component (n - 1)))
  rw [C.assoc, hw, ← C.assoc, hz, C.assoc]

theorem ChainMap.id_comp' (f : ChainMap X Y) : ChainMap.comp (ChainMap.id X) f = f := by
  obtain ⟨c, h⟩ := f
  simp only [ChainMap.comp, ChainMap.id, C.id_comp]

theorem ChainMap.comp_id' (f : ChainMap X Y) : ChainMap.comp f (ChainMap.id Y) = f := by
  obtain ⟨c, h⟩ := f
  simp only [ChainMap.comp, ChainMap.id, C.comp_id]

/-- Two choices of the homology are isomorphic by the map that the identity induces. -/
theorem induced_id_isIso {h₁ h₂ : HomologyAt X n} {φ : C.Hom h₁.obj h₂.obj}
    (h : InducedOnHomology (ChainMap.id X) h₁ h₂ φ) : IsIso φ := by
  obtain ⟨ψ, k⟩ := exists_induced (ChainMap.id X) h₂ h₁
  have e₁ := induced_comp h k
  have e₂ := induced_comp k h
  rw [ChainMap.id_comp'] at e₁ e₂
  exact ⟨ψ, induced_unique e₁ (induced_id h₁), induced_unique e₂ (induced_id h₂)⟩

theorem isIso_comp {A B D : C.Obj} {f : C.Hom A B} {g : C.Hom B D} (hf : IsIso f) (hg : IsIso g) :
    IsIso (C.comp f g) := by
  obtain ⟨f', f1, f2⟩ := hf
  obtain ⟨g', g1, g2⟩ := hg
  exact ⟨C.comp g' f', by rw [C.assoc, ← C.assoc g, g1, C.id_comp, f1],
    by rw [C.assoc, ← C.assoc f', f2, C.id_comp, g2]⟩

/-- Whether a chain map induces an isomorphism on homology doesn't depend on the choice of the
homology objects. -/
theorem isIso_transfer {f : ChainMap X Y} {hX kX : HomologyAt X n} {hY kY : HomologyAt Y n}
    {φ : C.Hom hX.obj hY.obj} {ψ : C.Hom kX.obj kY.obj} (h : InducedOnHomology f hX hY φ)
    (k : InducedOnHomology f kX kY ψ) (hφ : IsIso φ) : IsIso ψ := by
  obtain ⟨α, hα⟩ := exists_induced (ChainMap.id X) kX hX
  obtain ⟨β, hβ⟩ := exists_induced (ChainMap.id Y) hY kY
  have e := induced_comp (induced_comp hα h) hβ
  rw [ChainMap.id_comp', ChainMap.comp_id'] at e
  rw [induced_unique k e]
  exact isIso_comp (isIso_comp (induced_id_isIso hα) hφ) (induced_id_isIso hβ)

end Homology

/-! ## Quasi-isomorphisms -/

/-- A chain map with homology objects of both complexes, the maps that it induces, and inverses of
these maps in the degrees `-verifiedDegree, …, verifiedDegree`.  A quasi-isomorphism has such data
for every bound: see `isQuasiIso_iff`. -/
structure QuasiIsoData {C : PreAdditiveCategory}
    (X Y : ChainComplex C) (f : ChainMap X Y) where
  /-- Homology of the source, at degree `n - 1`. -/
  source : ∀ n : Int, HomologyAt X n
  /-- Homology of the target, at degree `n - 1`. -/
  target : ∀ n : Int, HomologyAt Y n
  /-- The map on homology. -/
  map : ∀ n : Int, C.Hom (source n).obj (target n).obj
  /-- It is induced by the chain map. -/
  map_induced : ∀ n : Int, InducedOnHomology f (source n) (target n) (map n)
  /-- The bound on the degrees in which the map on homology is known to be an isomorphism. -/
  verifiedDegree : Nat
  /-- The maps back. -/
  inverse : ∀ n : Int, C.Hom (target n).obj (source n).obj
  /-- In degrees up to the bound the map on homology, then the map back, is the identity. -/
  isQuasiIsoUpTo : ∀ n : Int, (n - 1).natAbs ≤ verifiedDegree →
    Path (C.comp (map n) (inverse n)) (C.id (source n).obj)
  /-- In degrees up to the bound the map back, then the map on homology, is the identity. -/
  isQuasiIsoUpTo' : ∀ n : Int, (n - 1).natAbs ≤ verifiedDegree →
    Path (C.comp (inverse n) (map n)) (C.id (target n).obj)

/-- The identity of a complex with homology induces isomorphisms in all degrees up to any bound. -/
noncomputable def QuasiIsoData.id_is_qi {C : PreAdditiveCategory} (X : ChainComplex C)
    (h : ∀ n : Int, HomologyAt X n) (bound : Nat) : QuasiIsoData X X (ChainMap.id X) where
  source := h
  target := h
  map n := C.id (h n).obj
  map_induced n := induced_id (h n)
  verifiedDegree := bound
  inverse n := C.id (h n).obj
  isQuasiIsoUpTo _ _ := Path.stepChain (C.id_comp _)
  isQuasiIsoUpTo' _ _ := Path.stepChain (C.id_comp _)

/-- The data for the identity, with the bound zero. -/
noncomputable def trivialQI {C : PreAdditiveCategory} (X : ChainComplex C)
    (h : ∀ n : Int, HomologyAt X n) : QuasiIsoData X X (ChainMap.id X) :=
  QuasiIsoData.id_is_qi X h 0

/-- A quasi-isomorphism: the homology of both complexes exists, and the induced map is an
isomorphism in every degree (Gelfand–Manin, III.1). -/
def IsQuasiIso {C : PreAdditiveCategory} {X Y : ChainComplex C} (f : ChainMap X Y) : Prop :=
  ∀ n : Int, ∃ (hX : HomologyAt X n) (hY : HomologyAt Y n) (φ : C.Hom hX.obj hY.obj),
    InducedOnHomology f hX hY φ ∧ IsIso φ

/-- A chain map is a quasi-isomorphism exactly if it has `QuasiIsoData` with every bound. -/
theorem isQuasiIso_iff {C : PreAdditiveCategory} {X Y : ChainComplex C} (f : ChainMap X Y) :
    IsQuasiIso f ↔ ∀ N : Nat, ∃ Q : QuasiIsoData X Y f, Q.verifiedDegree = N := by
  constructor
  · intro h N
    choose hX hY φ hφ ψ h1 h2 using h
    exact ⟨⟨hX, hY, φ, hφ, N, ψ, fun n _ => Path.stepChain (h1 n),
      fun n _ => Path.stepChain (h2 n)⟩, rfl⟩
  · intro h n
    obtain ⟨Q, hQ⟩ := h (n - 1).natAbs
    exact ⟨Q.source n, Q.target n, Q.map n, Q.map_induced n, Q.inverse n,
      (Q.isQuasiIsoUpTo n hQ.ge).toEq, (Q.isQuasiIsoUpTo' n hQ.ge).toEq⟩

/-! ### Complexes of vector spaces -/

section Examples

variable (K : Type) [Field K]

/-- The complex of vector spaces with one map in all degrees. -/
def constantComplex {m : Nat} (d : (Fin m → K) →ₗ[K] (Fin m → K)) (h : d ∘ₗ d = 0) :
    ChainComplex (vect K) where
  obj _ := m
  diff _ := d
  diff_sq _ := h

/-- The complex `⋯ ⟶ K² ⟶ K² ⟶ ⋯` with the differential `(x, y) ↦ (y, 0)`. -/
def shearComplex : ChainComplex (vect K) :=
  constantComplex K (shear K) (LinearMap.ext (shear_exact K).apply_apply_eq_zero)

/-- The complex with zero in all degrees. -/
def zeroComplex : ChainComplex (vect K) := constantComplex K (m := 0) 0 rfl

/-- The complex `⋯ ⟶ K ⟶ K ⟶ ⋯` with zero differentials. -/
def lineComplex : ChainComplex (vect K) := constantComplex K (m := 1) 0 rfl

/-- The kernel of `shear`, as a map `x ↦ (x, 0)`. -/
def shearIncl : (Fin 1 → K) →ₗ[K] (Fin 2 → K) := LinearMap.pi ![LinearMap.proj 0, 0]

/-- The map `(x, y) ↦ y`. -/
def shearBound : (Fin 2 → K) →ₗ[K] (Fin 1 → K) := LinearMap.pi fun _ => LinearMap.proj 1

theorem shear_shearIncl : shear K ∘ₗ shearIncl K = 0 := LinearMap.ext fun v => by
  funext i
  fin_cases i <;> rfl

theorem shearIncl_shearBound : shearIncl K ∘ₗ shearBound K = shear K := LinearMap.ext fun v => by
  funext i
  fin_cases i <;> rfl

theorem shearIncl_lift {m : Nat} (a : (Fin m → K) →ₗ[K] (Fin 2 → K)) (h : shear K ∘ₗ a = 0) :
    shearIncl K ∘ₗ (LinearMap.pi fun _ => LinearMap.proj 0 ∘ₗ a) = a := LinearMap.ext fun v => by
  funext i
  fin_cases i
  · rfl
  · exact (congrFun (LinearMap.congr_fun h v) 0).symm

theorem shearIncl_injective : Function.Injective (shearIncl K) := fun v w h => funext fun i => by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact congrFun h 0

theorem shearBound_surjective : Function.Surjective (shearBound K) := fun v =>
  ⟨![0, v 0], funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl⟩

/-- The homology of `shearComplex` is zero: the cycles are a line, and the differential maps onto
it. -/
def shearHomology (n : Int) : HomologyAt (shearComplex K) n where
  cycles := (1 : Nat)
  incl := shearIncl K
  incl_diff := shear_shearIncl K
  lift a h := ⟨_, shearIncl_lift K a h⟩
  lift_unique _ _ h := LinearMap.ext fun v => shearIncl_injective K (LinearMap.congr_fun h v)
  bound := shearBound K
  bound_incl := shearIncl_shearBound K
  obj := (0 : Nat)
  proj := (vect K).zero (1 : Nat) (0 : Nat)
  bound_proj := rfl
  desc a h := ⟨(vect K).zero _ _, LinearMap.ext fun v => by
    obtain ⟨w, rfl⟩ := shearBound_surjective K v
    exact (LinearMap.congr_fun h w).symm⟩
  desc_unique _ _ _ := ((vectZero K).from_eq_zero _).trans ((vectZero K).from_eq_zero _).symm

/-- The homology of a complex with zero differentials is the complex. -/
def zeroDiffHomology (m : Nat) (n : Int) :
    HomologyAt (constantComplex K (m := m) 0 rfl) n where
  cycles := m
  incl := (vect K).id m
  incl_diff := rfl
  lift a _ := ⟨a, rfl⟩
  lift_unique _ _ h := h
  bound := (0 : (Fin m → K) →ₗ[K] (Fin m → K))
  bound_incl := rfl
  obj := m
  proj := (vect K).id m
  bound_proj := rfl
  desc a _ := ⟨a, rfl⟩
  desc_unique _ _ h := h

/-- The zero map between two complexes. -/
def zeroChainMap (X Y : ChainComplex (vect K)) : ChainMap X Y where
  component _ := (vect K).zero _ _
  comm _ := by rw [PreAdditiveCategory.comp_zero, PreAdditiveCategory.zero_comp]

/-- The map from `shearComplex` to zero is a quasi-isomorphism. -/
theorem shear_isQuasiIso : IsQuasiIso (zeroChainMap K (shearComplex K) (zeroComplex K)) := fun n =>
  ⟨shearHomology K n, zeroDiffHomology K 0 n, (vect K).zero (0 : Nat) (0 : Nat),
    ⟨(vect K).zero (1 : Nat) (0 : Nat), rfl, rfl⟩,
    ⟨(vect K).zero (0 : Nat) (0 : Nat), (vectZero K).id_eq_zero.symm,
      (vectZero K).id_eq_zero.symm⟩⟩

/-- It is not an isomorphism in any degree. -/
theorem shear_component_not_isIso (n : Int) :
    ¬ IsIso ((zeroChainMap K (shearComplex K) (zeroComplex K)).component n) := by
  rintro ⟨g, h, -⟩
  have e : (vect K).zero (2 : Nat) (2 : Nat) = (vect K).id (2 : Nat) :=
    (PreAdditiveCategory.zero_comp g).symm.trans h
  exact zero_ne_one (α := K) (congrFun (LinearMap.congr_fun e fun _ => 1) 0)

/-- The zero map of `lineComplex` to itself has no `QuasiIsoData`, whatever the bound, and so is not
a quasi-isomorphism. -/
theorem zero_not_quasiIso :
    IsEmpty (QuasiIsoData _ _ (zeroChainMap K (lineComplex K) (lineComplex K))) ∧
      ¬ IsQuasiIso (zeroChainMap K (lineComplex K) (lineComplex K)) := by
  have key : IsEmpty (QuasiIsoData _ _ (zeroChainMap K (lineComplex K) (lineComplex K))) := by
    constructor
    intro Q
    have h1 : ((1 : Int) - 1).natAbs ≤ Q.verifiedDegree := Nat.zero_le _
    have ind : InducedOnHomology (zeroChainMap K (lineComplex K) (lineComplex K))
        (zeroDiffHomology K 1 1) (zeroDiffHomology K 1 1) ((vect K).zero (1 : Nat) (1 : Nat)) :=
      ⟨(vect K).zero (1 : Nat) (1 : Nat), rfl, rfl⟩
    obtain ⟨g, h, -⟩ := isIso_transfer (Q.map_induced 1) ind
      ⟨Q.inverse 1, (Q.isQuasiIsoUpTo 1 h1).toEq, (Q.isQuasiIsoUpTo' 1 h1).toEq⟩
    have e : (vect K).zero (1 : Nat) (1 : Nat) = (vect K).id (1 : Nat) :=
      (PreAdditiveCategory.zero_comp g).symm.trans h
    exact zero_ne_one (α := K) (congrFun (LinearMap.congr_fun e fun _ => 1) 0)
  exact ⟨key, fun h => ((isQuasiIso_iff _).1 h 0).elim fun Q _ => key.false Q⟩

end Examples

/-! ## Localization data -/

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- A category, with no further structure. -/
structure BareCategory where
  /-- Objects. -/
  Obj : Type u
  /-- Morphisms. -/
  Hom : Obj → Obj → Type v
  /-- Identities. -/
  id : ∀ X, Hom X X
  /-- Composition, first `X ⟶ Y`, then `Y ⟶ Z`. -/
  comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f
  assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- A left inverse of a morphism is equal to every right inverse. -/
theorem BareCategory.inverse_unique (C : BareCategory.{u, v}) {X Y : C.Obj} {f : C.Hom X Y}
    {g g' : C.Hom Y X} (h : C.comp g f = C.id Y) (h' : C.comp f g' = C.id X) : g = g' := by
  rw [← C.comp_id g, ← h', ← C.assoc, h, C.id_comp]

/-- A functor. -/
structure BareFunctor (C : BareCategory.{u, v}) (D : BareCategory.{u, v}) where
  /-- Action on objects. -/
  obj : C.Obj → D.Obj
  /-- Action on morphisms. -/
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z), map (C.comp f g) = D.comp (map f) (map g)

/-- Two functors with the same objects and equal maps are equal. -/
theorem BareFunctor.eq_of_map {C D : BareCategory.{u, v}} {obj : C.Obj → D.Obj}
    {m m' : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)} (h : ∀ X Y (f : C.Hom X Y), m f = m' f)
    {p q p' q'} : (⟨obj, m, p, q⟩ : BareFunctor C D) = ⟨obj, m', p', q'⟩ := by
  obtain rfl : @m = @m' := by
    funext X Y f
    exact h X Y f
  rfl

/-- The identity functor. -/
def BareFunctor.id (C : BareCategory.{u, v}) : BareFunctor C C :=
  ⟨fun X => X, fun f => f, fun _ => rfl, fun _ _ => rfl⟩

/-- Composition of functors, first `F`, then `G`. -/
def BareFunctor.comp {C D E : BareCategory.{u, v}} (F : BareFunctor C D) (G : BareFunctor D E) :
    BareFunctor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp f g := by rw [F.map_comp, G.map_comp]

/-- A functor inverts a class of morphisms if it maps each of them to an isomorphism. -/
def BareFunctor.Inverts {C D : BareCategory.{u, v}} (F : BareFunctor C D)
    (W : ∀ {X Y : C.Obj}, C.Hom X Y → Prop) : Prop :=
  ∀ {X Y : C.Obj} (f : C.Hom X Y), W f → ∃ q : D.Hom (F.obj Y) (F.obj X),
    Nonempty (Path (D.comp (F.map f) q) (D.id _)) ∧ Nonempty (Path (D.comp q (F.map f)) (D.id _))

/-- Localization of a category at a class of morphisms (Gabriel–Zisman, I.1): a functor that
inverts the class, such that every functor that inverts the class factors through it in exactly one
way.  The categories in the universal property are those of the size of `C`. -/
structure LocalizationData (C : BareCategory.{u, v}) where
  /-- The morphisms to be inverted. -/
  inverted : ∀ {X Y : C.Obj}, C.Hom X Y → Prop
  /-- The localized category. -/
  loc : BareCategory.{u, v}
  /-- The functor to the localized category. -/
  inclusion : BareFunctor C loc
  /-- Inverted morphisms become invertible in the localization. -/
  invert_path : inclusion.Inverts inverted
  /-- Universal property: any functor inverting the class factors uniquely. -/
  universal : ∀ (E : BareCategory.{u, v}) (F : BareFunctor C E), F.Inverts inverted →
    ∃ G : BareFunctor loc E, inclusion.comp G = F ∧
      ∀ G' : BareFunctor loc E, inclusion.comp G' = F → G' = G

/-- Localized objects. -/
def LocalizationData.locObj {C : BareCategory.{u, v}} (L : LocalizationData C) : Type u :=
  L.loc.Obj

/-- Localized object map. -/
def LocalizationData.locMap {C : BareCategory.{u, v}} (L : LocalizationData C) :
    C.Obj → L.locObj :=
  L.inclusion.obj

/-- Identity localization (inverts nothing). -/
def trivialLocalization (C : BareCategory.{u, v}) : LocalizationData C where
  inverted := fun _ => False
  loc := C
  inclusion := BareFunctor.id C
  invert_path := fun _ h => h.elim
  universal := fun _ F _ => ⟨F, rfl, fun _ h => h⟩

/-- The category `0 ⟶ 1`, with one morphism besides the identities.  The objects are `false` and
`true`. -/
def walkingArrow : BareCategory.{0, 0} where
  Obj := Bool
  Hom a b := PLift (a = true → b = true)
  id _ := ⟨fun h => h⟩
  comp f g := ⟨fun h => g.down (f.down h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The morphism of `walkingArrow` that is not an identity. -/
def theArrow : walkingArrow.Hom false true := ⟨fun _ => rfl⟩

/-- Two objects with exactly one morphism from each object to each object. -/
def twoIsomorphicObjects : BareCategory.{0, 0} where
  Obj := Bool
  Hom _ _ := PUnit
  id _ := ⟨⟩
  comp _ _ := ⟨⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The localization of `0 ⟶ 1` at all of its morphisms has two isomorphic objects. -/
def arrowLocalization : LocalizationData walkingArrow where
  inverted _ := True
  loc := twoIsomorphicObjects
  inclusion := ⟨fun X => X, fun _ => ⟨⟩, fun _ => rfl, fun _ _ => rfl⟩
  invert_path _ _ := ⟨⟨⟩, ⟨Path.refl _⟩, ⟨Path.refl _⟩⟩
  universal E F h := by
    obtain ⟨q, ⟨h1⟩, ⟨h2⟩⟩ := h theArrow trivial
    have h1 := h1.toEq
    have h2 := h2.toEq
    let m : ∀ a b : Bool, E.Hom (F.obj a) (F.obj b)
      | false, false => E.id _
      | true, true => E.id _
      | false, true => F.map theArrow
      | true, false => q
    have hF : ∀ (a b : Bool) (f : walkingArrow.Hom a b), m a b = F.map f := by
      intro a b f
      cases a <;> cases b
      · exact (F.map_id false).symm
      · rfl
      · exact absurd (f.down rfl) (by decide)
      · exact (F.map_id true).symm
    refine ⟨⟨F.obj, fun {a b} _ => m a b, fun a => by cases a <;> rfl, fun {a b c} _ _ => ?_⟩,
      ?_, fun G' hG => ?_⟩
    · cases a <;> cases b <;> cases c <;>
        first
        | exact (E.id_comp _).symm
        | exact (E.comp_id _).symm
        | exact h1.symm
        | exact h2.symm
    · exact BareFunctor.eq_of_map hF
    · subst hG
      obtain ⟨o, mp, i, c⟩ := G'
      refine BareFunctor.eq_of_map fun a b f => ?_
      cases a <;> cases b
      · exact i false
      · rfl
      · have e := c (X := true) (Y := false) (Z := true) ⟨⟩ ⟨⟩
        have e' : E.comp (mp (X := true) (Y := false) ⟨⟩) (mp (X := false) (Y := true) ⟨⟩) =
          E.id (o true) := e.symm.trans (i true)
        have e1 : E.comp (mp (X := false) (Y := true) ⟨⟩) q = E.id (o false) := h1
        exact E.inverse_unique e' e1
      · exact i true

/-- The identity functor of `0 ⟶ 1` doesn't invert the arrow, so it is not a localization at it. -/
theorem identity_not_inverts_arrow :
    ¬ (BareFunctor.id walkingArrow).Inverts fun _ => True := fun h =>
  (h theArrow trivial).elim fun q _ => Bool.false_ne_true (q.down rfl)

/-! ## Triangulated structures -/

/-- A triangulated structure on a preadditive category: zero object, biproducts, shift, and
distinguished triangles with Verdier's axioms TR1 to TR4.  A derived category has such a structure.
That the category is the localization of a category of complexes at the quasi-isomorphisms is not
recorded. -/
structure DerivedCatData (C : PreAdditiveCategory) where
  /-- A zero object. -/
  zeroObj : ZeroObject C
  /-- Biproducts. -/
  biprod : ∀ X Y : C.Obj, Biproduct C X Y
  /-- Shift functor. -/
  shift : ShiftFunctor C
  /-- Class of distinguished triangles. -/
  distinguished : Triangle C shift → Prop
  /-- The axioms TR1 to TR4. -/
  triangulation : IsTriangulation C shift distinguished

namespace DerivedCatData

variable {C : PreAdditiveCategory} (DC : DerivedCatData C)

/-- The rotation of a distinguished triangle is distinguished. -/
theorem shift_distinguished (T : Triangle C DC.shift) (h : DC.distinguished T) :
    DC.distinguished (Triangle.mk
      T.Y T.Z (DC.shift.shiftObj T.X)
      T.g T.h (C.neg (DC.shift.shiftHom T.f))) :=
  (DC.triangulation.rotate T).1 h

/-- The triangle on an identity, with third object zero, is distinguished. -/
theorem id_triangle (X : C.Obj) :
    DC.distinguished (Triangle.mk X X DC.zeroObj.zero
      (C.id X) (C.zero X _) (C.zero _ (DC.shift.shiftObj X))) :=
  DC.triangulation.identity DC.zeroObj X

/-- A triangle that is isomorphic to a distinguished one is distinguished. -/
theorem iso_triangle (T₁ T₂ : Triangle C DC.shift) (h : DC.distinguished T₁)
    (m : TriangleMorphism T₁ T₂) (hm : m.IsIso) : DC.distinguished T₂ :=
  DC.triangulation.iso_closed m hm h

/-- The composite that rotation adds to a distinguished triangle is zero, as a path. -/
noncomputable def rotate_path (T : Triangle C DC.shift) (h : DC.distinguished T) :
    Path (C.comp T.h (DC.shift.shiftHom T.f)) (C.zero T.Z (DC.shift.shiftObj T.Y)) :=
  Path.stepChain (DC.triangulation.comp_h_f DC.zeroObj h)

end DerivedCatData

/-- The structure of a triangulated category, on its underlying category. -/
def DerivedCatData.ofTriangulated {C : PreAdditiveCategory}
    (TC : TriangulatedCategory)
    (hC : TC.cat = C) : DerivedCatData C :=
  match C, hC with
  | _, rfl => ⟨TC.zeroObj, TC.biprod, TC.shift, TC.distinguished, TC.triangulation⟩

/-- It has the distinguished triangles of the given category. -/
theorem DerivedCatData.ofTriangulated_distinguished (TC : TriangulatedCategory)
    (T : Triangle TC.cat TC.shift) :
    (DerivedCatData.ofTriangulated TC rfl).distinguished T ↔ TC.distinguished T :=
  Iff.rfl

/-- The triangulated structure on graded vector spaces. -/
def gradedDerived (K : Type) [Field K] : DerivedCatData (gradedVect K) :=
  DerivedCatData.ofTriangulated (gradedTriangulated K) rfl

/-- Not every triangle is distinguished in it. -/
theorem gradedDerived_identities (K : Type) [Field K] :
    ¬ (gradedDerived K).distinguished (constantTriangle K (n := 1) LinearMap.id) :=
  identities_not_distinguished K

/-! ## Derived functors -/

/-- A functor between categories with a triangulated structure that commutes with the shift on
objects, with paths for its laws.  Nothing here says that it preserves distinguished triangles or
that it is derived from another functor. -/
structure LeftDerivedFunctor
    (C D : PreAdditiveCategory)
    (DC : DerivedCatData C)
    (DD : DerivedCatData D) where
  /-- Object map. -/
  obj : C.Obj → D.Obj
  /-- Morphism map. -/
  mapHom : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  /-- Identity preservation with Path witness. -/
  map_id : ∀ X : C.Obj, Path (mapHom (C.id X)) (D.id (obj X))
  /-- Composition preservation with Path witness. -/
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    Path (mapHom (C.comp f g)) (D.comp (mapHom f) (mapHom g))
  /-- Commutes with shift: Path witness. -/
  shift_comm : ∀ X : C.Obj,
    Path (obj (DC.shift.shiftObj X)) (DD.shift.shiftObj (obj X))

/-- A functor between categories with a triangulated structure, with paths for its laws.  Nothing
here says that it commutes with the shift, preserves distinguished triangles, or is derived from
another functor. -/
structure RightDerivedFunctor
    (C D : PreAdditiveCategory)
    (DC : DerivedCatData C)
    (DD : DerivedCatData D) where
  /-- Object map. -/
  obj : C.Obj → D.Obj
  /-- Morphism map. -/
  mapHom : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  /-- Identity preservation with Path witness. -/
  map_id : ∀ X : C.Obj, Path (mapHom (C.id X)) (D.id (obj X))
  /-- Composition preservation with Path witness. -/
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    Path (mapHom (C.comp f g)) (D.comp (mapHom f) (mapHom g))

/-- The identity as a `LeftDerivedFunctor`. -/
noncomputable def LeftDerivedFunctor.id (C : PreAdditiveCategory)
    (DC : DerivedCatData C) : LeftDerivedFunctor C C DC DC where
  obj := fun X => X
  mapHom := fun {_ _} f => f
  map_id := fun _X => Path.refl _
  map_comp := fun _f _g => Path.refl _
  shift_comm := fun _X => Path.refl _

/-- The identity as a `RightDerivedFunctor`. -/
noncomputable def RightDerivedFunctor.id (C : PreAdditiveCategory)
    (DC : DerivedCatData C) : RightDerivedFunctor C C DC DC where
  obj := fun X => X
  mapHom := fun {_ _} f => f
  map_id := fun _X => Path.refl _
  map_comp := fun _f _g => Path.refl _

/-! ## Natural transformations between derived functors -/

/-- A natural transformation between left derived functors. -/
structure DerivedNatTrans
    {C D : PreAdditiveCategory}
    {DC : DerivedCatData C} {DD : DerivedCatData D}
    (F G : LeftDerivedFunctor C D DC DD) where
  /-- Component at each object. -/
  component : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  /-- Naturality with Path witness. -/
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    Path (D.comp (F.mapHom f) (component Y))
         (D.comp (component X) (G.mapHom f))

/-- Identity natural transformation. -/
noncomputable def DerivedNatTrans.id
    {C D : PreAdditiveCategory}
    {DC : DerivedCatData C} {DD : DerivedCatData D}
    (F : LeftDerivedFunctor C D DC DD) :
    DerivedNatTrans F F where
  component := fun X => D.id (F.obj X)
  naturality := fun f => Path.stepChain (by rw [D.comp_id, D.id_comp])

/-- Composition of natural transformations. -/
noncomputable def DerivedNatTrans.comp
    {C D : PreAdditiveCategory}
    {DC : DerivedCatData C} {DD : DerivedCatData D}
    {F G H : LeftDerivedFunctor C D DC DD}
    (α : DerivedNatTrans F G) (β : DerivedNatTrans G H) :
    DerivedNatTrans F H where
  component := fun X => D.comp (α.component X) (β.component X)
  naturality := fun {X Y} f => by
    have hα := (α.naturality f).toEq
    have hβ := (β.naturality f).toEq
    apply Path.stepChain
    calc
      D.comp (F.mapHom f) (D.comp (α.component Y) (β.component Y))
          = D.comp (D.comp (F.mapHom f) (α.component Y)) (β.component Y) := by
              symm
              exact D.assoc _ _ _
      _ = D.comp (D.comp (α.component X) (G.mapHom f)) (β.component Y) := by
            rw [hα]
      _ = D.comp (α.component X) (D.comp (G.mapHom f) (β.component Y)) := by
            exact D.assoc _ _ _
      _ = D.comp (α.component X) (D.comp (β.component X) (H.mapHom f)) := by
            rw [hβ]
      _ = D.comp (D.comp (α.component X) (β.component X)) (H.mapHom f) := by
            symm
            exact D.assoc _ _ _

/-! ## t-Structures -/

/-- A t-structure (Beilinson–Bernstein–Deligne, 1.3.1), with the homological indexing of Lurie,
*Higher Algebra*, 1.2.1.1: `geZero` is `D_{≥0}`, which is closed under `Σ`, and `leZero` is
`D_{≤0}`.  The objects of `D_{≤-1}` are those `Y` with `Σ Y` in `D_{≤0}`. -/
structure TStructureData (C : PreAdditiveCategory)
    (DC : DerivedCatData C) where
  /-- Objects in the part `D_{≥0}`. -/
  geZero : C.Obj → Prop
  /-- Objects in the part `D_{≤0}`. -/
  leZero : C.Obj → Prop
  /-- `D_{≥0}` is closed under isomorphism. -/
  ge_iso : ∀ {X Y : C.Obj} (f : C.Hom X Y), IsIso f → geZero X → geZero Y
  /-- `D_{≤0}` is closed under isomorphism. -/
  le_iso : ∀ {X Y : C.Obj} (f : C.Hom X Y), IsIso f → leZero X → leZero Y
  /-- The shift of a ≥0 object is ≥0. -/
  shift_ge : ∀ X : C.Obj, geZero X → geZero (DC.shift.shiftObj X)
  /-- `D_{≤-1}` is contained in `D_{≤0}`. -/
  shift_le : ∀ X : C.Obj, leZero (DC.shift.shiftObj X) → leZero X
  /-- Orthogonality: every map from an object of `D_{≥0}` to one of `D_{≤-1}` is zero. -/
  orthogonality : ∀ X Y : C.Obj,
    geZero X → leZero (DC.shift.shiftObj Y) → ∀ f : C.Hom X Y, Path f (C.zero X Y)
  /-- Every object is in a distinguished triangle between one of `D_{≥0}` and one of `D_{≤-1}`. -/
  truncation : ∀ X : C.Obj, ∃ (A B : C.Obj) (f : C.Hom A X) (g : C.Hom X B)
    (h : C.Hom B (DC.shift.shiftObj A)),
    geZero A ∧ leZero (DC.shift.shiftObj B) ∧ DC.distinguished ⟨A, X, B, f, g, h⟩

/-- The heart of a t-structure. -/
noncomputable def TStructureData.heart {C : PreAdditiveCategory}
    {DC : DerivedCatData C} (T : TStructureData C DC) :
    C.Obj → Prop :=
  fun X => T.geZero X ∧ T.leZero X

/-- Objects in the heart are in both `D_{≥0}` and `D_{≤0}`. -/
theorem heart_in_both {C : PreAdditiveCategory}
    {DC : DerivedCatData C} (T : TStructureData C DC) (X : C.Obj) :
    T.heart X → T.geZero X ∧ T.leZero X :=
  id

namespace TStructureData

variable {C : PreAdditiveCategory} {DC : DerivedCatData C} (T : TStructureData C DC)

/-- An object in `D_{≥0}` and in `D_{≤-1}` is zero. -/
theorem id_eq_zero {X : C.Obj} (h : T.geZero X) (h' : T.leZero (DC.shift.shiftObj X)) :
    C.id X = C.zero X X :=
  (T.orthogonality X X h h' _).toEq

private theorem eq_of_comp_right {X Y Z : C.Obj} {f : C.Hom Y Z}
    (h : ∀ e : C.Hom X Y, C.comp e f = C.zero X Z → e = C.zero X Y) {a b : C.Hom X Y}
    (e : C.comp a f = C.comp b f) : a = b := by
  refine add_neg_eq_zero.1 (h (C.add a (C.neg b)) ?_)
  rw [C.add_comp, PreAdditiveCategory.neg_comp, e]
  exact add_neg_cancel _

private theorem eq_of_comp_left {X Y Z : C.Obj} {f : C.Hom X Y}
    (h : ∀ e : C.Hom Y Z, C.comp f e = C.zero X Z → e = C.zero Y Z) {a b : C.Hom Y Z}
    (e : C.comp f a = C.comp f b) : a = b := by
  refine add_neg_eq_zero.1 (h (C.add a (C.neg b)) ?_)
  rw [C.comp_add, PreAdditiveCategory.comp_neg, e]
  exact add_neg_cancel _

/-- The truncation `τ_{≥0} X ⟶ X`: a map from an object of `D_{≥0}` through which every map from an
object of `D_{≥0}` to `X` factors in exactly one way. -/
theorem truncation_ge (X : C.Obj) :
    ∃ Y : C.Obj, T.geZero Y ∧ ∃ f : C.Hom Y X, ∀ W : C.Obj, T.geZero W → ∀ a : C.Hom W X,
      ∃ c : C.Hom W Y, C.comp c f = a ∧ ∀ c' : C.Hom W Y, C.comp c' f = a → c' = c := by
  obtain ⟨A, B, f, g, h, hA, hB, dist⟩ := T.truncation X
  refine ⟨A, hA, f, fun W hW a => ?_⟩
  obtain ⟨c, hc⟩ := DC.triangulation.factor_through_f DC.zeroObj dist a
    (T.orthogonality W B hW hB _).toEq
  refine ⟨c, hc, fun c' hc' => eq_of_comp_right (fun e he => ?_) (hc'.trans hc.symm)⟩
  have d2 := (DC.triangulation.rotate _).1 ((DC.triangulation.rotate _).1 dist)
  obtain ⟨b, hb⟩ := DC.triangulation.factor_through_f DC.zeroObj d2 (DC.shift.shiftHom e) (by
    show C.comp (DC.shift.shiftHom e) (C.neg (DC.shift.shiftHom f)) = _
    rw [PreAdditiveCategory.comp_neg, ← DC.shift.shift_comp, he, DC.shift.shift_zero,
      PreAdditiveCategory.neg_zero])
  have hb0 : b = C.zero _ _ :=
    (T.orthogonality (DC.shift.shiftObj W) B (T.shift_ge W hW) hB b).toEq
  apply DC.shift.shift_faithful
  rw [← hb, hb0, PreAdditiveCategory.zero_comp, DC.shift.shift_zero]

/-- The truncation `X ⟶ τ_{≤-1} X`: a map to an object of `D_{≤-1}` through which every map from
`X` to an object of `D_{≤-1}` factors in exactly one way. -/
theorem truncation_lt (X : C.Obj) :
    ∃ Y : C.Obj, T.leZero (DC.shift.shiftObj Y) ∧ ∃ f : C.Hom X Y, ∀ W : C.Obj,
      T.leZero (DC.shift.shiftObj W) → ∀ a : C.Hom X W,
      ∃ c : C.Hom Y W, C.comp f c = a ∧ ∀ c' : C.Hom Y W, C.comp f c' = a → c' = c := by
  obtain ⟨A, B, f, g, h, hA, hB, dist⟩ := T.truncation X
  refine ⟨B, hB, g, fun W hW a => ?_⟩
  obtain ⟨c, hc⟩ := DC.triangulation.factor_through_g DC.zeroObj dist a
    (T.orthogonality A W hA hW _).toEq
  refine ⟨c, hc, fun c' hc' => eq_of_comp_left (fun e he => ?_) (hc'.trans hc.symm)⟩
  obtain ⟨b, hb⟩ := DC.triangulation.factor_through_g DC.zeroObj
    ((DC.triangulation.rotate _).1 dist) e he
  have hb0 : b = C.zero _ _ :=
    (T.orthogonality (DC.shift.shiftObj A) W (T.shift_ge A hA) hW b).toEq
  rw [← hb, hb0, PreAdditiveCategory.comp_zero]

/-- The truncation `X ⟶ τ_{≤0} X`: a map to an object of `D_{≤0}` through which every map from `X`
to an object of `D_{≤0}` factors in exactly one way. -/
theorem truncation_le (X : C.Obj) :
    ∃ Y : C.Obj, T.leZero Y ∧ ∃ f : C.Hom X Y, ∀ W : C.Obj, T.leZero W → ∀ a : C.Hom X W,
      ∃ c : C.Hom Y W, C.comp f c = a ∧ ∀ c' : C.Hom Y W, C.comp f c' = a → c' = c := by
  obtain ⟨X₀, x, x', x1, x2⟩ := DC.shift.shift_essSurj X
  obtain ⟨Y₀, hY, f, hf⟩ := T.truncation_lt X₀
  refine ⟨DC.shift.shiftObj Y₀, hY, C.comp x' (DC.shift.shiftHom f), fun W hW a => ?_⟩
  obtain ⟨W₀, w, w', w1, w2⟩ := DC.shift.shift_essSurj W
  have hW₀ : T.leZero (DC.shift.shiftObj W₀) := T.le_iso w' ⟨w, w2, w1⟩ hW
  obtain ⟨a₀, ha₀⟩ := DC.shift.shift_full (C.comp (C.comp x a) w')
  obtain ⟨c, hc, hu⟩ := hf W₀ hW₀ a₀
  refine ⟨C.comp (DC.shift.shiftHom c) w, ?_, fun c' hc' => ?_⟩
  · rw [C.assoc, ← C.assoc (DC.shift.shiftHom f), ← DC.shift.shift_comp, hc, ha₀, C.assoc, C.assoc,
      w2, C.comp_id, ← C.assoc, x2, C.id_comp]
  · obtain ⟨d, hd⟩ := DC.shift.shift_full (C.comp c' w')
    have e : C.comp f d = a₀ := by
      apply DC.shift.shift_faithful
      rw [DC.shift.shift_comp, hd, ha₀, ← hc', C.assoc x', ← C.assoc x, x1, C.id_comp, C.assoc]
    rw [← hu d e, hd, C.assoc, w2, C.comp_id]

end TStructureData

/-! ### The standard t-structure on graded vector spaces -/

section GradedTStructure

variable (K : Type) [Field K]

theorem dim_eq_zero_of_surjective {m n : Nat} {f : (Fin m → K) →ₗ[K] (Fin n → K)}
    (hf : Function.Surjective f) (hm : m = 0) : n = 0 := by
  subst hm
  by_contra hn
  obtain ⟨x, hx⟩ := hf fun _ => 1
  rw [show x = 0 from funext fun i => i.elim0, map_zero] at hx
  exact zero_ne_one (α := K) (congrFun hx ⟨0, Nat.pos_of_ne_zero hn⟩)

/-- One degree of the truncation: the whole space goes to the first part in degrees `i ≥ 0`, and to
the second part in degrees `i < 0`. -/
theorem exists_split (i : Int) (n : Nat) :
    ∃ (a b : Nat) (f : (Fin a → K) →ₗ[K] (Fin n → K)) (g : (Fin n → K) →ₗ[K] (Fin b → K)),
      (i < 0 → a = 0) ∧ (0 ≤ i → b = 0) ∧ Function.Injective f ∧ Function.Exact f g ∧
        Function.Surjective g := by
  by_cases hi : i < 0
  · refine ⟨0, n, 0, LinearMap.id, fun _ => rfl, fun h => absurd hi (Int.not_lt.2 h),
      fun x y _ => funext fun j => j.elim0, fun y => ⟨fun h => ⟨0, Eq.symm h⟩, ?_⟩, fun y =>
        ⟨y, rfl⟩⟩
    rintro ⟨x, rfl⟩
    rfl
  · exact ⟨n, 0, LinearMap.id, 0, fun h => absurd h hi, fun _ => rfl, fun _ _ h => h,
      fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩, fun y => ⟨0, funext fun j => j.elim0⟩⟩

/-- `D_{≥0}` are the graded spaces that are zero in negative degrees, and `D_{≤0}` those that are
zero in positive degrees. -/
noncomputable def gradedTStructure : TStructureData (gradedVect K) (gradedDerived K) where
  geZero X := ∀ i : Int, i < 0 → X i = 0
  leZero X := ∀ i : Int, 0 < i → X i = 0
  ge_iso _ hf h i hi := dim_eq_zero_of_surjective K (bijective_of_isIso hf i).2 (h i hi)
  le_iso _ hf h i hi := dim_eq_zero_of_surjective K (bijective_of_isIso hf i).2 (h i hi)
  shift_ge _ h i hi := h (i - 1) (by omega)
  shift_le X h i hi := by
    have e : X (i + 1 - 1) = 0 := h (i + 1) (by omega)
    rwa [Int.add_sub_cancel] at e
  orthogonality X Y hX hY f := Path.stepChain (by
    refine funext fun i => LinearMap.ext fun x => ?_
    by_cases hi : i < 0
    · have : IsEmpty (Fin (X i)) := by rw [hX i hi]; infer_instance
      rw [show x = 0 from funext fun j => isEmptyElim j, map_zero, map_zero]
    · have e : Y (i + 1 - 1) = 0 := hY (i + 1) (by omega)
      rw [Int.add_sub_cancel] at e
      have : IsEmpty (Fin (Y i)) := by rw [e]; infer_instance
      exact funext fun j => isEmptyElim j)
  truncation X := by
    choose A B f g hA hB hf hfg hg using fun i : Int => exists_split K i (X i)
    refine ⟨A, B, f, g, (gradedVect K).zero _ _, hA, fun i hi => hB (i - 1) (by omega),
      ⟨hfg, fun i z => ⟨fun _ => hg i z, fun _ => rfl⟩, fun i x => ⟨fun h => ?_, ?_⟩⟩⟩
    · exact ⟨0, (hf (i - 1) (Eq.trans h (map_zero _).symm)).symm⟩
    · rintro ⟨z, rfl⟩
      exact map_zero (f (i - 1))

/-- Its heart consists of the spaces in degree zero. -/
theorem graded_heart_iff (X : (gradedVect K).Obj) :
    (gradedTStructure K).heart X ↔ ∀ i : Int, i ≠ 0 → X i = 0 :=
  ⟨fun h i hi => (Int.lt_or_gt_of_ne hi).elim (h.1 i) (h.2 i),
    fun h => ⟨fun i hi => h i (Int.ne_of_lt hi), fun i hi => h i (Int.ne_of_gt hi)⟩⟩

/-- There is no t-structure for which all objects are in both parts. -/
theorem not_all_both :
    ¬ ∃ T : TStructureData (gradedVect K) (gradedDerived K),
      (∀ X, T.geZero X) ∧ ∀ X, T.leZero X := by
  rintro ⟨T, h, h'⟩
  exact one_ne_zero (dim_eq_zero K (T.id_eq_zero (h (constant K 1)) (h' _)) 0)

end GradedTStructure

/-! ## Coherence theorems -/

/-- Chain map composition is associative via Path. -/
noncomputable def chainMap_comp_assoc {C : PreAdditiveCategory}
    {W X Y Z : ChainComplex C}
    (f : ChainMap W X) (g : ChainMap X Y) (h : ChainMap Y Z) :
    ∀ n : Int,
      Path (ChainMap.comp (ChainMap.comp f g) h |>.component n)
           (ChainMap.comp f (ChainMap.comp g h) |>.component n) := by
  intro n
  simp [ChainMap.comp]
  exact Path.stepChain (C.assoc _ _ _)

/-- Identity chain map is a left identity. -/
noncomputable def chainMap_id_comp {C : PreAdditiveCategory}
    {X Y : ChainComplex C} (f : ChainMap X Y) :
    ∀ n : Int,
      Path (ChainMap.comp (ChainMap.id X) f |>.component n)
           (f.component n) := by
  intro n
  simp [ChainMap.comp, ChainMap.id]
  exact Path.stepChain (C.id_comp _)

/-- Identity chain map is a right identity. -/
noncomputable def chainMap_comp_id {C : PreAdditiveCategory}
    {X Y : ChainComplex C} (f : ChainMap X Y) :
    ∀ n : Int,
      Path (ChainMap.comp f (ChainMap.id Y) |>.component n)
           (f.component n) := by
  intro n
  simp [ChainMap.comp, ChainMap.id]
  exact Path.stepChain (C.comp_id _)

/-- Derived natural transformation composition is associative. -/
noncomputable def derivedNatTrans_assoc
    {C D : PreAdditiveCategory}
    {DC : DerivedCatData C} {DD : DerivedCatData D}
    {F G H K : LeftDerivedFunctor C D DC DD}
    (α : DerivedNatTrans F G) (β : DerivedNatTrans G H)
    (γ : DerivedNatTrans H K) :
    ∀ X : C.Obj,
      Path (DerivedNatTrans.comp (DerivedNatTrans.comp α β) γ |>.component X)
           (DerivedNatTrans.comp α (DerivedNatTrans.comp β γ) |>.component X) := by
  intro X
  simp [DerivedNatTrans.comp]
  exact Path.stepChain (D.assoc _ _ _)

/-- Multi-step derivedstep composition is sound. -/
noncomputable def derivedstep_multi_sound {A : Type u} {a b : A}
    {p q r : Path a b}
    (h1 : DerivedStep p q) (h2 : DerivedStep q r) :
    RwEq p r :=
  RwEq.trans (derivedstep_rweq h1) (derivedstep_rweq h2)

/-- Derived functor identity composition via RwEq. -/
noncomputable def derived_id_comp_rweq
    {C D : PreAdditiveCategory}
    {DC : DerivedCatData C} {DD : DerivedCatData D}
    (F : LeftDerivedFunctor C D DC DD) (X : C.Obj) :
    RwEq (Path.trans (F.map_id X) (Path.refl (D.id (F.obj X))))
         (F.map_id X) :=
  rweq_of_step (Step.trans_refl_right _)

end DerivedCategories
end Topology
end Path
end ComputationalPaths
