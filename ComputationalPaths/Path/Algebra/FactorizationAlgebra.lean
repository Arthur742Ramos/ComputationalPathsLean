/-
# Factorization Algebras (Costello-Gwilliam)

This module provides a lightweight, computational-paths-flavored interface for
factorization algebras. We include:

* Costello-Gwilliam prefactorization and factorization algebra data
* Locally constant factorization algebras
* E_n-algebras as locally constant factorization algebras on R^n (by definition)
* Factorization homology as the value on the global open
* Nonabelian Poincare duality packaged as an equivalence datum

Functions on the subsets of a discrete space are an example (`functionAlgebra`).
Sums of integers are a prefactorization algebra that isn't a factorization algebra
(`sumAlgebra_no_excision`).

## References

- Costello & Gwilliam, "Factorization Algebras in Quantum Field Theory"
- Ayala, Francis, Rozenblyum, "Stratified Factorization Homology"
- Lurie, "Higher Algebra"
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.SimpleEquiv
import ComputationalPaths.Path.Algebra.LittleCubesOperad
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace FactorizationAlgebra

open LittleCubesOperad

universe u v w

/-! ## Sites and disk families -/

/-- A factorization site: opens with inclusion, disjointness, and disks. -/
structure FactorizationSite where
  /-- The type of opens. -/
  Open : Type u
  /-- Inclusion relation. -/
  incl : Open → Open → Prop
  /-- Disjointness relation. -/
  disjoint : Open → Open → Prop
  /-- Empty open. -/
  empty : Open
  /-- The global open. -/
  whole : Open
  /-- Disk predicate. -/
  isDisk : Open → Prop

/-- A family of pairwise-disjoint disks inside a given open. -/
structure DiskFamily (S : FactorizationSite) (U : S.Open) where
  /-- Number of disks. -/
  arity : Nat
  /-- The disks themselves. -/
  disk : Fin arity → S.Open
  /-- Each disk lies in the ambient open. -/
  inU : ∀ i : Fin arity, S.incl (disk i) U
  /-- Each disk is a disk. -/
  disk_isDisk : ∀ i : Fin arity, S.isDisk (disk i)
  /-- Pairwise disjointness. -/
  pairwise_disjoint :
    ∀ i j : Fin arity, i ≠ j → S.disjoint (disk i) (disk j)

/-- The empty disk family. -/
noncomputable def DiskFamily.empty (S : FactorizationSite) (U : S.Open) : DiskFamily S U :=
  { arity := 0
    disk := fun i => nomatch i
    inU := fun i => nomatch i
    disk_isDisk := fun i => nomatch i
    pairwise_disjoint := fun i => nomatch i }

/-- A family covers `U` if every open set that contains its discs contains `U`. -/
def DiskFamily.Covers {S : FactorizationSite} {U : S.Open} (F : DiskFamily S U) : Prop :=
  ∀ W : S.Open, (∀ i, S.incl (F.disk i) W) → S.incl U W

/-! ## Prefactorization and factorization algebras -/

/-- Costello-Gwilliam prefactorization algebra data. -/
structure PrefactorizationAlgebra (S : FactorizationSite) where
  /-- Value on an open. -/
  value : S.Open → Type v
  /-- Factorization map for a disjoint disk family. -/
  factorize :
    {U : S.Open} →
    (F : DiskFamily S U) →
    (∀ i : Fin F.arity, value (F.disk i)) →
    value U
  /-- Empty configuration action. -/
  empty_act : {U : S.Open} → value S.empty → value U
  /-- Chosen unit in the empty open. -/
  unit : value S.empty

namespace PrefactorizationAlgebra

variable {S : FactorizationSite} (A : PrefactorizationAlgebra S)

/-- The empty configuration applied to the unit. -/
noncomputable def emptyUnit {U : S.Open} : A.value U :=
  A.empty_act A.unit

end PrefactorizationAlgebra

/-- A factorization algebra with values in types and the cartesian product: a
prefactorization algebra whose value on an open set that is covered by disjoint
discs is the product of the values on the discs.

This is the condition for disjoint unions.  The descent condition for Weiss covers
is not formalized. -/
structure FactorizationAlgebra.{u_1, u_2} (S : FactorizationSite.{u_1}) extends PrefactorizationAlgebra.{u_2, _} S where
  /-- Disjoint discs that cover `U` compute its value. -/
  excision : ∀ {U : S.Open} (F : DiskFamily S U), F.Covers →
    Function.Bijective (factorize F)

/-- Morphisms of factorization algebras. -/
structure FactorizationAlgebraHom {S : FactorizationSite}
    (A B : FactorizationAlgebra S) where
  /-- Component maps on each open. -/
  toFun : ∀ U : S.Open, A.value U → B.value U
  /-- Compatibility with factorization maps. -/
  map_factorize :
    {U : S.Open} →
    ∀ (F : DiskFamily S U) (xs : ∀ i : Fin F.arity, A.value (F.disk i)),
      Path (toFun U (A.factorize F xs))
        (B.factorize F (fun i => toFun (F.disk i) (xs i)))
  /-- Compatibility with the empty configuration. -/
  map_empty :
    {U : S.Open} →
    ∀ x : A.value S.empty,
      Path (toFun U (A.empty_act x)) (B.empty_act (toFun S.empty x))

namespace FactorizationAlgebraHom

variable {S : FactorizationSite}

/-- Identity factorization algebra morphism. -/
noncomputable def id (A : FactorizationAlgebra S) : FactorizationAlgebraHom A A :=
  { toFun := fun _ x => x
    map_factorize := fun _ _ => Path.refl _
    map_empty := fun _ => Path.refl _ }

/-- Composition of factorization algebra morphisms. -/
noncomputable def comp {A B C : FactorizationAlgebra S}
    (g : FactorizationAlgebraHom B C) (f : FactorizationAlgebraHom A B) :
    FactorizationAlgebraHom A C :=
  { toFun := fun U x => g.toFun U (f.toFun U x)
    map_factorize := fun F xs =>
      Path.trans (Path.congrArg (g.toFun _) (f.map_factorize F xs)) (g.map_factorize F _)
    map_empty := fun x =>
      Path.trans (Path.congrArg (g.toFun _) (f.map_empty x)) (g.map_empty _) }

end FactorizationAlgebraHom

/-! ## Locally constant factorization algebras -/

/-- Locally constant condition: disks related by inclusion are equivalent. -/
noncomputable def IsLocallyConstant {S : FactorizationSite} (A : PrefactorizationAlgebra S) : Prop :=
  ∀ {U V : S.Open},
    S.isDisk U →
    S.isDisk V →
    S.incl U V →
    Nonempty (SimpleEquiv (A.value U) (A.value V))

/-- A locally constant factorization algebra. -/
structure LocallyConstantFA.{u_1, u_2} (S : FactorizationSite.{u_1}) where
  /-- Underlying factorization algebra. -/
  algebra : FactorizationAlgebra.{_, u_2} S
  /-- Locally constant condition. -/
  locally_constant : IsLocallyConstant algebra.toPrefactorizationAlgebra

namespace LocallyConstantFA

variable {S : FactorizationSite} (A : LocallyConstantFA S)

/-- Access the locally constant equivalence for a disk inclusion. -/
noncomputable def locallyConstant_equiv {U V : S.Open}
    (hU : S.isDisk U) (hV : S.isDisk V) (hUV : S.incl U V) :
    Nonempty (SimpleEquiv (A.algebra.value U) (A.algebra.value V)) :=
  A.locally_constant hU hV hUV

/-- Factorization homology of a locally constant algebra. -/
noncomputable def factorizationHomology : Type v :=
  A.algebra.value S.whole

end LocallyConstantFA

/-! ## E_n-algebras as locally constant algebras on R^n -/

/-- Locally constant factorization algebras on R^n, by definition. -/
abbrev LocallyConstantFAOnRn (n : Nat) : Type (u + 1) :=
  EnAlgebra n

/-- E_n-algebras are locally constant factorization algebras on R^n. -/
noncomputable def enAsLocallyConstant (n : Nat) :
    SimpleEquiv (EnAlgebra n) (LocallyConstantFAOnRn n) :=
  SimpleEquiv.refl (EnAlgebra n)

/-- Factorization homology on R^n is the underlying carrier of the E_n-algebra. -/
noncomputable def factorizationHomologyRn {n : Nat} (A : LocallyConstantFAOnRn n) : Type :=
  A.carrier

/-! ## Factorization homology and nonabelian Poincare duality -/

/-- Factorization homology of a factorization algebra: value on the global open. -/
noncomputable def factorizationHomology {S : FactorizationSite} (A : FactorizationAlgebra S) : Type :=
  A.value S.whole

/-- Induced map on factorization homology. -/
noncomputable def factorizationHomologyMap {S : FactorizationSite}
    {A B : FactorizationAlgebra S} (f : FactorizationAlgebraHom A B) :
    factorizationHomology A → factorizationHomology B :=
  f.toFun S.whole

/-- Nonabelian Poincare duality data: an equivalence from factorization homology
    to a target type (e.g. mapping space). -/
structure NonabelianPoincareDuality {S : FactorizationSite}
    (A : LocallyConstantFA S) where
  /-- The target type of duality. -/
  target : Type w
  /-- The equivalence exhibiting duality. -/
  equivalence : SimpleEquiv (factorizationHomology A.algebra) target

/-- Trivial duality data (identity equivalence). -/
noncomputable def NonabelianPoincareDuality.trivial {S : FactorizationSite}
    (A : LocallyConstantFA S) : NonabelianPoincareDuality A :=
  { target := factorizationHomology A.algebra
    equivalence := SimpleEquiv.refl _ }

/-- Nonabelian Poincare duality for R^n algebras, packaged on the carrier. -/
structure NonabelianPoincareDualityRn (n : Nat) (A : LocallyConstantFAOnRn n) where
  /-- The target type of duality. -/
  target : Type w
  /-- The equivalence exhibiting duality. -/
  equivalence : SimpleEquiv (factorizationHomologyRn A) target

/-- Trivial R^n duality data (identity equivalence). -/
noncomputable def NonabelianPoincareDualityRn.trivial (n : Nat) (A : LocallyConstantFAOnRn n) :
    NonabelianPoincareDualityRn n A :=
  { target := factorizationHomologyRn A
    equivalence := SimpleEquiv.refl _ }

/-! ## Example: functions on a discrete space

The open sets of a discrete space `X` are all subsets, and the discs are the
points.  The functions on an open set form a factorization algebra: functions on
disjoint sets are joined to one function. -/

section Discrete

variable (X : Type u)

/-- The site of a discrete space. -/
def discreteSite : FactorizationSite where
  Open := X → Prop
  incl U V := ∀ x, U x → V x
  disjoint U V := ∀ x, U x → V x → False
  empty _ := False
  whole _ := True
  isDisk U := ∃ x, ∀ y, U y ↔ y = x

variable {X}

/-- A family of discs covers `U` exactly when every point of `U` is in one of them. -/
theorem discrete_covers_iff {U : (discreteSite X).Open} (F : DiskFamily (discreteSite X) U) :
    F.Covers ↔ ∀ x, U x → ∃ i, F.disk i x := by
  constructor
  · intro h
    exact h (fun x => ∃ i, F.disk i x) fun i x hx => ⟨i, hx⟩
  · intro h W hW x hx
    obtain ⟨i, hi⟩ := h x hx
    exact hW i x hi

open Classical in
/-- Join functions on disjoint sets, with the value zero elsewhere. -/
noncomputable def joinFunctions {U : X → Prop} (F : DiskFamily (discreteSite X) U)
    (g : ∀ i, {x // F.disk i x} → Int) : {x // U x} → Int := fun x =>
  ∑ i, if h : F.disk i x.1 then g i ⟨x.1, h⟩ else 0

/-- On each disc the joined function is the given one. -/
theorem joinFunctions_apply {U : X → Prop} (F : DiskFamily (discreteSite X) U)
    (g : ∀ i, {x // F.disk i x} → Int) (i : Fin F.arity) (x : {x // F.disk i x}) :
    joinFunctions F g ⟨x.1, F.inU i x.1 x.2⟩ = g i x := by
  rw [joinFunctions, Finset.sum_eq_single i]
  · exact dif_pos x.2
  · intro j _ hj
    exact dif_neg fun h => F.pairwise_disjoint j i hj x.1 h x.2
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Functions on the open sets of a discrete space. -/
noncomputable def functionAlgebra (X : Type u) : FactorizationAlgebra (discreteSite X) where
  value U := {x // U x} → Int
  factorize F g := joinFunctions F g
  empty_act _ := fun _ => 0
  unit := fun x => x.2.elim
  excision := by
    intro U F hF
    rw [discrete_covers_iff] at hF
    constructor
    · intro g g' h
      funext i x
      rw [← joinFunctions_apply F g, ← joinFunctions_apply F g']
      exact congrFun h _
    · intro f
      refine ⟨fun i x => f ⟨x.1, F.inU i x.1 x.2⟩, ?_⟩
      funext x
      obtain ⟨i, hi⟩ := hF x.1 x.2
      exact joinFunctions_apply F _ i ⟨x.1, hi⟩

/-- It is locally constant: a disc contained in another one is equal to it. -/
theorem functionAlgebra_locallyConstant (X : Type u) :
    IsLocallyConstant (functionAlgebra X).toPrefactorizationAlgebra := by
  rintro U V ⟨x, hx⟩ ⟨y, hy⟩ hUV
  have hxy : x = y := (hy x).mp (hUV x ((hx x).mpr rfl))
  have h : U = V := by
    funext z
    rw [hx z, hy z, hxy]
  subst h
  exact ⟨SimpleEquiv.refl _⟩

/-- Its factorization homology is the functions on the whole space, so one copy of
the value on a disc for each point. -/
noncomputable def functionAlgebra_homology (X : Type) :
    SimpleEquiv ((functionAlgebra X).value (discreteSite X).whole) (X → Int) where
  toFun f x := f ⟨x, True.intro⟩
  invFun f x := f x.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- Joining functions commutes with doubling. -/
theorem joinFunctions_double {U : X → Prop} (F : DiskFamily (discreteSite X) U)
    (g : ∀ i, {x // F.disk i x} → Int) :
    joinFunctions F (fun i y => 2 * g i y) = fun x => 2 * joinFunctions F g x := by
  funext x
  rw [joinFunctions, joinFunctions, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rfl
  · exact (mul_zero _).symm

/-- Doubling the values is a homomorphism. -/
noncomputable def doubleHom (X : Type u) :
    FactorizationAlgebraHom (functionAlgebra X) (functionAlgebra X) where
  toFun _ f := fun x => 2 * f x
  map_factorize F g := Path.stepChain (joinFunctions_double F g).symm
  map_empty _ := Path.stepChain <| by
    funext x
    exact mul_zero _

/-- Adding one to the values isn't: the empty family gives the function zero, and a
homomorphism has to preserve it. -/
theorem no_successor_hom {X : Type u} (x : X) :
    ¬ ∃ φ : FactorizationAlgebraHom (functionAlgebra X) (functionAlgebra X),
      ∀ U f, φ.toFun U f = fun x => f x + 1 := by
  rintro ⟨φ, hφ⟩
  have h := (φ.map_factorize (DiskFamily.empty (discreteSite X) (discreteSite X).whole)
    (fun i => nomatch i)).toEq
  rw [hφ] at h
  have h' := congrFun h ⟨x, True.intro⟩
  simp [functionAlgebra, joinFunctions, DiskFamily.empty] at h'

end Discrete

/-! ## Example: excision can fail

One copy of the integers for every open set, with the sum as product.  Two discs
that cover a space of two points give two numbers, and the sum forgets them. -/

section Sum

/-- The integers on every open set, with the sum of the values. -/
def sumAlgebra (S : FactorizationSite.{u}) : PrefactorizationAlgebra S where
  value _ := Int
  factorize _ g := ∑ i, g i
  empty_act x := x
  unit := 0

/-- The two points of `Bool` as a family of discs. -/
def twoPoints : DiskFamily (discreteSite Bool) (discreteSite Bool).whole where
  arity := 2
  disk i x := x = (i == 1)
  inU _ _ _ := True.intro
  disk_isDisk i := ⟨i == 1, fun _ => Iff.rfl⟩
  pairwise_disjoint := by
    intro i j hij x (hi : x = (i == 1)) (hj : x = (j == 1))
    apply hij
    revert hi hj
    revert i j x
    decide

/-- They cover the space. -/
theorem twoPoints_covers : twoPoints.Covers := by
  rw [discrete_covers_iff]
  rintro (_ | _) -
  · exact ⟨(0 : Fin 2), rfl⟩
  · exact ⟨(1 : Fin 2), rfl⟩

/-- The sum is not injective on them, so this prefactorization algebra does not
satisfy excision. -/
theorem sumAlgebra_no_excision :
    ¬ Function.Injective ((sumAlgebra (discreteSite Bool)).factorize twoPoints) := by
  intro h
  let a : Fin 2 → Int := fun i => if i = 0 then 1 else 0
  let b : Fin 2 → Int := fun i => if i = 0 then 0 else 1
  have hab : ∑ i, a i = ∑ i, b i := by decide
  have h' : a = b := h hab
  exact absurd (congrFun h' 0) (by decide)

end Sum

end FactorizationAlgebra
end Algebra
end Path
end ComputationalPaths
