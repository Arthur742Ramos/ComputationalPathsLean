/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic
import ComputationalPaths.Homological.ChainComplexes
import Mathlib.Data.Set.Basic

/-!
# Presheaves, exact cohomology sequences and δ-functors

Presheaves of abelian groups on an ordered set of opens, and the sequences that cohomology
satisfies: the long exact sequence, the sequence of Mayer and Vietoris, and δ-functors in the
sense of Grothendieck. The laws are given as computational paths.

## Key Results

- `PresheafData`: restriction along inclusions; `functionPresheaf` is an example, and
  `functionPresheaf_restrict_empty` says that restriction to the empty set forgets everything
- `LESData`: a long exact sequence, with image equal to kernel at each place
- `MayerVietorisData`: the Mayer-Vietoris sequence; `circleMayerVietoris` is that of the circle
- `DerivedFunctorData`: cohomological δ-functors, with a long exact sequence for each short exact
  one (`DerivedFunctorData.les`)
- `torsionFunctor`: kernel and cokernel of the multiplication by `m` are a δ-functor; its
  connecting homomorphism is that of the snake lemma and isn't zero
  (`torsionFunctor_connecting_ne_zero`)

Sheaf cohomology itself isn't constructed here.

## References

- Hartshorne, "Algebraic Geometry", Chapter III
- Grothendieck, "Sur quelques points d'algèbre homologique"
-/

set_option linter.unusedVariables false

namespace ComputationalPaths
namespace Path
namespace SheafCohomology

open Path

universe u v

/-! ## Presheaves -/

/-- A presheaf of abelian groups on an ordered set of opens: a group of sections for each open, and
a restriction homomorphism for each inclusion, compatible with composition. -/
structure PresheafData (O : Type u) [Preorder O] where
  /-- The sections over an open. -/
  sections : O → Type v
  [group : ∀ x, AddCommGroup (sections x)]
  /-- Restriction along an inclusion. -/
  restrict : ∀ {x y : O}, y ≤ x → sections x →+ sections y
  restrictId : ∀ (x : O) (s : sections x), Path (restrict (le_refl x) s) s
  restrictComp : ∀ {x y z : O} (h : y ≤ x) (k : z ≤ y) (s : sections x),
    Path (restrict (le_trans k h) s) (restrict k (restrict h s))

/-- The presheaf of integer functions on the subsets of `X`. -/
noncomputable def functionPresheaf (X : Type u) : PresheafData.{u, u} (Set X) where
  sections := fun U => U → Int
  restrict := fun {_ _} h =>
    { toFun := fun s x => s ⟨x.1, h x.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  restrictId := fun _ _ => Path.refl _
  restrictComp := fun _ _ _ => Path.refl _

/-- On the empty set all functions agree, so a function on `X` isn't determined by its restriction
there. The law `x|z = (x|y)|z` for every `y` would make it so. -/
theorem functionPresheaf_restrict_empty {X : Type u} (x : X) :
    ∃ s t : (functionPresheaf X).sections Set.univ, s ≠ t ∧
      (functionPresheaf X).restrict (Set.empty_subset Set.univ) s =
        (functionPresheaf X).restrict (Set.empty_subset Set.univ) t :=
  ⟨fun _ => 0, fun _ => 1, fun h => absurd (congrFun h ⟨x, trivial⟩) (by decide),
    funext fun y => y.2.elim⟩

/-! ## Long Exact Sequence -/

/-- A long exact cohomology sequence
`0 → A 0 → B 0 → C 0 → A 1 → B 1 → C 1 → A 2 → …` of abelian groups. -/
structure LESData (A B C : Nat → Type u) [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
    [∀ n, AddCommGroup (C n)] where
  f : ∀ n, A n →+ B n
  g : ∀ n, B n →+ C n
  /-- The connecting homomorphism. -/
  delta : ∀ n, C n →+ A (n + 1)
  fgExact : ∀ n x, Path (g n (f n x)) 0
  gdExact : ∀ n x, Path (delta n (g n x)) 0
  dfExact : ∀ n x, Path (f (n + 1) (delta n x)) 0
  /-- The first map is injective. -/
  fInjective : Function.Injective (f 0)
  /-- The kernel of `g` lies in the image of `f`. -/
  exactB : ∀ n y, g n y = 0 → ∃ x, f n x = y
  /-- The kernel of `delta` lies in the image of `g`. -/
  exactC : ∀ n y, delta n y = 0 → ∃ x, g n x = y
  /-- The kernel of `f` lies in the image of `delta`. -/
  exactA : ∀ n y, f (n + 1) y = 0 → ∃ x, delta n x = y

namespace LESData

variable {A B C : Nat → Type u} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
    [∀ n, AddCommGroup (C n)] (E : LESData A B C)

/-- If the cohomology of `B` is zero in the degrees `n` and `n + 1`, the connecting homomorphism
of degree `n` is bijective. -/
theorem delta_bijective (n : Nat) (h : ∀ x : B n, x = 0) (h' : ∀ x : B (n + 1), x = 0) :
    Function.Bijective (E.delta n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => E.exactA n x (h' _)⟩
  obtain ⟨y, rfl⟩ := E.exactC n x hx
  rw [h y, map_zero]

end LESData

/-! ## Connecting Homomorphism -/

/-- A connecting homomorphism `B → C → A' → B'` between two maps, exact at `C` and `A'`, as in
the snake lemma. -/
structure ConnectingData (B C A' B' : Type u) [AddCommGroup B] [AddCommGroup C] [AddCommGroup A']
    [AddCommGroup B'] where
  g : B →+ C
  /-- The connecting homomorphism. -/
  connect : C →+ A'
  f : A' →+ B'
  fConnectExact : ∀ x : C, Path (f (connect x)) 0
  connectGExact : ∀ x : B, Path (connect (g x)) 0
  /-- The kernel of the connecting homomorphism lies in the image of `g`. -/
  exactC : ∀ y, connect y = 0 → ∃ x, g x = y
  /-- The kernel of `f` lies in the image of the connecting homomorphism. -/
  exactA : ∀ y, f y = 0 → ∃ x, connect x = y

namespace ConnectingData

variable {B C A' B' : Type u} [AddCommGroup B] [AddCommGroup C] [AddCommGroup A']
    [AddCommGroup B'] (D : ConnectingData B C A' B')

/-- The connecting homomorphism is zero exactly when `g` is surjective. -/
theorem connect_eq_zero_iff : (∀ x, D.connect x = 0) ↔ Function.Surjective D.g :=
  ⟨fun h y => D.exactC y (h y), fun h x => by
    obtain ⟨y, rfl⟩ := h x
    exact (D.connectGExact y).toEq⟩

end ConnectingData

/-! ## Mayer–Vietoris -/

/-- The Mayer-Vietoris sequence of a space `X` covered by `U` and `V`, with `W = U ∩ V`:
`0 → X 0 → U 0 × V 0 → W 0 → X 1 → U 1 × V 1 → W 1 → …`. The first map restricts to `U` and to
`V`, the second is the difference of the restrictions to `W`. -/
structure MayerVietorisData (X U V W : Nat → Type u) [∀ n, AddCommGroup (X n)]
    [∀ n, AddCommGroup (U n)] [∀ n, AddCommGroup (V n)] [∀ n, AddCommGroup (W n)] where
  /-- Restriction from `X` to `U`. -/
  iU : ∀ n, X n →+ U n
  /-- Restriction from `X` to `V`. -/
  iV : ∀ n, X n →+ V n
  /-- Restriction from `U` to `W`. -/
  rU : ∀ n, U n →+ W n
  /-- Restriction from `V` to `W`. -/
  rV : ∀ n, V n →+ W n
  /-- The connecting homomorphism. -/
  mv_delta : ∀ n, W n →+ X (n + 1)
  /-- Both ways to restrict from `X` to `W` agree. -/
  mvExact1 : ∀ n x, Path (rU n (iU n x)) (rV n (iV n x))
  /-- Classes that agree on `W` come from `X`. -/
  mvExact2 : ∀ n u v, rU n u = rV n v → ∃ x, iU n x = u ∧ iV n x = v
  /-- The connecting homomorphism is zero on restrictions. -/
  mvDeltaZero : ∀ n u v, mv_delta n (rU n u - rV n v) = 0
  mvDeltaConv : ∀ n w, mv_delta n w = 0 → ∃ u v, rU n u - rV n v = w
  /-- Values of the connecting homomorphism restrict to zero on `U` and on `V`. -/
  mvDeltaExact : ∀ n w, Path ((iU (n + 1) (mv_delta n w), iV (n + 1) (mv_delta n w)) :
    U (n + 1) × V (n + 1)) 0
  mvXConv : ∀ n x, iU (n + 1) x = 0 → iV (n + 1) x = 0 → ∃ w, mv_delta n w = x
  /-- In degree 0 a class that is zero on `U` and `V` is zero. -/
  mvInjective : ∀ x, iU 0 x = 0 → iV 0 x = 0 → x = 0

namespace MayerVietorisData

variable {X U V W : Nat → Type u} [∀ n, AddCommGroup (X n)]
    [∀ n, AddCommGroup (U n)] [∀ n, AddCommGroup (V n)] [∀ n, AddCommGroup (W n)]
    (M : MayerVietorisData X U V W)

/-- The difference of the restrictions to `W`. -/
def rUV (n : Nat) : U n × V n →+ W n := (M.rU n).coprod (-(M.rV n))

theorem rUV_apply (n : Nat) (p : U n × V n) : M.rUV n p = M.rU n p.1 - M.rV n p.2 :=
  (sub_eq_add_neg _ _).symm

/-- The composite of the two maps is zero. -/
noncomputable def ruv_restrict (n : Nat) (x : X n) :
    Path (M.rUV n (M.iU n x, M.iV n x)) 0 :=
  Path.stepChain (by rw [rUV_apply, (M.mvExact1 n x).toEq, sub_self])

end MayerVietorisData

/-! ### The circle -/

/-- The cohomology of the circle: `ℤ` in the degrees 0 and 1. -/
def CircleTerm : Nat → Type
  | 0 => Int
  | 1 => Int
  | _ + 2 => PUnit

/-- The cohomology of an arc: `ℤ` in degree 0. -/
def ArcTerm : Nat → Type
  | 0 => Int
  | _ + 1 => PUnit

/-- The cohomology of two disjoint arcs: `ℤ × ℤ` in degree 0. -/
def TwoArcTerm : Nat → Type
  | 0 => Int × Int
  | _ + 1 => PUnit

noncomputable instance : ∀ n, AddCommGroup (CircleTerm n)
  | 0 => inferInstanceAs (AddCommGroup Int)
  | 1 => inferInstanceAs (AddCommGroup Int)
  | _ + 2 => inferInstanceAs (AddCommGroup PUnit)

noncomputable instance : ∀ n, AddCommGroup (ArcTerm n)
  | 0 => inferInstanceAs (AddCommGroup Int)
  | _ + 1 => inferInstanceAs (AddCommGroup PUnit)

noncomputable instance : ∀ n, AddCommGroup (TwoArcTerm n)
  | 0 => inferInstanceAs (AddCommGroup (Int × Int))
  | _ + 1 => inferInstanceAs (AddCommGroup PUnit)

/-- The Mayer-Vietoris sequence of the circle, covered by two arcs that meet in two arcs:
`0 → ℤ → ℤ × ℤ → ℤ × ℤ → ℤ → 0`. The connecting homomorphism is `(c, d) ↦ c - d`. The groups are
written down here; that they are the cohomology of these spaces isn't proved. -/
noncomputable def circleMayerVietoris :
    MayerVietorisData CircleTerm ArcTerm ArcTerm TwoArcTerm where
  iU := fun n => match n with
    | 0 => AddMonoidHom.id Int
    | _ + 1 => 0
  iV := fun n => match n with
    | 0 => AddMonoidHom.id Int
    | _ + 1 => 0
  rU := fun n => match n with
    | 0 => (AddMonoidHom.id Int).prod (AddMonoidHom.id Int)
    | _ + 1 => 0
  rV := fun n => match n with
    | 0 => (AddMonoidHom.id Int).prod (AddMonoidHom.id Int)
    | _ + 1 => 0
  mv_delta := fun n => match n with
    | 0 => (AddMonoidHom.id Int).coprod (-AddMonoidHom.id Int)
    | _ + 1 => 0
  mvExact1 := fun n x => match n with
    | 0 => Path.refl _
    | _ + 1 => Path.refl _
  mvExact2 := fun n u v h => match n, u, v, h with
    | 0, u, v, h => ⟨u, rfl, _root_.congrArg Prod.fst h⟩
    | 1, _, _, _ => ⟨(0 : Int), rfl, rfl⟩
    | _ + 2, _, _, _ => ⟨PUnit.unit, rfl, rfl⟩
  mvDeltaZero := fun n u v => match n, u, v with
    | 0, (u : Int), (v : Int) => by
      show (u - v) + -(u - v) = 0
      omega
    | _ + 1, _, _ => rfl
  mvDeltaConv := fun n w h => match n, w, h with
    | 0, ((c, d) : Int × Int), h => ⟨c, (0 : Int), by
      have h' : c + -d = 0 := h
      refine Prod.ext ?_ ?_
      · show c - 0 = c
        omega
      · show c - 0 = d
        omega⟩
    | _ + 1, _, _ => ⟨PUnit.unit, PUnit.unit, rfl⟩
  mvDeltaExact := fun _ _ => Path.refl _
  mvXConv := fun n x h h' => match n, x, h, h' with
    | 0, (x : Int), _, _ => ⟨((x, 0) : Int × Int), by
      show x + -0 = x
      omega⟩
    | _ + 1, _, _, _ => ⟨PUnit.unit, rfl⟩
  mvInjective := fun _ h _ => h

/-- The class 1 of degree 1 of the circle is zero on both arcs, and it isn't zero. -/
theorem circle_class : circleMayerVietoris.iU 1 (1 : Int) = 0 ∧
    circleMayerVietoris.iV 1 (1 : Int) = 0 ∧ (1 : Int) ≠ 0 := ⟨rfl, rfl, by decide⟩

/-! ## Derived Functor -/

open ComputationalPaths.Path.Homological (SESData SnakeData)

/-- A cohomological δ-functor on abelian groups in the sense of Grothendieck: additive functors
`obj 0, obj 1, …` and, for each short exact sequence, connecting homomorphisms that make a long exact
sequence and are natural. The right derived functors of a left exact functor are of this kind; that
they are universal isn't required here. -/
structure DerivedFunctorData where
  /-- The value of the functor of degree `n` on a group. -/
  obj : Nat → ∀ (A : Type u) [AddCommGroup A], Type u
  [grp : ∀ n (A : Type u) [AddCommGroup A], AddCommGroup (obj n A)]
  /-- The value on a homomorphism. -/
  derF : ∀ n {A B : Type u} [AddCommGroup A] [AddCommGroup B], (A →+ B) → (obj n A →+ obj n B)
  derFId : ∀ n {A : Type u} [AddCommGroup A] (x : obj n A), derF n (AddMonoidHom.id A) x = x
  derFComp : ∀ n {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (x : obj n A), derF n (g.comp f) x = derF n g (derF n f x)
  derFAddHom : ∀ n {A B : Type u} [AddCommGroup A] [AddCommGroup B] (f g : A →+ B)
    (x : obj n A), derF n (f + g) x = derF n f x + derF n g x
  /-- The connecting homomorphism of a short exact sequence. -/
  connecting : ∀ n {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C],
    SESData A B C → (obj n C →+ obj (n + 1) A)
  /-- The functor of degree 0 keeps injections of short exact sequences. -/
  derFInjective : ∀ {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (S : SESData A B C), Function.Injective (derF 0 S.f)
  exactB : ∀ n {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (S : SESData A B C) y, derF n S.g y = 0 → ∃ x, derF n S.f x = y
  connectG : ∀ n {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (S : SESData A B C) x, Path (connecting n S (derF n S.g x)) 0
  exactC : ∀ n {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (S : SESData A B C) y, connecting n S y = 0 → ∃ x, derF n S.g x = y
  connectExact : ∀ n {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (S : SESData A B C) x, Path (derF (n + 1) S.f (connecting n S x)) 0
  exactA : ∀ n {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (S : SESData A B C) y, derF (n + 1) S.f y = 0 → ∃ x, connecting n S x = y
  /-- The connecting homomorphisms are natural in the short exact sequence. -/
  connectNatural : ∀ n {A B C A' B' C' : Type u} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
    (T : SnakeData A B C A' B' C') x,
    connecting n T.botSES (derF n T.γ x) = derF (n + 1) T.α (connecting n T.topSES x)

namespace DerivedFunctorData

attribute [instance] DerivedFunctorData.grp

variable (R : DerivedFunctorData.{u}) {A B C : Type u} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C]

/-- The zero homomorphism induces zero. -/
theorem derF_zeroHom (n : Nat) (x : R.obj n A) : R.derF n (0 : A →+ B) x = 0 := by
  have h := R.derFAddHom n (0 : A →+ B) 0 x
  rw [add_zero] at h
  exact left_eq_add.1 h

/-- The long exact sequence of a short exact sequence. -/
noncomputable def les (S : SESData A B C) :
    LESData (fun n => R.obj n A) (fun n => R.obj n B) (fun n => R.obj n C) where
  f := fun n => R.derF n S.f
  g := fun n => R.derF n S.g
  delta := fun n => R.connecting n S
  fgExact := fun n x => Path.stepChain (by
    rw [← R.derFComp, show S.g.comp S.f = 0 from AddMonoidHom.ext fun x => (S.exact x).toEq,
      R.derF_zeroHom])
  gdExact := fun n x => R.connectG n S x
  dfExact := fun n x => R.connectExact n S x
  fInjective := R.derFInjective S
  exactB := fun n => R.exactB n S
  exactC := fun n => R.exactC n S
  exactA := fun n => R.exactA n S

end DerivedFunctorData

/-! ### Torsion and cokernel of multiplication -/

section Torsion

variable (m : Nat)

/-- Multiplication by `m`. -/
def mulBy (A : Type u) [AddCommGroup A] : A →+ A where
  toFun := fun x => m • x
  map_zero' := smul_zero m
  map_add' := smul_add m

/-- The kernel of the multiplication by `m` in degree 0, its cokernel in degree 1, and zero in
higher degrees. -/
def TorsionTerm (n : Nat) (A : Type u) [AddCommGroup A] : Type u :=
  match n with
  | 0 => (mulBy m A).ker
  | 1 => A ⧸ (mulBy m A).range
  | _ + 2 => PUnit

noncomputable instance : ∀ n (A : Type u) [AddCommGroup A], AddCommGroup (TorsionTerm m n A)
  | 0, A, _ => inferInstanceAs (AddCommGroup (mulBy m A).ker)
  | 1, A, _ => inferInstanceAs (AddCommGroup (A ⧸ (mulBy m A).range))
  | _ + 2, _, _ => inferInstanceAs (AddCommGroup PUnit)

/-- Multiplication by `m` on a short exact sequence. -/
noncomputable def mulSnake {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (S : SESData A B C) : SnakeData A B C A B C where
  topSES := S
  botSES := S
  α := mulBy m A
  β := mulBy m B
  γ := mulBy m C
  leftSq := fun x => Path.stepChain (map_nsmul S.f m x).symm
  rightSq := fun x => Path.stepChain (map_nsmul S.g m x).symm

/-- The map on kernels. -/
def kerMap {A B : Type u} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    (mulBy m A).ker →+ (mulBy m B).ker :=
  (f.comp (AddSubgroup.subtype _)).codRestrict _ fun x => by
    show m • f x.1 = 0
    rw [← map_nsmul, show m • x.1 = 0 from x.2, map_zero]

/-- The map on cokernels. -/
def cokerMap {A B : Type u} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    A ⧸ (mulBy m A).range →+ B ⧸ (mulBy m B).range :=
  QuotientAddGroup.map _ _ f (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, (map_nsmul f m x).symm⟩)

/-- Kernel and cokernel of the multiplication by `m`, as a δ-functor. Its connecting homomorphism
is the one of the snake lemma. For `m > 0` the functors are `Extⁿ(ℤ/m, -)`; this isn't proved
here. For `m = 0` they are not: the group in degree 1 is then `A / 0`, a copy of `A`, but
`Ext¹(ℤ, A)` is zero. -/
noncomputable def torsionFunctor : DerivedFunctorData.{u} where
  obj := fun n A _ => TorsionTerm m n A
  derF := fun n _ _ _ _ f => match n with
    | 0 => kerMap m f
    | 1 => cokerMap m f
    | _ + 2 => 0
  derFId := fun n _ _ x => match n, x with
    | 0, _ => rfl
    | 1, x => by
      induction x using QuotientAddGroup.induction_on with
      | H x => rfl
    | _ + 2, _ => rfl
  derFComp := fun n _ _ _ _ _ _ f g x => match n, x with
    | 0, _ => rfl
    | 1, x => by
      induction x using QuotientAddGroup.induction_on with
      | H x => rfl
    | _ + 2, _ => rfl
  derFAddHom := fun n _ _ _ _ f g x => match n, x with
    | 0, _ => rfl
    | 1, x => by
      induction x using QuotientAddGroup.induction_on with
      | H x => rfl
    | _ + 2, _ => rfl
  connecting := fun n _ _ _ _ _ _ S => match n with
    | 0 => (mulSnake m S).snakeConnect
    | _ + 1 => 0
  derFInjective := fun S x y h => Subtype.ext (S.f_injective (_root_.congrArg Subtype.val h))
  exactB := fun n _ _ _ _ _ _ S y h => match n, y, h with
    | 0, y, h => by
      obtain ⟨x, hx⟩ := (S.g_eq_zero_iff y.1).1 (_root_.congrArg Subtype.val h)
      refine ⟨⟨x, S.f_injective ?_⟩, Subtype.ext hx⟩
      show S.f (m • x) = S.f 0
      rw [map_nsmul, hx, map_zero]
      exact y.2
    | 1, y, h => by
      induction y using QuotientAddGroup.induction_on with
      | H y =>
        obtain ⟨c, hc⟩ := (QuotientAddGroup.eq_zero_iff _).1 h
        obtain ⟨b, rfl⟩ := S.g_surjective c
        obtain ⟨x, hx⟩ := (S.g_eq_zero_iff (y - m • b)).1 (by
          rw [map_sub, map_nsmul]
          exact sub_eq_zero.2 hc.symm)
        refine ⟨QuotientAddGroup.mk x, ?_⟩
        refine QuotientAddGroup.eq.2 ⟨b, ?_⟩
        show m • b = -S.f x + y
        rw [hx, neg_sub, sub_add_cancel]
    | _ + 2, _, _ => ⟨PUnit.unit, rfl⟩
  connectG := fun n _ _ _ _ _ _ S x => match n, x with
    | 0, x => Path.stepChain (((mulSnake m S).snake_exact_ker _).2 ⟨x.1, x.2, rfl⟩)
    | _ + 1, _ => Path.refl _
  exactC := fun n _ _ _ _ _ _ S y h => match n, y, h with
    | 0, y, h => by
      obtain ⟨b, hb, hy⟩ := ((mulSnake m S).snake_exact_ker y).1 h
      exact ⟨⟨b, hb⟩, Subtype.ext hy⟩
    | 1, y, _ => by
      induction y using QuotientAddGroup.induction_on with
      | H y =>
        obtain ⟨b, rfl⟩ := S.g_surjective y
        exact ⟨QuotientAddGroup.mk b, rfl⟩
    | _ + 2, _, _ => ⟨PUnit.unit, rfl⟩
  connectExact := fun n _ _ _ _ _ _ S x => match n, x with
    | 0, x => Path.stepChain (by
      obtain ⟨b, a, hb, ha⟩ := (mulSnake m S).exists_connect x.1 x.2
      have h : (mulSnake m S).snakeConnect x = QuotientAddGroup.mk a :=
        (mulSnake m S).snakeConnect_eq x hb ha
      refine (_root_.congrArg (cokerMap m S.f) h).trans ?_
      exact (QuotientAddGroup.eq_zero_iff _).2 ⟨b, ha.symm⟩)
    | _ + 1, _ => Path.refl _
  exactA := fun n _ _ _ _ _ _ S y h => match n, y, h with
    | 0, y, h => by
      induction y using QuotientAddGroup.induction_on with
      | H y => exact ((mulSnake m S).snake_exact_coker y).2 ((QuotientAddGroup.eq_zero_iff _).1 h)
    | _ + 1, _, _ => ⟨0, rfl⟩
  connectNatural := fun n _ _ _ _ _ _ _ _ _ _ _ _ T x => match n, x with
    | 0, x => by
      obtain ⟨b, a, hb, ha⟩ := (mulSnake m T.topSES).exists_connect x.1 x.2
      have h : (mulSnake m T.topSES).snakeConnect x = QuotientAddGroup.mk a :=
        (mulSnake m T.topSES).snakeConnect_eq x hb ha
      refine Eq.trans ?_ (_root_.congrArg (cokerMap m T.α) h).symm
      refine (mulSnake m T.botSES).snakeConnect_eq _ (b := T.β b) (a := T.α a) ?_ ?_
      · show T.botSES.g (T.β b) = T.γ x.1
        rw [← (T.rightSq b).toEq]
        exact _root_.congrArg T.γ hb
      · show T.botSES.f (T.α a) = m • T.β b
        rw [← (T.leftSq a).toEq, ← map_nsmul]
        exact _root_.congrArg T.β ha
    | _ + 1, _ => rfl

/-- The connecting homomorphism of `0 → ℤ → ℤ → ℤ/2 → 0` for the multiplication by 2 isn't
zero. -/
theorem torsionFunctor_connecting_ne_zero :
    ∃ x, (torsionFunctor 2).connecting 0 (SESData.mulInt 2 (by decide)) x ≠ 0 := by
  refine ⟨⟨(1 : ZMod 2), by decide⟩, fun h => ?_⟩
  obtain ⟨b, hb, h1⟩ := ((mulSnake 2 (SESData.mulInt 2 (by decide))).snake_exact_ker _).1 h
  have hb' : (2 : Nat) • (b : Int) = 0 := hb
  have h1' : ((b : Int) : ZMod 2) = 1 := h1
  rw [show b = 0 by simpa using hb'] at h1'
  exact absurd h1' (by decide)

end Torsion

end SheafCohomology
end Path
end ComputationalPaths
