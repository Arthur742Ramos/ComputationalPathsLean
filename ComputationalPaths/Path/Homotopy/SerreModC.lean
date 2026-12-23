/-
# Serre Mod C Theory

This module defines classes of types that are closed under the operations of a Serre class, and maps
whose kernel and cokernel lie in such a class.  The Whitehead theorem is proved for the homotopy
groups `PiN` built from computational paths, with the condition on path components that those
groups, which have one element, can't replace.  The mod C Hurewicz theorem is not proved: it needs
homology groups of spaces.  `ModCHurewiczData` contains the C-isomorphism as input.

## Key Results

- `SerreClass`: Serre class predicate with closure properties.
- `CIsomorphismOfGroups`: Serre's notion, for a homomorphism of abelian groups: its kernel
  and its cokernel lie in the class.
- `CIsomorphismOfPointedTypes`: the same for a map of pointed types, with the cokernel of pointed
  sets.  It implies `CIsomorphismOfGroups` for homomorphisms.  Multiplication by 2 on the
  integers shows that it is stronger (`double_cIsomorphismOfGroups_finite`,
  `double_not_cIsomorphismOfPointedTypes_finite`).
- `ModCHurewiczData`: a map with a C-isomorphism as part of the data.
- `WhiteheadTheorem.piNInduced`: the map on homotopy groups induced by a function.
- `WhiteheadTheorem.whiteheadTheorem`: a weak equivalence has an inverse.
- `WhiteheadTheorem.bool_not_weakEquiv`: the map from two points to one is not a weak equivalence.
- `ModCWhiteheadData`, `ModCWhiteheadData.toWhiteheadEquiv`, `modCWhiteheadOfWeakEquiv`: weak equivalences are
  C-isomorphisms on homotopy groups for every class C.
- `finiteSerreClass`: finite types.  `not_cIsomorphismOfGroups_finite` is a homomorphism that
  isn't an isomorphism modulo finite groups.

Serre's theorem that `π_n(S^k)` is finite for odd `k` and `n ≠ k` is not proved.
-/

import Mathlib.Algebra.Ring.Parity
import Mathlib.Topology.Category.TopCat.Sphere
-- import ComputationalPaths.Path.Homotopy.HigherHomotopyGroups  -- DISABLED: universe level mismatch
import ComputationalPaths.Path.Homotopy.HurewiczTheorem
import ComputationalPaths.Path.Homotopy.WhiteheadTheorem
import ComputationalPaths.Path.Homotopy.HoTT
import ComputationalPaths.Path.Rewrite.RwEq
import Batteries.Tactic.Alias
import Mathlib.GroupTheory.QuotientGroup.Defs

namespace HurewiczTheorem

/-- Abstract Hurewicz data: a map with domain/codomain and a distinguished
codomain element. -/
structure HurewiczData (G H : Type u) where
  toFun : G → H
  oneH : H

/-- Separate computational certificate that Hurewicz data is an
equivalence, preserving the original `HurewiczData` constructor API. -/
structure HurewiczEquivalenceCertificate
    {G H : Type u} (D : HurewiczData G H) where
  inverse : H → G
  left_inv : ∀ g, ComputationalPaths.Path (inverse (D.toFun g)) g
  right_inv : ∀ h, ComputationalPaths.Path (D.toFun (inverse h)) h

/-- Another name for `HurewiczData`: a map and an element.  It contains no isomorphism. -/
noncomputable def HurewiczIso (G H : Type u) : Type u :=
  HurewiczData G H

/-- The identity map as Hurewicz data. -/
noncomputable def hurewiczIdIso (G : Type u) (_mul : G → G → G) (one : G) : HurewiczIso G G :=
  { toFun := id, oneH := one }

/-- The identity Hurewicz map has the canonical equivalence certificate. -/
noncomputable def hurewiczIdCertificate
    (G : Type u) (mul : G → G → G) (one : G) :
    HurewiczEquivalenceCertificate (hurewiczIdIso G mul one) where
  inverse := id
  left_inv := fun g => ComputationalPaths.Path.refl g
  right_inv := fun g => ComputationalPaths.Path.refl g

/-- Applying both Hurewicz round trips gives a two-stage computational
reduction back to the original class. -/
noncomputable def HurewiczData.doubleRoundTripPath
    {G H : Type u} (D : HurewiczData G H)
    (C : HurewiczEquivalenceCertificate D) (g : G) :
    ComputationalPaths.Path
      (C.inverse (D.toFun (C.inverse (D.toFun g)))) g :=
  ComputationalPaths.Path.trans
    (ComputationalPaths.Path.congrArg C.inverse
      (C.right_inv (D.toFun g)))
    (C.left_inv g)

/-- The double Hurewicz round trip is coherently invertible. -/
noncomputable def HurewiczData.doubleRoundTripCoherence
    {G H : Type u} (D : HurewiczData G H)
    (C : HurewiczEquivalenceCertificate D) (g : G) :
    ComputationalPaths.Path.RwEq
      (ComputationalPaths.Path.trans (D.doubleRoundTripPath C g)
        (ComputationalPaths.Path.symm (D.doubleRoundTripPath C g)))
      (ComputationalPaths.Path.refl
        (C.inverse (D.toFun (C.inverse (D.toFun g))))) :=
  ComputationalPaths.Path.rweq_cmpA_inv_right (D.doubleRoundTripPath C g)

end HurewiczTheorem

namespace WhiteheadTheorem

/-- The map on the `n`-th homotopy group that a function induces: it applies `f` to the loops. -/
noncomputable def piNInduced (n : Nat) {A B : Type u} (f : A → B) (a : A) :
    ComputationalPaths.Path.Homotopy.WhiteheadTheorem.PiN n A a →
      ComputationalPaths.Path.Homotopy.WhiteheadTheorem.PiN n B (f a) :=
  ComputationalPaths.Path.Homotopy.WhiteheadTheorem.piNMap f n a

/-- A weak equivalence: a bijection on path components and on all homotopy groups.  The groups have
one element here, so the last condition always holds (`WeakEquivData.ofComponents`); the first two
carry the content. -/
structure WeakEquivData {A B : Type u} (f : A → B) : Prop where
  /-- Points with joined images are joined. -/
  reflects : ∀ a a', Nonempty (ComputationalPaths.Path (f a) (f a')) →
    Nonempty (ComputationalPaths.Path a a')
  /-- Every point is joined to an image. -/
  onto : ∀ b, ∃ a, Nonempty (ComputationalPaths.Path (f a) b)
  /-- The induced maps on homotopy groups are bijective. -/
  bijective_piN : ∀ n a, Function.Bijective (piNInduced n f a)

/-- The condition on homotopy groups follows from the others. -/
theorem WeakEquivData.ofComponents {A B : Type u} {f : A → B}
    (reflects : ∀ a a', Nonempty (ComputationalPaths.Path (f a) (f a')) →
      Nonempty (ComputationalPaths.Path a a'))
    (onto : ∀ b, ∃ a, Nonempty (ComputationalPaths.Path (f a) b)) : WeakEquivData f :=
  ⟨reflects, onto,
    (ComputationalPaths.Path.Homotopy.WhiteheadTheorem.weakEquiv_of_any f).bijective_piN⟩

/-- A weak equivalence is bijective. -/
theorem WeakEquivData.bijective {A B : Type u} {f : A → B} (w : WeakEquivData f) :
    Function.Bijective f :=
  (ComputationalPaths.Path.Homotopy.WhiteheadTheorem.homotopyEquivalence_nonempty_iff f).1
    (ComputationalPaths.Path.Homotopy.WhiteheadTheorem.whitehead_components w.reflects w.onto)

/-- The map from two points to one point is not a weak equivalence. -/
theorem bool_not_weakEquiv : ¬ WeakEquivData (fun _ : Bool => ()) := fun w =>
  Bool.noConfusion (w.bijective.1 (rfl : () = ()) : true = false)

/-- Computational inverse data for a weak equivalence. -/
structure WeakEquivCertificate {A B : Type u} (f : A → B) where
  inverse : B → A
  left_path : ∀ a, ComputationalPaths.Path (inverse (f a)) a
  right_path : ∀ b, ComputationalPaths.Path (f (inverse b)) b

/-- A bijection supplies a computational weak-equivalence certificate. -/
noncomputable def weakEquivCertificateOfBijective
    {A B : Type u} (f : A → B) (h : Function.Bijective f) :
    WeakEquivCertificate f where
  inverse := fun b => (h.2 b).choose
  left_path := fun a => ComputationalPaths.Path.stepChain
    (h.1 ((h.2 (f a)).choose_spec))
  right_path := fun b => ComputationalPaths.Path.stepChain
    ((h.2 b).choose_spec)

/-- A two-sided inverse of a function.  In this library homotopies are pointwise equalities, so
this is a homotopy equivalence. -/
structure WhiteheadEquiv {A B : Type u} (f : A → B) where
  /-- The forward equivalence map. -/
  inverse : B → A
  /-- Left inverse condition. -/
  left_inv : ∀ a, inverse (f a) = a
  /-- Right inverse condition. -/
  right_inv : ∀ b, f (inverse b) = b

/-- **Whitehead's theorem** in this setting: a weak equivalence has an inverse. -/
noncomputable def whiteheadTheorem {A B : Type u} (f : A → B)
    (w : WeakEquivData f) : WhiteheadEquiv f :=
  let C := weakEquivCertificateOfBijective f w.bijective
  { inverse := C.inverse
    left_inv := fun a => (C.left_path a).toEq
    right_inv := fun b => (C.right_path b).toEq }

end WhiteheadTheorem

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace SerreModC

universe u

/-! ## Sphere aliases -/

/-- The n-sphere used in Serre-mod-C statements. -/
abbrev Sphere (n : Nat) : Type u :=
  TopCat.sphere (n := n)

/-! ## Serre classes -/

/-- A type `B` with injective coordinates in `A` and `C`: the set-level form of an extension of `C`
by `A`. -/
structure TypeExtension (A B C : Type u) where
  /-- Encode the middle term by its subobject and quotient coordinates. -/
  encode : B → A × C
  encode_injective : Function.Injective encode

/-- A Serre class of types with closure properties recorded as data. -/
structure SerreClass where
  /-- Membership predicate for the class. -/
  mem : Type u → Prop
  /-- The unit type lies in the class. -/
  mem_unit : mem PUnit
  /-- Closure under equivalence. -/
  closed_equiv : ∀ {A B : Type u}, A ≃ B → mem A → mem B
  /-- Closure under subtypes. -/
  closed_subtype : ∀ {A : Type u} (P : A → Prop), mem A → mem { a // P a }
  /-- Closure under quotients. -/
  closed_quot : ∀ {A : Type u} (r : A → A → Prop), mem A → mem (Quot r)
  /-- Closure under extensions carrying explicit subobject/quotient
  coordinates. -/
  closed_extension :
    ∀ {A B C : Type u}, TypeExtension A B C → mem A → mem C → mem B

/-- The universal Serre class: membership carries the canonical
self-equivalence of each type. -/
noncomputable def SerreClass.trivial : SerreClass where
  mem := fun A => Nonempty (A ≃ A)
  mem_unit := ⟨Equiv.refl PUnit⟩
  closed_equiv := by
    intro _ B _ _
    exact ⟨Equiv.refl B⟩
  closed_subtype := by
    intro _ P _
    exact ⟨Equiv.refl { a // P a }⟩
  closed_quot := by
    intro _ r _
    exact ⟨Equiv.refl (Quot r)⟩
  closed_extension := by
    intro _ B _ _ _ _
    exact ⟨Equiv.refl B⟩

/-! ## C-isomorphisms -/

/-- The C-kernel of a map at a chosen basepoint. -/
noncomputable def cKernel {A B : Type u} (f : A → B) (b0 : B) : Type u :=
  { a : A // f a = b0 }

/-- Pointed equivalence relation generated by collapsing the image of a map
to the chosen zero/base element. -/
inductive CokernelRel {A B : Type u} (f : A → B) (b0 : B) : B → B → Prop
  | refl (b : B) : CokernelRel f b0 b b
  | image (a : A) : CokernelRel f b0 (f a) b0
  | symm {b c : B} : CokernelRel f b0 b c → CokernelRel f b0 c b
  | trans {b c d : B} :
      CokernelRel f b0 b c → CokernelRel f b0 c d →
      CokernelRel f b0 b d

/-- The pointed set-level cokernel is the quotient collapsing the image to
the distinguished codomain element.  For a homomorphism of groups this is larger than the quotient
group by the image, because different elements outside the image stay different. -/
noncomputable def cCokernel {A B : Type u} (f : A → B) (b0 : B) : Type u :=
  Quot (CokernelRel f b0)

/-- A C-isomorphism of pointed types: the kernel and the set-level cokernel `cCokernel`
lie in the class.  Serre's notion `CIsomorphismOfGroups` is about homomorphisms and uses
the quotient group as the cokernel, which is a weaker condition
(`CIsomorphismOfPointedTypes.cIsomorphismOfGroups`): multiplication by 2 on the integers
is an isomorphism modulo finite groups (`double_cIsomorphismOfGroups_finite`), but it
isn't one here (`double_not_cIsomorphismOfPointedTypes_finite`). -/
structure CIsomorphismOfPointedTypes (C : SerreClass) {A B : Type u} (f : A → B) (b0 : B) :
    Prop where
  /-- Kernel lies in C. -/
  ker_in_C : C.mem (cKernel f b0)
  /-- Cokernel lies in C. -/
  coker_in_C : C.mem (cCokernel f b0)

/-- Any map is a C-isomorphism for the trivial Serre class. -/
theorem cIsomorphismOfPointedTypes_trivial {A B : Type u} (_f : A → B) (_b0 : B) :
    CIsomorphismOfPointedTypes SerreClass.trivial _f _b0 := by
  exact
    { ker_in_C := ⟨Equiv.refl _⟩
      coker_in_C := ⟨Equiv.refl _⟩ }

/-! ## Mod C Hurewicz -/

/-- A map with a proof that it is a C-isomorphism.  In the mod C Hurewicz theorem the map is
`π_n(X) → H_n(X)` and the proof is the conclusion; here both are input, and neither spaces nor
connectivity occur. -/
structure ModCHurewiczData (C : SerreClass) (G H : Type u)
    extends HurewiczTheorem.HurewiczData G H where
  /-- The Hurewicz map is a C-isomorphism. -/
  cIsom : CIsomorphismOfPointedTypes C toFun oneH

/-! ## Mod C Whitehead -/

/-- A weak equivalence with C-isomorphisms on all homotopy groups. -/
structure ModCWhiteheadData (C : SerreClass) {A B : Type u} (f : A → B) : Prop
    extends WhiteheadTheorem.WeakEquivData f where
  /-- Each induced map on π_n is a C-isomorphism at every basepoint. -/
  cisom_piN : ∀ (n : Nat) (a : A), CIsomorphismOfPointedTypes C (WhiteheadTheorem.piNInduced n f a)
    (PathRwQuot.refl (f a))

/-- A bijective map is a C-isomorphism for every class C, since its kernel and cokernel have one
element. -/
theorem cIsomorphismOfPointedTypes_of_bijective (C : SerreClass) {A B : Type u} {f : A → B}
    (h : Function.Bijective f) (b0 : B) : CIsomorphismOfPointedTypes C f b0 where
  ker_in_C := by
    obtain ⟨a, ha⟩ := h.2 b0
    exact C.closed_equiv
      ⟨fun _ => ⟨a, ha⟩, fun _ => PUnit.unit, fun _ => rfl,
        fun x => Subtype.ext (h.1 (ha.trans x.2.symm))⟩ C.mem_unit
  coker_in_C := by
    refine C.closed_equiv ⟨fun _ => Quot.mk _ b0, fun _ => PUnit.unit, fun _ => rfl, ?_⟩
      C.mem_unit
    rintro ⟨b⟩
    obtain ⟨a, rfl⟩ := h.2 b
    exact (Quot.sound (CokernelRel.image a)).symm

/-- Weak equivalences are C-isomorphisms on homotopy groups for every class C. -/
theorem modCWhiteheadOfWeakEquiv (C : SerreClass) {A B : Type u} {f : A → B}
    (w : WhiteheadTheorem.WeakEquivData f) : ModCWhiteheadData C f where
  toWeakEquivData := w
  cisom_piN := fun n a => cIsomorphismOfPointedTypes_of_bijective C (w.bijective_piN n a) _

/-- Builds `WhiteheadTheorem.WhiteheadEquiv f` from the underlying `WeakEquivData` without using
the C-isomorphisms.  Serre's mod C Whitehead theorem, which compares homotopy and homology modulo C,
is not stated here. -/
noncomputable def ModCWhiteheadData.toWhiteheadEquiv {C : SerreClass} {A B : Type u} {f : A → B}
    (w : ModCWhiteheadData C f) : WhiteheadTheorem.WhiteheadEquiv f :=
  WhiteheadTheorem.whiteheadTheorem f w.toWeakEquivData

/-! ## Finite types -/

/-- Finiteness predicate for Serre-mod-C statements. -/
abbrev IsFinite (A : Type u) : Prop :=
  _root_.Finite A

/-- PUnit is finite (maps into Fin 1). -/
theorem isFinite_punit : IsFinite PUnit :=
  inferInstance

/-- The Serre class of finite types. -/
noncomputable def finiteSerreClass : SerreClass where
  mem := IsFinite
  mem_unit := isFinite_punit
  closed_equiv := by
    intro A B e hA
    letI : _root_.Finite A := hA
    exact _root_.Finite.of_injective e.symm e.symm.injective
  closed_subtype := by
    intro A P hA
    letI : _root_.Finite A := hA
    infer_instance
  closed_quot := by
    intro A r hA
    letI : _root_.Finite A := hA
    infer_instance
  closed_extension := by
    intro A B C ext hA hC
    letI : _root_.Finite A := hA
    letI : _root_.Finite C := hC
    exact _root_.Finite.of_injective ext.encode ext.encode_injective

/-- Multiplication by 2 on the integers is not a `CIsomorphismOfPointedTypes` for finite
types: the odd numbers stay different in the set-level cokernel.  Its cokernel as a
homomorphism is the finite group ℤ/2, so it is a `CIsomorphismOfGroups`
(`double_cIsomorphismOfGroups_finite`). -/
theorem double_not_cIsomorphismOfPointedTypes_finite :
    ¬ CIsomorphismOfPointedTypes finiteSerreClass.{0} (fun x : Int => 2 * x) 0 := by
  intro h
  have hf : _root_.Finite (cCokernel (fun x : Int => 2 * x) 0) := h.coker_in_C
  -- send the even numbers to 0 and keep the odd ones
  let g : Int → Int := fun b => if b % 2 = 0 then 0 else b
  have hg : ∀ b c, CokernelRel (fun x : Int => 2 * x) 0 b c → g b = g c := by
    intro b c r
    induction r with
    | refl b => rfl
    | image a => simp [g]
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have : _root_.Finite Int :=
    @_root_.Finite.of_injective _ _ hf
      (fun n : Int => (Quot.mk _ (2 * n + 1) : cCokernel (fun x : Int => 2 * x) 0))
      (fun m n e => by
        have e' : g (2 * m + 1) = g (2 * n + 1) := _root_.congrArg (Quot.lift g hg) e
        simp only [g] at e'
        rw [if_neg (by omega), if_neg (by omega)] at e'
        omega)
  exact not_finite Int

/-! ## C-isomorphisms of abelian groups -/

/-- A C-isomorphism in the sense of Serre: a homomorphism of abelian groups whose kernel
and cokernel lie in the class.

`SerreClass` is a class of types, closed under every subtype and every quotient, such as the finite
types of `finiteSerreClass`.  Serre's classes are closed only under subgroups and quotient groups,
and some of them, such as the finite 2-groups, are no `SerreClass`. -/
structure CIsomorphismOfGroups (C : SerreClass) {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) : Prop where
  /-- The kernel lies in C. -/
  ker_in_C : C.mem f.ker
  /-- The cokernel lies in C. -/
  coker_in_C : C.mem (B ⧸ f.range)

/-- For a homomorphism the condition on pointed types implies the one on groups: the
kernels are the same, and the quotient group is a quotient of the set-level cokernel. -/
theorem CIsomorphismOfPointedTypes.cIsomorphismOfGroups {C : SerreClass} {A B : Type u}
    [AddCommGroup A] [AddCommGroup B] {f : A →+ B} (h : CIsomorphismOfPointedTypes C f 0) :
    CIsomorphismOfGroups C f where
  ker_in_C := h.ker_in_C
  coker_in_C := by
    have hq : ∀ b c, CokernelRel f 0 b c →
        (QuotientAddGroup.mk b : B ⧸ f.range) = QuotientAddGroup.mk c := by
      intro b c r
      induction r with
      | refl b => rfl
      | image a => exact (QuotientAddGroup.eq_zero_iff _).2 ⟨a, rfl⟩
      | symm _ ih => exact ih.symm
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    let g : cCokernel f 0 → B ⧸ f.range := Quot.lift QuotientAddGroup.mk hq
    exact C.closed_equiv
      (Setoid.quotientKerEquivOfSurjective g (by rintro ⟨b⟩; exact ⟨Quot.mk _ b, rfl⟩))
      (C.closed_quot _ h.coker_in_C)

/-- Any homomorphism is a C-isomorphism for the trivial Serre class. -/
theorem cIsomorphismOfGroups_trivial {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) :
    CIsomorphismOfGroups SerreClass.trivial f :=
  (cIsomorphismOfPointedTypes_trivial f 0).cIsomorphismOfGroups

/-- A bijective homomorphism is a C-isomorphism for every class C. -/
theorem cIsomorphismOfGroups_of_bijective (C : SerreClass) {A B : Type u} [AddCommGroup A]
    [AddCommGroup B] {f : A →+ B} (h : Function.Bijective f) : CIsomorphismOfGroups C f :=
  (cIsomorphismOfPointedTypes_of_bijective C h 0).cIsomorphismOfGroups

/-- The zero map on the integers is not an isomorphism modulo finite groups: its kernel is
infinite. -/
theorem not_cIsomorphismOfGroups_finite :
    ¬ CIsomorphismOfGroups finiteSerreClass.{0} (0 : ℤ →+ ℤ) := by
  intro h
  have hf : _root_.Finite (0 : ℤ →+ ℤ).ker := h.ker_in_C
  have : _root_.Finite ℤ :=
    @_root_.Finite.of_injective _ _ hf (fun x : ℤ => (⟨x, rfl⟩ : (0 : ℤ →+ ℤ).ker))
      (fun _ _ e => _root_.congrArg Subtype.val e)
  exact not_finite ℤ

/-- The constant map 0 on the integers, as a map of pointed types, is not an isomorphism modulo
finite types: its kernel is infinite. -/
theorem not_cIsomorphismOfPointedTypes_finite :
    ¬ CIsomorphismOfPointedTypes finiteSerreClass.{0} (fun _ : Int => (0 : Int)) 0 := fun h =>
  not_cIsomorphismOfGroups_finite
    (CIsomorphismOfPointedTypes.cIsomorphismOfGroups (f := (0 : ℤ →+ ℤ)) h)

/-- Multiplication by 2 on the integers is an isomorphism modulo finite groups: its kernel
is trivial and its cokernel has the two classes of 0 and 1. -/
theorem double_cIsomorphismOfGroups_finite :
    CIsomorphismOfGroups finiteSerreClass.{0} (AddMonoidHom.mulLeft (2 : ℤ)) where
  ker_in_C := by
    have hs : Subsingleton (AddMonoidHom.mulLeft (2 : ℤ)).ker := by
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext ?_⟩
      have hx' : 2 * x = 0 := hx
      have hy' : 2 * y = 0 := hy
      show x = y
      omega
    exact (inferInstance : _root_.Finite (AddMonoidHom.mulLeft (2 : ℤ)).ker)
  coker_in_C := by
    refine _root_.Finite.of_surjective
      (fun b : Bool => (QuotientAddGroup.mk (if b then 1 else 0) :
        ℤ ⧸ (AddMonoidHom.mulLeft (2 : ℤ)).range)) ?_
    rintro ⟨n⟩
    rcases Int.emod_two_eq_zero_or_one n with hn | hn
    · refine ⟨false, QuotientAddGroup.eq.2 ⟨n / 2, ?_⟩⟩
      show 2 * (n / 2) = -0 + n
      omega
    · refine ⟨true, QuotientAddGroup.eq.2 ⟨n / 2, ?_⟩⟩
      show 2 * (n / 2) = -1 + n
      omega

/-! ## Former names

`modC_hurewicz` returned the field of its input.  It was not the mod C Hurewicz theorem. -/

/-- The field `ModCHurewiczData.cIsom`, with the argument names it had. -/
@[deprecated ModCHurewiczData.cIsom (since := "2026-12-23")]
theorem modC_hurewicz {C : SerreClass} {G H : Type u} (data : ModCHurewiczData C G H) :
    CIsomorphismOfPointedTypes C data.toFun data.oneH :=
  data.cIsom

@[deprecated ModCWhiteheadData.toWhiteheadEquiv (since := "2026-12-23"), reducible]
alias modC_whitehead := ModCWhiteheadData.toWhiteheadEquiv

@[deprecated CIsomorphismOfPointedTypes (since := "2026-12-23"), reducible]
alias CIsomorphism := CIsomorphismOfPointedTypes
@[deprecated cIsomorphismOfPointedTypes_trivial (since := "2026-12-23")]
alias cIsomorphism_trivial := cIsomorphismOfPointedTypes_trivial
@[deprecated cIsomorphismOfPointedTypes_of_bijective (since := "2026-12-23")]
alias cIsomorphism_of_bijective := cIsomorphismOfPointedTypes_of_bijective
@[deprecated not_cIsomorphismOfPointedTypes_finite (since := "2026-12-23")]
alias not_cIsomorphism_finite := not_cIsomorphismOfPointedTypes_finite
@[deprecated double_not_cIsomorphismOfPointedTypes_finite (since := "2026-12-23")]
alias double_not_cIsomorphism_finite := double_not_cIsomorphismOfPointedTypes_finite

end SerreModC
end Homotopy
end Path
end ComputationalPaths
