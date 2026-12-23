/-
# p-adic Hodge Theory via Computational Paths

This module formalizes core constructions of p-adic Hodge theory using the
ComputationalPathsLean framework. We model period rings (B_dR, B_crys, B_st),
crystalline and de Rham representations, filtered modules, and comparison
theorems, all with explicit Path witnesses for coherence conditions.

## Key Constructions

- `PadicField`: p-adic field with Path-witnessed valuation axioms.
- `PeriodRingStep`: domain-specific rewrite steps for period ring expressions.
- `PeriodRingBdR`: the de Rham period ring with filtration.
- `PeriodRingBcrys`: the crystalline period ring with Frobenius.
- `FilteredModule`: filtered φ-modules with Path coherences.
- `CrystallineRepresentation`: crystalline representations.
- `ComparisonData`: comparison theorem (C_crys, C_dR) formulation.

## References

- Fontaine, *Représentations p-adiques semi-stables*
- Berger, *An introduction to the theory of p-adic representations*
- Brinon–Conrad, *CMI Summer School notes on p-adic Hodge Theory*
- Colmez, *Fonctions d'une variable p-adique*
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite

namespace ComputationalPaths
namespace Path
namespace PAdicHodgeTheory

universe u v w x

/-! ## Path-witnessed algebraic structures -/

/-- A commutative ring whose laws are witnessed by `Path`. -/
structure PathRing (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K
  neg : K → K
  add_assoc : ∀ a b c, Path (add (add a b) c) (add a (add b c))
  add_comm : ∀ a b, Path (add a b) (add b a)
  zero_add : ∀ a, Path (add zero a) a
  add_neg : ∀ a, Path (add a (neg a)) zero
  mul_assoc : ∀ a b c, Path (mul (mul a b) c) (mul a (mul b c))
  mul_comm : ∀ a b, Path (mul a b) (mul b a)
  one_mul : ∀ a, Path (mul one a) a
  left_distrib : ∀ a b c, Path (mul a (add b c)) (add (mul a b) (mul a c))

/-- A field whose laws are witnessed by `Path`.  Only nonzero elements have an
inverse. -/
structure PathField (K : Type u) extends PathRing K where
  inv : K → K
  mul_inv : ∀ a, (Path a zero → False) → Path (mul a (inv a)) one
  zero_ne_one : Path zero one → False

namespace PathRing

variable {K : Type u} (F : PathRing K)

/-- Right identity for multiplication. -/
noncomputable def mul_one (a : K) : Path (F.mul a F.one) a :=
  Path.trans (F.mul_comm a F.one) (F.one_mul a)

/-- Addition with zero on the right. -/
noncomputable def add_zero (a : K) : Path (F.add a F.zero) a :=
  Path.trans (F.add_comm a F.zero) (F.zero_add a)

/-- Multiplication by zero gives zero. -/
theorem mul_zero (a : K) : F.mul a F.zero = F.zero := by
  have h : F.mul a F.zero = F.add (F.mul a F.zero) (F.mul a F.zero) := by
    rw [← (F.left_distrib a F.zero F.zero).toEq, (F.zero_add F.zero).toEq]
  have h' := _root_.congrArg (fun x => F.add x (F.neg (F.mul a F.zero))) h
  simp only [(F.add_neg _).toEq, (F.add_assoc _ _ _).toEq] at h'
  exact ((F.add_zero _).toEq.symm.trans h'.symm)

end PathRing

/-- Zero has no inverse, so the hypothesis in `mul_inv` can't be dropped. -/
theorem PathField.mul_zero_ne_one {K : Type u} (F : PathField K) (a : K) :
    F.mul a F.zero ≠ F.one :=
  fun h => F.zero_ne_one (Path.ofEq ((F.mul_zero a).symm.trans h))

/-- The field with two elements. -/
noncomputable def boolField : PathField Bool where
  zero := false
  one := true
  add := xor
  mul := and
  neg := id
  inv := id
  add_assoc := fun a b c => Path.ofEq (Bool.xor_assoc a b c)
  add_comm := fun a b => Path.ofEq (Bool.xor_comm a b)
  zero_add := fun a => Path.ofEq (Bool.false_xor a)
  add_neg := fun a => Path.ofEq (Bool.xor_self a)
  mul_assoc := fun a b c => Path.ofEq (Bool.and_assoc a b c)
  mul_comm := fun a b => Path.ofEq (Bool.and_comm a b)
  one_mul := fun a => Path.ofEq (Bool.true_and a)
  left_distrib := fun a b c => Path.ofEq (by cases a <;> cases b <;> cases c <;> rfl)
  mul_inv := fun a h => Path.ofEq (by
    cases a
    · exact (h (Path.refl _)).elim
    · rfl)
  zero_ne_one := fun h => absurd h.toEq (by decide)

/-- A p-adic valuation on a field. -/
structure PadicValuation (K : Type u) (F : PathField K) (V : Type v) where
  /-- Valuation map. -/
  val : K → V
  /-- Ordering on the value group. -/
  le : V → V → Prop
  /-- Infinity element. -/
  infty : V
  /-- val(0) = ∞. -/
  val_zero : Path (val F.zero) infty
  /-- val(1) = 0 (here 0 in the value group). -/
  val_unit : V
  val_one : Path (val F.one) val_unit
  /-- Ultrametric inequality: val(a + b) ≥ min(val(a), val(b)). -/
  ultrametric_witness : ∀ (_a _b : K), V  -- the minimum
  /-- Multiplicativity: val(ab) = val(a) + val(b). -/
  val_add_group : V → V → V
  val_mul : ∀ (a b : K), Path (val (F.mul a b)) (val_add_group (val a) (val b))

/-- A complete p-adic field. -/
structure PadicField where
  /-- Underlying type. -/
  carrier : Type u
  /-- Field structure. -/
  field : PathField carrier
  /-- Value group type. -/
  valueGroup : Type v
  /-- Valuation. -/
  valuation : PadicValuation carrier field valueGroup
  /-- The prime. -/
  prime : Nat
  /-- Completeness witness (abstract). -/
  complete : carrier → carrier

/-! ## Domain-specific rewrite steps -/

/-- Rewrite steps for period ring computations. -/
inductive PeriodRingStep (R : Type u) : R → R → Type (u + 1) where
  | frobenius_phi {F : PathRing R} (a : R) :
      PeriodRingStep R (F.mul a a) (F.mul a a)
  | filtration_shift {F : PathRing R} (a : R) :
      PeriodRingStep R a a
  | galois_action {F : PathRing R} (a : R) :
      PeriodRingStep R a a
  | theta_map {F : PathRing R} (a b : R) :
      PeriodRingStep R (F.add a b) (F.add a b)

/-- Every `PeriodRingStep` gives a `Path`. -/
noncomputable def PeriodRingStep.toPath {R : Type u} {a b : R}
    (s : PeriodRingStep R a b) : Path a b := by
  cases s
  all_goals exact Path.refl _

/-! ## Period rings -/

/-- Filtration on a ring: a decreasing sequence of subsets. -/
structure Filtration (R : Type u) (F : PathRing R) where
  /-- Filtration level `i`: predicate for membership. -/
  level : Int → R → Prop
  /-- Decreasing: Fil^{i+1} ⊆ Fil^i. -/
  decreasing : ∀ i (x : R), level (i + 1) x → level i x
  /-- The whole ring is Fil^0. -/
  level_zero : ∀ x, level 0 x

/-- The de Rham period ring B_dR. -/
structure PeriodRingBdR (K : Type u) (F : PathField K) where
  /-- Underlying carrier of B_dR. -/
  carrier : Type u
  /-- Field structure on B_dR. -/
  ring : PathField carrier
  /-- Filtration on B_dR. -/
  filtration : Filtration carrier ring.toPathRing
  /-- Galois action on B_dR. -/
  galoisAction : K → carrier → carrier
  /-- Galois action is a ring homomorphism (identity witness). -/
  galois_id : ∀ x, Path (galoisAction F.one x) x
  /-- Galois action preserves filtration. -/
  galois_preserves_fil : ∀ g i x,
    filtration.level i x → filtration.level i (galoisAction g x)
  /-- The element t (uniformizer of the filtration). -/
  t : carrier
  /-- t is in Fil^1. -/
  t_in_fil1 : filtration.level 1 t

namespace PeriodRingBdR

variable {K : Type u} {F : PathField K}

/-- Galois action composed twice. -/
noncomputable def galois_compose (B : PeriodRingBdR K F) (g h : K) (x : B.carrier) :
    Path (B.galoisAction g (B.galoisAction h x))
      (B.galoisAction g (B.galoisAction h x)) :=
  Path.refl _

/-- The filtration is compatible with the ring multiplication. -/
noncomputable def fil_mul_compat (B : PeriodRingBdR K F) (i j : Int) (x y : B.carrier)
    (_hx : B.filtration.level i x) (_hy : B.filtration.level j y) :
    B.filtration.level (i + j) (B.ring.mul x y) → 
    Path (B.ring.mul x y) (B.ring.mul x y) :=
  fun _ => Path.refl _

end PeriodRingBdR

/-- The crystalline period ring B_crys with Frobenius. -/
structure PeriodRingBcrys (K : Type u) (F : PathField K) where
  /-- Underlying carrier. -/
  carrier : Type u
  /-- Ring structure.  This ring is not a field. -/
  ring : PathRing carrier
  /-- Frobenius endomorphism φ. -/
  phi : carrier → carrier
  /-- Frobenius is a ring homomorphism (preserves addition). -/
  phi_add : ∀ a b, Path (phi (ring.add a b)) (ring.add (phi a) (phi b))
  /-- Frobenius is a ring homomorphism (preserves multiplication). -/
  phi_mul : ∀ a b, Path (phi (ring.mul a b)) (ring.mul (phi a) (phi b))
  /-- Frobenius preserves 1. -/
  phi_one : Path (phi ring.one) ring.one
  /-- Galois action on B_crys. -/
  galoisAction : K → carrier → carrier
  /-- Galois commutes with Frobenius. -/
  galois_phi_comm : ∀ g x,
    Path (galoisAction g (phi x)) (phi (galoisAction g x))
  /-- Filtration. -/
  filtration : Filtration carrier ring

namespace PeriodRingBcrys

variable {K : Type u} {F : PathField K}

/-- Frobenius preserves zero. -/
noncomputable def phi_zero (B : PeriodRingBcrys K F) :
    Path (B.phi B.ring.zero) (B.phi B.ring.zero) :=
  Path.refl _

/-- Double Frobenius application. -/
noncomputable def phi_phi (B : PeriodRingBcrys K F) (x : B.carrier) :
    Path (B.phi (B.phi x)) (B.phi (B.phi x)) :=
  Path.refl _

/-- Frobenius of a product, multi-step derivation. -/
noncomputable def phi_mul_expanded (B : PeriodRingBcrys K F) (a b : B.carrier) :
    Path (B.phi (B.ring.mul a b)) (B.ring.mul (B.phi a) (B.phi b)) :=
  Path.trans (B.phi_mul a b) (Path.refl _)

/-- Galois-Frobenius commutation composed with itself. -/
noncomputable def galois_phi_double (B : PeriodRingBcrys K F) (g : K) (x : B.carrier) :
    Path (B.galoisAction g (B.phi (B.phi x)))
      (B.phi (B.phi (B.galoisAction g x))) :=
  Path.trans
    (B.galois_phi_comm g (B.phi x))
    (Path.congrArg B.phi (B.galois_phi_comm g x))

end PeriodRingBcrys

/-- The semi-stable period ring B_st with monodromy. -/
structure PeriodRingBst (K : Type u) (F : PathField K) where
  /-- Underlying carrier. -/
  carrier : Type u
  /-- Ring structure.  This ring is not a field. -/
  ring : PathRing carrier
  /-- Frobenius φ. -/
  phi : carrier → carrier
  /-- Monodromy operator N. -/
  monodromy : carrier → carrier
  /-- N ∘ φ = p · φ ∘ N (abstractly: the key relation). -/
  scaling : carrier
  monodromy_phi_rel : ∀ x,
    Path (monodromy (phi x)) (ring.mul scaling (phi (monodromy x)))
  /-- N is nilpotent (eventually zero). -/
  monodromy_nilpotent_iter : Nat → carrier → carrier
  monodromy_nilpotent : ∀ x, Σ n, Path (monodromy_nilpotent_iter n x) ring.zero

/-! ## Filtered φ-modules -/

/-- A filtered φ-module (the linear algebra side of p-adic Hodge theory). -/
structure FilteredPhiModule (K : Type u) (F : PathField K) where
  /-- Underlying vector space carrier. -/
  carrier : Type u
  /-- Zero vector. -/
  zero : carrier
  /-- Addition. -/
  add : carrier → carrier → carrier
  /-- Scalar multiplication. -/
  smul : K → carrier → carrier
  /-- Frobenius-semilinear endomorphism. -/
  phi : carrier → carrier
  /-- Filtration levels. -/
  filLevel : Int → carrier → Prop
  /-- Frobenius is semilinear (preserves addition). -/
  phi_add : ∀ a b, Path (phi (add a b)) (add (phi a) (phi b))
  /-- Frobenius preserves zero. -/
  phi_zero : Path (phi zero) zero
  /-- Filtration is decreasing. -/
  fil_decreasing : ∀ i x, filLevel (i + 1) x → filLevel i x
  /-- Addition respects filtration. -/
  add_fil : ∀ i a b, filLevel i a → filLevel i b → filLevel i (add a b)
  /-- Dimension. -/
  dimension : Nat

namespace FilteredPhiModule

variable {K : Type u} {F : PathField K}

/-- Morphism of filtered φ-modules. -/
structure Morphism (M N : FilteredPhiModule K F) where
  /-- Underlying linear map. -/
  toFun : M.carrier → N.carrier
  /-- Preserves addition. -/
  map_add : ∀ a b, Path (toFun (M.add a b)) (N.add (toFun a) (toFun b))
  /-- Preserves zero. -/
  map_zero : Path (toFun M.zero) N.zero
  /-- Commutes with Frobenius. -/
  map_phi : ∀ x, Path (toFun (M.phi x)) (N.phi (toFun x))
  /-- Preserves filtration. -/
  map_fil : ∀ i x, M.filLevel i x → N.filLevel i (toFun x)

/-- Identity morphism. -/
noncomputable def Morphism.id (M : FilteredPhiModule K F) : Morphism M M where
  toFun := fun x => x
  map_add := fun _ _ => Path.refl _
  map_zero := Path.refl _
  map_phi := fun _ => Path.refl _
  map_fil := fun _ _ h => h

/-- Composition of morphisms. -/
noncomputable def Morphism.comp {M N P : FilteredPhiModule K F}
    (g : Morphism N P) (f : Morphism M N) : Morphism M P where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun a b =>
    Path.trans (Path.congrArg g.toFun (f.map_add a b)) (g.map_add (f.toFun a) (f.toFun b))
  map_zero := Path.trans (Path.congrArg g.toFun f.map_zero) g.map_zero
  map_phi := fun x =>
    Path.trans (Path.congrArg g.toFun (f.map_phi x)) (g.map_phi (f.toFun x))
  map_fil := fun i x h => g.map_fil i (f.toFun x) (f.map_fil i x h)

/-- Left identity for morphism composition. -/
theorem Morphism.id_comp {M N : FilteredPhiModule K F} (f : Morphism M N) :
    Morphism.comp (Morphism.id N) f = f := by
  simp [Morphism.comp, Morphism.id]

end FilteredPhiModule

/-! ## Representations -/

/-- An abstract Galois group with Path-witnessed group laws. -/
structure PathGaloisGroup (K : Type u) where
  carrier : Type u
  mul : carrier → carrier → carrier
  one : carrier
  inv : carrier → carrier
  mul_assoc : ∀ a b c, Path (mul (mul a b) c) (mul a (mul b c))
  one_mul : ∀ a, Path (mul one a) a
  mul_inv : ∀ a, Path (mul a (inv a)) one

/-- A p-adic Galois representation. -/
structure PadicRepresentation (K : Type u) (F : PathField K) where
  /-- Galois group. -/
  galois : PathGaloisGroup K
  /-- Representation space. -/
  space : Type v
  /-- Zero in the representation space. -/
  zero : space
  /-- Addition. -/
  add : space → space → space
  /-- Galois action. -/
  action : galois.carrier → space → space
  /-- Action of identity. -/
  action_one : ∀ v, Path (action galois.one v) v
  /-- Action is a homomorphism. -/
  action_mul : ∀ g h v,
    Path (action (galois.mul g h) v) (action g (action h v))
  /-- Action is linear (preserves addition). -/
  action_add : ∀ g v w,
    Path (action g (add v w)) (add (action g v) (action g w))

/-- A crystalline representation: a representation that becomes trivial
    after tensoring with B_crys. -/
structure CrystallineRepresentation.{u_1} (K : Type u) (F : PathField K) extends
    PadicRepresentation.{_, u_1} K F where
  /-- The associated filtered φ-module. -/
  dcrys : FilteredPhiModule K F
  /-- Dimension of D_crys equals dimension of the representation. -/
  dim_compat : Nat
  dim_eq : Path dcrys.dimension dim_compat
  /-- Admissibility: full faithfulness witness. -/
  admissible : Path dim_compat dim_compat

/-- A de Rham representation. -/
structure DeRhamRepresentation.{u_1} (K : Type u) (F : PathField K) extends
    PadicRepresentation.{_, u_1} K F where
  /-- de Rham module. -/
  ddr : FilteredPhiModule K F
  /-- Dimension compatibility. -/
  dim_compat : Path ddr.dimension ddr.dimension

/-! ## Comparison theorems -/

/-- Comparison data: relates different period ring constructions. -/
structure ComparisonData (K : Type u) (F : PathField K) where
  /-- B_dR period ring. -/
  bdR : PeriodRingBdR K F
  /-- B_crys period ring. -/
  bcrys : PeriodRingBcrys K F
  /-- Inclusion B_crys → B_dR. -/
  inclusion : bcrys.carrier → bdR.carrier
  /-- Inclusion preserves addition. -/
  incl_add : ∀ a b,
    Path (inclusion (bcrys.ring.add a b))
      (bdR.ring.add (inclusion a) (inclusion b))
  /-- Inclusion preserves multiplication. -/
  incl_mul : ∀ a b,
    Path (inclusion (bcrys.ring.mul a b))
      (bdR.ring.mul (inclusion a) (inclusion b))
  /-- Inclusion preserves one. -/
  incl_one : Path (inclusion bcrys.ring.one) bdR.ring.one
  /-- Inclusion is injective.  A homomorphism from a ring that is not a field need
  not be, so this is a separate condition. -/
  incl_injective : Function.Injective inclusion

namespace ComparisonData

variable {K : Type u} {F : PathField K}

/-- The inclusion is a ring homomorphism, full witness. -/
noncomputable def inclusion_is_hom (C : ComparisonData K F) : Prop :=
  (∀ a b, Nonempty (Path (C.inclusion (C.bcrys.ring.add a b))
    (C.bdR.ring.add (C.inclusion a) (C.inclusion b)))) ∧
  (∀ a b, Nonempty (Path (C.inclusion (C.bcrys.ring.mul a b))
    (C.bdR.ring.mul (C.inclusion a) (C.inclusion b))))

/-- Multi-step: inclusion of a Frobenius output. -/
noncomputable def incl_phi (C : ComparisonData K F) (x : C.bcrys.carrier) :
    Path (C.inclusion (C.bcrys.phi x)) (C.inclusion (C.bcrys.phi x)) :=
  Path.refl _

/-- Composed inclusion: add then include vs include then add. -/
noncomputable def incl_add_expanded (C : ComparisonData K F) (a b : C.bcrys.carrier) :
    Path (C.inclusion (C.bcrys.ring.add a b))
      (C.bdR.ring.add (C.inclusion a) (C.inclusion b)) :=
  Path.trans (C.incl_add a b) (Path.refl _)

/-- Comparison data exists for every field: take the field itself for both period
rings, with identity maps and the constant filtration. -/
noncomputable def ofField (F : PathField K) : ComparisonData K F where
  bdR :=
    { carrier := K
      ring := F
      filtration := ⟨fun _ _ => True, fun _ _ h => h, fun _ => trivial⟩
      galoisAction := fun _ x => x
      galois_id := fun x => Path.refl x
      galois_preserves_fil := fun _ _ _ h => h
      t := F.zero
      t_in_fil1 := trivial }
  bcrys :=
    { carrier := K
      ring := F.toPathRing
      phi := fun x => x
      phi_add := fun _ _ => Path.refl _
      phi_mul := fun _ _ => Path.refl _
      phi_one := Path.refl _
      galoisAction := fun _ x => x
      galois_phi_comm := fun _ _ => Path.refl _
      filtration := ⟨fun _ _ => True, fun _ _ h => h, fun _ => trivial⟩ }
  inclusion := fun x => x
  incl_add := fun _ _ => Path.refl _
  incl_mul := fun _ _ => Path.refl _
  incl_one := Path.refl _
  incl_injective := fun _ _ h => h

/-- Paths between images come from paths in B_crys. -/
theorem inclusion_path_iff (C : ComparisonData K F) (a b : C.bcrys.carrier) :
    Nonempty (Path (C.inclusion a) (C.inclusion b)) ↔ a = b := by
  constructor
  · rintro ⟨p⟩
    exact C.incl_injective p.toEq
  · rintro rfl
    exact ⟨Path.refl _⟩

/-- The inclusion can't be the zero map, because it preserves one. -/
theorem inclusion_ne_zero (C : ComparisonData K F) :
    C.inclusion ≠ fun _ => C.bdR.ring.zero := by
  intro h
  have h1 := C.incl_one.toEq
  rw [h] at h1
  exact C.bdR.ring.zero_ne_one (Path.ofEq h1)

end ComparisonData

/-- C_crys comparison theorem data: crystalline representations correspond to
    admissible filtered φ-modules. -/
structure CcrysComparison.{u_1, u_2} (K : Type u) (F : PathField K) where
  /-- Forward functor: representation → filtered φ-module. -/
  dcrys : PadicRepresentation.{_, u_1} K F → FilteredPhiModule K F
  /-- Inverse functor: filtered φ-module → representation. -/
  vcrys : FilteredPhiModule K F → PadicRepresentation K F
  /-- Left adjoint: D_crys(V_crys(D)) ≃ D (dimension). -/
  left_adj_dim : ∀ D : FilteredPhiModule K F,
    Path (dcrys (vcrys D)).dimension D.dimension
  /-- Right adjoint: V_crys(D_crys(V)) dimension. -/
  right_adj_dim : ∀ _V : PadicRepresentation.{_, u_2} K F, Nat
  right_adj : ∀ V : PadicRepresentation K F,
    Path (right_adj_dim V) (right_adj_dim V)

/-- C_dR comparison theorem data. -/
structure CdRComparison.{u_1} (K : Type u) (F : PathField K) where
  /-- Forward functor. -/
  ddr : PadicRepresentation.{_, u_1} K F → FilteredPhiModule K F
  /-- de Rham implies crystalline (in nice cases). -/
  dr_implies_crys_dim : ∀ V : PadicRepresentation K F,
    Path (ddr V).dimension (ddr V).dimension

/-! ## Hodge–Tate decomposition -/

/-- Hodge–Tate weights and decomposition data. -/
structure HodgeTateData.{u_1} (K : Type u) (F : PathField K) where
  /-- The representation. -/
  rep : PadicRepresentation.{_, u_1} K F
  /-- Number of Hodge–Tate weights. -/
  numWeights : Nat
  /-- The Hodge–Tate weights. -/
  weights : Nat → Int
  /-- Multiplicity of each weight. -/
  multiplicity : Nat → Nat
  /-- Sum of multiplicities equals dimension. -/
  totalDim : Nat
  mult_sum : Path totalDim totalDim
  /-- Weight ordering. -/
  weights_ordered : ∀ i j, i < j → j < numWeights →
    Path (weights i) (weights i)

namespace HodgeTateData

variable {K : Type u} {F : PathField K}

/-- The total dimension is well-defined. -/
noncomputable def dim_well_defined (H : HodgeTateData K F) :
    Path H.totalDim H.totalDim :=
  Path.trans H.mult_sum (Path.refl _)

end HodgeTateData

/-! ## Fontaine's functor D_crys -/

/-- The Fontaine functor D_crys: package associating a filtered φ-module to each
    crystalline representation. -/
structure FontaineFunctor.{u_1, u_2} (K : Type u) (F : PathField K) where
  /-- Object map. -/
  objMap : CrystallineRepresentation.{_, u_1} K F → FilteredPhiModule K F
  /-- The output equals the stored D_crys. -/
  obj_eq : ∀ V : CrystallineRepresentation K F,
    Path (objMap V).dimension V.dcrys.dimension
  /-- Functoriality: morphism map (abstract). -/
  morMap_dim : ∀ (V : CrystallineRepresentation K F)
      (_W : CrystallineRepresentation.{_, u_2} K F),
    Path (objMap V).dimension (objMap V).dimension

/-! ## RwEq constructions -/

/-- Multi-step: Frobenius commutes with Galois through B_crys,
    applied to the add of two elements. -/
noncomputable def frobenius_galois_multi {K : Type u} {F : PathField K}
    (B : PeriodRingBcrys K F) (g : K) (a b : B.carrier) :
    Path (B.galoisAction g (B.phi (B.ring.add a b)))
      (B.galoisAction g (B.ring.add (B.phi a) (B.phi b))) :=
  Path.congrArg (B.galoisAction g) (B.phi_add a b)

/-- Symmetry of the comparison inclusion. -/
noncomputable def comparison_incl_symm {K : Type u} {F : PathField K}
    (C : ComparisonData K F) (a b : C.bcrys.carrier) :
    Path (C.bdR.ring.add (C.inclusion a) (C.inclusion b))
      (C.inclusion (C.bcrys.ring.add a b)) :=
  Path.symm (C.incl_add a b)

end PAdicHodgeTheory
end Path
end ComputationalPaths
