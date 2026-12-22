import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths

/-! # A rewriting system for quantum groups

Nine small term languages, one for each kind of object that occurs with quantum
groups: parameters, elements of `U_q(g)`, R-matrices, ribbon data, quantum
dimensions, crystals, canonical bases, link invariants and categorical data.
`QGStep` lists rewrite rules for each of them.

The rules are assumed, not proved from a definition of quantum groups.  `yangBaxter`
is naturality of the flip, not the three-strand equation, and `klEquivalence` is a
rule between two labels.  `efCommute` holds for `i ≠ j`; for `i = j` the commutator is
`(K - K⁻¹) / (q - q⁻¹)`, which the terms can't express.

`QGPath.quantum_iff`, `QGPath.jones_iff` and `QGPath.highest_iff` show that the rules
keep different quantum dimensions, link invariants and highest weights apart. -/

-- ═══════════════════════════════════════════════════════════════
-- SECTION 1: Core Domain Types
-- ═══════════════════════════════════════════════════════════════

inductive QParam : Type where
  | generic : QParam
  | rootOfUnity : Nat → QParam
  | classical : QParam

inductive UqGen : Type where
  | E : Nat → UqGen
  | F : Nat → UqGen
  | K : Nat → UqGen
  | Kinv : Nat → UqGen

inductive QAlgElem : Type where
  | one : QAlgElem
  | gen : UqGen → QAlgElem
  | mul : QAlgElem → QAlgElem → QAlgElem
  | add : QAlgElem → QAlgElem → QAlgElem
  | qScalar : QAlgElem
  | zero : QAlgElem

inductive RMatrix : Type where
  | identity : RMatrix
  | universal : RMatrix
  | quasitriangular : RMatrix → RMatrix
  | inverse : RMatrix → RMatrix
  | tensorFlip : RMatrix → RMatrix

inductive RibbonData : Type where
  | twist : RibbonData
  | braiding : RibbonData
  | duality : RibbonData
  | compose : RibbonData → RibbonData → RibbonData
  | tensor : RibbonData → RibbonData → RibbonData

inductive QDim : Type where
  | classical : Nat → QDim
  | quantum : Nat → QDim
  | product : QDim → QDim → QDim
  | ratio : QDim → QDim → QDim

inductive CrystalBase : Type where
  | highest : Nat → CrystalBase
  | lowering : Nat → CrystalBase → CrystalBase
  | tensor : CrystalBase → CrystalBase → CrystalBase
  | connected : CrystalBase

inductive CanonBase : Type where
  | standard : Nat → CanonBase
  | dual : CanonBase → CanonBase
  | barInvariant : CanonBase → CanonBase
  | positive : CanonBase → CanonBase

inductive RTInvariant : Type where
  | trivial : RTInvariant
  | jones : Nat → RTInvariant
  | homfly : RTInvariant
  | colored : Nat → RTInvariant → RTInvariant
  | cabled : Nat → RTInvariant → RTInvariant

inductive CatData : Type where
  | module : CatData
  | functor : CatData → CatData → CatData
  | natural : CatData → CatData → CatData
  | decategorify : CatData → CatData
  | grothendieck : CatData → CatData

-- ═══════════════════════════════════════════════════════════════
-- SECTION 2: Quantum Group Steps
-- ═══════════════════════════════════════════════════════════════

/-- The kinds of terms. -/
inductive QGSort : Type where
  | param | alg | rmatrix | ribbon | dim | crystal | canon | rt | cat

/-- The terms of each kind. -/
@[reducible] def QGSort.El : QGSort → Type
  | .param => QParam
  | .alg => QAlgElem
  | .rmatrix => RMatrix
  | .ribbon => RibbonData
  | .dim => QDim
  | .crystal => CrystalBase
  | .canon => CanonBase
  | .rt => RTInvariant
  | .cat => CatData

/-- Terms with one hole.  A step may be applied inside any term, so congruence is
stated for these contexts.  Arbitrary functions between the kinds would relate every
two terms. -/
inductive QGCtx : QGSort → Type where
  | hole {s : QGSort} : QGCtx s
  | mul₁ : QGCtx .alg → QAlgElem → QGCtx .alg
  | mul₂ : QAlgElem → QGCtx .alg → QGCtx .alg
  | add₁ : QGCtx .alg → QAlgElem → QGCtx .alg
  | add₂ : QAlgElem → QGCtx .alg → QGCtx .alg
  | quasitriangular : QGCtx .rmatrix → QGCtx .rmatrix
  | inverse : QGCtx .rmatrix → QGCtx .rmatrix
  | tensorFlip : QGCtx .rmatrix → QGCtx .rmatrix
  | compose₁ : QGCtx .ribbon → RibbonData → QGCtx .ribbon
  | compose₂ : RibbonData → QGCtx .ribbon → QGCtx .ribbon
  | ribbonTensor₁ : QGCtx .ribbon → RibbonData → QGCtx .ribbon
  | ribbonTensor₂ : RibbonData → QGCtx .ribbon → QGCtx .ribbon
  | product₁ : QGCtx .dim → QDim → QGCtx .dim
  | product₂ : QDim → QGCtx .dim → QGCtx .dim
  | ratio₁ : QGCtx .dim → QDim → QGCtx .dim
  | ratio₂ : QDim → QGCtx .dim → QGCtx .dim
  | lowering : Nat → QGCtx .crystal → QGCtx .crystal
  | crystalTensor₁ : QGCtx .crystal → CrystalBase → QGCtx .crystal
  | crystalTensor₂ : CrystalBase → QGCtx .crystal → QGCtx .crystal
  | dual : QGCtx .canon → QGCtx .canon
  | barInvariant : QGCtx .canon → QGCtx .canon
  | positive : QGCtx .canon → QGCtx .canon
  | colored : Nat → QGCtx .rt → QGCtx .rt
  | cabled : Nat → QGCtx .rt → QGCtx .rt
  | functor₁ : QGCtx .cat → CatData → QGCtx .cat
  | functor₂ : CatData → QGCtx .cat → QGCtx .cat
  | natural₁ : QGCtx .cat → CatData → QGCtx .cat
  | natural₂ : CatData → QGCtx .cat → QGCtx .cat
  | decategorify : QGCtx .cat → QGCtx .cat
  | grothendieck : QGCtx .cat → QGCtx .cat

/-- Put a term into the hole. -/
def QGCtx.fill : {s : QGSort} → QGCtx s → s.El → s.El
  | _, .hole, e => e
  | _, .mul₁ C y, e => QAlgElem.mul (C.fill e) y
  | _, .mul₂ x C, e => QAlgElem.mul x (C.fill e)
  | _, .add₁ C y, e => QAlgElem.add (C.fill e) y
  | _, .add₂ x C, e => QAlgElem.add x (C.fill e)
  | _, .quasitriangular C, e => RMatrix.quasitriangular (C.fill e)
  | _, .inverse C, e => RMatrix.inverse (C.fill e)
  | _, .tensorFlip C, e => RMatrix.tensorFlip (C.fill e)
  | _, .compose₁ C y, e => RibbonData.compose (C.fill e) y
  | _, .compose₂ x C, e => RibbonData.compose x (C.fill e)
  | _, .ribbonTensor₁ C y, e => RibbonData.tensor (C.fill e) y
  | _, .ribbonTensor₂ x C, e => RibbonData.tensor x (C.fill e)
  | _, .product₁ C y, e => QDim.product (C.fill e) y
  | _, .product₂ x C, e => QDim.product x (C.fill e)
  | _, .ratio₁ C y, e => QDim.ratio (C.fill e) y
  | _, .ratio₂ x C, e => QDim.ratio x (C.fill e)
  | _, .lowering i C, e => CrystalBase.lowering i (C.fill e)
  | _, .crystalTensor₁ C y, e => CrystalBase.tensor (C.fill e) y
  | _, .crystalTensor₂ x C, e => CrystalBase.tensor x (C.fill e)
  | _, .dual C, e => CanonBase.dual (C.fill e)
  | _, .barInvariant C, e => CanonBase.barInvariant (C.fill e)
  | _, .positive C, e => CanonBase.positive (C.fill e)
  | _, .colored n C, e => RTInvariant.colored n (C.fill e)
  | _, .cabled n C, e => RTInvariant.cabled n (C.fill e)
  | _, .functor₁ C y, e => CatData.functor (C.fill e) y
  | _, .functor₂ x C, e => CatData.functor x (C.fill e)
  | _, .natural₁ C y, e => CatData.natural (C.fill e) y
  | _, .natural₂ x C, e => CatData.natural x (C.fill e)
  | _, .decategorify C, e => CatData.decategorify (C.fill e)
  | _, .grothendieck C, e => CatData.grothendieck (C.fill e)

inductive QGStep : (s : QGSort) → s.El → s.El → Type where
  | refl : {s : QGSort} → (a : s.El) → QGStep s a a
  | symm : {s : QGSort} → {a b : s.El} → QGStep s a b → QGStep s b a
  | trans : {s : QGSort} → {a b c : s.El} →
      QGStep s a b → QGStep s b c → QGStep s a c
  | congrArg : {s : QGSort} → {a₁ a₂ : s.El} →
      (C : QGCtx s) → QGStep s a₁ a₂ → QGStep s (C.fill a₁) (C.fill a₂)
  -- U_q(g) relations
  | kkInv : QGStep .alg
      (QAlgElem.mul (QAlgElem.gen (UqGen.K i)) (QAlgElem.gen (UqGen.Kinv i)))
      QAlgElem.one
  | kInvK : QGStep .alg
      (QAlgElem.mul (QAlgElem.gen (UqGen.Kinv i)) (QAlgElem.gen (UqGen.K i)))
      QAlgElem.one
  | efCommute : i ≠ j → QGStep .alg
      (QAlgElem.mul (QAlgElem.gen (UqGen.E i)) (QAlgElem.gen (UqGen.F j)))
      (QAlgElem.mul (QAlgElem.gen (UqGen.F j)) (QAlgElem.gen (UqGen.E i)))
  | unitLeft : QGStep .alg (QAlgElem.mul QAlgElem.one a) a
  | unitRight : QGStep .alg (QAlgElem.mul a QAlgElem.one) a
  | zeroLeft : QGStep .alg (QAlgElem.mul QAlgElem.zero a) QAlgElem.zero
  | addComm : QGStep .alg (QAlgElem.add a b) (QAlgElem.add b a)
  | classicalLimit : QGStep .param QParam.generic QParam.classical
  -- R-matrix / Yang-Baxter
  | rMatrixInv : QGStep .rmatrix (RMatrix.quasitriangular (RMatrix.inverse r))
      (RMatrix.inverse (RMatrix.quasitriangular r))
  | yangBaxter : QGStep .rmatrix
      (RMatrix.tensorFlip (RMatrix.quasitriangular r))
      (RMatrix.quasitriangular (RMatrix.tensorFlip r))
  | rIdentity : QGStep .rmatrix (RMatrix.quasitriangular RMatrix.identity) RMatrix.identity
  | rInvCancel : QGStep .rmatrix
      (RMatrix.quasitriangular (RMatrix.inverse (RMatrix.quasitriangular r)))
      (RMatrix.inverse r)
  -- Ribbon category
  | ribbonTwistSquare : QGStep .ribbon
      (RibbonData.compose RibbonData.twist RibbonData.twist)
      (RibbonData.compose RibbonData.braiding RibbonData.braiding)
  | ribbonBraidDual : QGStep .ribbon
      (RibbonData.compose RibbonData.braiding RibbonData.duality)
      (RibbonData.compose RibbonData.duality RibbonData.braiding)
  | ribbonNaturality : QGStep .ribbon
      (RibbonData.compose (RibbonData.tensor a b) RibbonData.braiding)
      (RibbonData.compose RibbonData.braiding (RibbonData.tensor b a))
  -- Quantum dimension
  | qdimClassicalLimit : QGStep .dim (QDim.quantum n) (QDim.classical n)
  | qdimProduct : QGStep .dim (QDim.product (QDim.quantum n) (QDim.quantum m))
      (QDim.quantum (n * m))
  | qdimTensor : QGStep .dim (QDim.product a b) (QDim.product b a)
  -- Crystal bases
  | crystalTensorAssoc : QGStep .crystal
      (CrystalBase.tensor (CrystalBase.tensor a b) c)
      (CrystalBase.tensor a (CrystalBase.tensor b c))
  | crystalHighestWeight : QGStep .crystal
      (CrystalBase.lowering i (CrystalBase.highest n))
      (CrystalBase.highest (n - 1))
  | crystalConnected : QGStep .crystal
      (CrystalBase.tensor (CrystalBase.highest n) CrystalBase.connected)
      (CrystalBase.highest n)
  -- Canonical bases
  | canonBarInvolution : QGStep .canon
      (CanonBase.barInvariant (CanonBase.barInvariant b)) b
  | canonDualDual : QGStep .canon (CanonBase.dual (CanonBase.dual b)) b
  | canonPositivity : QGStep .canon
      (CanonBase.positive (CanonBase.standard n)) (CanonBase.standard n)
  -- RT invariants
  | rtTrivial : QGStep .rt (RTInvariant.colored 1 inv) inv
  | rtJonesSkein : QGStep .rt (RTInvariant.jones n) (RTInvariant.colored n RTInvariant.homfly)
  | rtCabling : QGStep .rt (RTInvariant.cabled 1 inv) inv
  | rtCableCompose : QGStep .rt
      (RTInvariant.cabled n (RTInvariant.cabled m inv))
      (RTInvariant.cabled (n * m) inv)
  -- Categorification / KL equivalence
  | catDecatId : QGStep .cat (CatData.decategorify (CatData.grothendieck c)) c
  | catFunctorCompose : QGStep .cat
      (CatData.functor a (CatData.functor b c))
      (CatData.functor (CatData.functor a b) c)
  | klEquivalence : QGStep .cat
      (CatData.grothendieck CatData.module)
      (CatData.decategorify CatData.module)

-- ═══════════════════════════════════════════════════════════════
-- SECTION 3: Path Type
-- ═══════════════════════════════════════════════════════════════

inductive QGPath : (s : QGSort) → s.El → s.El → Type where
  | nil : {s : QGSort} → (a : s.El) → QGPath s a a
  | cons : {s : QGSort} → {a b c : s.El} →
      QGStep s a b → QGPath s b c → QGPath s a c

namespace QGPath

noncomputable def trans {s : QGSort} {a b c : s.El} (p : QGPath s a b) (q : QGPath s b c) :
    QGPath s a c :=
  match p with
  | .nil _ => q
  | .cons s rest => .cons s (rest.trans q)

noncomputable def symm {s : QGSort} {a b : s.El} (p : QGPath s a b) : QGPath s b a :=
  match p with
  | .nil _ => .nil _
  | .cons s rest => rest.symm.trans (.cons (.symm s) (.nil _))

noncomputable def congrArg {s : QGSort} {a b : s.El} (C : QGCtx s) (p : QGPath s a b) :
    QGPath s (C.fill a) (C.fill b) :=
  match p with
  | .nil _ => .nil _
  | .cons s rest => .cons (.congrArg C s) (congrArg C rest)

noncomputable def length {s : QGSort} {a b : s.El} (p : QGPath s a b) : Nat :=
  match p with
  | .nil _ => 0
  | .cons _ rest => 1 + rest.length

/-- Concatenation adds the lengths of quantum-group rewrite paths. -/
theorem length_trans {s : QGSort} {a b c : s.El}
    (p : QGPath s a b) (q : QGPath s b c) :
    (p.trans q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [QGPath.trans, QGPath.length]
  | cons _ rest ih =>
      simp [QGPath.trans, QGPath.length, ih, Nat.add_assoc]

-- ═══════════════════════════════════════════════════════════════
-- An interpretation in the integers
-- ═══════════════════════════════════════════════════════════════

end QGPath

/-- The value of a parameter: the classical limit identifies `generic` with
`classical`. -/
def QParam.val : QParam → Int
  | .generic | .classical => 0
  | .rootOfUnity n => n + 1

/-- The value of an algebra element, with `K = 1`. -/
def QAlgElem.val : QAlgElem → Int
  | .zero => 0
  | .one | .gen (.K _) | .gen (.Kinv _) => 1
  | .gen (.E i) => i + 2
  | .gen (.F i) => i + 3
  | .qScalar => 2
  | .mul x y => x.val * y.val
  | .add x y => x.val + y.val

/-- The value of an R-matrix: the inverse changes the sign. -/
def RMatrix.val : RMatrix → Int
  | .identity => 0
  | .universal => 1
  | .inverse x => -x.val
  | .quasitriangular x | .tensorFlip x => x.val

/-- The number of twists and braidings. -/
def RibbonData.val : RibbonData → Int
  | .twist | .braiding => 1
  | .duality => 0
  | .compose x y | .tensor x y => x.val + y.val

/-- The classical dimension. -/
def QDim.val : QDim → Int
  | .classical n | .quantum n => n
  | .product x y => x.val * y.val
  | .ratio x y => x.val / y.val

/-- The weight of a crystal element. -/
def CrystalBase.weight : CrystalBase → Nat
  | .highest n => n
  | .lowering _ x => x.weight - 1
  | .tensor x y => x.weight + y.weight
  | .connected => 0

/-- The label of a canonical basis element. -/
def CanonBase.val : CanonBase → Int
  | .standard n => n
  | .dual x | .barInvariant x | .positive x => x.val

/-- The product of the colours and the numbers of cables. -/
def RTInvariant.val : RTInvariant → Int
  | .trivial => 0
  | .homfly => 1
  | .jones n => n
  | .colored n x | .cabled n x => n * x.val

/-- The number of modules in categorical data. -/
def CatData.val : CatData → Int
  | .module => 1
  | .functor x y | .natural x y => x.val + y.val
  | .decategorify x | .grothendieck x => x.val

/-- The value of a term of any kind. -/
def QGSort.val : (s : QGSort) → s.El → Int
  | .param, x => QParam.val x
  | .alg, x => QAlgElem.val x
  | .rmatrix, x => RMatrix.val x
  | .ribbon, x => RibbonData.val x
  | .dim, x => QDim.val x
  | .crystal, x => CrystalBase.weight x
  | .canon, x => CanonBase.val x
  | .rt, x => RTInvariant.val x
  | .cat, x => CatData.val x

/-- Equal values stay equal inside a context. -/
theorem QGCtx.val_fill {s : QGSort} (C : QGCtx s) {a b : s.El} (h : s.val a = s.val b) :
    s.val (C.fill a) = s.val (C.fill b) := by
  induction C with
  | hole => exact h
  | _ =>
    rename_i ih
    have ih := ih h
    simp_all [QGCtx.fill, QGSort.val, QAlgElem.val, RMatrix.val, RibbonData.val, QDim.val,
      CrystalBase.weight, CanonBase.val, RTInvariant.val, CatData.val]
    try omega

set_option linter.unusedSimpArgs false in
/-- Every step keeps the value. -/
theorem QGStep.val_eq {s : QGSort} {a b : s.El} (t : QGStep s a b) : s.val a = s.val b := by
  induction t with
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congrArg C _ ih => exact C.val_fill ih
  | _ =>
    simp [QGSort.val, QParam.val, QAlgElem.val, RMatrix.val, RibbonData.val, QDim.val,
      CrystalBase.weight, CanonBase.val, RTInvariant.val, CatData.val, Int.mul_comm,
      Int.add_comm, Int.mul_assoc, Int.add_assoc, Nat.add_assoc]

namespace QGPath

/-- Every path keeps the value. -/
theorem val_eq {s : QGSort} {a b : s.El} (p : QGPath s a b) : s.val a = s.val b := by
  induction p with
  | nil _ => rfl
  | cons t _ ih => exact t.val_eq.trans ih

/-- The computational path between the values of two connected terms. -/
noncomputable def valPath {s : QGSort} {a b : s.El} (p : QGPath s a b) :
    Path (s.val a) (s.val b) :=
  Path.stepChain p.val_eq

/-- Different quantum dimensions are not connected. -/
theorem quantum_iff (m n : Nat) :
    Nonempty (QGPath .dim (QDim.quantum m) (QDim.quantum n)) ↔ m = n := by
  constructor
  · rintro ⟨p⟩
    have h := p.val_eq
    simp only [QGSort.val, QDim.val] at h
    omega
  · rintro rfl
    exact ⟨.nil _⟩

/-- Jones invariants with different labels are not connected. -/
theorem jones_iff (m n : Nat) :
    Nonempty (QGPath .rt (RTInvariant.jones m) (RTInvariant.jones n)) ↔ m = n := by
  constructor
  · rintro ⟨p⟩
    have h := p.val_eq
    simp only [QGSort.val, RTInvariant.val] at h
    omega
  · rintro rfl
    exact ⟨.nil _⟩

/-- Different highest weights are not connected. -/
theorem highest_iff (m n : Nat) :
    Nonempty (QGPath .crystal (CrystalBase.highest m) (CrystalBase.highest n)) ↔ m = n := by
  constructor
  · rintro ⟨p⟩
    have h := p.val_eq
    simp only [QGSort.val, CrystalBase.weight] at h
    omega
  · rintro rfl
    exact ⟨.nil _⟩

-- ═══════════════════════════════════════════════════════════════
-- SECTION 4: U_q(g) Algebra
-- ═══════════════════════════════════════════════════════════════

noncomputable def kk_inv_one (i : Nat) :
    QGPath .alg
      (QAlgElem.mul (QAlgElem.gen (UqGen.K i)) (QAlgElem.gen (UqGen.Kinv i)))
      QAlgElem.one :=
  .cons .kkInv (.nil _)

noncomputable def kinv_k_one (i : Nat) :
    QGPath .alg
      (QAlgElem.mul (QAlgElem.gen (UqGen.Kinv i)) (QAlgElem.gen (UqGen.K i)))
      QAlgElem.one :=
  .cons .kInvK (.nil _)

noncomputable def k_both_inv (i : Nat) :
    QGPath .alg
      (QAlgElem.mul (QAlgElem.gen (UqGen.K i)) (QAlgElem.gen (UqGen.Kinv i)))
      (QAlgElem.mul (QAlgElem.gen (UqGen.Kinv i)) (QAlgElem.gen (UqGen.K i))) :=
  (kk_inv_one i).trans (kinv_k_one i).symm

/-- `E i` and `F j` commute for `i ≠ j`. -/
noncomputable def ef_commute (i j : Nat) (h : i ≠ j) :
    QGPath .alg
      (QAlgElem.mul (QAlgElem.gen (UqGen.E i)) (QAlgElem.gen (UqGen.F j)))
      (QAlgElem.mul (QAlgElem.gen (UqGen.F j)) (QAlgElem.gen (UqGen.E i))) :=
  .cons (.efCommute h) (.nil _)

noncomputable def unit_laws (a : QAlgElem) :
    QGPath .alg (QAlgElem.mul QAlgElem.one a) a :=
  .cons .unitLeft (.nil _)

noncomputable def zero_absorb (a : QAlgElem) :
    QGPath .alg (QAlgElem.mul QAlgElem.zero a) QAlgElem.zero :=
  .cons .zeroLeft (.nil _)

noncomputable def qadd_comm (a b : QAlgElem) :
    QGPath .alg (QAlgElem.add a b) (QAlgElem.add b a) :=
  .cons .addComm (.nil _)

noncomputable def qadd_double_comm (a b : QAlgElem) :
    QGPath .alg (QAlgElem.add a b) (QAlgElem.add a b) :=
  (qadd_comm a b).trans (qadd_comm b a)

-- ═══════════════════════════════════════════════════════════════
-- SECTION 5: R-Matrix and Yang-Baxter
-- ═══════════════════════════════════════════════════════════════

noncomputable def r_identity : QGPath .rmatrix (RMatrix.quasitriangular RMatrix.identity) RMatrix.identity :=
  .cons .rIdentity (.nil _)

noncomputable def yang_baxter (r : RMatrix) :
    QGPath .rmatrix
      (RMatrix.tensorFlip (RMatrix.quasitriangular r))
      (RMatrix.quasitriangular (RMatrix.tensorFlip r)) :=
  .cons .yangBaxter (.nil _)

noncomputable def r_inv_quasi (r : RMatrix) :
    QGPath .rmatrix (RMatrix.quasitriangular (RMatrix.inverse r))
      (RMatrix.inverse (RMatrix.quasitriangular r)) :=
  .cons .rMatrixInv (.nil _)

noncomputable def r_inv_cancel (r : RMatrix) :
    QGPath .rmatrix
      (RMatrix.quasitriangular (RMatrix.inverse (RMatrix.quasitriangular r)))
      (RMatrix.inverse r) :=
  .cons .rInvCancel (.nil _)

noncomputable def yang_baxter_symm (r : RMatrix) :
    QGPath .rmatrix
      (RMatrix.quasitriangular (RMatrix.tensorFlip r))
      (RMatrix.tensorFlip (RMatrix.quasitriangular r)) :=
  (yang_baxter r).symm

noncomputable def r_matrix_functorial (C : QGCtx .rmatrix) (r : RMatrix) :
    QGPath .rmatrix
      (C.fill (RMatrix.quasitriangular (RMatrix.inverse r)))
      (C.fill (RMatrix.inverse (RMatrix.quasitriangular r))) :=
  (r_inv_quasi r).congrArg C

-- ═══════════════════════════════════════════════════════════════
-- SECTION 6: Ribbon Category
-- ═══════════════════════════════════════════════════════════════

noncomputable def ribbon_twist_sq :
    QGPath .ribbon
      (RibbonData.compose RibbonData.twist RibbonData.twist)
      (RibbonData.compose RibbonData.braiding RibbonData.braiding) :=
  .cons .ribbonTwistSquare (.nil _)

noncomputable def ribbon_braid_dual :
    QGPath .ribbon
      (RibbonData.compose RibbonData.braiding RibbonData.duality)
      (RibbonData.compose RibbonData.duality RibbonData.braiding) :=
  .cons .ribbonBraidDual (.nil _)

noncomputable def ribbon_naturality (a b : RibbonData) :
    QGPath .ribbon
      (RibbonData.compose (RibbonData.tensor a b) RibbonData.braiding)
      (RibbonData.compose RibbonData.braiding (RibbonData.tensor b a)) :=
  .cons .ribbonNaturality (.nil _)

noncomputable def ribbon_twist_braid_symm :
    QGPath .ribbon
      (RibbonData.compose RibbonData.braiding RibbonData.braiding)
      (RibbonData.compose RibbonData.twist RibbonData.twist) :=
  ribbon_twist_sq.symm

-- ═══════════════════════════════════════════════════════════════
-- SECTION 7: Quantum Dimension
-- ═══════════════════════════════════════════════════════════════

noncomputable def qdim_classical (n : Nat) :
    QGPath .dim (QDim.quantum n) (QDim.classical n) :=
  .cons .qdimClassicalLimit (.nil _)

noncomputable def qdim_product (n m : Nat) :
    QGPath .dim (QDim.product (QDim.quantum n) (QDim.quantum m))
      (QDim.quantum (n * m)) :=
  .cons .qdimProduct (.nil _)

noncomputable def qdim_comm (a b : QDim) :
    QGPath .dim (QDim.product a b) (QDim.product b a) :=
  .cons .qdimTensor (.nil _)

noncomputable def qdim_product_classical (n m : Nat) :
    QGPath .dim (QDim.product (QDim.quantum n) (QDim.quantum m)) (QDim.classical (n * m)) :=
  (qdim_product n m).trans (qdim_classical (n * m))

/-- Passing from a product of quantum dimensions to its classical limit has
exactly the two displayed quantum-group steps. -/
noncomputable def qdim_product_classical_trace (n m : Nat) :
    Path (qdim_product_classical n m).length 2 :=
  Path.trans
    (Path.stepChain
      (length_trans (qdim_product n m) (qdim_classical (n * m))))
    (Path.stepChain
      (show (qdim_product n m).length +
          (qdim_classical (n * m)).length = 2 by rfl))

/-- The quantum-dimension length trace is coherently invertible. -/
noncomputable def qdim_product_classical_coherence (n m : Nat) :
    Path.RwEq
      (Path.trans (qdim_product_classical_trace n m)
        (Path.symm (qdim_product_classical_trace n m)))
      (Path.refl (qdim_product_classical n m).length) :=
  Path.rweq_cmpA_inv_right (qdim_product_classical_trace n m)

noncomputable def qdim_double_comm (a b : QDim) :
    QGPath .dim (QDim.product a b) (QDim.product a b) :=
  (qdim_comm a b).trans (qdim_comm b a)

-- ═══════════════════════════════════════════════════════════════
-- SECTION 8: Crystal Bases
-- ═══════════════════════════════════════════════════════════════

noncomputable def crystal_assoc (a b c : CrystalBase) :
    QGPath .crystal
      (CrystalBase.tensor (CrystalBase.tensor a b) c)
      (CrystalBase.tensor a (CrystalBase.tensor b c)) :=
  .cons .crystalTensorAssoc (.nil _)

noncomputable def crystal_lower (i n : Nat) :
    QGPath .crystal
      (CrystalBase.lowering i (CrystalBase.highest n))
      (CrystalBase.highest (n - 1)) :=
  .cons .crystalHighestWeight (.nil _)

noncomputable def crystal_connected (n : Nat) :
    QGPath .crystal
      (CrystalBase.tensor (CrystalBase.highest n) CrystalBase.connected)
      (CrystalBase.highest n) :=
  .cons .crystalConnected (.nil _)

noncomputable def crystal_lower_symm (i n : Nat) :
    QGPath .crystal (CrystalBase.highest (n - 1))
      (CrystalBase.lowering i (CrystalBase.highest n)) :=
  (crystal_lower i n).symm

noncomputable def crystal_functorial (C : QGCtx .crystal) (a b c : CrystalBase) :
    QGPath .crystal
      (C.fill (CrystalBase.tensor (CrystalBase.tensor a b) c))
      (C.fill (CrystalBase.tensor a (CrystalBase.tensor b c))) :=
  (crystal_assoc a b c).congrArg C

-- ═══════════════════════════════════════════════════════════════
-- SECTION 9: Canonical Bases
-- ═══════════════════════════════════════════════════════════════

noncomputable def canon_bar_involution (b : CanonBase) :
    QGPath .canon (CanonBase.barInvariant (CanonBase.barInvariant b)) b :=
  .cons .canonBarInvolution (.nil _)

noncomputable def canon_dual_involution (b : CanonBase) :
    QGPath .canon (CanonBase.dual (CanonBase.dual b)) b :=
  .cons .canonDualDual (.nil _)

noncomputable def canon_positivity (n : Nat) :
    QGPath .canon (CanonBase.positive (CanonBase.standard n)) (CanonBase.standard n) :=
  .cons .canonPositivity (.nil _)

noncomputable def canon_bar_dual (b : CanonBase) :
    QGPath .canon (CanonBase.barInvariant (CanonBase.barInvariant b))
      (CanonBase.dual (CanonBase.dual b)) :=
  (canon_bar_involution b).trans (canon_dual_involution b).symm

noncomputable def canon_bar_roundtrip (b : CanonBase) :
    QGPath .canon b (CanonBase.barInvariant (CanonBase.barInvariant b)) :=
  (canon_bar_involution b).symm

-- ═══════════════════════════════════════════════════════════════
-- SECTION 10: Reshetikhin-Turaev Invariants
-- ═══════════════════════════════════════════════════════════════

noncomputable def rt_colored_one (inv : RTInvariant) :
    QGPath .rt (RTInvariant.colored 1 inv) inv :=
  .cons .rtTrivial (.nil _)

noncomputable def rt_jones_homfly (n : Nat) :
    QGPath .rt (RTInvariant.jones n) (RTInvariant.colored n RTInvariant.homfly) :=
  .cons .rtJonesSkein (.nil _)

noncomputable def rt_cable_one (inv : RTInvariant) :
    QGPath .rt (RTInvariant.cabled 1 inv) inv :=
  .cons .rtCabling (.nil _)

noncomputable def rt_cable_compose (n m : Nat) (inv : RTInvariant) :
    QGPath .rt (RTInvariant.cabled n (RTInvariant.cabled m inv))
      (RTInvariant.cabled (n * m) inv) :=
  .cons .rtCableCompose (.nil _)

noncomputable def rt_colored_cable (_n : Nat) (inv : RTInvariant) :
    QGPath .rt (RTInvariant.colored 1 (RTInvariant.cabled 1 inv)) inv :=
  (rt_colored_one (RTInvariant.cabled 1 inv)).trans (rt_cable_one inv)

noncomputable def rt_jones_full (n : Nat) :
    QGPath .rt (RTInvariant.jones n) (RTInvariant.colored n RTInvariant.homfly) :=
  rt_jones_homfly n

noncomputable def rt_functorial (C : QGCtx .rt) (inv : RTInvariant) :
    QGPath .rt (C.fill (RTInvariant.colored 1 inv)) (C.fill inv) :=
  (rt_colored_one inv).congrArg C

-- ═══════════════════════════════════════════════════════════════
-- SECTION 11: Categorification / KL Equivalence
-- ═══════════════════════════════════════════════════════════════

noncomputable def cat_decat (c : CatData) :
    QGPath .cat (CatData.decategorify (CatData.grothendieck c)) c :=
  .cons .catDecatId (.nil _)

noncomputable def cat_functor_assoc (a b c : CatData) :
    QGPath .cat
      (CatData.functor a (CatData.functor b c))
      (CatData.functor (CatData.functor a b) c) :=
  .cons .catFunctorCompose (.nil _)

noncomputable def kl_equivalence :
    QGPath .cat
      (CatData.grothendieck CatData.module)
      (CatData.decategorify CatData.module) :=
  .cons .klEquivalence (.nil _)

noncomputable def cat_decat_roundtrip (c : CatData) :
    QGPath .cat c (CatData.decategorify (CatData.grothendieck c)) :=
  (cat_decat c).symm

noncomputable def cat_functorial (C : QGCtx .cat) (c : CatData) :
    QGPath .cat
      (C.fill (CatData.decategorify (CatData.grothendieck c))) (C.fill c) :=
  (cat_decat c).congrArg C

noncomputable def kl_with_functor (C : QGCtx .cat) :
    QGPath .cat
      (C.fill (CatData.grothendieck CatData.module))
      (C.fill (CatData.decategorify CatData.module)) :=
  kl_equivalence.congrArg C

-- ═══════════════════════════════════════════════════════════════
-- SECTION 12: Classical Limit
-- ═══════════════════════════════════════════════════════════════

noncomputable def classical_limit : QGPath .param QParam.generic QParam.classical :=
  .cons .classicalLimit (.nil _)

end QGPath

end ComputationalPaths
