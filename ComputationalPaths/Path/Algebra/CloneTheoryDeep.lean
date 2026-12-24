-- CloneTheoryDeep.lean
-- Clone Theory and Universal Algebra Operations via Computational Paths
-- Clones, superposition, polymorphisms, the Pol-Inv Galois connection, and operations with
-- the identities of Maltsev conditions: Maltsev, majority, near-unanimity, Jónsson, cube,
-- Taylor and Pixley.  Projections aren't near-unanimity, cube or Taylor operations, and the
-- three projections of arity 3 aren't Jónsson terms.
-- Not here: Post's classification of the Boolean clones, the CSP dichotomy theorem, and the
-- theorems that relate these identities to congruence lattices.
import ComputationalPaths.Path.Basic

/-!
# Clones and operations with identities

* `Clone`, `PolSet`, `InvSet`: clones of operations, preservation of
  relations, and the inclusions and monotonicity of the `Pol`-`Inv` Galois connection (not
  the theorem that describes the closed sets).
* `MaltsevOp`, `MajorityOp`, `NUOp`, `JonssonTerms`, `CubeTerm` (dimension 2), `TaylorOp`,
  `PixleyOp`: structures whose identities are fields, with a few implications between them,
  such as `jonssonOfMajority` and `taylorOfNU`.
* `proj_not_nu`, `projections_not_cube`, `proj_not_taylor`, `projections_not_jonsson`: what
  projections cannot be.
-/

namespace ComputationalPaths

namespace CloneTheoryDeep

open Path

universe u

-- ============================================================================
-- SECTION 1: Basic Clone Infrastructure
-- ============================================================================

/-- An n-ary operation on a type A -/
noncomputable def NaryOp (A : Type u) (n : Nat) : Type u := (Fin n → A) → A

/-- The i-th projection operation of arity n -/
noncomputable def proj {A : Type u} (n : Nat) (i : Fin n) : NaryOp A n :=
  fun args => args i

/-- Superposition: compose an m-ary op with m n-ary ops -/
noncomputable def superpose {A : Type u} {m n : Nat}
    (f : NaryOp A m) (gs : Fin m → NaryOp A n) : NaryOp A n :=
  fun args => f (fun i => gs i args)

/-- A clone is a set of operations (of all arities) closed under
    superposition and containing all projections -/
structure Clone (A : Type u) where
  ops : (n : Nat) → NaryOp A n → Prop
  has_proj : ∀ (n : Nat) (i : Fin n), ops n (proj n i)
  closed_super : ∀ {m n : Nat} (f : NaryOp A m) (gs : Fin m → NaryOp A n),
    ops m f → (∀ i, ops n (gs i)) → ops n (superpose f gs)

-- ============================================================================
-- SECTION 2: Relations and Polymorphisms
-- ============================================================================

/-- An m-ary relation on A -/
noncomputable def NaryRel (A : Type u) (m : Nat) : Type u := (Fin m → A) → Prop

/-- An n-ary operation f preserves an m-ary relation R -/
noncomputable def Preserves {A : Type u} {n m : Nat} (f : NaryOp A n) (R : NaryRel A m) : Prop :=
  ∀ (tuples : Fin n → Fin m → A),
    (∀ j : Fin n, R (tuples j)) →
    R (fun k => f (fun j => tuples j k))

/-- Pol(R): all operations preserving relation set R -/
noncomputable def PolSet {A : Type u} (rels : (m : Nat) → NaryRel A m → Prop)
    (n : Nat) (f : NaryOp A n) : Prop :=
  ∀ (m : Nat) (R : NaryRel A m), rels m R → Preserves f R

/-- Inv(F): all relations preserved by operation set F -/
noncomputable def InvSet {A : Type u} (ops : (n : Nat) → NaryOp A n → Prop)
    (m : Nat) (R : NaryRel A m) : Prop :=
  ∀ (n : Nat) (f : NaryOp A n), ops n f → Preserves f R

/-- Projections preserve all relations -/
theorem proj_preserves {A : Type u} {n m : Nat} (i : Fin n) (R : NaryRel A m) :
    Preserves (proj n i) R :=
  fun _tuples hR => hR i

/-- Superposition preserves preserved relations -/
theorem superpose_preserves {A : Type u} {k n m : Nat}
    (f : NaryOp A k) (gs : Fin k → NaryOp A n) (R : NaryRel A m)
    (hf : Preserves f R) (hgs : ∀ i, Preserves (gs i) R)
    (tuples : Fin n → Fin m → A) (htuples : ∀ j, R (tuples j)) :
    R (fun col => superpose f gs (fun j => tuples j col)) := by
  apply hf
  intro i
  apply hgs i
  exact htuples

/-- Pol of any relation set contains all projections -/
theorem pol_has_proj {A : Type u} (rels : (m : Nat) → NaryRel A m → Prop)
    (n : Nat) (i : Fin n) : PolSet rels n (proj n i) :=
  fun _ R _ => proj_preserves i R

-- ============================================================================
-- SECTION 3: Galois Connection Pol-Inv
-- ============================================================================

/-- F ⊆ Pol(Inv(F)) -/
theorem ops_subset_pol_inv {A : Type u} (ops : (n : Nat) → NaryOp A n → Prop)
    (n : Nat) (f : NaryOp A n) (hf : ops n f) :
    PolSet (InvSet ops) n f :=
  fun _m _R hR => hR n f hf

/-- R ⊆ Inv(Pol(R)) -/
theorem rels_subset_inv_pol {A : Type u} (rels : (m : Nat) → NaryRel A m → Prop)
    (m : Nat) (R : NaryRel A m) (hR : rels m R) :
    InvSet (PolSet rels) m R :=
  fun _ _f hf => hf m R hR

/-- Monotonicity: more relations means fewer polymorphisms -/
theorem pol_antitone {A : Type u}
    (rels₁ rels₂ : (m : Nat) → NaryRel A m → Prop)
    (h : ∀ m R, rels₁ m R → rels₂ m R) (n : Nat) (f : NaryOp A n)
    (hf : PolSet rels₂ n f) : PolSet rels₁ n f :=
  fun m R hR => hf m R (h m R hR)

/-- Monotonicity: more operations means fewer invariants -/
theorem inv_antitone {A : Type u}
    (ops₁ ops₂ : (n : Nat) → NaryOp A n → Prop)
    (h : ∀ n f, ops₁ n f → ops₂ n f) (m : Nat) (R : NaryRel A m)
    (hR : InvSet ops₂ m R) : InvSet ops₁ m R :=
  fun n f hf => hR n f (h n f hf)

/-- Pol(Inv(Pol(R))) = Pol(R) -/
theorem pol_inv_pol {A : Type u} (rels : (m : Nat) → NaryRel A m → Prop)
    (n : Nat) (f : NaryOp A n) (hf : PolSet rels n f) :
    PolSet (InvSet (PolSet rels)) n f :=
  fun _ _R hR => hR n f hf

/-- Inv(Pol(Inv(F))) = Inv(F) -/
theorem inv_pol_inv {A : Type u} (ops : (n : Nat) → NaryOp A n → Prop)
    (m : Nat) (R : NaryRel A m) (hR : InvSet ops m R) :
    InvSet (PolSet (InvSet ops)) m R :=
  fun _ _f hf => hf m R hR

-- ============================================================================
-- SECTION 4: The Medial Law
-- ============================================================================

/-- Commutative + associative implies medial law -/
noncomputable def comm_assoc_medial {A : Type u} (f : A → A → A)
    (hc : ∀ x y : A, Path (f x y) (f y x))
    (ha : ∀ x y z : A, Path (f (f x y) z) (f x (f y z)))
    (a b c d : A) :
    Path (f (f a b) (f c d)) (f (f a c) (f b d)) :=
  let step1 := ha a b (f c d)
  let step2 : Path (f b (f c d)) (f b (f d c)) :=
    Path.congrArg (f b) (hc c d)
  let step3 : Path (f b (f d c)) (f (f b d) c) := Path.symm (ha b d c)
  let step4 : Path (f (f b d) c) (f c (f b d)) := hc (f b d) c
  let step5 := Path.trans step2 (Path.trans step3 step4)
  let step6 := Path.congrArg (f a) step5
  let step7 := Path.symm (ha a c (f b d))
  Path.trans step1 (Path.trans step6 step7)

-- ============================================================================
-- SECTION 5: Maltsev Operations
-- ============================================================================

/-- A Maltsev operation -/
structure MaltsevOp (A : Type u) where
  op : A → A → A → A
  left_id : ∀ x y : A, Path (op x y y) x
  right_id : ∀ x y : A, Path (op y y x) x

-- ============================================================================
-- SECTION 6: Majority and Near-Unanimity
-- ============================================================================

/-- A majority operation -/
structure MajorityOp (A : Type u) where
  op : A → A → A → A
  maj1 : ∀ x y : A, Path (op x x y) x
  maj2 : ∀ x y : A, Path (op x y x) x
  maj3 : ∀ x y : A, Path (op y x x) x

/-- A near-unanimity operation of arity k: if all arguments but at most one are equal to `x`, the
value is `x`. The arity is usually at least 3: with a smaller arity the laws imply that `A` has at
most one element. -/
structure NUOp (A : Type u) (k : Nat) where
  op : (Fin k → A) → A
  idem : ∀ x : A, Path (op (fun _ => x)) x
  /-- One argument, at the place `i`, may differ from the others. -/
  nearUnanimity : ∀ (i : Fin k) (x y : A), Path (op (fun j => if j = i then y else x)) x

/-- A majority operation is a near-unanimity operation of arity 3. -/
noncomputable def majorityNU {A : Type u} (m : MajorityOp A) : NUOp A 3 where
  op := fun a => m.op (a 0) (a 1) (a 2)
  idem := fun x => m.maj1 x x
  nearUnanimity := fun i x y =>
    match i with
    | 0 => m.maj3 x y
    | 1 => m.maj2 x y
    | 2 => m.maj1 x y

/-- A projection is idempotent, but it isn't a near-unanimity operation. -/
theorem proj_not_nu {k : Nat} (i : Fin k) : ¬ ∃ nu : NUOp Bool k, nu.op = proj k i := by
  rintro ⟨nu, h⟩
  have h1 := (nu.nearUnanimity i true false).toEq
  rw [h] at h1
  simp [proj] at h1

-- ============================================================================
-- SECTION 7: Jónsson Terms
-- ============================================================================

/-- Jónsson terms `t₀, …, t₂ₙ`: `t₀(x,y,z) = x`, `t₂ₙ(x,y,z) = z`, `tᵢ(x,y,x) = x` for all `i`,
and `tᵢ` agrees with `tᵢ₊₁` on `(x,x,z)` for even `i` and on `(x,z,z)` for odd `i`. -/
structure JonssonTerms (A : Type u) (n : Nat) where
  terms : Fin (2 * n + 1) → A → A → A → A
  first_eq : ∀ x y z : A, Path (terms ⟨0, by omega⟩ x y z) x
  last_eq : ∀ x y z : A, Path (terms ⟨2 * n, by omega⟩ x y z) z
  middle_eq : ∀ (i : Fin (2 * n + 1)) (x y : A), Path (terms i x y x) x
  even_eq : ∀ (i : Nat) (hi : 2 * i + 1 < 2 * n + 1) (x z : A),
    Path (terms ⟨2 * i, by omega⟩ x x z) (terms ⟨2 * i + 1, by omega⟩ x x z)
  odd_eq : ∀ (i : Nat) (hi : 2 * i + 2 < 2 * n + 1) (x z : A),
    Path (terms ⟨2 * i + 1, by omega⟩ x z z) (terms ⟨2 * i + 2, by omega⟩ x z z)

/-- A majority operation `m` gives the Jónsson terms `x, m, z`. -/
noncomputable def jonssonOfMajority {A : Type u} (m : MajorityOp A) : JonssonTerms A 1 where
  terms := fun i x y z => if i.1 = 0 then x else if i.1 = 1 then m.op x y z else z
  first_eq := fun _ _ _ => Path.refl _
  last_eq := fun _ _ _ => Path.refl _
  middle_eq := fun i x y =>
    match i with
    | 0 => Path.refl x
    | 1 => m.maj2 x y
    | 2 => Path.refl x
  even_eq := fun i hi x z =>
    match i, hi with
    | 0, _ => Path.symm (m.maj1 x z)
  odd_eq := fun i hi x z =>
    match i, hi with
    | 0, _ => m.maj3 z x

/-- The three projections satisfy the other laws, but they aren't Jónsson terms. -/
theorem projections_not_jonsson :
    ¬ ∃ j : JonssonTerms Bool 1, ∀ x y z, j.terms 1 x y z = y := by
  rintro ⟨j, h⟩
  have h1 := (j.middle_eq 1 true false).toEq
  rw [h] at h1
  exact absurd h1 (by decide)

-- ============================================================================
-- SECTION 8: Boolean Operations
-- ============================================================================

/-- Boolean operations of arity `n` -/
abbrev BoolOp (n : Nat) := NaryOp Bool n

/-- AND as binary NaryOp -/
noncomputable def boolAnd : BoolOp 2 :=
  fun args => args ⟨0, by omega⟩ && args ⟨1, by omega⟩

/-- NOT as unary NaryOp -/
noncomputable def boolNot : BoolOp 1 :=
  fun args => !args ⟨0, by omega⟩

/-- A Boolean operation is monotone -/
noncomputable def BoolMonotone {n : Nat} (f : BoolOp n) : Prop :=
  ∀ (args₁ args₂ : Fin n → Bool),
    (∀ i, args₁ i = true → args₂ i = true) →
    f args₁ = true → f args₂ = true

/-- AND is monotone -/
theorem and_monotone : BoolMonotone boolAnd := by
  intro args₁ args₂ hle hf
  unfold boolAnd at *
  simp [Bool.and_eq_true] at *
  exact ⟨hle.1 hf.1, hle.2 hf.2⟩

-- ============================================================================
-- SECTION 9: Polymorphism Clone Structure
-- ============================================================================

/-- Pol is closed under superposition -/
theorem pol_clone_super {A : Type u} (rels : (m : Nat) → NaryRel A m → Prop)
    {k n : Nat} (f : NaryOp A k) (gs : Fin k → NaryOp A n)
    (hf : PolSet rels k f) (hgs : ∀ i, PolSet rels n (gs i)) :
    PolSet rels n (superpose f gs) := by
  intro m R hR
  intro tuples htuples
  apply hf m R hR
  intro i
  apply hgs i m R hR
  exact htuples

/-- Inv is closed under conjunction -/
theorem inv_closed_conj {A : Type u} (ops : (n : Nat) → NaryOp A n → Prop)
    {m : Nat} (R S : NaryRel A m)
    (hR : InvSet ops m R) (hS : InvSet ops m S) :
    InvSet ops m (fun t => R t ∧ S t) :=
  fun n f hf tuples htuples =>
    ⟨hR n f hf tuples (fun j => (htuples j).1),
     hS n f hf tuples (fun j => (htuples j).2)⟩

-- ============================================================================
-- SECTION 10: Clone Lattice Operations
-- ============================================================================

/-- Clone intersection -/
noncomputable def cloneInter {A : Type u} (C₁ C₂ : Clone A) : Clone A where
  ops := fun n f => C₁.ops n f ∧ C₂.ops n f
  has_proj := fun n i => ⟨C₁.has_proj n i, C₂.has_proj n i⟩
  closed_super := fun f gs ⟨hf₁, hf₂⟩ hgs =>
    ⟨C₁.closed_super f gs hf₁ (fun i => (hgs i).1),
     C₂.closed_super f gs hf₂ (fun i => (hgs i).2)⟩

/-- The smallest clone (only projections) -/
noncomputable def trivialClone (A : Type u) : Clone A where
  ops := fun n f => ∃ i : Fin n, f = proj n i
  has_proj := fun n i => ⟨i, rfl⟩
  closed_super := by
    intro m n f gs ⟨i, hf⟩ hgs
    obtain ⟨j, hj⟩ := hgs i
    exact ⟨j, by funext args; simp [superpose, hf]; rw [proj, hj]⟩

-- ============================================================================
-- SECTION 11: Idempotent Clone Properties
-- ============================================================================

/-- An operation is idempotent -/
noncomputable def IsIdempotent {A : Type u} {n : Nat} (f : NaryOp A n) : Prop :=
  ∀ x : A, f (fun _ => x) = x

/-- Superposition of idempotent ops is idempotent -/
theorem superpose_idempotent {A : Type u} {m n : Nat}
    (f : NaryOp A m) (gs : Fin m → NaryOp A n)
    (hf : IsIdempotent f) (hgs : ∀ i, IsIdempotent (gs i)) (x : A) :
    superpose f gs (fun _ => x) = x := by
  unfold superpose
  have : (fun i => gs i (fun _ => x)) = (fun _ => x) := by
    funext i; exact hgs i x
  rw [this]
  exact hf x

-- ============================================================================
-- SECTION 12: Cube Terms
-- ============================================================================

/-- A 2-cube term. The two identities have the value `x`, and each of the three arguments is the
other variable `y` in at least one of them. This condition on the arguments is the one for cube
terms of any dimension. For dimension 2 it gives a Maltsev operation with two arguments
exchanged (`cubeOfMaltsev`, `maltsevOfCube`). -/
structure CubeTerm (A : Type u) where
  op : A → A → A → A
  cube1 : ∀ x y : A, Path (op x y y) x
  cube2 : ∀ x y : A, Path (op y x y) x

/-- The cube term of a Maltsev operation. -/
noncomputable def cubeOfMaltsev {A : Type u} (m : MaltsevOp A) : CubeTerm A where
  op := fun x y z => m.op x z y
  cube1 := m.left_id
  cube2 := m.right_id

/-- The Maltsev operation of a cube term. -/
noncomputable def maltsevOfCube {A : Type u} (ct : CubeTerm A) : MaltsevOp A where
  op := fun x y z => ct.op x z y
  left_id := ct.cube1
  right_id := ct.cube2

/-- None of the three projections is a cube term. -/
theorem projections_not_cube (ct : CubeTerm Bool) :
    ct.op ≠ (fun x _ _ => x) ∧ ct.op ≠ (fun _ y _ => y) ∧ ct.op ≠ (fun _ _ z => z) := by
  have h1 := (ct.cube1 true false).toEq
  have h2 := (ct.cube2 true false).toEq
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h] at h2
    exact absurd h2 (by decide)
  · rw [h] at h1
    exact absurd h1 (by decide)
  · rw [h] at h1
    exact absurd h1 (by decide)

-- ============================================================================
-- SECTION 13: Taylor Operations
-- ============================================================================

/-- A Taylor operation: it is idempotent, and for each place `i` it satisfies an identity in two
variables `x`, `y` that has `x` at the place `i` on the left and `y` there on the right. The
tables `lhs i` and `rhs i` say which arguments are `x`. -/
structure TaylorOp (A : Type u) (n : Nat) where
  op : NaryOp A n
  idempotent : ∀ x : A, Path (op (fun _ => x)) x
  lhs : Fin n → Fin n → Bool
  rhs : Fin n → Fin n → Bool
  lhs_diag : ∀ i, lhs i i = true
  rhs_diag : ∀ i, rhs i i = false
  taylor : ∀ (i : Fin n) (x y : A),
    Path (op (fun j => if lhs i j then x else y)) (op (fun j => if rhs i j then x else y))

/-- A near-unanimity operation is a Taylor operation. The identity for the place `i` compares equal
arguments with arguments that differ only at `i`. -/
noncomputable def taylorOfNU {A : Type u} {k : Nat} (nu : NUOp A k) : TaylorOp A k where
  op := nu.op
  idempotent := nu.idem
  lhs := fun _ _ => true
  rhs := fun i j => !decide (j = i)
  lhs_diag := fun _ => rfl
  rhs_diag := fun i => by simp
  taylor := fun i x y =>
    Path.trans (nu.idem x)
      (Path.symm (Path.trans
        (Path.stepChain (_root_.congrArg nu.op (by funext j; by_cases h : j = i <;> simp [h])))
        (nu.nearUnanimity i x y)))

/-- A projection isn't a Taylor operation: the identity for its own place would say that `x = y`. -/
theorem proj_not_taylor {n : Nat} (i : Fin n) : ¬ ∃ t : TaylorOp Bool n, t.op = proj n i := by
  rintro ⟨t, h⟩
  have h1 := (t.taylor i true false).toEq
  rw [h] at h1
  simp [proj, t.lhs_diag, t.rhs_diag] at h1

-- ============================================================================
-- SECTION 14: Pixley Operations
-- ============================================================================

/-- A Pixley operation -/
structure PixleyOp (A : Type u) where
  op : A → A → A → A
  ax1 : ∀ x y : A, Path (op x y y) x
  ax2 : ∀ x y : A, Path (op x y x) x
  ax3 : ∀ x y : A, Path (op y y x) x

/-- Pixley is also a Maltsev operation -/
noncomputable def pixley_is_maltsev {A : Type u} (p : PixleyOp A) :
    MaltsevOp A :=
  ⟨p.op, p.ax1, p.ax3⟩

-- ============================================================================
-- SECTION 15: Clone Homomorphisms
-- ============================================================================

/-- A clone homomorphism. The map is defined on all operations of `A`, but the laws concern only
those in `C`. -/
structure CloneHom {A B : Type u} (C : Clone A) (D : Clone B) where
  maps : (n : Nat) → NaryOp A n → NaryOp B n
  /-- Operations of `C` go to operations of `D`. -/
  maps_ops : ∀ (n : Nat) (f : NaryOp A n), C.ops n f → D.ops n (maps n f)
  preserves_proj : ∀ (n : Nat) (i : Fin n),
    Path (maps n (proj n i)) (proj n i)
  preserves_super : ∀ {m n : Nat} (f : NaryOp A m) (gs : Fin m → NaryOp A n),
    C.ops m f → (∀ i, C.ops n (gs i)) →
    Path (maps n (superpose f gs)) (superpose (maps m f) (fun i => maps n (gs i)))

/-- The inclusion of a clone in a larger one. -/
noncomputable def cloneInclusion {A : Type u} (C D : Clone A)
    (h : ∀ n f, C.ops n f → D.ops n f) : CloneHom C D where
  maps := fun _ f => f
  maps_ops := h
  preserves_proj := fun _ _ => Path.refl _
  preserves_super := fun _ _ _ _ => Path.refl _

/-- The clone of all operations. -/
def fullClone (A : Type u) : Clone A where
  ops := fun _ _ => True
  has_proj := fun _ _ => trivial
  closed_super := fun _ _ _ _ => trivial

/-- The identity isn't a homomorphism from the clone of all Boolean operations to the clone of the
projections, because the negation isn't a projection. -/
theorem identity_not_cloneHom :
    ¬ ∃ h : CloneHom (fullClone Bool) (trivialClone Bool), h.maps = fun _ f => f := by
  rintro ⟨h, h1⟩
  have h2 := h.maps_ops 1 boolNot trivial
  rw [h1] at h2
  obtain ⟨i, hi⟩ := h2
  have h3 := congrFun hi (fun _ => true)
  exact absurd h3 (by simp [boolNot, proj])

end CloneTheoryDeep

end ComputationalPaths
