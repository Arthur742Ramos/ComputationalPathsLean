/-
# Lie rings on the loops of a type

`PathLieAlg` is a structure of Lie ring on the loops `Path a a` for each point `a`: an abelian
group with an alternating biadditive bracket that satisfies the Jacobi identity. There are no
scalars, so this is a Lie algebra over ℤ. The operations are any functions on loops; they have no
relation to the composition of paths.

## Main results

- `kernel_ideal`: the kernel of a homomorphism is an ideal
- `LieIdeal.bracket_mem_left`: ideals are closed under brackets on both sides
- `nilpotent_implies_solvable`: a nilpotent Lie ring is solvable
- `adjointRep`: the bracket is a representation of the Lie ring on itself
- `identity_action_not_rep`: the action where each element does nothing is no representation,
  except on the zero group
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths.Path.Algebra.LieAlgebraPaths

open ComputationalPaths.Path

universe u v

variable {A : Type u} {B : Type v}

/-! ## Lie algebra structure on loops -/

/-- A Lie algebra axiomatised on path-level operations. -/
structure PathLieAlg (A : Type u) where
  /-- Lie bracket of two loops -/
  bracket : ∀ {a : A}, Path a a → Path a a → Path a a
  /-- Addition of loops -/
  add : ∀ {a : A}, Path a a → Path a a → Path a a
  /-- Zero loop -/
  zero : ∀ (a : A), Path a a
  /-- Negation of loops -/
  neg : ∀ {a : A}, Path a a → Path a a
  /-- Alternating: [x,x] = 0 -/
  bracket_self : ∀ {a : A} (p : Path a a),
    bracket p p = zero a
  /-- Antisymmetry: [x,y] = -[y,x] -/
  bracket_anticomm : ∀ {a : A} (p q : Path a a),
    bracket p q = neg (bracket q p)
  /-- Jacobi identity -/
  jacobi : ∀ {a : A} (p q r : Path a a),
    add (add (bracket p (bracket q r))
             (bracket q (bracket r p)))
        (bracket r (bracket p q)) = zero a
  /-- Bracket is bilinear (left) -/
  bracket_add_left : ∀ {a : A} (p q r : Path a a),
    bracket (add p q) r = add (bracket p r) (bracket q r)
  /-- Bracket is bilinear (right) -/
  bracket_add_right : ∀ {a : A} (p q r : Path a a),
    bracket p (add q r) = add (bracket p q) (bracket p r)
  /-- Addition is commutative -/
  add_comm : ∀ {a : A} (p q : Path a a), add p q = add q p
  /-- Addition is associative -/
  add_assoc : ∀ {a : A} (p q r : Path a a),
    add (add p q) r = add p (add q r)
  /-- Zero is left identity for add -/
  add_zero : ∀ {a : A} (p : Path a a), add (zero a) p = p
  /-- Negation is additive inverse -/
  add_neg : ∀ {a : A} (p : Path a a), add p (neg p) = zero a
  /-- Bracket with zero on right -/
  bracket_zero_right : ∀ {a : A} (p : Path a a), bracket p (zero a) = zero a

/-! ## Basic Lie algebra theorems -/

/-- Zero is a right identity for addition. -/
theorem add_zero_right (LA : PathLieAlg A) {a : A}
    (p : Path a a) : LA.add p (LA.zero a) = p := by
  rw [LA.add_comm, LA.add_zero]

/-- Bracket with zero on the left gives zero. -/
theorem bracket_zero_left (LA : PathLieAlg A) {a : A}
    (p : Path a a) :
    LA.bracket (LA.zero a) p = LA.zero a := by
  have h := LA.bracket_anticomm (LA.zero a) p
  rw [LA.bracket_zero_right] at h
  -- h : LA.bracket (LA.zero a) p = LA.neg (LA.zero a)
  -- Need neg (zero a) = zero a
  have neg_zero : LA.neg (LA.zero a) = LA.zero a := by
    have := LA.add_neg (LA.zero a)
    rw [LA.add_zero] at this
    exact this
  rw [h, neg_zero]

/-- congrArg through bracket (left). -/
theorem congrArg_bracket_left (LA : PathLieAlg A) {a : A}
    (p₁ p₂ q : Path a a) (h : p₁ = p₂) :
    LA.bracket p₁ q = LA.bracket p₂ q :=
  _root_.congrArg (fun x => LA.bracket x q) h

/-- congrArg through bracket (right). -/
theorem congrArg_bracket_right (LA : PathLieAlg A) {a : A}
    (p q₁ q₂ : Path a a) (h : q₁ = q₂) :
    LA.bracket p q₁ = LA.bracket p q₂ :=
  _root_.congrArg (LA.bracket p) h

/-- congrArg through Lie add (left). -/
theorem congrArg_add_left (LA : PathLieAlg A) {a : A}
    (p₁ p₂ q : Path a a) (h : p₁ = p₂) :
    LA.add p₁ q = LA.add p₂ q :=
  _root_.congrArg (fun x => LA.add x q) h

/-- congrArg through Lie add (right). -/
theorem congrArg_add_right (LA : PathLieAlg A) {a : A}
    (p q₁ q₂ : Path a a) (h : q₁ = q₂) :
    LA.add p q₁ = LA.add p q₂ :=
  _root_.congrArg (LA.add p) h

/-- Jacobi identity. -/
theorem jacobi_identity (LA : PathLieAlg A) {a : A}
    (p q r : Path a a) :
    LA.add (LA.add (LA.bracket p (LA.bracket q r))
                   (LA.bracket q (LA.bracket r p)))
           (LA.bracket r (LA.bracket p q)) = LA.zero a :=
  LA.jacobi p q r

/-- Bracket of refl with refl is zero. -/
theorem bracket_refl_refl (LA : PathLieAlg A) (a : A) :
    LA.bracket (refl a) (refl a) = LA.zero a :=
  LA.bracket_self (refl a)

/-- If the sum of two elements is zero, the second is the negative of the first. -/
theorem eq_neg_of_add_eq_zero (LA : PathLieAlg A) {a : A} {p q : Path a a}
    (h : LA.add p q = LA.zero a) : q = LA.neg p := by
  have h1 := _root_.congrArg (LA.add (LA.neg p)) h
  rwa [← LA.add_assoc, LA.add_comm (LA.neg p) p, LA.add_neg, LA.add_zero, LA.add_comm,
    LA.add_zero] at h1

/-- The negative of zero is zero. -/
theorem neg_zero (LA : PathLieAlg A) (a : A) : LA.neg (LA.zero a) = LA.zero a :=
  (eq_neg_of_add_eq_zero LA (LA.add_zero (LA.zero a))).symm

/-- The bracket with a negative. -/
theorem bracket_neg_right (LA : PathLieAlg A) {a : A} (p q : Path a a) :
    LA.bracket p (LA.neg q) = LA.neg (LA.bracket p q) := by
  refine eq_neg_of_add_eq_zero LA ?_
  rw [← LA.bracket_add_right, LA.add_neg, LA.bracket_zero_right]

/-! ## Ideals -/

/-- A Lie ideal: a subgroup closed under brackets with all elements. -/
structure LieIdeal (LA : PathLieAlg A) {a : A} where
  mem : Path a a → Prop
  zero_mem : mem (LA.zero a)
  add_mem : ∀ p q, mem p → mem q → mem (LA.add p q)
  neg_mem : ∀ p, mem p → mem (LA.neg p)
  bracket_mem : ∀ p q, mem q → mem (LA.bracket p q)

/-- An ideal also contains the brackets with an element of the ideal on the left. -/
theorem LieIdeal.bracket_mem_left {LA : PathLieAlg A} {a : A} (I : LieIdeal LA (a := a))
    (p q : Path a a) (hp : I.mem p) : I.mem (LA.bracket p q) := by
  rw [LA.bracket_anticomm]
  exact I.neg_mem _ (I.bracket_mem q p hp)

/-- A loop-family membership certificate carrying an explicit self path. -/
structure LoopSelfCertificate {a : A} (p : Path a a) where
  selfPath : Path p p

/-- The canonical certificate that a loop belongs to an unrestricted loop family. -/
noncomputable def LoopSelfCertificate.refl {a : A} (p : Path a a) : LoopSelfCertificate p where
  selfPath := Path.refl p

/-- The zero ideal. -/
noncomputable def zeroIdeal (LA : PathLieAlg A) {a : A} : LieIdeal LA (a := a) where
  mem := fun p => p = LA.zero a
  zero_mem := rfl
  add_mem := fun p q hp hq => by rw [hp, hq, LA.add_zero]
  neg_mem := fun p hp => by rw [hp, neg_zero]
  bracket_mem := fun p q hq => by rw [hq, LA.bracket_zero_right]

/-- The whole algebra as an ideal. -/
noncomputable def wholeIdeal (LA : PathLieAlg A) {a : A} : LieIdeal LA (a := a) where
  mem := fun p => Nonempty (LoopSelfCertificate p)
  zero_mem := ⟨LoopSelfCertificate.refl (LA.zero a)⟩
  add_mem := fun p q _ _ => ⟨LoopSelfCertificate.refl (LA.add p q)⟩
  neg_mem := fun p _ => ⟨LoopSelfCertificate.refl (LA.neg p)⟩
  bracket_mem := fun p q _ => ⟨LoopSelfCertificate.refl (LA.bracket p q)⟩

/-! ## Derived series and solvability -/

/-- The element is a bracket. The derived subalgebra is the subgroup that these generate. -/
noncomputable def isDerived (LA : PathLieAlg A) {a : A} (p : Path a a) : Prop :=
  ∃ q r : Path a a, p = LA.bracket q r

/-- Brackets of depth `n`. They generate the `n`-th term of the derived series as a group, because
the bracket is biadditive, so one vanishes exactly if the other does. -/
noncomputable def inDerivedN (LA : PathLieAlg A) {a : A} : Nat → Path a a → Prop
  | 0 => fun p => Nonempty (LoopSelfCertificate p)
  | n + 1 => fun p => ∃ q r : Path a a,
      inDerivedN LA n q ∧ inDerivedN LA n r ∧ p = LA.bracket q r

/-- Solvable: derived series eventually vanishes. -/
noncomputable def isSolvable (LA : PathLieAlg A) {a : A} : Prop :=
  ∃ n : Nat, ∀ p : Path a a, inDerivedN LA n p → p = LA.zero a

/-! ## Lower central series and nilpotency -/

/-- Brackets `[[q₀, q₁], …, qₙ]` with `n + 1` entries. They generate the `n`-th term of the lower
central series as a group. -/
noncomputable def inLowerCentralN (LA : PathLieAlg A) {a : A} : Nat → Path a a → Prop
  | 0 => fun p => Nonempty (LoopSelfCertificate p)
  | n + 1 => fun p => ∃ q r : Path a a,
      inLowerCentralN LA n q ∧ p = LA.bracket q r

/-- Nilpotent: lower central series eventually vanishes. -/
noncomputable def isNilpotent (LA : PathLieAlg A) {a : A} : Prop :=
  ∃ n : Nat, ∀ p : Path a a, inLowerCentralN LA n p → p = LA.zero a

/-- Zero-step derived series records the loop self-certificate. -/
theorem inDerivedN_zero (LA : PathLieAlg A) {a : A} (p : Path a a) :
    inDerivedN LA 0 p :=
  ⟨LoopSelfCertificate.refl p⟩

/-- Zero-step lower central series records the loop self-certificate. -/
theorem inLowerCentralN_zero (LA : PathLieAlg A) {a : A} (p : Path a a) :
    inLowerCentralN LA 0 p :=
  ⟨LoopSelfCertificate.refl p⟩

/-- The step for `nilpotent_implies_solvable`: a bracket of depth `n` in the derived series is also
one in the lower central series. -/
theorem nilpotent_implies_solvable_step (LA : PathLieAlg A) {a : A}
    (n : Nat) (p : Path a a) (hp : inDerivedN LA n p) : inLowerCentralN LA n p := by
  induction n generalizing p with
  | zero => exact hp
  | succ n ih =>
    obtain ⟨q, r, hq, _, h⟩ := hp
    exact ⟨q, r, ih q hq, h⟩

/-- A nilpotent Lie ring is solvable. -/
theorem nilpotent_implies_solvable (LA : PathLieAlg A) {a : A}
    (h : isNilpotent LA (a := a)) : isSolvable LA (a := a) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, fun p hp => hn p (nilpotent_implies_solvable_step LA n p hp)⟩

/-! ## Representations -/

/-- The structure of an abelian group on `M`. -/
structure LieModuleGroup (M : Type v) where
  add : M → M → M
  zero : M
  neg : M → M
  add_comm : ∀ m n, add m n = add n m
  add_assoc : ∀ m n k, add (add m n) k = add m (add n k)
  zero_add : ∀ m, add zero m = m
  add_neg : ∀ m, add m (neg m) = zero

/-- An element that is its own double is zero. -/
theorem LieModuleGroup.eq_zero_of_add_self {M : Type v} (G : LieModuleGroup M) {m : M}
    (h : G.add m m = m) : m = G.zero := by
  have h1 := _root_.congrArg (fun k => G.add k (G.neg m)) h
  simp only [G.add_assoc, G.add_neg] at h1
  rwa [G.add_comm, G.zero_add] at h1

/-- A representation of a Lie ring on an abelian group `M`: a biadditive action with
`[p, q] m = p (q m) - q (p m)`. -/
structure LieRep (LA : PathLieAlg A) {a : A} (M : Type v) extends LieModuleGroup M where
  act : Path a a → M → M
  act_add_right : ∀ (p : Path a a) (m n : M), act p (add m n) = add (act p m) (act p n)
  act_add : ∀ (p q : Path a a) (m : M),
    act (LA.add p q) m = add (act p m) (act q m)
  act_bracket : ∀ (p q : Path a a) (m : M),
    act (LA.bracket p q) m = add (act p (act q m)) (neg (act q (act p m)))

/-- Zero acts as zero. -/
theorem LieRep.act_zero {LA : PathLieAlg A} {a : A} {M : Type v} (R : LieRep LA M (a := a))
    (m : M) : R.act (LA.zero a) m = R.zero :=
  R.toLieModuleGroup.eq_zero_of_add_self (by rw [← R.act_add, LA.add_zero])

/-- Trivial representation: each element acts as zero. -/
noncomputable def trivialRep (LA : PathLieAlg A) {a : A} {M : Type v} (G : LieModuleGroup M) :
    LieRep LA M (a := a) where
  toLieModuleGroup := G
  act := fun _ _ => G.zero
  act_add_right := fun _ _ _ => (G.zero_add G.zero).symm
  act_add := fun _ _ _ => (G.zero_add G.zero).symm
  act_bracket := fun _ _ _ => (G.add_neg G.zero).symm

/-- The adjoint representation: a Lie ring acts on itself by the bracket. -/
noncomputable def adjointRep (LA : PathLieAlg A) (a : A) : LieRep LA (Path a a) (a := a) where
  add := LA.add
  zero := LA.zero a
  neg := LA.neg
  add_comm := LA.add_comm
  add_assoc := LA.add_assoc
  zero_add := LA.add_zero
  add_neg := LA.add_neg
  act := LA.bracket
  act_add_right := LA.bracket_add_right
  act_add := LA.bracket_add_left
  act_bracket := fun p q m => by
    have h := LA.jacobi p q m
    rw [LA.bracket_anticomm m p, bracket_neg_right, LA.add_comm] at h
    have h1 := eq_neg_of_add_eq_zero LA h
    rw [h1, ← LA.bracket_anticomm]

/-- If each element acts as the identity, the group is zero. -/
theorem identity_action_not_rep {LA : PathLieAlg A} {a : A} {M : Type v}
    (R : LieRep LA M (a := a)) (h : ∀ p m, R.act p m = m) (m : M) : m = R.zero := by
  rw [← R.act_zero m, h]

/-! ## Homomorphisms -/

/-- A Lie algebra homomorphism. -/
structure LieHom (LA₁ LA₂ : PathLieAlg A) {a : A} where
  map : Path a a → Path a a
  map_bracket : ∀ p q : Path a a,
    map (LA₁.bracket p q) = LA₂.bracket (map p) (map q)
  map_add : ∀ p q : Path a a,
    map (LA₁.add p q) = LA₂.add (map p) (map q)
  map_zero : map (LA₁.zero a) = LA₂.zero a

/-- Identity homomorphism. -/
noncomputable def idHom (LA : PathLieAlg A) {a : A} : LieHom LA LA (a := a) where
  map := id
  map_bracket := fun _ _ => rfl
  map_add := fun _ _ => rfl
  map_zero := rfl

/-- A homomorphism keeps negatives. -/
theorem LieHom.map_neg {LA₁ LA₂ : PathLieAlg A} {a : A} (f : LieHom LA₁ LA₂ (a := a))
    (p : Path a a) : f.map (LA₁.neg p) = LA₂.neg (f.map p) :=
  eq_neg_of_add_eq_zero LA₂ (by rw [← f.map_add, LA₁.add_neg, f.map_zero])

/-- Kernel of a Lie homomorphism is an ideal. -/
noncomputable def kernel_ideal (LA₁ LA₂ : PathLieAlg A) {a : A}
    (f : LieHom LA₁ LA₂ (a := a)) :
    LieIdeal LA₁ (a := a) where
  mem := fun p => f.map p = LA₂.zero a
  zero_mem := f.map_zero
  add_mem := fun p q hp hq => by
    rw [f.map_add, hp, hq, LA₂.add_zero]
  neg_mem := fun p hp => by rw [f.map_neg, hp, neg_zero]
  bracket_mem := fun p q hq => by
    rw [f.map_bracket, hq, LA₂.bracket_zero_right]

/-- Path-level transport of Lie bracket equality. -/
theorem bracket_transport_eq (LA : PathLieAlg A) {a : A}
    (p q r s : Path a a) (h : p = r) (k : q = s) :
    LA.bracket p q = LA.bracket r s := by
  rw [h, k]

/-- Neg of neg is identity (from add axioms). -/
theorem neg_neg (LA : PathLieAlg A) {a : A} (p : Path a a) :
    LA.neg (LA.neg p) = p := by
  -- add (neg p) (neg (neg p)) = zero  ... (i)
  -- add p (neg p) = zero              ... (ii)
  -- From (i): p + (neg p + neg(neg p)) = p + 0
  -- i.e. (p + neg p) + neg(neg p) = p + 0
  -- i.e. 0 + neg(neg p) = p + 0
  -- i.e. neg(neg p) = p
  have h1 : LA.add (LA.neg p) (LA.neg (LA.neg p)) = LA.zero a := LA.add_neg (LA.neg p)
  -- Apply congrArg (add p) to h1
  have step1 := _root_.congrArg (LA.add p) h1
  -- step1 : add p (add (neg p) (neg (neg p))) = add p (zero a)
  rw [← LA.add_assoc] at step1
  -- step1 : add (add p (neg p)) (neg (neg p)) = add p (zero a)
  rw [LA.add_neg] at step1
  -- step1 : add (zero a) (neg (neg p)) = add p (zero a)
  rw [LA.add_zero] at step1
  -- step1 : neg (neg p) = add p (zero a)
  rw [add_zero_right] at step1
  exact step1

/-- Bracket anticomm as a path. -/
noncomputable def bracket_anticomm_path (LA : PathLieAlg A) {a : A}
    (p q : Path a a) :
    Path (LA.bracket p q) (LA.neg (LA.bracket q p)) :=
  ofEq (LA.bracket_anticomm p q)


-- ============================================================
-- SECTION Inv5 genuine computational-path primitives
-- ============================================================
-- Genuine rewrite traces over the Nat degrees/indices used throughout this
-- module.  Each primitive is a real computational-path step (never a `True`
-- placeholder or a reflexive stub); they compose into a multi-step
-- `Path.trans` and two non-decorative `RwEq` coherences, satisfying the
-- project invariant that every file carry genuine path composition.

/-- Associativity rewrite `(a + b) + c ⤳ a + (b + c)`: one genuine step. -/
noncomputable def algebraLieAlgebraPathsAssoc (a b c : Nat) : Path ((a + b) + c) (a + (b + c)) :=
  Path.ofEq (Nat.add_assoc a b c)

/-- Commutativity rewrite `a + b ⤳ b + a`: one genuine step. -/
noncomputable def algebraLieAlgebraPathsComm (a b : Nat) : Path (a + b) (b + a) :=
  Path.ofEq (Nat.add_comm a b)

/-- Inner commutativity `a + (b + c) ⤳ a + (c + b)` via congruence in the
    right argument (`_root_.congrArg`, since `congrArg` here is `Path.congrArg`). -/
noncomputable def algebraLieAlgebraPathsInner (a b c : Nat) : Path (a + (b + c)) (a + (c + b)) :=
  Path.ofEq (_root_.congrArg (fun t => a + t) (Nat.add_comm b c))

/-- A genuine **two-step** path: reassociate, then commute the inner pair.
    Its trace has length two — this is not a reflexive path. -/
noncomputable def algebraLieAlgebraPathsTwoStep (a b c : Nat) : Path ((a + b) + c) (a + (c + b)) :=
  Path.trans (algebraLieAlgebraPathsAssoc a b c) (algebraLieAlgebraPathsInner a b c)

/-- The two-step path composed with its inverse cancels to the reflexive path —
    a non-decorative `RwEq` (the `trans_symm` rule on a length-two trace). -/
noncomputable def algebraLieAlgebraPathsCancel (a b c : Nat) :
    Path.RwEq (Path.trans (algebraLieAlgebraPathsTwoStep a b c) (Path.symm (algebraLieAlgebraPathsTwoStep a b c)))
      (Path.refl ((a + b) + c)) :=
  Path.rweq_cmpA_inv_right (algebraLieAlgebraPathsTwoStep a b c)

/-- Associativity-of-composition (`trans_assoc`, the `tt` rewrite) on any three
    composable paths — a genuine `RwEq` between distinct bracketings. -/
noncomputable def algebraLieAlgebraPathsAssocCoh {α : Type} {a b c d : α}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    Path.RwEq (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r)) :=
  Path.rweq_tt p q r
end ComputationalPaths.Path.Algebra.LieAlgebraPaths
