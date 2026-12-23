/-
# Composition of Paths, in Monoidal Notation

`PathTensor p q` is the composite `Path.trans p q`, for paths that can be composed.
For loops at one point this is a monoid.

- `associator`, `left_unitor`, `right_unitor`: composition is strictly associative
  and unital.  These are equations between paths, not structural isomorphisms.
- `pentagon`, `triangle`: the two ends of the pentagon and of the triangle are
  equal.  Any two proofs of that are equal by proof irrelevance
  (`pentagon_irrelevance`), so there is no further coherence to prove.
- `braiding`, `hexagon_left`, `hexagon_right`: the reversal `symm` turns the order of
  composition around.  It is an involution (`braiding_double`), a dagger, and not an
  inverse: `p ⊗ symm p` is the unit only if `p` has no steps (`tensor_symm_eq_unit_iff`).
  Inverse laws hold only up to the rewrite equivalence `RwEq`.  There is no braiding: a composite `p ⊗ q` of paths `a → b → c` has no
  `q ⊗ p` to compare it with, and for loops the two can differ.

## References

- Mac Lane, "Categories for the Working Mathematician"
- de Queiroz et al., "Propositional equality, identity types, and direct computational paths"
-/

import ComputationalPaths.Basic

namespace ComputationalPaths
namespace Path
namespace Category
namespace MonoidalPaths

universe u

variable {A : Type u}
variable {a b c d e f' : A}

/-! ## Composition as a tensor -/

/-- The tensor product of paths is path composition (concatenation of traces). -/
@[simp] noncomputable def PathTensor (p : Path a b) (q : Path b c) : Path a c :=
  Path.trans p q

/-- The unit for the path tensor is the reflexive path. -/
@[simp] noncomputable def PathUnit (a : A) : Path a a :=
  Path.refl a

/-! ## Associativity -/

/-- The associator: `(p ⊗ q) ⊗ r = p ⊗ (q ⊗ r)`. -/
@[simp] theorem associator (p : Path a b) (q : Path b c) (r : Path c d) :
    PathTensor (PathTensor p q) r = PathTensor p (PathTensor q r) :=
  Path.trans_assoc p q r

/-- Congruence of a triple composite in the first argument. -/
theorem associator_natural_first {p p' : Path a b} (hp : p = p')
    (q : Path b c) (r : Path c d) :
    PathTensor (PathTensor p q) r = PathTensor (PathTensor p' q) r := by
  subst hp; rfl

/-- Congruence of a triple composite in the second argument. -/
theorem associator_natural_second (p : Path a b) {q q' : Path b c} (hq : q = q')
    (r : Path c d) :
    PathTensor (PathTensor p q) r = PathTensor (PathTensor p q') r := by
  subst hq; rfl

/-- Congruence of a triple composite in the third argument. -/
theorem associator_natural_third (p : Path a b) (q : Path b c)
    {r r' : Path c d} (hr : r = r') :
    PathTensor (PathTensor p q) r = PathTensor (PathTensor p q) r' := by
  subst hr; rfl

/-! ## Units -/

/-- Left unitor: `I ⊗ p = p`. -/
@[simp] theorem left_unitor (p : Path a b) :
    PathTensor (PathUnit a) p = p :=
  Path.trans_refl_left p

/-- Right unitor: `p ⊗ I = p`. -/
@[simp] theorem right_unitor (p : Path a b) :
    PathTensor p (PathUnit b) = p :=
  Path.trans_refl_right p

/-- Congruence of composition with a unit on the left. -/
theorem left_unitor_natural {p p' : Path a b} (h : p = p') :
    PathTensor (PathUnit a) p = PathTensor (PathUnit a) p' := by
  subst h; rfl

/-- Congruence of composition with a unit on the right. -/
theorem right_unitor_natural {p p' : Path a b} (h : p = p') :
    PathTensor p (PathUnit b) = PathTensor p' (PathUnit b) := by
  subst h; rfl

/-! ## Pentagon identity -/

/-- Pentagon identity for path tensor associativity: any two proofs of the
same reassociation agree (proof-irrelevance). -/
theorem pentagon_irrelevance (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e)
    (h₁ h₂ : PathTensor (PathTensor (PathTensor p q) r) s =
              PathTensor p (PathTensor q (PathTensor r s))) :
    h₁ = h₂ := by
  apply Subsingleton.elim

/-- The two outer bracketings of a fivefold composite are equal. -/
theorem pentagon_coherence
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) (t : Path e f') :
    PathTensor (PathTensor (PathTensor (PathTensor p q) r) s) t =
    PathTensor p (PathTensor q (PathTensor r (PathTensor s t))) := by
  simp [PathTensor]

/-- The two ends of the pentagon, `((p ⊗ q) ⊗ r) ⊗ s` and `p ⊗ (q ⊗ (r ⊗ s))`, are
equal.  The two routes between them are proofs of this equation, and
`pentagon_irrelevance` says that they agree. -/
theorem pentagon (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    PathTensor (PathTensor (PathTensor p q) r) s =
    PathTensor p (PathTensor q (PathTensor r s)) := by
  simp [PathTensor]

/-! ## Triangle identity -/

/-- The associator at a unit in the middle. -/
theorem triangle (p : Path a b) (q : Path b c) :
    PathTensor (PathTensor p (PathUnit b)) q =
    PathTensor p (PathTensor (PathUnit b) q) := by
  simp

/-- A unit in the middle can be dropped. -/
theorem triangle_alt (p : Path a b) (q : Path b c) :
    PathTensor (PathTensor p (PathUnit b)) q =
    PathTensor p q := by
  simp

/-! ## Reversal of composites -/

/-- The reversal of a composite: `symm (p ⊗ q) = symm q ⊗ symm p`.  Despite the name this
isn't a braiding, which would compare `p ⊗ q` with `q ⊗ p`. -/
theorem braiding (p : Path a b) (q : Path b c) :
    Path.symm (PathTensor p q) = PathTensor (Path.symm q) (Path.symm p) :=
  Path.symm_trans p q

/-- Congruence of the reversal of a composite. -/
theorem braiding_natural {p p' : Path a b} {q q' : Path b c}
    (hp : p = p') (hq : q = q') :
    Path.symm (PathTensor p q) = Path.symm (PathTensor p' q') := by
  subst hp; subst hq; rfl

/-- Reversal is an involution. -/
theorem braiding_double (p : Path a b) :
    Path.symm (Path.symm p) = p :=
  Path.symm_symm p

/-- A path followed by its reversal is the unit only if the path has no steps. -/
theorem tensor_symm_eq_unit_iff (p : Path a b) :
    PathTensor p (Path.symm p) = PathUnit a ↔ p.steps = [] := by
  constructor
  · intro h
    have h' := _root_.congrArg Path.steps h
    exact (List.append_eq_nil_iff.1 h').1
  · intro h
    cases p with
    | mk steps proof => cases proof; cases h; rfl

/-! ## Reversal of triple composites -/

/-- The reversal of `(p ⊗ q) ⊗ r`.  This isn't a hexagon identity, which needs a braiding. -/
theorem hexagon_left (p : Path a b) (q : Path b c) (r : Path c d) :
    Path.symm (PathTensor (PathTensor p q) r) =
    PathTensor (Path.symm r) (PathTensor (Path.symm q) (Path.symm p)) := by
  rw [associator p q r, braiding p (PathTensor q r), braiding q r]
  rw [associator (Path.symm r) (Path.symm q) (Path.symm p)]

/-- The reversal of `p ⊗ (q ⊗ r)`.  This isn't a hexagon identity either. -/
theorem hexagon_right (p : Path a b) (q : Path b c) (r : Path c d) :
    Path.symm (PathTensor p (PathTensor q r)) =
    PathTensor (Path.symm r) (PathTensor (Path.symm q) (Path.symm p)) := by
  rw [braiding p (PathTensor q r), braiding q r]
  rw [associator (Path.symm r) (Path.symm q) (Path.symm p)]

/-- For loops the order of composition matters, so there is no equation `p ⊗ q = q ⊗ p`:
loops are lists of steps, and two one-step loops with different steps don't commute. -/
theorem tensor_not_commutative :
    ∃ p q : Path (0 : Nat) 0, PathTensor p q ≠ PathTensor q p := by
  refine ⟨⟨[⟨0, 0, rfl⟩], rfl⟩, ⟨[⟨1, 1, rfl⟩], rfl⟩, ?_⟩
  intro h
  have h' := _root_.congrArg (fun p => p.steps.map (fun s => s.src)) h
  simp [Path.trans] at h'

/-! ## Congruence of composition -/

/-- Congruence of composition on the left. -/
theorem tensor_congrArg_left {p p' : Path a b} (h : p = p') (q : Path b c) :
    PathTensor p q = PathTensor p' q := by
  subst h; rfl

/-- Congruence of composition on the right. -/
theorem tensor_congrArg_right (p : Path a b) {q q' : Path b c} (h : q = q') :
    PathTensor p q = PathTensor p q' := by
  subst h; rfl

/-- Congruence of composition on both sides. -/
theorem tensor_congrArg_both {p p' : Path a b} {q q' : Path b c}
    (hp : p = p') (hq : q = q') :
    PathTensor p q = PathTensor p' q' := by
  subst hp; subst hq; rfl

/-! ## Reversal and square of the unit -/

/-- The unit is its own reversal. -/
@[simp] theorem symm_unit (a : A) :
    Path.symm (PathUnit a) = PathUnit a :=
  Path.symm_refl a

/-- The unit path tensor with itself is the unit. -/
@[simp] theorem unit_tensor_unit (a : A) :
    PathTensor (PathUnit a) (PathUnit a) = PathUnit a := by
  simp

/-! ## Congruence under tensor -/

/-- congrArg distributes over the tensor. -/
theorem congrArg_tensor {B : Type u} (f : A → B) {a b c : A}
    (p : Path a b) (q : Path b c) :
    Path.congrArg f (PathTensor p q) =
    PathTensor (Path.congrArg f p) (Path.congrArg f q) :=
  Path.congrArg_trans f p q

/-- congrArg preserves the unit. -/
theorem congrArg_unit {B : Type u} (f : A → B) (a : A) :
    Path.congrArg f (PathUnit a) = PathUnit (f a) := by
  simp [PathUnit, Path.congrArg]

/-! ## Transport and the tensor -/

/-- Transport along a tensor factors through two transports. -/
theorem transport_tensor {D : A → Sort u} {a b c : A}
    (p : Path a b) (q : Path b c) (x : D a) :
    Path.transport (PathTensor p q) x =
    Path.transport q (Path.transport p x) :=
  Path.transport_trans p q x

/-- Transport along the unit is the identity. -/
theorem transport_unit {D : A → Sort u} (a : A) (x : D a) :
    Path.transport (PathUnit a) x = x :=
  Path.transport_refl x

/-! ## Further reassociations -/

/-- Two proofs of the same reassociation are equal.  This is proof irrelevance, the same
statement as `pentagon_irrelevance`, and not Mac Lane's coherence theorem. -/
theorem mac_lane_coherence_general
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e)
    (h₁ h₂ : PathTensor (PathTensor (PathTensor p q) r) s =
              PathTensor p (PathTensor q (PathTensor r s))) :
    h₁ = h₂ := by
  apply Subsingleton.elim

/-- The two bracketings of a triple composite are equal. -/
@[simp] theorem triple_tensor_coherence (p : Path a b) (q : Path b c) (r : Path c d) :
    PathTensor (PathTensor p q) r = PathTensor p (PathTensor q r) :=
  associator p q r

/-- Fourfold reassociation via two applications of associator. -/
theorem fourfold_assoc (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    PathTensor (PathTensor (PathTensor p q) r) s =
    PathTensor p (PathTensor q (PathTensor r s)) := by
  simp [PathTensor]

end MonoidalPaths
end Category
end Path
end ComputationalPaths
