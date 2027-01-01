/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.SimpleEquiv
import ComputationalPaths.Path.CompPath.PushoutCompPath
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Rewrite.Quot
import ComputationalPaths.Path.Homotopy.PresentedLift
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# RP^2

The standard CW structure of RPⁿ has one cell in each dimension up to `n`, and the
2-cell is attached along twice the 1-cell.  `rpnPresentation n` is the resulting
presentation: one point, one loop if `n ≥ 1`, and the relator `loop²` if `n ≥ 2`.  For
`n ≥ 2` the presented group is Z/2 (`rpnPiOneEquivZ2`), encoded as Bool with xor.  For
`n = 1` it is not, since `loop²` is then not the identity (`rp1_loop_square_ne_id`).

The spaces themselves are not constructed. `RP2TraceCarrier` is the one-point
carrier used for trace calculations (`RealProjective2` is the compatibility name).
No comparison of the presented groups with topological fundamental groups is proved.

The last sections reassociate and commute sums of cell counts and of Euler
characteristic terms, as `Path`s between natural numbers or integers.  These are general
facts about addition, applied to the counts of RPⁿ.

## Key Results

| Definition/Theorem | Description |
|-------------------|-------------|
| `Z2` | Z/2 encoded as `Bool` |
| `rpnPiOne` | Group presented by the 2-skeleton of RPⁿ; `rp2PiOne` is the case `n = 2` |
| `rp2PiOneGroupEquivZ2` | `rp2PiOne` is Z/2 as a group |
| `z2Group` | Z/2 as a group |
| `RPnCWData` | Cell counts of RPⁿ |
| `rpnPiOneEquivZ2` | The presented group is Z/2 for n ≥ 2 |
| `rpnEulerChar` | Euler characteristics of projective spaces |

## References

- Hatcher, *Algebraic Topology*, §1.1, §2.2
- Buchholtz and Rijke, *The real projective spaces in homotopy type theory*
-/

namespace ComputationalPaths
namespace Path
namespace CompPath

universe u

/-! ## Z/2 encoding -/

/-- Z/2 as Bool: the cyclic group of order 2. -/
abbrev Z2 : Type := Bool

/-- Addition in Z/2 is XOR. -/
@[simp] noncomputable def z2_add (a b : Z2) : Z2 := xor a b

/-- The zero element of Z/2. -/
@[simp] noncomputable def z2_zero : Z2 := false

/-- The nonzero element of Z/2. -/
@[simp] noncomputable def z2_one : Z2 := true

/-! ## Z/2 Group Laws -/

/-- Z/2 addition is commutative. -/
@[simp] theorem z2_add_comm (a b : Z2) : z2_add a b = z2_add b a := by
  cases a <;> cases b <;> rfl

/-- Z/2 addition is associative. -/
@[simp] theorem z2_add_assoc (a b c : Z2) :
    z2_add (z2_add a b) c = z2_add a (z2_add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Zero is a left identity for Z/2 addition. -/
@[simp] theorem z2_zero_add (a : Z2) : z2_add z2_zero a = a := by
  cases a <;> rfl

/-- Zero is a right identity for Z/2 addition. -/
@[simp] theorem z2_add_zero (a : Z2) : z2_add a z2_zero = a := by
  cases a <;> rfl

/-- Every element of Z/2 is its own inverse. -/
@[simp] theorem z2_add_self (a : Z2) : z2_add a a = z2_zero := by
  cases a <;> rfl

/-- Negation in Z/2 is the identity. -/
@[simp] noncomputable def z2_neg (a : Z2) : Z2 := a

/-- Left inverse law: a + a = 0. -/
@[simp] theorem z2_neg_add (a : Z2) : z2_add (z2_neg a) a = z2_zero := by
  cases a <;> rfl

/-- Right inverse law: a + a = 0. -/
@[simp] theorem z2_add_neg (a : Z2) : z2_add a (z2_neg a) = z2_zero := by
  cases a <;> rfl

/-- Z/2 has exactly two elements. -/
theorem z2_cases (a : Z2) : a = z2_zero ∨ a = z2_one := by
  cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Z/2 is nontrivial: 0 ≠ 1. -/
theorem z2_zero_ne_one : z2_zero ≠ z2_one := by
  intro h
  exact Bool.noConfusion h

/-- The order of every nonzero element of Z/2 is 2. -/
theorem z2_one_order : z2_add z2_one z2_one = z2_zero := rfl

/-- `Z2` with xor as a Mathlib `Group`.  It is a definition, not an instance, because
`Z2` unfolds to `Bool`. -/
@[reducible] noncomputable def z2Group : Group Z2 where
  mul := z2_add
  one := z2_zero
  inv := z2_neg
  mul_assoc := z2_add_assoc
  one_mul := z2_zero_add
  mul_one := z2_add_zero
  inv_mul_cancel := z2_neg_add

/-! ## The group presented by the 2-skeleton of RPⁿ -/

/-- The 1-skeleton of RPⁿ: one point, and one loop if `n ≥ 1`. -/
def rpnGraph (n : Nat) : Presented.Graph where
  Point := Unit
  Edge := fun _ _ => PLift (1 ≤ n)

/-- The 1-cell of RPⁿ as a raw loop. -/
def rpnRawLoop {n : Nat} (h : 1 ≤ n) : Presented.RawPath (rpnGraph n) () () :=
  Presented.RawPath.edge ⟨h⟩

/-- The 2-cell of RPⁿ, for `n ≥ 2`: its boundary runs twice around the 1-cell. -/
inductive RPnRelator (n : Nat) :
    {x y : (rpnGraph n).Point} →
    Presented.RawPath (rpnGraph n) x y → Presented.RawPath (rpnGraph n) x y → Prop where
  | square (h : 1 ≤ n) (h₂ : 2 ≤ n) :
      RPnRelator n (Presented.RawPath.trans (rpnRawLoop h) (rpnRawLoop h))
        (@Presented.RawPath.refl (rpnGraph n) ())

/-- The presentation of the fundamental group of RPⁿ by its 2-skeleton. -/
def rpnPresentation (n : Nat) : Presented.Presentation (rpnGraph n) where
  Relator := RPnRelator n

/-- The group presented by the 2-skeleton of RPⁿ. -/
abbrev rpnPiOne (n : Nat) : Type := Presented.PiOne (rpnPresentation n) ()

/-- The class of the 1-cell. -/
noncomputable def rpnLoop {n : Nat} (h : 1 ≤ n) : rpnPiOne n :=
  Presented.PiOne.ofRaw (rpnRawLoop h)

/-- The 2-cell makes the loop an involution. -/
theorem rpnLoop_mul_self {n : Nat} (h : 1 ≤ n) (h₂ : 2 ≤ n) :
    Presented.PiOne.mul (rpnLoop h) (rpnLoop h) = Presented.PiOne.id :=
  Quot.sound (Presented.Homotopy.relator (RPnRelator.square h h₂))

theorem rpnRespects (n : Nat) :
    letI := z2Group
    Presented.Respects (rpnPresentation n) (fun _ => z2_one) := by
  intro _ _ _ _ h
  cases h
  rfl

/-- The parity of a loop class: the number of times it runs along the 1-cell, mod 2. -/
noncomputable def rpnEncode (n : Nat) : rpnPiOne n → Z2 :=
  letI := z2Group
  Presented.PiOne.lift (fun _ => z2_one) (rpnRespects n)

theorem rpnEncode_mul (n : Nat) (x y : rpnPiOne n) :
    rpnEncode n (Presented.PiOne.mul x y) = z2_add (rpnEncode n x) (rpnEncode n y) :=
  letI := z2Group
  Presented.PiOne.lift_mul _ (rpnRespects n) x y

theorem rpnEncode_inv (n : Nat) (x : rpnPiOne n) :
    rpnEncode n (Presented.PiOne.inv x) = z2_neg (rpnEncode n x) :=
  letI := z2Group
  Presented.PiOne.lift_inv _ (rpnRespects n) x

/-- The loop class of a given parity. -/
noncomputable def rpnDecode {n : Nat} (h : 1 ≤ n) (b : Z2) : rpnPiOne n :=
  if b then rpnLoop h else Presented.PiOne.id

/-- For `n ≥ 2` a loop class is determined by its parity. -/
theorem rpnDecode_encode {n : Nat} (h : 1 ≤ n) (h₂ : 2 ≤ n) (x : rpnPiOne n) :
    rpnDecode h (rpnEncode n x) = x := by
  let _ := z2Group
  let _ := Presented.PiOne.group (rpnPresentation n) ()
  have hsq : rpnLoop h * rpnLoop h = 1 := rpnLoop_mul_self h h₂
  have key : ∀ {x y : (rpnGraph n).Point} (p : Presented.RawPath (rpnGraph n) x y),
      rpnDecode h (Presented.evalGroup (fun _ => z2_one) p) =
        (Presented.PathClass.ofRaw p : rpnPiOne n) := by
    intro x y p
    induction p with
    | refl _ => rfl
    | edge _ => rfl
    | symm p ih =>
        refine Eq.trans ?_ (_root_.congrArg Presented.PiOne.inv ih)
        change rpnDecode h (Presented.evalGroup (fun _ => z2_one) p) =
          (rpnDecode h (Presented.evalGroup (fun _ => z2_one) p))⁻¹
        cases Presented.evalGroup (K := Z2) (fun _ => z2_one) p with
        | false => exact inv_one.symm
        | true => exact (inv_eq_of_mul_eq_one_left hsq).symm
    | trans p q ihp ihq =>
        refine Eq.trans ?_ (congrArg₂ Presented.PiOne.mul ihp ihq)
        change rpnDecode h (z2_add (Presented.evalGroup (fun _ => z2_one) p)
            (Presented.evalGroup (fun _ => z2_one) q)) =
          rpnDecode h (Presented.evalGroup (fun _ => z2_one) p) *
            rpnDecode h (Presented.evalGroup (fun _ => z2_one) q)
        cases Presented.evalGroup (K := Z2) (fun _ => z2_one) p <;>
          cases Presented.evalGroup (K := Z2) (fun _ => z2_one) q
        · exact (one_mul _).symm
        · exact (one_mul _).symm
        · exact (mul_one _).symm
        · exact hsq.symm
  induction x using Quot.ind with
  | _ p => exact key p

/-- **The group presented by the 2-skeleton of RPⁿ is Z/2 for `n ≥ 2`.** -/
noncomputable def rpnPiOneEquivZ2 (n : Nat) (h : n ≥ 2) :
    SimpleEquiv (rpnPiOne n) Z2 where
  toFun := rpnEncode n
  invFun := rpnDecode (Nat.le_of_succ_le h)
  left_inv := rpnDecode_encode (Nat.le_of_succ_le h) h
  right_inv := fun b => by cases b <;> rfl

/-- For `n = 1` there is no 2-cell, and the square of the loop is not the identity. -/
theorem rp1_loop_square_ne_id :
    Presented.PiOne.mul (rpnLoop (n := 1) (Nat.le_refl 1)) (rpnLoop (Nat.le_refl 1)) ≠
      Presented.PiOne.id := by
  intro h
  have hφ : Presented.Respects (rpnPresentation 1)
      (fun _ => (Multiplicative.ofAdd 1 : Multiplicative Int)) := by
    intro _ _ _ _ hr
    cases hr with
    | square _ h₂ => exact absurd h₂ (by decide)
  have h' := _root_.congrArg (Presented.PiOne.lift _ hφ) h
  exact absurd (_root_.congrArg Multiplicative.toAdd h') (by decide : ¬ (1 + 1 : Int) = 0)

/-- For `n = 0` there is no loop, and the group is trivial. -/
theorem rp0PiOne_eq_id (x : rpnPiOne 0) : x = Presented.PiOne.id := by
  have key : ∀ {x y : (rpnGraph 0).Point} (p : Presented.RawPath (rpnGraph 0) x y),
      (Presented.PathClass.ofRaw p : rpnPiOne 0) = Presented.PiOne.id := by
    intro x y p
    induction p with
    | refl _ => rfl
    | edge e => exact absurd e.down (by decide)
    | symm p ih => exact (_root_.congrArg Presented.PiOne.inv ih).trans Presented.PiOne.inv_id
    | trans p q ihp ihq =>
        exact (congrArg₂ Presented.PiOne.mul ihp ihq).trans (Presented.PiOne.id_mul _)
  induction x using Quot.ind with
  | _ p => exact key p

/-! ## RP^2 pi_1 data -/

/-- The group presented by one loop and the relator `loop²`.  This is the presentation of
the fundamental group of RP² by its CW structure. -/
abbrev rp2PiOne : Type := rpnPiOne 2

/-- The group presented by `⟨loop | loop²⟩` is Z/2.  A class goes to its parity. -/
noncomputable def rp2PiOneEquivZ2 : SimpleEquiv rp2PiOne Z2 :=
  rpnPiOneEquivZ2 2 (Nat.le_refl 2)

/-- The equivalence with Z/2 is one of groups. -/
noncomputable def rp2PiOneGroupEquivZ2 :
    Presented.GroupEquiv rp2PiOne Z2
      Presented.PiOne.mul Presented.PiOne.id Presented.PiOne.inv
      z2_add z2_zero z2_neg where
  equiv := rp2PiOneEquivZ2
  map_mul := rpnEncode_mul 2
  map_one := rfl
  map_inv := rpnEncode_inv 2

/-- The loop is not the identity: `rp2PiOne` is not trivial. -/
theorem rp2_loop_ne_id : rpnLoop (n := 2) (by decide) ≠ Presented.PiOne.id := fun h =>
  z2_zero_ne_one (_root_.congrArg (rpnEncode 2) h).symm

/-! ## Group-law path witnesses

The group laws of `Z2`, that is of `Bool` with xor, as `Path`s.  They are statements about
`Z2` and not about loops.  The relator and the loop of RP² are treated in
`rpnLoop_mul_self` and `rp2_loop_ne_id`. -/

/-- Path coherence: addition in Z/2 is involutive. -/
noncomputable def z2_add_involutive (a : Z2) :
    Path (z2_add a a) z2_zero :=
  Path.stepChain (z2_add_self a)

/-- `1 + 1 = 0` in `Z2`, as a path.  That the loop of RP² has order two is
`rpnLoop_mul_self` with `rp2_loop_ne_id`. -/
noncomputable def rp2GeneratorOrder2 :
    Path (z2_add z2_one z2_one) z2_zero :=
  Path.stepChain (z2_add_self z2_one)

/-- `1 + 1 = 0` in `Z2` again, with a proof that uses commutativity first. -/
noncomputable def rp2GeneratorOrder2_comm_path :
    Path (z2_add z2_one z2_one) z2_zero :=
  Path.stepChain ((z2_add_comm z2_one z2_one).trans (z2_add_self z2_one))

/-- Path coherence: commutativity of Z/2 addition. -/
noncomputable def z2_comm_path (a b : Z2) :
    Path (z2_add a b) (z2_add b a) :=
  Path.stepChain (z2_add_comm a b)

/-- Path coherence: associativity of Z/2 addition. -/
noncomputable def z2_assoc_path (a b c : Z2) :
    Path (z2_add (z2_add a b) c) (z2_add a (z2_add b c)) :=
  Path.stepChain (z2_add_assoc a b c)

/-- Path coherence: left identity. -/
noncomputable def z2_zero_add_path (a : Z2) :
    Path (z2_add z2_zero a) a :=
  Path.stepChain (z2_zero_add a)

/-- Path coherence: right identity. -/
noncomputable def z2_add_zero_path (a : Z2) :
    Path (z2_add a z2_zero) a :=
  Path.stepChain (z2_add_zero a)

/-- Path coherence: left identity factored through commutativity and right identity. -/
noncomputable def z2_zero_add_via_comm_path (a : Z2) :
    Path (z2_add z2_zero a) a :=
  Path.stepChain ((z2_add_comm z2_zero a).trans (z2_add_zero a))

/-- Path coherence: left inverse law. -/
noncomputable def z2_neg_add_path (a : Z2) :
    Path (z2_add (z2_neg a) a) z2_zero :=
  Path.stepChain (z2_neg_add a)

/-- Path coherence: right inverse law. -/
noncomputable def z2_add_neg_path (a : Z2) :
    Path (z2_add a (z2_neg a)) z2_zero :=
  Path.stepChain (z2_add_neg a)

/-- `(1 + 1) + 1 = 1` in `Z2`, as a path. -/
noncomputable def rp2GeneratorOrder2_stability_path :
    Path (z2_add (z2_add z2_one z2_one) z2_one) z2_one :=
  Path.stepChain
    ((_root_.congrArg (fun t => z2_add t z2_one) (z2_add_self z2_one)).trans
      (z2_zero_add z2_one))

/-! ## Z/2 Multiplication -/

/-- Multiplication in Z/2 is AND. -/
@[simp] noncomputable def z2_mul (a b : Z2) : Z2 := a && b

/-- Multiplication is commutative. -/
@[simp] theorem z2_mul_comm (a b : Z2) : z2_mul a b = z2_mul b a := by
  cases a <;> cases b <;> rfl

/-- Multiplication is associative. -/
@[simp] theorem z2_mul_assoc (a b c : Z2) :
    z2_mul (z2_mul a b) c = z2_mul a (z2_mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- One is the multiplicative identity. -/
@[simp] theorem z2_one_mul (a : Z2) : z2_mul z2_one a = a := by
  cases a <;> rfl

/-- One is a right multiplicative identity. -/
@[simp] theorem z2_mul_one (a : Z2) : z2_mul a z2_one = a := by
  cases a <;> rfl

/-- Zero absorbs multiplication. -/
@[simp] theorem z2_zero_mul (a : Z2) : z2_mul z2_zero a = z2_zero := by
  cases a <;> rfl

/-- Zero absorbs multiplication from the right. -/
@[simp] theorem z2_mul_zero (a : Z2) : z2_mul a z2_zero = z2_zero := by
  cases a <;> rfl

/-- Distributivity: a * (b + c) = a*b + a*c. -/
@[simp] theorem z2_mul_add_distrib (a b c : Z2) :
    z2_mul a (z2_add b c) = z2_add (z2_mul a b) (z2_mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-! ## Compatibility aliases -/

/-- The one-point carrier used for the RP² trace model, not a topological
realization of the projective plane. The separate presented group is `rp2PiOne`. -/
abbrev RP2TraceCarrier : Type u := PUnit'

/-- The unique point of the RP² trace carrier. -/
@[simp] abbrev rp2TraceBase : RP2TraceCarrier := PUnit'.unit

/-- Compatibility alias for `RP2TraceCarrier`, not the projective plane. -/
abbrev RealProjective2 : Type u := RP2TraceCarrier

/-- Compatibility name for the point of the RP² trace carrier. -/
@[simp] abbrev realProjective2Base : RealProjective2 := rp2TraceBase

/-! ## Real Projective n-Space Data -/

/-- CW complex data for RPⁿ. -/
structure RPnCWData where
  /-- The dimension n. -/
  dim : Nat
  /-- Number of cells in each dimension k ≤ n: always 1 for RPⁿ. -/
  cellCount : Nat → Nat := fun k => if k ≤ dim then 1 else 0

/-- Standard CW structure for RP^n. -/
noncomputable def rpnStdCW (n : Nat) : RPnCWData where
  dim := n
  cellCount := fun k => if k ≤ n then 1 else 0

/-- RP^n has exactly one cell in each dimension 0 ≤ k ≤ n. -/
theorem rpn_cell_count_le (n k : Nat) (h : k ≤ n) :
    (rpnStdCW n).cellCount k = 1 := by
  simp [rpnStdCW, h]

/-- RP^n has no cells above dimension n. -/
theorem rpn_cell_count_gt (n k : Nat) (h : ¬(k ≤ n)) :
    (rpnStdCW n).cellCount k = 0 := by
  simp [rpnStdCW, h]

/-! ## Euler Characteristics of Projective Spaces -/

/-- Euler characteristic of RP^n. -/
noncomputable def rpnEulerChar : Nat → Int
  | 0 => 1
  | 1 => 0
  | Nat.succ (Nat.succ n) =>
      if n % 2 == 0 then 1 else 0

/-- χ(RP⁰) = 1. -/
theorem rpn_euler_0 : rpnEulerChar 0 = 1 := rfl

/-- χ(RP¹) = 0. -/
theorem rpn_euler_1 : rpnEulerChar 1 = 0 := rfl

/-- χ(RP²) = 1. -/
theorem rpn_euler_2 : rpnEulerChar 2 = 1 := rfl

/-- χ(RP³) = 0. -/
theorem rpn_euler_3 : rpnEulerChar 3 = 0 := rfl

/-! ## Fundamental Group of RP^n for n ≥ 2 -/

/-! For `n ≥ 2` the presented group is Z/2: `rpnPiOneEquivZ2` above.  Cells of dimension
three and higher don't enter the presentation. -/

/-! ## Double Cover -/

/-- The degree of the standard covering S^n → RP^n is 2. -/
noncomputable def rpnCoveringDegree : Nat := 2

/-- For `n ≥ 2` the presented group has as many elements as the covering `Sⁿ → RPⁿ` has
sheets, as it must for a universal covering. -/
noncomputable def rpnPiOneEquivFin (n : Nat) (h : n ≥ 2) :
    SimpleEquiv (rpnPiOne n) (Fin rpnCoveringDegree) :=
  (rpnPiOneEquivZ2 n h).comp
    { toFun := fun b => if b then (1 : Fin 2) else (0 : Fin 2)
      invFun := fun i : Fin 2 => decide (i = 1)
      left_inv := by decide
      right_inv := by decide }

/-! ## Homology Data -/

/-- H_0(RPⁿ; Z) = Z for all n ≥ 0. -/
structure RPnH0Data where
  rank : Nat := 1

/-- H_k(RP²; Z) for k = 0, 1, 2. -/
noncomputable def rp2HomologyRank : Nat → Nat
  | 0 => 1  -- H₀ ≅ Z
  | 1 => 0  -- H₁ ≅ Z/2 (torsion, rank 0)
  | _ => 0  -- H₂ = 0

/-- The first homology of RP² has torsion Z/2. -/
noncomputable def rp2H1Torsion : Nat := 2

/-- The total rank of H_*(RP²) is 1. -/
theorem rp2_total_rank :
    rp2HomologyRank 0 + rp2HomologyRank 1 + rp2HomologyRank 2 = 1 := rfl

/-! ## Transport along a path in `Z2` -/

/-- Transport along the path `1 + 1 ⤳ 0` of `Z2` is trivial on constant families.  This path
joins two elements of `Z2`; it is not a loop of RP². -/
theorem rp2_transport_const (D : Type) (x : D) :
    Path.transport (D := fun _ : Z2 => D)
      (Path.stepChain (z2_add_self z2_one)) x = x := by
  simp [Path.transport]

/-- `(1 + 1) + (1 + 1) = 0` in `Z2`, as a path. -/
noncomputable def rp2_double_loop_refl :
    Path (z2_add (z2_add z2_one z2_one) (z2_add z2_one z2_one)) z2_zero :=
  Path.stepChain (z2_add_self (z2_add z2_one z2_one))

end CompPath
end Path
end ComputationalPaths
