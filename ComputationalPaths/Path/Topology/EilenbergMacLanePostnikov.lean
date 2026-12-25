/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Path.Homotopy.TopologicalHomotopyGroups

/-!
# Eilenberg-MacLane Spaces and Postnikov Towers

Eilenberg-MacLane spaces K(G,n), Postnikov sections and towers, k-invariants and Whitehead towers,
for topological spaces.  The conditions are stated with Mathlib's homotopy groups of a space and the
maps induced on them (`TopologicalHomotopyGroups.piMap`).  Equations between points and classes are
also given as computational paths.

No existence theorem is proved: a K(G,n) for a general group, or a Postnikov tower for a general
space, is data here.  Examples are the discrete group, the circle, discrete spaces and the point.

## Key Constructions

| Definition/Theorem                  | Description                                        |
|-------------------------------------|----------------------------------------------------|
| `EMStep`                            | Groupoid rewrite steps                             |
| `AbelianGroupData`                  | Abelian group with its laws                        |
| `NConnected`                        | The homotopy groups below n are trivial            |
| `EMSpaceData`                       | K(G,n): π_n ≅ G and the other groups are trivial   |
| `EMSpaceData.degree_unique`         | A nontrivial homotopy group of K(G,n) is in degree n |
| `discreteEM`, `circleEM`            | G is a K(G,0), and the circle is a K(ℤ,1)          |
| `LoopSpaceEM`                       | A homotopy equivalence ΩK(G,n+1) ≃ K(G,n)          |
| `PostnikovStageData`                | n-th Postnikov section                             |
| `PostnikovStageData.no_iso_above`   | A nontrivial π_k, k > n, is not kept by the section |
| `PostnikovTowerData`                | Postnikov tower with its connecting maps           |
| `PostnikovTowerData.no_iso_lower_upper` | Consecutive stages differ if π_{n+1} ≠ 0       |
| `KInvariantData`                    | k-invariant whose homotopy fibre is the next stage |
| `EMHomologyData`                    | Homology of K(G,n), recorded, with H_n ≅ G         |
| `TruncationMap`                     | A map with its map of Postnikov sections           |
| `WhiteheadTowerData`                | Whitehead tower of connected covers                |

## References

- Hatcher, "Algebraic Topology", Chapter 4
- May, "A Concise Course in Algebraic Topology"
- HoTT Book, Chapter 8
- Eilenberg-MacLane, "On the groups H(π,n)"
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace EilenbergMacLanePostnikov

universe u v

open _root_.Topology
open Homotopy.TopologicalHomotopyGroups

/-! ## EM space step relation -/

/-- Groupoid rewrite steps on computational paths. -/
inductive EMStep : {A : Type u} → {a b : A} → Path a b → Path a b → Type u
  /-- `refl · refl` is `refl`. -/
  | loop_refl {A : Type u} (a : A) :
      EMStep (Path.trans (Path.refl a) (Path.refl a)) (Path.refl a)
  /-- Associativity. -/
  | loop_comp {A : Type u} {a b c d : A} (p : Path a b) (q : Path b c) (r : Path c d) :
      EMStep (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r))
  /-- `p · p⁻¹` is `refl`. -/
  | loop_inv {A : Type u} {a b : A} (p : Path a b) :
      EMStep (Path.trans p (Path.symm p)) (Path.refl a)
  /-- `p⁻¹ · p` is `refl`. -/
  | symm_trans {A : Type u} {a b : A} (p : Path a b) :
      EMStep (Path.trans (Path.symm p) p) (Path.refl b)
  /-- `(p · q) · q⁻¹` is `p`. -/
  | trans_trans_symm {A : Type u} {a b c : A} (p : Path a b) (q : Path b c) :
      EMStep (Path.trans (Path.trans p q) (Path.symm q)) p
  /-- `p⁻¹ · (p · q)` is `q`. -/
  | symm_trans_trans {A : Type u} {a b c : A} (p : Path a b) (q : Path b c) :
      EMStep (Path.trans (Path.symm p) (Path.trans p q)) q

/-- Soundness: EMStep preserves equality.  (All proofs of an equation are equal, so this holds for
any two paths with the same ends.) -/
theorem emStep_toEq {A : Type u} {a b : A} {p q : Path a b}
    (_h : EMStep p q) : p.toEq = q.toEq :=
  rfl

/-! ## Abelian Group Data -/

/-- An abelian group: the operations and their laws. -/
structure AbelianGroupData (G : Type u) where
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  neg_add : ∀ a, add (neg a) a = zero

/-- Path witness for associativity. -/
noncomputable def AbelianGroupData.assocPath {G : Type u} (grp : AbelianGroupData G)
    (a b c : G) : Path (grp.add (grp.add a b) c) (grp.add a (grp.add b c)) :=
  Path.stepChain (grp.add_assoc a b c)

/-- Path witness for commutativity. -/
noncomputable def AbelianGroupData.commPath {G : Type u} (grp : AbelianGroupData G)
    (a b : G) : Path (grp.add a b) (grp.add b a) :=
  Path.stepChain (grp.add_comm a b)

/-- Path witness for left identity. -/
noncomputable def AbelianGroupData.zeroAddPath {G : Type u} (grp : AbelianGroupData G)
    (a : G) : Path (grp.add grp.zero a) a :=
  Path.stepChain (grp.zero_add a)

/-- Path witness for right identity. -/
noncomputable def AbelianGroupData.addZeroPath {G : Type u} (grp : AbelianGroupData G)
    (a : G) : Path (grp.add a grp.zero) a :=
  Path.stepChain (grp.add_zero a)

/-- Path witness for right inverse. -/
noncomputable def AbelianGroupData.addNegPath {G : Type u} (grp : AbelianGroupData G)
    (a : G) : Path (grp.add a (grp.neg a)) grp.zero :=
  Path.stepChain (grp.add_neg a)

/-- Path witness for left inverse. -/
noncomputable def AbelianGroupData.negAddPath {G : Type u} (grp : AbelianGroupData G)
    (a : G) : Path (grp.add (grp.neg a) a) grp.zero :=
  Path.stepChain (grp.neg_add a)

/-- Step chain: a + b + (-b) = a. -/
noncomputable def AbelianGroupData.addCancelChain {G : Type u} (grp : AbelianGroupData G)
    (a b : G) :
    Path (grp.add (grp.add a b) (grp.neg b)) a :=
  Path.trans
    (Path.stepChain (grp.add_assoc a b (grp.neg b)))
    (Path.trans
      (Path.congrArg (grp.add a) (Path.stepChain (grp.add_neg b)))
      (Path.stepChain (grp.add_zero a)))

/-- The interchange law (a + b) + (c + d) = (a + c) + (b + d), from associativity and
commutativity. -/
theorem AbelianGroupData.interchange {G : Type u} (grp : AbelianGroupData G) (a b c d : G) :
    grp.add (grp.add a b) (grp.add c d) = grp.add (grp.add a c) (grp.add b d) := by
  rw [grp.add_assoc, ← grp.add_assoc b, grp.add_comm b c, grp.add_assoc c, ← grp.add_assoc a]

/-- Step chain: (a + b) + (c + d) = (a + c) + (b + d). -/
noncomputable def AbelianGroupData.interchangeChain {G : Type u} (grp : AbelianGroupData G)
    (a b c d : G) :
    Path (grp.add (grp.add a b) (grp.add c d))
         (grp.add (grp.add a c) (grp.add b d)) :=
  Path.trans (Path.stepChain (grp.add_assoc a b (grp.add c d)))
    (Path.trans
      (Path.congrArg (grp.add a)
        (Path.trans (Path.stepChain (grp.add_assoc b c d).symm)
          (Path.trans
            (Path.congrArg (fun x => grp.add x d) (Path.stepChain (grp.add_comm b c)))
            (Path.stepChain (grp.add_assoc c b d)))))
      (Path.stepChain (grp.add_assoc a c (grp.add b d)).symm))

/-- The data of an abelian group written additively. -/
def AbelianGroupData.ofAddCommGroup (G : Type u) [AddCommGroup G] : AbelianGroupData G where
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  add_assoc := _root_.add_assoc
  add_comm := _root_.add_comm
  zero_add := _root_.zero_add
  add_zero := _root_.add_zero
  add_neg := add_neg_cancel
  neg_add := neg_add_cancel

/-- The data of an abelian group written multiplicatively. -/
def AbelianGroupData.ofCommGroup (G : Type u) [CommGroup G] : AbelianGroupData G where
  zero := 1
  add := (· * ·)
  neg := (·⁻¹)
  add_assoc := mul_assoc
  add_comm := mul_comm
  zero_add := one_mul
  add_zero := mul_one
  add_neg := mul_inv_cancel
  neg_add := inv_mul_cancel

/-- Trivial abelian group on PUnit. -/
noncomputable def trivialAbelianGroup : AbelianGroupData PUnit where
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  add_assoc := by intros; rfl
  add_comm := by intros; rfl
  zero_add := by intros; rfl
  add_zero := by intros; rfl
  add_neg := by intros; rfl
  neg_add := by intros; rfl

/-! ## Homotopy Group Data -/

/-- An abelian group identified with the homotopy group π_n(X) at a base point. -/
structure HomotopyGroupData (X : Type u) [TopologicalSpace X] (n : Nat) where
  /-- Basepoint. -/
  basepoint : X
  /-- The group. -/
  piGroup : Type u
  /-- Its abelian group structure. -/
  abelian : AbelianGroupData piGroup
  /-- The identification with π_n(X). -/
  iso : piGroup → HomotopyGroup (Fin n) X basepoint
  /-- It is a bijection. -/
  iso_bijective : Function.Bijective iso
  /-- It respects the group structures, for n ≥ 1. -/
  iso_add : ∀ [Nonempty (Fin n)] (a b : piGroup), iso (abelian.add a b) = iso a * iso b

/-- The homotopy group in degree n + 2, which is abelian. -/
noncomputable def HomotopyGroupData.ofSpace (X : Type u) [TopologicalSpace X] (x : X) (n : Nat) :
    HomotopyGroupData X (n + 2) where
  basepoint := x
  piGroup := HomotopyGroup (Fin (n + 2)) X x
  abelian := .ofCommGroup _
  iso := fun a => a
  iso_bijective := Function.bijective_id
  iso_add := fun _ _ => rfl

/-- The class of the constant loop, the neutral element of π_n. -/
def piBase {X : Type u} [TopologicalSpace X] (n : Nat) (x : X) : HomotopyGroup (Fin n) X x :=
  Quotient.mk _ GenLoop.const

/-- A pointed space whose homotopy groups π_k are trivial for k < n.  For k = 0 this says that the
space is path connected.  (Most books call this (n-1)-connected.) -/
structure NConnected (X : Type u) [TopologicalSpace X] (n : Nat) where
  /-- Basepoint. -/
  base : X
  /-- The lower homotopy groups have one element. -/
  low_trivial : ∀ k, k < n → Subsingleton (HomotopyGroup (Fin k) X base)

/-- Below n every class is the class of the constant loop. -/
theorem NConnected.trivialLow {X : Type u} [TopologicalSpace X] {n : Nat}
    (C : NConnected X n) (k : Nat) (hk : k < n) (a : HomotopyGroup (Fin k) X C.base) :
    a = piBase k C.base :=
  (C.low_trivial k hk).elim _ _

/-- A one-point space is n-connected for all n. -/
def pointConnected (n : Nat) : NConnected PUnit.{u + 1} n where
  base := PUnit.unit
  low_trivial := fun _ _ => subsingleton_of_subsingleton _ _

/-- The circle is not such a space for n = 2, because its fundamental group is not trivial. -/
theorem circle_not_twoConnected : IsEmpty (NConnected Circle 2) :=
  ⟨fun C => circle_not_trivial_at C.base (C.low_trivial 1 (by decide))⟩

/-! ## Eilenberg-MacLane Space -/

/-- An Eilenberg-MacLane space K(G,n) for an abelian group G: a pointed space with π_n ≅ G and all
other homotopy groups trivial.  They are trivial at every point, which matters for n = 0, where the
space has one component for each element of G. -/
structure EMSpaceData (G : Type u) (n : Nat) where
  /-- Abelian group structure. -/
  abelian : AbelianGroupData G
  /-- The space K(G,n). -/
  space : Type u
  /-- Its topology. -/
  [top : TopologicalSpace space]
  /-- Basepoint. -/
  base : space
  /-- The map π_n(K(G,n)) → G. -/
  pi_n_iso : HomotopyGroup (Fin n) space base → G
  /-- It is a bijection. -/
  pi_n_bijective : Function.Bijective pi_n_iso
  /-- It maps the class of the constant loop to zero. -/
  pi_n_base : pi_n_iso (piBase n base) = abelian.zero
  /-- It respects the group structures, for n ≥ 1. -/
  pi_n_add : ∀ [Nonempty (Fin n)] (a b : HomotopyGroup (Fin n) space base),
    pi_n_iso (a * b) = abelian.add (pi_n_iso a) (pi_n_iso b)
  /-- The other homotopy groups are trivial. -/
  other_trivial : ∀ k, k ≠ n → ∀ x : space, Subsingleton (HomotopyGroup (Fin k) space x)

attribute [instance] EMSpaceData.top

/-- The homotopy groups of K(G,n) below n are trivial. -/
def EMSpaceData.connected {G : Type u} {n : Nat} (K : EMSpaceData G n) :
    NConnected K.space n where
  base := K.base
  low_trivial := fun k hk => K.other_trivial k (Nat.ne_of_lt hk) K.base

/-- Path witness for π_n at basepoint. -/
noncomputable def EMSpaceData.basePointPath {G : Type u} {n : Nat}
    (K : EMSpaceData G n) :
    Path (K.pi_n_iso (piBase n K.base)) K.abelian.zero :=
  Path.stepChain K.pi_n_base

/-- Path witness: the isomorphism π_n(K(G,n)) ≅ G respects the group operations. -/
noncomputable def EMSpaceData.isoAddChain {G : Type u} {n : Nat} [Nonempty (Fin n)]
    (K : EMSpaceData G n) (a b : HomotopyGroup (Fin n) K.space K.base) :
    Path (K.pi_n_iso (a * b)) (K.abelian.add (K.pi_n_iso a) (K.pi_n_iso b)) :=
  Path.stepChain (K.pi_n_add a b)

/-- A one-point space is a K(G,n) only if G has one element. -/
theorem EMSpaceData.subsingleton_group {G : Type u} {n : Nat} (K : EMSpaceData G n)
    [Subsingleton K.space] : Subsingleton G :=
  haveI := subsingleton_of_subsingleton (Fin n) K.base
  K.pi_n_bijective.2.subsingleton

/-- The point is a K(0,n). -/
def pointEM (n : Nat) : EMSpaceData PUnit.{u + 1} n where
  abelian := .ofAddCommGroup _
  space := PUnit
  base := PUnit.unit
  pi_n_iso := fun _ => PUnit.unit
  pi_n_bijective :=
    ⟨fun _ _ _ => (subsingleton_of_subsingleton (Fin n) PUnit.unit).elim _ _,
      fun _ => ⟨piBase n _, rfl⟩⟩
  pi_n_base := rfl
  pi_n_add := fun _ _ => rfl
  other_trivial := fun _ _ _ => subsingleton_of_subsingleton _ _

/-- An abelian group with the discrete topology is a K(G,0). -/
def discreteEM {G : Type u} (grp : AbelianGroupData G) : EMSpaceData G 0 :=
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  { abelian := grp
    space := G
    base := grp.zero
    pi_n_iso := Quotient.lift (fun p : GenLoop (Fin 0) G grp.zero => p isEmptyElim) (by
      rintro p q ⟨H⟩
      have h : Joined (p isEmptyElim) (q isEmptyElim) :=
        ⟨{ toFun := fun t => H (t, isEmptyElim)
           continuous_toFun := H.continuous.comp (by fun_prop)
           source' := H.apply_zero _
           target' := H.apply_one _ }⟩
      obtain ⟨γ⟩ := h
      have := PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
      rwa [γ.source, γ.target] at this)
    pi_n_bijective := by
      constructor
      · intro a b
        induction a using Quotient.inductionOn with
        | _ p =>
          induction b using Quotient.inductionOn with
          | _ q =>
            intro h
            refine _root_.congrArg _ (GenLoop.ext _ _ fun t => ?_)
            obtain rfl : t = isEmptyElim := Subsingleton.elim _ _
            exact h
      · intro g
        exact ⟨Quotient.mk _ ⟨ContinuousMap.const _ g, fun _ ⟨i, _⟩ => i.elim0⟩, rfl⟩
    pi_n_base := rfl
    pi_n_add := fun {h} _ _ => (h.elim fun i => i.elim0)
    other_trivial := fun k hk _ =>
      haveI : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
      subsingleton_of_discrete _ _ }

/-- The circle is a K(ℤ,1). -/
noncomputable def circleEM : EMSpaceData ℤ 1 where
  abelian := .ofAddCommGroup ℤ
  space := Circle
  base := 0
  pi_n_iso := fun a => (circleKSpace.iso a).toAdd
  pi_n_bijective := circleKSpace.iso.bijective
  pi_n_base := _root_.congrArg Multiplicative.toAdd
    ((_root_.congrArg circleKSpace.iso HomotopyGroup.one_def.symm).trans (map_one circleKSpace.iso))
  pi_n_add := fun a b => _root_.congrArg Multiplicative.toAdd (map_mul circleKSpace.iso a b)
  other_trivial := circle_trivial_at

/-- A homotopy group of K(G,n) with more than one element is the one in degree n. -/
theorem EMSpaceData.degree_unique {G : Type u} {n : Nat} (K : EMSpaceData G n) {k : Nat}
    {x : K.space} (h : ¬ Subsingleton (HomotopyGroup (Fin k) K.space x)) : k = n :=
  Classical.byContradiction fun hk => h (K.other_trivial k hk x)

/-! ## Loop Space Equivalence -/

/-- A homotopy equivalence ΩK(G,n+1) ≃ K(G,n), where Ω is the space of continuous loops at the base
point.  That one exists for each choice of the two spaces (of the homotopy type of a CW complex) is
a theorem not proved here. -/
structure LoopSpaceEM (G : Type u) (n : Nat) where
  /-- K(G,n+1). -/
  kn1 : EMSpaceData G (n + 1)
  /-- K(G,n). -/
  kn : EMSpaceData G n
  /-- Forward map: loops → K(G,n). -/
  loopToKn : C(_root_.Path kn1.base kn1.base, kn.space)
  /-- Backward map: K(G,n) → loops. -/
  knToLoop : C(kn.space, _root_.Path kn1.base kn1.base)
  /-- Forward ∘ backward is homotopic to the identity. -/
  forward_backward : (loopToKn.comp knToLoop).Homotopic (ContinuousMap.id _)
  /-- Backward ∘ forward is homotopic to the identity. -/
  backward_forward : (knToLoop.comp loopToKn).Homotopic (ContinuousMap.id _)

/-- The path component of a point. -/
def component {X : Type u} [TopologicalSpace X] (x : X) : ZerothHomotopy X :=
  Quotient.mk (pathSetoid X) x

/-- Homotopic maps send a point to the same path component. -/
theorem component_eq {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (h : f.Homotopic g) (x : X) : component (f x) = component (g x) := by
  obtain ⟨H⟩ := h
  exact Quotient.sound ⟨H.evalAt x⟩

/-- Path witness for forward-backward, on path components. -/
noncomputable def LoopSpaceEM.fbPath {G : Type u} {n : Nat}
    (L : LoopSpaceEM G n) (x : L.kn.space) :
    Path (component (L.loopToKn (L.knToLoop x))) (component x) :=
  Path.stepChain (component_eq L.forward_backward x)

/-- Path witness for backward-forward, on path components: the two loops are homotopic. -/
noncomputable def LoopSpaceEM.bfPath {G : Type u} {n : Nat}
    (L : LoopSpaceEM G n) (p : _root_.Path L.kn1.base L.kn1.base) :
    Path (component (L.knToLoop (L.loopToKn p))) (component p) :=
  Path.stepChain (component_eq L.backward_forward p)

/-- Step chain: going around twice stays in the same path component. -/
noncomputable def LoopSpaceEM.roundTripChain {G : Type u} {n : Nat}
    (L : LoopSpaceEM G n) (x : L.kn.space) :
    Path (component (L.loopToKn (L.knToLoop (L.loopToKn (L.knToLoop x)))))
         (component x) :=
  Path.trans (L.fbPath (L.loopToKn (L.knToLoop x))) (L.fbPath x)

/-- The point with its constant loop. -/
def pointLoopSpace (n : Nat) : LoopSpaceEM PUnit.{u + 1} n where
  kn1 := pointEM (n + 1)
  kn := pointEM n
  loopToKn := ContinuousMap.const _ PUnit.unit
  knToLoop := ContinuousMap.const _ (_root_.Path.refl _)
  forward_backward := .refl _
  backward_forward := by
    have : (ContinuousMap.const (pointEM.{u} n).space
        (_root_.Path.refl (pointEM.{u} (n + 1)).base)).comp
          (ContinuousMap.const _ PUnit.unit) = ContinuousMap.id _ :=
      ContinuousMap.ext fun _ => _root_.Path.ext (funext fun _ => rfl)
    rw [this]

/-! ## Postnikov Stages -/

/-- The n-th Postnikov section X⟨n⟩ of a space X: a map to a space with trivial homotopy groups
above n that is an isomorphism on homotopy groups up to n. -/
structure PostnikovStageData (X : Type u) [TopologicalSpace X] (n : Nat) where
  /-- The n-th Postnikov section X⟨n⟩. -/
  stage : Type u
  /-- Its topology. -/
  [top : TopologicalSpace stage]
  /-- Basepoint. -/
  base : stage
  /-- Truncation map X → X⟨n⟩. -/
  truncation : C(X, stage)
  /-- The base point is the image of a point of X. -/
  truncation_base : ∃ x : X, truncation x = base
  /-- π_k(X) → π_k(X⟨n⟩) is a bijection for k ≤ n, at every point of X. -/
  pi_iso_low : ∀ k, k ≤ n → ∀ x : X,
    Function.Bijective (piMap (Fin k) truncation (rfl : truncation x = truncation x))
  /-- π_k(X⟨n⟩) = 0 for k > n, at every point. -/
  pi_trivial_high : ∀ k, k > n → ∀ y : stage, Subsingleton (HomotopyGroup (Fin k) stage y)

attribute [instance] PostnikovStageData.top

section PostnikovStages

variable {X : Type u} [TopologicalSpace X] {n : Nat}

/-- Up to n, each class of the stage at the image of `x` comes from exactly one class of X. -/
theorem PostnikovStageData.lowIsoEq (P : PostnikovStageData X n) (k : Nat) (hk : k ≤ n) (x : X)
    (b : HomotopyGroup (Fin k) P.stage (P.truncation x)) :
    ∃! a : HomotopyGroup (Fin k) X x, piMap (Fin k) P.truncation rfl a = b :=
  (P.pi_iso_low k hk x).existsUnique b

/-- Above n, every class of the stage is the class of the constant loop. -/
theorem PostnikovStageData.highTrivialEq (P : PostnikovStageData X n) (k : Nat) (hk : k > n)
    (y : P.stage) (a : HomotopyGroup (Fin k) P.stage y) : a = piBase k y :=
  (P.pi_trivial_high k hk y).elim _ _

/-- Every point of the stage can be joined to a point of the image of X. -/
theorem PostnikovStageData.onto (P : PostnikovStageData X n) (y : P.stage) :
    ∃ x : X, Joined (P.truncation x) y := by
  obtain ⟨x₀, _⟩ := P.truncation_base
  obtain ⟨a, ha⟩ := (P.pi_iso_low 0 (Nat.zero_le n) x₀).2
    (Quotient.mk _ ⟨ContinuousMap.const _ y, fun _ ⟨i, _⟩ => i.elim0⟩)
  induction a using Quotient.inductionOn with
  | _ p =>
    obtain ⟨H⟩ := Quotient.exact ha
    exact ⟨p isEmptyElim, ⟨{ toFun := fun t => H (t, isEmptyElim)
                             continuous_toFun := H.continuous.comp (by fun_prop)
                             source' := H.apply_zero _
                             target' := H.apply_one _ }⟩⟩

/-- A space without homotopy groups above n is its own n-th Postnikov section. -/
def PostnikovStageData.self (x : X)
    (h : ∀ k, k > n → ∀ y : X, Subsingleton (HomotopyGroup (Fin k) X y)) :
    PostnikovStageData X n where
  stage := X
  base := x
  truncation := ContinuousMap.id X
  truncation_base := ⟨x, rfl⟩
  pi_iso_low := fun k _ y => (IsWeakEquiv.id X).bijective k y
  pi_trivial_high := h

/-- A stage forgets every nontrivial group above its degree: if k > n and π_k(X) has more than
one element, the truncation map is not a bijection on π_k. -/
theorem PostnikovStageData.no_iso_above (P : PostnikovStageData X n) {k : Nat} (hk : k > n)
    {x : X} (h : ¬ Subsingleton (HomotopyGroup (Fin k) X x)) :
    ¬ Function.Bijective (piMap (Fin k) P.truncation (rfl : P.truncation x = _)) := fun hb =>
  haveI := P.pi_trivial_high k hk (P.truncation x)
  h hb.1.subsingleton

/-- More generally, there is no bijection at all between π_k(X) and π_k of the stage. -/
theorem PostnikovStageData.no_equiv_above (P : PostnikovStageData X n) {k : Nat} (hk : k > n)
    {x : X} (h : ¬ Subsingleton (HomotopyGroup (Fin k) X x)) :
    ¬ Nonempty (HomotopyGroup (Fin k) X x ≃
      HomotopyGroup (Fin k) P.stage (P.truncation x)) := fun ⟨e⟩ =>
  haveI := P.pi_trivial_high k hk (P.truncation x)
  h e.injective.subsingleton

end PostnikovStages

/-- A first Postnikov section of the circle has more than one point, because it has the same
fundamental group. -/
theorem circle_stage_not_subsingleton (P : PostnikovStageData Circle 1) :
    ¬ Subsingleton P.stage := by
  intro h
  have := subsingleton_of_subsingleton (Fin 1) (P.truncation 0)
  exact circle_not_trivial (P.pi_iso_low 1 le_rfl 0).1.subsingleton

/-! ## Postnikov Tower -/

/-- A Postnikov tower: the Postnikov sections of X with maps X⟨n+1⟩ → X⟨n⟩ under X.  The connecting
maps are not required to be fibrations. -/
structure PostnikovTowerData (X : Type u) [TopologicalSpace X] where
  /-- The Postnikov sections. -/
  sections : ∀ n : Nat, PostnikovStageData X n
  /-- Connecting maps X⟨n+1⟩ → X⟨n⟩. -/
  connecting : ∀ n : Nat, C((sections (n + 1)).stage, (sections n).stage)
  /-- Connecting maps preserve basepoint. -/
  connecting_base : ∀ n, connecting n (sections (n + 1)).base = (sections n).base
  /-- Compatibility: connecting ∘ truncation_{n+1} = truncation_n. -/
  compat : ∀ n x, connecting n ((sections (n + 1)).truncation x) = (sections n).truncation x

section PostnikovTowers

variable {X : Type u} [TopologicalSpace X]

/-- The space X⟨n⟩. -/
abbrev PostnikovTowerData.stages (T : PostnikovTowerData X) (n : Nat) : Type u :=
  (T.sections n).stage

/-- The base point of X⟨n⟩. -/
def PostnikovTowerData.bases (T : PostnikovTowerData X) (n : Nat) : T.stages n :=
  (T.sections n).base

/-- The truncation map X → X⟨n⟩. -/
def PostnikovTowerData.truncation (T : PostnikovTowerData X) (n : Nat) : C(X, T.stages n) :=
  (T.sections n).truncation

/-- The connecting map X⟨n+1⟩ → X⟨n⟩ is bijective on π_k for k ≤ n, at the images of points of X. -/
theorem PostnikovTowerData.connecting_bijective (T : PostnikovTowerData X) (n k : Nat) (hk : k ≤ n)
    (x : X) :
    Function.Bijective (piMap (Fin k) (T.connecting n)
      (rfl : T.connecting n (T.truncation (n + 1) x) = _)) := by
  refine bijective_of_comp (T.connecting n) (T.truncation (n + 1)) x
    ((T.sections (n + 1)).pi_iso_low k (Nat.le_succ_of_le hk) x) ?_
  have h : (T.connecting n).comp (T.truncation (n + 1)) = T.truncation n :=
    ContinuousMap.ext (T.compat n)
  rw [h]
  exact (T.sections n).pi_iso_low k hk x

/-- If π_{n+1}(X) has more than one element, the connecting map X⟨n+1⟩ → X⟨n⟩ is not a bijection
on π_{n+1}. -/
theorem PostnikovTowerData.no_iso_lower_upper (T : PostnikovTowerData X) (n : Nat) {x : X}
    (h : ¬ Subsingleton (HomotopyGroup (Fin (n + 1)) X x)) :
    ¬ Function.Bijective (piMap (Fin (n + 1)) (T.connecting n)
      (rfl : T.connecting n (T.truncation (n + 1) x) = _)) := fun hb =>
  haveI := (T.sections n).pi_trivial_high (n + 1) (Nat.lt_succ_self n)
    (T.connecting n (T.truncation (n + 1) x))
  haveI : Subsingleton (HomotopyGroup (Fin (n + 1)) (T.sections (n + 1)).stage
      ((T.sections (n + 1)).truncation x)) := hb.1.subsingleton
  h ((T.sections (n + 1)).pi_iso_low (n + 1) le_rfl x).1.subsingleton

/-- If π_{n+1}(X) has more than one element, there is no bijection at all between π_{n+1} of
X⟨n+1⟩ and of X⟨n⟩. -/
theorem PostnikovTowerData.no_equiv_lower_upper (T : PostnikovTowerData X) (n : Nat) {x : X}
    (h : ¬ Subsingleton (HomotopyGroup (Fin (n + 1)) X x)) :
    ¬ Nonempty (HomotopyGroup (Fin (n + 1)) (T.stages (n + 1)) (T.truncation (n + 1) x) ≃
      HomotopyGroup (Fin (n + 1)) (T.stages n)
        (T.connecting n (T.truncation (n + 1) x))) := fun ⟨e⟩ =>
  haveI := (T.sections n).pi_trivial_high (n + 1) (Nat.lt_succ_self n)
    (T.connecting n (T.truncation (n + 1) x))
  haveI : Subsingleton (HomotopyGroup (Fin (n + 1)) (T.sections (n + 1)).stage
      ((T.sections (n + 1)).truncation x)) := e.injective.subsingleton
  h ((T.sections (n + 1)).pi_iso_low (n + 1) le_rfl x).1.subsingleton

/-- Path witness for basepoint compatibility. -/
noncomputable def PostnikovTowerData.baseCompatPath (T : PostnikovTowerData X)
    (n : Nat) :
    Path (T.connecting n (T.bases (n + 1))) (T.bases n) :=
  Path.stepChain (T.connecting_base n)

/-- Path witness for truncation compatibility. -/
noncomputable def PostnikovTowerData.truncCompatPath (T : PostnikovTowerData X)
    (n : Nat) (x : X) :
    Path (T.connecting n (T.truncation (n + 1) x)) (T.truncation n x) :=
  Path.stepChain (T.compat n x)

/-- Step chain: double connecting maps are compatible. -/
noncomputable def PostnikovTowerData.doubleConnectingChain
    (T : PostnikovTowerData X) (n : Nat) (x : X) :
    Path (T.connecting n (T.connecting (n + 1) (T.truncation (n + 2) x)))
         (T.truncation n x) :=
  Path.trans
    (Path.congrArg (T.connecting n) (Path.stepChain (T.compat (n + 1) x)))
    (Path.stepChain (T.compat n x))

/-- Triple connecting chain. -/
noncomputable def PostnikovTowerData.tripleConnectingChain
    (T : PostnikovTowerData X) (n : Nat) (x : X) :
    Path (T.connecting n (T.connecting (n + 1)
      (T.connecting (n + 2) (T.truncation (n + 3) x))))
         (T.truncation n x) :=
  Path.trans
    (Path.congrArg (T.connecting n)
      (Path.trans
        (Path.congrArg (T.connecting (n + 1)) (Path.stepChain (T.compat (n + 2) x)))
        (Path.stepChain (T.compat (n + 1) x))))
    (Path.stepChain (T.compat n x))

/-- A space whose homotopy groups in positive degrees are trivial has the constant tower.  Discrete
spaces are examples. -/
def PostnikovTowerData.constant (x : X)
    (h : ∀ k, k > 0 → ∀ y : X, Subsingleton (HomotopyGroup (Fin k) X y)) :
    PostnikovTowerData X where
  sections := fun _ => .self x fun k hk => h k (Nat.zero_lt_of_lt hk)
  connecting := fun _ => ContinuousMap.id X
  connecting_base := fun _ => rfl
  compat := fun _ _ => rfl

/-- The Postnikov tower of a discrete space. -/
def PostnikovTowerData.discrete [DiscreteTopology X] (x : X) : PostnikovTowerData X :=
  .constant x fun k hk y =>
    haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    subsingleton_of_discrete _ y

end PostnikovTowers

/-! ## K-Invariants -/

section HomotopyFibre

variable {E B K : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace K]

/-- The homotopy fibre of a map over a point: a point of the source with a path from its image to
the given point. -/
def HomotopyFibre (k : C(B, K)) (z : K) : Type u :=
  {p : B × C(unitInterval, K) // p.2 0 = k p.1 ∧ p.2 1 = z}

instance (k : C(B, K)) (z : K) : TopologicalSpace (HomotopyFibre k z) :=
  instTopologicalSpaceSubtype

/-- A map `f` together with a homotopy from `k ∘ f` to a constant map gives a map to the homotopy
fibre of `k`. -/
def toHomotopyFibre {k : C(B, K)} {z : K} (f : C(E, B))
    (H : ContinuousMap.Homotopy (k.comp f) (ContinuousMap.const E z)) :
    C(E, HomotopyFibre k z) where
  toFun e := ⟨(f e, (H.toContinuousMap.comp ContinuousMap.prodSwap).curry e),
    H.apply_zero e, H.apply_one e⟩
  continuous_toFun := Continuous.subtype_mk
    (f.continuous.prodMk (H.toContinuousMap.comp ContinuousMap.prodSwap).curry.continuous) _

end HomotopyFibre

/-- The k-invariant that builds X⟨n+1⟩ from X⟨n⟩: a map X⟨n⟩ → K(π_{n+1}(X), n+2), that is, a
representative of a class in H^{n+2}(X⟨n⟩; π_{n+1}(X)), whose homotopy fibre is X⟨n+1⟩.  For a
connected simple space such maps exist for a suitable choice of the stages; that is not proved
here. -/
structure KInvariantData (X : Type u) [TopologicalSpace X] (n : Nat) where
  /-- The n-th Postnikov stage. -/
  stage_n : PostnikovStageData X n
  /-- The (n+1)-th Postnikov stage. -/
  stage_n1 : PostnikovStageData X (n + 1)
  /-- The connecting map. -/
  connecting : C(stage_n1.stage, stage_n.stage)
  /-- The connecting map is a map under X. -/
  compat : ∀ x, connecting (stage_n1.truncation x) = stage_n.truncation x
  /-- A point of X. -/
  point : X
  /-- The coefficient group. -/
  pi_group : Type u
  /-- The space K(π_{n+1}(X), n+2), with the group structure. -/
  target : EMSpaceData pi_group (n + 2)
  /-- The identification of the coefficients with π_{n+1}(X). -/
  pi_iso : HomotopyGroup (Fin (n + 1)) X point → pi_group
  /-- It is a bijection. -/
  pi_bijective : Function.Bijective pi_iso
  /-- It respects the group structures. -/
  pi_add : ∀ a b, pi_iso (a * b) = target.abelian.add (pi_iso a) (pi_iso b)
  /-- The k-invariant. -/
  k_class : C(stage_n.stage, target.space)
  /-- It preserves the base point. -/
  k_class_base : k_class stage_n.base = target.base
  /-- On X⟨n+1⟩ the k-invariant is null-homotopic. -/
  k_obstruction : ContinuousMap.Homotopy (k_class.comp connecting)
    (ContinuousMap.const _ target.base)
  /-- X⟨n+1⟩ is the homotopy fibre of the k-invariant. -/
  k_fibre : IsWeakEquiv (toHomotopyFibre connecting k_obstruction)

section KInvariants

variable {X : Type u} [TopologicalSpace X] {n : Nat}

/-- Abelian structure on the coefficient group. -/
def KInvariantData.abelian (K : KInvariantData X n) : AbelianGroupData K.pi_group :=
  K.target.abelian

/-- The k-invariant at the basepoint. -/
theorem KInvariantData.basepointEq (K : KInvariantData X n) :
    K.k_class K.stage_n.base = K.target.base :=
  K.k_class_base

/-- The k-invariant sends the image of each point of X to the path component of the base point. -/
theorem KInvariantData.joined (K : KInvariantData X n) (x : X) :
    Joined (K.k_class (K.stage_n.truncation x)) K.target.base := by
  rw [← K.compat x]
  exact ⟨K.k_obstruction.evalAt (K.stage_n1.truncation x)⟩

/-- A map between nonempty spaces with at most one point is a weak equivalence. -/
theorem isWeakEquiv_of_subsingleton {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    [Subsingleton Y] [Subsingleton Z] (y : Y) (f : C(Y, Z)) : IsWeakEquiv f where
  onto := fun z => ⟨y, by rw [Subsingleton.elim (f y) z]⟩
  bijective := fun k x =>
    haveI := subsingleton_of_subsingleton (Fin k) x
    haveI := subsingleton_of_subsingleton (Fin k) (f x)
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨piBase k x, Subsingleton.elim _ _⟩⟩

/-- The homotopy fibre of a map between spaces with at most one point has at most one point. -/
instance {B K : Type u} [TopologicalSpace B] [TopologicalSpace K] [Subsingleton B]
    [Subsingleton K] (k : C(B, K)) (z : K) : Subsingleton (HomotopyFibre k z) :=
  ⟨fun _ _ => Subtype.ext (Prod.ext (Subsingleton.elim _ _)
    (ContinuousMap.ext fun _ => Subsingleton.elim _ _))⟩

/-- If all three spaces have at most one point, a map to the homotopy fibre is a weak
equivalence. -/
theorem isWeakEquiv_toHomotopyFibre {E B K : Type u} [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace K] [Subsingleton E] [Subsingleton B] [Subsingleton K] (e : E) {k : C(B, K)}
    {z : K} (f : C(E, B)) (H : ContinuousMap.Homotopy (k.comp f) (ContinuousMap.const E z)) :
    IsWeakEquiv (toHomotopyFibre f H) :=
  isWeakEquiv_of_subsingleton e _

/-- The k-invariants of the point. -/
def pointKInvariant (n : Nat) : KInvariantData PUnit.{u + 1} n where
  stage_n := .self PUnit.unit fun _ _ _ => subsingleton_of_subsingleton _ _
  stage_n1 := .self PUnit.unit fun _ _ _ => subsingleton_of_subsingleton _ _
  connecting := ContinuousMap.id _
  compat := fun _ => rfl
  point := PUnit.unit
  pi_group := PUnit
  target := pointEM (n + 2)
  pi_iso := fun _ => PUnit.unit
  pi_bijective :=
    ⟨fun _ _ _ => (subsingleton_of_subsingleton (Fin (n + 1)) PUnit.unit).elim _ _,
      fun _ => ⟨piBase _ _, rfl⟩⟩
  pi_add := fun _ _ => rfl
  k_class := ContinuousMap.const _ PUnit.unit
  k_class_base := rfl
  k_obstruction := ContinuousMap.Homotopy.refl _
  k_fibre :=
    @isWeakEquiv_toHomotopyFibre PUnit PUnit PUnit _ _ _ _ _ _ PUnit.unit _ _ _ _

end KInvariants

/-! ## Truncation Maps -/

/-- A continuous map with a map of Postnikov sections that commutes with the truncations. -/
structure TruncationMap (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] (n : Nat) where
  /-- Postnikov stage for X. -/
  stageX : PostnikovStageData X n
  /-- Postnikov stage for Y. -/
  stageY : PostnikovStageData Y n
  /-- The underlying map. -/
  map : C(X, Y)
  /-- Induced map on stages. -/
  stageMap : C(stageX.stage, stageY.stage)
  /-- Naturality: stageMap ∘ truncation_X = truncation_Y ∘ map. -/
  naturality : ∀ x, stageMap (stageX.truncation x) = stageY.truncation (map x)

/-- Path witness for truncation naturality. -/
noncomputable def TruncationMap.naturalityPath {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {n : Nat} (T : TruncationMap X Y n) (x : X) :
    Path (T.stageMap (T.stageX.truncation x)) (T.stageY.truncation (T.map x)) :=
  Path.stepChain (T.naturality x)

/-- Step chain: equal points have equal images in the stage of Y. -/
noncomputable def TruncationMap.compNaturalityPath {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {n : Nat} (T : TruncationMap X Y n) (x₁ x₂ : X)
    (hx : x₁ = x₂) :
    Path (T.stageMap (T.stageX.truncation x₁)) (T.stageMap (T.stageX.truncation x₂)) :=
  Path.congrArg (T.stageMap ∘ T.stageX.truncation) (Path.stepChain hx)

/-! ## Whitehead Tower (dual) -/

/-- A Whitehead tower of X: spaces over X, where the n-th has trivial homotopy groups up to n and
the homotopy groups of X, at the image of its base point, above n.  The maps are not required to be
fibrations. -/
structure WhiteheadTowerData (X : Type u) [TopologicalSpace X] where
  /-- The n-connected cover X⟨n⟩. -/
  covers : Nat → Type u
  /-- Its topology. -/
  [top : ∀ k, TopologicalSpace (covers k)]
  /-- Basepoints. -/
  bases : (k : Nat) → covers k
  /-- The map to X. -/
  toSpace : (k : Nat) → C(covers k, X)
  /-- Connecting maps X⟨k+1⟩ → X⟨k⟩. -/
  connecting : (k : Nat) → C(covers (k + 1), covers k)
  /-- Connecting maps preserve basepoint. -/
  connecting_base : ∀ k, connecting k (bases (k + 1)) = bases k
  /-- Connecting maps are maps over X. -/
  compat : ∀ k y, toSpace k (connecting k y) = toSpace (k + 1) y
  /-- The homotopy groups up to n are trivial. -/
  pi_trivial_low : ∀ n k, k ≤ n → Subsingleton (HomotopyGroup (Fin k) (covers n) (bases n))
  /-- Above n the map to X is an isomorphism on homotopy groups. -/
  pi_iso_high : ∀ n k, k > n →
    Function.Bijective (piMap (Fin k) (toSpace n) (rfl : toSpace n (bases n) = _))

attribute [instance] WhiteheadTowerData.top

section WhiteheadTowers

variable {X : Type u} [TopologicalSpace X]

/-- The n-th cover is n-connected in the usual sense. -/
def WhiteheadTowerData.connected (W : WhiteheadTowerData X) (n : Nat) :
    NConnected (W.covers n) (n + 1) where
  base := W.bases n
  low_trivial := fun k hk => W.pi_trivial_low n k (Nat.le_of_lt_succ hk)

/-- The connecting map X⟨n+1⟩ → X⟨n⟩ is bijective on π_k for k > n + 1. -/
theorem WhiteheadTowerData.connecting_bijective (W : WhiteheadTowerData X) (n k : Nat)
    (hk : k > n + 1) :
    Function.Bijective (piMap (Fin k) (W.connecting n) (W.connecting_base n)) := by
  have h₁ : (W.toSpace n).comp (W.connecting n) = W.toSpace (n + 1) :=
    ContinuousMap.ext (W.compat n)
  have h₂ : W.toSpace (n + 1) (W.bases (n + 1)) = W.toSpace n (W.bases n) := by
    rw [← W.compat, W.connecting_base]
  have h₃ : piMap (Fin k) (W.toSpace (n + 1)) h₂ =
      piMap (Fin k) (W.toSpace n) (rfl : W.toSpace n (W.bases n) = _) ∘
        piMap (Fin k) (W.connecting n) (W.connecting_base n) :=
    funext fun a => (congrFun (piMap_congr h₁.symm h₂ _) a).trans
      (piMap_comp (W.toSpace n) (W.connecting n) (W.connecting_base n) rfl a)
  have h₄ := (bijective_piMap_iff (N := Fin k) (W.toSpace (n + 1)) h₂).2
    (W.pi_iso_high (n + 1) k hk)
  rw [h₃] at h₄
  exact (Function.Bijective.of_comp_iff' (W.pi_iso_high n k (Nat.lt_of_succ_lt hk)) _).1 h₄

/-- Path witness for Whitehead tower basepoint compatibility. -/
noncomputable def WhiteheadTowerData.baseCompatPath
    (W : WhiteheadTowerData X) (n : Nat) :
    Path (W.connecting n (W.bases (n + 1))) (W.bases n) :=
  Path.stepChain (W.connecting_base n)

/-- Step chain: double connecting in Whitehead tower. -/
noncomputable def WhiteheadTowerData.doubleConnectChain
    (W : WhiteheadTowerData X) (n : Nat) :
    Path (W.connecting n (W.connecting (n + 1) (W.bases (n + 2))))
         (W.bases n) :=
  Path.trans
    (Path.congrArg (W.connecting n) (Path.stepChain (W.connecting_base (n + 1))))
    (Path.stepChain (W.connecting_base n))

/-- A space whose homotopy groups in positive degrees are trivial has a Whitehead tower of
points. -/
def WhiteheadTowerData.points (x : X)
    (h : ∀ k, k > 0 → Subsingleton (HomotopyGroup (Fin k) X x)) : WhiteheadTowerData X where
  covers := fun _ => PUnit
  bases := fun _ => PUnit.unit
  toSpace := fun _ => ContinuousMap.const _ x
  connecting := fun _ => ContinuousMap.id _
  connecting_base := fun _ => rfl
  compat := fun _ _ => rfl
  pi_trivial_low := fun _ _ _ => subsingleton_of_subsingleton _ _
  pi_iso_high := fun _ k hk =>
    haveI := h k (Nat.zero_lt_of_lt hk)
    haveI := subsingleton_of_subsingleton (Fin k) PUnit.unit.{u + 1}
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun b => ⟨piBase k _,
      (h k (Nat.zero_lt_of_lt hk)).elim _ b⟩⟩

end WhiteheadTowers

/-! ## Homology of K(G,n) -/

/-- Homology of an Eilenberg-MacLane space, for n ≥ 1.  The homology groups are recorded as abelian
groups; they are not computed from the space.  The conditions are those that Hurewicz's theorem
gives: H_n ≅ G and H_k = 0 for 0 < k < n. -/
structure EMHomologyData (G : Type u) (n : Nat) where
  /-- K(G,n) data. -/
  kgn : EMSpaceData G n
  /-- The degree is positive.  (H_0 of K(G,0) is the free abelian group on G, not G.) -/
  pos : 0 < n
  /-- Homology groups H_k(K(G,n)). -/
  homology : Nat → Type u
  /-- Their group structures. -/
  homologyGroup : ∀ k, AbelianGroupData (homology k)
  /-- The map H_n(K(G,n)) → G. -/
  fundamental_class : homology n → G
  /-- It is a homomorphism. -/
  fund_add : ∀ a b, fundamental_class ((homologyGroup n).add a b) =
    kgn.abelian.add (fundamental_class a) (fundamental_class b)
  /-- It is a bijection. -/
  fund_iso : ∀ g : G, ∃! h, fundamental_class h = g
  /-- The groups between 0 and n are trivial. -/
  low_trivial : ∀ k, 0 < k → k < n → Subsingleton (homology k)

/-- Each element of G is the image of exactly one class in H_n. -/
theorem EMHomologyData.fundExists {G : Type u} {n : Nat}
    (H : EMHomologyData G n) (g : G) :
    ∃! h, H.fundamental_class h = g :=
  H.fund_iso g

end EilenbergMacLanePostnikov
end Topology
end Path
end ComputationalPaths
