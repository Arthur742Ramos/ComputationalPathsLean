/-
# Eilenberg-MacLane spaces K(G,n)

This module is about types with a basepoint whose `n`-th group `PiN n`, built from computational
paths, is in bijection with `G`.  Every group `PiN k` has one element
(`HigherHomotopy.piN_eq_basepoint`).  So the other groups of such a type are trivial, as they
should be for a K(G,n) (`kSpace_other_trivial`), but `G` has one element as well
(`kSpace_group_eq`): this notion contains only the case of the trivial group.

For groups with more than one element use `TopologicalKSpace` in
`ComputationalPaths.Path.Homotopy.TopologicalHomotopyGroups`, which is about topological spaces and
asks for an isomorphism of groups.  There `circleKSpace` shows that the circle is a K(ℤ,1).

## Key Results

- `KSpace`: a type with a basepoint and a bijection between `PiN n` and `G`.
- `kSpace_group_eq`, `kSpace_other_trivial`, `kSpace_nonempty_iff`: which groups occur.
- `kSpaceUniqueUpToHomotopy`: the `n`-th groups of two such types are in bijection.  No map
  between the types is given.
- `KOneSpace`: K(G,1) specialization and compatibility aliases.

## References

- Hatcher, *Algebraic Topology*, Section 1.3
- HoTT Book, Chapter 8
-/

import ComputationalPaths.Path.Homotopy.HigherHomotopy
import ComputationalPaths.Path.Homotopy.FundamentalGroup
import ComputationalPaths.Path.Rewrite.SimpleEquiv
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths
namespace Path
namespace EilenbergMacLane

universe u

/-! ## Definition -/

/-- A type with basepoint and a bijection between `PiN n` and `G`.  Because `PiN n` has one
element, `G` has one element too, see `kSpace_group_eq`. -/
structure KSpace (G : Type u) (n : Nat) : Type (u + 3) where
  /-- Underlying space. -/
  carrier : Type u
  /-- Chosen basepoint. -/
  base : carrier
  /-- Identification of πₙ with G. -/
  piNEquiv : SimpleEquiv (HigherHomotopy.PiN n carrier base) G

/-- K(G,1) as a specialization of K(G,n). -/
abbrev KOneSpace (G : Type u) : Type (u + 3) :=
  KSpace G 1

/-- The π₁ equivalence for a K(G,1) space. -/
noncomputable abbrev KOneSpace.piOneEquiv {G : Type u} (X : KOneSpace G) :
    SimpleEquiv (HigherHomotopy.PiN 1 X.carrier X.base) G :=
  X.piNEquiv

/-- The group of a `KSpace` has one element. -/
theorem kSpace_group_eq {G : Type u} {n : Nat} (X : KSpace G n) (g h : G) : g = h := by
  rw [← X.piNEquiv.right_inv g, ← X.piNEquiv.right_inv h,
    HigherHomotopy.piN_eq_basepoint n (X.piNEquiv.invFun g),
    HigherHomotopy.piN_eq_basepoint n (X.piNEquiv.invFun h)]

/-- The groups of a `KSpace` in the other degrees are trivial. -/
theorem kSpace_other_trivial {G : Type u} {n : Nat} (X : KSpace G n) (k : Nat) (_h : k ≠ n)
    (x y : HigherHomotopy.PiN k X.carrier X.base) : x = y :=
  (HigherHomotopy.piN_eq_basepoint k x).trans (HigherHomotopy.piN_eq_basepoint k y).symm

/-- There is a `KSpace G n` exactly if `G` has exactly one element.  In particular there is none
for the integers. -/
theorem kSpace_nonempty_iff {G : Type u} {n : Nat} :
    Nonempty (KSpace G n) ↔ ∃ g : G, ∀ h : G, h = g := by
  constructor
  · rintro ⟨X⟩
    exact ⟨X.piNEquiv.toFun (HigherHomotopy.piNBasepoint n X.carrier X.base),
      fun h => kSpace_group_eq X h _⟩
  · rintro ⟨g, hg⟩
    exact ⟨{ carrier := G
             base := g
             piNEquiv :=
               { toFun := fun _ => g
                 invFun := fun _ => HigherHomotopy.piNBasepoint n G g
                 left_inv := fun x => (HigherHomotopy.piN_eq_basepoint n x).symm
                 right_inv := fun h => (hg h).symm } }⟩

/-! ## Comparison of the n-th groups -/

/-- A bijection between the `n`-th groups of two `KSpace`s.  This is not a homotopy
equivalence, since it contains no map between the types. -/
abbrev KSpaceHomotopy {G : Type u} {n : Nat} (X Y : KSpace G n) : Type (max 0 (u + 2)) :=
  SimpleEquiv
    (HigherHomotopy.PiN n X.carrier X.base)
    (HigherHomotopy.PiN n Y.carrier Y.base)

/-- The `n`-th groups of two `KSpace`s for the same `G` are in bijection, through `G`.  The
classical theorem that two CW complexes of type K(G,n) are homotopy equivalent is not proved. -/
noncomputable def kSpaceUniqueUpToHomotopy {G : Type u} {n : Nat} (X Y : KSpace G n) :
    KSpaceHomotopy X Y :=
  X.piNEquiv.comp Y.piNEquiv.symm

/-- A bijection between the first groups of two `KOneSpace`s. -/
abbrev KOneHomotopy {G : Type u} (X Y : KOneSpace G) : Type (max 0 (u + 2)) :=
  KSpaceHomotopy X Y

/-- The first groups of two `KOneSpace`s for the same `G` are in bijection. -/
noncomputable abbrev kOneUniqueUpToHomotopy {G : Type u} (X Y : KOneSpace G) :
    KOneHomotopy X Y :=
  kSpaceUniqueUpToHomotopy X Y

/-! ## Summary -/

/-! ## Theorems -/

/-- A KSpace has a carrier type. -/
theorem kSpace_carrier_type {G : Type u} {n : Nat} (X : KSpace G n) :
    Nonempty X.carrier :=
  ⟨X.base⟩

/-- Every homotopy class is recovered by applying the inverse to its forward
image under the πₙ equivalence. -/
theorem kSpace_piN_forward {G : Type u} {n : Nat} (X : KSpace G n)
    (x : HigherHomotopy.PiN n X.carrier X.base) :
    ∃ y : G, X.piNEquiv.invFun y = x :=
  ⟨X.piNEquiv.toFun x, X.piNEquiv.left_inv x⟩

/-- Path witness for recovery after applying the forward map of the πₙ
equivalence. -/
noncomputable def kSpace_piN_forward_path {G : Type u} {n : Nat} (X : KSpace G n)
    (x : HigherHomotopy.PiN n X.carrier X.base) :
    Path (X.piNEquiv.invFun (X.piNEquiv.toFun x)) x :=
  Path.stepChain (X.piNEquiv.left_inv x)

/-- The piN equivalence round-trips on the left. -/
theorem kSpace_piN_left_inv {G : Type u} {n : Nat} (X : KSpace G n)
    (x : HigherHomotopy.PiN n X.carrier X.base) :
    X.piNEquiv.invFun (X.piNEquiv.toFun x) = x :=
  X.piNEquiv.left_inv x

/-- Path witness for the left round-trip of the πₙ equivalence. -/
noncomputable def kSpace_piN_left_inv_path {G : Type u} {n : Nat} (X : KSpace G n)
    (x : HigherHomotopy.PiN n X.carrier X.base) :
    Path (X.piNEquiv.invFun (X.piNEquiv.toFun x)) x :=
  Path.stepChain (kSpace_piN_left_inv X x)

/-- The piN equivalence round-trips on the right. -/
theorem kSpace_piN_right_inv {G : Type u} {n : Nat} (X : KSpace G n)
    (y : G) :
    X.piNEquiv.toFun (X.piNEquiv.invFun y) = y :=
  X.piNEquiv.right_inv y

/-- Path witness for the right round-trip of the πₙ equivalence. -/
noncomputable def kSpace_piN_right_inv_path {G : Type u} {n : Nat} (X : KSpace G n)
    (y : G) :
    Path (X.piNEquiv.toFun (X.piNEquiv.invFun y)) y :=
  Path.stepChain (kSpace_piN_right_inv X y)

/-- The uniqueness equivalence is reflexive when the spaces coincide. -/
theorem kSpace_unique_self {G : Type u} {n : Nat} (X : KSpace G n)
    (x : HigherHomotopy.PiN n X.carrier X.base) :
    (kSpaceUniqueUpToHomotopy X X).toFun x = x := by
  simp [kSpaceUniqueUpToHomotopy, SimpleEquiv.comp, SimpleEquiv.symm]
  exact X.piNEquiv.left_inv x

/-- Path witness for reflexivity of the uniqueness equivalence. -/
noncomputable def kSpace_unique_self_path {G : Type u} {n : Nat} (X : KSpace G n)
    (x : HigherHomotopy.PiN n X.carrier X.base) :
    Path ((kSpaceUniqueUpToHomotopy X X).toFun x) x :=
  Path.stepChain (kSpace_unique_self X x)

/-- The uniqueness equivalence composes piN equivalences. -/
theorem kSpace_unique_comp {G : Type u} {n : Nat} (X Y : KSpace G n)
    (x : HigherHomotopy.PiN n X.carrier X.base) :
    (kSpaceUniqueUpToHomotopy X Y).toFun x =
      Y.piNEquiv.invFun (X.piNEquiv.toFun x) := by
  simp [kSpaceUniqueUpToHomotopy, SimpleEquiv.comp, SimpleEquiv.symm]

/-- Path witness for the explicit formula of the uniqueness equivalence. -/
noncomputable def kSpace_unique_comp_path {G : Type u} {n : Nat} (X Y : KSpace G n)
    (x : HigherHomotopy.PiN n X.carrier X.base) :
    Path ((kSpaceUniqueUpToHomotopy X Y).toFun x)
      (Y.piNEquiv.invFun (X.piNEquiv.toFun x)) :=
  Path.stepChain (kSpace_unique_comp X Y x)

/-- K(G,1) specialization: the piOne equivalence agrees with the piN equiv. -/
theorem kOne_piOne_eq_piN {G : Type u} (X : KOneSpace G) :
    X.piOneEquiv = X.piNEquiv := 
  rfl

/-- Path witness for the `K(G,1)` specialization of the πₙ equivalence. -/
noncomputable def kOne_piOne_eq_piN_path {G : Type u} (X : KOneSpace G) :
    Path X.piOneEquiv X.piNEquiv :=
  Path.stepChain (kOne_piOne_eq_piN X)

/-- Uniqueness at K(G,1) level is a special case of general uniqueness. -/
theorem kOne_unique_eq_general {G : Type u} (X Y : KOneSpace G) :
    kOneUniqueUpToHomotopy X Y = kSpaceUniqueUpToHomotopy X Y := 
  rfl

/-- Path witness for the `K(G,1)` uniqueness specialization. -/
noncomputable def kOne_unique_eq_general_path {G : Type u} (X Y : KOneSpace G) :
    Path (kOneUniqueUpToHomotopy X Y) (kSpaceUniqueUpToHomotopy X Y) :=
  Path.stepChain (kOne_unique_eq_general X Y)

/-- The bijections between the `n`-th groups in the two directions are inverse to each other. -/
theorem kSpace_homotopy_left_inv {G : Type u} {n : Nat} (X Y : KSpace G n)
    (x : HigherHomotopy.PiN n X.carrier X.base) :
    (kSpaceUniqueUpToHomotopy Y X).toFun
      ((kSpaceUniqueUpToHomotopy X Y).toFun x) = x := by
  simp only [kSpaceUniqueUpToHomotopy, SimpleEquiv.comp, SimpleEquiv.symm]
  rw [show Y.piNEquiv.invFun (X.piNEquiv.toFun x) = Y.piNEquiv.invFun (X.piNEquiv.toFun x) from rfl]
  rw [Y.piNEquiv.right_inv, X.piNEquiv.left_inv]

/-- Path witness for the left inverse of the K-space uniqueness equivalence. -/
noncomputable def kSpace_homotopy_left_inv_path {G : Type u} {n : Nat} (X Y : KSpace G n)
    (x : HigherHomotopy.PiN n X.carrier X.base) :
    Path
      ((kSpaceUniqueUpToHomotopy Y X).toFun ((kSpaceUniqueUpToHomotopy X Y).toFun x))
      x := by
  simpa [kSpaceUniqueUpToHomotopy, SimpleEquiv.comp, SimpleEquiv.symm] using
    Path.trans
      (Path.congrArg X.piNEquiv.invFun
        (Path.stepChain
          (Y.piNEquiv.right_inv (X.piNEquiv.toFun x))))
      (Path.stepChain (X.piNEquiv.left_inv x))

/-- The same on the other side. -/
theorem kSpace_homotopy_right_inv {G : Type u} {n : Nat} (X Y : KSpace G n)
    (y : HigherHomotopy.PiN n Y.carrier Y.base) :
    (kSpaceUniqueUpToHomotopy X Y).toFun
      ((kSpaceUniqueUpToHomotopy Y X).toFun y) = y := by
  simp [kSpaceUniqueUpToHomotopy]
  rw [X.piNEquiv.right_inv, Y.piNEquiv.left_inv]

/-- Path witness for the right inverse of the K-space uniqueness equivalence. -/
noncomputable def kSpace_homotopy_right_inv_path {G : Type u} {n : Nat} (X Y : KSpace G n)
    (y : HigherHomotopy.PiN n Y.carrier Y.base) :
    Path
      ((kSpaceUniqueUpToHomotopy X Y).toFun ((kSpaceUniqueUpToHomotopy Y X).toFun y))
      y := by
  simpa [kSpaceUniqueUpToHomotopy, SimpleEquiv.comp, SimpleEquiv.symm] using
    Path.trans
      (Path.congrArg Y.piNEquiv.invFun
        (Path.stepChain
          (X.piNEquiv.right_inv (Y.piNEquiv.toFun y))))
      (Path.stepChain (Y.piNEquiv.left_inv y))

/-- The two-stage K-space uniqueness round trip cancels coherently. -/
noncomputable def kSpace_homotopy_left_inv_coherence
    {G : Type u} {n : Nat} (X Y : KSpace G n)
    (x : HigherHomotopy.PiN n X.carrier X.base) :
    RwEq
      (Path.trans (kSpace_homotopy_left_inv_path X Y x)
        (Path.symm (kSpace_homotopy_left_inv_path X Y x)))
      (Path.refl
        ((kSpaceUniqueUpToHomotopy Y X).toFun
          ((kSpaceUniqueUpToHomotopy X Y).toFun x))) :=
  rweq_cmpA_inv_right (kSpace_homotopy_left_inv_path X Y x)

end EilenbergMacLane
end Path
end ComputationalPaths
