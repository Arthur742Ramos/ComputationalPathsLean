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
- `kSpacePiEquiv`: the `n`-th groups of two such types are in bijection.  No map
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
import Batteries.Tactic.Alias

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
abbrev KSpacePiEquiv {G : Type u} {n : Nat} (X Y : KSpace G n) : Type (max 0 (u + 2)) :=
  SimpleEquiv
    (HigherHomotopy.PiN n X.carrier X.base)
    (HigherHomotopy.PiN n Y.carrier Y.base)

/-- The `n`-th groups of two `KSpace`s for the same `G` are in bijection, through `G`.  The
classical theorem that two CW complexes of type K(G,n) are homotopy equivalent is not proved. -/
noncomputable def kSpacePiEquiv {G : Type u} {n : Nat} (X Y : KSpace G n) :
    KSpacePiEquiv X Y :=
  X.piNEquiv.comp Y.piNEquiv.symm

/-- A bijection between the first groups of two `KOneSpace`s. -/
abbrev KOnePiEquiv {G : Type u} (X Y : KOneSpace G) : Type (max 0 (u + 2)) :=
  KSpacePiEquiv X Y

/-- The first groups of two `KOneSpace`s for the same `G` are in bijection. -/
noncomputable abbrev kOnePiEquiv {G : Type u} (X Y : KOneSpace G) :
    KOnePiEquiv X Y :=
  kSpacePiEquiv X Y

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

/-- For one and the same `KSpace` the bijection is the identity. -/
theorem kSpacePiEquiv_self {G : Type u} {n : Nat} (X : KSpace G n)
    (x : HigherHomotopy.PiN n X.carrier X.base) :
    (kSpacePiEquiv X X).toFun x = x := by
  simp [kSpacePiEquiv, SimpleEquiv.comp, SimpleEquiv.symm]
  exact X.piNEquiv.left_inv x

/-- Path witness that the bijection is the identity for one and the same `KSpace`. -/
noncomputable def kSpacePiEquiv_self_path {G : Type u} {n : Nat} (X : KSpace G n)
    (x : HigherHomotopy.PiN n X.carrier X.base) :
    Path ((kSpacePiEquiv X X).toFun x) x :=
  Path.stepChain (kSpacePiEquiv_self X x)

/-- The bijection applied to an element: into `G` for `X`, then back for `Y`. -/
theorem kSpacePiEquiv_apply {G : Type u} {n : Nat} (X Y : KSpace G n)
    (x : HigherHomotopy.PiN n X.carrier X.base) :
    (kSpacePiEquiv X Y).toFun x =
      Y.piNEquiv.invFun (X.piNEquiv.toFun x) := by
  simp [kSpacePiEquiv, SimpleEquiv.comp, SimpleEquiv.symm]

/-- Path witness for the explicit formula of the bijection. -/
noncomputable def kSpacePiEquiv_apply_path {G : Type u} {n : Nat} (X Y : KSpace G n)
    (x : HigherHomotopy.PiN n X.carrier X.base) :
    Path ((kSpacePiEquiv X Y).toFun x)
      (Y.piNEquiv.invFun (X.piNEquiv.toFun x)) :=
  Path.stepChain (kSpacePiEquiv_apply X Y x)

/-- K(G,1) specialization: the piOne equivalence agrees with the piN equiv. -/
theorem kOne_piOne_eq_piN {G : Type u} (X : KOneSpace G) :
    X.piOneEquiv = X.piNEquiv := 
  rfl

/-- Path witness for the `K(G,1)` specialization of the πₙ equivalence. -/
noncomputable def kOne_piOne_eq_piN_path {G : Type u} (X : KOneSpace G) :
    Path X.piOneEquiv X.piNEquiv :=
  Path.stepChain (kOne_piOne_eq_piN X)

/-- The bijection for `KOneSpace`s is a special case of the one for `KSpace`s. -/
theorem kOnePiEquiv_eq_kSpacePiEquiv {G : Type u} (X Y : KOneSpace G) :
    kOnePiEquiv X Y = kSpacePiEquiv X Y :=
  rfl

/-- Path witness for this specialization. -/
noncomputable def kOnePiEquiv_eq_kSpacePiEquiv_path {G : Type u} (X Y : KOneSpace G) :
    Path (kOnePiEquiv X Y) (kSpacePiEquiv X Y) :=
  Path.stepChain (kOnePiEquiv_eq_kSpacePiEquiv X Y)

/-- The bijections between the `n`-th groups in the two directions are inverse to each other. -/
theorem kSpacePiEquiv_left_inv {G : Type u} {n : Nat} (X Y : KSpace G n)
    (x : HigherHomotopy.PiN n X.carrier X.base) :
    (kSpacePiEquiv Y X).toFun
      ((kSpacePiEquiv X Y).toFun x) = x := by
  simp only [kSpacePiEquiv, SimpleEquiv.comp, SimpleEquiv.symm]
  rw [show Y.piNEquiv.invFun (X.piNEquiv.toFun x) = Y.piNEquiv.invFun (X.piNEquiv.toFun x) from rfl]
  rw [Y.piNEquiv.right_inv, X.piNEquiv.left_inv]

/-- Path witness that going from `X` to `Y` and back is the identity. -/
noncomputable def kSpacePiEquiv_left_inv_path {G : Type u} {n : Nat} (X Y : KSpace G n)
    (x : HigherHomotopy.PiN n X.carrier X.base) :
    Path
      ((kSpacePiEquiv Y X).toFun ((kSpacePiEquiv X Y).toFun x))
      x := by
  simpa [kSpacePiEquiv, SimpleEquiv.comp, SimpleEquiv.symm] using
    Path.trans
      (Path.congrArg X.piNEquiv.invFun
        (Path.stepChain
          (Y.piNEquiv.right_inv (X.piNEquiv.toFun x))))
      (Path.stepChain (X.piNEquiv.left_inv x))

/-- The same on the other side. -/
theorem kSpacePiEquiv_right_inv {G : Type u} {n : Nat} (X Y : KSpace G n)
    (y : HigherHomotopy.PiN n Y.carrier Y.base) :
    (kSpacePiEquiv X Y).toFun
      ((kSpacePiEquiv Y X).toFun y) = y := by
  simp [kSpacePiEquiv]
  rw [X.piNEquiv.right_inv, Y.piNEquiv.left_inv]

/-- Path witness that going from `Y` to `X` and back is the identity. -/
noncomputable def kSpacePiEquiv_right_inv_path {G : Type u} {n : Nat} (X Y : KSpace G n)
    (y : HigherHomotopy.PiN n Y.carrier Y.base) :
    Path
      ((kSpacePiEquiv X Y).toFun ((kSpacePiEquiv Y X).toFun y))
      y := by
  simpa [kSpacePiEquiv, SimpleEquiv.comp, SimpleEquiv.symm] using
    Path.trans
      (Path.congrArg Y.piNEquiv.invFun
        (Path.stepChain
          (X.piNEquiv.right_inv (Y.piNEquiv.toFun y))))
      (Path.stepChain (Y.piNEquiv.left_inv y))

/-- The two-step path of the round trip cancels with its inverse. -/
noncomputable def kSpacePiEquiv_left_inv_coherence
    {G : Type u} {n : Nat} (X Y : KSpace G n)
    (x : HigherHomotopy.PiN n X.carrier X.base) :
    RwEq
      (Path.trans (kSpacePiEquiv_left_inv_path X Y x)
        (Path.symm (kSpacePiEquiv_left_inv_path X Y x)))
      (Path.refl
        ((kSpacePiEquiv Y X).toFun
          ((kSpacePiEquiv X Y).toFun x))) :=
  rweq_cmpA_inv_right (kSpacePiEquiv_left_inv_path X Y x)

/-! ## Former names

Nothing here is a homotopy between two types or a uniqueness theorem for a K(G,n). -/

@[deprecated KSpacePiEquiv (since := "2026-12-23"), reducible]
alias KSpaceHomotopy := KSpacePiEquiv
@[deprecated kSpacePiEquiv (since := "2026-12-23"), reducible]
alias kSpaceUniqueUpToHomotopy := kSpacePiEquiv
@[deprecated KOnePiEquiv (since := "2026-12-23"), reducible]
alias KOneHomotopy := KOnePiEquiv
@[deprecated kOnePiEquiv (since := "2026-12-23"), reducible]
alias kOneUniqueUpToHomotopy := kOnePiEquiv
@[deprecated kSpacePiEquiv_self (since := "2026-12-23")]
alias kSpace_unique_self := kSpacePiEquiv_self
@[deprecated kSpacePiEquiv_self_path (since := "2026-12-23"), reducible]
alias kSpace_unique_self_path := kSpacePiEquiv_self_path
@[deprecated kSpacePiEquiv_apply (since := "2026-12-23")]
alias kSpace_unique_comp := kSpacePiEquiv_apply
@[deprecated kSpacePiEquiv_apply_path (since := "2026-12-23"), reducible]
alias kSpace_unique_comp_path := kSpacePiEquiv_apply_path
@[deprecated kOnePiEquiv_eq_kSpacePiEquiv (since := "2026-12-23")]
alias kOne_unique_eq_general := kOnePiEquiv_eq_kSpacePiEquiv
@[deprecated kOnePiEquiv_eq_kSpacePiEquiv_path (since := "2026-12-23"), reducible]
alias kOne_unique_eq_general_path := kOnePiEquiv_eq_kSpacePiEquiv_path
@[deprecated kSpacePiEquiv_left_inv (since := "2026-12-23")]
alias kSpace_homotopy_left_inv := kSpacePiEquiv_left_inv
@[deprecated kSpacePiEquiv_left_inv_path (since := "2026-12-23"), reducible]
alias kSpace_homotopy_left_inv_path := kSpacePiEquiv_left_inv_path
@[deprecated kSpacePiEquiv_right_inv (since := "2026-12-23")]
alias kSpace_homotopy_right_inv := kSpacePiEquiv_right_inv
@[deprecated kSpacePiEquiv_right_inv_path (since := "2026-12-23"), reducible]
alias kSpace_homotopy_right_inv_path := kSpacePiEquiv_right_inv_path
@[deprecated kSpacePiEquiv_left_inv_coherence (since := "2026-12-23"), reducible]
alias kSpace_homotopy_left_inv_coherence := kSpacePiEquiv_left_inv_coherence

end EilenbergMacLane
end Path
end ComputationalPaths
