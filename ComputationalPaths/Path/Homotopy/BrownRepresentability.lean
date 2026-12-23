/-
# Brown Representability (Path-typed)

This module records Path-typed versions of the Brown representability
equivalence for contravariant functors on the path homotopy category.  As in
`ComputationalPaths.Path.BrownRepresentability`, the hypothesis is a universal element, so this is
the second step of Brown's theorem.
We reuse the core representability data and expose Path witnesses for the
inverse laws and naturality.

## Key Results

- `equiv_leftInvPath`: Path-typed left inverse for representability
- `equiv_rightInvPath`: Path-typed right inverse for representability
- `equiv_naturalityPath`: Path-typed naturality
- `representable_of_universalElement_path`: the inverse law for the equivalence given by a universal element

## References

- Brown, "Representability of Cohomology Theories"
- Brown, "Topology and Groupoids"
-/

import ComputationalPaths.Path.BrownRepresentability
import ComputationalPaths.Path.Rewrite.RwEq
import Batteries.Tactic.Alias

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace BrownRepresentability

universe u v

/-! ## Path-typed representability -/

/-- Path-typed left inverse for a representability equivalence. -/
noncomputable def equiv_leftInvPath {A : Type u} {F : PathContraFunctor A}
    (R : ContraRepresentable A F) (b : A) (x : F.obj b) :
    ComputationalPaths.Path
      ((R.equiv b).invFun ((R.equiv b).toFun x)) x :=
  ComputationalPaths.Path.stepChain ((R.equiv b).left_inv x)

/-- Path-typed right inverse for a representability equivalence. -/
noncomputable def equiv_rightInvPath {A : Type u} {F : PathContraFunctor A}
    (R : ContraRepresentable A F) (b : A)
    (y : FundamentalGroupoid.Hom A b R.obj) :
    ComputationalPaths.Path
      ((R.equiv b).toFun ((R.equiv b).invFun y)) y :=
  ComputationalPaths.Path.stepChain ((R.equiv b).right_inv y)

noncomputable def equiv_leftInv_cancel_rweq {A : Type u} {F : PathContraFunctor A}
    (R : ContraRepresentable A F) (b : A) (x : F.obj b) :
    RwEq
      (Path.trans
        (Path.symm (equiv_leftInvPath (R := R) (b := b) (x := x)))
        (equiv_leftInvPath (R := R) (b := b) (x := x)))
      (Path.refl x) :=
  rweq_of_step
    (Step.symm_trans
      (A := F.obj b)
      (p := equiv_leftInvPath (R := R) (b := b) (x := x)))

noncomputable def equiv_rightInv_cancel_rweq {A : Type u} {F : PathContraFunctor A}
    (R : ContraRepresentable A F) (b : A)
    (y : FundamentalGroupoid.Hom A b R.obj) :
    RwEq
      (Path.trans
        (equiv_rightInvPath (R := R) (b := b) (y := y))
        (Path.symm (equiv_rightInvPath (R := R) (b := b) (y := y))))
      (Path.refl (((R.equiv b).toFun ((R.equiv b).invFun y)))) :=
  rweq_of_step
    (Step.trans_symm
      (A := FundamentalGroupoid.Hom A b R.obj)
      (p := equiv_rightInvPath (R := R) (b := b) (y := y))
    )

/-- Path-typed naturality of a representability equivalence. -/
noncomputable def equiv_naturalityPath {A : Type u} {F : PathContraFunctor A}
    (R : ContraRepresentable A F) {b c : A}
    (p : FundamentalGroupoid.Hom A b c) (x : F.obj c) :
    ComputationalPaths.Path
      ((R.equiv b).toFun (F.map p x))
      (FundamentalGroupoid.comp' A p ((R.equiv c).toFun x)) :=
  ComputationalPaths.Path.stepChain (R.naturality (p := p) (x := x))

/-- The inverse law of the equivalence given by a universal element, as a path. -/
noncomputable def representable_of_universalElement_path {A : Type u} {F : PathContraFunctor A}
    (W : WeakUniversalElement A F) (hW : UniversalElementUnique A F W)
    (b : A) (x : F.obj b) :
    ComputationalPaths.Path
      (((representable_of_universalElement (W := W) (hW := hW)).equiv b).invFun
        (((representable_of_universalElement (W := W) (hW := hW)).equiv b).toFun x)) x := by
  let R := representable_of_universalElement (W := W) (hW := hW)
  exact equiv_leftInvPath (R := R) (b := b) (x := x)

/-! ## Former names -/

/-- `representable_of_universalElement_path`, with the argument names it had. -/
@[deprecated representable_of_universalElement_path (since := "2026-12-23")]
noncomputable abbrev brown_representability_path {A : Type u} {F : PathContraFunctor A}
    (W : WeakUniversalElement A F) (MV : UniversalElementUnique A F W)
    (b : A) (x : F.obj b) :
    ComputationalPaths.Path
      (((representable_of_universalElement W MV).equiv b).invFun
        (((representable_of_universalElement W MV).equiv b).toFun x)) x :=
  representable_of_universalElement_path W MV b x

/-! ## Summary -/

/-!
We exposed Path-typed inverses and naturality for Brown representability
equivalences.  `representable_of_universalElement_path` is the inverse law for the equivalence
that a universal element gives.
-/

end BrownRepresentability
end Homotopy
end Path
end ComputationalPaths
