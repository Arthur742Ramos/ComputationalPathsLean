/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.CoveringSpace
import ComputationalPaths.Path.Homotopy.CoveringPathLifting

/-!
# Derived Path Lifting Laws for Covering Spaces

This module records additional lemmas about path lifting and transport
in covering spaces, phrased in the computational paths framework.

## Key Results

- `fiberTransport_symm_left`, `fiberTransport_symm_right`
- `proj_pathLift_trans`, `proj_pathLift_symm`

## References

- HoTT Book, Chapter 8.4
-/

namespace ComputationalPaths
namespace Path
namespace CoveringSpace

universe u

variable {A : Type u}

/-! ## Fiber Transport Symmetry -/

/-- Transport along a path and its inverse returns the original fiber element. -/
theorem fiberTransport_symm_left {P : A → Type u} {a b : A}
    (p : Path a b) (x : P a) :
    fiberTransport (Path.symm p) (fiberTransport p x) = x := by
  simpa [fiberTransport] using (Path.transport_symm_left (p := p) (x := x))

/-- Transport along an inverse path and back returns the original fiber element. -/
theorem fiberTransport_symm_right {P : A → Type u} {a b : A}
    (p : Path a b) (y : P b) :
    fiberTransport p (fiberTransport (Path.symm p) y) = y := by
  simpa [fiberTransport] using (Path.transport_symm_right (p := p) (y := y))

/-! ## Projection of Lifted Paths -/

-- The proof needs definitions unfolded while types are matched, which this setting allows.
set_option backward.isDefEq.respectTransparency false in
/-- The projection of a composed lifted path is the composed projection. -/
theorem proj_pathLift_trans {P : A → Type u} {a b c : A}
    (p : Path a b) (q : Path b c) (x : P a) :
    Path.congrArg proj
        (Path.trans (pathLift (P := P) p x)
          (pathLift (P := P) q (fiberTransport p x))) =
      Path.trans (Path.stepChain p.toEq) (Path.stepChain q.toEq) := by
  calc
    Path.congrArg proj
        (Path.trans (pathLift (P := P) p x)
          (pathLift (P := P) q (fiberTransport p x))) =
        Path.trans
          (Path.congrArg proj (pathLift (P := P) p x))
          (Path.congrArg proj (pathLift (P := P) q (fiberTransport p x))) := by
          simp
    _ = Path.trans (Path.stepChain p.toEq) (Path.stepChain q.toEq) := by
          rw [proj_pathLift_ofEq, proj_pathLift_ofEq]

-- The proof needs definitions unfolded while types are matched, which this setting allows.
set_option backward.isDefEq.respectTransparency false in
/-- The projection of a reversed lifted path is the reversed projection. -/
theorem proj_pathLift_symm {P : A → Type u} {a b : A}
    (p : Path a b) (x : P a) :
    Path.congrArg proj (Path.symm (pathLift (P := P) p x)) =
      Path.symm (Path.stepChain p.toEq) := by
  calc
    Path.congrArg proj (Path.symm (pathLift (P := P) p x)) =
        Path.symm (Path.congrArg proj (pathLift (P := P) p x)) := by
          simp
    _ = Path.symm (Path.stepChain p.toEq) := by
          rw [proj_pathLift_ofEq]

/-! ## Transport along Quotient Paths -/

/-- Transport along a rewrite-quotient base path. -/
noncomputable def fiberTransportQuot {P : A → Type u} {a b : A} :
    PathRwQuot A a b → P a → P b :=
  Quot.lift (fun p => fiberTransport (P := P) p)
    (fun _ _ h => funext (fiberTransport_respects_rweq (P := P) h))

/-- Transport along a quotient path represented by a concrete path. -/
@[simp] theorem fiberTransportQuot_mk {P : A → Type u} {a b : A}
    (p : Path a b) (x : P a) :
    fiberTransportQuot (P := P) (a := a) (b := b) (Quot.mk _ p) x =
      fiberTransport (P := P) p x := rfl

/-- Transport along the reflexive quotient path is identity. -/
@[simp] theorem fiberTransportQuot_refl {P : A → Type u} {a : A} (x : P a) :
    fiberTransportQuot (P := P) (a := a) (b := a)
        (PathRwQuot.refl (A := A) a) x = x := by
  simp only [PathRwQuot.refl, fiberTransportQuot_mk, fiberTransport, Path.transport_refl]

/-- Transport along a composite quotient path is successive transport. -/
@[simp] theorem fiberTransportQuot_trans {P : A → Type u} {a b c : A}
    (p : PathRwQuot A a b) (q : PathRwQuot A b c) (x : P a) :
    fiberTransportQuot (P := P) (a := a) (b := c)
        (PathRwQuot.trans p q) x =
      fiberTransportQuot (P := P) (a := b) (b := c) q
        (fiberTransportQuot (P := P) (a := a) (b := b) p x) := by
  refine Quot.inductionOn p (fun p' => ?_)
  refine Quot.inductionOn q (fun q' => ?_)
  simpa [PathRwQuot.trans_mk] using
    (fiberTransport_trans (P := P) (p := p') (q := q') (x := x))

/-- Transport along a quotient path and its inverse returns the original element. -/
@[simp] theorem fiberTransportQuot_symm_left {P : A → Type u} {a b : A}
    (p : PathRwQuot A a b) (x : P a) :
    fiberTransportQuot (P := P) (a := b) (b := a)
        (PathRwQuot.symm p)
        (fiberTransportQuot (P := P) (a := a) (b := b) p x) = x := by
  refine Quot.inductionOn p (fun p' => ?_)
  simpa [fiberTransportQuot_mk] using
    (fiberTransport_symm_left (P := P) (p := p') (x := x))

/-- Transport along an inverse quotient path and back returns the original element. -/
@[simp] theorem fiberTransportQuot_symm_right {P : A → Type u} {a b : A}
    (p : PathRwQuot A a b) (y : P b) :
    fiberTransportQuot (P := P) (a := a) (b := b) p
        (fiberTransportQuot (P := P) (a := b) (b := a)
          (PathRwQuot.symm p) y) = y := by
  refine Quot.inductionOn p (fun p' => ?_)
  simpa [fiberTransportQuot_mk] using
    (fiberTransport_symm_right (P := P) (p := p') (y := y))

/-- Two quotient paths with the same end points give the same transport. -/
theorem fiberTransportQuot_eq {P : A → Type u} {a b : A}
    (p q : PathRwQuot A a b) (x : P a) :
    fiberTransportQuot (P := P) p x = fiberTransportQuot (P := P) q x := by
  refine Quot.inductionOn p (fun p' => ?_)
  refine Quot.inductionOn q (fun q' => ?_)
  rfl

/-- Transport along a quotient loop is the identity, so this notion of covering has no
monodromy.  For coverings of graphs a loop can move the points of a fiber: see
`circleDoubleCover` in `GraphCoverings.lean`. -/
theorem fiberTransportQuot_loop {P : A → Type u} {a : A}
    (p : PathRwQuot A a a) (x : P a) :
    fiberTransportQuot (P := P) p x = x :=
  (fiberTransportQuot_eq p (PathRwQuot.refl a) x).trans (fiberTransportQuot_refl x)

end CoveringSpace
end Path
end ComputationalPaths
