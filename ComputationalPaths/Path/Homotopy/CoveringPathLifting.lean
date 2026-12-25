/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.CoveringSpace

/-!
# Path Lifting Lemmas for Covering Spaces

This module extends `CoveringSpace` with lemmas about transport along projected
paths and the uniqueness of lifted endpoints.

## Key Results

- `fiberTransport_respects_rweq`
- `projPath_transport_eq`
- `lifted_endpoint_eq_of_proj_toEq`
- `fiber_eq_of_path`

## References

- HoTT Book, Chapter 8.4
-/

namespace ComputationalPaths
namespace Path
namespace CoveringSpace

universe u

variable {A : Type u}

/-! ## Transport and RwEq -/

/-- Fiber transport is invariant under rewrite equivalence of base paths. -/
theorem fiberTransport_respects_rweq {P : A → Type u} {a b : A}
    {p q : Path a b} (h : RwEq p q) (x : P a) :
    fiberTransport (P := P) p x = fiberTransport (P := P) q x := by
  unfold fiberTransport
  exact Path.transport_of_toEq_eq (rweq_toEq h) x

/-! ## Lifted Endpoints -/

-- The proof needs definitions unfolded while types are matched, which this setting allows.
set_option backward.isDefEq.respectTransparency false in
/-- The endpoint of a path in the total space is given by transport
along its projection. -/
theorem projPath_transport_eq {P : A → Type u} {a b : A}
    {x : P a} {y : P b}
    (q : Path (TotalPoint a x) (TotalPoint b y)) :
    fiberTransport (P := P) (IsCovering.projPath (P := P) q) x = y := by
  simpa [IsCovering.projPath, proj, TotalPoint, fiberTransport] using
    (sigmaSnd (B := fun a => P a) q).toEq

/-- If a lifted path projects to a base path (at the `toEq` level), then
its endpoint is the transported point. -/
theorem lifted_endpoint_eq_of_proj_toEq {P : A → Type u} {a b : A}
    {x : P a} {y : P b} (p : Path a b)
    (q : Path (TotalPoint a x) (TotalPoint b y))
    (h : (IsCovering.projPath (P := P) q).toEq = p.toEq) :
    y = fiberTransport (P := P) p x := by
  have hproj :
      fiberTransport (P := P) (IsCovering.projPath (P := P) q) x = y :=
    projPath_transport_eq (P := P) (a := a) (b := b) (x := x) (y := y) q
  have htransport :
      fiberTransport (P := P) (IsCovering.projPath (P := P) q) x =
        fiberTransport (P := P) p x := by
    exact Path.transport_of_toEq_eq h x
  calc
    y = fiberTransport (P := P) (IsCovering.projPath (P := P) q) x := by
      symm
      exact hproj
    _ = fiberTransport (P := P) p x := htransport

/-- Two points of one fiber are joined by a path in the total space only if they are equal.  In
the universal covering of a circle all points of a fiber are joined, so that covering is not a
family of types over a type. -/
theorem fiber_eq_of_path {P : A → Type u} {a : A} {x y : P a}
    (q : Path (TotalPoint (P := P) a x) (TotalPoint a y)) : x = y :=
  (lifted_endpoint_eq_of_proj_toEq (P := P) (Path.refl a) q rfl).symm

/-! ## Summary

The path lifting lemmas show that transport depends only on the projection of
a path in the total space, giving a uniqueness statement for lifted endpoints.
A lifted loop therefore ends where it starts (`fiber_eq_of_path`).
-/

end CoveringSpace
end Path
end ComputationalPaths
