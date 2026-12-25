/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.HigherHomotopy
import ComputationalPaths.Path.Homotopy.Fibration
import ComputationalPaths.Path.CompPath.PushoutCompPath
import ComputationalPaths.Path.CompPath.SphereCompPath

/-!
# Suspension-Loop Space Adjunction

This module defines the suspension and the loop space of a pointed type and the two
maps between `ΣX →* Y` and `X → ΩY`.

## Mathematical Background

The suspension ΣX of a pointed space (X, x₀) is the pushout of 1 ← X → 1.
The loop space Ω(Y, y₀) is the space of paths from y₀ to y₀.

There is a fundamental adjunction:
  [ΣX, Y]_* ≅ [X, ΩY]_*

where [·,·]_* denotes based homotopy classes of based maps.

This adjunction is characterized by:
- adj: Given f : ΣX → Y, define X → ΩY by x ↦ f(merid(x)) · f(merid(x₀))⁻¹
- coadj: Given g : X → ΩY, define ΣX → Y by gluing along g

In this library the second map keeps only the equality that each loop `g x` proves and not its
trace.  So `loopToSusp g` is the constant pointed map for every `g`, and the first map gives
back `g x` only up to `RwEq`.

## Key Results

- `adjMap`, `suspToLoop`: from a pointed map ΣX → Y to a map X → ΩY
- `loopToSusp`: from a map X → ΩY to a pointed map ΣX → Y
- `loopToSusp_suspToLoop`: one round trip is the identity, as an equation of pointed maps
- `suspToLoop_loopToSusp`: the other round trip is the identity up to `RwEq`
- `Suspension.north_eq_south_iff`: the poles of ΣX are equal exactly when X has a point
- Pointed types and maps infrastructure

`RwEq` relates any two parallel paths, and for X with a point a pointed map out of ΣX is
constant (`suspMap_eq_const`), because the poles of ΣX are equal and ΣX is a quotient of two
points.
So both sides of the adjunction have one element up to `RwEq`.  `LoopSpaceAdjunction` packages
the adjunction, with naturality, for loops as propositional equalities.

## References

- HoTT Book, Section 6.5 (Suspensions, with the adjunction) and Section 8.6 (The
  Freudenthal suspension theorem)
- May, "A Concise Course in Algebraic Topology", Chapter 8
-/

namespace ComputationalPaths
namespace Path
namespace SuspensionLoop

open HigherHomotopy Fibration CompPath
open CompPath

open CompPath.Pushout

universe u

variable {X : Type u} {Y : Type u}

/-! ## Pointed Types and Maps

A pointed type is a type with a distinguished basepoint.
A pointed map preserves basepoints.
-/

/-- A pointed type. -/
structure Pointed where
  /-- The underlying type. -/
  carrier : Type u
  /-- The basepoint. -/
  pt : carrier

/-- A pointed map between pointed types. -/
structure PointedMap (X Y : Pointed) where
  /-- The underlying function. -/
  toFun : X.carrier → Y.carrier
  /-- Preservation of basepoint. -/
  map_pt : toFun X.pt = Y.pt

namespace PointedMap

variable {X Y Z : Pointed}

/-- Composition of pointed maps. -/
noncomputable def comp (g : PointedMap Y Z) (f : PointedMap X Y) : PointedMap X Z where
  toFun := g.toFun ∘ f.toFun
  map_pt := by
    simp only [Function.comp]
    rw [f.map_pt, g.map_pt]

/-- Identity pointed map. -/
noncomputable def id (X : Pointed) : PointedMap X X where
  toFun := _root_.id
  map_pt := rfl

/-- Path witness for basepoint preservation of a pointed map. -/
noncomputable def map_pt_path (f : PointedMap X Y) :
    Path (f.toFun X.pt) Y.pt :=
  Path.stepChain f.map_pt

/-- Path witness that composition preserves the basepoint. -/
noncomputable def comp_map_pt_path (g : PointedMap Y Z) (f : PointedMap X Y) :
    Path ((comp g f).toFun X.pt) Z.pt :=
  map_pt_path (comp g f)

/-- Path witness that the identity pointed map preserves the basepoint. -/
noncomputable def id_map_pt_path (X : Pointed) :
    Path ((id X).toFun X.pt) X.pt :=
  map_pt_path (id X)

end PointedMap

/-! ## Suspension as a Pointed Type

The suspension ΣX has north pole as its basepoint.
-/

/-! ## Suspension (computational pushout) -/

/-- Suspension as a pushout of unit types. -/
noncomputable def Suspension (X : Type u) : Type u :=
  CompPath.Pushout PUnit' PUnit' X (fun _ => PUnit'.unit) (fun _ => PUnit'.unit)

namespace Suspension

/-- The north pole of the suspension. -/
noncomputable def north : Suspension X :=
  CompPath.Pushout.inl (A := PUnit') (B := PUnit') (C := X)
    (f := fun _ => PUnit'.unit) (g := fun _ => PUnit'.unit) PUnit'.unit

/-- The south pole of the suspension. -/
noncomputable def south : Suspension X :=
  CompPath.Pushout.inr (A := PUnit') (B := PUnit') (C := X)
    (f := fun _ => PUnit'.unit) (g := fun _ => PUnit'.unit) PUnit'.unit

/-- The path from the north pole to the south pole at a point of `X`. -/
noncomputable def merid (x : X) : Path (north (X := X)) (south (X := X)) :=
  CompPath.Pushout.glue (A := PUnit') (B := PUnit') (C := X)
    (f := fun _ => PUnit'.unit) (g := fun _ => PUnit'.unit) x

/-- The poles of `ΣX` are equal exactly when `X` has a point.  The suspension of
the empty type therefore has two separate points. -/
theorem north_eq_south_iff {X : Type u} :
    north (X := X) = south ↔ Nonempty X := by
  constructor
  · intro h
    have h' := _root_.congrArg
      (Quot.lift (fun s : Sum CompPath.PUnit'.{u} CompPath.PUnit'.{u} =>
          match s with
          | Sum.inl _ => Nonempty X
          | Sum.inr _ => True)
        (by
          rintro _ _ ⟨x⟩
          exact propext ⟨fun _ => trivial, fun _ => ⟨x⟩⟩)) h
    exact h'.mpr trivial
  · rintro ⟨x⟩
    exact (merid x).toEq

end Suspension

open Suspension

/-- Suspension of a type viewed as a pointed type with basepoint at north. -/
noncomputable def suspPointed (X : Type u) : Pointed where
  carrier := Suspension X
  pt := Suspension.north (X := X)

/-- Loop space of a pointed type. -/
noncomputable def loopPointed (Y : Pointed) : Pointed where
  carrier := LoopSpace Y.carrier Y.pt
  pt := Path.refl Y.pt

/-! ## The Adjunction Maps

The key maps in the adjunction:
- adj: Given f : ΣX → Y, define X → ΩY by x ↦ [merid(x) · merid(x₀)⁻¹]
- coadj: Given g : X → ΩY, define ΣX → Y by gluing along g; the trace of `g x` is lost
-/

/-- Given a pointed map f : ΣX → Y and a basepoint x₀ in X,
    construct a map X → ΩY sending x to f(merid(x) · merid(x₀)⁻¹). -/
noncomputable def adjMap {X : Type u} (x₀ : X) {Y : Pointed}
    (f : Suspension X → Y.carrier) (hf : f (Suspension.north (X := X)) = Y.pt) :
    X → LoopSpace Y.carrier Y.pt := fun x =>
  -- f(merid x) gives a path from f(north) to f(south)
  -- f(merid x₀) gives a path from f(north) to f(south)
  -- We want a loop at f(north) = Y.pt
  -- So we take: (f ∘ merid)(x) · (f ∘ merid)(x₀)⁻¹
  let p := Path.congrArg f (Suspension.merid (X := X) x)
  let q := Path.congrArg f (Suspension.merid (X := X) x₀)
  -- p : Path (f north) (f south)
  -- q : Path (f north) (f south)
  -- We need a loop at Y.pt = f(north)
  Path.trans
    (Path.stepChain hf.symm)
    (Path.trans p (Path.trans (Path.symm q) (Path.stepChain hf)))

/-- **Adjunction basepoint axiom**: The adjunction map sends the basepoint to refl.
    When x = x₀, the path hf.symm · p · p⁻¹ · hf collapses to refl by:
    1. p · p⁻¹ ≈ refl (inverse law)
    2. hf.symm · refl · hf ≈ hf.symm · hf ≈ refl (unit and inverse laws) -/
noncomputable def adjMap_basepoint_rweq {X : Type u} (x₀ : X) {Y : Pointed}
    (f : Suspension X → Y.carrier) (hf : f (Suspension.north (X := X)) = Y.pt) :
    RwEq (adjMap x₀ f hf x₀) (Path.refl Y.pt) := by
  -- Expand the definition at `x₀`: the two meridian images coincide.
  simp [adjMap]
  -- Name the common meridian image under `f`.
  let q : Path (f (Suspension.north (X := X))) (f (Suspension.south (X := X))) :=
    Path.congrArg f (Suspension.merid (X := X) x₀)
  -- Rewrite the goal so subsequent steps can refer to `q`.
  -- Use direct rewrite sequence without reshaping the goal.
  -- Simplify the middle segment: q · q⁻¹ · hf ≈ hf.
  have h_mid :
      RwEq
        (Path.trans q (Path.trans (Path.symm q) (Path.stepChain hf)))
        (Path.stepChain hf) := by
    -- Reassociate to (q · q⁻¹) · hf, cancel, then drop refl.
    have hassoc :
        RwEq
          (Path.trans q (Path.trans (Path.symm q) (Path.stepChain hf)))
          (Path.trans (Path.trans q (Path.symm q)) (Path.stepChain hf)) :=
      rweq_symm (rweq_tt q (Path.symm q) (Path.stepChain hf))
    have hcancel :
        RwEq
          (Path.trans (Path.trans q (Path.symm q)) (Path.stepChain hf))
          (Path.trans (Path.refl (f Suspension.north)) (Path.stepChain hf)) :=
      rweq_trans_congr_left (Path.stepChain hf) (rweq_cmpA_inv_right q)
    have hdrop :
        RwEq (Path.trans (Path.refl (f Suspension.north)) (Path.stepChain hf))
          (Path.stepChain hf) :=
      rweq_cmpA_refl_left (Path.stepChain hf)
    exact RwEq.trans (RwEq.trans hassoc hcancel) hdrop
  -- Use the middle simplification inside the outer concatenation.
  have h_outer :
      RwEq
        (Path.trans (Path.stepChain hf.symm)
          (Path.trans q (Path.trans (Path.symm q) (Path.stepChain hf))))
        (Path.trans (Path.stepChain hf.symm) (Path.stepChain hf)) :=
    rweq_trans_congr_right (Path.stepChain hf.symm) h_mid
  -- Finally, hf.symm · hf is a loop inverse pair, hence refl.
  have h_end :
      RwEq (Path.trans (Path.stepChain hf.symm) (Path.stepChain hf)) (Path.refl Y.pt) := by
    -- `symm (ofEq hf.symm) = ofEq hf` definitionally.
    simpa using rweq_cmpA_inv_right (Path.stepChain hf.symm)
  have h_total :
      RwEq
        (Path.trans (Path.stepChain hf.symm)
          (Path.trans q (Path.trans (Path.symm q) (Path.stepChain hf))))
        (Path.refl Y.pt) :=
    RwEq.trans h_outer h_end
  simpa [adjMap, q] using h_total

/-- The adjunction map sends basepoint to refl when the input sends north to the basepoint.
    Proof: When x = x₀, the path goes Y.pt → f(north) → f(south) → f(north) → Y.pt,
    which is trivial since it's hf.symm · p · p⁻¹ · hf = refl at the equality level. -/
noncomputable def adjMap_basepoint {X : Type u} (x₀ : X) {Y : Pointed}
    (f : Suspension X → Y.carrier) (hf : f (Suspension.north (X := X)) = Y.pt) :
    RwEq (adjMap x₀ f hf x₀) (Path.refl Y.pt) :=
  adjMap_basepoint_rweq x₀ f hf

/-- From pointed maps `ΣX → Y` to maps `X → ΩY`: `adjMap` for a pointed map.  The value at
`x₀` is the constant loop up to `RwEq` (`adjMap_basepoint`), not on the nose. -/
noncomputable def suspToLoop {X : Type u} (x₀ : X) {Y : Pointed}
    (f : PointedMap (suspPointed X) Y) : X → LoopSpace Y.carrier Y.pt :=
  adjMap x₀ f.toFun f.map_pt

/-- From maps `X → ΩY` to pointed maps `ΣX → Y`: both poles go to the basepoint, and the
meridian of `x` is respected because of the equality that the loop `g x` proves.  The trace of
`g x` is not used, so all `g` give the same map, the constant one (`loopToSusp_const`).  The
loop that `suspToLoop` gives back agrees with `g x` up to `RwEq` (`suspToLoop_loopToSusp`), and
not as a raw path in general. -/
noncomputable def loopToSusp {X : Type u} {Y : Pointed}
    (g : X → LoopSpace Y.carrier Y.pt) : PointedMap (suspPointed X) Y where
  toFun :=
    Quot.lift
      (fun _ => Y.pt)
      (by
        intro a b h
        cases h with
        | glue x => exact (g x).toEq)
  map_pt := rfl

/-- `loopToSusp g` is the constant map, for every `g` and also for empty `X`. -/
theorem loopToSusp_const {X : Type u} {Y : Pointed}
    (g : X → LoopSpace Y.carrier Y.pt) (z : Suspension X) : (loopToSusp g).toFun z = Y.pt := by
  induction z using Quot.ind with
  | _ s => rfl

/-- A pointed map out of the suspension of a nonempty type is constant. -/
theorem suspMap_eq_const {X : Type u} (x₀ : X) {Y : Pointed}
    (f : PointedMap (suspPointed X) Y) (z : Suspension X) : f.toFun z = Y.pt := by
  have hn : f.toFun (Suspension.north (X := X)) = Y.pt := f.map_pt
  induction z using Quot.ind with
  | _ s =>
    cases s with
    | inl t => cases t; exact hn
    | inr t =>
        cases t
        exact (_root_.congrArg f.toFun (Suspension.merid (X := X) x₀).toEq).symm.trans hn

/-- First round trip of the adjunction, as an equation of pointed maps. -/
theorem loopToSusp_suspToLoop {X : Type u} (x₀ : X) {Y : Pointed}
    (f : PointedMap (suspPointed X) Y) : loopToSusp (suspToLoop x₀ f) = f := by
  have h : (loopToSusp (suspToLoop x₀ f)).toFun = f.toFun :=
    funext fun z =>
      (suspMap_eq_const x₀ (loopToSusp (suspToLoop x₀ f)) z).trans
        (suspMap_eq_const x₀ f z).symm
  cases hf : loopToSusp (suspToLoop x₀ f) with
  | mk k hk =>
    rw [hf] at h
    cases f
    cases h
    rfl

/-- Second round trip of the adjunction, up to `RwEq`.  The two loops have different
traces: a map out of `ΣX` sees the loops `g x` only through the equalities they prove.
Since `RwEq` relates any two parallel paths, no condition at `x₀` is needed. -/
noncomputable def suspToLoop_loopToSusp {X : Type u} (x₀ : X) {Y : Pointed}
    (g : X → LoopSpace Y.carrier Y.pt) (x : X) :
    RwEq (suspToLoop x₀ (loopToSusp g) x) (g x) :=
  QuotientPathInduction.rweqAny _ _

/-! ## Induced Maps on π₁

A pointed map induces a map of fundamental groups.
-/

/-- Induced map on π₁ from a pointed map, where basepoints already match. -/
noncomputable def inducedPi1FromPointed' {A B : Type u} (a : A) (f : A → B) :
    π₁(A, a) → π₁(B, f a) :=
  Quot.lift
    (fun l => Quot.mk _ (Path.congrArg f l))
    (fun _ _ h => Quot.sound (rweqProp_of_rweq (rweq_context_map_of_rweq ⟨f⟩ h)))

/-- Induced map on π₁ from a pointed map (general version). -/
noncomputable def inducedPi1FromPointed {X Y : Pointed}
    (f : PointedMap X Y) : π₁(X.carrier, X.pt) → π₁(Y.carrier, Y.pt) :=
  fun α =>
    let β := inducedPi1FromPointed' X.pt f.toFun α
    -- β : π₁(Y.carrier, f.toFun X.pt)
    -- Need to transport along f.map_pt : f.toFun X.pt = Y.pt
    f.map_pt ▸ β

/-- The pointed-free induced π₁ map preserves identity maps. -/
theorem inducedPi1FromPointed'_id {A : Type u} (a : A) :
    inducedPi1FromPointed' (A := A) (B := A) a (id : A → A) = id := by
  exact
    (Fibration.inducedPi1Map_id (A := A) a)

/-- Path witness that the pointed-free induced π₁ map preserves identities. -/
noncomputable def inducedPi1FromPointed'_id_path {A : Type u} (a : A) :
    Path (inducedPi1FromPointed' (A := A) (B := A) a (id : A → A)) id :=
  Path.stepChain (inducedPi1FromPointed'_id a)

/-- The pointed-free induced π₁ map respects composition. -/
theorem inducedPi1FromPointed'_comp {A B C : Type u} (a : A) (f : A → B) (g : B → C) :
    inducedPi1FromPointed' (A := A) (B := C) a (g ∘ f) =
      inducedPi1FromPointed' (A := B) (B := C) (f a) g ∘
        inducedPi1FromPointed' (A := A) (B := B) a f := by
  exact
    (Fibration.inducedPi1Map_comp (A := A) (B := B) (E := C) f g a)

/-- Path witness that the pointed-free induced π₁ map respects composition. -/
noncomputable def inducedPi1FromPointed'_comp_path {A B C : Type u}
    (a : A) (f : A → B) (g : B → C) :
    Path
      (inducedPi1FromPointed' (A := A) (B := C) a (g ∘ f))
      (inducedPi1FromPointed' (A := B) (B := C) (f a) g ∘
        inducedPi1FromPointed' (A := A) (B := B) a f) :=
  Path.stepChain (inducedPi1FromPointed'_comp a f g)

/-- The induced π₁ map of the identity pointed map is the identity. -/
theorem inducedPi1FromPointed_id (X : Pointed) :
    inducedPi1FromPointed (PointedMap.id X) = id := by
  funext α
  simpa [inducedPi1FromPointed, PointedMap.id] using
    congrFun (inducedPi1FromPointed'_id (A := X.carrier) X.pt) α

/-- Path witness that the identity pointed map induces the identity on π₁. -/
noncomputable def inducedPi1FromPointed_id_path (X : Pointed) :
    Path (inducedPi1FromPointed (PointedMap.id X)) id :=
  Path.stepChain (inducedPi1FromPointed_id X)

/-! ## Connectivity and Freudenthal Preview

The Freudenthal suspension theorem states that for n-connected X,
the suspension map Σ : π_k(X) → π_{k+1}(ΣX) is an isomorphism
for k ≤ 2n and surjective for k = 2n + 1 (Hatcher, Corollary 4.24).

The theorem is not stated or proved here. Below are the definitions of connectivity.
-/

/-- A pointed type X is 0-connected if it is path-connected. -/
structure IsPathConnectedPointed (X : Pointed) where
  /-- Every point is connected to the basepoint. -/
  connected : ∀ x : X.carrier, ∃ _p : Path x X.pt, True

/-- A pointed type X is 1-connected if it is path-connected and π₁ is trivial. -/
structure IsSimplyConnected (X : Pointed) extends IsPathConnectedPointed X where
  /-- π₁ is trivial. -/
  pi1_trivial : ∀ l : LoopSpace X.carrier X.pt,
    Quot.mk (rwEqRel X.carrier X.pt X.pt) l = Quot.mk (rwEqRel X.carrier X.pt X.pt) (Path.refl X.pt)

/-- The suspension of a non-empty space has path-connected structure.
    For the proof that π₁(ΣX) = 1, see `CompPath/SphereCompPath.lean` which proves this
    for S² = Σ(S¹)
    using Seifert-van Kampen. The general case requires similar machinery. -/
noncomputable def susp_path_connected_structure {X : Type u} (x₀ : X) :
    -- South is connected to north via the meridian at x₀
    Path (Suspension.south (X := X)) (Suspension.north (X := X)) :=
  Path.symm (Suspension.merid (X := X) x₀)

/-- North pole is connected to itself. -/
noncomputable def susp_north_connected {X : Type u} :
    Path (Suspension.north (X := X)) (Suspension.north (X := X)) :=
  Path.refl (Suspension.north (X := X))

/-- For a proof that suspensions of path-connected spaces are simply connected,
    see `CompPath/SphereCompPath.lean` which establishes π₁(S²) = 1 via Seifert-van Kampen.
    The π₁(ΣX) = 1 result for general X follows the same pattern. -/
theorem susp_pi1_trivial_for_sphere :
    -- π₁(S²) = 1 is proven in CompPath/SphereCompPath.lean
    ∀ (α : π₁(CompPath.Sphere2CompPath,
      (CompPath.Sphere2CompPath.basepoint : CompPath.Sphere2CompPath))),
      α = Quot.mk _ (Path.refl (CompPath.Sphere2CompPath.basepoint : CompPath.Sphere2CompPath))
      := by
  simpa using
    (CompPath.Sphere2CompPath.sphere2CompPath_pi1_trivial :
      ∀ (α : π₁(CompPath.Sphere2CompPath,
        (CompPath.Sphere2CompPath.basepoint : CompPath.Sphere2CompPath))),
        α = Quot.mk _ (Path.refl (CompPath.Sphere2CompPath.basepoint : CompPath.Sphere2CompPath)))

/-! ## Summary

This module establishes the suspension-loop space relationship:

1. **Pointed types**: Types with distinguished basepoints and pointed maps

2. **Suspension**: ΣX with north as basepoint

3. **Loop space**: ΩY with refl as basepoint

4. **Adjunction maps**: `suspToLoop` and `loopToSusp`, with both round trips

5. **Induced maps**: Pointed maps induce maps on π₁

6. **Connectivity**: Path-connected and simply-connected pointed types

The classical adjunction [ΣX, Y]_* ≅ [X, ΩY]_* is about homotopy classes of maps between
spaces.  Here it degenerates, because every pointed map out of ΣX is constant if X has a point.
-/

end SuspensionLoop
end Path
end ComputationalPaths
