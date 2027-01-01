/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Basic
import ComputationalPaths.Path.Rewrite.TraceCollapse
import ComputationalPaths.Path.CompPath.CirclePresented
import ComputationalPaths.Path.TypeTheory.TypedPath.Faithful
import ComputationalPaths.Path.TypeTheory.DependentPath.Examples
import ComputationalPaths.Path.Topology.FiniteTorusWinding.Classification

/-!
# Getting started with computational paths

These examples use public imports, from raw paths to actual continuous paths.
The examples deliberately distinguish the respective notions of equality.
This module is built with the rest of the library through the examples hub.
-/

namespace ComputationalPaths.Examples.GettingStarted

noncomputable section

/-! ## Raw paths and rewrite equality -/

example (m n : Nat) : Path (m + n) (n + m) :=
  Path.ofEq (Nat.add_comm m n)

example (m n : Nat) : Path (m + n) (m + n) :=
  Path.trans (Path.ofEq (Nat.add_comm m n)) (Path.ofEq (Nat.add_comm n m))

-- Distinct step records need not give distinct rewrite classes.
example : Path.RwEq (Path.refl (0 : Nat)) (Path.ofEq rfl) :=
  Path.QuotientPathInduction.rweqAny _ _

/-! ## Presented and typed loops -/

section
open Path.CompPath.CirclePresented.OneGenerator

example : encode (loopPow 3) = 3 := encode_loopPow 3

end

section
open TypedPath

-- In the typed calculus these two loops really are distinct up to PathEq.
example : ¬ PathEq (embed (Γ := []) (circlePow 1)) (embed (circlePow 0)) := by
  intro h
  have e : (1 : Nat) = 0 := circlePow_injective h
  exact (by decide : (1 : Nat) ≠ 0) e

end

/-! ## Transport in the dependent calculus -/

section
open TypedPath DependentPath

-- A turn around the circle exchanges the two sheets.
example : Connected (.none circle) [] sheetTy (carried circleLoop true) (sheet false) :=
  transport_loop

-- A single turn cannot simultaneously fix the starting sheet.
example : ¬ Connected (.none circle) [] sheetTy (carried circleLoop true) (sheet true) :=
  not_transport_loop

end

/-! ## Genuine continuous paths -/

section
open Path.GeometricTopology.FiniteTorusWinding

-- Use the library's usual fundamental-group multiplication locally, as its
-- other finite-torus consumers do, rather than install a global instance.
attribute [local instance] _root_.Path.Homotopic.setoid
attribute [local instance] functorialLoopQuotGroup

-- The loop quotient of the actual two-dimensional torus is the integer lattice.
example : ContinuousMulEquiv (LoopQuot 2) (Multiplicative (Fin 2 → Int)) :=
  loopQuotContinuousMulEquivIntVector 2

end

end

end ComputationalPaths.Examples.GettingStarted
