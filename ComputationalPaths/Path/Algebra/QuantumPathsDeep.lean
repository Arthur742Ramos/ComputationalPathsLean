/-
  Quantum circuits as computational paths
  =======================================

  The one- and two-qubit states have amplitudes in `ℤ[ζ]` with `ζ⁴ = -1`, so the gates `S` and `T` are exact.
  `H` is the unnormalised matrix with rows `(1, 1)` and `(1, -1)`.  A step `QStep a b`
  names a gate and carries a computational path which says that the gate sends the vector
  of `a` to a nonzero multiple of the vector of `b`.  A `Circuit` is a list of steps.

  Main results:

  * `run_HH`, `run_XX`, `run_HXH`: `H H = 2`, `X X = 1` and `H X H = 2 Z` on every vector.
  * `HXH_ket0_not_ket1`: the circuit `H X H` doesn't send `|0⟩` to a multiple of `|1⟩`.
  * `teleportation_correct`: teleportation recovers the state for each of the four
    outcomes.
  * `superdense_coding`: a circuit from the Bell state to each basis state.
  * `spider_fusion`: two spiders that share a wire fuse, and their phases add.
-/

import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring

/-!
# Small quantum circuits over exact amplitudes

One- and two-qubit states with amplitudes `Amp` (`ℤ[ζ]` with `ζ⁴ = -1`), the
gates `Gate` and `TwoGate` (with `H` unnormalised), and circuits whose steps
carry a computational path for the action on the named vectors.

Proved by computation: `run_HH`, `run_HXH`, `Circuit.run_eq`, circuits for
`superdense_coding`, `teleportation_correct` (integer amplitudes), `spider_fusion`
for a two-valued spider formula over a commutative ring, and
`error_correction_correct` for the three-bit repetition code.
-/

namespace CompPaths.QuantumPaths

open ComputationalPaths (Path)

-- ============================================================
-- §1  Amplitudes
-- ============================================================

/-- An element `a + b ζ + c ζ² + d ζ³` of `ℤ[ζ]`, where `ζ⁴ = -1`. -/
abbrev Amp := Int × Int × Int × Int

namespace Amp

/-- An integer amplitude. -/
def ofInt (n : Int) : Amp := (n, 0, 0, 0)

/-- Addition. -/
def add (x y : Amp) : Amp :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

/-- Multiplication by an integer. -/
def scale (n : Int) (x : Amp) : Amp := (n * x.1, n * x.2.1, n * x.2.2.1, n * x.2.2.2)

/-- Multiplication by `ζ`, an eighth root of unity. -/
def zeta (x : Amp) : Amp := (-x.2.2.2, x.1, x.2.1, x.2.2.1)

/-- Multiplication. -/
def mul (x y : Amp) : Amp :=
  add (add (scale x.1 y) (scale x.2.1 (zeta y)))
    (add (scale x.2.2.1 (zeta (zeta y))) (scale x.2.2.2 (zeta (zeta (zeta y)))))

/-- `ζ⁴ = -1`. -/
theorem zeta_four (x : Amp) : zeta (zeta (zeta (zeta x))) = scale (-1) x := by
  simp only [zeta, scale, neg_mul, one_mul]

end Amp

-- ============================================================
-- §2  Qubit states
-- ============================================================

/-- The two amplitudes of a qubit. -/
abbrev Qubit := Amp × Amp

/-- Multiply a vector by an integer. -/
def Qubit.scale (n : Int) (v : Qubit) : Qubit := (Amp.scale n v.1, Amp.scale n v.2)

/-- Named states of one qubit.  `phaseS1` is `i |1⟩` and `phaseT1` is `ζ |1⟩`. -/
inductive QubitState where
  | ket0 | ket1 | plus | minus
  | phaseS0 | phaseS1 | phaseT0 | phaseT1
deriving DecidableEq, Repr, BEq

/-- The vector of a named state, without normalisation. -/
def QubitState.vec : QubitState → Qubit
  | .ket0 | .phaseS0 | .phaseT0 => (.ofInt 1, .ofInt 0)
  | .ket1 => (.ofInt 0, .ofInt 1)
  | .plus => (.ofInt 1, .ofInt 1)
  | .minus => (.ofInt 1, .ofInt (-1))
  | .phaseS1 => (.ofInt 0, .zeta (.zeta (.ofInt 1)))
  | .phaseT1 => (.ofInt 0, .zeta (.ofInt 1))

-- ============================================================
-- §3  Gates and circuits
-- ============================================================

/-- One-qubit gates. -/
inductive Gate where
  | H | X | Z | S | T
deriving DecidableEq, Repr, BEq

/-- The action of a gate on a vector.  `H` is not normalised. -/
def Gate.apply : Gate → Qubit → Qubit
  | .H, v => (.add v.1 v.2, .add v.1 (.scale (-1) v.2))
  | .X, v => (v.2, v.1)
  | .Z, v => (v.1, .scale (-1) v.2)
  | .S, v => (v.1, .zeta (.zeta v.2))
  | .T, v => (v.1, .zeta v.2)

/-- Apply a list of gates, the first one first. -/
def run (gs : List Gate) (v : Qubit) : Qubit := gs.foldl (fun w g => g.apply w) v

/-- A gate that sends the state `a` to the state `b`, up to a nonzero factor. -/
structure QStep (a b : QubitState) where
  gate : Gate
  factor : Int
  factor_ne : factor ≠ 0
  acts : Path (gate.apply a.vec) (b.vec.scale factor)

/-- A circuit from the state `a` to the state `b`. -/
inductive Circuit : QubitState → QubitState → Type where
  | nil (a : QubitState) : Circuit a a
  | cons : QStep a b → Circuit b c → Circuit a c

namespace Circuit

/-- One gate after another circuit. -/
def trans : Circuit a b → Circuit b c → Circuit a c
  | .nil _, q => q
  | .cons s p, q => .cons s (p.trans q)

/-- A circuit with one gate. -/
def single (s : QStep a b) : Circuit a b := .cons s (.nil _)

/-- The gates of a circuit. -/
def gates : Circuit a b → List Gate
  | .nil _ => []
  | .cons s p => s.gate :: p.gates

/-- The product of the factors of a circuit. -/
def factor : Circuit a b → Int
  | .nil _ => 1
  | .cons s p => s.factor * p.factor

/-- Circuit composition is associative. -/
theorem trans_assoc (p : Circuit a b) (q : Circuit b c) (r : Circuit c d) :
    (p.trans q).trans r = p.trans (q.trans r) := by
  induction p with
  | nil _ => rfl
  | cons s _ ih => simp only [trans, ih]

/-- The empty circuit is a right unit. -/
theorem trans_nil_right (p : Circuit a b) : p.trans (.nil b) = p := by
  induction p with
  | nil _ => rfl
  | cons s _ ih => simp only [trans, ih]

/-- Composition concatenates the gates. -/
theorem gates_trans (p : Circuit a b) (q : Circuit b c) :
    (p.trans q).gates = p.gates ++ q.gates := by
  induction p with
  | nil _ => rfl
  | cons s _ ih => simp only [trans, gates, ih, List.cons_append]

end Circuit

/-- Gates commute with scaling. -/
theorem Gate.apply_scale (g : Gate) (n : Int) (v : Qubit) :
    g.apply (v.scale n) = (g.apply v).scale n := by
  obtain ⟨⟨a, b, c, d⟩, ⟨a', b', c', d'⟩⟩ := v
  cases g <;> refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
      (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
    simp only [Gate.apply, Qubit.scale, Amp.add, Amp.scale, Amp.zeta] <;> ring

/-- Lists of gates commute with scaling. -/
theorem run_scale (gs : List Gate) (n : Int) (v : Qubit) :
    run gs (v.scale n) = (run gs v).scale n := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih =>
    show run gs (g.apply (v.scale n)) = (run gs (g.apply v)).scale n
    rw [g.apply_scale, ih]

/-- Scaling twice multiplies the factors. -/
theorem Qubit.scale_scale (m n : Int) (v : Qubit) :
    (v.scale m).scale n = v.scale (n * m) := by
  obtain ⟨⟨a, b, c, d⟩, ⟨a', b', c', d'⟩⟩ := v
  simp only [Qubit.scale, Amp.scale, mul_assoc]

/-- The gates of a circuit send the vector of its source to its target, up to the factor
of the circuit. -/
theorem Circuit.run_eq (p : Circuit a b) : run p.gates a.vec = b.vec.scale p.factor := by
  induction p with
  | nil a => cases a <;> decide
  | cons s p ih =>
    show run p.gates (s.gate.apply _) = _
    rw [s.acts.toEq, run_scale, ih, Qubit.scale_scale]
    rfl

/-- The computational path from the result of a circuit to its target. -/
noncomputable def Circuit.runPath (p : Circuit a b) :
    Path (run p.gates a.vec) (b.vec.scale p.factor) :=
  Path.stepChain p.run_eq

/-- `H H = 2` on every vector. -/
theorem run_HH (v : Qubit) : run [.H, .H] v = v.scale 2 := by
  obtain ⟨⟨a, b, c, d⟩, ⟨a', b', c', d'⟩⟩ := v
  simp only [run, List.foldl, Gate.apply, Qubit.scale, Amp.add, Amp.scale, Prod.mk.injEq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> ring

/-- `X X = 1` on every vector. -/
theorem run_XX (v : Qubit) : run [.X, .X] v = v := rfl

/-- `S S = Z` on every vector. -/
theorem run_SS (v : Qubit) : run [.S, .S] v = run [.Z] v := by
  simp only [run, List.foldl, Gate.apply, Amp.zeta_four]

/-- `T T = S` on every vector. -/
theorem run_TT (v : Qubit) : run [.T, .T] v = run [.S] v := rfl

/-- `H X H = 2 Z` on every vector. -/
theorem run_HXH (v : Qubit) : run [.H, .X, .H] v = (run [.Z] v).scale 2 := by
  obtain ⟨⟨a, b, c, d⟩, ⟨a', b', c', d'⟩⟩ := v
  simp only [run, List.foldl, Gate.apply, Qubit.scale, Amp.add, Amp.scale, Prod.mk.injEq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> ring

/-- The circuit `H X H` doesn't send `|0⟩` to a multiple of `|1⟩`. -/
theorem HXH_ket0_not_ket1 (n : Int) :
    run [.H, .X, .H] QubitState.ket0.vec ≠ QubitState.ket1.vec.scale n := by
  intro h
  have h' := congrArg (fun v : Qubit => v.1.1) h
  simp [run, Gate.apply, QubitState.vec, Qubit.scale, Amp.add, Amp.scale, Amp.ofInt] at h'

-- ============================================================
-- §4  Single-qubit circuits
-- ============================================================

/-- `H |0⟩ = |+⟩`. -/
noncomputable def stepH0 : QStep .ket0 .plus := ⟨.H, 1, by decide, Path.stepChain (by decide)⟩

/-- `H |1⟩ = |−⟩`. -/
noncomputable def stepH1 : QStep .ket1 .minus := ⟨.H, 1, by decide, Path.stepChain (by decide)⟩

/-- `H |+⟩ = 2 |0⟩`. -/
noncomputable def stepHPlus : QStep .plus .ket0 := ⟨.H, 2, by decide, Path.stepChain (by decide)⟩

/-- `H |−⟩ = 2 |1⟩`. -/
noncomputable def stepHMinus : QStep .minus .ket1 := ⟨.H, 2, by decide, Path.stepChain (by decide)⟩

/-- `X |0⟩ = |1⟩`. -/
noncomputable def stepX01 : QStep .ket0 .ket1 := ⟨.X, 1, by decide, Path.stepChain (by decide)⟩

/-- `X |1⟩ = |0⟩`. -/
noncomputable def stepX10 : QStep .ket1 .ket0 := ⟨.X, 1, by decide, Path.stepChain (by decide)⟩

/-- `X |+⟩ = |+⟩`. -/
noncomputable def stepXPlus : QStep .plus .plus := ⟨.X, 1, by decide, Path.stepChain (by decide)⟩

/-- `Z |0⟩ = |0⟩`. -/
noncomputable def stepZ0 : QStep .ket0 .ket0 := ⟨.Z, 1, by decide, Path.stepChain (by decide)⟩

/-- `Z |1⟩ = -|1⟩`. -/
noncomputable def stepZ1 : QStep .ket1 .ket1 := ⟨.Z, -1, by decide, Path.stepChain (by decide)⟩

/-- `S |0⟩ = |0⟩`. -/
noncomputable def stepS0 : QStep .ket0 .phaseS0 := ⟨.S, 1, by decide, Path.stepChain (by decide)⟩

/-- `S |1⟩ = i |1⟩`. -/
noncomputable def stepS1 : QStep .ket1 .phaseS1 := ⟨.S, 1, by decide, Path.stepChain (by decide)⟩

/-- `T |0⟩ = |0⟩`. -/
noncomputable def stepT0 : QStep .ket0 .phaseT0 := ⟨.T, 1, by decide, Path.stepChain (by decide)⟩

/-- `T |1⟩ = ζ |1⟩`. -/
noncomputable def stepT1 : QStep .ket1 .phaseT1 := ⟨.T, 1, by decide, Path.stepChain (by decide)⟩

/-- H on |0⟩ yields |+⟩. -/
noncomputable def H_on_ket0 : Circuit .ket0 .plus := .single stepH0

/-- H on |1⟩ yields |−⟩. -/
noncomputable def H_on_ket1 : Circuit .ket1 .minus := .single stepH1

/-- H twice returns |0⟩. -/
noncomputable def HH_identity_ket0 : Circuit .ket0 .ket0 := .trans (.single stepH0) (.single stepHPlus)

/-- H twice returns |1⟩. -/
noncomputable def HH_identity_ket1 : Circuit .ket1 .ket1 := .trans (.single stepH1) (.single stepHMinus)

/-- X twice returns |0⟩. -/
noncomputable def XX_identity_ket0 : Circuit .ket0 .ket0 := .trans (.single stepX01) (.single stepX10)

/-- X twice returns |1⟩. -/
noncomputable def XX_identity_ket1 : Circuit .ket1 .ket1 := .trans (.single stepX10) (.single stepX01)

/-- X on |0⟩. -/
noncomputable def X_on_ket0 : Circuit .ket0 .ket1 := .single stepX01

/-- X on |1⟩. -/
noncomputable def X_on_ket1 : Circuit .ket1 .ket0 := .single stepX10

/-- The circuit H X H returns |0⟩, as Z does. -/
noncomputable def HXH_circuit_ket0 : Circuit .ket0 .ket0 :=
  .trans (.single stepH0) (.trans (.single stepXPlus) (.single stepHPlus))

/-- `HXH_circuit_ket0` applies H, X and H. -/
theorem HXH_circuit_gates : HXH_circuit_ket0.gates = [.H, .X, .H] := rfl

/-- H is self-inverse: it takes |+⟩ back to |0⟩. -/
noncomputable def H_self_inverse : Circuit .plus .ket0 := .single stepHPlus

/-- X is self-inverse: it takes |1⟩ back to |0⟩. -/
noncomputable def X_self_inverse : Circuit .ket1 .ket0 := .single stepX10

-- ============================================================
-- §5  Two qubits
-- ============================================================

/-- The amplitudes of `|00⟩`, `|01⟩`, `|10⟩` and `|11⟩`. -/
abbrev TwoQubit := Amp × Amp × Amp × Amp

/-- Named states of two qubits. -/
inductive TwoQubitState where
  | basis : QubitState → QubitState → TwoQubitState
  | bell00 | bell01 | bell10 | bell11
deriving DecidableEq, Repr, BEq

/-- The vector of a named state, without normalisation. -/
def TwoQubitState.vec : TwoQubitState → TwoQubit
  | .basis p q => (.mul p.vec.1 q.vec.1, .mul p.vec.1 q.vec.2,
      .mul p.vec.2 q.vec.1, .mul p.vec.2 q.vec.2)
  | .bell00 => (.ofInt 1, .ofInt 0, .ofInt 0, .ofInt 1)
  | .bell01 => (.ofInt 0, .ofInt 1, .ofInt 1, .ofInt 0)
  | .bell10 => (.ofInt 1, .ofInt 0, .ofInt 0, .ofInt (-1))
  | .bell11 => (.ofInt 0, .ofInt 1, .ofInt (-1), .ofInt 0)

/-- Two-qubit gates: CNOT with the first qubit as control, and H, X, Z on the first
qubit. -/
inductive TwoGate where
  | CNOT | HI | XI | ZI
deriving DecidableEq, Repr, BEq

/-- The action of a gate on a vector. -/
def TwoGate.apply : TwoGate → TwoQubit → TwoQubit
  | .CNOT, (a, b, c, d) => (a, b, d, c)
  | .HI, (a, b, c, d) => (.add a c, .add b d, .add a (.scale (-1) c), .add b (.scale (-1) d))
  | .XI, (a, b, c, d) => (c, d, a, b)
  | .ZI, (a, b, c, d) => (a, b, .scale (-1) c, .scale (-1) d)

/-- Multiply a vector by an integer. -/
def TwoQubit.scale (n : Int) (v : TwoQubit) : TwoQubit :=
  (Amp.scale n v.1, Amp.scale n v.2.1, Amp.scale n v.2.2.1, Amp.scale n v.2.2.2)

/-- A gate that sends the state `a` to the state `b`, up to a nonzero factor. -/
structure TwoStep (a b : TwoQubitState) where
  gate : TwoGate
  factor : Int
  factor_ne : factor ≠ 0
  acts : Path (gate.apply a.vec) (b.vec.scale factor)

/-- A circuit on two qubits. -/
inductive TwoCircuit : TwoQubitState → TwoQubitState → Type where
  | nil (a : TwoQubitState) : TwoCircuit a a
  | cons : TwoStep a b → TwoCircuit b c → TwoCircuit a c

namespace TwoCircuit

/-- Composition of circuits. -/
def trans : TwoCircuit a b → TwoCircuit b c → TwoCircuit a c
  | .nil _, q => q
  | .cons s p, q => .cons s (p.trans q)

/-- A circuit with one gate. -/
def single (s : TwoStep a b) : TwoCircuit a b := .cons s (.nil _)

/-- The gates of a circuit. -/
def gates : TwoCircuit a b → List TwoGate
  | .nil _ => []
  | .cons s p => s.gate :: p.gates

end TwoCircuit

/-- `CNOT |00⟩ = |00⟩`. -/
noncomputable def stepCNOT_00 : TwoStep (.basis .ket0 .ket0) (.basis .ket0 .ket0) :=
  ⟨.CNOT, 1, by decide, Path.stepChain (by decide)⟩

/-- `CNOT |01⟩ = |01⟩`. -/
noncomputable def stepCNOT_01 : TwoStep (.basis .ket0 .ket1) (.basis .ket0 .ket1) :=
  ⟨.CNOT, 1, by decide, Path.stepChain (by decide)⟩

/-- `CNOT |10⟩ = |11⟩`. -/
noncomputable def stepCNOT_10 : TwoStep (.basis .ket1 .ket0) (.basis .ket1 .ket1) :=
  ⟨.CNOT, 1, by decide, Path.stepChain (by decide)⟩

/-- `CNOT |11⟩ = |10⟩`. -/
noncomputable def stepCNOT_11 : TwoStep (.basis .ket1 .ket1) (.basis .ket1 .ket0) :=
  ⟨.CNOT, 1, by decide, Path.stepChain (by decide)⟩

/-- CNOT preserves |00⟩. -/
noncomputable def CNOT_00 : TwoCircuit (.basis .ket0 .ket0) (.basis .ket0 .ket0) := .single stepCNOT_00

/-- CNOT flips the target on |10⟩. -/
noncomputable def CNOT_10 : TwoCircuit (.basis .ket1 .ket0) (.basis .ket1 .ket1) := .single stepCNOT_10

/-- CNOT three times on |10⟩ is CNOT. -/
noncomputable def CNOT_cubed_10 : TwoCircuit (.basis .ket1 .ket0) (.basis .ket1 .ket1) :=
  .trans (.single stepCNOT_10) (.trans (.single stepCNOT_11) (.single stepCNOT_10))

/-- CNOT twice returns |10⟩. -/
noncomputable def CNOT_squared_10 : TwoCircuit (.basis .ket1 .ket0) (.basis .ket1 .ket0) :=
  .trans (.single stepCNOT_10) (.single stepCNOT_11)

/-- CNOT twice returns |11⟩. -/
noncomputable def CNOT_self_inverse_11 : TwoCircuit (.basis .ket1 .ket1) (.basis .ket1 .ket1) :=
  .trans (.single stepCNOT_11) (.single stepCNOT_10)

/-- CNOT is its own inverse on every vector. -/
theorem CNOT_CNOT (v : TwoQubit) : TwoGate.CNOT.apply (TwoGate.CNOT.apply v) = v := rfl

-- ============================================================
-- §6  Bell states
-- ============================================================

/-- `(H ⊗ 1) |00⟩ = |+0⟩`. -/
noncomputable def stepHxI_00 : TwoStep (.basis .ket0 .ket0) (.basis .plus .ket0) :=
  ⟨.HI, 1, by decide, Path.stepChain (by decide)⟩

/-- `(H ⊗ 1) |10⟩ = |−0⟩`. -/
noncomputable def stepHxI_10 : TwoStep (.basis .ket1 .ket0) (.basis .minus .ket0) :=
  ⟨.HI, 1, by decide, Path.stepChain (by decide)⟩

/-- `CNOT |+0⟩` is the Bell state `|00⟩ + |11⟩`. -/
noncomputable def stepEntangle_plus0 : TwoStep (.basis .plus .ket0) .bell00 :=
  ⟨.CNOT, 1, by decide, Path.stepChain (by decide)⟩

/-- `CNOT |−0⟩` is the Bell state `|00⟩ − |11⟩`. -/
noncomputable def stepEntangle_minus0 : TwoStep (.basis .minus .ket0) .bell10 :=
  ⟨.CNOT, 1, by decide, Path.stepChain (by decide)⟩

/-- Bell |β₀₀⟩ preparation — H then CNOT. -/
noncomputable def bell_prep_00 : TwoCircuit (.basis .ket0 .ket0) .bell00 :=
  .trans (.single stepHxI_00) (.single stepEntangle_plus0)

/-- Bell |β₁₀⟩ from |10⟩. -/
noncomputable def bell_prep_10 : TwoCircuit (.basis .ket1 .ket0) .bell10 :=
  .trans (.single stepHxI_10) (.single stepEntangle_minus0)

/-- The Bell state is not a product: no two vectors of integers have `|00⟩ + |11⟩` as
their tensor product. -/
theorem bell_not_product (a b c d : Int) :
    ¬ (a * c = 1 ∧ a * d = 0 ∧ b * c = 0 ∧ b * d = 1) := by
  rintro ⟨h₁, h₂, h₃, h₄⟩
  have h : (a * c) * (b * d) = (a * d) * (b * c) := by ring
  rw [h₁, h₂, h₃, h₄] at h
  exact absurd h (by decide)

/-- The basis state that names a bit. -/
def bitState : Bool → QubitState
  | false => .ket0
  | true => .ket1

/-- The Bell state with parity bit `x` and phase bit `z`. -/
def bellState : (z x : Bool) → TwoQubitState
  | false, false => .bell00
  | false, true => .bell01
  | true, false => .bell10
  | true, true => .bell11

/-- Bob's circuit: CNOT and then H on the first qubit turn a Bell state into `|z x⟩`. -/
noncomputable def bellDecode (z x : Bool) :
    TwoCircuit (bellState z x) (.basis (bitState z) (bitState x)) :=
  match z, x with
  | false, false => .cons (b := .basis .plus .ket0)
      ⟨.CNOT, 1, by decide, Path.stepChain (by decide)⟩
      (.single ⟨.HI, 2, by decide, Path.stepChain (by decide)⟩)
  | false, true => .cons (b := .basis .plus .ket1)
      ⟨.CNOT, 1, by decide, Path.stepChain (by decide)⟩
      (.single ⟨.HI, 2, by decide, Path.stepChain (by decide)⟩)
  | true, false => .cons (b := .basis .minus .ket0)
      ⟨.CNOT, 1, by decide, Path.stepChain (by decide)⟩
      (.single ⟨.HI, 2, by decide, Path.stepChain (by decide)⟩)
  | true, true => .cons (b := .basis .minus .ket1)
      ⟨.CNOT, 1, by decide, Path.stepChain (by decide)⟩
      (.single ⟨.HI, 2, by decide, Path.stepChain (by decide)⟩)

/-- Alice's circuit: she acts on her qubit only, with X for `x` and then Z for `z`. -/
noncomputable def bellEncode (z x : Bool) : TwoCircuit .bell00 (bellState z x) :=
  match z, x with
  | false, false => .nil _
  | false, true => .single ⟨.XI, 1, by decide, Path.stepChain (by decide)⟩
  | true, false => .single ⟨.ZI, 1, by decide, Path.stepChain (by decide)⟩
  | true, true => .cons (b := .bell01) ⟨.XI, 1, by decide, Path.stepChain (by decide)⟩
      (.single ⟨.ZI, 1, by decide, Path.stepChain (by decide)⟩)

/-- Superdense coding: Alice sends the two bits `z` and `x` with one qubit. -/
noncomputable def superdense_coding (z x : Bool) :
    TwoCircuit .bell00 (.basis (bitState z) (bitState x)) :=
  (bellEncode z x).trans (bellDecode z x)

/-- Prepare a Bell state and undo the preparation. -/
noncomputable def bell_roundtrip : TwoCircuit (.basis .ket0 .ket0) (.basis .ket0 .ket0) :=
  bell_prep_00.trans (bellDecode false false)

/-- The round trip applies four gates. -/
theorem bell_roundtrip_gates : bell_roundtrip.gates = [.HI, .CNOT, .CNOT, .HI] := rfl

-- ============================================================
-- §7  Teleportation
-- ============================================================

/-- The amplitudes of three qubits. -/
abbrev ThreeQubit := Bool → Bool → Bool → Int

/-- The sign `(-1)^b`. -/
def sign (b : Bool) : Int := if b then -1 else 1

/-- The state `ψ` on the first qubit, and a Bell state on the other two. -/
def teleInitial (ψ : Bool → Int) : ThreeQubit := fun i j k => if j = k then ψ i else 0

/-- CNOT from the first to the second qubit. -/
def teleCNOT (s : ThreeQubit) : ThreeQubit := fun i j k => s i (xor i j) k

/-- H on the first qubit. -/
def teleH (s : ThreeQubit) : ThreeQubit := fun i j k => s false j k + sign i * s true j k

/-- Bob's correction for the outcomes `i` and `j`: X if `j`, then Z if `i`. -/
def teleCorrect (i j : Bool) (φ : Bool → Int) : Bool → Int :=
  fun k => sign (i && k) * φ (xor j k)

/-- For each outcome `i`, `j` of Alice's measurement, Bob's corrected qubit is `ψ`. -/
theorem teleportation_correct (ψ : Bool → Int) (i j k : Bool) :
    teleCorrect i j (teleH (teleCNOT (teleInitial ψ)) i j) k = ψ k := by
  cases i <;> cases j <;> cases k <;>
    simp [teleCorrect, teleH, teleCNOT, teleInitial, sign]

/-- Teleportation as a computational path. -/
noncomputable def teleportation_protocol (ψ : Bool → Int) (i j k : Bool) :
    Path (teleCorrect i j (teleH (teleCNOT (teleInitial ψ)) i j) k) (ψ k) :=
  Path.stepChain (teleportation_correct ψ i j k)

/-- Without the correction Bob's qubit can be wrong. -/
theorem teleportation_needs_correction :
    teleH (teleCNOT (teleInitial fun b => if b then 0 else 1)) false true false ≠ 1 := by
  decide

-- ============================================================
-- §8  Spiders
-- ============================================================

section Spider

variable {A : Type} [CommRing A]

/-- The entry of a Z-spider with phase factor `u` at the given values of its legs: one if
all legs are zero, plus `u` if all legs are one. -/
def spider (u : A) (legs : List Bool) : A :=
  (if legs.all (!·) then 1 else 0) + (if legs.all id then u else 0)

/-- Spider fusion: summing over a shared wire joins two spiders and multiplies their phase
factors. -/
theorem spider_fusion (u v : A) (l m : List Bool) :
    spider u (false :: l) * spider v (false :: m) +
        spider u (true :: l) * spider v (true :: m) = spider (u * v) (l ++ m) := by
  simp only [spider, List.all_cons, List.all_append]
  by_cases h₁ : l.all (!·) <;> by_cases h₂ : m.all (!·) <;>
    by_cases h₃ : l.all id <;> by_cases h₄ : m.all id <;> simp [h₁, h₂, h₃, h₄]

/-- Two spiders that share no wire don't fuse: the entries at `|0⟩` and `|1⟩` differ. -/
theorem spider_not_fused :
    spider (1 : Int) [false] * spider 1 [true] ≠ spider (1 * 1) [false, true] := by
  decide

end Spider

-- ============================================================
-- §9  The three-bit repetition code
-- ============================================================

/-- Encode a bit three times. -/
def encodeBit (b : Bool) : Bool × Bool × Bool := (b, b, b)

/-- Flip one of the three bits, or none. -/
def flipBit : Option (Fin 3) → Bool × Bool × Bool → Bool × Bool × Bool
  | none, w => w
  | some 0, (a, b, c) => (!a, b, c)
  | some 1, (a, b, c) => (a, !b, c)
  | some 2, (a, b, c) => (a, b, !c)

/-- Decode by majority. -/
def majority : Bool × Bool × Bool → Bool
  | (a, b, c) => (a && b) || (a && c) || (b && c)

/-- The code corrects any single bit flip. -/
theorem error_correction_correct (e : Option (Fin 3)) (b : Bool) :
    majority (flipBit e (encodeBit b)) = b := by
  match e with
  | none => cases b <;> rfl
  | some 0 => cases b <;> rfl
  | some 1 => cases b <;> rfl
  | some 2 => cases b <;> rfl

/-- Error correction as a computational path. -/
noncomputable def error_correction_cycle (e : Option (Fin 3)) (b : Bool) :
    Path (majority (flipBit e (encodeBit b))) b :=
  Path.stepChain (error_correction_correct e b)

/-- Two flips are not corrected. -/
theorem two_flips_not_corrected :
    majority (flipBit (some 0) (flipBit (some 1) (encodeBit false))) ≠ false := by
  decide

end CompPaths.QuantumPaths
