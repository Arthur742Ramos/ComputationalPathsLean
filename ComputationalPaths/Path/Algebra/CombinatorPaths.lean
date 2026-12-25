/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic

/-!
# Combinatory Logic

Terms over S, K and I with weak reduction. `reduce` does one step of weak head reduction,
and `Reduces` allows any number of steps at any place of a term. The equations between
reduced terms are computational paths.

## Main results

- `I_path`, `K_path`, `S_path`: the rules at the head of a term
- `church_apply`: the numeral of `n` applied to `f` and `x` reduces to `f (f (… x))` with `n` times
  `f`
- `fixedPoint_reduces`: `fixedPoint f` reduces to `f (fixedPoint f)`, and
  `Y_reduces`: the combinator `Y` applied to `f` reduces to `fixedPoint f`
- `Reduces.var_eq`: a variable reduces only to itself

Combinatory completeness, that is bracket abstraction, isn't treated.
-/

namespace ComputationalPaths.Path.Algebra.CombinatorPaths

open ComputationalPaths.Path

universe u

/-! ## Combinator terms -/

/-- Simple combinator terms. -/
inductive CL where
  | var : Nat → CL
  | S : CL
  | K : CL
  | I : CL
  | app : CL → CL → CL
  deriving Repr, BEq, DecidableEq

infixl:90 " ⬝ " => CL.app

/-! ## One-step reduction -/

/-- One step of weak head reduction: the redex at the head of the term is reduced, with any number
of further arguments behind it. A term without such a redex stays as it is. -/
noncomputable def reduce : CL → CL
  | CL.app CL.I x => x
  | CL.app (CL.app CL.K x) _ => x
  | CL.app (CL.app (CL.app CL.S f) g) x =>
      CL.app (CL.app f x) (CL.app g x)
  | CL.app f x => CL.app (reduce f) x
  | t => t

/-- The head redex is reduced also if there are more arguments: `I x y` goes to `x y`. -/
theorem reduce_I_arg (x y : CL) : reduce ((CL.I ⬝ x) ⬝ y) = x ⬝ y := rfl

/-- Weak reduction in any number of steps, at any place of the term. -/
inductive Reduces : CL → CL → Prop where
  | refl (t : CL) : Reduces t t
  | head (t : CL) : Reduces t (reduce t)
  | app {f f' x x' : CL} : Reduces f f' → Reduces x x' → Reduces (f ⬝ x) (f' ⬝ x')
  | trans {s t u : CL} : Reduces s t → Reduces t u → Reduces s u

/-- A variable reduces only to itself. -/
theorem Reduces.var_eq {i : Nat} {t : CL} (h : Reduces (CL.var i) t) : t = CL.var i := by
  suffices H : ∀ s u, Reduces s u → s = CL.var i → u = CL.var i from H _ _ h rfl
  intro s u hs
  induction hs with
  | refl _ => exact fun h => h
  | head _ => rintro rfl; rfl
  | app _ _ _ _ => exact fun h => CL.noConfusion h
  | trans _ _ ih₁ ih₂ => exact fun h => ih₂ (ih₁ h)

/-! ## Basic combinator reduction paths -/

/-- I x reduces to x. -/
noncomputable def I_path (x : CL) : Path (reduce (CL.I ⬝ x)) x := Path.refl x

/-- K x y reduces to x. -/
noncomputable def K_path (x y : CL) : Path (reduce ((CL.K ⬝ x) ⬝ y)) x := Path.refl x

/-- S f g x reduces to (f x)(g x). -/
noncomputable def S_path (f g x : CL) :
    Path (reduce (((CL.S ⬝ f) ⬝ g) ⬝ x)) ((f ⬝ x) ⬝ (g ⬝ x)) := Path.refl _

/-- S K K x first step: reduces to (K x)(K x). -/
noncomputable def SKK_step1 (x : CL) :
    Path (reduce (((CL.S ⬝ CL.K) ⬝ CL.K) ⬝ x)) ((CL.K ⬝ x) ⬝ (CL.K ⬝ x)) :=
  Path.refl _

/-- S K K x second step: K x (K x) reduces to x. -/
noncomputable def SKK_step2 (x : CL) :
    Path (reduce ((CL.K ⬝ x) ⬝ (CL.K ⬝ x))) x :=
  Path.refl _

/-- Multi-step reduction. -/
noncomputable def reduceN : Nat → CL → CL
  | 0, t => t
  | n + 1, t => reduceN n (reduce t)

/-- S K K x two-step reduces to x. -/
theorem SKK_reduces (x : CL) :
    reduceN 2 (((CL.S ⬝ CL.K) ⬝ CL.K) ⬝ x) = x := by
  simp [reduceN, reduce]

/-- SKK two-step as a path. -/
noncomputable def SKK_path (x : CL) :
    Path (reduceN 2 (((CL.S ⬝ CL.K) ⬝ CL.K) ⬝ x)) x :=
  Path.mk [Step.mk _ _ (SKK_reduces x)] (SKK_reduces x)

/-- Several head steps are a reduction. -/
theorem Reduces.reduceN (n : Nat) (t : CL) : Reduces t (reduceN n t) := by
  induction n generalizing t with
  | zero => exact .refl t
  | succ n ih => exact .trans (.head t) (ih (reduce t))

/-- The combinator `B = S (K S) K` for composition. -/
noncomputable def B : CL := (CL.S ⬝ (CL.K ⬝ CL.S)) ⬝ CL.K

/-- `B f g x` reduces to `f (g x)`. -/
theorem B_reduces (f g x : CL) : Reduces (((B ⬝ f) ⬝ g) ⬝ x) (f ⬝ (g ⬝ x)) :=
  .reduceN 4 (((B ⬝ f) ⬝ g) ⬝ x)

/-! ## Church booleans -/

/-- The Church boolean `true`, which is `K`. -/
noncomputable def churchTrue : CL := CL.K
/-- The Church boolean `false`, which is `K I`. -/
noncomputable def churchFalse : CL := CL.K ⬝ CL.I

/-- True x y → x. -/
noncomputable def churchTrue_path (x y : CL) : Path (reduce ((churchTrue ⬝ x) ⬝ y)) x := Path.refl x

/-- False step 1: K I x → I. -/
noncomputable def churchFalse_step1 (x : CL) : Path (reduce (churchFalse ⬝ x)) CL.I := Path.refl _

/-- False step 2: I y → y. -/
noncomputable def churchFalse_step2 (y : CL) : Path (reduce (CL.I ⬝ y)) y := Path.refl y

/-- False two-step: after reducing churchFalse x to I, then I y to y. -/
noncomputable def churchFalse_path (_x y : CL) :
    Path (reduce (CL.I ⬝ y)) y :=
  churchFalse_step2 y

/-! ## Church numerals -/

/-- The numeral of `n`. The numeral of 0 is `K I`, and the successor of `n` is `S B n`. -/
noncomputable def churchNum : Nat → CL
  | 0 => CL.K ⬝ CL.I
  | n + 1 => (CL.S ⬝ B) ⬝ (churchNum n)

/-- The numeral of `0` is `K I`. -/
noncomputable def church_zero_path : Path (churchNum 0) (CL.K ⬝ CL.I) := Path.refl _
/-- The numeral of `1` is `S B (K I)`. -/
noncomputable def church_one_path : Path (churchNum 1) ((CL.S ⬝ B) ⬝ (CL.K ⬝ CL.I)) := Path.refl _

theorem church_zero_neq_one : churchNum 0 ≠ churchNum 1 := by simp [churchNum]

/-- The numeral of `n + 1` is `S B` applied to the numeral of `n`. -/
noncomputable def church_succ_path (n : Nat) :
    Path (churchNum (n + 1)) ((CL.S ⬝ B) ⬝ churchNum n) := Path.refl _

/-- The term `f (f (… x))` with `n` times `f`. -/
def iterate (f : CL) : Nat → CL → CL
  | 0, x => x
  | n + 1, x => f ⬝ iterate f n x

/-- The numeral of `n` applied to `f` and `x` reduces to `n`-fold application of `f` to `x`. -/
theorem church_apply (n : Nat) (f x : CL) :
    Reduces ((churchNum n ⬝ f) ⬝ x) (iterate f n x) := by
  induction n with
  | zero => exact .reduceN 2 _
  | succ n ih =>
    have h1 : Reduces ((churchNum (n + 1) ⬝ f) ⬝ x) (((B ⬝ f) ⬝ (churchNum n ⬝ f)) ⬝ x) := .head _
    exact h1.trans ((B_reduces f _ x).trans (.app (.refl f) ih))

/-! ## Fixed points -/

/-- The combinator `S I I`, which applies a term to itself. -/
noncomputable def omega : CL := (CL.S ⬝ CL.I) ⬝ CL.I

/-- ω x reduces to (I x)(I x). -/
noncomputable def omega_path (x : CL) :
    Path (reduce (omega ⬝ x)) ((CL.I ⬝ x) ⬝ (CL.I ⬝ x)) := Path.refl _

theorem I_compute (x : CL) : reduce (CL.I ⬝ x) = x := rfl

/-- `omega x` reduces to `x x`. -/
theorem omega_reduces (x : CL) : Reduces (omega ⬝ x) (x ⬝ x) :=
  .trans (.head _) (.app (.head _) (.head _))

/-- The term `omega (B f omega)`. -/
noncomputable def fixedPoint (f : CL) : CL := omega ⬝ ((B ⬝ f) ⬝ omega)

/-- `fixedPoint f` reduces to `f (fixedPoint f)`. -/
theorem fixedPoint_reduces (f : CL) : Reduces (fixedPoint f) (f ⬝ fixedPoint f) :=
  (omega_reduces _).trans (B_reduces f omega _)

/-- The fixed-point combinator `S (K omega) (S B (K omega))`. -/
noncomputable def Y : CL :=
  (CL.S ⬝ (CL.K ⬝ omega)) ⬝ ((CL.S ⬝ B) ⬝ (CL.K ⬝ omega))

/-- `Y f` reduces to `fixedPoint f`, and so to `f (fixedPoint f)`. -/
theorem Y_reduces (f : CL) : Reduces (Y ⬝ f) (fixedPoint f) :=
  .trans (.head _) (.app (.head _) (.trans (.head _) (.app (.refl _) (.head _))))

/-! ## Path algebra on combinator reductions -/

/-- Symmetry of K path is refl. -/
theorem K_symm (x y : CL) : Path.symm (K_path x y) = Path.refl x := by
  simp [K_path]
  rfl

/-- I roundtrip toEq. -/
theorem I_roundtrip (x : CL) :
    (Path.trans (I_path x) (Path.symm (I_path x))).toEq = rfl := by simp

/-- CongrArg lifts I-path through left application. -/
theorem congrArg_app_left (t x : CL) :
    Path.congrArg (· ⬝ t) (I_path x) = Path.refl (x ⬝ t) := by
  simp [I_path]
  rfl

/-- CongrArg lifts I-path through right application. -/
theorem congrArg_app_right (t x : CL) :
    Path.congrArg (t ⬝ ·) (I_path x) = Path.refl (t ⬝ x) := by
  simp [I_path]
  rfl

/-- Transport along I-path is identity. -/
theorem transport_I (D : CL → Type u) (x : CL) (v : D (reduce (CL.I ⬝ x))) :
    Path.transport (I_path x) v = v := by
  simp [Path.transport]
  rfl

/-- Transport along K-path is identity. -/
theorem transport_K (D : CL → Type u) (x y : CL) (v : D (reduce ((CL.K ⬝ x) ⬝ y))) :
    Path.transport (K_path x y) v = v := by
  simp [Path.transport]
  rfl

/-- Transport along S-path is identity. -/
theorem transport_S (D : CL → Type u) (f g x : CL)
    (v : D (reduce (((CL.S ⬝ f) ⬝ g) ⬝ x))) :
    Path.transport (S_path f g x) v = v := by
  simp [Path.transport]
  rfl

/-- CongrArg on churchTrue path. -/
theorem congrArg_churchTrue (f : CL → CL) (x y : CL) :
    Path.congrArg f (churchTrue_path x y) = Path.refl (f x) := by
  simp [churchTrue_path]
  rfl

/-- churchTrue roundtrip. -/
theorem churchTrue_roundtrip (x y : CL) :
    (Path.trans (churchTrue_path x y)
      (Path.symm (churchTrue_path x y))).toEq = rfl := by simp

/-- CongrArg on omega path. -/
theorem congrArg_omega (f : CL → CL) (x : CL) :
    Path.congrArg f (omega_path x) = Path.refl (f ((CL.I ⬝ x) ⬝ (CL.I ⬝ x))) := by
  simp [omega_path]
  rfl

/-- Church succ congrArg. -/
theorem congrArg_church_succ (f : CL → CL) (n : Nat) :
    Path.congrArg f (church_succ_path n) = Path.refl (f ((CL.S ⬝ B) ⬝ churchNum n)) := by
  simp [church_succ_path]
  rfl

/-- SKK step1 symm is refl. -/
theorem SKK_step1_symm (x : CL) :
    Path.symm (SKK_step1 x) = Path.refl _ := by
  simp [SKK_step1]
  rfl

/-- SKK step2 symm is refl. -/
theorem SKK_step2_symm (x : CL) :
    Path.symm (SKK_step2 x) = Path.refl _ := by
  simp [SKK_step2]
  rfl

/-- Composing K paths for different arguments. -/
theorem K_path_compose (x y z : CL) :
    Path.congrArg (fun t => reduce ((CL.K ⬝ t) ⬝ z)) (K_path x y) =
    Path.refl x := by
  simp [K_path]
  rfl

/-- Transport along churchFalse step1. -/
theorem transport_churchFalse_step1 (D : CL → Type u) (x : CL)
    (v : D (reduce (churchFalse ⬝ x))) :
    Path.transport (churchFalse_step1 x) v = v := by
  simp [Path.transport]
  rfl

end ComputationalPaths.Path.Algebra.CombinatorPaths
