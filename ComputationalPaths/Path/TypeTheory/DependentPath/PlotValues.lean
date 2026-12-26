/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.StageValues
import Mathlib.Topology.UnitInterval

/-!
# A model with spaces: values and types

This file and the next ones build a model of the calculus with dependent functions in which paths
between paths are not unique.  A type is a set together with a notion of *continuous family*: it
says which functions `P → X`, for a topological space `P`, are continuous.  (Such sets are known as
quasi-topological spaces, after Spanier.)  A path is a continuous family over the unit interval.
Function types are easy with this notion, because a family of functions is continuous if it sends
continuous families to continuous families.

The interpretation is *raw*: `eval` in `PlotModel.lean` gives every expression a value, typed or
not, and the substitution lemma holds on the nose.  Typing comes later (`PlotSound.lean`).

* `PlotSpace`: a set with continuous families.  They can be glued along the graph of a function
  into the interval.
* `Plot.V`: a value with its shape, and the operations on values.
* `Plot.STy`: what a type means: its shape, its continuous families over a family of environments,
  and how to carry a value along a path of environments.
* `Plot.STy.idT`: how to carry a path.  The outer parts of the new path move the ends.
* `Plot.sJ`: path induction carries the value for `refl` along the path.
-/

namespace ComputationalPaths.DependentPath

open unitInterval

universe u

/-! ## Spaces -/

/-- A set with a notion of continuous family. -/
structure PlotSpace (X : Type u) where
  /-- The continuous families. -/
  Pl : ∀ {P : Type} [TopologicalSpace P], (P → X) → Prop
  /-- They can be composed with continuous functions. -/
  comp : ∀ {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {f : P → X} {g : Q → P},
    Pl f → Continuous g → Pl fun q => f (g q)
  /-- Constant families are continuous. -/
  const : ∀ {P : Type} [TopologicalSpace P] (x : X), Pl fun _ : P => x
  /-- Two families that agree on the graph of `φ` can be glued. -/
  glue : ∀ {P : Type} [TopologicalSpace P] {φ : P → I} {w : P × I → X}, Continuous φ →
    Pl (fun z : P × I => w (z.1, min z.2 (φ z.1))) →
    Pl (fun z : P × I => w (z.1, max z.2 (φ z.1))) → Pl w

namespace Plot

/-! ## Values -/

/-- The values of a shape.  This model has no universe, so its two shapes have only one value. -/
def Val (X : Type u) : ValShape → Type u
  | .star => PUnit
  | .dots => X
  | .pair s t => Val X s × Val X t
  | .path s => I → Val X s
  | .fn s t => Val X s → Val X t
  | .uni => PUnit
  | .elt => PUnit
  | .num => PUnit

variable {X : Type u} [Inhabited X]

/-- A value of each shape. -/
def Val.dflt : (s : ValShape) → Val X s
  | .star => .unit
  | .dots => (default : X)
  | .pair s t => (dflt s, dflt t)
  | .path s => fun _ => dflt s
  | .fn _ t => fun _ => dflt t
  | .uni => .unit
  | .elt => .unit
  | .num => .unit

variable (X) in
/-- Values with their shape. -/
abbrev V : Type u := Σ s, Val X s

variable (X) in
/-- Values for the variables. -/
abbrev Env : Type u := Nat → V X

open Classical in
/-- Read a value as one of the shape `s`. -/
noncomputable def V.to (s : ValShape) (v : V X) : Val X s :=
  if h : v.1 = s then h ▸ v.2 else Val.dflt s

@[simp] theorem V.to_self (v : V X) : v.to v.1 = v.2 := dif_pos rfl

@[simp] theorem V.to_mk (s : ValShape) (x : Val X s) : V.to s (⟨s, x⟩ : V X) = x := dif_pos rfl

theorem V.mk_to {s : ValShape} {v : V X} (h : v.1 = s) : (⟨s, v.to s⟩ : V X) = v := by
  subst h; simp

/-- The value of shape `s` without content. -/
def V.dflt (s : ValShape) : V X := ⟨s, Val.dflt s⟩

/-- The value without content. -/
def V.star : V X := ⟨.star, .unit⟩
/-- A point of the base. -/
def V.dot (x : X) : V X := ⟨.dots, x⟩
/-- Read a value as a point of the base. -/
noncomputable def V.pt (v : V X) : X := v.to .dots
/-- A pair. -/
def V.pair (v w : V X) : V X := ⟨.pair v.1 w.1, (v.2, w.2)⟩

/-- The first component of a pair. -/
def V.fst : V X → V X
  | ⟨.pair s _, x⟩ => ⟨s, x.1⟩
  | _ => star

/-- The second component of a pair. -/
def V.snd : V X → V X
  | ⟨.pair _ t, x⟩ => ⟨t, x.2⟩
  | _ => star

/-- The path of shape `s` with the values `g`. -/
noncomputable def V.path (s : ValShape) (g : I → V X) : V X := ⟨.path s, fun i => (g i).to s⟩

/-- A path at a time. -/
def V.at : V X → I → V X
  | ⟨.path s, f⟩, i => ⟨s, f i⟩
  | _, _ => star

/-- The part of a path up to a time. -/
def V.upto : V X → I → V X
  | ⟨.path s, f⟩, i => ⟨.path s, fun j => f (i * j)⟩
  | v, _ => v

/-- The function with the values `f`, on arguments of shape `s`. -/
noncomputable def V.fn (s t : ValShape) (f : V X → V X) : V X := ⟨.fn s t, fun x => (f ⟨s, x⟩).to t⟩

/-- A function applied to a value. -/
noncomputable def V.app : V X → V X → V X
  | ⟨.fn s t, f⟩, x => ⟨t, f (x.to s)⟩
  | _, _ => star

@[simp] theorem V.pt_dot (x : X) : (V.dot x).pt = x := V.to_mk _ _
theorem V.dot_pt {v : V X} (h : v.1 = .dots) : V.dot v.pt = v := V.mk_to h
omit [Inhabited X] in
@[simp] theorem V.fst_pair (v w : V X) : (v.pair w).fst = v := rfl
omit [Inhabited X] in
@[simp] theorem V.snd_pair (v w : V X) : (v.pair w).snd = w := rfl

theorem V.at_path {s : ValShape} {g : I → V X} {i : I} (h : (g i).1 = s) :
    (V.path s g).at i = g i := V.mk_to h

theorem V.path_at {s : ValShape} {v : V X} (h : v.1 = .path s) : V.path s v.at = v := by
  obtain ⟨_, f⟩ := v
  subst h
  exact congrArg (Sigma.mk _) (funext fun i => V.to_mk s (f i))

omit [Inhabited X] in
theorem V.at_shape {s : ValShape} {v : V X} (h : v.1 = .path s) (i : I) : (v.at i).1 = s := by
  obtain ⟨_, f⟩ := v; subst h; rfl

omit [Inhabited X] in
theorem V.upto_at (v : V X) (i j : I) : (v.upto i).at j = v.at (i * j) := by
  obtain ⟨s, f⟩ := v; cases s <;> rfl

omit [Inhabited X] in
theorem V.upto_shape (v : V X) (i : I) : (v.upto i).1 = v.1 := by
  obtain ⟨s, f⟩ := v; cases s <;> rfl

theorem V.path_ext {s : ValShape} {v w : V X} (h : v.1 = .path s) (h' : w.1 = .path s)
    (e : ∀ i, v.at i = w.at i) : v = w := by
  rw [← V.path_at h, ← V.path_at h', funext e]

theorem V.app_fn {s t : ValShape} {f : V X → V X} {x : V X} (h : x.1 = s) (h' : (f x).1 = t) :
    (V.fn s t f).app x = f x := by
  change (⟨t, (f ⟨s, x.to s⟩).to t⟩ : V X) = _
  rw [V.mk_to h]; exact V.mk_to h'

theorem V.app_shape {s t : ValShape} {f : V X} (h : f.1 = .fn s t) (x : V X) :
    (f.app x).1 = t := by
  obtain ⟨_, f⟩ := f; subst h; rfl

theorem V.fn_ext {s t : ValShape} {f g : V X} (h : f.1 = .fn s t) (h' : g.1 = .fn s t)
    (e : ∀ x : V X, x.1 = s → f.app x = g.app x) : f = g := by
  obtain ⟨_, f⟩ := f
  obtain ⟨_, g⟩ := g
  subst h; cases h'
  refine congrArg (Sigma.mk _) (funext fun x => ?_)
  have := e ⟨s, x⟩ rfl
  simp only [V.app, V.to_mk] at this
  exact eq_of_heq (Sigma.mk.inj this).2

/-! ## Types -/

/-- What a type means: the shape of its values, its continuous families over a family of
environments, and the way to carry a value along a path of environments. -/
@[ext] structure STy (X : Type u) where
  /-- The shape of the values. -/
  sh : ValShape
  /-- The continuous families. -/
  Pl : ∀ {P : Type} [TopologicalSpace P], (P → Env X) → (P → V X) → Prop
  /-- Carry a value along a path of environments, from a time to a time. -/
  T : (I → Env X) → I → I → V X → V X

/-- What a term means. -/
abbrev STm (X : Type u) [Inhabited X] := Env X → V X

namespace STy

/-- The value `x` belongs to the type at the environment `ρ`. -/
def Mem (A : STy X) (ρ : Env X) (x : V X) : Prop := A.Pl (fun _ : Unit => ρ) fun _ => x

variable (𝕏 : PlotSpace X)

/-- The base type: points of the space. -/
def base : STy X where
  sh := .dots
  Pl _ a := (∀ p, (a p).1 = .dots) ∧ 𝕏.Pl fun p => (a p).pt
  T _ _ _ x := x

/-- Families are interpreted by one point. -/
def fam : STy X where
  sh := .star
  Pl _ a := ∀ p, a p = .star
  T _ _ _ x := x

/-- Dependent pairs. -/
def sig (A B : STy X) : STy X where
  sh := .pair A.sh B.sh
  Pl ρ a := (∀ p, a p = (a p).fst.pair (a p).snd) ∧ A.Pl ρ (fun p => (a p).fst) ∧
    B.Pl (fun p => cons (a p).fst (ρ p)) fun p => (a p).snd
  T γ s t x := (A.T γ s t x.fst).pair (B.T (fun r => cons (A.T γ s r x.fst) (γ r)) s t x.snd)

open Classical in
/-- Dependent functions.  A family of functions is continuous if it sends continuous families to
continuous families.  Outside the type the value is fixed, so that functions are determined by
their values. -/
noncomputable def pi (A B : STy X) : STy X where
  sh := .fn A.sh B.sh
  Pl {P} _ ρ f := (∀ p, (f p).1 = .fn A.sh B.sh) ∧
    (∀ p x, x.1 = A.sh → ¬ A.Mem (ρ p) x → (f p).app x = .dflt B.sh) ∧
    ∀ (Q : Type) [TopologicalSpace Q] (g : Q → P) (a : Q → V X), Continuous g →
      A.Pl (fun q => ρ (g q)) a → B.Pl (fun q => cons (a q) (ρ (g q))) fun q => (f (g q)).app (a q)
  T γ s t f := .fn A.sh B.sh fun x => if A.Mem (γ t) x then
    B.T (fun r => cons (A.T γ t r x) (γ r)) s t (f.app (A.T γ t s x)) else .dflt B.sh

end STy

/-- A real number, cut off to the unit interval. -/
noncomputable def cl (x : ℝ) : I := Set.projIcc 0 1 zero_le_one x

/-- The way from `t` towards `s`, at three times the speed. -/
noncomputable def toward (s t τ : I) : I := cl (t + max (-(3 * (τ : ℝ))) (min (3 * τ) (s - t)))

/-- How far the time `τ` is in the middle part, if the outer parts have length `d`. -/
noncomputable def mid (d : ℝ) (τ : I) : I := cl ((τ - d) / (1 - 2 * d))

/-- The length of the outer parts. -/
noncomputable def side (s t : I) : ℝ := |(t : ℝ) - s| / 3

/-- The path `q` from `a` to `b`, carried from the time `s` to the time `t`: come from `a` at the
time `t` back to `a` at the time `s`, follow `q`, and return to `b` at the time `t`. -/
noncomputable def STy.idT (A : STy X) (a b : STm X) (γ : I → Env X) (s t : I) (q : V X) (τ : I) :
    V X :=
  if (τ : ℝ) ≤ side s t then A.T γ (toward s t τ) t (a (γ (toward s t τ)))
  else if (τ : ℝ) ≤ 1 - side s t then A.T γ s t (q.at (mid (side s t) τ))
  else A.T γ (toward s t (σ τ)) t (b (γ (toward s t (σ τ))))

/-- Paths from `a` to `b`. -/
noncomputable def STy.id (A : STy X) (a b : STm X) : STy X where
  sh := .path A.sh
  Pl ρ q := (∀ p, (q p).1 = .path A.sh) ∧
    A.Pl (fun z : _ × I => ρ z.1) (fun z => (q z.1).at z.2) ∧
    ∀ p, (q p).at 0 = a (ρ p) ∧ (q p).at 1 = b (ρ p)
  T γ s t q := .path A.sh (A.idT a b γ s t q)

/-- A type in another environment. -/
def STy.pull (A : STy X) (f : Env X → Env X) : STy X where
  sh := A.sh
  Pl ρ a := A.Pl (fun p => f (ρ p)) a
  T γ := A.T fun r => f (γ r)

/-- Path induction. -/
def sJ (C : STy X) (d p : STm X) : STm X := fun ρ =>
  C.T (fun t => cons ((p ρ).upto t) (cons ((p ρ).at t) ρ)) 0 1 (d ρ)

end Plot

end ComputationalPaths.DependentPath
