/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.PlotValues
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A model with spaces: types that carry values along paths

* `Plot.STy.Ok`: the continuous families of a type are closed under composition with continuous
  functions, and their values have the shape of the type.
* `Plot.SCtx`: what a context means.
* `Plot.Fib`: values of the type can be carried along paths of environments, continuously in the
  path and in both times.  Carrying from a time to the same time does nothing, and continuous
  families can be glued along the graph of a function into the interval.
* `Plot.Fib.base`, `Fib.sig`, `Fib.pi`, `Fib.id`: the type formers preserve this.  The proof for
  paths is the longest: `STy.idT` puts three continuous pieces together.
-/

namespace ComputationalPaths.DependentPath

open unitInterval

universe u w

namespace Plot

variable {X : Type w} [Inhabited X]

/-! ## Laws that hold for all raw types -/

/-- The continuous families of a type are closed under composition with continuous functions, and
their values have the shape of the type. -/
structure STy.Ok (A : STy X) : Prop where
  /-- Families can be composed with continuous functions. -/
  comp : ∀ {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {ρ : P → Env X} {a : P → V X}
    {g : Q → P}, A.Pl ρ a → Continuous g → A.Pl (fun q => ρ (g q)) fun q => a (g q)
  /-- Values have the shape of the type. -/
  shape : ∀ {P : Type} [TopologicalSpace P] {ρ : P → Env X} {a : P → V X}, A.Pl ρ a →
    ∀ p, (a p).1 = A.sh

omit [Inhabited X] in
theorem STy.Ok.mem {A : STy X} (h : A.Ok) {P : Type} [TopologicalSpace P] {ρ : P → Env X}
    {a : P → V X} (ha : A.Pl ρ a) (p : P) : A.Mem (ρ p) (a p) :=
  h.comp (g := fun _ : Unit => p) ha continuous_const

omit [Inhabited X] in
theorem STy.Mem.shape {A : STy X} (h : A.Ok) {ρ : Env X} {x : V X} (hx : A.Mem ρ x) :
    x.1 = A.sh := h.shape hx ()

variable {A B : STy X} {𝕏 : PlotSpace X}

theorem STy.Ok.base : (STy.base 𝕏).Ok :=
  ⟨fun h hg => ⟨fun _ => h.1 _, 𝕏.comp h.2 hg⟩, fun h => h.1⟩

omit [Inhabited X] in
theorem STy.Ok.fam : (STy.fam : STy X).Ok :=
  ⟨fun h _ _ => h _, fun h p => congrArg Sigma.fst (h p)⟩

omit [Inhabited X] in
theorem STy.Ok.sig (hA : A.Ok) (hB : B.Ok) : (A.sig B).Ok :=
  ⟨fun h hg => ⟨fun q => h.1 _, hA.comp h.2.1 hg, hB.comp h.2.2 hg⟩, fun h p => by
    rw [h.1 p]; exact congrArg₂ ValShape.pair (hA.shape h.2.1 p) (hB.shape h.2.2 p)⟩

theorem STy.Ok.pi : (A.pi B).Ok :=
  ⟨fun h hg => ⟨fun _ => h.1 _, fun _ => h.2.1 _, fun Q _ _ a hg' ha =>
    h.2.2 Q _ a (hg.comp hg') ha⟩, fun h => h.1⟩

open Classical in
/-- A function carried along a path, at an argument. -/
theorem STy.pi_T_app {γ : I → Env X} {s t : I} {f x : V X} (hx : x.1 = A.sh)
    (h : A.Mem (γ t) x → (B.T (fun r => cons (A.T γ t r x) (γ r)) s t
      (f.app (A.T γ t s x))).1 = B.sh) :
    ((A.pi B).T γ s t f).app x = if A.Mem (γ t) x then
      B.T (fun r => cons (A.T γ t r x) (γ r)) s t (f.app (A.T γ t s x)) else .dflt B.sh := by
  refine V.app_fn (f := fun x => if A.Mem (γ t) x then
      B.T (fun r => cons (A.T γ t r x) (γ r)) s t (f.app (A.T γ t s x)) else .dflt B.sh) hx ?_
  by_cases hm : A.Mem (γ t) x
  · rw [if_pos hm]; exact h hm
  · rw [if_neg hm]; rfl

theorem STy.Ok.id (hA : A.Ok) (a b : STm X) : (A.id a b).Ok :=
  ⟨fun h hg => ⟨fun q => h.1 _, hA.comp h.2.1 (g := fun z : _ × I => (_, z.2)) (by fun_prop),
    fun q => h.2.2 _⟩, fun h => h.1⟩

omit [Inhabited X] in
theorem STy.Ok.pull (hA : A.Ok) (f : Env X → Env X) : (A.pull f).Ok :=
  ⟨fun h hg => hA.comp h hg, fun h => hA.shape h⟩

/-! ## Contexts and types over them -/

/-- What a context means: its continuous families of environments. -/
structure SCtx (X : Type u) [Inhabited X] where
  /-- The continuous families of environments. -/
  Pl : ∀ {P : Type} [TopologicalSpace P], (P → Env X) → Prop
  /-- They can be composed with continuous functions. -/
  comp : ∀ {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {ρ : P → Env X} {g : Q → P},
    Pl ρ → Continuous g → Pl fun q => ρ (g q)

/-- The empty context. -/
def SCtx.nil : SCtx X := ⟨fun _ => True, fun _ _ => trivial⟩

/-- A context with one more variable. -/
def SCtx.ext (K : SCtx X) (A : STy X) (hA : A.Ok) : SCtx X where
  Pl ρ := K.Pl (fun p i => ρ p (i + 1)) ∧ A.Pl (fun p i => ρ p (i + 1)) fun p => ρ p 0
  comp h hg := ⟨K.comp h.1 hg, hA.comp h.2 hg⟩

variable {K : SCtx X}

/-- Types over a context in which values can be carried along paths. -/
structure Fib (K : SCtx X) (A : STy X) : Prop extends A.Ok where
  /-- Values are carried continuously. -/
  T : ∀ {P : Type} [TopologicalSpace P] {ρ : P × I → Env X} {s t : P → I} {a : P → V X},
    K.Pl ρ → Continuous s → Continuous t → A.Pl (fun p => ρ (p, s p)) a →
    A.Pl (fun p => ρ (p, t p)) fun p => A.T (fun r => ρ (p, r)) (s p) (t p) (a p)
  /-- Carrying a value from a time to the same time does nothing. -/
  T_self : ∀ {γ : I → Env X} {s : I} {x : V X}, K.Pl γ → A.Mem (γ s) x → A.T γ s s x = x
  /-- Two families that agree on the graph of `φ` can be glued. -/
  glue : ∀ {P : Type} [TopologicalSpace P] {ρ : P × I → Env X} {φ : P → I} {w : P × I → V X},
    K.Pl ρ → Continuous φ →
    A.Pl (fun z : P × I => ρ (z.1, min z.2 (φ z.1))) (fun z => w (z.1, min z.2 (φ z.1))) →
    A.Pl (fun z : P × I => ρ (z.1, max z.2 (φ z.1))) (fun z => w (z.1, max z.2 (φ z.1))) →
    A.Pl ρ w

/-- What it means that a term has a type. -/
structure TmOk (K : SCtx X) (a : STm X) (A : STy X) : Prop where
  /-- The term sends continuous families of environments to continuous families. -/
  pl : ∀ {P : Type} [TopologicalSpace P] {ρ : P → Env X}, K.Pl ρ → A.Pl ρ fun p => a (ρ p)

theorem SCtx.at (K : SCtx X) {P : Type} [TopologicalSpace P] {ρ : P × I → Env X} (h : K.Pl ρ)
    (p : P) : K.Pl fun r => ρ (p, r) := K.comp h (g := fun r => (p, r)) (by fun_prop)

/-- What holds on both sides of `φ` holds everywhere. -/
theorem glue_pt {P : Type} {φ : P → I} {C : P × I → Prop}
    (h : ∀ z : P × I, C (z.1, min z.2 (φ z.1))) (h' : ∀ z : P × I, C (z.1, max z.2 (φ z.1)))
    (z : P × I) : C z := by
  rcases le_total z.2 (φ z.1) with k | k
  · have := h z; rwa [min_eq_left k] at this
  · have := h' z; rwa [max_eq_left k] at this

/-! ## Times -/

theorem continuous_cl : Continuous cl := continuous_projIcc (h := zero_le_one)

theorem cl_coe (i : I) : cl i = i := Set.projIcc_val _ i

theorem cl_eq {x : ℝ} {i : I} (h : x = i) : cl x = i := h ▸ cl_coe i

theorem cl_zero {x : ℝ} (h : x ≤ 0) : cl x = 0 := Set.projIcc_of_le_left _ h

theorem cl_one {x : ℝ} (h : 1 ≤ x) : cl x = 1 := Set.projIcc_of_right_le _ h

theorem side_nonneg (s t : I) : 0 ≤ side s t := by unfold side; positivity

theorem side_le (s t : I) : side s t ≤ 1 / 3 := by
  have := s.2; have := t.2
  simp only [Set.mem_Icc] at *
  have : |(t : ℝ) - s| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  unfold side; linarith

theorem side_self (s : I) : side s s = 0 := by simp [side]

theorem toward_zero (s t : I) : toward s t 0 = t := by
  refine cl_eq ?_
  have h : max (-(3 * ((0 : I) : ℝ))) (min (3 * ((0 : I) : ℝ)) (s - t)) = 0 := by
    simp
  rw [h, add_zero]

theorem toward_self (s τ : I) : toward s s τ = s := by
  refine cl_eq ?_
  have := τ.2.1
  rw [sub_self, min_eq_right (by linarith), max_eq_right (by linarith), add_zero]

theorem toward_side {s t τ : I} (h : side s t ≤ τ) : toward s t τ = s := by
  refine cl_eq ?_
  unfold side at h
  have := abs_le.1 (show |(t : ℝ) - s| ≤ 3 * τ by linarith)
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring

theorem mid_start (d : ℝ) (τ : I) (h : (τ : ℝ) = d) : mid d τ = 0 := by
  refine cl_zero ?_; rw [h, sub_self, zero_div]

theorem mid_end {d : ℝ} (hd : d ≤ 1 / 3) (τ : I) (h : (τ : ℝ) = 1 - d) : mid d τ = 1 := by
  refine cl_one ?_
  rw [h, show (1 - d - d) = 1 - 2 * d by ring, div_self (by linarith)]

theorem mid_zero (τ : I) : mid 0 τ = τ := cl_eq (by simp)

theorem continuous_side {P : Type} [TopologicalSpace P] {s t : P → I} (hs : Continuous s)
    (ht : Continuous t) : Continuous fun p => side (s p) (t p) := by unfold side; fun_prop

theorem continuous_toward {P : Type} [TopologicalSpace P] {s t τ : P → I} (hs : Continuous s)
    (ht : Continuous t) (hτ : Continuous τ) : Continuous fun p => toward (s p) (t p) (τ p) :=
  continuous_cl.comp (by fun_prop)

theorem continuous_mid {P : Type} [TopologicalSpace P] {d : P → ℝ} {τ : P → I} (hd : Continuous d)
    (hτ : Continuous τ) (h : ∀ p, d p ≤ 1 / 3) : Continuous fun p => mid (d p) (τ p) := by
  have hnum : Continuous (fun p : P => (τ p : ℝ) - d p) :=
    (continuous_subtype_val.comp hτ).sub hd
  have hden : Continuous (fun p : P => 1 - 2 * d p) :=
    continuous_const.sub (continuous_const.mul hd)
  have hne (p : P) : 1 - 2 * d p ≠ 0 := by
    linarith [h p]
  exact continuous_cl.comp (hnum.div hden hne)

namespace Fib

theorem base : Fib K (STy.base 𝕏) where
  toOk := .base
  T _ _ _ h := h
  T_self _ _ := rfl
  glue _ hφ h h' := ⟨glue_pt (C := fun _ => (_ : V X).1 = _) h.1 h'.1, 𝕏.glue hφ h.2 h'.2⟩

theorem fam : Fib K (STy.fam : STy X) where
  toOk := .fam
  T _ _ _ h := h
  T_self _ _ := rfl
  glue _ _ h h' := glue_pt h h'

/-- A value carried along the whole path. -/
theorem path (hA : Fib K A) {P : Type} [TopologicalSpace P] {ρ : P × I → Env X} {s : P → I}
    {a : P → V X} (hρ : K.Pl ρ) (hs : Continuous s) (ha : A.Pl (fun p => ρ (p, s p)) a) :
    A.Pl ρ fun z => A.T (fun r => ρ (z.1, r)) (s z.1) z.2 (a z.1) :=
  hA.T (ρ := fun y : (P × I) × I => ρ (y.1.1, y.2)) (s := fun z => s z.1) (t := fun z => z.2)
    (a := fun z => a z.1) (K.comp hρ (g := fun y : (P × I) × I => (y.1.1, y.2)) (by fun_prop))
    (by fun_prop) (by fun_prop) (hA.comp ha (g := fun z : P × I => z.1) (by fun_prop))

theorem T_self' (hA : Fib K A) {P : Type} [TopologicalSpace P] {ρ : P × I → Env X} {s : P → I}
    {a : P → V X} (hρ : K.Pl ρ) (ha : A.Pl (fun p => ρ (p, s p)) a) (p : P) :
    A.T (fun r => ρ (p, r)) (s p) (s p) (a p) = a p :=
  hA.T_self (K.at hρ p) (hA.mem ha p)

theorem sig (hA : Fib K A) (hB : Fib (K.ext A hA.toOk) B) : Fib K (A.sig B) where
  toOk := hA.toOk.sig hB.toOk
  T {P _ ρ s t a} hρ hs ht ha := by
    have hp := hA.path hρ hs ha.2.1
    refine ⟨fun _ => rfl, hA.T hρ hs ht ha.2.1, ?_⟩
    refine hB.T (ρ := fun z : P × I => cons (A.T (fun r => ρ (z.1, r)) (s z.1) z.2 (a z.1).fst)
      (ρ z)) (a := fun p => (a p).snd) ⟨hρ, hp⟩ hs ht ?_
    have : (fun p => A.T (fun r => ρ (p, r)) (s p) (s p) (a p).fst) = fun p => (a p).fst :=
      funext fun p => hA.T_self' hρ ha.2.1 p
    simp only [congrFun this]
    exact ha.2.2
  T_self {γ s x} hγ hx := by
    have hx₁ : A.Mem (γ s) x.fst := hx.2.1
    have hp := hA.path (P := Unit) (ρ := fun z => γ z.2) (s := fun _ => s) (a := fun _ => x.fst)
      (K.comp hγ (g := fun z : Unit × I => z.2) (by fun_prop)) (by fun_prop) hx₁
    have h₂ : K.ext A hA.toOk |>.Pl fun r => cons (A.T γ s r x.fst) (γ r) :=
      ⟨hγ, hA.comp hp (g := fun r : I => ((), r)) (by fun_prop)⟩
    change (A.T γ s s x.fst).pair (B.T _ s s x.snd) = x
    rw [hB.T_self h₂, hA.T_self hγ hx₁]
    · exact (hx.1 ()).symm
    · rw [hA.T_self hγ hx₁]; exact hx.2.2
  glue {P _ ρ φ w} hρ hφ h h' := by
    refine ⟨glue_pt (C := fun z => w z = (w z).fst.pair (w z).snd) h.1 h'.1, ?_, ?_⟩
    · exact hA.glue hρ hφ h.2.1 h'.2.1
    · have hp := hA.glue (w := fun z => (w z).fst) hρ hφ h.2.1 h'.2.1
      exact hB.glue (ρ := fun z => cons (w z).fst (ρ z)) (w := fun z => (w z).snd) ⟨hρ, hp⟩ hφ
        h.2.2 h'.2.2

theorem pi (hA : Fib K A) (hB : Fib (K.ext A hA.toOk) B) : Fib K (A.pi B) where
  toOk := .pi
  T {P _ ρ s t f} hρ hs ht hf := by
    refine ⟨fun _ => rfl, fun p x hx hx' => ?_, fun Q _ g a hg ha => ?_⟩
    · exact (STy.pi_T_app hx fun h => absurd h hx').trans (if_neg hx')
    · have hρ' : K.Pl fun z : Q × I => ρ (g z.1, z.2) :=
        K.comp hρ (g := fun z : Q × I => (g z.1, z.2)) (by fun_prop)
      have hb := hA.T (t := fun q => s (g q)) hρ' (ht.comp hg) (hs.comp hg) ha
      have hp := hA.path hρ' (ht.comp hg) ha
      have hc := hB.T (ρ := fun z : Q × I => cons (A.T (fun r => ρ (g z.1, r)) (t (g z.1)) z.2
        (a z.1)) (ρ (g z.1, z.2))) ⟨hρ', hp⟩ (hs.comp hg) (ht.comp hg) (hf.2.2 Q g _ hg hb)
      have e : ∀ q, A.T (fun r => ρ (g q, r)) (t (g q)) (t (g q)) (a q) = a q :=
        fun q => hA.T_self' hρ' ha q
      have hc' := hB.shape hc
      simp only [Function.comp, e] at hc
      have k : ∀ q, ((A.pi B).T (fun r => ρ (g q, r)) (s (g q)) (t (g q)) (f (g q))).app (a q) =
          B.T (fun r => cons (A.T (fun r => ρ (g q, r)) (t (g q)) r (a q)) (ρ (g q, r))) (s (g q))
            (t (g q)) ((f (g q)).app (A.T (fun r => ρ (g q, r)) (t (g q)) (s (g q)) (a q))) :=
        fun q => by
          have hm : A.Mem (ρ (g q, t (g q))) (a q) := hA.mem ha q
          exact (STy.pi_T_app (hm.shape hA.toOk) fun _ => hc' q).trans (if_pos hm)
      simp only [k]
      exact hc
  T_self {γ s f} hγ hf := by
    refine V.fn_ext (s := A.sh) (t := B.sh) rfl (hf.1 ()) fun x hx => ?_
    by_cases hm : A.Mem (γ s) x
    · have hγ' : K.Pl fun z : Unit × I => γ z.2 := K.comp hγ (g := fun z : Unit × I => z.2)
        (by fun_prop)
      have hp := hA.path (P := Unit) (ρ := fun z => γ z.2) (s := fun _ => s) (a := fun _ => x)
        hγ' (by fun_prop) hm
      have h₂ : K.ext A hA.toOk |>.Pl fun r => cons (A.T γ s r x) (γ r) :=
        ⟨hγ, hA.comp hp (g := fun r : I => ((), r)) (by fun_prop)⟩
      have e : A.T γ s s x = x := hA.T_self hγ hm
      have h₃ : B.Mem (cons x (γ s)) (f.app x) := hf.2.2 Unit (fun _ => ()) (fun _ => x)
        (by fun_prop) hm
      have h₄ : B.T (fun r => cons (A.T γ s r x) (γ r)) s s (f.app (A.T γ s s x)) = f.app x := by
        rw [e]
        refine hB.T_self h₂ ?_
        rw [e]; exact h₃
      exact (STy.pi_T_app hx fun _ => h₄ ▸ h₃.shape hB.toOk).trans ((if_pos hm).trans h₄)
    · refine (STy.pi_T_app hx fun h => absurd h hm).trans ((if_neg hm).trans ?_)
      exact (hf.2.1 () x hx hm).symm
  glue {P _ ρ φ w} hρ hφ h h' := by
    refine ⟨glue_pt (C := fun z => (w z).1 = _) h.1 h'.1,
      glue_pt (C := fun z => ∀ x, x.1 = A.sh → ¬ A.Mem (ρ z) x → (w z).app x = .dflt B.sh)
        h.2.1 h'.2.1, fun Q _ g a hg ha => ?_⟩
    have hg₁ : Continuous fun q => (g q).1 := by fun_prop
    have hg₂ : Continuous fun q => (g q).2 := by fun_prop
    have hρ' : K.Pl fun z : Q × I => ρ ((g z.1).1, z.2) :=
      K.comp hρ (g := fun z : Q × I => ((g z.1).1, z.2)) (by fun_prop)
    have hp := hA.path (s := fun q => (g q).2) hρ' hg₂ ha
    have hφ' : Continuous fun q => φ (g q).1 := by fun_prop
    have hc := hB.glue (ρ := fun z : Q × I => cons (A.T (fun r => ρ ((g z.1).1, r)) (g z.1).2 z.2
        (a z.1)) (ρ ((g z.1).1, z.2))) (φ := fun q => φ (g q).1)
      (w := fun z : Q × I => (w ((g z.1).1, z.2)).app (A.T (fun r => ρ ((g z.1).1, r)) (g z.1).2 z.2
        (a z.1))) ⟨hρ', hp⟩ hφ'
      (h.2.2 (Q × I) (fun z => ((g z.1).1, z.2)) _ (by fun_prop)
        (hA.comp hp (g := fun z : Q × I => (z.1, min z.2 (φ (g z.1).1))) (by fun_prop)))
      (h'.2.2 (Q × I) (fun z => ((g z.1).1, z.2)) _ (by fun_prop)
        (hA.comp hp (g := fun z : Q × I => (z.1, max z.2 (φ (g z.1).1))) (by fun_prop)))
    have hd := hB.comp hc (g := fun q : Q => (q, (g q).2)) (by fun_prop)
    have e : ∀ q, A.T (fun r => ρ ((g q).1, r)) (g q).2 (g q).2 (a q) = a q :=
      fun q => hA.T_self' hρ' ha q
    simp only [e] at hd
    exact hd

/-! ### Paths -/

variable {a b : STm X}

/-- Two families that agree at `φ`. -/
theorem glue_const (hA : Fib K A) {P : Type} [TopologicalSpace P] {ρ : P → Env X} {φ : P → I}
    {F G w : P × I → V X} (hρ : K.Pl ρ) (hφ : Continuous φ)
    (hF : A.Pl (fun z : P × I => ρ z.1) F) (hG : A.Pl (fun z : P × I => ρ z.1) G)
    (h : ∀ z : P × I, z.2 ≤ φ z.1 → w z = F z) (h' : ∀ z : P × I, φ z.1 ≤ z.2 → w z = G z) :
    A.Pl (fun z : P × I => ρ z.1) w := by
  refine hA.glue (φ := φ) (K.comp hρ (g := fun z : P × I => z.1) (by fun_prop)) hφ ?_ ?_
  · refine Eq.mp (congrArg _ (funext fun z => ?_))
      (hA.comp hF (g := fun z : P × I => (z.1, min z.2 (φ z.1))) (by fun_prop))
    exact (h _ (min_le_right _ _)).symm
  · refine Eq.mp (congrArg _ (funext fun z => ?_))
      (hA.comp hG (g := fun z : P × I => (z.1, max z.2 (φ z.1))) (by fun_prop))
    exact (h' _ (le_max_right _ _)).symm

/-- The three parts of a path that is carried along a path of environments. -/
theorem id_pieces (hA : Fib K A) (ha : TmOk K a A) (hb : TmOk K b A) {P : Type}
    [TopologicalSpace P] {ρ : P × I → Env X} {s t : P → I} {q : P → V X} (hρ : K.Pl ρ)
    (hs : Continuous s) (ht : Continuous t) (hq : (A.id a b).Pl (fun p => ρ (p, s p)) q) :
    A.Pl (fun z : P × I => ρ (z.1, t z.1)) fun z =>
      A.idT a b (fun r => ρ (z.1, r)) (s z.1) (t z.1) (q z.1) z.2 := by
  have hρ' : K.Pl fun y : (P × I) × I => ρ (y.1.1, y.2) :=
    K.comp hρ (g := fun y : (P × I) × I => (y.1.1, y.2)) (by fun_prop)
  have hs' : Continuous fun z : P × I => s z.1 := by fun_prop
  have ht' : Continuous fun z : P × I => t z.1 := by fun_prop
  have hd := continuous_side hs' ht'
  have h₁ : A.Pl (fun z : P × I => ρ (z.1, t z.1)) fun z => A.T (fun r => ρ (z.1, r))
      (toward (s z.1) (t z.1) z.2) (t z.1) (a (ρ (z.1, toward (s z.1) (t z.1) z.2))) := by
    have k := continuous_toward hs' ht' (τ := fun z : P × I => z.2) (by fun_prop)
    exact hA.T (ρ := fun y : (P × I) × I => ρ (y.1.1, y.2)) hρ' k ht'
      (ha.pl (K.comp hρ (g := fun z : P × I => (z.1, toward (s z.1) (t z.1) z.2)) (by fun_prop)))
  have h₃ : A.Pl (fun z : P × I => ρ (z.1, t z.1)) fun z => A.T (fun r => ρ (z.1, r))
      (toward (s z.1) (t z.1) (σ z.2)) (t z.1) (b (ρ (z.1, toward (s z.1) (t z.1) (σ z.2)))) := by
    have k := continuous_toward hs' ht' (τ := fun z : P × I => σ z.2) (by fun_prop)
    exact hA.T (ρ := fun y : (P × I) × I => ρ (y.1.1, y.2)) hρ' k ht'
      (hb.pl (K.comp hρ (g := fun z : P × I => (z.1, toward (s z.1) (t z.1) (σ z.2)))
        (by fun_prop)))
  have h₂ : A.Pl (fun z : P × I => ρ (z.1, t z.1)) fun z => A.T (fun r => ρ (z.1, r))
      (s z.1) (t z.1) ((q z.1).at (mid (side (s z.1) (t z.1)) z.2)) := by
    have k := continuous_mid hd (τ := fun z : P × I => z.2) (by fun_prop) fun _ => side_le _ _
    exact hA.T (ρ := fun y : (P × I) × I => ρ (y.1.1, y.2)) hρ' hs' ht'
      (hA.comp hq.2.1 (g := fun z : P × I => (z.1, mid (side (s z.1) (t z.1)) z.2)) (by fun_prop))
  have hR : K.Pl fun z : P × I => ρ (z.1, t z.1) :=
    K.comp hρ (g := fun z : P × I => (z.1, t z.1)) (by fun_prop)
  have hd' := continuous_side hs ht
  have c₁ : Continuous fun p => cl (side (s p) (t p)) := continuous_cl.comp hd'
  have c₂ : Continuous fun p => cl (1 - side (s p) (t p)) := continuous_cl.comp (by fun_prop)
  have v₁ : ∀ p, (cl (side (s p) (t p)) : ℝ) = side (s p) (t p) := fun p =>
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
      (show side (s p) (t p) ∈ Set.Icc (0 : ℝ) 1 from ⟨side_nonneg _ _, by
        have := side_le (s p) (t p); linarith⟩))
  have v₂ : ∀ p, (cl (1 - side (s p) (t p)) : ℝ) = 1 - side (s p) (t p) := fun p =>
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
      (show 1 - side (s p) (t p) ∈ Set.Icc (0 : ℝ) 1 from ⟨by
        have := side_le (s p) (t p); linarith, by have := side_nonneg (s p) (t p); linarith⟩))
  -- the values where two parts meet
  have m₁ : ∀ p (τ : I), (τ : ℝ) = side (s p) (t p) →
      A.T (fun r => ρ (p, r)) (toward (s p) (t p) τ) (t p) (a (ρ (p, toward (s p) (t p) τ))) =
        A.T (fun r => ρ (p, r)) (s p) (t p) ((q p).at (mid (side (s p) (t p)) τ)) := by
    intro p τ h
    rw [toward_side h.ge, mid_start _ _ h, (hq.2.2 p).1]
  have m₂ : ∀ p (τ : I), (τ : ℝ) = 1 - side (s p) (t p) →
      A.T (fun r => ρ (p, r)) (s p) (t p) ((q p).at (mid (side (s p) (t p)) τ)) =
        A.T (fun r => ρ (p, r)) (toward (s p) (t p) (σ τ)) (t p)
          (b (ρ (p, toward (s p) (t p) (σ τ)))) := by
    intro p τ h
    rw [toward_side (by rw [unitInterval.coe_symm_eq, h]; linarith), mid_end (side_le _ _) _ h,
      (hq.2.2 p).2]
  have hR' : K.Pl fun p => ρ (p, t p) := K.comp hρ (g := fun p => (p, t p)) (by fun_prop)
  have l : ∀ {p : P} {τ : I}, τ ≤ cl (side (s p) (t p)) ↔ (τ : ℝ) ≤ side (s p) (t p) :=
    fun {p τ} => Subtype.coe_le_coe.symm.trans (by rw [v₁ p])
  have l' : ∀ {p : P} {τ : I}, τ ≤ cl (1 - side (s p) (t p)) ↔ (τ : ℝ) ≤ 1 - side (s p) (t p) :=
    fun {p τ} => Subtype.coe_le_coe.symm.trans (by rw [v₂ p])
  refine hA.glue_const (ρ := fun p => ρ (p, t p)) hR' c₁ h₁ (hA.glue_const hR' c₂ h₂ h₃
    (w := fun z => if (z.2 : ℝ) ≤ 1 - side (s z.1) (t z.1) then
      A.T (fun r => ρ (z.1, r)) (s z.1) (t z.1) ((q z.1).at (mid (side (s z.1) (t z.1)) z.2))
      else A.T (fun r => ρ (z.1, r)) (toward (s z.1) (t z.1) (σ z.2)) (t z.1)
        (b (ρ (z.1, toward (s z.1) (t z.1) (σ z.2)))))
    (fun z h => if_pos (l'.1 h)) fun z h => ?_) (fun z h => if_pos (l.1 h)) fun z h => ?_
  · have h : 1 - side (s z.1) (t z.1) ≤ z.2 := by rw [← v₂]; exact h
    by_cases k : (z.2 : ℝ) ≤ 1 - side (s z.1) (t z.1)
    · exact (if_pos k).trans (m₂ _ _ (k.antisymm h))
    · exact if_neg k
  · have h : side (s z.1) (t z.1) ≤ z.2 := by rw [← v₁]; exact h
    by_cases k : (z.2 : ℝ) ≤ side (s z.1) (t z.1)
    · refine (if_pos k).trans ((m₁ _ _ (k.antisymm h)).trans (if_pos ?_).symm)
      have := side_le (s z.1) (t z.1); linarith
    · exact if_neg k

theorem id (hA : Fib K A) (ha : TmOk K a A) (hb : TmOk K b A) : Fib K (A.id a b) where
  toOk := hA.toOk.id a b
  T {P _ ρ s t q} hρ hs ht hq := by
    have h := hA.id_pieces ha hb hρ hs ht hq
    refine ⟨fun _ => rfl, ?_, fun p => ?_⟩
    · refine Eq.mp (congrArg _ (funext fun z => ?_)) h
      exact (V.at_path (hA.shape h z)).symm
    · have hρ' := K.at hρ p
      have ha' := ha.pl hρ'
      have hb' := hb.pl hρ'
      refine ⟨(V.at_path (hA.shape h (p, 0))).trans ?_,
        (V.at_path (hA.shape h (p, 1))).trans ?_⟩
      · refine (if_pos (side_nonneg _ _)).trans ?_
        rw [toward_zero]
        exact hA.T_self hρ' (hA.mem ha' (t p))
      · have k := side_le (s p) (t p)
        have k' := side_nonneg (s p) (t p)
        have k₁ : ¬ ((1 : I) : ℝ) ≤ side (s p) (t p) := by
          rw [Set.Icc.coe_one]; linarith
        refine (if_neg k₁).trans ?_
        by_cases k₂ : ((1 : I) : ℝ) ≤ 1 - side (s p) (t p)
        · refine (if_pos k₂).trans ?_
          rw [Set.Icc.coe_one] at k₂
          have k₃ : side (s p) (t p) = 0 := by linarith
          have e : s p = t p := by
            have : |((t p : I) : ℝ) - s p| = 0 := by unfold side at k₃; linarith
            exact Subtype.ext (sub_eq_zero.1 (abs_eq_zero.1 this)).symm
          have e' : (q p).at 1 = b (ρ (p, s p)) := (hq.2.2 p).2
          rw [k₃, mid_zero, e', e]
          exact hA.T_self hρ' (hA.mem hb' (t p))
        · refine (if_neg k₂).trans ?_
          rw [unitInterval.symm_one, toward_zero]
          exact hA.T_self hρ' (hA.mem hb' (t p))
  T_self {γ s q} hγ hq := by
    refine V.path_ext (s := A.sh) rfl (hq.1 ()) fun τ => ?_
    have hm : ∀ τ, A.Mem (γ s) (q.at τ) := fun τ => hA.mem hq.2.1 ((), τ)
    have e : A.idT a b γ s s q τ = q.at τ := by
      unfold STy.idT
      rw [side_self, mid_zero, toward_self]
      split_ifs with h h'
      · have : τ = 0 := le_antisymm h τ.2.1
        rw [this, (hq.2.2 ()).1]
        exact hA.T_self hγ (hA.mem (ha.pl hγ) s)
      · exact hA.T_self hγ (hm τ)
      · exact absurd (by rw [sub_zero]; exact τ.2.2) h'
    refine (V.at_path ?_).trans e
    rw [e]; exact (hm τ).shape hA.toOk
  glue {P _ ρ φ w} hρ hφ h h' := by
    refine ⟨glue_pt (C := fun z => (w z).1 = _) h.1 h'.1, ?_,
      glue_pt (C := fun z => (w z).at 0 = a (ρ z) ∧ (w z).at 1 = b (ρ z)) h.2.2 h'.2.2⟩
    -- move the time of the path to the parameters
    have hc := hA.glue (P := P × I) (ρ := fun z => ρ (z.1.1, z.2)) (φ := fun p => φ p.1)
      (w := fun z => (w (z.1.1, z.2)).at z.1.2)
      (K.comp hρ (g := fun z : (P × I) × I => (z.1.1, z.2)) (by fun_prop)) (by fun_prop)
      (hA.comp h.2.1 (g := fun z : (P × I) × I => ((z.1.1, z.2), z.1.2)) (by fun_prop))
      (hA.comp h'.2.1 (g := fun z : (P × I) × I => ((z.1.1, z.2), z.1.2)) (by fun_prop))
    exact hA.comp hc (g := fun z : (P × I) × I => ((z.1.1, z.2), z.1.2)) (by fun_prop)

end Fib

end Plot

end ComputationalPaths.DependentPath
