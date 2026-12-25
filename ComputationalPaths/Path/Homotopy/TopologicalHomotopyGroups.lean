/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Convex.Contractible
import ComputationalPaths.Path.Basic.Core

/-!
# Homotopy Groups of Topological Spaces

The loop quotients of this library have one element for every type, because `RwEq` joins any
two parallel paths.  So notions that are defined by homotopy groups need the homotopy groups
of topological spaces, which are Mathlib's `HomotopyGroup`.  This file adds what the files on
Eilenberg-MacLane spaces, Postnikov towers, CW approximation, Whitehead's theorem and surgery
need.

## Main results

- `piMap`: the map on homotopy groups that a pointed continuous map induces, with its functor
  laws (`piMap_id`, `piMap_comp`) and `piMap_mul`: it is a homomorphism
- `IsWeakEquiv`, `IsKConnected`: weak homotopy equivalences and `k`-connected maps
- `IsWeakEquiv.of_comp`: a two-out-of-three law
- `TopologicalKSpace`: a space with one homotopy group
- `circleKSpace`: the circle is a `K(ℤ, 1)`
- `circle_trivial_at`, `circle_not_trivial_at`: the groups of the circle at any point, by
  translation
- `circle_not_trivial`: the fundamental group of the circle has more than one element

## References

- Hatcher, *Algebraic Topology*, Sections 4.1 and 4.2
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace TopologicalHomotopyGroups

open scoped Topology unitInterval Topology.Homotopy

noncomputable section

universe u v w

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
variable {Z : Type w} [TopologicalSpace Z] {N : Type}

/-! ## Induced maps -/

/-- Compose a cube that is constant on its boundary with a pointed map. -/
def genLoopMap (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) (p : GenLoop N X x) :
    GenLoop N Y y :=
  ⟨f.comp p.1, fun t ht => (_root_.congrArg f (p.2 t ht)).trans h⟩

@[simp] theorem genLoopMap_apply (f : C(X, Y)) {x : X} {y : Y} (h : f x = y)
    (p : GenLoop N X x) (t : N → I) : genLoopMap f h p t = f (p t) := rfl

/-- The map on homotopy groups induced by a continuous map that sends `x` to `y`. -/
def piMap (N : Type) (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) :
    HomotopyGroup N X x → HomotopyGroup N Y y :=
  Quotient.map (genLoopMap f h) fun _ _ H => H.comp_continuousMap f

theorem piMap_mk (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) (p : GenLoop N X x) :
    piMap N f h (Quotient.mk _ p) = Quotient.mk _ (genLoopMap f h p) := rfl

/-- The identity induces the identity. -/
theorem piMap_id {x : X} (a : HomotopyGroup N X x) :
    piMap N (ContinuousMap.id X) rfl a = a := by
  induction a using Quotient.inductionOn with
  | _ p => rfl

/-- The map induced by a composite is the composite of the induced maps. -/
theorem piMap_comp (g : C(Y, Z)) (f : C(X, Y)) {x : X} {y : Y} {z : Z} (hf : f x = y)
    (hg : g y = z) (a : HomotopyGroup N X x) :
    piMap N (g.comp f) ((_root_.congrArg g hf).trans hg) a = piMap N g hg (piMap N f hf a) := by
  induction a using Quotient.inductionOn with
  | _ p => rfl

/-- Equal maps induce equal maps. -/
theorem piMap_congr {f g : C(X, Y)} (hfg : f = g) {x : X} {y : Y} (hf : f x = y)
    (hg : g x = y) : piMap N f hf = piMap N g hg := by
  subst hfg; rfl

/-- Changing the name of the target point doesn't matter. -/
theorem bijective_piMap_iff (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) :
    Function.Bijective (piMap N f h) ↔ Function.Bijective (piMap N f (rfl : f x = f x)) := by
  subst h; rfl

/-- A map with a continuous left inverse is injective on homotopy groups. -/
theorem piMap_injective {f : C(X, Y)} {g : C(Y, X)} (hgf : g.comp f = ContinuousMap.id X) {x : X}
    {y : Y} (h : f x = y) : Function.Injective (piMap N f h) := by
  have hg : g y = x := by rw [← h]; exact DFunLike.congr_fun hgf x
  have key : ∀ a : HomotopyGroup N X x, piMap N g hg (piMap N f h a) = a := fun a =>
    (piMap_comp g f h hg a).symm.trans ((congrFun (piMap_congr hgf _ rfl) a).trans (piMap_id a))
  exact fun a b e => (key a).symm.trans ((_root_.congrArg _ e).trans (key b))

theorem piMap_transAt [DecidableEq N] (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) (i : N)
    (p q : GenLoop N X x) :
    genLoopMap f h (GenLoop.transAt i p q) =
      GenLoop.transAt i (genLoopMap f h p) (genLoopMap f h q) := by
  ext t
  simp only [genLoopMap_apply, GenLoop.transAt, GenLoop.coe_copy]
  split_ifs <;> rfl

/-- The induced map is a homomorphism. -/
theorem piMap_mul [DecidableEq N] [Nonempty N] (f : C(X, Y)) {x : X} {y : Y} (h : f x = y)
    (a b : HomotopyGroup N X x) : piMap N f h (a * b) = piMap N f h a * piMap N f h b := by
  induction a using Quotient.inductionOn with
  | _ p =>
    induction b using Quotient.inductionOn with
    | _ q =>
      let i : N := Classical.arbitrary N
      have h₁ := HomotopyGroup.mul_spec (i := i) (p := p) (q := q)
      have h₂ := HomotopyGroup.mul_spec (i := i) (p := genLoopMap f h p) (q := genLoopMap f h q)
      dsimp only at h₁ h₂
      rw [h₁, piMap_mk, piMap_transAt, piMap_mk, piMap_mk]
      exact h₂.symm

/-- The induced map sends the class of the constant cube to the class of the constant cube. -/
theorem piMap_const (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) :
    piMap N f h (Quotient.mk _ GenLoop.const) = Quotient.mk _ GenLoop.const :=
  _root_.congrArg (Quotient.mk _) (GenLoop.ext _ _ fun _ => h)

/-- The induced map as a homomorphism of groups. -/
def piHom (N : Type) [DecidableEq N] [Nonempty N] (f : C(X, Y)) {x : X} {y : Y}
    (h : f x = y) : HomotopyGroup N X x →* HomotopyGroup N Y y :=
  MonoidHom.mk' (piMap N f h) (piMap_mul f h)

/-! ## Weak equivalences and `k`-connected maps -/

/-- A weak homotopy equivalence: a bijection on path components and on all homotopy groups at
every point (Hatcher, Section 4.1).  The condition `onto` says that every component of `Y` is
met.  It follows from the other one unless `X` is empty. -/
structure IsWeakEquiv (f : C(X, Y)) : Prop where
  /-- Every point of `Y` is joined to a point of the image. -/
  onto : ∀ y : Y, ∃ x : X, Joined (f x) y
  /-- The induced maps are bijective.  Degree 0 is path components. -/
  bijective : ∀ (n : ℕ) (x : X), Function.Bijective (piMap (Fin n) f (rfl : f x = f x))

/-- A `k`-connected map: bijective on `π_i` for `i < k` and surjective on `π_k`, at every
point (Hatcher, Section 4.1). -/
structure IsKConnected (k : ℕ) (f : C(X, Y)) : Prop where
  /-- Every point of `Y` is joined to a point of the image. -/
  onto : ∀ y : Y, ∃ x : X, Joined (f x) y
  /-- Below degree `k` the induced maps are bijective. -/
  bijective : ∀ i, i < k → ∀ x : X, Function.Bijective (piMap (Fin i) f (rfl : f x = f x))
  /-- In degree `k` the induced maps are surjective. -/
  surjective : ∀ x : X, Function.Surjective (piMap (Fin k) f (rfl : f x = f x))

theorem IsWeakEquiv.id (X : Type u) [TopologicalSpace X] :
    IsWeakEquiv (ContinuousMap.id X) where
  onto := fun y => ⟨y, Joined.refl y⟩
  bijective := fun n x => by
    have h : piMap (Fin n) (ContinuousMap.id X) (rfl : ContinuousMap.id X x = _) = _root_.id :=
      funext piMap_id
    rw [h]
    exact Function.bijective_id

/-- A weak equivalence is `k`-connected for every `k`. -/
theorem IsWeakEquiv.isKConnected {f : C(X, Y)} (h : IsWeakEquiv f) (k : ℕ) :
    IsKConnected k f :=
  ⟨h.onto, fun i _ x => h.bijective i x, fun x => (h.bijective k x).2⟩

/-- A `(k + 1)`-connected map is `k`-connected. -/
theorem IsKConnected.pred {f : C(X, Y)} {k : ℕ} (h : IsKConnected (k + 1) f) :
    IsKConnected k f :=
  ⟨h.onto, fun i hi x => h.bijective i (Nat.lt_succ_of_lt hi) x,
    fun x => (h.bijective k (Nat.lt_succ_self k) x).2⟩

/-- If `f` and `g ∘ f` are bijective on `π_N`, so is `g` at the points of the image. -/
theorem bijective_of_comp (g : C(Y, Z)) (f : C(X, Y)) (x : X)
    (hf : Function.Bijective (piMap N f (rfl : f x = f x)))
    (hgf : Function.Bijective (piMap N (g.comp f) (rfl : g.comp f x = g.comp f x))) :
    Function.Bijective (piMap N g (rfl : g (f x) = g (f x))) := by
  have h : piMap N (g.comp f) (rfl : g.comp f x = g.comp f x) =
      piMap N g (rfl : g (f x) = g (f x)) ∘ piMap N f (rfl : f x = f x) :=
    funext fun a => piMap_comp g f rfl rfl a
  rw [h] at hgf
  exact (Function.Bijective.of_comp_iff _ hf).1 hgf

/-- If `g` and `g ∘ f` are weak equivalences, so is `f`, as soon as every component of `Y` is
met by the image of `f`. -/
theorem IsWeakEquiv.of_comp {g : C(Y, Z)} {f : C(X, Y)} (hg : IsWeakEquiv g)
    (hgf : IsWeakEquiv (g.comp f)) (onto : ∀ y : Y, ∃ x : X, Joined (f x) y) :
    IsWeakEquiv f where
  onto := onto
  bijective := fun n x => by
    have h : piMap (Fin n) (g.comp f) (rfl : g.comp f x = g.comp f x) =
        piMap (Fin n) g (rfl : g (f x) = g (f x)) ∘ piMap (Fin n) f (rfl : f x = f x) :=
      funext fun a => piMap_comp g f rfl rfl a
    have hb := hgf.bijective n x
    rw [h] at hb
    exact (Function.Bijective.of_comp_iff' (hg.bijective n (f x)) _).1 hb

/-! ## Spaces with trivial groups -/

/-- A space with one point has trivial homotopy groups. -/
theorem subsingleton_of_subsingleton [Subsingleton X] (N : Type) (x : X) :
    Subsingleton (HomotopyGroup N X x) := by
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn with
  | _ p =>
    induction b using Quotient.inductionOn with
    | _ q => exact _root_.congrArg _ (GenLoop.ext _ _ fun _ => Subsingleton.elim _ _)

/-- The higher homotopy groups of a discrete space are trivial. -/
theorem subsingleton_of_discrete [DiscreteTopology X] (N : Type) [Nonempty N] (x : X) :
    Subsingleton (HomotopyGroup N X x) := by
  have key : ∀ p : GenLoop N X x, p = GenLoop.const := by
    intro p
    ext t
    have h0 : p (fun _ => 0) = x := p.2 _ ⟨Classical.arbitrary N, Or.inl rfl⟩
    exact (PreconnectedSpace.constant inferInstance p.1.continuous).trans h0
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn with
  | _ p =>
    induction b using Quotient.inductionOn with
    | _ q => rw [key p, key q]

/-! ## Eilenberg-MacLane spaces -/

/-- An Eilenberg-MacLane space `K(G, n + 1)`: the group in degree `n + 1` is isomorphic to `G`,
and the other homotopy groups, the components included, are trivial (Hatcher, Section 4.2).
Being a CW complex is not asked for. -/
structure TopologicalKSpace (G : Type v) [Group G] (n : ℕ) (X : Type u) [TopologicalSpace X]
    (x : X) where
  /-- The group in degree `n + 1`. -/
  iso : HomotopyGroup (Fin (n + 1)) X x ≃* G
  /-- The other groups have one element. -/
  trivial_of_ne : ∀ k, k ≠ n + 1 → Subsingleton (HomotopyGroup (Fin k) X x)

/-- The homotopy groups in degree `n + 1` of two spaces `K(G, n + 1)` are isomorphic. -/
def TopologicalKSpace.compare {G : Type v} [Group G] {n : ℕ} {x : X} {y : Y}
    (K : TopologicalKSpace G n X x) (L : TopologicalKSpace G n Y y) :
    HomotopyGroup (Fin (n + 1)) X x ≃* HomotopyGroup (Fin (n + 1)) Y y :=
  K.iso.trans L.iso.symm

/-- A space can be `K(G, n + 1)` in two degrees only if `G` is trivial. -/
theorem TopologicalKSpace.subsingleton_of_ne {G : Type v} [Group G] {n m : ℕ} {x : X}
    (K : TopologicalKSpace G n X x) (L : TopologicalKSpace G m X x) (h : n ≠ m) :
    Subsingleton G :=
  haveI := L.trivial_of_ne (n + 1) (fun e => h (Nat.succ.inj e))
  K.iso.symm.toEquiv.injective.subsingleton

/-! ### The circle -/

/-- The circle as `ℝ/ℤ`. -/
abbrev Circle : Type := AddCircle (1 : ℝ)

/-- The covering of the circle by the line. -/
def cover : C(ℝ, Circle) := ⟨fun t => (t : Circle), AddCircle.continuous_mk' 1⟩

theorem cover_isCovering : IsCoveringMap (cover : ℝ → Circle) :=
  AddCircle.isCoveringMap_coe 1

theorem cover_eq_zero_iff (t : ℝ) : cover t = 0 ↔ ∃ n : ℤ, (n : ℝ) = t := by
  show (t : Circle) = 0 ↔ _
  rw [AddCircle.coe_eq_zero_iff]
  simp

theorem cover_sub (s t : ℝ) : cover (s - t) = cover s - cover t := rfl

/-- Multiplication on the unit interval is continuous. -/
theorem continuous_interval_mul {A : Type*} [TopologicalSpace A] {f g : A → I}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun a => f a * g a :=
  Continuous.subtype_mk ((continuous_subtype_val.comp hf).mul (continuous_subtype_val.comp hg)) _

/-- Every map from a cube to the circle that sends the corner `0` to the base point lifts to
the line, with the corner going to `0`. -/
theorem exists_lift (f : C(N → I, Circle)) (h0 : f (fun _ => 0) = 0) :
    ∃ F : C(N → I, ℝ), (∀ t, cover (F t) = f t) ∧ F (fun _ => 0) = 0 := by
  let H : C(I × (N → I), Circle) :=
    f.comp ⟨fun p i => p.1 * p.2 i, by
      exact continuous_pi fun i => continuous_interval_mul continuous_fst
        ((continuous_apply i).comp continuous_snd)⟩
  have hH : ∀ t, H (0, t) = cover ((ContinuousMap.const _ (0 : ℝ) : C(N → I, ℝ)) t) := by
    intro t
    show f (fun i => 0 * t i) = cover 0
    have : (fun i => 0 * t i) = fun _ : N => (0 : I) := funext fun i => zero_mul _
    rw [this, h0]
    exact ((cover_eq_zero_iff 0).2 ⟨0, by simp⟩).symm
  let L := cover_isCovering.liftHomotopy H (ContinuousMap.const _ (0 : ℝ)) hH
  have hL : ∀ t : N → I, cover (L (1, t)) = f t := fun t =>
    (congrFun (cover_isCovering.liftHomotopy_lifts H _ hH) (1, t)).trans
      (_root_.congrArg f (funext fun i => one_mul (t i)))
  refine ⟨⟨fun t => L (1, t) - L (1, fun _ => 0), by fun_prop⟩, fun t => ?_, sub_self _⟩
  show cover (L (1, t) - L (1, fun _ => 0)) = f t
  rw [cover_sub, hL, hL, h0, sub_zero]

/-- A continuous function on an interval with integer values has equal end values. -/
theorem integer_path_const (g : C(I, ℝ)) (hg : ∀ s, ∃ n : ℤ, (n : ℝ) = g s) : g 0 = g 1 := by
  choose n hn using hg
  have hc : Continuous n := by
    refine Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 ?_
    have : (Int.cast ∘ n : I → ℝ) = g := funext hn
    rw [this]
    exact g.continuous
  rw [← hn 0, ← hn 1, PreconnectedSpace.constant inferInstance hc]

/-- A lift that is an integer on the boundary of the cube and `0` at the corner is `0` on the
boundary, if the cube has at least two directions. -/
theorem lift_boundary [DecidableEq N] [Nontrivial N] (F : C(N → I, ℝ))
    (hF : ∀ t ∈ Cube.boundary N, ∃ n : ℤ, (n : ℝ) = F t) (h0 : F (fun _ => 0) = 0) :
    ∀ t ∈ Cube.boundary N, F t = 0 := by
  -- moving all coordinates but the `i`-th to `0` stays in the boundary
  have move : ∀ (t : N → I) (i : N), (t i = 0 ∨ t i = 1) →
      F t = F (fun j => if j = i then t i else 0) := by
    intro t i hi
    let γ : C(I, N → I) := ⟨fun s j => if j = i then t i else unitInterval.symm s * t j, by
      refine continuous_pi fun j => ?_
      by_cases h : j = i
      · simp only [h, if_true]; exact continuous_const
      · simp only [h, if_false]
        exact continuous_interval_mul unitInterval.continuous_symm continuous_const⟩
    have h := integer_path_const (F.comp γ) fun s =>
      hF _ ⟨i, by show (if i = i then t i else _) = 0 ∨ (if i = i then t i else _) = 1; simpa⟩
    have e0 : γ 0 = t := funext fun j => by
      show (if j = i then t i else unitInterval.symm 0 * t j) = t j
      split_ifs with h
      · rw [h]
      · rw [unitInterval.symm_zero, one_mul]
    have e1 : γ 1 = fun j => if j = i then t i else 0 := funext fun j => by
      show (if j = i then t i else unitInterval.symm 1 * t j) = _
      split_ifs with h
      · rfl
      · rw [unitInterval.symm_one, zero_mul]
    have h' : F (γ 0) = F (γ 1) := h
    rwa [e0, e1] at h'
  rintro t ⟨i, hi⟩
  obtain ⟨j, hj⟩ := exists_ne i
  rw [move t i hi, move (fun k => if k = i then t i else 0) j (Or.inl (if_neg hj)), ← h0]
  refine _root_.congrArg F (funext fun k => ?_)
  simp only [if_neg hj]
  split_ifs <;> rfl

/-- A generalized loop in the circle is trivial if it has a lift that vanishes on the
boundary. -/
theorem trivial_of_lift (p : GenLoop N Circle 0) (F : C(N → I, ℝ)) (hF : ∀ t, cover (F t) = p t)
    (hb : ∀ t ∈ Cube.boundary N, F t = 0) :
    (Quotient.mk _ p : HomotopyGroup N Circle 0) = Quotient.mk _ GenLoop.const := by
  have c0 : cover 0 = 0 := (cover_eq_zero_iff 0).2 ⟨0, by simp⟩
  refine Quotient.sound ⟨⟨⟨⟨fun q => cover ((1 - (q.1 : ℝ)) * F q.2), by fun_prop⟩, fun t => ?_,
    fun t => ?_⟩, fun s t ht => ?_⟩⟩
  · show cover ((1 - ((0 : I) : ℝ)) * F t) = p t
    simp [hF]
  · show cover ((1 - ((1 : I) : ℝ)) * F t) = 0
    simp [c0]
  · show cover ((1 - (s : ℝ)) * F t) = p t
    rw [hb t ht, mul_zero, ← hF t, hb t ht]

/-- The homotopy groups of the circle other than the first are trivial. -/
theorem circle_trivial_of_ne (k : ℕ) (hk : k ≠ 1) :
    Subsingleton (HomotopyGroup (Fin k) Circle 0) := by
  have key : ∀ a : HomotopyGroup (Fin k) Circle 0, a = Quotient.mk _ GenLoop.const := by
    intro a
    induction a using Quotient.inductionOn with
    | _ p =>
      match k, hk, p with
      | 0, _, p =>
        obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (p fun _ => 0)
        refine trivial_of_lift p (.const _ r) (fun t => ?_) (fun t ht => ht.elim fun i _ => i.elim0)
        exact hr.trans (_root_.congrArg p (Subsingleton.elim _ _))
      | k + 2, _, p =>
        obtain ⟨F, hF, h0⟩ := exists_lift p.1 (p.2 _ ⟨0, Or.inl rfl⟩)
        exact trivial_of_lift p F hF (lift_boundary F
          (fun t ht => (cover_eq_zero_iff _).1 ((hF t).trans (p.2 t ht))) h0)
  exact ⟨fun a b => (key a).trans (key b).symm⟩

/-- A translation of the circle. -/
def translate (c : Circle) : C(Circle, Circle) := ⟨fun x => x + c, by fun_prop⟩

/-- The translation that moves `x` to 0 is injective on homotopy groups. -/
theorem translate_injective (N : Type) (x : Circle) :
    Function.Injective (piMap N (translate (-x)) (add_neg_cancel x : translate (-x) x = 0)) :=
  piMap_injective (f := translate (-x)) (g := translate x)
    (ContinuousMap.ext fun y => neg_add_cancel_right y x) _

/-- The homotopy groups of the circle other than the first are trivial at every point. -/
theorem circle_trivial_at (k : ℕ) (hk : k ≠ 1) (x : Circle) :
    Subsingleton (HomotopyGroup (Fin k) Circle x) :=
  haveI := circle_trivial_of_ne k hk
  (translate_injective (Fin k) x).subsingleton

/-- The integers as a subgroup of the line. -/
def integerEquiv : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) ≃* Multiplicative ℤ :=
  AddEquiv.toMultiplicative
    (AddEquiv.ofBijective (zmultiplesHom (AddSubgroup.zmultiples (1 : ℝ)) ⟨1, 1, one_smul _ _⟩)
      ⟨fun a b h => by
        have h' := _root_.congrArg Subtype.val h
        simpa using h', by
        rintro ⟨_, n, rfl⟩
        exact ⟨n, Subtype.ext (by simp)⟩⟩).symm

/-- The fundamental group of the circle is infinite cyclic. -/
def circlePiOne : HomotopyGroup (Fin 1) Circle 0 ≃* Multiplicative ℤ :=
  HomotopyGroup.pi1MulEquivFundamentalGroup.trans
    (((AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).fundamentalGroupEquiv
      ⟨0, QuotientAddGroup.mk_zero _⟩).trans
      ((MulEquiv.op integerEquiv).trans MulOpposite.opMulEquiv.symm))

/-- **The circle is a `K(ℤ, 1)`.** -/
def circleKSpace : TopologicalKSpace (Multiplicative ℤ) 0 Circle 0 where
  iso := circlePiOne
  trivial_of_ne := circle_trivial_of_ne

/-- The fundamental group of the circle has more than one element. -/
theorem circle_not_trivial : ¬ Subsingleton (HomotopyGroup (Fin 1) Circle 0) := by
  intro h
  have := circlePiOne.symm.toEquiv.injective.subsingleton
  exact absurd (Subsingleton.elim (Multiplicative.ofAdd (0 : ℤ)) (Multiplicative.ofAdd 1))
    (by decide)

/-- The fundamental group of the circle is not trivial at any point. -/
theorem circle_not_trivial_at (x : Circle) : ¬ Subsingleton (HomotopyGroup (Fin 1) Circle x) := by
  intro h
  have hi : Function.Injective (piMap (Fin 1) (translate x)
      (zero_add x : translate x 0 = x)) :=
    piMap_injective (f := translate x) (g := translate (-x))
      (ContinuousMap.ext fun y => add_neg_cancel_right y x) _
  exact circle_not_trivial hi.subsingleton

/-- The map from the circle to a point is `1`-connected, but it isn't a weak equivalence. -/
theorem circle_to_point :
    IsKConnected 1 (ContinuousMap.const Circle ()) ∧
      ¬ IsWeakEquiv (ContinuousMap.const Circle ()) := by
  constructor
  · refine ⟨fun _ => ⟨0, Joined.refl _⟩, fun i hi x => ?_, fun x b => ?_⟩
    · obtain rfl : i = 0 := by omega
      have := subsingleton_of_subsingleton (Fin 0) ()
      have : Subsingleton (HomotopyGroup (Fin 0) Circle x) :=
        have := circle_trivial_of_ne 0 (by decide)
        have : Subsingleton (ZerothHomotopy Circle) :=
          (HomotopyGroup.pi0EquivZerothHomotopy (x := (0 : Circle))).symm.injective.subsingleton
        (HomotopyGroup.pi0EquivZerothHomotopy (x := x)).injective.subsingleton
      exact ⟨fun _ _ _ => Subsingleton.elim _ _,
        fun b => ⟨Quotient.mk _ GenLoop.const, Subsingleton.elim _ b⟩⟩
    · have := subsingleton_of_subsingleton (Fin 1) ()
      exact ⟨Quotient.mk _ GenLoop.const, Subsingleton.elim _ b⟩
  · intro h
    have := subsingleton_of_subsingleton (Fin 1) ()
    exact circle_not_trivial (h.bijective 1 0).1.subsingleton

/-- The value of the isomorphism at a product, as a computational path. -/
def TopologicalKSpace.isoMulPath {G : Type v} [Group G] {n : ℕ} {x : X}
    (K : TopologicalKSpace G n X x) (a b : HomotopyGroup (Fin (n + 1)) X x) :
    ComputationalPaths.Path (K.iso (a * b)) (K.iso a * K.iso b) :=
  ComputationalPaths.Path.stepChain (map_mul K.iso a b)

end

end TopologicalHomotopyGroups
end Homotopy
end Path
end ComputationalPaths
