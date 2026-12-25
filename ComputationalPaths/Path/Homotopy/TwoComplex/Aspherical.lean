/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.TwoComplex.Exact
import Mathlib.GroupTheory.OrderOfElement

/-!
# Aspherical 2-complexes

A 2-complex is *aspherical* if any two derivations of the same equality are equal.

* `aspherical_iff_injective`: this holds exactly when the boundary is injective at every vertex.
* `aspherical_of_private`: a criterion.  Each cell has an edge that no other cell has.  The cell
  runs through this edge once, or it runs through it twice and the loop between the two places
  has infinite order.  Then the complex is aspherical.
* `weigh`, `not_isOfFinOrder_of_weigh`: a way to see that a loop has infinite order, by weights on
  the edges that sum to zero around each cell.

The reason behind the criterion is `eq_zero_of_periodic`: a function with finite support that a
map without periodic points sends to a multiple of itself is zero.

"Aspherical" is used here for presentations.  It says that the second homotopy group vanishes.
That the universal cover is contractible is the usual meaning; for a complex of dimension two it
follows by the theorems of Hurewicz and Whitehead, which are not used here.
-/

namespace ComputationalPaths

open TypedPath

universe u

namespace TwoComplex

variable {X : TwoComplex.{u}} {u v w : X.graph.Vertex}

variable (X) in
/-- Any two derivations of the same equality are equal. -/
def Aspherical : Prop :=
  ∀ ⦃v w : X.graph.Vertex⦄ (p q : BasePath X.graph v w) (d e : Deriv X p q), DerivEq d e

/-- **Asphericity is injectivity of the boundary.** -/
theorem aspherical_iff_injective :
    X.Aspherical ↔ ∀ v, Function.Injective (boundary (X := X) (v := v)) := by
  constructor
  · intro h v
    refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    obtain ⟨d, rfl⟩ := exists_uses_of_boundary hc
    induction d using Hom₂.ind with | _ d =>
    exact (h _ _ d (.law (.rfl _))).uses_eq
  · intro h v w p q d e
    exact derivEq_iff_uses.2 (h v ((boundary_uses d).trans (boundary_uses e).symm))

/-- A complex is aspherical exactly when its second homotopy groups vanish. -/
theorem aspherical_iff_piTwo : X.Aspherical ↔ ∀ v, Subsingleton (PiTwo X v) := by
  rw [aspherical_iff_injective]
  refine forall_congr' fun v => ?_
  rw [injective_iff_map_eq_zero]
  constructor
  · refine fun h => ⟨fun d e => PiTwo.uses_injective ?_⟩
    have key : ∀ d : PiTwo X v, d.uses = 0 := fun d =>
      h _ ((Hom₂.boundary_uses d).trans (sub_self _))
    rw [key, key]
  · intro h c hc
    obtain ⟨d, rfl⟩ := exists_uses_of_boundary hc
    exact congrArg PiTwo.uses (h.elim d 0)

/-! ## Finite support and maps without periodic points -/

/-- If a map without periodic points sends a function with finite support to a multiple of itself,
then the function is zero. -/
theorem eq_zero_of_periodic {α : Type*} {σ : α → α} (hσ : Function.Injective σ)
    (hp : ∀ x n, 0 < n → σ^[n] x ≠ x) {f : α →₀ ℤ} {m n : ℤ} (hm : m ≠ 0)
    (h : m • f.mapDomain σ + n • f = 0) : f = 0 := by
  by_contra hf
  obtain ⟨x, hx⟩ := Finsupp.ne_iff.1 hf
  have step : ∀ y, f y ≠ 0 → f (σ y) ≠ 0 := fun y hy hy' => by
    have := congrArg (Finsupp.applyAddHom (σ y)) h
    rw [map_add, map_zsmul, map_zsmul] at this
    simp [Finsupp.mapDomain_apply hσ, hy', hm, hy] at this
  have all : ∀ k, f (σ^[k] x) ≠ 0 := fun k => by
    induction k with
    | zero => exact hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact step _ ih
  have lt : ∀ i j, i < j → σ^[i] x ≠ σ^[j] x := fun i j hij e => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    rw [Nat.add_assoc, Function.iterate_add_apply] at e
    exact hp x _ (Nat.succ_pos k) (hσ.iterate i e).symm
  refine not_injective_infinite_finite
    (fun k => (⟨σ^[k] x, Finsupp.mem_support_iff.2 (all k)⟩ : f.support)) fun i j e => ?_
  have e := congrArg Subtype.val e
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd e (lt i j h)
  · exact h
  · exact absurd e.symm (lt j i h)

/-! ## The part of a count that belongs to one item -/

section Along

variable {I : X.graph.Vertex → X.graph.Vertex → Type u} {a b : X.graph.Vertex}

/-- An item at a place. -/
def At.of (i : I a b) (f : X.Arrow v a) : X.At I v := ⟨a, b, i, f⟩

theorem At.of_injective (i : I a b) : Function.Injective (At.of i : X.Arrow v a → X.At I v) :=
  fun _ _ h => by cases h; rfl

/-- The part of a count that belongs to one item: a count of places. -/
noncomputable def along (i : I a b) : X.Chain I v →+ (X.Arrow v a →₀ ℤ) :=
  Finsupp.comapDomain.addMonoidHom (At.of_injective i)

theorem along_apply (i : I a b) (c : X.Chain I v) (f : X.Arrow v a) :
    along i c f = c (.of i f) := rfl

@[simp] theorem along_single_of (i : I a b) (f : X.Arrow v a) (n : ℤ) :
    along i (Finsupp.single (.of i f) n) = Finsupp.single f n := by
  classical
  ext g
  simp [along_apply, Finsupp.single_apply, (At.of_injective i).eq_iff]

theorem along_single_of_ne {i : I a b} {s : X.At I v} (h : ∀ f, s ≠ .of i f) (n : ℤ) :
    along i (Finsupp.single s n) = 0 := by
  ext g
  exact Finsupp.single_eq_of_ne' (h g)

theorem along_shift (i : I a b) (g : X.Arrow u v) (c : X.Chain I v) :
    along i (shift g c) = (along i c).mapDomain g.trans := by
  refine DFunLike.congr_fun (f := (along i).comp (shift g))
    (g := (Finsupp.mapDomain.addMonoidHom g.trans).comp (along i))
    (Finsupp.addHom_ext fun s n => ?_) c
  by_cases h : ∃ f, s = .of i f
  · obtain ⟨f, rfl⟩ := h
    simp only [AddMonoidHom.comp_apply, shift_single, along_single_of,
      Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
    exact along_single_of i _ n
  · have h' : ∀ f, s.move g ≠ .of i f := by
      rintro f e
      obtain ⟨a', b', j, f'⟩ := s
      cases e
      exact h ⟨f', rfl⟩
    simp only [AddMonoidHom.comp_apply, shift_single, along_single_of_ne h',
      along_single_of_ne (not_exists.1 h), map_zero]

/-- A count is zero if all its parts are. -/
theorem eq_zero_of_along {c : X.Chain I v} (h : ∀ a b (i : I a b), along i c = 0) : c = 0 := by
  ext ⟨a, b, i, f⟩
  exact DFunLike.congr_fun (h a b i) f

end Along

/-! ## A criterion -/

/-- Put a count `κ` of arrows out of `a` at each place of a count of arrows to `a`. -/
noncomputable def spread {a i : X.graph.Vertex} (κ : X.Arrow a i →₀ ℤ) :
    (X.Arrow v a →₀ ℤ) →+ (X.Arrow v i →₀ ℤ) :=
  Finsupp.liftAddHom fun x => (zmultiplesHom _) (κ.mapDomain x.trans)

theorem spread_add {a i : X.graph.Vertex} (κ κ' : X.Arrow a i →₀ ℤ) (f : X.Arrow v a →₀ ℤ) :
    spread (κ + κ') f = spread κ f + spread κ' f := by
  refine DFunLike.congr_fun (f := spread (κ + κ')) (g := spread κ + spread κ')
    (Finsupp.addHom_ext fun x n => ?_) f
  simp [spread, Finsupp.mapDomain_add]

theorem spread_single {a i : X.graph.Vertex} (g : X.Arrow a i) (m : ℤ) (f : X.Arrow v a →₀ ℤ) :
    spread (Finsupp.single g m) f = m • f.mapDomain (·.trans g) := by
  refine DFunLike.congr_fun (f := spread (Finsupp.single g m))
    (g := (zsmulAddGroupHom m).comp
      (Finsupp.mapDomain.addMonoidHom fun f : X.Arrow v a => f.trans g))
    (Finsupp.addHom_ext fun x n => ?_) f
  have e : ∀ k l : ℤ, ∀ y : X.Arrow v i, k • Finsupp.single y l = Finsupp.single y (k * l) :=
    fun k l y => ((Finsupp.singleAddHom y).map_zsmul k l).symm
  simp [spread, e, mul_comm]

/-- An edge that belongs to no cell but `c`. -/
def Private {a b i j : X.graph.Vertex} (c : X.Cell a b) (e : X.graph.Edge i j) : Prop :=
  ∀ ⦃a' b'⦄ (c' : X.Cell a' b'),
    (⟨a', b', c'⟩ : Σ a b, X.Cell a b) ≠ ⟨a, b, c⟩ → along e (cellBoundary c') = 0

/-- The part of a boundary at a private edge comes from its cell. -/
theorem along_boundary {a b i j : X.graph.Vertex} {c : X.Cell a b} {e : X.graph.Edge i j}
    (h : Private c e) (z : X.Chain X.Cell v) :
    along e (boundary z) = spread (along e (cellBoundary c)) (along c z) := by
  refine DFunLike.congr_fun (f := (along e).comp boundary)
    (g := (spread (along e (cellBoundary c))).comp (along c))
    (Finsupp.addHom_ext fun s n => ?_) z
  simp only [AddMonoidHom.comp_apply, boundary_single, map_zsmul, along_shift]
  by_cases hs : ∃ f, s = .of c f
  · obtain ⟨f, rfl⟩ := hs
    change n • _ = spread _ (along c (Finsupp.single (.of c f) n))
    rw [along_single_of]
    simp only [spread, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]
    rfl
  · rw [along_single_of_ne (not_exists.1 hs), map_zero]
    obtain ⟨a', b', c', f⟩ := s
    rw [h c' fun k => hs ?_, Finsupp.mapDomain_zero, smul_zero]
    cases k
    exact ⟨f, rfl⟩

theorem arrow_trans_refl (f : X.Arrow v w) : f.trans (arr (.refl w)) = f := by
  induction f using Quotient.ind; exact arr_law (.trans_refl _)

theorem arrow_trans_symm (f : X.Arrow v w) : f.trans f.symm = arr (.refl v) := by
  induction f using Quotient.ind; exact arr_law (.trans_symm _)

theorem arrow_trans_injective (g : X.Arrow v w) :
    Function.Injective (fun f : X.Arrow u v => f.trans g) := fun f f' h => by
  have := congrArg (fun k : X.Arrow u w => k.trans g.symm) h
  simpa only [arrow_assoc, arrow_trans_symm, arrow_trans_refl] using this

/-- Composition with a loop of infinite order has no periodic points. -/
theorem iterate_trans_ne {k : X.Arrow w w} (hk : ¬ IsOfFinOrder k) (f : X.Arrow v w) (n : ℕ)
    (hn : 0 < n) : (fun f : X.Arrow v w => f.trans k)^[n] f ≠ f := by
  have key : ∀ n, (fun f : X.Arrow v w => f.trans k)^[n] f = f.trans (k ^ n) := fun n => by
    induction n with
    | zero => rw [pow_zero]; exact (arrow_trans_refl f).symm
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ]; exact arrow_assoc _ _ _
  rw [key]
  intro h
  refine hk (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ?_⟩)
  have := congrArg (f.symm.trans ·) h
  simp only [← arrow_assoc] at this
  have s : f.symm.trans f = arr (.refl w) := by
    induction f using Quotient.ind; exact arr_law (.symm_trans _)
  rw [s, arrow_refl_trans] at this
  exact this

/-- **A criterion for asphericity.**  Each cell has a private edge.  Either the cell runs through
it at one place only, or at two places and the loop between them has infinite order. -/
theorem aspherical_of_private
    (h : ∀ ⦃a b⦄ (c : X.Cell a b), ∃ (i j : X.graph.Vertex) (e : X.graph.Edge i j), Private c e ∧
      ((∃ (g : X.Arrow a i) (m : ℤ), m ≠ 0 ∧ along e (cellBoundary c) = Finsupp.single g m) ∨
        ∃ (g k : X.Arrow a i) (m n : ℤ), m ≠ 0 ∧ ¬ IsOfFinOrder (g.trans k.symm) ∧
          along e (cellBoundary c) = Finsupp.single g m + Finsupp.single k n)) :
    X.Aspherical := by
  refine aspherical_iff_injective.2 fun v => (injective_iff_map_eq_zero _).2 fun z hz =>
    eq_zero_of_along fun a b c => ?_
  obtain ⟨i, j, e, he, h⟩ := h c
  have hz : spread (along e (cellBoundary c)) (along c z) = 0 := by
    rw [← along_boundary he, hz, map_zero]
  rcases h with ⟨g, m, hm, k⟩ | ⟨g, k, m, n, hm, hk, e'⟩
  · rw [k, spread_single, smul_eq_zero_iff_right hm] at hz
    exact Finsupp.mapDomain_injective (arrow_trans_injective g)
      (hz.trans Finsupp.mapDomain_zero.symm)
  · rw [e', spread_add, spread_single, spread_single] at hz
    have hz := congrArg (Finsupp.mapDomain.addMonoidHom fun f : X.Arrow v i => f.trans k.symm) hz
    simp only [map_add, map_zsmul, map_zero, Finsupp.mapDomain.addMonoidHom_apply,
      ← Finsupp.mapDomain_comp] at hz
    have h₁ : (fun f : X.Arrow v i => f.trans k.symm) ∘ (fun f : X.Arrow v a => f.trans g) =
        fun f => f.trans (g.trans k.symm) := funext fun f => arrow_assoc _ _ _
    have h₂ : (fun f : X.Arrow v i => f.trans k.symm) ∘ (fun f : X.Arrow v a => f.trans k) = id :=
      funext fun f => (arrow_assoc _ _ _).trans (by rw [arrow_trans_symm, arrow_trans_refl]; rfl)
    rw [h₁, h₂, Finsupp.mapDomain_id] at hz
    exact eq_zero_of_periodic (arrow_trans_injective _) (iterate_trans_ne hk) hm hz

/-! ## Weights -/

section Weigh

variable {A : Type*} [AddCommGroup A]

/-- The sum of the weights of the edges of a base path. -/
def weigh {G : Graph.{u}} (ω : ∀ {v w : G.Vertex}, G.Edge v w → A) :
    {v w : G.Vertex} → BasePath G v w → A
  | _, _, .edge e => ω e
  | _, _, .refl _ => 0
  | _, _, .symm p => - weigh ω p
  | _, _, .trans p q => weigh ω p + weigh ω q

variable (ω : ∀ {v w : X.graph.Vertex}, X.graph.Edge v w → A)

/-- Weights that agree on the two sides of each cell are defined for arrows. -/
theorem weigh_eq (h : ∀ ⦃v w⦄ (c : X.Cell v w), weigh ω (X.left c) = weigh ω (X.right c))
    {p q : BasePath X.graph v w} (e : (arr p : X.Arrow v w) = arr q) :
    weigh ω p = weigh ω q := by
  have law : ∀ {v w : X.graph.Vertex} {p q : BasePath X.graph v w}, BaseEq p q →
      weigh ω p = weigh ω q := fun k => by
    induction k with
    | rfl => rfl
    | sym _ ih => exact ih.symm
    | tr _ _ ih ih' => exact ih.trans ih'
    | symm_congr _ ih => simp only [weigh, ih]
    | trans_congr _ _ ih ih' => simp only [weigh, ih, ih']
    | _ => simp [weigh, add_assoc]
  replace e := arr_eq_iff.1 e
  induction e with
  | law k => exact law k
  | rel k => obtain ⟨c, rfl, rfl⟩ := k; exact h c
  | sym _ ih => exact ih.symm
  | tr _ _ ih ih' => exact ih.trans ih'
  | symm_congr _ ih => simp only [weigh, ih]
  | trans_congr _ _ ih ih' => simp only [weigh, ih, ih']

/-- A loop whose weight is not zero has infinite order. -/
theorem not_isOfFinOrder_of_weigh (ω : ∀ {v w : X.graph.Vertex}, X.graph.Edge v w → ℤ)
    (h : ∀ ⦃v w⦄ (c : X.Cell v w), weigh ω (X.left c) = weigh ω (X.right c))
    {p : BasePath X.graph v v} (hp : weigh ω p ≠ 0) : ¬ IsOfFinOrder (arr p : X.Arrow v v) := by
  intro k
  obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 k
  rw [← Relations.mk_npow] at e
  have w : ∀ n, weigh ω (p.npow n) = n * weigh ω p := fun n => by
    induction n with
    | zero => simp [BasePath.npow, weigh]
    | succ n ih => simp only [BasePath.npow, weigh, ih, Nat.cast_succ, add_mul, one_mul]
  have := (w n).symm.trans (weigh_eq ω h (q := .refl v) e)
  rcases mul_eq_zero.1 this with h | h
  · exact hn.ne' (by exact_mod_cast h)
  · exact hp h

end Weigh

end TwoComplex

end ComputationalPaths
