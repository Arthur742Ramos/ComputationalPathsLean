/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.TorsionHomotopies
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A homotopy exponential that is not strong

In a path category a function space can be ordinary or strong (`PathCategory.lean`, after den
Besten, arXiv:2010.14313).  In both cases every family of values comes from a function, up to
homotopy.  An ordinary one says that functions with homotopic values are homotopic.  A strong one
says that every homotopy between the values comes from a homotopy between the functions, up to
homotopy.

This file gives an example where the two differ, in the path category of small torsion groupoids:

* `value` is the evaluation of sequences of roots of unity with a common finite order, as a map from
  `sequences × numbers` to `loops`.  Here `loops` has one object, and its arrows are the roots of
  unity; `numbers` is the set of natural numbers.
* `value_isExponential`: it is an ordinary homotopy exponential, for every test object.
* `not_isStrongExponential`: no homotopy exponential for `numbers` and `loops` is strong.

The reason is short.  A homotopy between two values is a sequence of roots of unity, and any
sequence occurs.  If it comes from a homotopy between functions, that is a loop of finite order
`N`, so all members of the sequence have an order that divides `N`.  But two functions with
homotopic values are homotopic by a better homotopy: divide the sequence by its value at a chosen
object in each component.  The quotient measures the difference of two loops, so it has finite
order.

In this path category every two objects have an ordinary homotopy exponential
(`AllExponentials.lean`).  In a calculus with dependent functions in all contexts the answer is
different: see `DependentPath/ValueRuleEnough.lean`.
-/

namespace ComputationalPaths.PathCategories

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe v u

/-! ## The evaluation -/

variable (A : Type) [CommGroup A]

/-- The families of elements of `A` that have a common finite order. -/
abbrev Bounded : Type := CommGroup.torsion (ℕ → A)

variable {A} {T : Type u} [Groupoid.{v} T]

variable (A) in
/-- The evaluation of a family at a number. -/
def eval : SingleObj (Bounded A) × Discrete ℕ ⥤ SingleObj A where
  obj _ := SingleObj.star A
  map {x _} f := (f.1 : Bounded A).1 x.2.as
  map_id _ := rfl
  map_comp {x y z} f g := by
    have e : y.2.as = x.2.as := (Discrete.eq_of_hom f.2).symm
    change (g.1 : Bounded A).1 x.2.as * (f.1 : Bounded A).1 x.2.as =
      (g.1 : Bounded A).1 y.2.as * (f.1 : Bounded A).1 x.2.as
    rw [e]

/-- Evaluation at a functor `ε` of two arguments: it sends a functor `T ⥤ E` to a functor
`T × X ⥤ Y`, and a transformation between two of them to a transformation. -/
def evalAt {E X Y : Type*} [Category E] [Category X] [Category Y] (ε : E × X ⥤ Y) (T : Type u)
    [Category.{v} T] : (T ⥤ E) ⥤ (T × X ⥤ Y) where
  obj G := G.prod (𝟭 X) ⋙ ε
  map ζ := Functor.whiskerRight (NatTrans.prod ζ (𝟙 _)) ε
  map_id G := by ext x; exact ε.map_id _
  map_comp ζ ζ' := by
    ext x
    refine (congrArg ε.map ?_).trans (ε.map_comp _ _)
    exact Prod.ext rfl (Category.comp_id _).symm

/-- In a groupoid every object is the end of an arrow from a chosen object, the same for all
objects of a component. -/
theorem exists_tree (T : Type u) [Groupoid.{v} T] : ∃ (b : T → T) (_ : ∀ t, b t ⟶ t),
    ∀ {s t : T}, (s ⟶ t) → b s = b t := by
  let r : Setoid T :=
    ⟨fun s t => Nonempty (s ⟶ t), fun t => ⟨𝟙 t⟩, fun ⟨f⟩ => ⟨Groupoid.inv f⟩,
      fun ⟨f⟩ ⟨g⟩ => ⟨f ≫ g⟩⟩
  refine ⟨fun t => (Quotient.mk r t).out,
    fun t => (Quotient.exact (s := r) (Quotient.out_eq _)).some, fun f => ?_⟩
  exact congrArg Quotient.out (Quotient.sound (s := r) ⟨f⟩)

/-- **Every family of functors comes from a functor to the function space**, up to an
isomorphism. -/
theorem evalAt_essSurj (hT : Torsion T) : (evalAt (eval A) T).EssSurj := by
  obtain ⟨b, u, hb⟩ := exists_tree T
  refine ⟨fun F => ?_⟩
  let F' (n : ℕ) {s t : T} (f : s ⟶ t) : A :=
    F.map (X := (s, ⟨n⟩)) (Y := (t, ⟨n⟩)) (f, 𝟙 _)
  have hid : ∀ n t, F' n (𝟙 t) = 1 := fun n t => F.map_id (t, ⟨n⟩)
  have hcomp : ∀ n {r s t : T} (f : r ⟶ s) (g : s ⟶ t), F' n (f ≫ g) = F' n g * F' n f :=
    fun n r s t f g => by
      have := F.map_comp (X := (r, ⟨n⟩)) (Y := (s, ⟨n⟩)) (Z := (t, ⟨n⟩)) (f, 𝟙 _) (g, 𝟙 _)
      rw [prod_comp, Category.comp_id] at this
      exact this
  have hinv : ∀ n {s t : T} (f : s ⟶ t), F' n (Groupoid.inv f) = (F' n f)⁻¹ := fun n s t f =>
    eq_inv_of_mul_eq_one_left (by rw [← hcomp, Groupoid.comp_inv, hid])
  have heq : ∀ n {s t : T} (h : s = t), F' n (eqToHom h) = 1 := fun n s t h => by
    subst h; exact hid n s
  have hpow : ∀ n {t : T} (l : End t) k,
      F' n (l ^ k).asHom = F' n l.asHom ^ k := fun n t l k => by
    induction k with
    | zero => rw [pow_zero, pow_zero]; exact hid n t
    | succ k ih => rw [pow_succ, pow_succ, ← ih]; exact hcomp n l.asHom (l ^ k).asHom
  -- the loop at the chosen object of the component
  let w {s t : T} (f : s ⟶ t) (n : ℕ) : A := (F' n (u t))⁻¹ * F' n f * F' n (u s)
  have hfin : ∀ {s t : T} (f : s ⟶ t), IsOfFinOrder (w f) := fun {s t} f => by
    let l : End (b s) := .of (u s ≫ f ≫ Groupoid.inv (u t) ≫ eqToHom (hb f).symm)
    obtain ⟨N, hN, h⟩ := isOfFinOrder_iff_pow_eq_one.1 (hT _ l)
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, funext fun n => ?_⟩
    have e : F' n l.asHom = w f n := by
      simp only [l, w, hcomp, hinv, heq, one_mul]
    change w f n ^ N = 1
    rw [← e, ← hpow, h]; exact hid n _
  refine ⟨{ obj := fun _ => SingleObj.star _, map := fun f => ⟨w f, hfin f⟩,
            map_id := fun t => Subtype.ext (funext fun n => ?_),
            map_comp := fun {r s t} f g => Subtype.ext (funext fun n => ?_) },
    ⟨NatIso.ofComponents (fun x => ?_) ?_⟩⟩
  · change (F' n (u t))⁻¹ * F' n (𝟙 t) * F' n (u t) = 1
    rw [hid, mul_one, inv_mul_cancel]
  · change (F' n (u t))⁻¹ * F' n (f ≫ g) * F' n (u r) =
      ((F' n (u t))⁻¹ * F' n g * F' n (u s)) * ((F' n (u s))⁻¹ * F' n f * F' n (u r))
    rw [hcomp]; group
  · exact asIso (X := SingleObj.star A) (Y := SingleObj.star A) (F' x.2.as (u x.1))
  · rintro ⟨s, ⟨n⟩⟩ ⟨t, ⟨m⟩⟩ ⟨f, g⟩
    obtain rfl : n = m := Discrete.eq_of_hom g
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    change F' n (u t) * ((F' n (u t))⁻¹ * F' n f * F' n (u s)) = F' n f * F' n (u s)
    group

/-- **The functor to the function space is unique**, up to an isomorphism. -/
theorem evalAt_essInj (G G' : T ⥤ SingleObj (Bounded A))
    (h : Nonempty ((evalAt (eval A) T).obj G ≅ (evalAt (eval A) T).obj G')) :
    Nonempty (G ≅ G') := by
  obtain ⟨b, u, hb⟩ := exists_tree T
  obtain ⟨ζ⟩ := h
  let z (t : T) (n : ℕ) : A := ζ.hom.app (t, ⟨n⟩)
  have hz : ∀ {s t : T} (f : s ⟶ t) n, z t n * (G.map f).1 n = (G'.map f).1 n * z s n :=
    fun {s t} f n => ζ.hom.naturality (X := (s, ⟨n⟩)) (Y := (t, ⟨n⟩)) (f, 𝟙 _)
  have hw : ∀ t, (fun n => (z (b t) n)⁻¹ * z t n) =
      (HMul.hMul (α := Bounded A) (β := Bounded A) (G'.map (u t))
        (Inv.inv (α := Bounded A) (G.map (u t)))).1 :=
    fun t => funext fun n => by
      have := hz (u t) n
      change _ = (G'.map (u t)).1 n * ((G.map (u t)).1 n)⁻¹
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, this]
      exact (mul_left_comm _ _ _).trans (by rw [inv_mul_cancel, mul_one])
  let w (t : T) : Bounded A := ⟨fun n => (z (b t) n)⁻¹ * z t n, by
    rw [hw]; exact Subtype.property _⟩
  refine ⟨NatIso.ofComponents
    (fun t => asIso (X := SingleObj.star _) (Y := SingleObj.star _) (w t)) fun {s t} f => ?_⟩
  refine Subtype.ext (funext fun n => ?_)
  change (z (b t) n)⁻¹ * z t n * (G.map f).1 n = (G'.map f).1 n * ((z (b s) n)⁻¹ * z s n)
  rw [mul_assoc, hz, hb f, mul_left_comm]

/-! ## Roots of unity -/

/-- The roots of unity. -/
abbrev Roots : Type := CommGroup.torsion ℂˣ

/-- The orders of the roots of unity are not bounded. -/
theorem Roots.unbounded (n : ℕ) (hn : 0 < n) : ∃ a : Roots, a ^ n ≠ 1 := by
  have h := Complex.isPrimitiveRoot_exp (n + 1) n.succ_ne_zero
  have hu := (h.isUnit n.succ_ne_zero)
  have h' : IsPrimitiveRoot hu.unit (n + 1) := h.isUnit_unit n.succ_ne_zero
  refine ⟨⟨hu.unit, isOfFinOrder_iff_pow_eq_one.2 ⟨n + 1, n.succ_pos, h'.pow_eq_one⟩⟩, fun e => ?_⟩
  exact h'.pow_ne_one_of_pos_of_lt hn.ne' n.lt_succ_self (congrArg Subtype.val e)

/-! ## The example -/

/-- The loops of the example: the roots of unity. -/
def loops : TorsionGroupoid :=
  ⟨SingleObj Roots, .singleObj fun k => Submonoid.isOfFinOrder_coe.1 k.2, .singleObj _⟩

/-- The natural numbers, with only trivial arrows. -/
def numbers : TorsionGroupoid := ⟨Discrete ℕ, .discrete _, .discrete _⟩

/-- The function space: the sequences of roots of unity with a common finite order. -/
def sequences : TorsionGroupoid :=
  ⟨SingleObj (Bounded Roots), .singleObj fun k => Submonoid.isOfFinOrder_coe.1 k.2, .singleObj _⟩

/-- The value of a sequence at a number. -/
def value : sequences ⊗ numbers ⟶ loops := eval Roots

/-- `value` is an ordinary homotopy exponential. -/
theorem value_isExponential : IsExponential value := by
  refine ⟨fun T h => ?_, fun T f g h => ?_⟩
  · have := evalAt_essSurj (A := Roots) T.torsion
    exact ⟨(evalAt (eval Roots) T.of).objPreimage h, (homotopic_iff _ _).2
      ⟨(evalAt (eval Roots) T.of).objObjPreimageIso h⟩⟩
  · exact (homotopic_iff _ _).2 (evalAt_essInj (A := Roots) f g ((homotopic_iff _ _).1 h))

/-- **There is no strong homotopy exponential** for the numbers and the roots of unity: at every
candidate, some homotopy between two evaluations is not the evaluation of a homotopy. -/
theorem not_isStrongExponential {E : TorsionGroupoid} (ε : E ⊗ numbers ⟶ loops) :
    ¬ IsStrongExponential ε := by
  intro h
  choose a ha using Roots.unbounded
  obtain ⟨f, -⟩ := h.1 TorsionGroupoid.point
    ((Functor.const (TorsionGroupoid.point.of × numbers.of)).obj (SingleObj.star Roots))
  -- at the number `n`, a root of unity whose order does not divide `n + 1`
  let ζ : Quiver.Hom (V := TorsionGroupoid.point.of × numbers.of ⥤ loops.of)
      ((f ▷ numbers) ≫ ε) ((f ▷ numbers) ≫ ε) :=
    { app := fun x => a (x.2.as + 1) x.2.as.succ_pos
      naturality := fun x y k => by
        have e : y.2.as = x.2.as := (Discrete.eq_of_hom k.2).symm
        refine (mul_comm (G := Roots) _ _).trans (congrArg (HMul.hMul (α := Roots) _) ?_)
        simp only [e] }
  obtain ⟨ξ, hξ⟩ := h.exists_map TorsionGroupoid.point f f ζ
  let e : E.of := Functor.obj f ⟨⟨⟩⟩
  let l : End e := .of (ξ.app ⟨⟨⟩⟩)
  obtain ⟨N, hN, hl⟩ := isOfFinOrder_iff_pow_eq_one.1 (E.torsion e l)
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let x : numbers.of := ⟨m⟩
  -- evaluation at the number `m` is a homomorphism from the loops at `e`
  let G := Prod.sectL E.of x ⋙ toFunctor₂ ε
  let toRoots : End (G.obj e) →* Roots :=
    { toFun := End.asHom
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let φ : End e →* Roots := toRoots.comp (G.mapEnd e)
  have hφ : φ l = a (m + 1) m.succ_pos := hξ ⟨⟨⟩⟩ x
  exact ha (m + 1) m.succ_pos (by rw [← hφ, ← map_pow, hl, map_one])

/-- **An ordinary homotopy exponential that is not strong**, in the path category of the small
torsion groupoids.  No homotopy exponential for these two objects is strong. -/
theorem exists_isExponential_not_strong : ∃ X Y : TorsionGroupoid,
    (∃ (E : TorsionGroupoid) (ε : E ⊗ X ⟶ Y), IsExponential ε) ∧
      ∀ (E : TorsionGroupoid) (ε : E ⊗ X ⟶ Y), ¬ IsStrongExponential ε :=
  ⟨numbers, loops, ⟨_, value, value_isExponential⟩, fun _ => not_isStrongExponential⟩

end ComputationalPaths.PathCategories
