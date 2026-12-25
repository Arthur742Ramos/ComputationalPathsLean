/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.TypedPath.PresentedFull
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Int.Defs

/-!
# The torus

The torus is presented by one vertex, two loops `a` and `b`, and the relation
`a b = b a`.  Its graph is the figure eight of `Faithful.lean`, so the two
examples differ only in the relation.

* `torus_commutes`: the two loops commute in the typed calculus over the torus.
  By `figureEight_noncommuting` they do not without the relation.
* `torus_eq_iff`: two base loops are equal in the typed calculus exactly when they
  have the same pair of winding numbers.  So the relation adds the equations that
  the torus needs and no others.
* `torus_full`: every closed typed loop is `a ^ m b ^ n` for exactly one pair of
  integers.
* `torusEquiv`: the closed typed loops are `ℤ × ℤ`, with composition as addition.

For base loops alone, `CompPath/TorusPresented.lean` already proves the count by
winding numbers, for its own raw paths.  What is added here is the typed calculus:
products, functions and computation give the torus no further loops or equations.

This torus is a presentation inside the typed calculus.  It is not the Lean type
`Torus` of the library, whose genuine loop quotient is contractible.
-/

namespace ComputationalPaths.TypedPath

universe u

/-! ## Loops of a presented groupoid form a group -/

namespace Relations

variable {G : Graph.{u}} {R : Relations G} {v : G.Vertex}

/-- The vertex group of the presented groupoid at `v`. -/
instance : Group (R.Class v v) where
  mul := .trans
  one := .mk (.refl v)
  inv := .symm
  mul_assoc p q r := by
    induction p using Quotient.ind
    induction q using Quotient.ind
    induction r using Quotient.ind
    exact Class.mk_eq_iff.2 (.law (.assoc _ _ _))
  one_mul p := by
    induction p using Quotient.ind
    exact Class.mk_eq_iff.2 (.law (.refl_trans _))
  mul_one p := by
    induction p using Quotient.ind
    exact Class.mk_eq_iff.2 (.law (.trans_refl _))
  inv_mul_cancel p := by
    induction p using Quotient.ind
    exact Class.mk_eq_iff.2 (.law (.symm_trans _))

end Relations

/-- Natural powers of a loop. -/
def BasePath.npow {G : Graph.{u}} {v : G.Vertex} (p : BasePath G v v) : Nat → BasePath G v v
  | 0 => .refl v
  | n + 1 => (p.npow n).trans p

/-- Integer powers of a loop. -/
def BasePath.zpow {G : Graph.{u}} {v : G.Vertex} (p : BasePath G v v) : Int → BasePath G v v
  | .ofNat n => p.npow n
  | .negSucc n => (p.npow (n + 1)).symm

section Powers

variable {G : Graph.{u}} {R : Relations G} {v : G.Vertex} (p : BasePath G v v)

theorem Relations.mk_npow (n : Nat) :
    (Class.mk (p.npow n) : R.Class v v) = Class.mk p ^ n := by
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih => rw [pow_succ, ← ih]; rfl

theorem Relations.mk_zpow (n : Int) :
    (Class.mk (p.zpow n) : R.Class v v) = Class.mk p ^ n := by
  cases n with
  | ofNat n => exact (mk_npow p n).trans (zpow_natCast _ n).symm
  | negSucc n => rw [zpow_negSucc, ← mk_npow]; rfl

end Powers

/-! ## The presentation -/

/-- The relation of the torus: the two loops commute. -/
inductive TorusRel : Relations figureEight where
  | comm : TorusRel () () ((side true).trans (side false)) ((side false).trans (side true))

variable {Γ : Ctx}

/-- The two loops of the torus commute in the typed calculus. -/
theorem torus_commutes :
    PathEqR TorusRel (embed (Γ := Γ) ((side true).trans (side false)))
      (embed ((side false).trans (side true))) :=
  .rel .comm

/-! ## Winding numbers -/

/-- How often a base path runs through each of the two loops. -/
def torusWinding : {v w : figureEight.Vertex} → BasePath figureEight v w → Int × Int
  | _, _, .edge true => (1, 0)
  | _, _, .edge false => (0, 1)
  | _, _, .refl _ => (0, 0)
  | _, _, .symm p => (-(torusWinding p).1, -(torusWinding p).2)
  | _, _, .trans p q =>
      ((torusWinding p).1 + (torusWinding q).1, (torusWinding p).2 + (torusWinding q).2)

theorem torusWinding_law {v w : figureEight.Vertex} {p q : BasePath figureEight v w}
    (h : BaseEq p q) : torusWinding p = torusWinding q := by
  induction h with
  | rfl p => rfl
  | sym _ ih => exact ih.symm
  | tr _ _ ih ih' => exact ih.trans ih'
  | symm_congr _ ih => simp only [torusWinding, ih]
  | trans_congr _ _ ih ih' => simp only [torusWinding, ih, ih']
  | _ => ext <;> simp only [torusWinding] <;> omega

/-- The winding numbers respect the relation of the torus. -/
theorem torusWinding_eq {v w : figureEight.Vertex} {p q : BasePath figureEight v w}
    (h : BaseEqR TorusRel p q) : torusWinding p = torusWinding q := by
  induction h with
  | law h => exact torusWinding_law h
  | rel h => cases h; rfl
  | sym _ ih => exact ih.symm
  | tr _ _ ih ih' => exact ih.trans ih'
  | symm_congr _ ih => simp only [torusWinding, ih]
  | trans_congr _ _ ih ih' => simp only [torusWinding, ih, ih']

/-- The loop `a ^ m b ^ n`. -/
def torusLoop (m n : Int) : BasePath figureEight () () :=
  ((side true).zpow m).trans ((side false).zpow n)

theorem torusWinding_npow (p : BasePath figureEight () ()) (n : Nat) :
    torusWinding (p.npow n) = (n * (torusWinding p).1, n * (torusWinding p).2) := by
  induction n with
  | zero => simp [BasePath.npow, torusWinding]
  | succ n ih => simp [BasePath.npow, torusWinding, ih, Int.add_mul]

theorem torusWinding_zpow (p : BasePath figureEight () ()) (n : Int) :
    torusWinding (p.zpow n) = (n * (torusWinding p).1, n * (torusWinding p).2) := by
  cases n with
  | ofNat n => exact torusWinding_npow p n
  | negSucc n =>
      simp only [BasePath.zpow, torusWinding, torusWinding_npow, Int.negSucc_eq, Int.neg_mul]
      rfl

theorem torusWinding_torusLoop (m n : Int) : torusWinding (torusLoop m n) = (m, n) := by
  simp only [torusLoop, torusWinding, torusWinding_zpow, side]
  ext <;> simp

/-! ## The loops of the torus -/

/-- Up to the relation, every base loop is determined by its winding numbers. -/
theorem torus_normal (p : BasePath figureEight () ()) :
    BaseEqR TorusRel p (torusLoop (torusWinding p).1 (torusWinding p).2) := by
  let a : TorusRel.Class () () := .mk (side true)
  let b : TorusRel.Class () () := .mk (side false)
  have ab : Commute a b := Relations.Class.mk_eq_iff.2 (.rel .comm)
  have key : ∀ {v w : figureEight.Vertex} (p : BasePath figureEight v w),
      (.mk p : TorusRel.Class () ()) = a ^ (torusWinding p).1 * b ^ (torusWinding p).2 := by
    intro v w p
    induction p with
    | edge c => cases c <;> simp [torusWinding] <;> rfl
    | refl => simp only [torusWinding, zpow_zero, mul_one]; rfl
    | symm p ih =>
        refine (congrArg (·⁻¹) ih).trans ?_
        rw [mul_inv_rev, ← zpow_neg, ← zpow_neg]
        exact ((ab.zpow_zpow _ _).eq).symm
    | trans p q ih ih' =>
        refine (congr2 (· * ·) ih ih').trans ?_
        simp only [torusWinding, zpow_add]
        rw [mul_assoc, ← mul_assoc (b ^ _) (a ^ _), ← (ab.zpow_zpow _ _).eq]
        simp only [mul_assoc]
  refine Relations.Class.mk_eq_iff.1 ((key p).trans ?_)
  rw [← Relations.mk_zpow, ← Relations.mk_zpow]
  rfl

/-- **The loops of the torus.**  Two base loops are equal in the typed calculus,
in any context, exactly when both winding numbers agree. -/
theorem torus_eq_iff {p q : BasePath figureEight () ()} :
    PathEqR TorusRel (embed (Γ := Γ) p) (embed q) ↔ torusWinding p = torusWinding q := by
  refine embedR_eq_iff.trans ⟨torusWinding_eq, fun h => (torus_normal p).tr ?_⟩
  rw [h]; exact (torus_normal q).sym

/-- Winding numbers are well defined on typed loops of the torus: equal terms give
a `Path` between the separately computed pairs. -/
noncomputable def torusWindingPath {p q : BasePath figureEight () ()}
    (h : PathEqR TorusRel (embed (Γ := Γ) p) (embed q)) :
    Path (torusWinding p) (torusWinding q) :=
  Path.stepChain (torus_eq_iff.1 h)

/-- The relation does not collapse the calculus: neither loop is trivial, and they
are not equal to each other. -/
theorem torus_loops_distinct :
    ¬ PathEqR TorusRel (embed (Γ := Γ) (side true)) (embed (.refl (G := figureEight) ())) ∧
    ¬ PathEqR TorusRel (embed (Γ := Γ) (side false)) (embed (.refl (G := figureEight) ())) ∧
    ¬ PathEqR TorusRel (embed (Γ := Γ) (side true)) (embed (side false)) :=
  ⟨fun h => absurd (torus_eq_iff.1 h) (by decide), fun h => absurd (torus_eq_iff.1 h) (by decide),
    fun h => absurd (torus_eq_iff.1 h) (by decide)⟩

/-- Every closed typed loop of the torus, however it uses products and functions,
is `a ^ m b ^ n` for exactly one pair `(m, n)`. -/
theorem torus_full (p : PathTm (G := figureEight) (Γ := []) (.vertex ()) (.vertex ())) :
    ∃! mn : Int × Int, PathEqR TorusRel p (embed (torusLoop mn.1 mn.2)) := by
  obtain ⟨e, he⟩ := embedR_full TorusRel p
  refine ⟨torusWinding e, he.tr (embedR_congr (torus_normal e)), fun mn h => ?_⟩
  have := torusWinding_eq (embedR_full_unique he h)
  rw [this, torusWinding_torusLoop]

/-- The arrows of the presented groupoid are the pairs of integers. -/
def torusClassEquiv : Path.SimpleEquiv (TorusRel.Class () ()) (Int × Int) where
  toFun := Quotient.lift torusWinding fun _ _ => torusWinding_eq
  invFun mn := .mk (torusLoop mn.1 mn.2)
  left_inv p := by
    induction p using Quotient.ind with | _ p =>
    exact Relations.Class.mk_eq_iff.2 (torus_normal p).sym
  right_inv mn := torusWinding_torusLoop mn.1 mn.2

/-- The closed typed loops of the torus are the pairs of integers. -/
noncomputable def torusEquiv : Path.SimpleEquiv (TorusRel.TypedClass () ()) (Int × Int) :=
  (presentedEquivTyped TorusRel () ()).symm.comp torusClassEquiv

/-- The class of an embedded base loop is sent to its winding numbers. -/
theorem torusEquiv_embed (p : BasePath figureEight () ()) :
    torusEquiv.toFun (.mk (embed p)) = torusWinding p :=
  congrArg torusClassEquiv.toFun ((presentedEquivTyped TorusRel () ()).left_inv (.mk p))

/-- Composition of loops is addition of winding numbers. -/
theorem torusEquiv_trans (p q : TorusRel.TypedClass () ()) :
    torusEquiv.toFun (p.trans q) =
      ((torusEquiv.toFun p).1 + (torusEquiv.toFun q).1,
        (torusEquiv.toFun p).2 + (torusEquiv.toFun q).2) := by
  obtain ⟨p, rfl⟩ := Relations.embedClass_surjective p
  obtain ⟨q, rfl⟩ := Relations.embedClass_surjective q
  induction p using Quotient.ind with | _ p =>
  induction q using Quotient.ind with | _ q =>
  exact (torusEquiv_embed (p.trans q)).trans
    (congr2 (fun x y : Int × Int => (x.1 + y.1, x.2 + y.2))
      (torusEquiv_embed p).symm (torusEquiv_embed q).symm)

end ComputationalPaths.TypedPath
