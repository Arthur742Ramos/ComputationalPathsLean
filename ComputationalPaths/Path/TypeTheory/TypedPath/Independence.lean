/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.TypedPath.Faithful

/-!
# Neither triangle follows from the other rules

`PathEq` has two rules about computations of points that are not naturality or
functoriality rules: `pair_triangle` and `lam_triangle`.  This file shows that
each of them is needed.  `PathEqWith S` is the calculus with only the triangles
in `S`, and

* `pair_triangle_independent`: if `S` lacks the pair triangle, no instance of it
  is derivable, at any types, in any context;
* `lam_triangle_independent`: the same for the function triangle;
* `eta_beta_independent`: without the function triangle, the usual second
  triangle (eta on a function, applied to an argument, then beta) is not
  derivable either.

## The model

Take the group with two elements as the groupoid of the base type.  Interpret
every edge by the neutral element and every computation step by an identity,
except one kind of step, which is interpreted by the nontrivial central element
at each type (`flip`).  For the pair triangle this is `fstBeta`, for the
function triangle it is `beta`.  Every rule but one holds, because central
arrows commute with everything (`Interp.twisted_sound`), and the remaining rule
would say that the nontrivial element is neutral.

So the model counts the chosen beta steps modulo two.  This is close to the parity grading
that Martínez-Rivillas, Ramos and de Queiroz use for a two-dimensional typed
lambda calculus (arXiv 2609.19479, Corollary 7.5), where it separates a beta
step from an eta step under application.  `eta_beta_independent` is the
corresponding fact here.

What is not claimed: the other rules of `PathEq` (groupoid laws, functoriality,
beta and eta for paths) are not shown to be independent of each other.
-/

namespace ComputationalPaths.TypedPath

universe u

variable {G : Graph.{u}} {Γ : Ctx} {A B : Ty}

open Gpd

/-- The group with two elements, as a groupoid with one object. -/
def signGpd : Gpd.{u} where
  Ob := PUnit
  Ar := ULift Bool
  src _ := ⟨⟩
  tgt _ := ⟨⟩
  one _ := ⟨false⟩
  inv p := p
  mul p q _ := ⟨p.down ^^ q.down⟩
  src_one _ := rfl
  tgt_one _ := rfl
  src_inv _ := rfl
  tgt_inv _ := rfl
  src_mul _ _ _ := rfl
  tgt_mul _ _ _ := rfl
  one_mul _ p _ := by simp
  mul_one p _ _ := by simp
  mul_inv p _ := by simp
  inv_mul p _ := by simp
  assoc p q r _ _ _ _ := by simp

/-- Every edge denotes the neutral element. -/
def signInterp (G : Graph.{u}) : Interp G where
  B := signGpd
  vertex _ := ⟨⟩
  edge _ := ⟨false⟩
  src_edge _ := rfl
  tgt_edge _ := rfl

/-- The central arrow at each type that is the nontrivial element at every
strictly positive occurrence of the base type: in both components of a product,
and in the values of a function. -/
def flip (G : Graph.{u}) : ∀ A, Center ((signInterp G).ty A)
  | .base =>
    { app := fun _ => ⟨true⟩
      src_app := fun _ => rfl
      tgt_app := fun _ => rfl
      natural := fun p => congrArg ULift.up (Bool.xor_comm p.down true) }
  | .prod A B =>
    { app := fun x => ((flip G A).app x.1, (flip G B).app x.2)
      src_app := fun x => Prod.ext ((flip G A).src_app _) ((flip G B).src_app _)
      tgt_app := fun x => Prod.ext ((flip G A).tgt_app _) ((flip G B).tgt_app _)
      natural := fun p => Prod.ext ((flip G A).natural p.1) ((flip G B).natural p.2) }
  | .arr A B =>
    { app := fun F => ⟨F, F, (flip G B).nat rfl⟩
      src_app := fun _ => rfl
      tgt_app := fun _ => rfl
      natural := fun p => by
        refine Arrow.ext' (C := (signInterp G).ty A) (D := (signInterp G).ty B) rfl rfl fun x => ?_
        simp only [Nat.trans, Nat.ofEq, Gpd.mul_one]
        refine Eq.trans ?_ (((flip G B).natural (p.nat.app x)).trans ?_)
        · exact Gpd.mul_congr _ rfl (congrArg _ (p.nat.tgt_app x).symm) _ _
        · exact Gpd.mul_congr _ (congrArg _ (p.nat.src_app x)) rfl _ _ }

theorem flip_app_ne : ∀ (A : Ty) (x : ((signInterp G).ty A).Ob),
    (flip G A).app x ≠ ((signInterp G).ty A).one x
  | .base, _ => fun h => Bool.noConfusion (congrArg ULift.down h)
  | .prod A _, x => fun h => flip_app_ne A x.1 (congrArg Prod.fst h)
  | .arr A B, F => fun h =>
      have x := (signInterp G).point (PUnit.unit : signGpd.Ob) A
      flip_app_ne B (F.ob x) <|
        congrArg (fun α : Arrow ((signInterp G).ty A) ((signInterp G).ty B) => α.nat.app x) h

/-- `flip` is nowhere an identity. -/
theorem flip_ne (A : Ty) (x y : ((signInterp G).ty A).Ob) :
    (flip G A).app x ≠ ((signInterp G).ty A).one y := fun h => by
  have e : x = y := by simpa using congrArg ((signInterp G).ty A).src h
  subst e; exact flip_app_ne A x h

/-- First-projection beta steps denote `flip`, all other steps identities. -/
def twistFst (G : Graph.{u}) : (signInterp G).Twist := { Interp.Twist.one _ with fst := flip G }

/-- Beta steps for functions denote `flip`, all other steps identities. -/
def twistBeta (G : Graph.{u}) : (signInterp G).Twist := { Interp.Twist.one _ with beta := flip G }

theorem twistFst_lam : (twistFst G).Holds .lam := fun _ _ _ => Gpd.one_mul _ _ _ _

theorem twistBeta_pair : (twistBeta G).Holds .pair := fun _ _ _ => Gpd.one_mul _ _ _ _

/-- An environment for the variables. -/
def signEnv (G : Graph.{u}) (Γ : Ctx) : ((signInterp G).ctx Γ).Ob :=
  fun A _ => (signInterp G).point (PUnit.unit : signGpd.Ob) A

variable {S : Triangle → Prop}

/-- **The pair triangle is needed.**  Without it, none of its instances is
derivable, whatever else is in `S`. -/
theorem pair_triangle_independent (hS : ¬ S .pair) (a : Tm G Γ A) (b : Tm G Γ B) :
    ¬ PathEqWith S
      ((PathTm.pairEta (.pair a b)).trans ((PathTm.fstBeta a b).pair (.sndBeta a b)))
      (.refl (.pair a b)) := by
  intro h
  have e := (signInterp G).twisted_sound (twistFst G) (S := S)
    (fun | .pair, h => (hS h).elim | .lam, _ => twistFst_lam) h (signEnv G Γ)
  refine flip_ne A (((signInterp G).tm a).ob (signEnv G Γ)) _ (Eq.trans ?_ (congrArg Prod.fst e))
  exact (Gpd.one_mul _ _ _ _).symm

/-- **The function triangle is needed.**  Without it, none of its instances is
derivable, whatever else is in `S`. -/
theorem lam_triangle_independent (hS : ¬ S .lam) (b : Tm G (A :: Γ) B) :
    ¬ PathEqWith S
      ((PathTm.eta (.lam b) rfl).trans
        (.lam (.beta (b.ren (Ren.lift wk)) (.var .zero) b.ren_lift_wk_inst.symm)))
      (.refl (.lam b)) := by
  intro h
  have e := (signInterp G).twisted_sound (twistBeta G) (S := S)
    (fun | .pair, _ => twistBeta_pair | .lam, h => (hS h).elim) h (signEnv G Γ)
  have x := (signInterp G).point (PUnit.unit : signGpd.Ob) A
  exact flip_ne B _ _ <| congrArg
    (fun α : Arrow ((signInterp G).ty A) ((signInterp G).ty B) => α.nat.app x)
    ((Gpd.one_mul ((signInterp G).ty (.arr A B)) _ _ _).symm.trans e)

/-- **Eta then beta under an application.**  Expand a function by eta, apply it
to a point, and contract: with the function triangle this is trivial
(`PathEq.app_triangle`), and without it this is never derivable. -/
theorem eta_beta_independent (hS : ¬ S .lam) (f : Tm G Γ (.arr A B)) (a : Tm G Γ A)
    (h' : .app f a = (Tm.app (f.ren wk) (.var .zero)).subst (inst a)) :
    ¬ PathEqWith S (((PathTm.eta f rfl).app (.refl a)).trans (.beta _ a h'))
      (.refl (.app f a)) := by
  intro h
  have e := (signInterp G).twisted_sound (twistBeta G) (S := S)
    (fun | .pair, _ => twistBeta_pair | .lam, h => (hS h).elim) h (signEnv G Γ)
  have k := (Interp.appAr_one (C := (signInterp G).ty A) (D := (signInterp G).ty B)
    (((signInterp G).tm f).ob (signEnv G Γ))
    (((signInterp G).ty A).one (((signInterp G).tm a).ob (signEnv G Γ)))).trans (Fun.ar_one _ _)
  have hs := ((flip G B).src_app
      (((signInterp G).tm (.app (.lam (.app (f.ren wk) (.var .zero))) a)).ob (signEnv G Γ))).trans
    (congrArg (fun F => F.ob (signEnv G Γ)) ((signInterp G).tm_beta _ a h'))
  exact flip_ne B _ _ <| (Gpd.one_mul ((signInterp G).ty B) _ _
    ((Gpd.tgt_one _ _).trans hs.symm)).symm.trans <|
    (Gpd.mul_congr ((signInterp G).ty B) k.symm rfl _ _).trans e

/-- The sign of a path at base type: the parity of its `beta` steps, as the
model sees it. -/
def betaSign {a b : Tm G [] .base} (p : PathTm a b) : Bool :=
  (((signInterp G).twisted (twistBeta G) p).app (signEnv G [])).down

/-- Without the function triangle the sign is well defined on path terms up to
the equations: equal path terms give a `Path` between their signs. -/
noncomputable def betaSignPath (hS : ¬ S .lam) {a b : Tm G [] .base} {p q : PathTm a b}
    (h : PathEqWith S p q) : Path (betaSign p) (betaSign q) :=
  Path.stepChain <| congrArg ULift.down <| (signInterp G).twisted_sound (twistBeta G)
    (fun | .pair, _ => twistBeta_pair | .lam, h => (hS h).elim) h (signEnv G [])

/-- The signs of the two sides of the second function triangle, computed at the
identity function and a vertex: they differ. -/
noncomputable def etaBetaSigns (v : G.Vertex) :
    let f : Tm G [] (.arr .base .base) := .lam (.var .zero)
    Path (betaSign (((PathTm.eta f rfl).app (.refl (.vertex v))).trans
        (.beta _ (.vertex v) rfl)), betaSign (.refl (.app f (.vertex v)))) (true, false) :=
  Path.refl _

/-- Coherence fails as soon as one triangle is missing. -/
theorem coherence_needs_both (hS : ¬ S .pair ∨ ¬ S .lam) :
    ¬ ∀ {A : Ty} {a b : Tm G [] A} (h h' : Comp a b), PathEqWith S h.1 h'.1 := by
  intro c
  let i : Tm G [] (.arr .base .base) := .lam (.var .zero)
  rcases hS with hS | hS
  · exact pair_triangle_independent hS i i
      (c ((Comp.pairEta _).trans ⟨(PathTm.fstBeta i i).pair (.sndBeta i i), trivial, trivial⟩)
        (.refl _))
  · let b : Tm G [.base] .base := .var .zero
    exact lam_triangle_independent hS b
      (c ((Comp.eta (.lam b)).trans ⟨.lam (.beta (b.ren (Ren.lift wk)) (.var .zero)
        b.ren_lift_wk_inst.symm), trivial⟩) (.refl _))

end ComputationalPaths.TypedPath
