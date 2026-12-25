/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.ChainModel
import ComputationalPaths.Path.TypeTheory.DependentPath.NoNewLoops
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.ULift

/-!
# Paths between paths

Two base paths are connected in the calculus exactly when the relations identify them
(`connected_quote_iff`).  This file asks how many paths there are between them.  There
can be many: each relation gives a path of its own, and the calculus does not identify
it with other ones.

* `weight W t`: the weight of a path between paths.  It counts the relations that `t`
  uses, each with the weight `W` gives to it.
* `Connected.weight_eq`: connected paths between paths have the same weight.
* `weight_trans`, `weight_symm`, `weight_rel`, `weight_refl`: how to compute it.
* `rel_not_connected_refl`: a relation between `p` and `p` gives a path that is not
  connected to `refl p`, although it says nothing new about `p`.
* `intEmbedding`: its integer powers are all different.
* `sphere_loops_trivial`, `sphereWeight_surjective`: take one vertex, no edges and one
  relation, which is the presentation of the sphere.  Then there is only one closed loop,
  and at least one path from it to itself for each integer.

So "any two paths between the same paths are connected" is false, and the rules of a
basic calculus do not say it.  The optional rule `Derivable.isSet` does (`SetRule.lean`).  It is
not proved here that the paths of the relations generate all paths between base paths.  The
weights forget where a relation is used; `DerivationsApart.lean` counts relations at places.
The model behind the weights has no dependent functions and no universe, so the results that use
weights assume `S.Basic`.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement Chain

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G} {K : Type u} [AddCommGroup K]

/-- `t` is a closed path from `p` to `q`, which are closed paths from `a` to `b` in the
base. -/
abbrev IsPath₂ (R : Relations G) (a b p q t : Tm S) : Prop :=
  Derivable R (tm [] t (.id (.id .base a b) p q))

/-- There is a path between two paths between paths. -/
abbrev Same₂ (R : Relations G) (a b p q s t : Tm S) : Prop :=
  Connected R [] (.id (.id .base a b) p q) s t

/-! ## Weights -/

/-- The weight of a closed term, for given weights of the relations. -/
def weight (W : Weight S K) (t : Tm S) : K := Chain.eval W t (1, 0) fun _ => false

/-- **Connected paths between paths have the same weight.** -/
theorem Connected.weight_eq (hS : S.Basic) (W : Weight S K) {a b p q s t : Tm S}
    (h : Same₂ R a b p q s t) :
    weight W s = weight W t := by
  obtain ⟨u, hu⟩ := h
  have e := (hu.chain hS W).2 (1, 0)
  change Chain.eval W t _ - Chain.eval W s _ - (Chain.eval W q 0 - Chain.eval W p 0 -
    (Chain.eval W b 0 - Chain.eval W a 0 - 0)) = Chain.eval W u 0 at e
  simp only [map_zero, _root_.sub_zero] at e
  exact (sub_eq_zero.1 (congrFun e fun _ => false)).symm

theorem weight_rel (W : Weight S K) {v w : G.Vertex} (p q : BasePath G v w) :
    weight W (.rel (S := S) p q) = W.rel v w p q := one_zsmul _

theorem weight_refl (W : Weight S K) (a : Tm S) : weight W (.refl a) = 0 := rfl

theorem weight_trans (W : Weight S K) (A : Ty S) (a b c p q : Tm S) :
    weight W (Tm.trans A a b c p q) = weight W p + weight W q :=
  congrFun (eval_trans W A a b c p q _) _

theorem weight_symm (W : Weight S K) (A : Ty S) (a b p : Tm S) :
    weight W (Tm.symm A a b p) = - weight W p := congrFun (eval_symm W A a b p _) _

/-! ## Closed paths between paths, up to connection -/

/-- Closed paths from `p` to `q`, up to connection. -/
def TwoPath (S : Families.{u} G) (R : Relations G) {v w : G.Vertex} (p q : BasePath G v w) :
    Type u :=
  Quotient (α := { t : Tm S // IsPath₂ R (.vertex v) (.vertex w) (quote S p) (quote S q) t })
    ⟨fun s t => Same₂ R _ _ _ _ s.1 t.1, fun s => .rfl s.2.regular.2 s.2,
      fun {s t} h => h.sym .nil s.2.regular.2 s.2 t.2,
      fun {s t r} h h' => h.tr .nil s.2.regular.2 s.2 t.2 r.2 h'⟩

namespace TwoPath

variable {v w : G.Vertex} {p q : BasePath G v w}

/-- The class of a closed path between paths. -/
def mk (t : Tm S) (h : IsPath₂ R (.vertex v) (.vertex w) (quote S p) (quote S q) t) :
    TwoPath S R p q := Quotient.mk _ ⟨t, h⟩

/-- The weight of a class. -/
def weight (hS : S.Basic) (W : Weight S K) : TwoPath S R p q → K :=
  Quotient.lift (fun t => DependentPath.weight W t.1) fun _ _ h => Connected.weight_eq hS W h

/-- There is a path between two base paths exactly when the relations identify them.
How many there are is another question. -/
theorem nonempty_iff : Nonempty (TwoPath S R p q) ↔ BaseEqR R p q :=
  Iff.trans ⟨fun ⟨t⟩ => Quot.recOn (motive := fun _ => Same R _ _ _ _) t
      (fun t => ⟨t.1, t.2⟩) fun _ _ _ => rfl,
    fun ⟨t, h⟩ => ⟨.mk t h⟩⟩ connected_quote_iff

end TwoPath

/-! ## A relation between a path and itself -/

section Loop

variable {v w : G.Vertex} {p : BasePath G v w}

/-- The powers of the path that a relation between `p` and `p` gives. -/
def relPow (S : Families.{u} G) (p : BasePath G v w) : Nat → Tm S
  | 0 => .refl (quote S p)
  | n + 1 => Tm.trans (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S p) (quote S p)
      (relPow S p n) (.rel p p)

/-- The integer powers. -/
def relZpow (S : Families.{u} G) (p : BasePath G v w) : Int → Tm S
  | .ofNat n => relPow S p n
  | .negSucc n => Tm.symm (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S p)
      (relPow S p (n + 1))

theorem derivable_relPow (h : R v w p p) : ∀ n,
    IsPath₂ R (.vertex v) (.vertex w) (quote S p) (quote S p) (relPow S p n)
  | 0 => .refl (Derivable.quote .nil p).regular.2 (.quote .nil p)
  | n + 1 =>
      let hp := Derivable.quote .nil p
      .trans .nil hp.regular.2 hp hp hp (derivable_relPow h n) (.rel .nil h)

theorem derivable_relZpow (h : R v w p p) : ∀ n,
    IsPath₂ R (.vertex v) (.vertex w) (quote S p) (quote S p) (relZpow S p n)
  | .ofNat n => derivable_relPow h n
  | .negSucc n =>
      let hp := Derivable.quote .nil p
      .symm .nil hp.regular.2 hp hp (derivable_relPow h (n + 1))

/-- Every relation counts for one. -/
abbrev unitWeight (S : Families.{u} G) : Weight S (ULift.{u} Int) :=
  { rel := fun _ _ _ _ => ⟨1⟩, over := fun _ _ _ => 0, triangle := 0 }

theorem weight_relPow (p : BasePath G v w) :
    ∀ n, weight (unitWeight S) (relPow S p n) = ⟨(n : Int)⟩
  | 0 => rfl
  | n + 1 => by
      rw [relPow, weight_trans, weight_relPow p n, weight_rel]; rfl

theorem weight_relZpow (p : BasePath G v w) :
    ∀ n, weight (unitWeight S) (relZpow S p n) = ⟨n⟩
  | .ofNat n => weight_relPow p n
  | .negSucc n => by rw [relZpow, weight_symm, weight_relPow]; rfl

/-- **Paths between paths are not unique.**  The path that a relation between `p` and
`p` gives is not connected to `refl p`. -/
theorem rel_not_connected_refl (hS : S.Basic) : ¬ Same₂ (S := S) R (.vertex v) (.vertex w)
    (quote S p) (quote S p) (.rel p p) (.refl (quote S p)) := fun h => by
  have e := h.weight_eq hS (unitWeight S)
  rw [weight_rel, weight_refl] at e
  exact Int.one_ne_zero (congrArg ULift.down e)

/-- The integer powers of the path that a relation between `p` and `p` gives. -/
def intEmbedding (S : Families.{u} G) (h : R v w p p) (n : Int) : TwoPath S R p p :=
  .mk _ (derivable_relZpow h n)

/-- The weight finds the exponent. -/
theorem weight_intEmbedding (hS : S.Basic) (h : R v w p p) (n : Int) :
    (intEmbedding S h n).weight hS (unitWeight S) = ⟨n⟩ := weight_relZpow p n

/-- **There are infinitely many.** -/
theorem intEmbedding_injective (hS : S.Basic) (h : R v w p p) :
    Function.Injective (intEmbedding S h) :=
  fun m n e => congrArg ULift.down ((weight_intEmbedding hS h m).symm.trans
    ((congrArg (TwoPath.weight hS (unitWeight S)) e).trans (weight_intEmbedding hS h n)))

end Loop

/-! ## The sphere -/

/-- One vertex and no edges. -/
abbrev onePoint : Graph.{0} := ⟨Unit, fun _ _ => Empty⟩

/-- One relation, between the trivial loop and itself.  Attaching a disc to a point
along the trivial loop gives the sphere. -/
def SphereRel : Relations onePoint := fun _ _ p q => HEq p (BasePath.refl (G := onePoint) ()) ∧
  HEq q (BasePath.refl (G := onePoint) ())

theorem sphereRel : SphereRel () () (.refl (G := onePoint) ()) (.refl (G := onePoint) ()) :=
  ⟨HEq.rfl, HEq.rfl⟩

theorem onePoint_loop : ∀ {v w : onePoint.Vertex} (p : BasePath onePoint v w),
    BaseEqR SphereRel p (.refl (G := onePoint) ())
  | _, _, .edge e => e.elim
  | _, _, .refl _ => .law (.rfl _)
  | _, _, .symm p => (BaseEqR.symm_congr (onePoint_loop p)).tr
      (.tr (.sym (.law (.refl_trans _))) (.law (.trans_symm _)))
  | _, _, .trans p q => (BaseEqR.trans_congr (onePoint_loop p) (onePoint_loop q)).tr
      (.law (.refl_trans _))

/-- Every closed loop of the sphere is trivial. -/
theorem sphere_loops_trivial {S : Families.{0} onePoint} (hS : S.PairsOnly) {t : Tm S}
    (h : IsPath SphereRel (.vertex ()) (.vertex ()) t) :
    Same SphereRel (.vertex ()) (.vertex ()) t (.refl (.vertex ())) := by
  obtain ⟨p, hp⟩ := exists_connected_quote hS h
  exact Same.trans hp (connected_of_baseEqR .nil (onePoint_loop p))

/-- The weight of a path from the trivial loop of the sphere to itself. -/
def sphereWeight {S : Families.{0} onePoint} (hS : S.Basic)
    (t : TwoPath S SphereRel (.refl (G := onePoint) ())
      (.refl (G := onePoint) ())) : Int :=
  (t.weight hS (unitWeight S)).down

/-- **The sphere has paths between paths of every weight**, although its closed loops
are all trivial. -/
theorem sphereWeight_surjective {S : Families.{0} onePoint} (hS : S.Basic) :
    Function.Surjective (sphereWeight hS) := fun n =>
  ⟨intEmbedding S sphereRel n, congrArg ULift.down (weight_intEmbedding hS _ n)⟩

end ComputationalPaths.DependentPath
