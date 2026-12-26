/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.PathsBetweenPaths

/-!
# Loops at the points of families

A family is given by points over the vertices and by a rule that says which point each edge
carries to which.  Nothing in this data is a loop at a point.  The calculus has such loops all
the same, and they need not be trivial.

* `liftLoop`: suppose that a relation identifies a loop `e` with the trivial loop, and that `e`
  carries the point `x` to itself.  Transport of `x` along `e` is then `x` for two reasons, and
  together they give a loop at `x`.
* `liftLoop_not_refl`: **this loop is not connected to `refl`**, in calculi without functions and
  universe.  Its integer powers are all different (`liftLoopPow_injective`).
* `disc_loops_trivial`, `disc_family_loops`: an example.  Take one vertex, one loop and one
  relation that fills the loop with a disc.  All closed loops of the base are trivial, but a
  family with one point has a loop for each integer.

So the points of a family do not form a set, although the groupoid model reads them as one.  The
optional rule `Derivable.isSet` makes them a set (`SetRule.lean`).
Homotopy theory explains this.  In the example the pairs of a vertex and a point over it form a
circle, because the relation of the base says nothing about paths between these pairs, and the
base is a disc, which can be shrunk to a point.  So the family has to be a circle too.

The proof uses the weights of `ChainModel.lean`: the path that says that `e` carries `x` to `x`
gets the weight `1`, and all relations get the weight `0`.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement Chain

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G} {K : Type u} [AddCommGroup K]

/-! ## Weights of loops in a type without boundary -/

/-- Connected paths of a type have the same weight, if the model gives the type no
boundary. -/
theorem Connected.weight_eq_of (hS : S.Basic) (W : Weight S K) {A : Ty S} {a b s t : Tm S}
    (hA : ∀ x, Chain.eval W A (0, x) = 0) (h : Connected R [] (.id A a b) s t) :
    weight W s = weight W t := by
  obtain ⟨u, hu⟩ := h
  have e := (hu.chain hS W).2 (1, 0)
  change Chain.eval W t _ - Chain.eval W s _ - (Chain.eval W b 0 - Chain.eval W a 0 -
    Chain.eval W A (0, _)) = Chain.eval W u 0 at e
  simp only [map_zero, hA, _root_.sub_zero] at e
  exact (sub_eq_zero.1 (congrFun e fun _ => false)).symm

/-! ## Powers of a loop -/

/-- The powers of a loop `t` at `a`. -/
def loopPow (A : Ty S) (a t : Tm S) : Nat → Tm S
  | 0 => .refl a
  | n + 1 => Tm.trans A a a a (loopPow A a t n) t

/-- The integer powers of a loop `t` at `a`. -/
def loopZpow (A : Ty S) (a t : Tm S) : Int → Tm S
  | .ofNat n => loopPow A a t n
  | .negSucc n => Tm.symm A a a (loopPow A a t (n + 1))

theorem Derivable.loopPow {A : Ty S} {a t : Tm S} (h : Derivable R (tm [] t (.id A a a))) :
    ∀ n, Derivable R (tm [] (loopPow A a t n) (.id A a a))
  | 0 => .refl h.regular.2.id_inv.1 h.regular.2.id_inv.2.1
  | n + 1 =>
      let ⟨hA, ha, _⟩ := h.regular.2.id_inv
      .trans .nil hA ha ha ha (Derivable.loopPow h n) h

theorem Derivable.loopZpow {A : Ty S} {a t : Tm S} (h : Derivable R (tm [] t (.id A a a))) :
    ∀ n, Derivable R (tm [] (loopZpow A a t n) (.id A a a))
  | .ofNat n => h.loopPow n
  | .negSucc n =>
      let ⟨hA, ha, _⟩ := h.regular.2.id_inv
      .symm .nil hA ha ha (h.loopPow (n + 1))

theorem weight_loopPow (W : Weight S (ULift.{u} Int)) (A : Ty S) (a : Tm S) {t : Tm S}
    (h : weight W t = ⟨1⟩) : ∀ n, weight W (loopPow A a t n) = ⟨(n : Int)⟩
  | 0 => rfl
  | n + 1 => by rw [loopPow, weight_trans, weight_loopPow W A a h n, h]; rfl

theorem weight_loopZpow (W : Weight S (ULift.{u} Int)) (A : Ty S) (a : Tm S) {t : Tm S}
    (h : weight W t = ⟨1⟩) : ∀ n, weight W (loopZpow A a t n) = ⟨n⟩
  | .ofNat n => weight_loopPow W A a h n
  | .negSucc n => by rw [loopZpow, weight_symm, weight_loopPow W A a h]; rfl

/-! ## The loop -/

section Lift

variable {F : S.Sym} {v : G.Vertex} {e : G.Edge v v} {x : S.Pt F v}

/-- The transport of `x` along `p`. -/
private abbrev moved (x : S.Pt F v) (p : Tm S) : Tm S :=
  Tm.transport (.fam F (.var 0)) (.vertex v) (.vertex v) p (.point x)

/-- The path from the transport of `x` along `refl` to the transport along `e`, for a relation
between `e` and the trivial loop. -/
def liftRel (e : G.Edge v v) (x : S.Pt F v) : Tm S :=
  Tm.map (.fam F (.vertex v)) (moved x (.var 1)) (.refl (.vertex v)) (.edge e)
    (Tm.symm (.id .base (.vertex v) (.vertex v)) (.edge e) (.refl (.vertex v))
      (.rel (.edge e) (.refl v)))

/-- The loop at `x`: from `x` to its transport along `refl`, by the relation to the transport along
`e`, and back to `x`, because `e` carries `x` to `x`. -/
def liftLoop (e : G.Edge v v) (x : S.Pt F v) : Tm S :=
  Tm.trans (.fam F (.vertex v)) (.point x) (moved x (.refl (.vertex v))) (.point x)
    (Tm.symm (.fam F (.vertex v)) (moved x (.refl (.vertex v))) (.point x)
      (.jBeta (.fam F (.var 1)) (.vertex v) (.point x)))
    (Tm.trans (.fam F (.vertex v)) (moved x (.refl (.vertex v))) (moved x (.edge e)) (.point x)
      (liftRel e x) (.over e x x))

theorem Derivable.liftLoop (hR : R v v (.edge e) (.refl v)) (hO : S.Over e x x) :
    Derivable R (tm [] (liftLoop e x) (.id (.fam F (.vertex v)) (.point x) (.point x))) := by
  have hb : Derivable R (ty ([] : Ctx S) .base) := .base .nil
  have hv : Derivable R (tm ([] : Ctx S) (.vertex v) .base) := .vertex v .nil
  have hF : Derivable R (ty ([.base] : Ctx S) (.fam F (.var 0))) :=
    .fam F (.var (.cons .nil hb) .zero)
  have hFv : Derivable R (ty ([] : Ctx S) (.fam F (.vertex v))) := .fam F hv
  have hx : Derivable R (tm ([] : Ctx S) (.point x) (.fam F (.vertex v))) := .point x .nil
  have hr : Derivable R (tm ([] : Ctx S) (.refl (.vertex v)) (.id .base (.vertex v) (.vertex v))) :=
    .refl hb hv
  have he : Derivable R (tm ([] : Ctx S) (.edge e) (.id .base (.vertex v) (.vertex v))) :=
    .edge e .nil
  have hI := hr.regular.2
  have tr : ∀ {Γ : Ctx S} {p : Tm S}, Derivable R (tm Γ p (.id .base (.vertex v) (.vertex v))) →
      Derivable R (tm Γ (moved x p) (.fam F (.vertex v))) := fun {Γ p} hp => by
    have hΓ := hp.regular.1
    exact .transport hΓ (.base hΓ) (.fam F (.var (.cons hΓ (.base hΓ)) .zero)) (.vertex v hΓ)
      (.vertex v hΓ) hp (.point x hΓ)
  have beta : Derivable R (tm [] (.jBeta (.fam F (.var 1)) (.vertex v) (.point x))
      (.id (.fam F (.vertex v)) (moved x (.refl (.vertex v))) (.point x))) :=
    .jBeta hb hv (hF.wk_ty (.pathCtx .nil hb hv)) hx
  have lift : Derivable R (tm [] (liftRel e x) (.id (.fam F (.vertex v))
      (moved x (.refl (.vertex v))) (moved x (.edge e)))) :=
    .map .nil hI hFv hr he (.symm .nil hI he hr (.rel .nil hR)) (tr (.endVar .nil hI hr))
  exact .trans .nil hFv hx (tr hr) hx (.symm .nil hFv (tr hr) hx beta)
    (.trans .nil hFv (tr hr) (tr he) hx lift (.over .nil hO))

/-- Relations weigh nothing, and each carried point weighs one. -/
def liftWeight (S : Families.{u} G) : Weight S (ULift.{u} Int) :=
  { rel := fun _ _ _ _ => 0, over := fun _ _ _ => ⟨1⟩, triangle := 0 }

theorem weight_liftLoop (e : G.Edge v v) (x : S.Pt F v) :
    weight (liftWeight S) (liftLoop e x) = ⟨1⟩ := by
  have h : weight (liftWeight S) (liftRel e x) = 0 := by
    refine congrFun (eval_map _ ?_) _
    rw [eval_symm]
    exact neg_eq_zero.2 (funext fun _ => zsmul_zero _)
  rw [liftLoop, weight_trans, weight_symm, weight_trans, h]
  have e₁ : weight (liftWeight S) (.over e x x) = ⟨1⟩ := one_zsmul _
  have e₂ : weight (liftWeight S) (.jBeta (.fam F (.var 1)) (.vertex v) (.point x)) = 0 := rfl
  rw [e₁, e₂, neg_zero, zero_add, zero_add]

/-- **The points of a family can have loops for each integer.** -/
theorem liftLoopPow_injective (hS : S.Basic) {m n : Int}
    (h : Connected R [] (.id (.fam F (.vertex v)) (.point x) (.point x))
      (loopZpow (.fam F (.vertex v)) (.point x) (liftLoop e x) m)
      (loopZpow (.fam F (.vertex v)) (.point x) (liftLoop e x) n)) : m = n := by
  have := h.weight_eq_of hS (liftWeight S) fun _ => rfl
  rw [weight_loopZpow _ _ _ (weight_liftLoop e x), weight_loopZpow _ _ _ (weight_liftLoop e x)]
    at this
  exact congrArg ULift.down this

/-- **The loop is not trivial.** -/
theorem liftLoop_not_refl (hS : S.Basic) :
    ¬ Connected R [] (.id (.fam F (.vertex v)) (.point x) (.point x)) (liftLoop e x)
      (.refl (.point x)) := fun h => by
  have := h.weight_eq_of hS (liftWeight S) fun _ => rfl
  rw [weight_liftLoop, weight_refl] at this
  exact Int.one_ne_zero (congrArg ULift.down this)

end Lift

/-! ## A family over the disc -/

/-- The relation that fills the loop of the circle with a disc. -/
def DiscRel : Relations circle := fun _ _ p q => HEq p circleLoop ∧
  HEq q (BasePath.refl (G := circle) ())

theorem discRel : DiscRel () () circleLoop (.refl (G := circle) ()) := ⟨HEq.rfl, HEq.rfl⟩

theorem disc_loop : ∀ {v w : circle.Vertex} (p : BasePath circle v w),
    BaseEqR DiscRel p (.refl (G := circle) ())
  | _, _, .edge _ => .rel discRel
  | _, _, .refl _ => .law (.rfl _)
  | _, _, .symm p => (BaseEqR.symm_congr (disc_loop p)).tr
      (.tr (.sym (.law (.refl_trans _))) (.law (.trans_symm _)))
  | _, _, .trans p q => (BaseEqR.trans_congr (disc_loop p) (disc_loop q)).tr
      (.law (.refl_trans _))

/-- Every closed loop of the disc is trivial. -/
theorem disc_loops_trivial {S : Families.{0} circle} (hS : S.PairsOnly) {t : Tm S}
    (h : IsPath DiscRel (.vertex ()) (.vertex ()) t) :
    Same DiscRel (.vertex ()) (.vertex ()) t (.refl (.vertex ())) := by
  obtain ⟨p, hp⟩ := exists_connected_quote hS h
  exact Same.trans hp (connected_of_baseEqR .nil (disc_loop p))

/-- One point over the circle, which the loop carries to itself, with the triangle rule for
pairs. -/
abbrev OnePointCover : Families.{0} circle where
  Sym := Unit
  Pt _ _ := Unit
  Over _ _ _ := True
  Triangle := True

theorem OnePointCover.pairsOnly : OnePointCover.PairsOnly := ⟨⟨id, id, id, id, id⟩, trivial⟩

/-- **A family over the disc with one given point has a loop for each integer.**  The base has
only trivial closed loops (`disc_loops_trivial`). -/
theorem disc_family_loops : ∃ t : Int → Tm OnePointCover,
    (∀ n, Derivable DiscRel (tm [] (t n) (.id (.fam (S := OnePointCover) () (.vertex ()))
      (.point (S := OnePointCover) (F := ()) (v := ()) ())
      (.point (S := OnePointCover) (F := ()) (v := ()) ())))) ∧
    ∀ m n, Connected DiscRel [] (.id (.fam (S := OnePointCover) () (.vertex ()))
      (.point (S := OnePointCover) (F := ()) (v := ()) ())
      (.point (S := OnePointCover) (F := ()) (v := ()) ())) (t m) (t n) → m = n :=
  have h := Derivable.liftLoop (S := OnePointCover) (e := ()) (x := ()) discRel trivial
  ⟨_, fun n => h.loopZpow n,
    fun _ _ h => liftLoopPow_injective (S := OnePointCover) (e := ()) (x := ())
      OnePointCover.pairsOnly.toBasic h⟩

end ComputationalPaths.DependentPath
