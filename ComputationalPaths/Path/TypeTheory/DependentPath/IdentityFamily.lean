/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.SourceLinks

/-!
# Path induction into identity types

Suppose that the family of a path induction consists of the paths from a fixed point to a point that
depends on the end `y` of the path variable.  An example is `Tm.map`, which applies a term to a
path.  Let `P` be the value of that point.  The value of the path induction then determines the link
`P z`, where `z` is the value of the path, and every link with the right sides occurs
(`IsIdFamily.exists`, `IsIdFamily.unique`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

theorem Value.pr_side (x : Value c) (e : Bool) : (x.res c.pr).res (c.side e) = x := by
  rw [res_res, Stage.pr_side, res_id]

/-- The family `D` consists of the paths from `a₀`, with the value `u₀`, to `H[y, q]`, with the
value `P y`, in the type with the code `T`. -/
structure IsIdFamily (D : Family c) (T : Code c) (a₀ H : Tm S) (u₀ : Value c)
    (P : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Value c') : Prop where
  /-- The code of the type is good. -/
  good : T.Good
  /-- The code of the family. -/
  fam : ∀ {c' : Stage S} {ρ : Map c' c} {y q : Tm S} {vy vq : Value c'}, D.At ρ y q vy vq →
    D.fam c' ρ y q vy vq = .id (T.res ρ) (a₀.subst ρ.sub) (H.subst (cons q (cons y ρ.sub)))
      (u₀.res ρ) (P c' ρ y vy)

namespace IsIdFamily

variable {D : Family c} {T : Code c} {a₀ H : Tm S} {u₀ : Value c}
  {P : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Value c'} {b q d : Tm S} {x y : Value c}
  {h : c.world.Has D.pt D.ty} {Y W : Value (c.path h)} {κ e l m : Value c.sq} {w : Value c}

/-- The value over the path variable, at the end `(b, q)`. -/
theorem over_at (hD : D.Good) (K : IsIdFamily D T a₀ H u₀ P)
    (I : InductionOver D h d x Y κ e w l W m) (hq : c.world.Has q (.id D.ty D.pt b)) :
    ∃ r, W.res (c.at h hq) = .path r ∧
      (T.res c.pr).Rt _ (.id _) (H.subst (inst₂ b q)) r ∧
      T.Mv a₀ (H.subst (inst₂ b q)) (.J D.mot D.pt d b q) u₀ (r.res (c.side false)) ∧
      r.res (c.side true) = (P _ (c.back h) (.var 1) Y).res (c.at h hq) := by
  have hW := (hD.over_good I.refl).res_right I.lift.rt (c.at h hq)
  rw [show (jOver D.mot D.pt d).subst (c.at h hq).sub = _ from jOver_inst₂ _ _ _ _ _] at hW
  rw [Family.over, K.fam (hD.at_over I.refl)] at hW
  have eT : (T.res (c.back h)).res (c.at h hq) = T := Code.back_at _ _ _
  have ea : (a₀.subst (c.back h).sub).subst (c.at h hq).sub = a₀ := by
    rw [← Map.subst_comp, Stage.back_at, Map.subst_id]
  have eu : (u₀.res (c.back h)).res (c.at h hq) = u₀ := by
    rw [Value.res_res, Stage.back_at, Value.res_id]
  have eH : (H.subst (cons (.var 0) (cons (.var 1) (c.back h).sub))).subst (c.at h hq).sub =
      H.subst (inst₂ b q) := by
    rw [Exp.subst_subst]
    refine Exp.subst_congr _ ?_
    rintro (_ | _ | i)
    · rfl
    · rfl
    · have := Map.subst_comp (.var i : Tm S) (c.back h) (c.at h hq)
      exact this.symm
  obtain ⟨-, r, er, hr, E, M⟩ := Code.right_id.1 (hW.cast (T := .id T a₀ (H.subst (inst₂ b q)) u₀ _)
    (by simp only [Code.res, eT, ea, eu, eH]; rfl))
  exact ⟨r, er, hr, M, E⟩

/-- The code along the value `z` of the path. -/
theorem along (hD : D.Good) (K : IsIdFamily D T a₀ H u₀ P) {z : Value c.sq}
    (hz : (Code.id D.code D.pt b D.val y).Rt c (.id c) q (.path z)) : D.along b q z =
      .id (T.res c.pr) a₀ (H.subst (inst₂ b q)) (u₀.res c.pr) (P c.sq c.pr b z) := by
  rw [Family.along, K.fam (hD.at_along hz), Stage.sub_pr, Exp.subst_var]

/-- The code at the end `(b, q)`. -/
theorem at_end (hD : D.Good) (K : IsIdFamily D T a₀ H u₀ P) {z : Value c.sq}
    (hz : (Code.id D.code D.pt b D.val y).Rt c (.id c) q (.path z)) :
    D.fam c (.id c) b q y (.path z) =
      .id T a₀ (H.subst (inst₂ b q)) u₀ (P c (.id c) b y) := by
  rw [K.fam (hD.at_end hz), Stage.sub_id, Exp.subst_var, Code.res_id, Value.res_id]

/-- **Every link with the right sides occurs.**  For each right value `v` of the path induction
there is a link `p` such that `v` belongs to every `z` with `P z = p`.  The link `p` starts at
`P m`, where `m` is the value of `D.pt` moved along `q`. -/
theorem «exists» (hD : D.Good) (K : IsIdFamily D T a₀ H u₀ P)
    (I : InductionOver D h d x Y κ e w l W m) (hq : c.world.Has q (.id D.ty D.pt b))
    {v : Value c.sq} {y' : Value c}
    (hv : (Code.id T a₀ (H.subst (inst₂ b q)) u₀ y').Rt c (.id c) (.J D.mot D.pt d b q) (.path v)) :
    ∃ p, (T.res c.pr).Rt _ (.id _) (H.subst (inst₂ b q)) p ∧
      p.res (c.side false) = (P _ (c.back h) (.var 1) Y).res (c.at h hq) ∧
      p.res (c.side true) = y' ∧
      ∀ {z : Value c.sq}, (Code.id D.code D.pt b D.val y).Rt c (.id c) q (.path z) →
        P c.sq c.pr b z = p → IsInduction D d x b q z (.path v) := by
  obtain ⟨r, er, hr, M, E⟩ := K.over_at hD I hq
  obtain ⟨hj, v', ev, hv', e', M'⟩ := Code.right_id.1 hv
  obtain rfl := Value.path.inj ev
  have e₀ : r.res (c.side false) = v.res (c.side false) := K.good.mv_unique M M'
  have hu : (T.res c.pr).Rt _ (.id _) (H.subst (inst₂ b q)) ((v.res (c.side false)).res c.pr) :=
    (K.good.res c.pr).res_var hv' (ρ := (c.side false).comp c.pr) rfl |>.cast' (Value.res_res _ _ _)
      (by rw [Code.res_res]; rfl)
  obtain ⟨Z, hZ, z₀, z₁⟩ := ((K.good.res c.pr).res c.sq.pr).nice.box₂ false
    (w := (v.res (c.side false)).res c.pr) (z := fun i => bif i then v else r)
    (t := H.subst (inst₂ b q)) (hu.cast (Code.pr_side _ _)) (by
      rintro (_ | _)
      · exact hr.cast (by simp only [Code.res_res]; rfl)
      · exact hv'.cast (by simp only [Code.res_res]; rfl)) (by
      rintro (_ | _)
      · rw [Value.pr_side]; exact e₀.symm
      · rw [Value.pr_side]; rfl)
  refine ⟨Z.res (c.sq.side true), ?_, ?_, ?_, fun {z} hz ez => ?_⟩
  · exact (((K.good.res _).res _).res_var hZ (ρ := c.sq.side true) rfl).cast (Code.pr_side _ _).symm
  · rw [Value.side_side]; exact (congrArg (Value.res · (c.side true)) (z₁ false)).trans E
  · rw [Value.side_side]; exact (congrArg (Value.res · (c.side true)) (z₁ true)).trans e'
  · refine ⟨h, hq, Y, W, κ, e, l, m, .path Z, w, I, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [K.along hD hz, ez]
      refine Code.right_id.2 ⟨?_, Z, rfl, hZ, rfl, ?_⟩
      · rw [Code.ty_res, Stage.sub_pr, Exp.subst_var]; exact hj
      · rw [z₀]
        have := M'.res K.good c.pr
        simpa only [Stage.sub_pr, Exp.subst_var] using this
    · rw [er]; exact congrArg Value.path (z₁ false)
    · exact Value.Flat.path _
    · exact congrArg Value.path (z₁ true)

/-- **The value of the path induction determines the link.** -/
theorem unique (hD : D.Good) (K : IsIdFamily D T a₀ H u₀ P) {z z' : Value c.sq} {v : Value c}
    (hz : (Code.id D.code D.pt b D.val y).Rt c (.id c) q (.path z))
    (hz' : (Code.id D.code D.pt b D.val y).Rt c (.id c) q (.path z'))
    (J : IsInduction D d x b q z v) (J' : IsInduction D d x b q z' v) :
    P c.sq c.pr b z = P c.sq c.pr b z' := by
  obtain ⟨h, hq, Y, W, κ, e, l, m, e', w, I, E, rfl⟩ := J
  obtain ⟨_, _, Y', W', κ', f, l', m', f', w', I', E', ev⟩ := J'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := I.unique hD I'
  have r₁ := E.right
  have r₂ := E'.right
  rw [K.along hD hz] at r₁
  rw [K.along hD hz'] at r₂
  obtain ⟨-, Z, rfl, k₁, a₁, m₁⟩ := Code.right_id.1 r₁
  obtain ⟨-, Z', rfl, k₂, a₂, m₂⟩ := Code.right_id.1 r₂
  rw [← a₁, ← a₂]
  refine congrArg (Value.res · (c.sq.side true))
    (((K.good.res c.pr).res c.sq.pr).nice.box_ext₂ false k₁ k₂
      ((K.good.res c.pr).mv_unique m₁ m₂) ?_)
  rintro (_ | _)
  · exact Value.path.inj (E.side.trans E'.side.symm)
  · exact Value.path.inj ev.symm

end IsIdFamily

/-! ## Identity types are sets -/

theorem Code.id_congr {T T' : Code c} {a a' b b' : Tm S} {x x' y y' : Value c} (e₁ : T = T')
    (e₂ : a = a') (e₃ : b = b') (e₄ : x = x') (e₅ : y = y') :
    Code.id T a b x y = .id T' a' b' x' y' := by rw [e₁, e₂, e₃, e₄, e₅]

/-- A square whose two sides are constant is a constant link between them. -/
theorem Value.square_const {T : Code c} (hT : T.Good) {t : Tm S} {Z : Value c.sq.sq}
    (hZ : ((T.res c.pr).res c.sq.pr).Rt _ (.id _) t Z) {V : Bool → Value c}
    (h : ∀ i, Z.res (c.sq.side i) = (V i).res c.pr) :
    Z.res (c.first false) = Z.res (c.first true) := by
  have e : Z = (Z.res (c.first false)).res c.pr.sq := by
    have k : ∀ i, Z.res (c.sq.side i) =
        ((Z.res (c.first false)).res c.pr.sq).res (c.sq.side i) := fun i => by
      rw [Value.res_res, Stage.side_comp, ← Value.res_res, ← Value.side_side, h i,
        Value.pr_side]
    have g := (hT.res c.pr).res c.sq.pr
    have r := ((g.res _).res_var (g.res_var hZ (ρ := c.first false) rfl) (ρ := c.pr.sq) rfl).cast
      (T := (T.res c.pr).res c.sq.pr) (by
        simp only [Code.res_res]; exact congrArg T.res (Map.ext rfl rfl))
    refine g.nice.box_ext false hZ r ?_ (k false) (k true)
    rw [Value.res_res (Z.res (c.first false))]
    exact (Value.res_id _).symm
  conv_rhs => rw [e]
  rw [Value.res_res (Z.res (c.first false))]
  exact (Value.res_id _).symm

/-- **Identity types are sets, at the level of values.**  A link between two values of the same
path, in one identity type, is constant. -/
theorem Code.Rt.id_const {T : Code c} {a b β : Tm S} {x y : Value c} {l : Value c.sq}
    (hT : (Code.id T a b x y).Good) (h : ((Code.id T a b x y).res c.pr).Rt _ (.id _) β l) :
    l.res (c.side false) = l.res (c.side true) := by
  rw [Code.res, Stage.sub_pr, Exp.subst_var, Exp.subst_var] at h
  obtain ⟨hβ, Z, rfl, hZ, z₁, z₀⟩ := Code.right_id.1 h
  rw [Code.ty_res, Stage.sub_pr, Exp.subst_var] at hβ
  have m := ((hT.1.move_spec hβ hT.2.1).res hT.1 c.pr)
  rw [Stage.sub_pr, Exp.subst_var, Exp.subst_var, Exp.subst_var] at m
  have e := (hT.1.res c.pr).mv_unique z₀ m
  exact congrArg Value.path (Value.square_const hT.1 hZ
    (V := fun i => bif i then y else T.move a b β x)
    (by rintro (_ | _)
        · exact e
        · exact z₁))

end ComputationalPaths.DependentPath
