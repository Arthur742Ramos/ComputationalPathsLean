/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.IdentityFamily
import ComputationalPaths.Path.TypeTheory.DependentPath.OperationValues

/-!
# The link that belongs to a value of path induction

`IdentityFamily.lean` says that for each right value `v` of a path induction into identity types
there is a link `p` such that `v` belongs to every path `z` with `P z = p`.  Here this link is given
by a property, `EndLink`, so that it is unique and commutes with restriction.  Extensionality needs
this: the value of `fnExt` is built from one such link for each argument.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

/-- `p` is the link of the points `t` that belongs to the value `v` of the path induction at the
end `(b, q)`. -/
def EndLink (D : Family c) (T : Code c) (t d : Tm S) (x : Value c) (b q : Tm S)
    (v p : Value c.sq) : Prop :=
  ∃ (h : c.world.Has D.pt D.ty) (hq : c.world.Has q (.id D.ty D.pt b)) (Y W : Value (c.path h))
    (κ e l m : Value c.sq) (w : Value c) (r : Value c.sq) (Z : Value c.sq.sq),
    InductionOver D h d x Y κ e w l W m ∧ W.res (c.at h hq) = .path r ∧
    ((T.res c.pr).res c.sq.pr).Rt _ (.id _) t Z ∧
    Z.res (c.sq.side false) = (v.res (c.side false)).res c.pr ∧ Z.res (c.first false) = r ∧
    Z.res (c.first true) = v ∧ Z.res (c.sq.side true) = p

namespace EndLink

variable {D : Family c} {T : Code c} {t a₀ H : Tm S} {u₀ : Value c}
  {P : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Value c'} {b q d : Tm S} {x y : Value c}
  {v p p' : Value c.sq}

theorem unique (hD : D.Good) (hT : T.Good) (I : EndLink D T t d x b q v p)
    (I' : EndLink D T t d x b q v p') : p = p' := by
  obtain ⟨h, hq, Y, W, κ, e, l, m, w, r, Z, I, er, k, z, z₀, z₁, rfl⟩ := I
  obtain ⟨_, _, Y', W', κ', e', l', m', w', r', Z', I', er', k', z', z₀', z₁', rfl⟩ := I'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := I.unique hD I'
  obtain rfl := Value.path.inj (er.symm.trans er')
  refine congrArg (Value.res · (c.sq.side true))
    (((hT.res c.pr).res c.sq.pr).nice.box_ext₂ false k k' (z.trans z'.symm) ?_)
  rintro (_ | _)
  · exact z₀.trans z₀'.symm
  · exact z₁.trans z₁'.symm

theorem res (hD : D.Good) (hT : T.Good) (I : EndLink D T t d x b q v p) (ρ : Map c' c) :
    EndLink (D.res ρ) (T.res ρ) (t.subst ρ.sub) (d.subst ρ.sub) (x.res ρ) (b.subst ρ.sub)
      (q.subst ρ.sub) (v.res ρ.sq) (p.res ρ.sq) := by
  obtain ⟨h, hq, Y, W, κ, e, l, m, w, r, Z, I, er, k, z, z₀, z₁, rfl⟩ := I
  refine ⟨h.sub ρ.map, hq.sub' ρ.map, _, _, _, _, _, _, _, r.res ρ.sq, Z.res ρ.sq.sq,
    I.res hD ρ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Value.res_res W _ _).trans ((congrArg W.res (Stage.over_at h hq ρ)).trans
      ((Value.res_res W _ _).symm.trans ((congrArg (Value.res · ρ) er).trans (Value.res_path _ _))))
  · have := ((hT.res c.pr).res c.sq.pr).res_right k ρ.sq.sq
    refine this.cast ?_
    simp only [Code.res_res]; rw [Stage.Map.assoc c.pr, Stage.pr_comp, ← Stage.Map.assoc,
      Stage.pr_comp]
  · have := congrArg (Value.res · ρ.sq) z
    simp only [Value.res_res] at this ⊢
    refine Eq.trans ?_ (this.trans ?_)
    · exact congrArg Z.res (Map.ext (World.Hom.comp_id _) rfl)
    · rw [Stage.side_comp, Stage.Map.assoc, Stage.Map.assoc, Stage.pr_comp]
  · rw [← z₀, Value.res_res, Value.res_res]
    exact congrArg Z.res (Map.ext (World.Hom.comp_id _) rfl)
  · rw [← z₁, Value.res_res, Value.res_res]
    exact congrArg Z.res (Map.ext (World.Hom.comp_id _) rfl)
  · rw [Value.res_res, Value.res_res]
    exact congrArg Z.res (Map.ext (World.Hom.comp_id _) rfl)

/-- **There is one such link**, with the right sides.  It starts at `P m`, where `m` is the value of
`D.pt` moved along `q`. -/
theorem «exists» (hD : D.Good) (K : IsIdFamily D T a₀ H u₀ P)
    (hd : c.world.Has d (D.mot.subst (inst₂ D.pt (.refl D.pt)))) (hx : D.Start d x)
    (hq : c.world.Has q (.id D.ty D.pt b)) {y' : Value c}
    (Pr : ∀ {c' : Stage S} {ρ : Map c' c} {y : Tm S} {vy : Value c'}, D.code.Rt c' ρ y vy →
      ∀ {c'' : Stage S} (τ : Map c'' c'), P c'' (ρ.comp τ) (y.subst τ.sub) (vy.res τ) =
        (P c' ρ y vy).res τ)
    (hv : (Code.id T a₀ (H.subst (inst₂ b q)) u₀ y').Rt c (.id c) (.J D.mot D.pt d b q) (.path v)) :
    ∃ p, EndLink D T (H.subst (inst₂ b q)) d x b q v p ∧
      (T.res c.pr).Rt _ (.id _) (H.subst (inst₂ b q)) p ∧
      p.res (c.side false) = P c (.id c) b (D.code.move D.pt b q D.val) ∧
      p.res (c.side true) = y' := by
  obtain ⟨Y, κ, R⟩ := IsRefl.exists (h := hD.has) hD.code hD.ty hD.val
  obtain ⟨e, w, l, W, m, I⟩ := InductionOver.exists hD R hd (hD.start_refl hx R)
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
  refine ⟨Z.res (c.sq.side true), ⟨_, hq, Y, W, κ, e, l, m, w, r, Z, I, er, hZ, z₀, z₁ false,
    z₁ true, rfl⟩, ?_, ?_, ?_⟩
  · exact (((K.good.res _).res _).res_var hZ (ρ := c.sq.side true) rfl).cast (Code.pr_side _ _).symm
  · rw [Value.side_side]
    refine (congrArg (Value.res · (c.side true)) (z₁ false)).trans (E.trans ?_)
    have hY : D.code.Rt _ (c.back hD.has) (.var 1) Y := (Code.rt_res_id _ _).1 R.right
    rw [← Pr hY (c.at hD.has hq), Stage.back_at, (R.mv hD.ty hq).eq hD.code.nice]
    rfl
  · rw [Value.side_side]; exact (congrArg (Value.res · (c.side true)) (z₁ true)).trans e'

/-- A path with this link has the value `v`. -/
theorem induction (hD : D.Good) (K : IsIdFamily D T a₀ H u₀ P) {y' : Value c}
    (hv : (Code.id T a₀ (H.subst (inst₂ b q)) u₀ y').Rt c (.id c) (.J D.mot D.pt d b q) (.path v))
    (I : EndLink D T (H.subst (inst₂ b q)) d x b q v p) {z : Value c.sq}
    (hz : (Code.id D.code D.pt b D.val y).Rt c (.id c) q (.path z)) (ez : P c.sq c.pr b z = p) :
    IsInduction D d x b q z (.path v) := by
  obtain ⟨h, hq, Y, W, κ, e, l, m, w, r, Z, I, er, hZ, z₀, z₁, z₂, rfl⟩ := I
  obtain ⟨hj, v', ev, hv', e', M'⟩ := Code.right_id.1 hv
  obtain rfl := Value.path.inj ev
  refine ⟨h, hq, Y, W, κ, e, l, m, .path Z, w, I, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [K.along hD hz, ez]
    refine Code.right_id.2 ⟨?_, Z, rfl, hZ, rfl, ?_⟩
    · rw [Code.ty_res, Stage.sub_pr, Exp.subst_var]; exact hj
    · rw [z₀]
      have := M'.res K.good c.pr
      simpa only [Stage.sub_pr, Exp.subst_var] using this
  · rw [er]; exact congrArg Value.path z₁
  · exact Value.Flat.path _
  · exact congrArg Value.path z₂

end EndLink

end ComputationalPaths.DependentPath
