/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.EtaSound

/-!
# Path induction for links between values

Take two links that depend on an assignment for the context `Γ`, an end `y` and a path from `b` to
`y`.  If they commute with restriction and always have the same sides, and are equal at `refl b`,
then they are equal at every end and path (`Values.link_induction`).

The proof has two steps.  A value `z` of the path is itself a link, and along `z` the question for
the path with the value `z` becomes the question for the path with a constant value
(`Values.PathLinks.along`).  That case is a restriction of the case of the path variable, which is
determined by its start.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' c'' : Stage S}

namespace Values

variable {E : EdgeVals S} {Γ : Ctx S} {A : Ty S} {a : Tm S}

/-- A link for every assignment. -/
abbrev LinkAt (S : Families.{u} X.graph) : Type _ := ∀ c : Stage S, Asg c → Value c.sq

/-- The links `F` commute with restriction, for assignments that fit the context `Γ`. -/
def LinkNatural (E : EdgeVals S) (Γ : Ctx S) (F : LinkAt S) : Prop :=
  ∀ ⦃c : Stage S⦄ ⦃e : Asg c⦄, Fits E Γ e → ∀ ⦃c' : Stage S⦄ (ρ : Map c' c),
    F c' (e.res ρ) = (F c e).res ρ.sq

/-- The assignment `e` with an end and a path. -/
noncomputable def pathAsg (E : EdgeVals S) (a : Tm S) (e : Asg c) (ρ : Map c' c) (y q : Tm S)
    (vy vq : Value c') : Asg c' := e.path (code E a e) (a.subst e.tm) (val E a e) ρ y q vy vq

theorem pathAsg_res (e : Asg c) (ρ : Map c' c) (y q : Tm S) (vy vq : Value c') (τ : Map c'' c') :
    (pathAsg E a e ρ y q vy vq).res τ =
      pathAsg E a e (ρ.comp τ) (y.subst τ.sub) (q.subst τ.sub) (vy.res τ) (vq.res τ) := by
  simp only [pathAsg, Asg.path, Asg.res_cons, Asg.res_res, Code.res, Code.res_res, Value.res_res,
      Map.subst_comp]

/-- Every assignment for a context with an end and a path is of this form. -/
theorem Fits.eq_pathAsg (ha : TmOk E Γ a A) {e : Asg c} (f : Fits E (pathCtx Γ A a) e) :
    ∃ e₀ : Asg c, Fits E Γ e₀ ∧ e = pathAsg E a e₀ (.id c) (e.tm 1) (e.tm 0) (e.val 1) (e.val 0) ∧
      (Code.id (code E a e₀) (a.subst e₀.tm) (e.tm 1) (val E a e₀) (e.val 1)).Rt c (.id c)
        (e.tm 0) (e.val 0) := by
  obtain ⟨⟨f₀, -, e₁, -⟩, -, e₂, r⟩ := f
  have h₁ : e.cod 1 = code E a ((e.ren Nat.succ).ren Nat.succ) := e₁.trans (ha f₀).code_eq.symm
  have h₂ : e.cod 0 = .id (code E a ((e.ren Nat.succ).ren Nat.succ))
      (a.subst ((e.ren Nat.succ).ren Nat.succ).tm) (e.tm 1)
      (val E a ((e.ren Nat.succ).ren Nat.succ)) (e.val 1) := by
    refine e₂.trans ?_
    rw [← h₁]
    simp only [code, val, sem_id, Exp.wk, sem_ren, sem_var, Exp.subst_ren]
    exact congrArg (Code.id · _ _ _ _) e₁.symm
  refine ⟨_, f₀, ?_, h₂ ▸ r⟩
  rw [pathAsg, Asg.path, Asg.res_id, Code.res_id, Value.res_id, Map.subst_id]
  refine Asg.ext (funext ?_) (funext ?_) (funext ?_)
  · rintro (_ | _ | i) <;> rfl
  · rintro (_ | _ | i) <;> rfl
  · rintro (_ | _ | i)
    · exact h₂
    · exact h₁
    · rfl

/-- Two links over an end and a path that commute with restriction and have the same sides. -/
structure PathLinks (E : EdgeVals S) (Γ : Ctx S) (A : Ty S) (a : Tm S) (F G : LinkAt S) :
    Prop where
  /-- The first link commutes with restriction. -/
  left : LinkNatural E (pathCtx Γ A a) F
  /-- The second link commutes with restriction. -/
  right : LinkNatural E (pathCtx Γ A a) G
  /-- They have the same sides. -/
  side : ∀ ⦃c : Stage S⦄ ⦃e : Asg c⦄, Fits E (pathCtx Γ A a) e → ∀ i,
    (F c e).res (c.side i) = (G c e).res (c.side i)
  /-- They are right for the base type, at one point. -/
  rt : ∀ ⦃c : Stage S⦄ ⦃e : Asg c⦄, Fits E (pathCtx Γ A a) e → ∃ u,
    (Code.base : Code c.sq).Rt _ (.id _) u (F c e) ∧ (Code.base : Code c.sq).Rt _ (.id _) u (G c e)

section

variable {F G : LinkAt S} (H : PathLinks E Γ A a F G) (ha : TmOk E Γ a A)
  (ta : Derivable X.rel (.tm Γ a A)) {e : Asg c} (f : Fits E Γ e) {b q : Tm S} {y : Value c}
  {z : Value c.sq}
include H ha ta f

/-- Along the value `z` of a path, the links are equal at one end if they are equal at the
other. -/
theorem PathLinks.along (hz : (Code.id (code E a e) (a.subst e.tm) b (val E a e) y).Rt c (.id c) q
    (.path z)) (i : Bool)
    (h : F c (pathAsg E a e (.id c) b q (z.res (c.side i)) (.path ((z.res c.conn).res
      (c.side i).sq))) = G c (pathAsg E a e (.id c) b q (z.res (c.side i))
        (.path ((z.res c.conn).res (c.side i).sq)))) (j : Bool) :
    F c (pathAsg E a e (.id c) b q (z.res (c.side j)) (.path ((z.res c.conn).res
      (c.side j).sq))) = G c (pathAsg E a e (.id c) b q (z.res (c.side j))
        (.path ((z.res c.conn).res (c.side j).sq))) := by
  have hD : (semFamily E .base a e).Good :=
    semFamily_good ha .base f ta (.base (.pathCtx ta.regular.1 ta.regular.2 ta))
  have g : Fits E (pathCtx Γ A a) (pathAsg E a e c.pr b q z (.path (z.res c.conn))) :=
    Fits.path (C := .base) ha f (hD.at_along hz)
  have r : ∀ i, (pathAsg E a e c.pr b q z (.path (z.res c.conn))).res (c.side i) =
      pathAsg E a e (.id c) b q (z.res (c.side i)) (.path ((z.res c.conn).res (c.side i).sq)) :=
    fun i => by
      rw [pathAsg_res, Stage.sub_side, Exp.subst_var, Exp.subst_var, Stage.pr_side]; rfl
  have k : F c.sq (pathAsg E a e c.pr b q z (.path (z.res c.conn))) =
      G c.sq (pathAsg E a e c.pr b q z (.path (z.res c.conn))) := by
    obtain ⟨u, r₁, r₂⟩ := H.rt g
    refine (Code.Good.nice (T := (.base : Code c.sq.sq)) trivial).box_ext i r₁ r₂ ?_
      (H.side g false) (H.side g true)
    rw [show c.first i = (c.side i).sq from rfl, ← H.left g, ← H.right g, r]; exact h
  rw [← r, H.left g, H.right g, k]

/-- **Path induction for links**, for a right end and path. -/
theorem PathLinks.eq_of_start
    (h₀ : F c (pathAsg E a e (.id c) (a.subst e.tm) (.refl (a.subst e.tm)) (val E a e)
        (reflVal (code E a e) (a.subst e.tm) (val E a e))) =
      G c (pathAsg E a e (.id c) (a.subst e.tm) (.refl (a.subst e.tm)) (val E a e)
        (reflVal (code E a e) (a.subst e.tm) (val E a e)))) {vq : Value c}
    (hq : (Code.id (code E a e) (a.subst e.tm) b (val E a e) y).Rt c (.id c) q vq) :
    F c (pathAsg E a e (.id c) b q y vq) = G c (pathAsg E a e (.id c) b q y vq) := by
  have hT : (code E a e).Good := by rw [(ha f).code_eq]; exact (ha f).ty.good
  have hx : (code E a e).Rt c (.id c) (a.subst e.tm) (val E a e) := by
    rw [(ha f).code_eq]; exact (ha f).right
  have hD : (semFamily E .base a e).Good :=
    semFamily_good ha .base f ta (.base (.pathCtx ta.regular.1 ta.regular.2 ta))
  have c₀ : ∀ v : Value c.sq, (v.res c.conn).res (c.side false).sq =
      (v.res (c.side false)).res c.pr := fun v => by
    rw [Value.res_res, show (c.side false).sq = c.first false from rfl, Stage.conn_first,
      Stage.bits_same, Value.res_res]
  have c₁ : ∀ v : Value c.sq, (v.res c.conn).res (c.side true).sq = v := fun v => by
    rw [Value.res_res, show (c.side true).sq = c.first true from rfl, Stage.conn_first,
      Stage.bits_id, Value.res_id]
  obtain ⟨h, Y, κ, I, eκ⟩ := reflVal_spec hT hx
  obtain ⟨hq', z, rfl, -, rfl, m⟩ := Code.right_id.1 hq
  -- the path variable
  have hV : Fits E (pathCtx Γ A a) (pathAsg E a e (c.back h) (.var 1) (.var 0) Y
      (.path (Y.res (c.path h).pr))) := Fits.path (C := .base) ha f (hD.at_over I)
  have rV : ∀ {b q : Tm S} (hq : c.world.Has q (.id (code E a e).ty (a.subst e.tm) b)),
      (pathAsg E a e (c.back h) (.var 1) (.var 0) Y (.path (Y.res (c.path h).pr))).res
        (c.at h hq) = pathAsg E a e (.id c) b q (Y.res (c.at h hq))
          (.path ((Y.res (c.at h hq)).res c.pr)) := fun hq => by
    rw [pathAsg_res, Stage.back_at]
    refine congrArg _ ((Value.res_path _ _).trans (congrArg Value.path ?_))
    exact (Value.res_res Y _ _).trans ((congrArg Y.res (Stage.pr_at h hq)).trans
      (Value.res_res Y _ _).symm)
  have k := H.along ha ta f (I.path_right rfl) true (by
    rw [c₁, I.end, ← eκ]; exact h₀) false
  rw [c₀, I.start] at k
  have hk : F _ (pathAsg E a e (c.back h) (.var 1) (.var 0) Y (.path (Y.res (c.path h).pr))) =
      G _ (pathAsg E a e (c.back h) (.var 1) (.var 0) Y (.path (Y.res (c.path h).pr))) := by
    obtain ⟨u, r₁, r₂⟩ := H.rt hV
    refine Code.Nice.link_ext h (.refl h.regular.2 h) (E := .base)
      (Code.Good.nice trivial) r₁ r₂ ?_ (H.side hV)
    rw [← H.left hV, ← H.right hV, rV]; exact k
  have := H.along ha ta f hq false (by
    rw [c₀, hT.mv_unique m (I.mv rfl hq'), ← rV hq', H.left hV, H.right hV, hk]) true
  rwa [c₁] at this

end

/-- **Path induction for links.**  Two links over an end and a path are equal if they commute with
restriction, have the same sides, and are equal at `refl a`. -/
theorem link_induction {F G : LinkAt S} (H : PathLinks E Γ A a F G) (ha : TmOk E Γ a A)
    (ta : Derivable X.rel (.tm Γ a A))
    (h₀ : ∀ ⦃c : Stage S⦄ ⦃e : Asg c⦄, Fits E Γ e →
      F c (e.sub E (inst₂ a (.refl a))) = G c (e.sub E (inst₂ a (.refl a))))
    ⦃c : Stage S⦄ ⦃e : Asg c⦄ (f : Fits E (pathCtx Γ A a) e) : F c e = G c e := by
  obtain ⟨e₀, f₀, eq, r⟩ := f.eq_pathAsg ha
  rw [eq]
  refine H.eq_of_start ha ta f₀ ?_ r
  have := h₀ f₀
  have es : e₀.sub E (inst₂ a (.refl a)) = pathAsg E a e₀ (.id c) (a.subst e₀.tm)
      (.refl (a.subst e₀.tm)) (val E a e₀)
      (reflVal (code E a e₀) (a.subst e₀.tm) (val E a e₀)) := by
    refine Eq.trans ?_ ((path_eq ha ha (.refl ha) f₀).trans ?_)
    · refine Asg.ext (funext ?_) (funext ?_) (funext ?_)
      · rintro (_ | _ | i) <;> rfl
      · rintro (_ | _ | i)
        · rfl
        · rfl
        · exact congrArg Prod.fst (sem_var _ _ _)
      · rintro (_ | _ | i)
        · rfl
        · rfl
        · exact congrArg Prod.snd (sem_var _ _ _)
    · rw [show val E (.refl a) e₀ = _ from congrArg Prod.fst (sem_refl E e₀ a)]; rfl
  rwa [es] at this

end Values

end ComputationalPaths.DependentPath
