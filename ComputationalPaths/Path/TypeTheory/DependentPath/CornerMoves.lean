/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.IdentityFamily

/-!
# Moving a value along one path for each corner

Let `a` be a point such that any two paths from `a` with the same end are connected in exactly one
way.  Numerals are such points.  Take a term `t` that depends on a point, with a value over the path
variable from `a`.  If each corner `k` has its own path `p k` from `a` to `b`, then the restrictions
of this value along the paths `p k` fit together to one value of `t[b]`.

* `Spread c`: a term and its type that depend on the end of a path from `a`.  The code of the type
  depends on one path for each corner.
* `Spread.IsBridge`: the link between the values at two paths `p` and `q`.  It comes from any path
  from `p` to `q`, and it does not depend on this choice (`IsBridge.unique`).
* `Spread.exists_triangle`: these links can be composed.
* `Spread.IsSpread`: the value for one path at each corner.  It exists, is unique, and is stable
  under restriction.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' c'' : Stage S}

/-- A term that depends on the end of a path from a point, with codes of its type for one path at
each corner. -/
structure Spread (c : Stage S) where
  /-- The type of the point. -/
  ty : Ty S
  /-- The point. -/
  pt : Tm S
  /-- The dependent type, with one more variable. -/
  mot : Ty S
  /-- The term, with one more variable. -/
  tm : Tm S
  /-- The codes of the type. -/
  fam : ∀ c' : Stage S, Map c' c → Tm S → (c'.corners → Tm S) → Code c'

namespace Spread

/-- `p` is a path from the point to `b`. -/
abbrev Path (D : Spread c) (ρ : Map c' c) (b p : Tm S) : Prop :=
  c'.world.Has p (.id (D.ty.subst ρ.sub) (D.pt.subst ρ.sub) b)

/-- `t` is a connection between the paths `p` and `q`. -/
abbrev Conn (D : Spread c) (ρ : Map c' c) (b p q t : Tm S) : Prop :=
  c'.world.Has t (.id (.id (D.ty.subst ρ.sub) (D.pt.subst ρ.sub) b) p q)

/-- The term at the end `b`. -/
abbrev term (D : Spread c) (ρ : Map c' c) (b : Tm S) : Tm S := D.tm.subst (cons b ρ.sub)

/-- The parts fit together, and paths from the point are connected in one way. -/
structure Good (D : Spread c) : Prop where
  /-- The point is typed. -/
  has : c.world.Has D.pt D.ty
  /-- The codes are good. -/
  fam : ∀ {c' : Stage S} {ρ : Map c' c} {b : Tm S} {p : c'.corners → Tm S},
    (∀ k, D.Path ρ b (p k)) → (D.fam c' ρ b p).Good
  /-- They are codes of the type. -/
  fam_ty : ∀ {c' : Stage S} {ρ : Map c' c} {b : Tm S} {p : c'.corners → Tm S},
    (∀ k, D.Path ρ b (p k)) → (D.fam c' ρ b p).ty = D.mot.subst (cons b ρ.sub)
  /-- They commute with restriction. -/
  fam_res : ∀ {c' : Stage S} {ρ : Map c' c} {b : Tm S} {p : c'.corners → Tm S},
    (∀ k, D.Path ρ b (p k)) → ∀ {c'' : Stage S} (τ : Map c'' c'), D.fam c'' (ρ.comp τ)
      (b.subst τ.sub) (fun k => (p (τ.fn k)).subst τ.sub) = (D.fam c' ρ b p).res τ
  /-- Two paths with the same end are connected. -/
  conn : ∀ {c' : Stage S} {ρ : Map c' c} {b p q : Tm S}, D.Path ρ b p → D.Path ρ b q →
    ∃ t, D.Conn ρ b p q t
  /-- Two such connections are connected. -/
  conn₂ : ∀ {c' : Stage S} {ρ : Map c' c} {b p q t t' : Tm S},
    D.Conn ρ b p q t → D.Conn ρ b p q t' →
    ∃ s, c'.world.Has s (.id (.id (.id (D.ty.subst ρ.sub) (D.pt.subst ρ.sub) b) p q) t t')

variable {D : Spread c} {ρ : Map c' c} {b p q r : Tm S}

theorem Path.res (hp : D.Path ρ b p) (τ : Map c'' c') :
    D.Path (ρ.comp τ) (b.subst τ.sub) (p.subst τ.sub) := by
  have := World.Has.sub' hp τ.map
  rwa [Path, Map.subst_comp, Map.subst_comp]

theorem term_res (b : Tm S) (τ : Map c'' c') :
    (D.term ρ b).subst τ.sub = D.term (ρ.comp τ) (b.subst τ.sub) := by
  rw [term, term, Exp.subst_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | i)
  · rfl
  · exact (Map.subst_comp (.var i) ρ τ).symm

/-! ## The map to the path variable -/

section Gen

variable (h : c.world.Has D.pt D.ty)

/-- The map that sends the path variable to a path. -/
def gen (ρ : Map c' c) (hp : D.Path ρ b p) : Map c' (c.path h) :=
  (Stage.over h ρ).comp (c'.at (h.sub ρ.map) hp)

theorem gen_sub (hp : D.Path ρ b p) : (gen h ρ hp).sub = cons p (cons b ρ.sub) := by
  funext i
  change ((Stage.over h ρ).sub i).subst (inst₂ b p) = _
  rw [Stage.over_sub]
  rcases i with _ | _ | i
  · rfl
  · rfl
  · exact Exp.wk_wk_inst₂ _ _ _

theorem gen_back (hp : D.Path ρ b p) : (c.back h).comp (gen h ρ hp) = ρ :=
  Map.ext (World.Hom.ext (funext fun i => by
    change (gen h ρ hp).sub (i + 2) = _; rw [gen_sub]; rfl)) rfl

theorem gen_eq {m : Map c' (c.path h)} (hp : D.Path ρ b p) (e : m.sub = cons p (cons b ρ.sub))
    (f : m.fn = ρ.fn) : m = gen h ρ hp :=
  Map.ext (World.Hom.ext (e.trans (gen_sub h hp).symm)) f

theorem gen_comp (hp : D.Path ρ b p) (τ : Map c'' c') :
    (gen h ρ hp).comp τ = gen h (ρ.comp τ) (hp.res τ) := by
  refine gen_eq h _ (funext fun i => ?_) rfl
  change ((gen h ρ hp).sub i).subst τ.sub = _
  rw [gen_sub]
  rcases i with _ | _ | i <;> rfl

end Gen

/-! ## Values over the path variable -/

/-- `W` is a right value of the term over the path variable. -/
def Over (D : Spread c) (h : c.world.Has D.pt D.ty) (W : Value (c.path h)) : Prop :=
  (D.fam (c.path h) (c.back h) (.var 1) fun _ => .var 0).Rt _ (.id _) (D.term (c.back h) (.var 1)) W

variable {h : c.world.Has D.pt D.ty} {W : Value (c.path h)}

theorem path_var (h : c.world.Has D.pt D.ty) : D.Path (c.back h) (.var 1) (.var 0) := by
  have := World.Hom.path_ok h
  rwa [← World.Hom.subst_back _ h, ← World.Hom.subst_back _ h] at this

theorem fam_gen (hD : D.Good) (hp : D.Path ρ b p) :
    (D.fam (c.path h) (c.back h) (.var 1) fun _ => .var 0).res (gen h ρ hp) =
      D.fam c' ρ b fun _ => p := by
  rw [← hD.fam_res fun _ => path_var h, gen_back]
  change D.fam c' ρ ((gen h ρ hp).sub 1) (fun _ => (gen h ρ hp).sub 0) = _
  rw [gen_sub]; rfl

/-- The value at a path. -/
theorem Over.right (hD : D.Good) (hW : D.Over h W) (hp : D.Path ρ b p) :
    (D.fam c' ρ b fun _ => p).Rt _ (.id _) (D.term ρ b) (W.res (gen h ρ hp)) := by
  have := (hD.fam fun _ => path_var h).res_right hW (gen h ρ hp)
  rw [fam_gen hD, term_res, gen_back] at this
  rwa [show (Exp.var 1 : Tm S).subst (gen h ρ hp).sub = b by
    change (gen h ρ hp).sub 1 = b; rw [gen_sub]; rfl] at this

/-! ## The link between the values at two paths -/

/-- A path at the start and a path at the end. -/
def two (p q : Tm S) {K : Type} (k : K × Bool) : Tm S := bif k.2 then q else p

theorem path_two (hp : D.Path ρ b p) (hq : D.Path ρ b q) (k : c'.sq.corners) :
    D.Path (ρ.comp c'.pr) b (two p q k) := by
  rcases k with ⟨k, _ | _⟩
  · have := hp.res c'.pr; rwa [Stage.sub_pr, Exp.subst_var, Exp.subst_var] at this
  · have := hq.res c'.pr; rwa [Stage.sub_pr, Exp.subst_var, Exp.subst_var] at this

theorem fam_two (hD : D.Good) (hp : D.Path ρ b p) (hq : D.Path ρ b q) (τ : Map c'' c') :
    (D.fam c'.sq (ρ.comp c'.pr) b (two p q)).res τ.sq =
      D.fam c''.sq ((ρ.comp τ).comp c''.pr) (b.subst τ.sub)
        (two (p.subst τ.sub) (q.subst τ.sub)) := by
  rw [← hD.fam_res (path_two hp hq), Map.assoc, Stage.pr_comp, ← Map.assoc]
  congr 1
  funext ⟨k, i⟩; cases i <;> rfl

theorem fam_two_side (hD : D.Good) (hp : D.Path ρ b p) (hq : D.Path ρ b q) (i : Bool) :
    (D.fam c'.sq (ρ.comp c'.pr) b (two p q)).res (c'.side i) =
      D.fam c' ρ b fun _ => bif i then q else p := by
  rw [← hD.fam_res (path_two hp hq), Map.assoc, Stage.pr_side, Map.comp_id, Stage.sub_side,
    Exp.subst_var]
  congr 1
  funext k; exact Exp.subst_var _

theorem fam_two_self (hD : D.Good) (hp : D.Path ρ b p) :
    D.fam c'.sq (ρ.comp c'.pr) b (two p p) = (D.fam c' ρ b fun _ => p).res c'.pr := by
  rw [← hD.fam_res fun _ => hp, Stage.sub_pr, Exp.subst_var]
  congr 1
  funext ⟨k, i⟩; cases i <;> exact (Exp.subst_var _).symm

/-- The new end of a path, as a path. -/
theorem path_end (hp : D.Path ρ b p) : D.Path (ρ.comp (c'.back hp)) b.wk.wk (.var 1) := by
  have := World.Hom.end_ok hp
  rw [Path, Map.subst_comp, Map.subst_comp]
  rwa [show ∀ A : Ty S, A.subst (c'.back hp).sub = _ from fun _ => World.Hom.subst_back _ hp,
    show (D.pt.subst ρ.sub).subst (c'.back hp).sub = _ from World.Hom.subst_back _ hp]

theorem path_wk (hp : D.Path ρ b p) (hq : D.Path ρ b q) :
    D.Path (ρ.comp (c'.back hp)) b.wk.wk q.wk.wk := by
  have := hq.res (c'.back hp)
  rwa [show b.subst (c'.back hp).sub = _ from World.Hom.subst_back _ hp,
    show q.subst (c'.back hp).sub = _ from World.Hom.subst_back _ hp] at this

/-- `V` is the link from the value at `p` to the value at a new path `q`, with a connection from `p`
to `q`. -/
structure IsBridgeOver (D : Spread c) (h : c.world.Has D.pt D.ty) (W : Value (c.path h))
    (ρ : Map c' c) (b : Tm S) {A : Ty S} (hp : c'.world.Has p A) (V : Value (c'.path hp).sq) :
    Prop where
  /-- It is right. -/
  right : (D.fam (c'.path hp).sq ((ρ.comp (c'.back hp)).comp (c'.path hp).pr) b.wk.wk
    (two p.wk.wk (.var 1))).Rt _ (.id _) (D.term (ρ.comp (c'.back hp)) b.wk.wk) V
  /-- Its start. -/
  start : ∀ m : Map (c'.path hp) (c.path h),
    m.sub = cons p.wk.wk (cons b.wk.wk (ρ.comp (c'.back hp)).sub) → m.fn = ρ.fn →
      V.res ((c'.path hp).side false) = W.res m
  /-- Its end. -/
  «end» : ∀ m : Map (c'.path hp) (c.path h),
    m.sub = cons (.var 1) (cons b.wk.wk (ρ.comp (c'.back hp)).sub) → m.fn = ρ.fn →
      V.res ((c'.path hp).side true) = W.res m
  /-- It is constant if the new path is `p`. -/
  base : ∀ m : Map c' (c.path h), m.sub = cons p (cons b ρ.sub) → m.fn = ρ.fn →
    V.res (c'.base hp).sq = (W.res m).res c'.pr

/-- `e` is the link from the value at `p` to the value at `q`. -/
def IsBridge (D : Spread c) (h : c.world.Has D.pt D.ty) (W : Value (c.path h)) (ρ : Map c' c)
    (b p q : Tm S) (e : Value c'.sq) : Prop :=
  ∃ (hp : D.Path ρ b p) (t : Tm S) (ht : D.Conn ρ b p q t) (V : Value (c'.path hp).sq),
    IsBridgeOver D h W ρ b hp V ∧ V.res (c'.at hp ht).sq = e

section At

variable {t : Tm S} (hp : D.Path ρ b p) (ht : D.Conn ρ b p q t)

theorem path_right (ht : D.Conn ρ b p q t) :
    D.Path ρ b q := ht.regular.2.id_inv.2.2

include ht in
theorem back_at : (ρ.comp (c'.back hp)).comp (c'.at hp ht) = ρ := by
  rw [Map.assoc, Stage.back_at, Map.comp_id]

include ht in
theorem term_at : (D.term (ρ.comp (c'.back hp)) b.wk.wk).subst (inst₂ q t) = D.term ρ b := by
  refine (term_res (D := D) (ρ := ρ.comp (c'.back hp)) b.wk.wk (c'.at hp ht)).trans ?_
  rw [back_at, show b.wk.wk.subst (c'.at hp ht).sub = b from Exp.wk_wk_inst₂ _ _ _]

theorem fam_at (hD : D.Good) : (D.fam (c'.path hp).sq ((ρ.comp (c'.back hp)).comp (c'.path hp).pr)
    b.wk.wk (two p.wk.wk (.var 1))).res (c'.at hp ht).sq =
      D.fam c'.sq (ρ.comp c'.pr) b (two p q) := by
  rw [fam_two hD (path_wk hp hp) (path_end hp), back_at,
    show b.wk.wk.subst (c'.at hp ht).sub = b from Exp.wk_wk_inst₂ _ _ _,
    show p.wk.wk.subst (c'.at hp ht).sub = p from Exp.wk_wk_inst₂ _ _ _]; rfl

theorem gen_wk_at (hq : D.Path ρ b r) :
    (gen h _ (path_wk hp hq)).comp (c'.at hp ht) = gen h ρ hq := by
  refine gen_eq h _ (funext fun i => ?_) rfl
  change ((gen h _ (path_wk hp hq)).sub i).subst (inst₂ q t) = _
  rw [gen_sub]
  rcases i with _ | _ | i
  · exact Exp.wk_wk_inst₂ _ _ _
  · exact Exp.wk_wk_inst₂ _ _ _
  · exact (Map.subst_comp (.var i) (ρ.comp (c'.back hp)) (c'.at hp ht)).symm.trans (by
      rw [back_at]; rfl)

theorem gen_end_at : (gen h _ (path_end hp)).comp (c'.at hp ht) = gen h ρ (path_right ht) := by
  refine gen_eq h _ (funext fun i => ?_) rfl
  change ((gen h _ (path_end hp)).sub i).subst (inst₂ q t) = _
  rw [gen_sub]
  rcases i with _ | _ | i
  · rfl
  · exact Exp.wk_wk_inst₂ _ _ _
  · exact (Map.subst_comp (.var i) (ρ.comp (c'.back hp)) (c'.at hp ht)).symm.trans (by
      rw [back_at]; rfl)

end At

theorem IsBridgeOver.exists (hD : D.Good) (hW : D.Over h W) (hp : D.Path ρ b p) :
    ∃ V, IsBridgeOver D h W ρ b hp V := by
  have k := path_two (path_wk hp hp) (path_end hp)
  obtain ⟨V, r, v₀, v₁, v⟩ := (hD.fam k).nice.full_link hp (.refl hp.regular.2 hp)
    (W := W.res (gen h _ (path_wk hp hp))) (W' := W.res (gen h _ (path_end hp)))
    (r := (W.res (gen h ρ hp)).res c'.pr) (u := D.term (ρ.comp (c'.back hp)) b.wk.wk)
    ((hW.right hD _).cast (fam_two_side hD (path_wk hp hp) (path_end hp) false))
    ((hW.right hD _).cast (fam_two_side hD (path_wk hp hp) (path_end hp) true)) (by
      rw [term_at hp (.refl hp.regular.2 hp)]
      refine Code.Rt.cast ?_ ((fam_at hp _ hD).trans (fam_two_self hD hp))
      exact (hD.fam fun _ => hp).res_var (hW.right hD hp) rfl) (by
      rw [Value.pr_side, Value.res_res, gen_wk_at]) (by
      rw [Value.pr_side, Value.res_res, gen_end_at])
  refine ⟨V, r, fun m e f => v₀.trans ?_, fun m e f => v₁.trans ?_, fun m e f => v.trans ?_⟩
  · rw [gen_eq h (path_wk hp hp) e f]
  · rw [gen_eq h (path_end hp) e f]
  · rw [gen_eq h hp e f]

theorem IsBridgeOver.unique (hD : D.Good) {hp : D.Path ρ b p} {V V' : Value (c'.path hp).sq}
    (H : IsBridgeOver D h W ρ b hp V) (H' : IsBridgeOver D h W ρ b hp V') : V = V' :=
  (hD.fam (path_two (path_wk hp hp) (path_end hp))).nice.link_ext hp (.refl hp.regular.2 hp)
    H.right H'.right ((H.base _ (gen_sub h hp) rfl).trans (H'.base _ (gen_sub h hp) rfl).symm)
    fun i => by
      cases i
      · exact (H.start _ (gen_sub h (path_wk hp hp)) rfl).trans
          (H'.start _ (gen_sub h (path_wk hp hp)) rfl).symm
      · exact (H.end _ (gen_sub h (path_end hp)) rfl).trans
          (H'.end _ (gen_sub h (path_end hp)) rfl).symm

namespace IsBridge

variable {e e' : Value c'.sq}

theorem left (H : IsBridge D h W ρ b p q e) : D.Path ρ b p := let ⟨hp, _⟩ := H; hp

theorem right (H : IsBridge D h W ρ b p q e) : D.Path ρ b q :=
  let ⟨_, _, ht, _⟩ := H; path_right ht

theorem «exists» (hD : D.Good) (hW : D.Over h W) (hp : D.Path ρ b p) (hq : D.Path ρ b q) :
    ∃ e, IsBridge D h W ρ b p q e := by
  obtain ⟨t, ht⟩ := hD.conn hp hq
  obtain ⟨V, H⟩ := IsBridgeOver.exists hD hW hp
  exact ⟨_, hp, t, ht, V, H, rfl⟩

/-- The link is right. -/
theorem rt (hD : D.Good) (H : IsBridge D h W ρ b p q e) :
    (D.fam c'.sq (ρ.comp c'.pr) b (two p q)).Rt _ (.id _) (D.term ρ b) e := by
  obtain ⟨hp, t, ht, V, H, rfl⟩ := H
  have := (hD.fam (path_two (path_wk hp hp) (path_end hp))).res_right H.right (c'.at hp ht).sq
  rw [fam_at hp ht hD] at this
  rwa [show (D.term (ρ.comp (c'.back hp)) b.wk.wk).subst (c'.at hp ht).sq.sub = _ from
    term_at hp ht] at this

theorem start (H : IsBridge D h W ρ b p q e) : e.res (c'.side false) = W.res (gen h ρ H.left) := by
  obtain ⟨hp, t, ht, V, H, rfl⟩ := H
  rw [Value.res_res, Stage.side_comp, ← Value.res_res, H.start _ (gen_sub h (path_wk hp hp)) rfl,
    Value.res_res, gen_wk_at]

theorem «end» (H : IsBridge D h W ρ b p q e) : e.res (c'.side true) = W.res (gen h ρ H.right) := by
  obtain ⟨hp, t, ht, V, H, rfl⟩ := H
  rw [Value.res_res, Stage.side_comp, ← Value.res_res, H.end _ (gen_sub h (path_end hp)) rfl,
    Value.res_res, gen_end_at]

/-- Links are stable under restriction. -/
theorem res (hD : D.Good) (H : IsBridge D h W ρ b p q e) (τ : Map c'' c') :
    IsBridge D h W (ρ.comp τ) (b.subst τ.sub) (p.subst τ.sub) (q.subst τ.sub) (e.res τ.sq) := by
  obtain ⟨hp, t, ht, V, H, rfl⟩ := H
  -- the same for a type that is only equal to the type of the path
  have key : ∀ {A : Ty S} (_ : (Exp.id (D.ty.subst ρ.sub) (D.pt.subst ρ.sub) b).subst τ.sub = A)
      (h₁ : c''.world.Has (p.subst τ.sub) A), ∃ V' : Value (c''.path h₁).sq,
        IsBridgeOver D h W (ρ.comp τ) (b.subst τ.sub) h₁ V' ∧
          ∀ (t' : Tm S) (h₂ : c''.world.Has t' (.id A (p.subst τ.sub) (q.subst τ.sub))),
            t' = t.subst τ.sub → V'.res (c''.at h₁ h₂).sq = (V.res (c'.at hp ht).sq).res τ.sq := by
    rintro _ rfl h₁
    have hb : (c'.back hp).comp (Stage.over hp τ) = τ.comp (c''.back h₁) := Stage.back_over hp τ
    have hs : ∀ u : Tm S, u.wk.wk.subst (Stage.over hp τ).sub = (u.subst τ.sub).wk.wk := fun u => by
      rw [← World.Hom.subst_back _ hp, ← World.Hom.subst_back _ h₁]
      exact (Map.subst_comp u (c'.back hp) (Stage.over hp τ)).symm.trans
        ((congrArg (fun m : Map _ c' => u.subst m.sub) hb).trans (Map.subst_comp u _ _))
    have hr : (ρ.comp (c'.back hp)).comp (Stage.over hp τ) = (ρ.comp τ).comp (c''.back h₁) := by
      rw [Map.assoc, hb, Map.assoc]
    have hv : (Exp.var 1 : Tm S).subst (Stage.over hp τ).sub = .var 1 := by
      change (Stage.over hp τ).sub 1 = _; rw [Stage.over_sub]; rfl
    refine ⟨V.res (Stage.over hp τ).sq, ⟨?_, fun m e f => ?_, fun m e f => ?_, fun m e f => ?_⟩,
      ?_⟩
    · have := (hD.fam (path_two (path_wk hp hp) (path_end hp))).res_right H.right
        (Stage.over hp τ).sq
      rw [fam_two hD (path_wk hp hp) (path_end hp), hr, hs, hs, hv] at this
      rwa [show (D.term (ρ.comp (c'.back hp)) b.wk.wk).subst (Stage.over hp τ).sq.sub = _ from
        term_res (D := D) _ (Stage.over hp τ), hr, hs] at this
    · rw [Value.res_res, Stage.side_comp, ← Value.res_res,
        H.start _ (gen_sub h (path_wk hp hp)) rfl, Value.res_res, gen_comp]
      refine congrArg W.res (gen_eq h _ ?_ f).symm
      rw [e, hs, hs, hr]
    · rw [Value.res_res, Stage.side_comp, ← Value.res_res,
        H.end _ (gen_sub h (path_end hp)) rfl, Value.res_res, gen_comp]
      refine congrArg W.res (gen_eq h _ ?_ f).symm
      rw [e, hs, hv, hr]
    · have eb : (Stage.over hp τ).sq.comp (c''.base h₁).sq = (c'.base hp).sq.comp τ.sq :=
        congrArg Map.sq (Stage.over_base hp τ)
      rw [Value.res_res, eb, ← Value.res_res, H.base _ (gen_sub h hp) rfl, Value.res_res,
        Value.res_res, Value.res_res, Stage.pr_comp, ← Map.assoc, gen_comp]
      refine congrArg (fun m => W.res (m.comp c''.pr)) (gen_eq h _ e f).symm
    · rintro _ h₂ rfl
      rw [Value.res_res, Value.res_res]
      exact congrArg (fun m : Map _ _ => V.res m.sq) (Stage.over_at hp ht τ)
  have hp' := hp.res τ
  obtain ⟨V', H', k⟩ := key (A := .id _ _ _)
    (by rw [Exp.subst, ← Map.subst_comp, ← Map.subst_comp]) hp'
  have ht' : D.Conn (ρ.comp τ) (b.subst τ.sub) (p.subst τ.sub) (q.subst τ.sub)
      (t.subst τ.sub) := by
    have := World.Has.sub' ht τ.map
    rwa [Conn, Map.subst_comp, Map.subst_comp]
  exact ⟨hp', _, ht', V', H', k _ ht' rfl⟩

/-- **The link does not depend on the connection between the two paths.** -/
theorem unique (hD : D.Good) (H : IsBridge D h W ρ b p q e) (H' : IsBridge D h W ρ b p q e') :
    e = e' := by
  have K := H
  obtain ⟨hp, t, ht, V, H, rfl⟩ := H
  obtain ⟨_, t', ht', V', H', rfl⟩ := H'
  obtain rfl := H.unique hD H'
  obtain ⟨s, hs⟩ := hD.conn₂ ht ht'
  -- over a new connection `t''`, compare the link for `t''` with the one for `t`
  have wk : ∀ {k : Kind} (u : Exp S k), u.subst (c'.back ht).sub = u.wk.wk := fun u =>
    World.Hom.subst_back u ht
  have hv : (c'.path ht).world.Has (.var 1) (.id ((Exp.id (D.ty.subst ρ.sub) (D.pt.subst ρ.sub)
      b).subst (c'.back ht).sub) (p.subst (c'.back ht).sub) (q.subst (c'.back ht).sub)) := by
    have := World.Hom.end_ok ht
    rw [wk, wk, wk]; exact this
  obtain ⟨n, hn, fn⟩ : ∃ n : Map (c'.path ht) (c'.path hp),
      n.sub = cons (.var 1) (cons (q.subst (c'.back ht).sub) (c'.back ht).sub) ∧
        n.fn = _root_.id := by
    refine ⟨(Stage.over hp (c'.back ht)).comp ((c'.path ht).at (hp.sub (c'.back ht).map) hv),
      funext fun i => ?_, rfl⟩
    change ((Stage.over hp (c'.back ht)).sub i).subst (inst₂ _ _) = _
    rw [Stage.over_sub]
    rcases i with _ | _ | i
    · rfl
    · rfl
    · exact Exp.wk_wk_inst₂ _ _ _
  have hb : (c'.back hp).comp n = c'.back ht := by
    refine Map.ext (World.Hom.ext (funext fun i => ?_)) fn
    change n.sub (i + 2) = _; rw [hn]; rfl
  have hρ : (ρ.comp (c'.back hp)).comp n = ρ.comp (c'.back ht) := by rw [Map.assoc, hb]
  have hw : ∀ u : Tm S, u.wk.wk.subst n.sub = u.subst (c'.back ht).sub := fun u => by
    rw [hn, wk_subst_cons, wk_subst_cons]
  have hv₁ : (Exp.var 1 : Tm S).subst n.sub = q.subst (c'.back ht).sub := by
    change n.sub 1 = _; rw [hn]; rfl
  have hat : ∀ {t₁ s₁ : Tm S} (h₁ : D.Conn ρ b p q t₁)
      (h₂ : c'.world.Has s₁ (.id (.id (.id (D.ty.subst ρ.sub) (D.pt.subst ρ.sub) b) p q) t t₁)),
      n.comp (c'.at ht h₂) = c'.at hp h₁ := by
    intro t₁ s₁ h₁ h₂
    refine Map.ext (World.Hom.ext (funext fun i => ?_)) fn
    change (n.sub i).subst (inst₂ t₁ s₁) = inst₂ q t₁ i
    rw [hn]
    rcases i with _ | _ | i
    · rfl
    · change (q.subst (c'.back ht).sub).subst _ = _
      rw [wk]; exact Exp.wk_wk_inst₂ _ _ _
    · rfl
  have k₀ : V.res n.sq = (V.res (c'.at hp ht).sq).res (c'.back ht).sq := by
    have hE := (hD.fam (path_two hp (path_right ht))).res (c'.back ht).sq
    refine hE.nice.link_ext ht (.refl ht.regular.2 ht)
      (u := (D.term ρ b).subst (c'.back ht).sub) ?_ ?_ ?_ fun i => ?_
    · have := (hD.fam (path_two (path_wk hp hp) (path_end hp))).res_right H.right n.sq
      rw [fam_two hD (path_wk hp hp) (path_end hp), hρ, hw, hw, hv₁] at this
      rw [fam_two hD hp (path_right ht)]
      refine Eq.mp (congrArg (fun u => Code.Rt _ _ _ u _) ?_) this
      refine (term_res (D := D) _ n).trans (Eq.trans ?_ (term_res (D := D) b (c'.back ht)).symm)
      rw [hρ, hw]
    · exact (hD.fam (path_two hp (path_right ht))).res_right (K.rt hD) (c'.back ht).sq
    · rw [Value.res_res, Value.res_res, ← Stage.sq_comp, ← Stage.sq_comp, Stage.back_at,
        hat ht, Stage.sq_id, Value.res_id]
    · rw [Value.res_res, Value.res_res, Stage.side_comp, Stage.side_comp, ← Value.res_res,
        ← Value.res_res _ (c'.side i)]
      cases i
      · rw [H.start _ (gen_sub h (path_wk hp hp)) rfl, K.start, Value.res_res, Value.res_res,
          gen_comp, gen_comp]
        refine congrArg W.res (gen_eq h _ ((gen_sub h _).trans ?_) (congrArg Map.fn hρ))
        rw [hw, hw, hρ]
      · rw [H.end _ (gen_sub h (path_end hp)) rfl, K.end, Value.res_res, Value.res_res,
          gen_comp, gen_comp]
        refine congrArg W.res (gen_eq h _ ((gen_sub h _).trans ?_) (congrArg Map.fn hρ))
        rw [hw, hv₁, hρ]
  have := congrArg (Value.res · (c'.at ht hs).sq) k₀
  rwa [Value.res_res, Value.res_res, ← Stage.sq_comp, ← Stage.sq_comp, Stage.back_at,
    hat ht', Stage.sq_id, Value.res_id, eq_comm] at this

end IsBridge

/-! ## Composites of links -/

/-- Restriction to other corners. -/
theorem fam_part (hD : D.Good) {P : c'.corners → Tm S} (hP : ∀ k, D.Path ρ b (P k))
    {τ : Map c'' c'} (e : τ.sub = .var) :
    (D.fam c' ρ b P).res τ = D.fam c'' (ρ.comp τ) b fun k => P (τ.fn k) := by
  rw [← hD.fam_res hP, e, Exp.subst_var]
  congr 1
  funext k; exact Exp.subst_var _

/-- One path for each of three copies. -/
def three (p q r : Tm S) {K : Type} (k : K × Three) : Tm S :=
  match k.2 with
  | .mid => p
  | .end => q
  | .far => r

theorem Path.var (hp : D.Path ρ b p) {τ : Map c'' c'} (e : τ.sub = .var) :
    D.Path (ρ.comp τ) b p := by
  have := hp.res τ; rwa [e, Exp.subst_var, Exp.subst_var] at this

theorem path_three (hp : D.Path ρ b p) (hq : D.Path ρ b q) (hr : D.Path ρ b r)
    (k : c'.tri.corners) : D.Path (ρ.comp c'.pr₃) b (three p q r k) := by
  rcases k with ⟨k, _ | _ | _⟩
  exacts [hp.var rfl, hq.var rfl, hr.var rfl]

section Triangle

variable (hD : D.Good) (hp : D.Path ρ b p) (hq : D.Path ρ b q) (hr : D.Path ρ b r)
include hD hp hq hr

theorem three_fst : (D.fam c'.tri (ρ.comp c'.pr₃) b (three p q r)).res c'.fst₃ =
    D.fam c'.sq (ρ.comp c'.pr) b (two p q) := by
  rw [fam_part hD (path_three hp hq hr) rfl, Map.assoc]
  change D.fam c'.sq (ρ.comp c'.pr) b _ = _
  congr 1; funext ⟨k, i⟩; cases i <;> rfl

theorem three_snd : (D.fam c'.tri (ρ.comp c'.pr₃) b (three p q r)).res c'.snd₃ =
    D.fam c'.sq (ρ.comp c'.pr) b (two q r) := by
  rw [fam_part hD (path_three hp hq hr) rfl, Map.assoc]
  change D.fam c'.sq (ρ.comp c'.pr) b _ = _
  congr 1; funext ⟨k, i⟩; cases i <;> rfl

theorem three_out : (D.fam c'.tri (ρ.comp c'.pr₃) b (three p q r)).res c'.out₃ =
    D.fam c'.sq (ρ.comp c'.pr) b (two p r) := by
  rw [fam_part hD (path_three hp hq hr) rfl, Map.assoc]
  change D.fam c'.sq (ρ.comp c'.pr) b _ = _
  congr 1; funext ⟨k, i⟩; cases i <;> rfl

theorem fam_three (τ : Map c'' c') : (D.fam c'.tri (ρ.comp c'.pr₃) b (three p q r)).res τ.tri =
    D.fam c''.tri ((ρ.comp τ).comp c''.pr₃) (b.subst τ.sub)
      (three (p.subst τ.sub) (q.subst τ.sub) (r.subst τ.sub)) := by
  rw [← hD.fam_res (path_three hp hq hr), Map.assoc, ← Stage.pr₃_res, ← Map.assoc]
  congr 1
  funext ⟨k, i⟩; cases i <;> rfl

end Triangle

/-- Restriction of a link along the end of a connection. -/
theorem IsBridge.res_at (hD : D.Good) {t : Tm S} (hq : D.Path ρ b q) (ht : D.Conn ρ b q r t)
    {e : Value (c'.path hq).sq}
    (H : IsBridge D h W (ρ.comp (c'.back hq)) b.wk.wk p.wk.wk (.var 1) e) :
    IsBridge D h W ρ b p r (e.res (c'.at hq ht).sq) := by
  have := H.res hD (c'.at hq ht)
  rwa [back_at, show b.wk.wk.subst (c'.at hq ht).sub = b from Exp.wk_wk_inst₂ _ _ _,
    show p.wk.wk.subst (c'.at hq ht).sub = p from Exp.wk_wk_inst₂ _ _ _] at this

/-- **The links between the values at three paths fit together.** -/
theorem exists_triangle (hD : D.Good) (hW : D.Over h W) {e₁ e₂ e₃ : Value c'.sq}
    (H₁ : IsBridge D h W ρ b p q e₁) (H₂ : IsBridge D h W ρ b q r e₂)
    (H₃ : IsBridge D h W ρ b p r e₃) :
    ∃ G : Value c'.tri, (D.fam c'.tri (ρ.comp c'.pr₃) b (three p q r)).Rt _ (.id _) (D.term ρ b) G ∧
      G.res c'.fst₃ = e₁ ∧ G.res c'.snd₃ = e₂ ∧ G.res c'.out₃ = e₃ := by
  have hp := H₁.left
  have K₂ := H₂
  obtain ⟨hq, t, ht, V, HV, rfl⟩ := H₂
  have wk : ∀ {k : Kind} (u : Exp S k), u.subst (c'.back hq).sub = u.wk.wk := fun u =>
    World.Hom.subst_back u hq
  have hpw := path_wk hq hp
  have hqw := path_wk hq hq
  have hrw := path_end hq
  -- compose over the variable end of a path from `q`
  have B₁ : IsBridge D h W (ρ.comp (c'.back hq)) b.wk.wk p.wk.wk q.wk.wk
      (e₁.res (c'.back hq).sq) := by
    have := H₁.res hD (c'.back hq); rwa [wk, wk, wk] at this
  have hE := hD.fam (path_three hpw hqw hrw)
  obtain ⟨G, hG, g₁, g₂⟩ := hE.nice.glue
    (cover_three (K := (c'.path hq).corners) false) (x := e₁.res (c'.back hq).sq) (y := V)
    (t := D.term (ρ.comp (c'.back hq)) b.wk.wk)
    ((B₁.rt hD).cast (three_fst hD hpw hqw hrw))
    (HV.right.cast (three_snd hD hpw hqw hrw))
    (B₁.end.trans (HV.start _ (gen_sub h hqw) rfl).symm)
  replace g₁ : G.res (c'.path hq).fst₃ = _ := g₁
  replace g₂ : G.res (c'.path hq).snd₃ = _ := g₂
  obtain ⟨f, F⟩ := IsBridge.exists hD hW hpw hrw
  have key : G.res (c'.path hq).out₃ = f := by
    have hq₀ := Derivable.refl hq.regular.2 hq
    refine (hD.fam (path_two hpw hrw)).nice.link_ext hq hq₀
      ((hE.res_var hG rfl).cast (three_out hD hpw hqw hrw).symm) (F.rt hD) ?_ fun i => ?_
    · rw [IsBridge.unique hD (F.res_at hD hq hq₀) H₁, Value.res_res]
      have h₀ : G.res (c'.at hq hq₀).tri = e₁.res (c'.bits₃ false true true) := by
        have hT := hD.fam (path_three hp hq hq)
        refine hT.nice.cover_ext (t := D.term ρ b)
          (cover_three (K := c'.corners) false) ?_ ?_ ?_ ?_
        · have := hE.res_right hG (c'.at hq hq₀).tri
          rw [fam_three hD hpw hqw hrw, back_at,
            show ∀ u : Tm S, u.wk.wk.subst (c'.at hq hq₀).sub = u from
              fun u => Exp.wk_wk_inst₂ _ _ _,
            show ∀ u : Tm S, u.wk.wk.subst (c'.at hq hq₀).sub = u from
              fun u => Exp.wk_wk_inst₂ _ _ _,
            show ∀ u : Tm S, u.wk.wk.subst (c'.at hq hq₀).sub = u from
              fun u => Exp.wk_wk_inst₂ _ _ _,
            show (D.term (ρ.comp (c'.back hq)) b.wk.wk).subst (c'.at hq hq₀).tri.sub = _ from
              term_at hq hq₀] at this
          exact this
        · refine ((hD.fam (path_two hp hq)).res_var (H₁.rt hD) rfl).cast ?_
          rw [fam_part hD (path_two hp hq) rfl, Map.assoc]
          change D.fam c'.tri (ρ.comp c'.pr₃) b _ = D.fam c'.tri (ρ.comp c'.pr₃) b _
          congr 1; funext ⟨k, i⟩; cases i <;> rfl
        · change (G.res _).res c'.fst₃ = (e₁.res _).res c'.fst₃
          rw [Value.res_res, Value.res_res, Stage.tri_fst, ← Value.res_res, g₁, Stage.bits_fst,
            Stage.bits_id]
          exact Value.res_res e₁ _ _
        · change (G.res _).res c'.snd₃ = (e₁.res _).res c'.snd₃
          rw [Value.res_res, Value.res_res, Stage.tri_snd, ← Value.res_res, g₂, Stage.bits_snd,
            Stage.bits_same, ← Value.res_res, H₁.end]
          exact HV.base _ (gen_sub h _) rfl
      have := congrArg (Value.res · c'.out₃) h₀
      rwa [Value.res_res, Value.res_res, Stage.tri_out, Stage.bits_out, Stage.bits_id,
        Value.res_id] at this
    · cases i
      · rw [Value.res_res, Stage.out_start, ← Value.res_res, g₁, F.start]
        exact B₁.start
      · rw [Value.res_res, Stage.out_end, ← Value.res_res, g₂, F.end]
        exact HV.end _ (gen_sub h _) rfl
  refine ⟨G.res (c'.at hq ht).tri, ?_, ?_, ?_, ?_⟩
  · have := hE.res_right hG (c'.at hq ht).tri
    rw [fam_three hD hpw hqw hrw, back_at,
      show b.wk.wk.subst (c'.at hq ht).sub = b from Exp.wk_wk_inst₂ _ _ _,
      show p.wk.wk.subst (c'.at hq ht).sub = p from Exp.wk_wk_inst₂ _ _ _,
      show q.wk.wk.subst (c'.at hq ht).sub = q from Exp.wk_wk_inst₂ _ _ _,
      show (D.term (ρ.comp (c'.back hq)) b.wk.wk).subst (c'.at hq ht).tri.sub = _ from
        term_at hq ht] at this
    exact this
  · rw [Value.res_res, Stage.tri_fst, ← Value.res_res, g₁]
    exact (Value.res_res e₁ _ _).trans (Value.res_id e₁)
  · rw [Value.res_res, Stage.tri_snd, ← Value.res_res, g₂]
  · rw [Value.res_res, Stage.tri_out, ← Value.res_res, key]
    exact IsBridge.unique hD (F.res_at hD hq ht) H₃

/-! ## One path at each corner -/

/-- The first two of three corners. -/
def _root_.ComputationalPaths.DependentPath.Three.fst (e : Bool) : Three :=
  bif e then .end else .mid

/-- The last two of three corners. -/
def _root_.ComputationalPaths.DependentPath.Three.snd (e : Bool) : Three :=
  bif e then .far else .end

/-- The first and the last of three corners. -/
def _root_.ComputationalPaths.DependentPath.Three.out (e : Bool) : Three :=
  bif e then .far else .mid

theorem cover_center : CornerCover Three.fst Three.snd (fun _ : Unit => true) fun _ => false where
  nonempty := inferInstance
  comm _ := rfl
  pull := by rintro (_ | _) (_ | _) h <;> first | exact ⟨(), rfl, rfl⟩ | cases h
  inj := by rintro (_ | _) (_ | _) h <;> first | rfl | cases h
  inj' := by rintro (_ | _) (_ | _) h <;> first | rfl | cases h
  cover := by
    rintro (_ | _ | _)
    exacts [.inl ⟨false, rfl⟩, .inl ⟨true, rfl⟩, .inr ⟨true, rfl⟩]

theorem cover_start : CornerCover Three.fst Three.out (fun _ : Unit => false) fun _ => false where
  nonempty := inferInstance
  comm _ := rfl
  pull := by rintro (_ | _) (_ | _) h <;> first | exact ⟨(), rfl, rfl⟩ | cases h
  inj := by rintro (_ | _) (_ | _) h <;> first | rfl | cases h
  inj' := by rintro (_ | _) (_ | _) h <;> first | rfl | cases h
  cover := by
    rintro (_ | _ | _)
    exacts [.inl ⟨false, rfl⟩, .inl ⟨true, rfl⟩, .inr ⟨true, rfl⟩]

/-- The corners `i` and `j`. -/
def pair (c : Stage S) (i j : c.corners) : Map (c.on Bool) c := c.part fun e => bif e then j else i

/-- The corner `i` at the start and the corner `j` at the end. -/
def diag (c : Stage S) (i j : c.corners) : Map (c.on Bool) c.sq :=
  c.sq.part fun e => (bif e then j else i, e)

/-- The corners `i` and `j` at the start, and `j` at the end. -/
def bend (c : Stage S) (i j : c.corners) : Map (c.on Three) c.sq :=
  c.sq.part fun
    | .mid => (i, false)
    | .end => (j, false)
    | .far => (j, true)

/-- A value over two copies of the corners is given at `i` and at the copy of `j` by its start and
by the two copies of `j`. -/
theorem diag_eq {E : Code c.sq} (hE : E.Good) {t : Tm S} {x : Value c.sq} (hx : E.Rt _ (.id _) t x)
    {E' : Code c.sq} (hE' : E'.Good) {y : Value c.sq} (hy : E'.Rt _ (.id _) t y) (i j : c.corners)
    (e : E.res (bend c i j) = E'.res (bend c i j))
    (h : x.res (c.side false) = y.res (c.side false)) (h' : x.res (c.tooth j) = y.res (c.tooth j)) :
    x.res (diag c i j) = y.res (diag c i j) := by
  have k : x.res (bend c i j) = y.res (bend c i j) := by
    refine (hE.res (bend c i j)).nice.cover_ext (t := t) cover_center (hE.res_var hx rfl)
      ((hE'.res_var hy rfl).cast e) ?_ ?_
    · rw [Value.res_res, Value.res_res,
        show (bend c i j).comp ((c.on Three).part Three.fst) = (c.side false).comp (pair c i j) from
          Map.ext rfl (funext fun e => by cases e <;> rfl), ← Value.res_res, h, Value.res_res]
    · rw [Value.res_res, Value.res_res,
        show (bend c i j).comp ((c.on Three).part Three.snd) = c.tooth j from
          Map.ext rfl (funext fun e => by cases e <;> rfl), h']
  have := congrArg (Value.res · ((c.on Three).part Three.out)) k
  rwa [Value.res_res, Value.res_res,
    show (bend c i j).comp ((c.on Three).part Three.out) = diag c i j from
      Map.ext rfl (funext fun e => by cases e <;> rfl)] at this

/-- `y` is the value for the path `P k` at the corner `k`: between two corners it is the link
between the values at their paths. -/
structure IsSpread (D : Spread c) (h : c.world.Has D.pt D.ty) (W : Value (c.path h))
    (ρ : Map c' c) (b : Tm S) (P : c'.corners → Tm S) (y : Value c') : Prop where
  /-- It is right. -/
  right : (D.fam c' ρ b P).Rt _ (.id _) (D.term ρ b) y
  /-- Its links. -/
  link : ∀ i j : c'.corners, ∃ e, IsBridge D h W ρ b (P i) (P j) e ∧
    y.res (pair c' i j) = e.res (diag c' i j)

namespace IsSpread

variable {P : c'.corners → Tm S} {y y' : Value c'}

theorem path (H : IsSpread D h W ρ b P y) (k : c'.corners) : D.Path ρ b (P k) :=
  let ⟨_, B, _⟩ := H.link k k; B.left

/-- **The value for one path at each corner is unique.** -/
theorem unique (hD : D.Good) (H : IsSpread D h W ρ b P y) (H' : IsSpread D h W ρ b P y') :
    y = y' := by
  obtain ⟨j⟩ := c'.ne
  have hT := hD.fam H.path
  have hp : ∀ i k, y.res (pair c' i k) = y'.res (pair c' i k) := fun i k => by
    obtain ⟨e, B, h₁⟩ := H.link i k
    obtain ⟨e', B', h₂⟩ := H'.link i k
    rw [h₁, h₂, B.unique hD B']
  let m : Map c'.sq c' := ⟨.id _, fun x => bif x.2 then x.1 else j⟩
  have key : y.res m = y'.res m := by
    refine (hT.res m).nice.comb_ext (hT.res_var H.right rfl)
      (hT.res_var H'.right rfl) ?_ fun k => ?_
    · have := congrArg (Value.res · ((c'.on Bool).part fun _ : c'.corners => false)) (hp j j)
      rw [Value.res_res, Value.res_res] at this ⊢; exact this
    · rw [Value.res_res, Value.res_res,
        show m.comp (c'.tooth k) = pair c' j k from
          Map.ext rfl (funext fun e => by cases e <;> rfl), hp]
  have := congrArg (Value.res · (c'.side true)) key
  rwa [Value.res_res, Value.res_res, show m.comp (c'.side true) = .id c' from rfl, Value.res_id,
    Value.res_id] at this

/-- Such values are stable under restriction. -/
theorem res (hD : D.Good) (H : IsSpread D h W ρ b P y) (τ : Map c'' c') :
    IsSpread D h W (ρ.comp τ) (b.subst τ.sub) (fun k => (P (τ.fn k)).subst τ.sub) (y.res τ) where
  right := by
    have := (hD.fam H.path).res_right H.right τ
    rwa [← hD.fam_res H.path, term_res] at this
  link i j := by
    obtain ⟨e, B, h₁⟩ := H.link (τ.fn i) (τ.fn j)
    refine ⟨_, B.res hD τ, ?_⟩
    let σ : Map (c''.on Bool) (c'.on Bool) := ⟨τ.map, _root_.id⟩
    have s₁ : τ.comp (pair c'' i j) = (pair c' (τ.fn i) (τ.fn j)).comp σ :=
      Map.ext (World.Hom.comp_id τ.map) (funext fun e => by cases e <;> rfl)
    have s₂ : τ.sq.comp (diag c'' i j) = (diag c' (τ.fn i) (τ.fn j)).comp σ :=
      Map.ext (World.Hom.comp_id τ.map) (funext fun e => by cases e <;> rfl)
    rw [Value.res_res, Value.res_res, s₁, s₂, ← Value.res_res, h₁, Value.res_res]

/-- **There is a value for every choice of one path at each corner.** -/
theorem «exists» (hD : D.Good) (hW : D.Over h W) (hP : ∀ k, D.Path ρ b (P k)) :
    ∃ y, IsSpread D h W ρ b P y := by
  obtain ⟨j₀⟩ := c'.ne
  choose β B using fun k => IsBridge.exists hD hW (hP j₀) (hP k)
  -- the paths over two copies of the corners: `P j₀` at the start
  let Q : c'.sq.corners → Tm S := fun k => bif k.2 then P k.1 else P j₀
  have hQ : ∀ k, D.Path (ρ.comp c'.pr) b (Q k) := by
    rintro ⟨k, _ | _⟩
    exacts [(hP j₀).var rfl, (hP k).var rfl]
  have hE := hD.fam hQ
  have fam : ∀ {K : Type} [Nonempty K] (i : K → c'.sq.corners) (k : c'.corners),
      (∀ x, Q (i x) = two (P j₀) (P k) (i x)) →
        (D.fam c'.sq (ρ.comp c'.pr) b Q).res (c'.sq.part i) =
          (D.fam c'.sq (ρ.comp c'.pr) b (two (P j₀) (P k))).res (c'.sq.part i) := by
    intro K _ i k e
    rw [fam_part hD hQ rfl, fam_part hD (path_two (hP j₀) (hP k)) rfl]
    exact congrArg _ (funext e)
  obtain ⟨e, he, e₀, e₁⟩ := hE.nice.comb (t := D.term ρ b) (x := W.res (gen h ρ (hP j₀)))
    (E := fun k => (β k).res (c'.tooth k)) (by
      refine (hW.right hD (hP j₀)).cast ?_
      rw [fam_part hD hQ rfl, Map.assoc, Stage.pr_side, Map.comp_id]; rfl) (fun k => by
      refine ((hD.fam (path_two (hP j₀) (hP k))).res_var ((B k).rt hD) rfl).cast ?_
      exact fam (fun e => (k, e)) k fun e => by cases e <;> rfl) fun k => by
      rw [Value.res_res, Stage.tooth_tip, ← Value.res_res, (B k).start]
  refine ⟨e.res (c'.side true), ?_, fun i j => ?_⟩
  · refine (hE.res_var he rfl).cast ?_
    rw [fam_part hD hQ rfl, Map.assoc, Stage.pr_side, Map.comp_id]; rfl
  · obtain ⟨b₂, B₂⟩ := IsBridge.exists hD hW (hP i) (hP j)
    refine ⟨b₂, B₂, ?_⟩
    obtain ⟨G, hG, g₁, g₂, g₃⟩ := exists_triangle hD hW (B i) B₂ (B j)
    have d : ∀ k, e.res (diag c' j₀ k) = (β k).res (diag c' j₀ k) := fun k =>
      diag_eq hE he (hD.fam (path_two (hP j₀) (hP k))) ((B k).rt hD) j₀ k
        (fam _ k (by rintro (_ | _ | _) <;> rfl)) (e₀.trans (B k).start.symm) (e₁ k)
    let m : Map (c'.on Three) c'.sq := c'.sq.part fun
      | .mid => (j₀, false)
      | .end => (i, true)
      | .far => (j, true)
    let g : Map (c'.on Three) c'.tri := c'.tri.part fun
      | .mid => (j₀, .mid)
      | .end => (i, .end)
      | .far => (j, .far)
    have hT := hD.fam (path_three (hP j₀) (hP i) (hP j))
    have key : e.res m = G.res g := by
      refine (hE.res m).nice.cover_ext (t := D.term ρ b) cover_start (hE.res_var he rfl)
        ((hT.res_var hG rfl).cast ?_) ?_ ?_
      · rw [fam_part hD hQ rfl, fam_part hD (path_three (hP j₀) (hP i) (hP j)) rfl, Map.assoc,
          Map.assoc]
        change D.fam (c'.on Three) (ρ.comp (c'.part _)) b _ = D.fam _ (ρ.comp (c'.part _)) b _
        congr 1
        · refine congrArg (fun i => ρ.comp (c'.part i)) (funext fun x => ?_)
          cases x <;> rfl
        · funext x; cases x <;> rfl
      · rw [Value.res_res, Value.res_res,
          show m.comp ((c'.on Three).part Three.fst) = diag c' j₀ i from
            Map.ext rfl (funext fun e => by cases e <;> rfl),
          show g.comp ((c'.on Three).part Three.fst) = c'.fst₃.comp (diag c' j₀ i) from
            Map.ext rfl (funext fun e => by cases e <;> rfl), ← Value.res_res, g₁, d]
      · rw [Value.res_res, Value.res_res,
          show m.comp ((c'.on Three).part Three.out) = diag c' j₀ j from
            Map.ext rfl (funext fun e => by cases e <;> rfl),
          show g.comp ((c'.on Three).part Three.out) = c'.out₃.comp (diag c' j₀ j) from
            Map.ext rfl (funext fun e => by cases e <;> rfl), ← Value.res_res, g₃, d]
    have s₁ : (c'.side true).comp (pair c' i j) = m.comp ((c'.on Three).part Three.snd) :=
      Map.ext rfl (funext fun e => by cases e <;> rfl)
    have s₂ : c'.snd₃.comp (diag c' i j) = g.comp ((c'.on Three).part Three.snd) :=
      Map.ext rfl (funext fun e => by cases e <;> rfl)
    rw [Value.res_res, s₁, ← g₂, Value.res_res, s₂, ← Value.res_res, key, Value.res_res]

/-- If all corners have the same path, then this is the value at this path. -/
theorem const (hD : D.Good) (hW : D.Over h W) (hp : D.Path ρ b p) :
    IsSpread D h W ρ b (fun _ => p) (W.res (gen h ρ hp)) where
  right := hW.right hD hp
  link i j := by
    obtain ⟨V, H⟩ := IsBridgeOver.exists hD hW hp
    refine ⟨_, ⟨hp, _, .refl hp.regular.2 hp, V, H, rfl⟩, ?_⟩
    have := H.base _ (gen_sub h hp) rfl
    have s₁ : c'.pr.comp (diag c' i j) = pair c' i j :=
      Map.ext rfl (funext fun e => by cases e <;> rfl)
    refine Eq.trans ?_ (congrArg (Value.res · (diag c' i j)) this).symm
    rw [Value.res_res (W.res (gen h ρ hp)), s₁]

end IsSpread

/-! ## Another base stage -/

section Base

variable {σ : Map c' c} {ρ : Map c'' c'} {b p q : Tm S} {h : c.world.Has D.pt D.ty}
  {W : Value (c.path h)}

/-- The same term, seen from a later stage. -/
def res (D : Spread c) (σ : Map c' c) : Spread c' :=
  ⟨D.ty.subst σ.sub, D.pt.subst σ.sub, D.mot.subst (lift σ.sub), D.tm.subst (lift σ.sub),
    fun c'' ρ => D.fam c'' (σ.comp ρ)⟩

theorem res_term (b : Tm S) : (D.res σ).term ρ b = D.term (σ.comp ρ) b := by
  change (D.tm.subst (lift σ.sub)).subst (cons b ρ.sub) = _
  rw [Exp.subst_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | i)
  · rfl
  · exact wk_subst_cons _ _ _

theorem res_path : (D.res σ).Path ρ b p ↔ D.Path (σ.comp ρ) b p := by
  rw [Path, Path, Map.subst_comp, Map.subst_comp]; rfl

/-- A map to the path variable, from the earlier stage. -/
theorem over_sub {m : Map c'' (c'.path (h.sub σ.map))} (e : m.sub = cons p (cons b ρ.sub))
    (f : m.fn = ρ.fn) : ((Stage.over h σ).comp m).sub = cons p (cons b (σ.comp ρ).sub) ∧
      ((Stage.over h σ).comp m).fn = (σ.comp ρ).fn := by
  refine ⟨funext fun i => ?_, congrArg (σ.fn ∘ ·) f⟩
  change ((Stage.over h σ).sub i).subst m.sub = _
  rw [Stage.over_sub, e]
  rcases i with _ | _ | i
  · rfl
  · rfl
  · change ((σ.sub i).wk.wk).subst _ = _
    rw [wk_subst_cons, wk_subst_cons]; rfl

theorem IsBridge.base {e : Value c''.sq} (H : IsBridge D h W (σ.comp ρ) b p q e) :
    IsBridge (D.res σ) (h.sub σ.map) (W.res (Stage.over h σ)) ρ b p q e := by
  obtain ⟨hp, t, ht, V, H, rfl⟩ := H
  have key : ∀ {A : Ty S} (_ : Exp.id (D.ty.subst (σ.comp ρ).sub) (D.pt.subst (σ.comp ρ).sub) b = A)
      (h₁ : c''.world.Has p A), ∃ V' : Value (c''.path h₁).sq,
        IsBridgeOver (D.res σ) (h.sub σ.map) (W.res (Stage.over h σ)) ρ b h₁ V' ∧
          ∀ (t' : Tm S) (h₂ : c''.world.Has t' (.id A p q)),
            t' = t → V'.res (c''.at h₁ h₂).sq = V.res (c''.at hp ht).sq := by
    rintro _ rfl h₁
    refine ⟨V, ⟨?_, fun m e f => ?_, fun m e f => ?_, fun m e f => ?_⟩, ?_⟩
    · rw [res_term, ← Map.assoc]
      change (D.fam _ (σ.comp ((ρ.comp (c''.back h₁)).comp (c''.path h₁).pr)) _ _).Rt _ _ _ _
      rw [← Map.assoc, ← Map.assoc]
      exact H.right
    · obtain ⟨e', f'⟩ := over_sub (h := h) e f
      rw [← Map.assoc] at e' f'
      exact (H.start _ e' f').trans (Value.res_res _ _ _).symm
    · obtain ⟨e', f'⟩ := over_sub (h := h) e f
      rw [← Map.assoc] at e' f'
      exact (H.end _ e' f').trans (Value.res_res _ _ _).symm
    · obtain ⟨e', f'⟩ := over_sub (h := h) e f
      exact (H.base _ e' f').trans (congrArg (Value.res · c''.pr) (Value.res_res _ _ _).symm)
    · rintro _ h₂ rfl; rfl
  obtain ⟨V', H', k⟩ := key (A := .id _ _ _) (by rw [Map.subst_comp, Map.subst_comp]; rfl)
    (res_path.2 hp)
  have ht' : (D.res σ).Conn ρ b p q t := by
    rw [Conn, Map.subst_comp, Map.subst_comp] at ht; exact ht
  exact ⟨_, _, ht', V', H', k _ ht' rfl⟩

theorem IsSpread.base {P : c''.corners → Tm S} {y : Value c''}
    (H : IsSpread D h W (σ.comp ρ) b P y) :
    IsSpread (D.res σ) (h.sub σ.map) (W.res (Stage.over h σ)) ρ b P y where
  right := by rw [res_term]; exact H.right
  link i j := (H.link i j).imp fun _ h => ⟨h.1.base, h.2⟩

end Base

end Spread

end ComputationalPaths.DependentPath
