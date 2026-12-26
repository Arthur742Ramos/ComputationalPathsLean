/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Systems
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseCorners

/-!
# Data in all later worlds

A value has to commute strictly with maps of worlds.  If it depends on a choice, for example of a
path from a numeral to a number, then a datum in one world is not enough: the choice made in a later
world need not be the restricted one.  So here a point gets one datum in every later world, with
compatible arrows from the restricted data (`Systems.lean`).  Restriction only composes maps of
worlds, so it is strict, whatever the data are.

* `WorldSys J`: a world for each object of `J`.  `Fibres.over` is the system of the data of points
  in these worlds.
* `Later a`: the later worlds of a point `a`.
* `Ends`: two ends of a path in each of these worlds, with a point over the path.  Data at one end
  give data at the other (`Ends.move`).
* `Fibres.sections F`: the data of `a` in all later worlds, with restriction and lifts, are again a
  `Fibres`.
-/

namespace ComputationalPaths.DependentPath

open TypedPath hiding Hom
open Judgement World CategoryTheory
open DependentPath (cons inst inst₂)

universe u v w u₁ v₁ u₂ v₂

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G} {T : Ty S}
  {Δ Δ' Δ'' : World S R}

/-! ## Systems of worlds -/

/-- A world for each object of `J`, with maps in the other direction. -/
structure WorldSys (S : Families.{u} G) (R : Relations G) (J : Type u₁) [Category.{v₁} J] where
  /-- The worlds. -/
  world : J → World S R
  /-- The maps. -/
  map : ∀ {i j : J}, (i ⟶ j) → World.Hom (world j) (world i)
  /-- Identities. -/
  map_id : ∀ i, map (𝟙 i) = .id _
  /-- Composites. -/
  map_comp : ∀ {i j k : J} (f : i ⟶ j) (g : j ⟶ k), map (f ≫ g) = (map f).comp (map g)

variable {J : Type u₁} [Category.{v₁} J] {J' : Type u₂} [Category.{v₂} J'] (W : WorldSys S R J)

/-- Points in these worlds, compatible with the maps. -/
def WorldSys.Compat (y : ∀ j, PointOf (W.world j) T) : Prop :=
  ∀ {i j : J} (f : i ⟶ j), (y j).1 = (y i).1.subst (W.map f).sub

/-- Reindexing. -/
def WorldSys.comap (K : J' ⥤ J) : WorldSys S R J' where
  world j := W.world (K.obj j)
  map f := W.map (K.map f)
  map_id j := by rw [K.map_id, W.map_id]
  map_comp f g := by rw [K.map_comp, W.map_comp]

namespace Fibres

variable (F : Fibres.{u, v, w} S R T)

theorem res_congr {θ θ' : World.Hom Δ' Δ} {a : PointOf Δ T} {b : PointOf Δ' T} (h : θ = θ')
    (e : b.1 = a.1.subst θ.sub) (e' : b.1 = a.1.subst θ'.sub) :
    F.res θ a b e = F.res θ' a b e' := by
  subst h; rfl

theorem res_id' {θ : World.Hom Δ Δ} {a : PointOf Δ T} (h : θ = .id Δ)
    (e : a.1 = a.1.subst θ.sub) : F.res θ a a e = 𝟭 _ := by
  subst h; exact F.res_id a e

theorem res_res' {θ : World.Hom Δ' Δ} {ρ : World.Hom Δ'' Δ'} {τ : World.Hom Δ'' Δ}
    (h : θ.comp ρ = τ) {a : PointOf Δ T} {b : PointOf Δ' T} {c : PointOf Δ'' T}
    (e : b.1 = a.1.subst θ.sub) (e' : c.1 = b.1.subst ρ.sub) (e'' : c.1 = a.1.subst τ.sub) :
    F.res τ a c e'' = F.res θ a b e ⋙ F.res ρ b c e' := by
  subst h; exact (F.res_res θ ρ a b c e e' e'').symm

variable {W}

/-- The data of compatible points. -/
def over {y : ∀ j, PointOf (W.world j) T} (hy : W.Compat y) : Sys.{v, w} J where
  Fib j := F.Fib (y j)
  iso m := F.iso m
  step f := F.res (W.map f) _ _ (hy f)
  step_id j := F.res_id' (W.map_id j) _
  step_comp h := F.res_res' (by rw [← W.map_comp, h]) _ _ _

end Fibres

/-! ## Two ends of a path -/

theorem World.Hom.over_comp {A A' A'' : Ty S} {a a' a'' : Tm S} (h : Δ.Has a A)
    (θ : World.Hom Δ' Δ) (h' : Δ'.Has a' A') (eA : A' = A.subst θ.sub) (ea : a' = a.subst θ.sub)
    (ρ : World.Hom Δ'' Δ') (h'' : Δ''.Has a'' A'') (eA' : A'' = A'.subst ρ.sub)
    (ea' : a'' = a'.subst ρ.sub) (eA'' : A'' = A.subst (θ.comp ρ).sub)
    (ea'' : a'' = a.subst (θ.comp ρ).sub) :
    (World.Hom.over h θ h' eA ea).comp (World.Hom.over h' ρ h'' eA' ea') =
      World.Hom.over h (θ.comp ρ) h'' eA'' ea'' := by
  refine World.Hom.ext (funext fun i => ?_)
  change ((World.Hom.over h θ h' eA ea).sub i).subst (World.Hom.over h' ρ h'' eA' ea').sub = _
  rw [World.Hom.over_sub, World.Hom.over_sub, World.Hom.over_sub]
  rcases i with _ | _ | i
  · rfl
  · rfl
  · change (θ.sub i).wk.wk.subst (lift (lift ρ.sub)) = ((θ.sub i).subst ρ.sub).wk.wk
    rw [wk_subst_lift, wk_subst_lift]

theorem World.Hom.over_id {A : Ty S} {a : Tm S} (h : Δ.Has a A) {θ : World.Hom Δ Δ}
    (e : θ = .id Δ) (eA : A = A.subst θ.sub) (ea : a = a.subst θ.sub) :
    World.Hom.over h θ h eA ea = .id _ := by
  subst e
  refine World.Hom.ext (funext fun i => ?_)
  rw [World.Hom.over_sub]
  rcases i with _ | _ | i <;> rfl

/-- Two paths `p : a = b` and `p' : a = b'` in each world, and a term `u` over the paths from
`a`. -/
@[ext] structure Ends (W : WorldSys S R J) (T : Ty S) where
  /-- The type. -/
  A : J → Ty S
  /-- The start. -/
  a : J → Tm S
  /-- An end. -/
  b : J → Tm S
  /-- The path to it. -/
  p : J → Tm S
  /-- Another end. -/
  b' : J → Tm S
  /-- The path to it. -/
  p' : J → Tm S
  /-- The term over a path. -/
  u : J → Tm S
  /-- The start is typed. -/
  h : ∀ j, (W.world j).Has (a j) (A j)
  /-- The first path is typed. -/
  hp : ∀ j, (W.world j).Has (p j) (.id (A j) (a j) (b j))
  /-- The second path is typed. -/
  hp' : ∀ j, (W.world j).Has (p' j) (.id (A j) (a j) (b' j))
  /-- The term is typed. -/
  hu : ∀ j, ((W.world j).path (h j)).Has (u j) T
  /-- Compatibility. -/
  A_res : ∀ {i j : J} (f : i ⟶ j), A j = (A i).subst (W.map f).sub
  /-- Compatibility. -/
  a_res : ∀ {i j : J} (f : i ⟶ j), a j = (a i).subst (W.map f).sub
  /-- Compatibility. -/
  b_res : ∀ {i j : J} (f : i ⟶ j), b j = (b i).subst (W.map f).sub
  /-- Compatibility. -/
  p_res : ∀ {i j : J} (f : i ⟶ j), p j = (p i).subst (W.map f).sub
  /-- Compatibility. -/
  b'_res : ∀ {i j : J} (f : i ⟶ j), b' j = (b' i).subst (W.map f).sub
  /-- Compatibility. -/
  p'_res : ∀ {i j : J} (f : i ⟶ j), p' j = (p' i).subst (W.map f).sub
  /-- Compatibility. -/
  u_res : ∀ {i j : J} (f : i ⟶ j), u j = (u i).subst (lift (lift (W.map f).sub))

namespace Ends

variable {W} (E : Ends W T) (F : Fibres.{u, v, w} S R T)

/-- Reindexing. -/
def comap (K : J' ⥤ J) : Ends (W.comap K) T where
  A j := E.A (K.obj j)
  a j := E.a (K.obj j)
  b j := E.b (K.obj j)
  p j := E.p (K.obj j)
  b' j := E.b' (K.obj j)
  p' j := E.p' (K.obj j)
  u j := E.u (K.obj j)
  h j := E.h (K.obj j)
  hp j := E.hp (K.obj j)
  hp' j := E.hp' (K.obj j)
  hu j := E.hu (K.obj j)
  A_res f := E.A_res (K.map f)
  a_res f := E.a_res (K.map f)
  b_res f := E.b_res (K.map f)
  p_res f := E.p_res (K.map f)
  b'_res f := E.b'_res (K.map f)
  p'_res f := E.p'_res (K.map f)
  u_res f := E.u_res (K.map f)

/-- The map between the worlds with one more path. -/
def pathMap {i j : J} (f : i ⟶ j) :
    World.Hom ((W.world j).path (E.h j)) ((W.world i).path (E.h i)) :=
  .over (E.h i) (W.map f) (E.h j) (E.A_res f) (E.a_res f)

/-- The data of the term over the paths. -/
def mid : Sys.{v, w} J where
  Fib j := F.Fib ⟨E.u j, E.hu j⟩
  cat j := F.cat _
  iso m := F.iso m
  step f := F.res (E.pathMap f) _ _ (by rw [pathMap, World.Hom.over_sub]; exact E.u_res f)
  step_id j := F.res_id' (World.Hom.over_id _ (W.map_id j) _ _) _
  step_comp {i j k f g l} h := F.res_res' (by
    subst h
    refine (World.Hom.over_comp _ _ _ _ _ _ _ _ _ ?_ ?_).trans ?_
    · rw [← W.map_comp]; exact E.A_res _
    · rw [← W.map_comp]; exact E.a_res _
    · unfold pathMap; congr 1; exact (W.map_comp f g).symm) _ _ _

variable {y : ∀ j, PointOf (W.world j) T} (hy : W.Compat y)

/-- Restriction to the first end. -/
def toFst (ey : ∀ j, (y j).1 = (E.u j).subst (World.Hom.at (E.h j) (E.hp j)).sub) :
    (E.mid F).Mor (F.over hy) where
  app j := F.res (.at (E.h j) (E.hp j)) _ _ (ey j)
  nat {i j} f := by
    have e : (E.pathMap f).comp (.at (E.h j) (E.hp j)) = (World.Hom.at (E.h i) (E.hp i)).comp
        (W.map f) := World.Hom.over_at_eq _ _ _ _ _ _ _ (E.b_res f) (E.p_res f)
    have e' : (y j).1 = (E.u i).subst ((E.pathMap f).comp (.at (E.h j) (E.hp j))).sub := by
      rw [e, World.Hom.subst_comp, ← ey i]; exact hy f
    exact (F.res_res' rfl _ _ e').symm.trans (F.res_res' e.symm _ _ _)

/-- The two ends exchanged. -/
def swap : Ends W T :=
  { E with b := E.b', p := E.p', b' := E.b, p' := E.p, hp := E.hp', hp' := E.hp, b_res := E.b'_res,
           p_res := E.p'_res, b'_res := E.b_res, p'_res := E.p_res }

section Move

variable {z : ∀ j, PointOf (W.world j) T} (hz : W.Compat z)
  (ey : ∀ j, (y j).1 = (E.u j).subst (World.Hom.at (E.h j) (E.hp j)).sub)
  (ez : ∀ j, (z j).1 = (E.u j).subst (World.Hom.at (E.h j) (E.hp' j)).sub)

omit hz ez in
theorem toFst_isEquivalence (j : J) : ((E.toFst F hy ey).app j).IsEquivalence :=
  F.equiv (E.h j) (E.hp j) _ _ (ey j)

/-- **Data at one end give data at the other.** -/
noncomputable def move (s : Sys.Sec (F.over hy)) : Sys.Sec (F.over hz) :=
  haveI := E.toFst_isEquivalence F hy ey
  (Sys.Sec.push (E.swap.toFst F hz ez)).obj (@Sys.Sec.lift _ _ _ _ (E.toFst F hy ey) this s)

theorem move_comap (K : J' ⥤ J) (s : Sys.Sec (F.over hy)) :
    (Sys.Sec.comap K).obj (E.move F hy hz ey ez s) =
      (E.comap K).move F (W := W.comap K) (y := fun j => y (K.obj j)) (z := fun j => z (K.obj j))
        (fun f => hy (K.map f)) (fun f => hz (K.map f)) (fun j => ey (K.obj j))
        (fun j => ez (K.obj j)) ((Sys.Sec.comap K).obj s) := rfl

/-- If the two ends are the same, then there is an arrow from the moved data to the data. -/
noncomputable def moveArr (hb : E.b' = E.b) (hp : E.p' = E.p) (hyz : z = y)
    (s : Sys.Sec (F.over hy)) (s' : Sys.Sec (F.over hz)) (hs : HEq s' s) :
    E.move F hy hz ey ez s ⟶ s' := by
  obtain ⟨A, a, b, p, b', p', u, h, h₈, h₉, hu, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := E
  dsimp only at hb hp
  subst hb hp hyz
  obtain rfl := eq_of_heq hs
  exact @Sys.Sec.liftTo _ _ _ _ (toFst _ F hy ey) (toFst_isEquivalence _ F hy ey) s'

theorem moveArr_comap (K : J' ⥤ J) (hb : E.b' = E.b) (hp : E.p' = E.p) (hyz : z = y)
    (s : Sys.Sec (F.over hy)) (s' : Sys.Sec (F.over hz)) (hs : HEq s' s)
    (hs' : HEq ((Sys.Sec.comap K).obj s') ((Sys.Sec.comap K).obj s)) :
    (Sys.Sec.comap K).map (E.moveArr F hy hz ey ez hb hp hyz s s' hs) =
      (E.comap K).moveArr F (W := W.comap K) (y := fun j => y (K.obj j)) (z := fun j => z (K.obj j))
        (fun f => hy (K.map f)) (fun f => hz (K.map f)) (fun j => ey (K.obj j))
        (fun j => ez (K.obj j)) (funext fun _ => congrFun hb _) (funext fun _ => congrFun hp _)
        (funext fun _ => congrFun hyz _) ((Sys.Sec.comap K).obj s) ((Sys.Sec.comap K).obj s')
        hs' := by
  obtain ⟨A, a, b, p, b', p', u, h, h₈, h₉, hu, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := E
  dsimp only at hb hp
  subst hb hp hyz
  obtain rfl := eq_of_heq hs
  rfl

end Move

section Congr

variable {F} {E E' : Ends W T} {y' z : ∀ j, PointOf (W.world j) T} {hy : W.Compat y}
  {hy' : W.Compat y'} {hz : W.Compat z}
  {ey : ∀ j, (y j).1 = (E.u j).subst (World.Hom.at (E.h j) (E.hp j)).sub}
  {ez : ∀ j, (z j).1 = (E.u j).subst (World.Hom.at (E.h j) (E.hp' j)).sub}
  {ey' : ∀ j, (y' j).1 = (E'.u j).subst (World.Hom.at (E'.h j) (E'.hp j)).sub}
  {ez' : ∀ j, (z j).1 = (E'.u j).subst (World.Hom.at (E'.h j) (E'.hp' j)).sub}
  {s : Sys.Sec (F.over hy)} {s' : Sys.Sec (F.over hy')}

theorem move_congr (h : E = E') (h' : y = y') (hs : HEq s s') :
    E.move F hy hz ey ez s = E'.move F hy' hz ey' ez' s' := by
  subst h h'; rw [eq_of_heq hs]

theorem moveArr_congr (h : E = E') (h' : y = y') (hs : HEq s s') {t : Sys.Sec (F.over hz)}
    {hb hp hyz hb' hp' hyz'} (hs₁ : HEq t s) (hs₂ : HEq t s') :
    HEq (E.moveArr F hy hz ey ez hb hp hyz s t hs₁)
      (E'.moveArr F hy' hz ey' ez' hb' hp' hyz' s' t hs₂) := by
  subst h h'; obtain rfl := eq_of_heq hs; rfl

end Congr

end Ends

/-! ## Later worlds -/

/-- A world over `Δ`, with the restriction of the point `a`. -/
structure Later (a : PointOf Δ T) where
  /-- The world. -/
  world : World S R
  /-- The map to `Δ`. -/
  map : World.Hom world Δ
  /-- The restricted point. -/
  pt : PointOf world T
  /-- It is the restriction. -/
  eq : pt.1 = a.1.subst map.sub

namespace Later

variable {a : PointOf Δ T} {b : PointOf Δ' T} {c : PointOf Δ'' T}

/-- A map from a later world to an earlier one. -/
@[ext] structure Map (x y : Later a) where
  /-- The map. -/
  map : World.Hom y.world x.world
  /-- It is a map over `Δ`. -/
  eq : x.map.comp map = y.map

instance : Category (Later a) where
  Hom := Map
  id x := ⟨.id _, World.Hom.comp_id _⟩
  comp f g := ⟨f.map.comp g.map, by rw [← World.Hom.assoc, f.eq, g.eq]⟩
  id_comp _ := Map.ext (World.Hom.id_comp _)
  comp_id _ := Map.ext (World.Hom.comp_id _)
  assoc _ _ _ := Map.ext (World.Hom.assoc _ _ _)

/-- The worlds. -/
def sys (a : PointOf Δ T) : WorldSys S R (Later a) where
  world := world
  map f := Map.map f
  map_id _ := rfl
  map_comp _ _ := rfl

theorem compat (a : PointOf Δ T) : (sys a).Compat (pt (a := a)) := fun {x y} f =>
  y.eq.trans ((congrArg (fun θ => a.1.subst θ.sub) (Map.eq f).symm).trans
    ((World.Hom.subst_comp _ _ _).trans (congrArg (Exp.subst · (Map.map f).sub) x.eq.symm)))

/-- The world `Δ` itself. -/
def first (a : PointOf Δ T) : Later a := ⟨Δ, .id Δ, a, (Exp.subst_var _).symm⟩

/-- Every later world has a map to the first one. -/
def toFirst (x : Later a) : first a ⟶ x := show Map _ _ from ⟨x.map, World.Hom.id_comp _⟩

theorem toFirst_comp {x y : Later a} (f : x ⟶ y) : toFirst x ≫ f = toFirst y :=
  Map.ext (Map.eq f)

/-- A way to see each world over `Δ'`, where the point is `b`, as a world over `Δ`, where it is `a`:
composition with a map of worlds. -/
structure Shift (a : PointOf Δ T) (b : PointOf Δ' T) where
  /-- The new map. -/
  map : ∀ {Γ : World S R}, World.Hom Γ Δ' → World.Hom Γ Δ
  /-- It is natural. -/
  comp : ∀ {Γ Γ' : World S R} (θ : World.Hom Γ Δ') (ρ : World.Hom Γ' Γ),
    map (θ.comp ρ) = (map θ).comp ρ
  /-- The points are the same. -/
  pt : ∀ {Γ : World S R} (θ : World.Hom Γ Δ'), b.1.subst θ.sub = a.1.subst (map θ).sub

namespace Shift

theorem ext' {r r' : Shift a b} (h : ∀ {Γ : World S R} (θ : World.Hom Γ Δ'), r.map θ = r'.map θ) :
    r = r' := by
  obtain ⟨m, c, p⟩ := r
  obtain ⟨m', c', p'⟩ := r'
  have : @m = @m' := by funext Γ θ; exact h θ
  subst this; rfl

/-- Composition with a map of worlds. -/
def of (θ : World.Hom Δ' Δ) (e : b.1 = a.1.subst θ.sub) : Shift a b :=
  ⟨θ.comp, fun _ _ => (World.Hom.assoc _ _ _).symm, fun ρ => by rw [e, ← World.Hom.subst_comp]⟩

/-- A world over `Δ'`, as a world over `Δ`. -/
def functor (r : Shift a b) : Later b ⥤ Later a where
  obj x := ⟨x.world, r.map x.map, x.pt, x.eq.trans (r.pt _)⟩
  map {x y} f := ⟨Map.map (x := x) (y := y) f, (r.comp _ _).symm.trans (congrArg _ (Map.eq f))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end Shift

theorem ext' {x y : Later a} (h : x.world = y.world) (h' : HEq x.map y.map) : x = y := by
  obtain ⟨W, m, p, e⟩ := x
  obtain ⟨W', m', p', e'⟩ := y
  dsimp only at h h'
  subst h
  obtain rfl := eq_of_heq h'
  obtain rfl : p = p' := Subtype.ext (e.trans e'.symm)
  rfl

theorem functor_ext {K K' : J ⥤ Later a} (h : ∀ j, (K.obj j).world = (K'.obj j).world)
    (h' : ∀ j, HEq (K.obj j).map (K'.obj j).map)
    (h'' : ∀ {i j : J} (f : i ⟶ j), HEq (Map.map (K.map f)) (Map.map (K'.map f))) : K = K' := by
  refine CategoryTheory.Functor.hext (fun j => ext' (h j) (h' j)) fun i j f => ?_
  have e₁ := ext' (h i) (h' i)
  have e₂ := ext' (h j) (h' j)
  have e₃ := h'' f
  generalize K.map f = m at e₃
  generalize K'.map f = m' at e₃
  revert m m'
  rw [e₁, e₂]
  intro m m' e
  exact heq_of_eq (Map.ext (eq_of_heq e))

end Later

namespace Fibres

open Later (Shift)

variable (F : Fibres.{u, v, w} S R T) {a : PointOf Δ T} {b : PointOf Δ' T} {c : PointOf Δ'' T}

/-- The data of a point in all later worlds. -/
def data (a : PointOf Δ T) : Sys.{v, w} (Later a) :=
  F.over (W := Later.sys a) (y := Later.pt) (Later.compat a)

/-- Restriction of data in all later worlds. -/
def shift (r : Shift a b) : Sys.Sec (F.data a) ⥤ Sys.Sec (F.data b) := Sys.Sec.comap r.functor

theorem ev_isEquivalence (a : PointOf Δ T) :
    (Sys.Sec.ev (P := F.data a) (Later.first a)).IsEquivalence :=
  Sys.Sec.ev_isEquivalence Later.toFirst Later.toFirst_comp rfl

/-- **Restriction is an equivalence of groupoids if restriction of data is.** -/
theorem shift_isEquivalence (θ : World.Hom Δ' Δ) (e : b.1 = a.1.subst θ.sub)
    (h : (F.res θ a b e).IsEquivalence) : (F.shift (.of θ e)).IsEquivalence := by
  let r : Shift a b := .of θ e
  let f := Later.toFirst (r.functor.obj (Later.first b))
  have hr : ((F.data a).step f).IsEquivalence := by
    have : ∀ (θ' : World.Hom Δ' Δ) (e' : b.1 = a.1.subst θ'.sub), θ' = θ →
        (F.res θ' a b e').IsEquivalence := by rintro _ _ rfl; exact h
    exact this _ _ (World.Hom.comp_id θ)
  let i : Sys.Sec.ev (P := F.data a) (Later.first a) ⋙ (F.data a).step f ≅
      F.shift r ⋙ Sys.Sec.ev (P := F.data b) (Later.first b) :=
    NatIso.ofComponents (fun s => @asIso _ _ _ _ (s.map f) (F.iso _)) fun m => (m.nat _).symm
  have h₁ := F.ev_isEquivalence a
  have h₂ := F.ev_isEquivalence b
  have h₃ := Functor.isEquivalence_trans (Sys.Sec.ev (P := F.data a) (Later.first a))
    ((F.data a).step f)
  have : (F.shift r ⋙ Sys.Sec.ev (P := F.data b) (Later.first b)).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ i h₃
  exact Functor.isEquivalence_of_comp_right (F.shift r) (Sys.Sec.ev (P := F.data b) (Later.first b))

theorem shift_id (a : PointOf Δ T) (r : Shift a a)
    (h : ∀ {Γ : World S R} (θ : World.Hom Γ Δ), r.map θ = θ) : F.shift r = 𝟭 _ := by
  obtain rfl : r = ⟨id, fun _ _ => rfl, fun _ => rfl⟩ := Shift.ext' h
  rfl

theorem shift_shift (r : Shift a b) (r' : Shift b c) (r'' : Shift a c)
    (h : ∀ {Γ : World S R} (θ : World.Hom Γ Δ''), r''.map θ = r.map (r'.map θ)) :
    F.shift r ⋙ F.shift r' = F.shift r'' := by
  obtain rfl : r'' = ⟨fun θ => r.map (r'.map θ), fun _ _ => by rw [r'.comp, r.comp],
    fun θ => (r'.pt θ).trans (r.pt _)⟩ := Shift.ext' h
  rfl

/-! ## Lifts along a path -/

section Lift

variable {A : Ty S} {a₀ b₀ p : Tm S} (h : Δ.Has a₀ A) (hp : Δ.Has p (.id A a₀ b₀))
  (x : PointOf (Δ.path h) T) (y : PointOf Δ T) (e : y.1 = x.1.subst (World.Hom.at h hp).sub)

/-- A world over `Δ.path h` as a world over `Δ`. -/
def below : Later x ⥤ Later y where
  obj w := ⟨w.world, (World.Hom.back h).comp w.map, F.pt ((World.Hom.back h).comp w.map) y, rfl⟩
  map {w w'} f := ⟨Later.Map.map (x := w) (y := w') f, by
    have := Later.Map.eq (x := w) (y := w') f
    rw [World.Hom.assoc, this]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

include F in
/-- In each world over `Δ.path h`: the path `p`, and the path that belongs to this world. -/
def ends : Ends (Later.sys x) T where
  A w := A.subst ((World.Hom.back h).comp w.map).sub
  a w := a₀.subst ((World.Hom.back h).comp w.map).sub
  b w := b₀.subst ((World.Hom.back h).comp w.map).sub
  p w := p.subst ((World.Hom.back h).comp w.map).sub
  b' w := w.map.sub 1
  p' w := w.map.sub 0
  u w := x.1.subst (square h w.map).sub
  h w := start_ok h w.map
  hp w := hp.sub _
  hp' w := along_ok h w.map
  hu w := by have := x.2.sub (square h w.map); rwa [F.closed] at this
  A_res {w w'} f := res_eq f _
  a_res {w w'} f := res_eq f _
  b_res {w w'} f := res_eq f _
  p_res {w w'} f := res_eq f _
  b'_res {w w'} f := (congrArg (fun θ => θ.sub 1) (Later.Map.eq (x := w) (y := w') f)).symm
  p'_res {w w'} f := (congrArg (fun θ => θ.sub 0) (Later.Map.eq (x := w) (y := w') f)).symm
  u_res {w w'} f := by
    rw [World.Hom.over_sub, World.Hom.over_sub, Exp.subst_subst]
    refine Exp.subst_congr _ fun i => ?_
    rcases i with _ | _ | i
    · rfl
    · rfl
    · change ((Exp.var (i + 2) : Tm S).subst w'.map.sub).wk.wk =
        (((Exp.var (i + 2) : Tm S).subst w.map.sub).wk.wk).subst _
      rw [wk_subst_lift, wk_subst_lift]
      exact congrArg (fun θ => (θ.sub (i + 2)).wk.wk) (Later.Map.eq (x := w) (y := w') f).symm
where
  res_eq {k : Kind} {w w' : Later x} (f : w ⟶ w') (t : Exp S k) :
      t.subst ((World.Hom.back h).comp w'.map).sub =
        (t.subst ((World.Hom.back h).comp w.map).sub).subst (Later.Map.map (x := w) (y := w') f).sub
      := by
    rw [← World.Hom.subst_comp, World.Hom.assoc, Later.Map.eq (x := w) (y := w') f]

variable {h hp x y}

omit e in
theorem below_eq (e : y.1 = x.1.subst (World.Hom.at h hp).sub) (w : Later x) :
    (F.pt ((World.Hom.back h).comp w.map) y).1 =
      ((F.ends h hp x).u w).subst (World.Hom.at ((F.ends h hp x).h w)
          ((F.ends h hp x).hp w)).sub := by
  refine (congrArg (Exp.subst · _) e).trans ((World.Hom.subst_comp x.1 _ _).symm.trans
    (Eq.trans ?_ (World.Hom.subst_comp x.1 (square h w.map) _)))
  have := World.Hom.over_at_eq h ((World.Hom.back h).comp w.map) (start_ok h w.map) rfl rfl hp
    (hp.sub _) rfl rfl
  exact congrArg (Exp.subst x.1) (congrArg World.Hom.sub this.symm)

theorem along_eq (w : Later x) : w.pt.1 =
    ((F.ends h hp x).u w).subst (World.Hom.at ((F.ends h hp x).h w)
        ((F.ends h hp x).hp' w)).sub := by
  refine w.eq.trans (Eq.trans ?_ (World.Hom.subst_comp x.1 (square h w.map) _))
  exact congrArg (fun θ => x.1.subst θ.sub) (square_at h w.map).symm

variable (h hp x y)

/-- **The lift of data along a path.** -/
noncomputable def liftSec (d : Sys.Sec (F.data y)) : Sys.Sec (F.data x) :=
  (F.ends h hp x).move F (fun f => (Later.compat y) ((F.below h x y).map f)) (Later.compat x)
    (F.below_eq e) F.along_eq ((Sys.Sec.comap (F.below h x y)).obj d)

section Res

variable (θ : World.Hom Δ' Δ) (x' : PointOf (Δ'.path (h.sub θ)) T) (y' : PointOf Δ' T)
  (ex : x'.1 = x.1.subst (World.Hom.over h θ (h.sub θ) rfl rfl).sub) (ey : y'.1 = y.1.subst θ.sub)
  (e' : y'.1 = x'.1.subst (World.Hom.at (h.sub θ) (hp.sub' θ)).sub)

theorem ends_res : (F.ends h hp x).comap (Shift.of (.over h θ (h.sub θ) rfl rfl) ex).functor =
    F.ends (h.sub θ) (hp.sub' θ) x' := by
  have key : ∀ {k : Kind} (w : Later x') (t : Exp S k), t.subst ((World.Hom.back h).comp
      ((World.Hom.over h θ (h.sub θ) rfl rfl).comp w.map)).sub =
        (t.subst θ.sub).subst ((World.Hom.back (h.sub θ)).comp w.map).sub := fun w t => by
    rw [← World.Hom.subst_comp, ← World.Hom.assoc, ← World.Hom.assoc]; rfl
  refine Ends.ext ?_ ?_ ?_ ?_ rfl rfl ?_
  · exact funext fun w => key w A
  · exact funext fun w => key w a₀
  · exact funext fun w => key w b₀
  · exact funext fun w => key w p
  · refine funext fun w => ?_
    change x.1.subst (square h _).sub = x'.1.subst (square (h.sub θ) w.map).sub
    rw [ex, World.Hom.over_sub, World.Hom.over_sub, World.Hom.over_sub, Exp.subst_subst]
    refine Exp.subst_congr _ fun i => ?_
    rcases i with _ | _ | i
    · rfl
    · rfl
    · refine Eq.trans ?_ ((wk_subst_lift _ _).trans (congrArg Exp.wk (wk_subst_lift _ _))).symm
      exact congrArg (fun t => t.wk.wk) (Exp.subst_subst (θ.sub i) _ w.map.sub)

theorem back_over_comp {Γ : World S R} (ψ : World.Hom Γ (Δ'.path (h.sub θ))) :
    (World.Hom.back h).comp ((World.Hom.over h θ (h.sub θ) rfl rfl).comp ψ) =
      θ.comp ((World.Hom.back (h.sub θ)).comp ψ) :=
  World.Hom.ext (funext fun i => Exp.subst_subst (θ.sub i) _ ψ.sub)

theorem below_res : (Shift.of (.over h θ (h.sub θ) rfl rfl) ex).functor ⋙ F.below h x y =
    F.below (h.sub θ) x' y' ⋙ (Shift.of θ ey).functor :=
  Later.functor_ext (fun _ => rfl) (fun w => heq_of_eq (back_over_comp h θ w.map)) fun _ => HEq.rfl

theorem liftSec_res (d : Sys.Sec (F.data y)) :
    (F.shift (Shift.of (.over h θ (h.sub θ) rfl rfl) ex)).obj (F.liftSec h hp x y e d) =
      F.liftSec (h.sub θ) (hp.sub' θ) x' y' e' ((F.shift (.of θ ey)).obj d) := by
  let K := (Shift.of (.over h θ (h.sub θ) rfl rfl) ex).functor
  let L := F.below (h.sub θ) x' y'
  refine Ends.move_congr (W := Later.sys x') (F := F) (z := Later.pt) (hz := Later.compat x')
    (y := fun w => ((F.below h x y).obj (K.obj w)).pt) (y' := fun w => (L.obj w).pt)
    (E := (F.ends h hp x).comap K)
    (E' := F.ends (h.sub θ) (hp.sub' θ) x') (F.ends_res h hp x θ x' ex)
    (hy := fun f => Later.compat y ((F.below h x y).map (K.map f)))
    (hy' := fun f => Later.compat y' (L.map f))
    (ey := fun w => F.below_eq e (K.obj w)) (ez := fun w => F.along_eq (hp := hp) (K.obj w))
    (ey' := F.below_eq e') (ez' := F.along_eq)
    (s := (Sys.Sec.comap K).obj ((Sys.Sec.comap (F.below h x y)).obj d))
    (s' := (Sys.Sec.comap L).obj ((F.shift (.of θ ey)).obj d)) ?_ ?_
  · refine funext fun w => Subtype.ext ?_
    refine (congrArg (fun κ => y.1.subst κ.sub) (back_over_comp h θ w.map)).trans ?_
    exact (World.Hom.subst_comp _ _ _).trans (congrArg (Exp.subst · _) ey.symm)
  · exact Sys.Sec.comap_heq (F.below_res h x y θ x' y' ex ey) d

end Res

theorem at_below : (Shift.of (.at h hp) e).functor ⋙ F.below h x y = 𝟭 _ :=
  Later.functor_ext (fun _ => rfl) (fun _ => HEq.rfl) fun _ => HEq.rfl

/-- **The arrow from the end of the lift to the data.** -/
noncomputable def liftSecArr (d : Sys.Sec (F.data y)) :
    (F.shift (Shift.of (.at h hp) e)).obj (F.liftSec h hp x y e d) ⟶ d :=
  let K := (Shift.of (.at h hp) e).functor
  Ends.moveArr (W := Later.sys y) (F := F) (z := Later.pt) (hz := Later.compat y)
    (y := fun w => ((F.below h x y).obj (K.obj w)).pt) (E := (F.ends h hp x).comap K)
    (hy := fun f => Later.compat y ((F.below h x y).map (K.map f)))
    (ey := fun w => F.below_eq e (K.obj w)) (ez := fun w => F.along_eq (hp := hp) (K.obj w))
    rfl rfl (funext fun w => Subtype.ext w.eq)
    ((Sys.Sec.comap K).obj ((Sys.Sec.comap (F.below h x y)).obj d)) d
    (Sys.Sec.comap_heq (F.at_below h hp x y e) d).symm

theorem liftSecArr_res (θ : World.Hom Δ' Δ) (x' : PointOf (Δ'.path (h.sub θ)) T) (y' : PointOf Δ' T)
    (ex : x'.1 = x.1.subst (World.Hom.over h θ (h.sub θ) rfl rfl).sub)
    (ey : y'.1 = y.1.subst θ.sub) (e' : y'.1 = x'.1.subst (World.Hom.at (h.sub θ) (hp.sub' θ)).sub)
    (d : Sys.Sec (F.data y)) :
    HEq ((F.shift (.of θ ey)).map (F.liftSecArr h hp x y e d))
      (F.liftSecArr (h.sub θ) (hp.sub' θ) x' y' e' ((F.shift (.of θ ey)).obj d)) := by
  let Θ := (Shift.of θ ey).functor
  let K := (Shift.of (.at h hp) e).functor
  let K' := (Shift.of (.at (h.sub θ) (hp.sub' θ)) e').functor
  let B := F.below h x y
  let B' := F.below (h.sub θ) x' y'
  have h₁ : (Θ ⋙ K) ⋙ B = Θ := congrArg (Θ ⋙ ·) (F.at_below h hp x y e)
  have h₂ : (K' ⋙ B') ⋙ Θ = Θ := congrArg (· ⋙ Θ) (F.at_below (h.sub θ) (hp.sub' θ) x' y' e')
  have hE : ((F.ends h hp x).comap K).comap Θ = (F.ends (h.sub θ) (hp.sub' θ) x').comap K' := by
    refine Ends.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact funext fun w => World.Hom.subst_comp A θ w.map
    · exact funext fun w => World.Hom.subst_comp a₀ θ w.map
    · exact funext fun w => World.Hom.subst_comp b₀ θ w.map
    · exact funext fun w => World.Hom.subst_comp p θ w.map
    · exact funext fun w => World.Hom.subst_comp b₀ θ w.map
    · exact funext fun w => World.Hom.subst_comp p θ w.map
    · refine funext fun w => ?_
      change x.1.subst (square h _).sub = x'.1.subst (square (h.sub θ) _).sub
      rw [ex, World.Hom.over_sub, World.Hom.over_sub, World.Hom.over_sub, Exp.subst_subst]
      refine Exp.subst_congr _ fun i => ?_
      rcases i with _ | _ | i
      · rfl
      · rfl
      · exact ((wk_subst_lift (θ.sub i).wk (DependentPath.lift w.map.sub)).trans
          (congrArg Exp.wk (wk_subst_lift (θ.sub i) w.map.sub))).symm
  refine HEq.trans (heq_of_eq (Ends.moveArr_comap (W := Later.sys y) (F := F) (z := Later.pt)
    (hz := Later.compat y) (y := fun w => (B.obj (K.obj w)).pt) (E := (F.ends h hp x).comap K)
    (hy := fun f => Later.compat y (B.map (K.map f)))
    (ey := fun w => F.below_eq e (K.obj w)) (ez := fun w => F.along_eq (hp := hp) (K.obj w)) Θ
    rfl rfl (funext fun w => Subtype.ext w.eq)
    ((Sys.Sec.comap K).obj ((Sys.Sec.comap B).obj d)) d
    (Sys.Sec.comap_heq (F.at_below h hp x y e) d).symm (Sys.Sec.comap_heq h₁ d).symm)) ?_
  exact Ends.moveArr_congr (W := Later.sys y') (F := F) (z := Later.pt) (hz := Later.compat y')
    (y := fun w => (B.obj (K.obj (Θ.obj w))).pt) (y' := fun w => (B'.obj (K'.obj w)).pt)
    (E := ((F.ends h hp x).comap K).comap Θ) (E' := (F.ends (h.sub θ) (hp.sub' θ) x').comap K')
    (hy := fun f => Later.compat y (B.map (K.map (Θ.map f))))
    (hy' := fun f => Later.compat y' (B'.map (K'.map f)))
    (ey := fun w => F.below_eq e (K.obj (Θ.obj w)))
    (ez := fun w => F.along_eq (hp := hp) (K.obj (Θ.obj w)))
    (ey' := fun w => F.below_eq e' (K'.obj w))
    (ez' := fun w => F.along_eq (hp := hp.sub' θ) (K'.obj w))
    (s := (Sys.Sec.comap Θ).obj ((Sys.Sec.comap K).obj ((Sys.Sec.comap B).obj d)))
    (s' := (Sys.Sec.comap K').obj ((Sys.Sec.comap B').obj ((Sys.Sec.comap Θ).obj d)))
    (t := (Sys.Sec.comap Θ).obj d) (hb' := rfl) (hp' := rfl) hE
    (funext fun w => Subtype.ext ((Θ.obj w).eq.symm.trans w.eq))
    (Sys.Sec.comap_heq (h₁.trans h₂.symm) d) (Sys.Sec.comap_heq h₁ d).symm
    (Sys.Sec.comap_heq h₂ d).symm


end Lift

/-- **The data in all later worlds**, with restriction and lifts. -/
noncomputable def sections : Fibres.{u, max u v w, max u w} S R T where
  closed := F.closed
  Fib a := Sys.Sec (F.data a)
  iso _ := inferInstance
  res θ _ _ e := F.shift (.of θ e)
  res_id a _ := F.shift_id a _ fun _ => rfl
  res_res θ ρ _ _ _ _ _ _ := F.shift_shift _ _ _ fun ψ => World.Hom.assoc θ ρ ψ
  equiv h hp x y e := F.shift_isEquivalence _ e (F.equiv h hp x y e)
  lift := F.liftSec
  arr := F.liftSecArr
  lift_res h hp x y e θ x' y' ex ey e' d := F.liftSec_res h hp x y e θ x' y' ex ey e' d
  arr_res h hp x y e θ x' y' ex ey e' d := F.liftSecArr_res h hp x y e θ x' y' ex ey e' d

end Fibres

end ComputationalPaths.DependentPath
