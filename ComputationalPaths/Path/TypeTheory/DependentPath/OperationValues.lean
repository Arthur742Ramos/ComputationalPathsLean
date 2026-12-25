/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.TermValue

/-!
# The chosen values

The values of `refl`, `J`, `pair` and of the computation rules are chosen by their properties
(`TermValue.lean`).  Here are these properties, and the choices commute with restriction.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

section Refl

variable {T : Code c} {a : Tm S} {x : Value c} (hT : T.Good) (hx : T.Rt c (.id c) a x)
include hT hx

omit hx in
theorem reflVal_eq {A : Ty S} {h : c.world.Has a A} (hA : T.ty = A) {Y : Value (c.path h)}
    {κ : Value c.sq} (H : IsRefl h T x Y κ) : reflVal T a x = .path κ := by
  subst hA
  refine Value.the_eq ⟨h, Y, κ, H, rfl⟩ ?_
  rintro _ ⟨_, Y', κ', H', rfl⟩
  rw [(H.unique hT H').2]

/-- The value of `refl a` belongs to the lift of `x` to the path variable. -/
theorem reflVal_spec : ∃ (h : c.world.Has a T.ty) (Y : Value (c.path h)) (κ : Value c.sq),
    IsRefl h T x Y κ ∧ reflVal T a x = .path κ := by
  have h : c.world.Has a T.ty := by have := hx.has; rwa [Map.subst_id] at this
  obtain ⟨Y, κ, H⟩ := IsRefl.exists (h := h) hT rfl hx
  exact ⟨h, Y, κ, H, reflVal_eq hT rfl H⟩

theorem reflVal_right : (Code.id T a a x x).Rt c (.id c) (.refl a) (reflVal T a x) := by
  obtain ⟨h, Y, κ, H, e⟩ := reflVal_spec hT hx
  rw [e]; exact H.path_right rfl

theorem reflVal_res (ρ : Map c' c) :
    reflVal (T.res ρ) (a.subst ρ.sub) (x.res ρ) = (reflVal T a x).res ρ := by
  obtain ⟨h, Y, κ, H, e⟩ := reflVal_spec hT hx
  rw [e]
  exact reflVal_eq (hT.res ρ) (T.ty_res ρ) (H.res hT ρ)

end Refl

/-- The value of a right path is given by its link. -/
theorem Code.Rt.path_link {T : Code c} {a b q : Tm S} {x y z : Value c}
    (hq : (Code.id T a b x y).Rt c (.id c) q z) : z = .path z.link := by
  obtain ⟨-, z', rfl, -⟩ := Code.right_id.1 hq; rfl

theorem Value.link_res (x : Value c) (ρ : Map c' c) : (x.res ρ).link = x.link.res ρ.sq := by
  have h : ∀ x : Value c, (x.res ρ).res c'.pr = (x.res c.pr).res ρ.sq := fun x => by
    rw [Value.res_res, Value.res_res, Stage.pr_comp]
  cases x with
  | path z => rfl
  | star => rfl
  | dots D => exact h (.dots D)
  | pair x y => exact h (.pair x y)

section Induction

variable {D : Family c} (hD : D.Good) {d b q : Tm S} {x y : Value c} {z : Value c.sq}

/-- The value `x` of `d` is right for the start of a path induction. -/
def Family.Start (D : Family c) (d : Tm S) (x : Value c) : Prop :=
  (D.fam c (.id c) D.pt (.refl D.pt) D.val (reflVal D.code D.pt D.val)).Rt c (.id c) d x

include hD

theorem Family.Good.at_refl :
    D.At (.id c) D.pt (.refl D.pt) D.val (reflVal D.code D.pt D.val) := by
  obtain ⟨h, Y, κ, H, e⟩ := reflVal_spec hD.code hD.val
  rw [e]; exact hD.at_end (H.path_right rfl)

theorem Family.Good.start_has (hx : D.Start d x) :
    c.world.Has d (D.mot.subst (inst₂ D.pt (.refl D.pt))) := by
  have := hx.has
  rwa [Map.subst_id, hD.fam_ty hD.at_refl] at this

theorem Family.Good.start_refl (hx : D.Start d x) {Y : Value (c.path hD.has)} {κ : Value c.sq}
    (R : IsRefl hD.has D.code D.val Y κ) :
    (D.fam c (.id c) D.pt (.refl D.pt) D.val (.path κ)).Rt c (.id c) d x := by
  rw [← reflVal_eq hD.code hD.ty R]; exact hx

theorem Family.Good.start_res (hx : D.Start d x) (ρ : Map c' c) :
    (D.res ρ).Start (d.subst ρ.sub) (x.res ρ) := by
  have := (hD.fam hD.at_refl).res_right hx ρ
  rw [← hD.fam_res hD.at_refl ρ, ← reflVal_res hD.code hD.val ρ] at this
  change (D.fam c' (ρ.comp (.id c')) _ _ _ _).Rt _ _ _ _
  rw [Map.comp_id]; exact this

theorem Family.Good.id_good (hq : (Code.id D.code D.pt b D.val y).Rt c (.id c) q (.path z)) :
    (Code.id D.code D.pt b D.val y).Good :=
  ⟨hD.code, hD.val, by have := (hD.at_end hq).1; rwa [Code.res_id] at this⟩

section Path

variable (hq : (Code.id D.code D.pt b D.val y).Rt c (.id c) q (.path z))
include hq

theorem jVal_eq {v : Value c} (H : IsInduction D d x b q z v) : jVal D d x b q z = v :=
  Value.the_eq H fun _ H' => H'.unique hD hq H

variable (hx : D.Start d x)
include hx

theorem jVal_spec : IsInduction D d x b q z (jVal D d x b q z) ∧
    (D.fam c (.id c) b q y (.path z)).Rt c (.id c) (.J D.mot D.pt d b q) (jVal D d x b q z) := by
  obtain ⟨v, H, r⟩ := IsInduction.exists hD hq (hD.start_has hx) (hD.start_refl hx)
  rw [jVal_eq hD hq H]; exact ⟨H, r⟩

theorem jVal_res (ρ : Map c' c) :
    jVal (D.res ρ) (d.subst ρ.sub) (x.res ρ) (b.subst ρ.sub) (q.subst ρ.sub) (z.res ρ.sq) =
      (jVal D d x b q z).res ρ :=
  jVal_eq (hD.res ρ) (y := y.res ρ) ((hD.id_good hq).res_right hq ρ)
    ((jVal_spec hD hq hx).1.res hD hq ρ)

end Path

theorem jBetaVal_eq {ζ : Value c.sq} (H : IsBeta D d x ζ) : jBetaVal D d x = .path ζ := by
  refine Value.the_eq ⟨ζ, H, rfl⟩ ?_
  rintro _ ⟨ζ', H', rfl⟩
  rw [H'.unique hD H]

variable (hx : D.Start d x)
include hx

theorem jBetaVal_spec : ∃ ζ, IsBeta D d x ζ ∧ jBetaVal D d x = .path ζ ∧
    (Code.id (D.fam c (.id c) D.pt (.refl D.pt) D.val (reflVal D.code D.pt D.val))
      (.J D.mot D.pt d D.pt (.refl D.pt)) d
        (jVal D d x D.pt (.refl D.pt) (reflVal D.code D.pt D.val).link) x).Rt c (.id c)
          (.jBeta D.mot D.pt d) (.path ζ) := by
  obtain ⟨Y, κ, R⟩ := IsRefl.exists (h := hD.has) hD.code hD.ty hD.val
  have hz := R.path_right hD.ty
  obtain ⟨ζ, H, r⟩ := IsBeta.exists hD (hD.start_has hx) R (jVal_spec hD hz hx).1
  refine ⟨ζ, H, jBetaVal_eq hD H, ?_⟩
  rw [reflVal_eq hD.code hD.ty R]; exact r

theorem jBetaVal_res (ρ : Map c' c) :
    jBetaVal (D.res ρ) (d.subst ρ.sub) (x.res ρ) = (jBetaVal D d x).res ρ := by
  obtain ⟨ζ, H, e, -⟩ := jBetaVal_spec hD hx
  rw [e]
  exact jBetaVal_eq (hD.res ρ) (H.res hD (hD.start_has hx) ρ)

end Induction

/-! ## Pairs -/

section Pair

/-- Restriction of the values of a pair. -/
noncomputable def PairVals.res (p : PairVals c) (ρ : Map c' c) : PairVals c' :=
  ⟨p.fst.res ρ, p.snd.res ρ, p.fstLink.res ρ.sq, p.sndLink.res ρ.sq⟩

variable {T : Code c} {B : Ty S} {F : SndCode c} {a b : Tm S} {x y : Value c}
  (hT : (Code.sig T B F).Good) (hB : Derivable X.rel (.ty (T.ty :: c.world.ctx) B))
  (hx : T.Rt c (.id c) a x) (hy : (F c (.id c) a x).Rt c (.id c) b y)
include hT hB hx hy

theorem pairVals_eq {x' y' : Value c} {l ζ : Value c.sq} (H : IsPair T B F a b x y x' y' l ζ) :
    pairVals T B F a b x y = ⟨x', y', l, ζ⟩ := by
  have H' : IsPair T B F a b x y (pairVals T B F a b x y).fst (pairVals T B F a b x y).snd
      (pairVals T B F a b x y).fstLink (pairVals T B F a b x y).sndLink :=
    Classical.epsilon_spec (p := fun p : PairVals c =>
      IsPair T B F a b x y p.fst p.snd p.fstLink p.sndLink) ⟨⟨x', y', l, ζ⟩, H⟩
  obtain ⟨e₁, e₂, e₃, e₄⟩ := H.unique hT hB hx hy H'
  rw [e₁, e₂, e₃, e₄]

theorem pairVals_spec : ∃ x' y' l ζ, pairVals T B F a b x y = ⟨x', y', l, ζ⟩ ∧
    IsPair T B F a b x y x' y' l ζ ∧
    (Code.sig T B F).Rt c (.id c) (.pair B a b) (.pair x' y') ∧
    (Code.id T (.fst (.pair B a b)) a x' x).Rt c (.id c) (.fstBeta B a b) (.path l) ∧
    ∀ {u}, IsInduction (sndFamily T B F (.fst (.pair B a b)) x') (.snd (.pair B a b)) y' a
        (.fstBeta B a b) l u →
      (Code.id (F c (.id c) a x) (Tm.transport B (.fst (.pair B a b)) a (.fstBeta B a b)
        (.snd (.pair B a b))) b u y).Rt c (.id c) (.sndBeta B a b) (.path ζ) := by
  obtain ⟨x', y', l, ζ, H, H'⟩ := IsPair.exists hT hB hx hy
  exact ⟨x', y', l, ζ, pairVals_eq hT hB hx hy H, H, H'⟩

theorem pairVals_res (ρ : Map c' c) :
    pairVals (T.res ρ) (B.subst (lift ρ.sub)) (fun c'' τ => F c'' (ρ.comp τ)) (a.subst ρ.sub)
      (b.subst ρ.sub) (x.res ρ) (y.res ρ) = (pairVals T B F a b x y).res ρ := by
  obtain ⟨x', y', l, ζ, e, H, -⟩ := pairVals_spec hT hB hx hy
  rw [e]
  refine pairVals_eq (hT.res ρ) ?_ (hT.1.res_right hx ρ) ?_ (H.res hT hB hx hy ρ)
  · rw [Code.ty_res]
    have hA := hx.has.regular.2
    rw [Map.subst_id] at hA
    have ok := Derivable.cons c'.world.ok (hA.subStable _ _ c'.world.ok ρ.map.ok)
    exact hB.subStable _ _ ok (ρ.map.ok.lift ok)
  · have := ((hT.2 _ _ _ _ hx).1).res_right hy ρ
    rwa [← hT.snd_res hx ρ] at this

end Pair

end ComputationalPaths.DependentPath
