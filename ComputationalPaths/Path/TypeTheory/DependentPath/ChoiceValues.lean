/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.DescentUniverse
import ComputationalPaths.Path.TypeTheory.DependentPath.StageValues

/-!
# Values that depend on a choice

A value of a term may depend on a choice of one path for each corner.  This file has the notions for
such families of values, and the value without a choice that belongs to a family for a point of the
base or of the universe.

* `ChoiceVal c`: a value at every stage over `c`, for the choices at the corners.  A corner can have
  no choice (`none`).
* `IsFam R t Q M V`: the values are right for `t` and commute with restriction, for the choices that
  satisfy `M`.
* `PointKind`: values that consist of data at the corners.
* `PointKind.glue`: the values for corners with and without a choice.
-/

namespace ComputationalPaths.DependentPath

open TypedPath hiding Hom
open Judgement World TwoComplex CategoryTheory
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u v w

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' c'' : Stage S}

/-- A value at every stage over `c`, for some choices at the corners. -/
abbrev ChoiceVal (c : Stage S) : Type (max (u + 1) 2) :=
  ∀ c' : Stage S, Map c' c → (c'.corners → Option (Tm S)) → Value c'

/-- Restriction. -/
def ChoiceVal.res (V : ChoiceVal c) (σ : Map c' c) : ChoiceVal c' :=
  fun c'' ρ P => V c'' (σ.comp ρ) P

/-- Every corner has a choice. -/
def Choice.Full (Q : Choice c.world) (c' : Stage S) (ρ : Map c' c)
    (P : c'.corners → Option (Tm S)) : Prop := ∀ k, ∃ p, P k = some p ∧ Q.Ok ρ.map p

/-- The corners may have a choice. -/
def Choice.Some (Q : Choice c.world) (c' : Stage S) (ρ : Map c' c)
    (P : c'.corners → Option (Tm S)) : Prop := Q.Part ρ.map P

/-- Restriction of the choices along a map of stages. -/
abbrev resP (P : c'.corners → Option (Tm S)) (τ : Map c'' c') : c''.corners → Option (Tm S) :=
  resOpt P τ.sub τ.fn

variable {Q : Choice c.world} {ρ : Map c' c} {P : c'.corners → Option (Tm S)}

theorem Choice.Full.some (h : Q.Full c' ρ P) : Q.Some c' ρ P := fun k p e => by
  obtain ⟨q, e', hq⟩ := h k
  obtain rfl : p = q := Option.some.inj (e.symm.trans e')
  exact hq

theorem Choice.Full.res (h : Q.Full c' ρ P) (τ : Map c'' c') :
    Q.Full c'' (ρ.comp τ) (resP P τ) := fun k => by
  obtain ⟨q, e, hq⟩ := h (τ.fn k)
  exact ⟨_, congrArg (Option.map _) e, Q.ok_res hq τ.map⟩

theorem Choice.Some.res (h : Q.Some c' ρ P) (τ : Map c'' c') :
    Q.Some c'' (ρ.comp τ) (resP P τ) := Choice.Part.res h τ.map τ.fn

theorem Choice.Full.exists_eq (h : Q.Full c' ρ P) : ∃ p : c'.corners → Tm S,
    P = (fun k => .some (p k)) ∧ ∀ k, Q.Ok ρ.map (p k) := by
  choose p e hp using h
  exact ⟨p, funext e, hp⟩

theorem Choice.full_of {p : c'.corners → Tm S} (hp : ∀ k, Q.Ok ρ.map (p k)) :
    Q.Full c' ρ fun k => .some (p k) := fun k => ⟨_, rfl, hp k⟩

/-- The values are right for `t`, and commute with restriction, for the choices in `M`. -/
structure IsFam (R : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Prop) (t : Tm S)
    (M : ∀ c' : Stage S, Map c' c → (c'.corners → Option (Tm S)) → Prop) (V : ChoiceVal c) :
    Prop where
  /-- They are right. -/
  right : ∀ {c' : Stage S} {ρ : Map c' c} {P : c'.corners → Option (Tm S)}, M c' ρ P →
    R c' ρ (t.subst ρ.sub) (V c' ρ P)
  /-- They commute with restriction. -/
  nat : ∀ {c' c'' : Stage S} {ρ : Map c' c} {P : c'.corners → Option (Tm S)}, M c' ρ P →
    ∀ τ : Map c'' c', V c'' (ρ.comp τ) (resP P τ) = (V c' ρ P).res τ

/-! ## Values that consist of data -/

/-- Values that consist of data at the corners. -/
structure PointKind {T : Ty S} (F : Fibres.{u, v, w} S X.rel T) where
  /-- The value with these data. -/
  of : ∀ {c : Stage S}, Corners F c.world c.corners → Value c
  /-- It determines the data. -/
  inj : ∀ {c : Stage S} {D D' : Corners F c.world c.corners}, of D = of D' → D = D'
  /-- Restriction. -/
  res : ∀ {c c' : Stage S} (D : Corners F c.world c.corners) (ρ : Map c' c),
    (of D).res ρ = of ((D.res ρ.map).along ρ.fn)
  /-- Data in all later worlds give data. -/
  desc : F.Descent

/-- Points of the base. -/
noncomputable def baseKind (S : Families.{u} X.graph) : PointKind (baseData S) :=
  ⟨.dots, Value.dots.inj, Value.res_dots, (rawBase S).sectionsDescent⟩

/-- Points of the universe. -/
noncomputable def univKind (S : Families.{u} X.graph) :
    PointKind (meanings.{u, max u 1} S X.rel) :=
  ⟨.uni, Value.uni.inj, Value.res_uni, meaningsDescent⟩

namespace ChoiceFam

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G} {Δ : World S R} {T : Ty S}
  {F : Fibres.{u, v, w} S R T}

theorem desc_congr {a a' : PointOf Δ T} {K : Type} [Nonempty K] {Q Q' : Choice Δ}
    {U : ChoiceFam F a K Q} {U' : ChoiceFam F a' K Q'} (D : F.Descent) (ha : a = a') (hQ : Q = Q')
    (h : ∀ {Δ' : World S R} (θ : World.Hom Δ' Δ) {L : Type} [Nonempty L] (f : L → K)
      (p : L → Tm S) (hp : ∀ l, Q.Ok θ (p l)) (hp' : ∀ l, Q'.Ok θ (p l)),
        U.val θ f p hp = U'.val θ f p hp') {P : K → Option (Tm S)} (hP : Q.Part (.id Δ) P)
    (hP' : Q'.Part (.id Δ) P) : U.desc D hP = U'.desc D hP' := by
  subst ha hQ
  obtain rfl : U = U' := by
    obtain ⟨V, p, n⟩ := U
    obtain ⟨V', p', n'⟩ := U'
    obtain rfl : @V = @V' := by
      funext Δ' θ L i f p hp; exact h θ f p hp hp
    rfl
  rfl

end ChoiceFam

namespace PointKind

variable {T : Ty S} {F : Fibres.{u, v, w} S X.rel T} (𝕂 : PointKind F)

/-- The right values of a point. -/
def Rt (c' : Stage S) (_ : Map c' c) (t : Tm S) (x : Value c') : Prop :=
  ∃ D : Corners F c'.world c'.corners, x = 𝕂.of D ∧ D.pt.1 = t

/-- The values `V` come from the data `U`. -/
def Shows (V : ChoiceVal c) {a : PointOf c.world T} (U : ChoiceFam F a c.corners Q) : Prop :=
  ∀ {c' : Stage S} (ρ : Map c' c) (p : c'.corners → Tm S) (hp : ∀ k, Q.Ok ρ.map (p k)),
    V c' ρ (fun k => some (p k)) = 𝕂.of (U.val ρ.map ρ.fn p hp)

variable {𝕂} {V : ChoiceVal c} {t : Tm S}

theorem Shows.exists (hV : IsFam 𝕂.Rt t Q.Full V) :
    ∃ (a : PointOf c.world T) (U : ChoiceFam F a c.corners Q), a.1 = t ∧ 𝕂.Shows V U := by
  have key : ∀ (Δ' : World S X.rel) (θ : World.Hom Δ' c.world) {L : Type} [Nonempty L]
      (f : L → c.corners) (p : L → Tm S), (∀ l, Q.Ok θ (p l)) → ∃ D : Corners F Δ' L,
        V ⟨Δ', L, inferInstance⟩ ⟨θ, f⟩ (fun k => some (p k)) =
          𝕂.of (c := ⟨Δ', L, inferInstance⟩) D ∧ D.pt.1 = t.subst θ.sub := fun Δ' θ L _ f p hp =>
    hV.right (c' := ⟨_, L, inferInstance⟩) (ρ := ⟨θ, f⟩) (Q.full_of hp)
  choose val e pt using key
  have ht : c.world.Has t T := by
    have h := (val _ (.id c.world) _root_.id _ fun _ => Q.pick_ok _).pt.2
    rwa [pt, World.Hom.id, Exp.subst_var] at h
  refine ⟨⟨t, ht⟩, ⟨fun θ => val _ θ, fun θ => pt _ θ, fun {Δ' Δ''} θ {L L'} _ _ f p hp σ g =>
    𝕂.inj (c := ⟨Δ'', L', inferInstance⟩) ?_⟩, rfl, fun ρ p hp =>
    e _ ρ.map ρ.fn p hp⟩
  have := hV.nat (c' := ⟨Δ', L, inferInstance⟩) (ρ := ⟨θ, f⟩) (Q.full_of hp)
    (⟨σ, g⟩ : Map ⟨Δ'', L', inferInstance⟩ ⟨Δ', L, inferInstance⟩)
  rw [e _ θ f p hp, 𝕂.res] at this
  exact this.symm.trans (e _ (θ.comp σ) (f ∘ g) _ _)

theorem Shows.val_eq {a a' : PointOf c.world T} {U : ChoiceFam F a c.corners Q}
    {U' : ChoiceFam F a' c.corners Q} (h : 𝕂.Shows V U) (h' : 𝕂.Shows V U') {Δ' : World S X.rel}
    (θ : World.Hom Δ' c.world) {L : Type} [Nonempty L] (f : L → c.corners) (p : L → Tm S)
    (hp : ∀ l, Q.Ok θ (p l)) : U.val θ f p hp = U'.val θ f p hp :=
  𝕂.inj ((h (c' := ⟨Δ', L, inferInstance⟩) ⟨θ, f⟩ p hp).symm.trans
    (h' (c' := ⟨Δ', L, inferInstance⟩) ⟨θ, f⟩ p hp))

theorem Shows.pt_eq {a a' : PointOf c.world T} {U : ChoiceFam F a c.corners Q}
    {U' : ChoiceFam F a' c.corners Q} (h : 𝕂.Shows V U) (h' : 𝕂.Shows V U') : a = a' := by
  have := congrArg (fun D => D.pt.1) (h.val_eq h' (.id _) _root_.id _ fun _ => Q.pick_ok _)
  rw [U.pt, U'.pt, World.Hom.id, Exp.subst_var, Exp.subst_var] at this
  exact Subtype.ext this

variable (𝕂 Q V)

open Classical in
/-- The value for corners with and without a choice. -/
noncomputable def glue : ChoiceVal c := fun c' ρ P =>
  if h : (∃ (a : PointOf c.world T) (U : ChoiceFam F a c.corners Q), 𝕂.Shows V U) ∧ Q.Some c' ρ P
  then 𝕂.of ((h.1.choose_spec.choose.res ρ.map ρ.fn).desc 𝕂.desc (Choice.Part.base h.2))
  else .star

variable {𝕂 Q V}

theorem glue_eq {a : PointOf c.world T} {U : ChoiceFam F a c.corners Q} (h : 𝕂.Shows V U)
    (hP : Q.Some c' ρ P) : 𝕂.glue Q V c' ρ P =
      𝕂.of ((U.res ρ.map ρ.fn).desc 𝕂.desc (Choice.Part.base hP)) := by
  have H : (∃ (a : PointOf c.world T) (U : ChoiceFam F a c.corners Q), 𝕂.Shows V U) ∧
    Q.Some c' ρ P := ⟨⟨a, U, h⟩, hP⟩
  have h' : 𝕂.Shows V H.1.choose_spec.choose := H.1.choose_spec.choose_spec
  refine (dif_pos H).trans (congrArg 𝕂.of ?_)
  refine ChoiceFam.desc_congr _ (congrArg _ (h'.pt_eq h)) rfl (fun θ L _ f p hp hp' => ?_) _ _
  exact h'.val_eq h _ _ _ _

/-- **The values are right and commute with restriction.** -/
theorem glue_fam {a : PointOf c.world T} {U : ChoiceFam F a c.corners Q} (h : 𝕂.Shows V U) :
    IsFam 𝕂.Rt a.1 Q.Some (𝕂.glue Q V) where
  right hP := ⟨_, glue_eq h hP, rfl⟩
  nat {c' c'' ρ P} hP τ := by
    rw [glue_eq h hP, glue_eq h (hP.res τ), 𝕂.res]
    refine congrArg 𝕂.of (Eq.trans ?_ (ChoiceFam.desc_res _ _ _ τ.map τ.fn
      (Choice.Part.base (Q := Q.res ρ.map) (θ := τ.map) (hP.res τ))).symm)
    refine ChoiceFam.desc_congr _ (Subtype.ext (World.Hom.subst_comp _ _ _))
      (Q.res_res _ _).symm (fun θ L _ f p hp hp' => ?_) _ _
    exact ChoiceFam.val_congr (World.Hom.assoc _ _ _) rfl rfl _ _

/-- They extend the old values. -/
theorem glue_full {a : PointOf c.world T} {U : ChoiceFam F a c.corners Q} (h : 𝕂.Shows V U)
    (hP : Q.Full c' ρ P) : 𝕂.glue Q V c' ρ P = V c' ρ P := by
  obtain ⟨p, rfl, hp⟩ := hP.exists_eq
  have hp' : ∀ k, (Q.res ρ.map).Ok (.id c'.world) (p k) := fun k => by
    have := hp k; rwa [← World.Hom.comp_id ρ.map] at this
  rw [glue_eq h hP.some, h ρ p hp, ChoiceFam.desc_some _ _ p hp']
  exact congrArg 𝕂.of (ChoiceFam.val_congr (World.Hom.comp_id _) rfl rfl _ _)

/-- They do not depend on the base stage. -/
theorem glue_res {a : PointOf c.world T} {U : ChoiceFam F a c.corners Q} (h : 𝕂.Shows V U)
    (σ : Map c' c) {ρ : Map c'' c'} {P : c''.corners → Option (Tm S)}
    (hP : Q.Some c'' (σ.comp ρ) P) :
    𝕂.glue (c := c') (Q.res σ.map) (V.res σ) c'' ρ P = 𝕂.glue Q V c'' (σ.comp ρ) P := by
  have h' : 𝕂.Shows (Q := Q.res σ.map) (V.res σ) (U.res σ.map σ.fn) := fun ρ p hp =>
    h (σ.comp ρ) p hp
  rw [glue_eq h hP, glue_eq h' hP]
  refine congrArg 𝕂.of (ChoiceFam.desc_congr _ (Subtype.ext (World.Hom.subst_comp _ _ _).symm)
    (Q.res_res _ _) (fun θ L _ f p hp hp' => ?_) _ _)
  exact ChoiceFam.val_congr (World.Hom.assoc _ _ _).symm rfl rfl _ _

end PointKind

end ComputationalPaths.DependentPath
