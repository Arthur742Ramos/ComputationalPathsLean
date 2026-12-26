/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.ChoiceValues
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseTerms

/-!
# Descent for all types

Let a family of right values of a term `t` depend on a choice at each corner (`IsFam`).  Then there
are values for corners without a choice too, which extend this family (`Code.glue`,
`Code.Good.glue_spec`).  At a stage where no corner has a choice this is one value of `t` that
is linked to all the given ones.

The recursion is over the code of the type.

* Points of the base and of the universe: `PointKind.glue`.
* Points of a family, numbers, elements and paths: links are constant, so the values do not depend
  on the choice.
* Functions: the values of the function at an argument are such a family again.
* Pairs: the second components are carried to the type over the first component without a
  choice, and back (`Code.carry`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' c'' : Stage S}

/-! ## Carrying a value to the other copy of the corners -/

namespace Code

/-- The value `x` on the copy `e` of the corners, carried to the other copy by constant data. -/
noncomputable def carry (E : Code c.sq) (e : Bool) (t : Tm S) (x : Value c) : Value c :=
  .the fun z => ∃ y : Value c.sq, E.Rt _ (.id _) t y ∧ y.Flat ∧ y.res (c.side e) = x ∧
    y.res (c.side !e) = z

variable {E : Code c.sq} (hE : E.Good) {e : Bool} {t : Tm S} {x : Value c}
include hE

theorem carry_eq {y : Value c.sq} (hy : E.Rt _ (.id _) t y) (fy : y.Flat)
    (h : y.res (c.side e) = x) : E.carry e t x = y.res (c.side !e) :=
  Value.the_eq ⟨y, hy, fy, h, rfl⟩ fun z ⟨y', hy', fy', h', hz⟩ => by
    rw [← hz, hE.ext_unique e hy hy' fy fy' (h.trans h'.symm)]

theorem carry_spec (hx : (E.res (c.side e)).Rt c (.id c) t x) : ∃ y : Value c.sq,
    E.Rt _ (.id _) t y ∧ y.Flat ∧ y.res (c.side e) = x ∧ E.carry e t x = y.res (c.side !e) := by
  obtain ⟨y, hy, h, fy⟩ := hE.ext e hx
  exact ⟨y, hy, fy, h, carry_eq hE hy fy h⟩

theorem carry_right (hx : (E.res (c.side e)).Rt c (.id c) t x) :
    (E.res (c.side !e)).Rt c (.id c) t (E.carry e t x) := by
  obtain ⟨y, hy, -, -, h⟩ := carry_spec hE hx
  rw [h]; exact hE.res_var hy rfl

theorem carry_res (hx : (E.res (c.side e)).Rt c (.id c) t x) (τ : Map c' c) :
    (E.res τ.sq).carry e (t.subst τ.sub) (x.res τ) = (E.carry e t x).res τ := by
  obtain ⟨y, hy, fy, h, h'⟩ := carry_spec hE hx
  rw [h']
  refine (carry_eq (t := t.subst τ.sub) (hE.res τ.sq) (hE.res_right hy τ.sq)
      (fy.res_sq τ) ?_).trans ?_
  · rw [Value.res_res, Stage.side_comp, ← Value.res_res, h]
  · rw [Value.res_res, Stage.side_comp, ← Value.res_res]

/-- Carrying a value there and back. -/
theorem carry_carry (hx : (E.res (c.side e)).Rt c (.id c) t x) :
    E.carry (!e) t (E.carry e t x) = x := by
  obtain ⟨y, hy, fy, h, h'⟩ := carry_spec hE hx
  rw [h', carry_eq hE hy fy rfl, Bool.not_not, h]

end Code

/-! ## Values for corners with and without a choice -/

open Classical in
/-- The same values, if all corners have a choice. -/
noncomputable def ChoiceVal.full (V : ChoiceVal c) (Q : Choice c.world) : ChoiceVal c :=
  fun c' ρ P => if Q.Full c' ρ P then V c' ρ P else .star

/-- No corner has a choice. -/
abbrev noChoice (K : Type) : K → Option (Tm S) := fun _ => none

/-- Two choices at the two copies of the corners. -/
def bothChoice {K : Type} (P P' : K → Option (Tm S)) : K × Bool → Option (Tm S) :=
  fun k => bif k.2 then P' k.1 else P k.1

/-- The picked choice at all corners. -/
def Choice.pickAt (Q : Choice c.world) (ρ : Map c' c) : c'.corners → Option (Tm S) :=
  fun _ => some (Q.pick ρ.map)

/-- The values of functions at an argument. -/
noncomputable def ChoiceVal.app (V : ChoiceVal c) (σ : Map c' c) (a : Tm S) (v : Value c') :
    ChoiceVal c' := fun c'' τ P => (V c'' (σ.comp τ) P).ap (a.subst τ.sub) (v.res τ)

/-- The code of the second components at the first components `W`, if one copy of the corners has
the choices `P` and the other one has none. -/
def sndLink (B : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Code c') (t : Tm S) (W : ChoiceVal c)
    (c' : Stage S) (ρ : Map c' c) (P : c'.corners → Option (Tm S)) : Code c'.sq :=
  B c'.sq (ρ.comp c'.pr) (.fst (t.subst ρ.sub)) (W c'.sq (ρ.comp c'.pr) (bothChoice P (noChoice _)))

/-- **Values for corners with and without a choice**, from values for one choice at each
corner. -/
noncomputable def Code.glue : {c : Stage S} → Code c → Choice c.world → Tm S → ChoiceVal c →
    ChoiceVal c
  | _, .base, Q, _, V => (baseKind S).glue Q V
  | _, .univ, Q, _, V => (univKind S).glue Q V
  | _, .fam _ _, Q, _, V | _, .id _ _ _ _ _, Q, _, V | _, .el _, Q, _, V | _, .nat, Q, _, V =>
      fun c' ρ _ => V c' ρ (Q.pickAt ρ)
  | _, .sig A _ B, Q, t, V => fun c' ρ P =>
      let W := A.glue Q (.fst t) fun c' ρ P => (V c' ρ P).fst
      .pair (W c' ρ P) ((sndLink B t W c' ρ P).carry true (.snd (t.subst ρ.sub))
        ((B _ (.id _) (.fst t) (W _ (.id _) (noChoice _))).glue Q (.snd t)
          (ChoiceVal.full (fun c' ρ P => (sndLink B t W c' ρ P).carry false
            (.snd (t.subst ρ.sub)) (V c' ρ P).snd) Q) c' ρ P))
  | _, .pi A B₀ B, Q, t, V => fun _ ρ P =>
      .fn A.ty.valShape B₀.valShape fun c'' τ a v w => A.Rt c'' (ρ.comp τ) a v ∧
        w = (B c'' (ρ.comp τ) a v).glue (Q.res (ρ.comp τ).map) (.app (t.subst (ρ.comp τ).sub) a)
          (V.app (ρ.comp τ) a v) c'' (.id c'') (resP P τ)

/-- The values without a choice belong to the given ones, and do not depend on the base stage. -/
structure Code.Glues (T : Code c) (Q : Choice c.world) (t : Tm S) (V : ChoiceVal c) : Prop where
  /-- They are right and commute with restriction. -/
  fam : IsFam T.Rt t Q.Some (T.glue Q t V)
  /-- They extend the given values. -/
  full : ∀ {c' : Stage S} {ρ : Map c' c} {P : c'.corners → Option (Tm S)}, Q.Full c' ρ P →
    T.glue Q t V c' ρ P = V c' ρ P
  /-- They do not depend on the base stage. -/
  res : ∀ {c' c'' : Stage S} (σ : Map c' c) {ρ : Map c'' c'} {P : c''.corners → Option (Tm S)},
    Q.Some c'' (σ.comp ρ) P →
      (T.res σ).glue (Q.res σ.map) (t.subst σ.sub) (V.res σ) c'' ρ P = T.glue Q t V c'' (σ.comp ρ) P

namespace Code

variable {Q : Choice c.world} {t : Tm S} {V : ChoiceVal c} {T : Code c}

/-! ### Points -/

theorem glues_base (hV : IsFam (base : Code c).Rt t Q.Full V) : (base : Code c).Glues Q t V := by
  obtain ⟨a, U, rfl, hU⟩ := PointKind.Shows.exists (𝕂 := baseKind S) hV
  exact ⟨PointKind.glue_fam hU, PointKind.glue_full hU, PointKind.glue_res hU⟩

theorem glues_univ (hV : IsFam (univ : Code c).Rt t Q.Full V) : (univ : Code c).Glues Q t V := by
  obtain ⟨a, U, rfl, hU⟩ := PointKind.Shows.exists (𝕂 := univKind S) hV
  exact ⟨PointKind.glue_fam hU, PointKind.glue_full hU, PointKind.glue_res hU⟩

/-! ### Constant links -/

theorem _root_.ComputationalPaths.DependentPath.Choice.pickAt_full (ρ : Map c' c) :
    Q.Full c' ρ (Q.pickAt ρ) := fun _ => ⟨_, rfl, Q.pick_ok _⟩

theorem resP_var {c₁ c₂ : Stage S} (P : c₁.corners → Option (Tm S)) {τ : Map c₂ c₁}
    (e : τ.sub = .var) : resP P τ = P ∘ τ.fn := funext fun k => by
  change (P (τ.fn k)).map (·.subst τ.sub) = P (τ.fn k)
  rw [e]
  cases P (τ.fn k) with
  | none => rfl
  | some p => exact congrArg some (Exp.subst_var p)

theorem ok_pr {ρ : Map c' c} {p : Tm S} (h : Q.Ok ρ.map p) : Q.Ok (ρ.comp c'.pr).map p := by
  have := Q.ok_res h c'.pr.map
  rwa [show p.subst c'.pr.map.sub = p from Exp.subst_var p] at this

theorem resP_side {P P' : c'.corners → Option (Tm S)} (e : Bool) :
    resP (c' := c'.sq) (bothChoice P P') (c'.side e) = bif e then P' else P := by
  refine (resP_var (c₁ := c'.sq) (bothChoice P P') (τ := c'.side e) rfl).trans (funext fun k => ?_)
  cases e <;> rfl

/-- The sides of a value for two choices. -/
theorem _root_.ComputationalPaths.DependentPath.IsFam.side
    {R : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Prop}
    {M : ∀ c' : Stage S, Map c' c → (c'.corners → Option (Tm S)) → Prop} (hV : IsFam R t M V)
    {ρ : Map c' c} {P P' : c'.corners → Option (Tm S)}
    (h : M c'.sq (ρ.comp c'.pr) (bothChoice P P')) (e : Bool) :
    (V c'.sq (ρ.comp c'.pr) (bothChoice P P')).res (c'.side e) = V c' ρ (bif e then P' else P) :=
  (hV.nat h (c'.side e)).symm.trans (congrArg₂ (V c')
    ((Map.assoc _ _ _).trans (Map.comp_id ρ)) (resP_side e))

/-- If links are constant, then the values do not depend on the choice. -/
theorem const_choice (hV : IsFam T.Rt t Q.Full V)
    (hT : ∀ {c' : Stage S} (ρ : Map c' c) {t : Tm S} {l : Value c'.sq},
      T.Rt _ (ρ.comp c'.pr) t l → l.res (c'.side false) = l.res (c'.side true))
    {ρ : Map c' c} {P P' : c'.corners → Option (Tm S)} (hP : Q.Full c' ρ P) (hP' : Q.Full c' ρ P') :
    V c' ρ P = V c' ρ P' := by
  have h : Q.Full c'.sq (ρ.comp c'.pr) (bothChoice P P') := by
    rintro ⟨k, _ | _⟩
    · obtain ⟨p, e, hp⟩ := hP k; exact ⟨p, e, ok_pr hp⟩
    · obtain ⟨p, e, hp⟩ := hP' k; exact ⟨p, e, ok_pr hp⟩
  exact (hV.side h false).symm.trans ((hT ρ (hV.right h)).trans (hV.side h true))

theorem glues_const (hV : IsFam T.Rt t Q.Full V)
    (hT : ∀ {c' : Stage S} (ρ : Map c' c) {t : Tm S} {l : Value c'.sq},
      T.Rt _ (ρ.comp c'.pr) t l → l.res (c'.side false) = l.res (c'.side true))
    (e : ∀ {c' : Stage S} (σ : Map c' c), (T.res σ).glue (Q.res σ.map) (t.subst σ.sub) (V.res σ) =
      fun c'' ρ _ => V c'' (σ.comp ρ) (Q.pickAt (σ.comp ρ)))
    (e' : T.glue Q t V = fun c' ρ _ => V c' ρ (Q.pickAt ρ)) : T.Glues Q t V where
  fam := by
    rw [e']
    refine ⟨fun _ => hV.right (Q.pickAt_full _), fun {c' c'' ρ P} _ τ => ?_⟩
    rw [← hV.nat (Q.pickAt_full ρ) τ]
    exact const_choice hV hT (Q.pickAt_full _) ((Q.pickAt_full ρ).res τ)
  full h := by rw [e']; exact const_choice hV hT (Q.pickAt_full _) h
  res σ _ _ _ := by rw [e, e']

theorem glues_fam {F : S.Sym} {a : Tm S} (hV : IsFam (fam F a : Code c).Rt t Q.Full V) :
    (fam F a : Code c).Glues Q t V :=
  glues_const hV (fun _ _ _ h => by obtain ⟨-, rfl⟩ := h; rfl) (fun _ => rfl) rfl

theorem glues_nat (hV : IsFam (nat : Code c).Rt t Q.Full V) : (nat : Code c).Glues Q t V :=
  glues_const hV (fun _ _ _ h => by obtain ⟨n, rfl, -⟩ := h; rfl) (fun _ => rfl) rfl

theorem glues_id {A : Code c} {a b : Tm S} {x y : Value c} (hT : (id A a b x y).Good)
    (hV : IsFam (id A a b x y).Rt t Q.Full V) : (id A a b x y).Glues Q t V :=
  glues_const hV (fun ρ t l h => by
    refine Rt.id_const (c := _) (β := t) (hT.res ρ) ?_
    have := (rt_res_id (id A a b x y) (ρ.comp (Stage.pr _))).2 h
    rw [← res_res] at this; exact this) (fun _ => rfl) rfl

theorem glues_el {C : SetsAt c} (hV : IsFam (el C).Rt t Q.Full V) : (el C).Glues Q t V :=
  glues_const hV (fun {c'} ρ t l h => by
    have hC : (el C).Good := trivial
    have h' := (rt_res_id (el C) (ρ.comp c'.pr)).2 h
    rw [← res_res] at h'
    exact ((hC.res ρ).rigid trivial).link_ends (hC.res ρ) h') (fun _ => rfl) rfl

/-! ### Pairs -/

section Pair

variable {A : Code c} {B₀ : Ty S} {B : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Code c'}
  {W : ChoiceVal c}

theorem subst_pr {k : Kind} (t : Exp S k) (ρ : Map c' c) :
    t.subst (ρ.comp c'.pr).sub = t.subst ρ.sub :=
  (Map.subst_comp t ρ c'.pr).trans (Exp.subst_var _)

theorem half_some {ρ : Map c' c} {P : c'.corners → Option (Tm S)} (hP : Q.Some c' ρ P) :
    Q.Some c'.sq (ρ.comp c'.pr) (bothChoice P (noChoice _)) := by
  rintro ⟨k, _ | _⟩ p e
  · exact ok_pr (hP k p e)
  · cases e

theorem no_some (ρ : Map c' c) : Q.Some c' ρ (noChoice _) := fun _ _ e => by cases e

variable (hT : (sig A B₀ B).Good) (hW : IsFam A.Rt (.fst t) Q.Some W) {ρ : Map c' c}
  {P : c'.corners → Option (Tm S)} (hP : Q.Some c' ρ P)
include hT hW hP

omit hT in
theorem sndLink_ok : A.Rt c'.sq (ρ.comp c'.pr) (.fst (t.subst ρ.sub))
    (W c'.sq (ρ.comp c'.pr) (bothChoice P (noChoice _))) := by
  have := hW.right (half_some hP)
  rwa [subst_pr] at this

theorem sndLink_good : (sndLink B t W c' ρ P).Good := (hT.2 _ _ _ _ (sndLink_ok hW hP)).1

theorem sndLink_side (e : Bool) : (sndLink B t W c' ρ P).res (c'.side e) =
    B c' ρ (.fst (t.subst ρ.sub)) (W c' ρ (bif e then noChoice _ else P)) := by
  have h := (hT.2 _ _ _ _ (sndLink_ok hW hP)).2.2 _ (c'.side e)
  rw [Map.assoc, Stage.pr_side, Map.comp_id, hW.side (half_some hP) e, Stage.sub_side,
    Exp.subst_var] at h
  exact h.symm

theorem sndLink_res (τ : Map c'' c') : (sndLink B t W c' ρ P).res τ.sq =
    sndLink B t W c'' (ρ.comp τ) (resP P τ) := by
  have h := (hT.2 _ _ _ _ (sndLink_ok hW hP)).2.2 _ τ.sq
  rw [← hW.nat (half_some hP), Map.assoc, Stage.pr_comp, ← Map.assoc] at h
  refine h.symm.trans ?_
  have e : resP (c' := c'.sq) (bothChoice P (noChoice _)) τ.sq =
      bothChoice (resP P τ) (noChoice _) := funext fun ⟨k, i⟩ => by cases i <;> rfl
  rw [e, sndLink, Map.subst_comp]; rfl

end Pair

theorem glues_sig {A : Code c} {B₀ : Ty S}
    {B : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Code c'} (hT : (sig A B₀ B).Good)
    (hA : ∀ {t V}, IsFam A.Rt t Q.Full V → A.Glues Q t V)
    (hB : ∀ {c' : Stage S} {ρ : Map c' c} {t x}, A.Rt c' ρ t x → ∀ {Q : Choice c'.world} {t' V},
      IsFam (B c' ρ t x).Rt t' Q.Full V → (B c' ρ t x).Glues Q t' V)
    (hV : IsFam (sig A B₀ B).Rt t Q.Full V) : (sig A B₀ B).Glues Q t V := by
  let V₁ : ChoiceVal c := fun c' ρ P => (V c' ρ P).fst
  let W : ChoiceVal c := A.glue Q (.fst t) V₁
  let E := sndLink B t W
  let V₂ : ChoiceVal c := fun c' ρ P => (E c' ρ P).carry false (.snd (t.subst ρ.sub)) (V c' ρ P).snd
  let C := B _ (.id _) (.fst t) (W _ (.id _) (noChoice _))
  let W₂ : ChoiceVal c := C.glue Q (.snd t) (V₂.full Q)
  have hV₁ : IsFam A.Rt (.fst t) Q.Full V₁ := by
    refine ⟨fun {c' ρ P} h => ?_, fun {c' c'' ρ P} h τ => ?_⟩
    · obtain ⟨-, y, z, e, hy, -⟩ := hV.right h
      change A.Rt _ _ _ (V c' ρ P).fst; rw [e]; exact hy
    · exact (congrArg Value.fst (hV.nat h τ)).trans (Value.res_fst _ _).symm
  have gA := hA hV₁
  have hW : IsFam A.Rt (.fst t) Q.Some W := gA.fam
  have eC : ∀ {c' : Stage S} (ρ : Map c' c),
      C.res ρ = B c' ρ (.fst (t.subst ρ.sub)) (W c' ρ (noChoice _)) := fun ρ => by
    have h := (hT.2 _ _ _ _ (hW.right (no_some (.id c)))).2.2 _ ρ
    rw [← hW.nat (no_some (.id c)), Map.subst_id] at h
    exact h.symm
  have hz : ∀ {c' : Stage S} {ρ : Map c' c} {P : c'.corners → Option (Tm S)}, Q.Full c' ρ P →
      ((E c' ρ P).res (c'.side false)).Rt c' (.id c') (.snd (t.subst ρ.sub)) (V c' ρ P).snd :=
    fun {c' ρ P} h => by
      obtain ⟨-, y, z, e, -, hz⟩ := hV.right h
      have e₁ : W c' ρ P = y := (gA.full h).trans (congrArg Value.fst e)
      refine (Rt.cast' hz (congrArg Value.snd e) ?_)
      exact (sndLink_side hT hW h.some false).trans (congrArg (B c' ρ _) e₁)
  have hV₂ : IsFam C.Rt (.snd t) Q.Full (V₂.full Q) := by
    refine ⟨fun {c' ρ P} h => ?_, fun {c' c'' ρ P} h τ => ?_⟩
    · rw [ChoiceVal.full, if_pos h, ← rt_res_id, eC]
      exact (carry_right (sndLink_good hT hW h.some) (hz h)).cast
        (sndLink_side hT hW h.some true).symm
    · rw [ChoiceVal.full, ChoiceVal.full, if_pos h, if_pos (h.res τ)]
      refine Eq.trans ?_ (carry_res (sndLink_good hT hW h.some) (hz h) τ)
      rw [sndLink_res hT hW h.some, Value.res_snd, ← hV.nat h]
      change carry _ _ (.snd (t.subst (ρ.comp τ).sub)) _ = _
      rw [Map.subst_comp]; rfl
  have hWc : A.Rt c (.id c) (.fst t) (W c (.id c) (noChoice _)) := by
    have := hW.right (no_some (.id c)); rwa [Map.subst_id] at this
  have gC : C.Glues Q (.snd t) (V₂.full Q) := hB hWc hV₂
  have hz₂ : ∀ {c' : Stage S} {ρ : Map c' c} {P : c'.corners → Option (Tm S)}, Q.Some c' ρ P →
      ((E c' ρ P).res (c'.side true)).Rt c' (.id c') (.snd (t.subst ρ.sub)) (W₂ c' ρ P) :=
    fun {c' ρ P} h => ((rt_res_id C ρ).2 (gC.fam.right h)).cast
      ((sndLink_side hT hW h true).trans (eC ρ).symm)
  refine ⟨⟨fun {c' ρ P} h => ?_, fun {c' c'' ρ P} h τ => ?_⟩, fun {c' ρ P} h => ?_,
    fun {c' c''} σ {ρ P} h => ?_⟩
  · refine ⟨(hV.right (Q.pickAt_full ρ)).has, _, _, rfl, hW.right h, ?_⟩
    exact (carry_right (sndLink_good hT hW h) (hz₂ h)).cast (sndLink_side hT hW h false).symm
  · refine congrArg₂ Value.pair (hW.nat h τ) (Eq.trans ?_
      (carry_res (sndLink_good hT hW h) (hz₂ h) τ))
    rw [sndLink_res hT hW h, ← gC.fam.nat h]
    rw [Map.subst_comp]; rfl
  · obtain ⟨-, y, z, e, -, -⟩ := hV.right h
    have e₁ : (E c' ρ P).carry true (.snd (t.subst ρ.sub)) (W₂ c' ρ P) = (V c' ρ P).snd :=
      (congrArg (carry _ _ _) ((gC.full h).trans (if_pos h))).trans
        (carry_carry (sndLink_good hT hW h.some) (hz h))
    refine (congrArg₂ Value.pair (gA.full h) e₁).trans ?_
    change ((V c' ρ P).fst).pair (V c' ρ P).snd = _
    rw [e]; rfl
  · let W' : ChoiceVal c' := (A.res σ).glue (Q.res σ.map) (.fst (t.subst σ.sub)) (V₁.res σ)
    let E' := sndLink (fun c'' τ => B c'' (σ.comp τ)) (t.subst σ.sub) W'
    have hW' : ∀ {c'' : Stage S} {ρ : Map c'' c'} {P : c''.corners → Option (Tm S)},
        Q.Some c'' (σ.comp ρ) P → W' c'' ρ P = W c'' (σ.comp ρ) P := fun h => gA.res σ h
    have hE' : ∀ {c'' : Stage S} {ρ : Map c'' c'} {P : c''.corners → Option (Tm S)},
        Q.Some c'' (σ.comp ρ) P → E' c'' ρ P = E c'' (σ.comp ρ) P := fun {c'' ρ P} h => by
      have := half_some h
      rw [Map.assoc] at this
      change B _ (σ.comp (ρ.comp _)) (.fst ((t.subst σ.sub).subst ρ.sub)) (W' _ _ _) = _
      rw [hW' this, ← Map.assoc, ← Map.subst_comp]; rfl
    have hC' : B c' (σ.comp (.id c')) (.fst (t.subst σ.sub)) (W' c' (.id c') (noChoice _)) =
        C.res σ := by
      rw [hW' (no_some _), Map.comp_id]; exact (eC σ).symm
    have hV' : ChoiceVal.full (fun c'' ρ P => (E' c'' ρ P).carry false
        (.snd ((t.subst σ.sub).subst ρ.sub)) (V.res σ c'' ρ P).snd) (Q.res σ.map) =
          (V₂.full Q).res σ := by
      funext c'' ρ P
      by_cases h : Q.Full c'' (σ.comp ρ) P
      · refine (if_pos h).trans (Eq.trans ?_ (if_pos h).symm)
        change (E' c'' ρ P).carry false (.snd ((t.subst σ.sub).subst ρ.sub)) _ = _
        rw [hE' h.some, ← Map.subst_comp]; rfl
      · exact (if_neg h).trans (if_neg h).symm
    refine congrArg₂ Value.pair (hW' h) ?_
    refine Eq.trans ?_ (congrArg₂ (fun E x => carry E true (.snd (t.subst (σ.comp ρ).sub)) x)
      (hE' h) (gC.res σ h))
    change carry (E' _ ρ P) true (.snd ((t.subst σ.sub).subst ρ.sub))
      ((B c' (σ.comp (.id c')) (.fst (t.subst σ.sub)) (W' c' (.id c') (noChoice _))).glue
        (Q.res σ.map) (.snd (t.subst σ.sub)) (ChoiceVal.full (fun c'' ρ P =>
          (E' c'' ρ P).carry false (.snd ((t.subst σ.sub).subst ρ.sub)) (V.res σ c'' ρ P).snd)
            (Q.res σ.map)) _ ρ P) = _
    rw [hC', hV', ← Map.subst_comp]; rfl

/-! ### Functions -/

theorem resP_id {c' : Stage S} (P : c'.corners → Option (Tm S)) : resP P (.id c') = P :=
  resP_var P rfl

theorem resP_comp {c₁ c₂ c₃ : Stage S} (P : c₁.corners → Option (Tm S)) (τ : Map c₂ c₁)
    (υ : Map c₃ c₂) : resP (resP P τ) υ = resP P (τ.comp υ) := funext fun k => by
  change ((P (τ.fn (υ.fn k))).map (·.subst τ.sub)).map (·.subst υ.sub) =
    (P (τ.fn (υ.fn k))).map (·.subst (τ.comp υ).sub)
  cases P (τ.fn (υ.fn k)) with
  | none => rfl
  | some p => exact congrArg some (World.Hom.subst_comp p τ.map υ.map).symm

/-- The graph of a glued function. -/
theorem glue_app {A : Code c} {B₀ : Ty S}
    {B : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Code c'} {c' c'' : Stage S} {ρ : Map c' c}
    {τ : Map c'' c'} {P : c'.corners → Option (Tm S)} {a : Tm S} {v w : Value c''} :
    ((pi A B₀ B).glue Q t V c' ρ P).App c'' τ a v w ↔
      v.shape = A.ty.valShape ∧ w.shape = B₀.valShape ∧ A.Rt c'' (ρ.comp τ) a v ∧
        w = (B c'' (ρ.comp τ) a v).glue (Q.res (ρ.comp τ).map) (.app (t.subst (ρ.comp τ).sub) a)
          (V.app (ρ.comp τ) a v) c'' (.id c'') (resP P τ) := by
  rw [glue]; exact Value.app_fn

theorem glues_pi {A : Code c} {B₀ : Ty S}
    {B : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Code c'} (hT : (pi A B₀ B).Good)
    (hB : ∀ {c' : Stage S} {ρ : Map c' c} {t x}, A.Rt c' ρ t x → ∀ {Q : Choice c'.world} {t' V},
      IsFam (B c' ρ t x).Rt t' Q.Full V → (B c' ρ t x).Glues Q t' V)
    (hV : IsFam (pi A B₀ B).Rt t Q.Full V) : (pi A B₀ B).Glues Q t V := by
  -- the values of the functions at a right argument
  have happ : ∀ {c' : Stage S} {σ : Map c' c} {a : Tm S} {v : Value c'}, A.Rt c' σ a v →
      ∀ {c'' : Stage S} {τ : Map c'' c'} {P : c''.corners → Option (Tm S)},
        Q.Full c'' (σ.comp τ) P → (V c'' (σ.comp τ) P).App c'' (.id _) (a.subst τ.sub) (v.res τ)
          (V.app σ a v c'' τ P) ∧ (B c' σ a v).Rt c'' τ
            (.app (t.subst (σ.comp τ).sub) (a.subst τ.sub)) (V.app σ a v c'' τ P) := by
    intro c' σ a v hv c'' τ P h
    have hx := hV.right h
    have hv' : A.Rt c'' ((σ.comp τ).comp (.id c'')) (a.subst τ.sub) (v.res τ) := by
      rw [Map.comp_id]; exact hT.1.mono hv τ
    obtain ⟨w, hw, r⟩ := IsFn.exists hx hv'
    have e : V.app σ a v c'' τ P = w := Value.the_eq hw fun _ h' => IsFn.unique hx h' hw
    rw [e]
    refine ⟨hw, ?_⟩
    rw [Map.comp_id, (hT.2 _ _ _ _ hv).2.2, Map.subst_id] at r
    exact (rt_res_id _ _).1 r
  have hfam : ∀ {c' : Stage S} {σ : Map c' c} {a : Tm S} {v : Value c'}, A.Rt c' σ a v →
      IsFam (B c' σ a v).Rt (.app (t.subst σ.sub) a) (Q.res σ.map).Full (V.app σ a v) := by
    intro c' σ a v hv
    refine ⟨fun {c'' τ P} h => ?_, fun {c'' c₃ τ P} h υ => ?_⟩
    · have := (happ hv h).2
      rw [Map.subst_comp] at this; exact this
    · have hx := hV.right (show Q.Full c'' (σ.comp τ) P from h)
      have h' := IsFn.res hx (happ hv h).1 υ
      have e : V c₃ (σ.comp (τ.comp υ)) (resP P υ) = (V c'' (σ.comp τ) P).res υ := by
        rw [← Map.assoc]; exact hV.nat (show Q.Full c'' (σ.comp τ) P from h) υ
      have h'' := (happ hv (Choice.Full.res (Q := Q.res σ.map) h υ)).1
      rw [e, Value.app_res, Map.comp_id, Map.subst_comp, ← Value.res_res] at h''
      exact IsFn.unique hx h'' h'
  -- the values at an argument
  let G : ∀ c' : Stage S, Map c' c → Tm S → Value c' → ChoiceVal c' := fun c' σ a v =>
    (B c' σ a v).glue (Q.res σ.map) (.app (t.subst σ.sub) a) (V.app σ a v)
  have gB : ∀ {c' : Stage S} {σ : Map c' c} {a : Tm S} {v : Value c'}, A.Rt c' σ a v →
      (B c' σ a v).Glues (Q.res σ.map) (.app (t.subst σ.sub) a) (V.app σ a v) := fun hv =>
    hB hv (hfam hv)
  have hG : ∀ {c' c'' c₃ : Stage S} {σ : Map c' c} {a : Tm S} {v : Value c'}, A.Rt c' σ a v →
      ∀ (υ : Map c'' c') (τ : Map c₃ c'') {P : c₃.corners → Option (Tm S)},
        (Q.res σ.map).Some c₃ (υ.comp τ) P →
          G c'' (σ.comp υ) (a.subst υ.sub) (v.res υ) c₃ τ P = G c' σ a v c₃ (υ.comp τ) P := by
    intro c' c'' c₃ σ a v hv υ τ P h
    refine Eq.trans ?_ ((gB hv).res υ h)
    change (B c'' (σ.comp υ) (a.subst υ.sub) (v.res υ)).glue (Q.res (σ.map.comp υ.map))
      (.app (t.subst (σ.comp υ).sub) (a.subst υ.sub)) _ c₃ τ P = _
    have e : V.app (σ.comp υ) (a.subst υ.sub) (v.res υ) = (V.app σ a v).res υ := by
      funext c₄ τ' P'
      change (V c₄ ((σ.comp υ).comp τ') P').ap ((a.subst υ.sub).subst τ'.sub)
        ((v.res υ).res τ') = (V c₄ (σ.comp (υ.comp τ')) P').ap (a.subst (υ.comp τ').sub)
          (v.res (υ.comp τ'))
      rw [Map.assoc, Map.subst_comp, Value.res_res]
    rw [(hT.2 _ _ _ _ hv).2.2, e, ← Q.res_res, Map.subst_comp]; rfl
  have some_id : ∀ {c' : Stage S} {σ : Map c' c} {P : c'.corners → Option (Tm S)}, Q.Some c' σ P →
      (Q.res σ.map).Some c' (.id c') P := fun {c' σ P} h => Choice.Part.base h
  refine ⟨⟨fun {c' ρ P} h => ?_, fun {c' c'' ρ P} h τ => ?_⟩, fun {c' ρ P} h => ?_,
    fun {c' c''} σ {ρ P} h => ?_⟩
  · have hr := hV.right (Q.pickAt_full ρ)
    refine ⟨hr.has, rfl, fun {c'' τ a v} hv => ?_, fun hw => (glue_app.1 hw).2.2.1,
      fun hw hw' => (glue_app.1 hw).2.2.2.trans (glue_app.1 hw').2.2.2.symm,
      fun {c'' c₃ τ a v w} hw υ => ?_⟩
    · have hv' : A.Rt c'' (ρ.comp τ) a v := hv
      have r := (gB hv').fam.right (some_id (h.res τ))
      rw [Map.subst_id] at r
      refine ⟨G c'' (ρ.comp τ) a v c'' (.id c'') (resP P τ), glue_app.2
        ⟨Code.Good.shape hT.1 hv', ?_, hv', rfl⟩, ?_⟩
      · have := Code.Good.shape (hT.2 _ _ _ _ hv').1 r
        exact this.trans (((congrArg _ (hT.2 _ _ _ _ hv').2.1)).trans (Exp.valShape_subst _ _))
      · rw [← Map.subst_comp]; exact r
    · obtain ⟨s₁, s₂, hv, rfl⟩ := glue_app.1 hw
      refine glue_app.2 ⟨s₁, s₂, by rw [← Map.assoc]; exact hT.1.mono hv υ, ?_⟩
      refine ((gB hv).fam.nat (some_id (h.res τ)) υ).symm.trans ?_
      rw [resP_comp, ← Map.assoc]
      have h' : Q.Some c₃ ((ρ.comp τ).comp υ) (resP P (τ.comp υ)) := by
        rw [Map.assoc]; exact h.res (τ.comp υ)
      have := hG hv υ (.id c₃) (by rw [Map.comp_id]; exact h')
      rw [Map.comp_id] at this; exact this.symm
  · refine Value.fn_ext rfl rfl fun c₃ υ a v w => ?_
    rw [Value.app_res, glue_app, glue_app, Map.assoc, resP_comp]
  · refine Value.fn_ext rfl (hV.right h).shape fun c₃ υ a v w => ?_
    have key : ∀ {v : Value c₃}, A.Rt c₃ (ρ.comp υ) a v → (V c' ρ P).App c₃ υ a v
        (G c₃ (ρ.comp υ) a v c₃ (.id c₃) (resP P υ)) := fun {v} hv => by
      have hF := h.res υ
      refine Eq.mpr (congrArg _ ((gB hv).full (show (Q.res _).Full c₃ (.id c₃) _ from fun k =>
          (hF k).imp
        fun q h => ⟨h.1, by have := h.2; rwa [← World.Hom.comp_id (ρ.comp υ).map] at this⟩))) ?_
      have := (happ (τ := .id c₃) (P := resP P υ) hv (by rw [Map.comp_id]; exact hF)).1
      rw [Map.comp_id, hV.nat h υ, Value.app_res, Map.comp_id, Map.subst_id, Value.res_id] at this
      exact this
    rw [glue_app]
    refine ⟨fun ⟨_, _, hv, e⟩ => e ▸ key hv, fun hw => ?_⟩
    have hv : A.Rt c₃ (ρ.comp υ) a v := IsFn.arg (hV.right h) hw
    have hs := (Value.App.shape hw).symm.trans (hV.right h).shape
    injection hs with s₁ s₂
    exact ⟨s₁, s₂, hv, IsFn.unique (hV.right h) hw (key hv)⟩
  · refine Value.fn_ext (s := A.ty.valShape) (t := B₀.valShape) ?_ rfl fun c₃ υ a v w => ?_
    · exact congrArg₂ ValShape.fn (by rw [ty_res, Exp.valShape_subst]) (Exp.valShape_subst _ _)
    · refine glue_app.trans (Iff.trans ?_ glue_app.symm)
      rw [ty_res, Exp.valShape_subst, Exp.valShape_subst, rt_res, Map.assoc]
      have e : ChoiceVal.app (V.res σ) (ρ.comp υ) a v = V.app (σ.comp (ρ.comp υ)) a v := by
        funext c₄ τ' P'
        change (V c₄ (σ.comp ((ρ.comp υ).comp τ')) P').ap _ _ = _
        rw [← Map.assoc]; rfl
      rw [e, ← Map.subst_comp, Q.res_res]; rfl

/-! ### The theorem -/

/-- **Descent.**  Values for one choice at each corner extend to corners without a choice. -/
theorem Good.glues {T : Code c} (hT : T.Good) : ∀ {Q : Choice c.world} {t : Tm S} {V : ChoiceVal c},
    IsFam T.Rt t Q.Full V → T.Glues Q t V := by
  induction T with
  | base => exact glues_base
  | univ => exact glues_univ
  | fam => exact glues_fam
  | nat => exact glues_nat
  | id A a b x y ih => exact glues_id hT
  | el C => exact glues_el
  | sig A B₀ B ih ih' =>
      exact glues_sig hT (ih hT.1) fun h => ih' _ _ _ _ (hT.2 _ _ _ _ h).1
  | pi A B₀ B ih ih' => exact glues_pi hT fun h => ih' _ _ _ _ (hT.2 _ _ _ _ h).1

end Code

end ComputationalPaths.DependentPath
