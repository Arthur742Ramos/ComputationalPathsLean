/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Sections
import ComputationalPaths.Path.TypeTheory.DependentPath.Stages

/-!
# Data that depend on a choice

Suppose that data at the corners depend on a choice of a term, for example of a path from a numeral
to a number, with one choice for each corner.  Then there are data without a choice that are linked
to them.  In each later world one choice is picked.  The picked choices are not restrictions of each
other, but the data at two different choices are linked, because the choice may differ from corner
to corner.  So the data for the picked choices are data in all later worlds.

* `Choice Δ`: the choices in every later world, with a picked one.
* `ChoiceFam F a K Q`: data of the point `a` for one choice at each corner.
* `ChoiceFam.glue P`: data in all later worlds, if some of the corners have a choice
  (`P k = some p`) and the others have none.  They commute strictly with restriction
  (`ChoiceFam.glue_res`).
* `Fibres.Descent F`: data in all later worlds give data, strictly naturally.
* `ChoiceFam.desc`: the data that result.  At corners with a choice they are the old ones
  (`ChoiceFam.desc_some`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath hiding Hom
open Judgement World CategoryTheory
open DependentPath (cons inst inst₂)

universe u v w

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G} {T : Ty S}
  {Δ Δ' Δ'' : World S R}

/-! ## Choices -/

/-- The choices in every world over `Δ`, with a picked one. -/
structure Choice (Δ : World S R) where
  /-- The choices. -/
  Ok : ∀ {Δ' : World S R}, World.Hom Δ' Δ → Tm S → Prop
  /-- The picked one.  It need not commute with restriction. -/
  pick : ∀ {Δ' : World S R}, World.Hom Δ' Δ → Tm S
  /-- It is a choice. -/
  pick_ok : ∀ {Δ' : World S R} (θ : World.Hom Δ' Δ), Ok θ (pick θ)
  /-- Choices can be restricted. -/
  ok_res : ∀ {Δ' Δ'' : World S R} {θ : World.Hom Δ' Δ} {p : Tm S}, Ok θ p →
    ∀ σ : World.Hom Δ'' Δ', Ok (θ.comp σ) (p.subst σ.sub)

namespace Choice

/-- Restriction. -/
def res (Q : Choice Δ) (θ : World.Hom Δ' Δ) : Choice Δ' where
  Ok σ := Q.Ok (θ.comp σ)
  pick σ := Q.pick (θ.comp σ)
  pick_ok σ := Q.pick_ok _
  ok_res h σ := by rw [← World.Hom.assoc]; exact Q.ok_res h σ

theorem res_id (Q : Choice Δ) : Q.res (.id Δ) = Q := rfl

theorem res_res (Q : Choice Δ) (θ : World.Hom Δ' Δ) (σ : World.Hom Δ'' Δ') :
    (Q.res θ).res σ = Q.res (θ.comp σ) := by
  obtain ⟨O, q, h, h'⟩ := Q
  unfold res
  congr 1
  · funext Γ τ; exact congrArg O (World.Hom.assoc θ σ τ).symm
  · funext Γ τ; exact congrArg q (World.Hom.assoc θ σ τ).symm

variable (Q : Choice Δ) {K L : Type}

/-- Some corners have a choice, and the others have none. -/
def Part (θ : World.Hom Δ' Δ) (P : K → Option (Tm S)) : Prop := ∀ k p, P k = some p → Q.Ok θ p

/-- The choices `P` in a later world.  Corners without a choice get the picked one. -/
def fill (P : K → Option (Tm S)) (θ : World.Hom Δ' Δ) (k : K) : Tm S :=
  (P k).elim (Q.pick θ) (·.subst θ.sub)

variable {Q}

theorem Part.fill {P : K → Option (Tm S)} (h : Q.Part (.id Δ) P) (θ : World.Hom Δ' Δ) (k : K) :
    Q.Ok θ (Q.fill P θ k) := by
  unfold Choice.fill
  cases e : P k with
  | none => exact Q.pick_ok θ
  | some p => exact Q.ok_res (h k p e) θ

end Choice

/-- Restriction of choices at the corners. -/
def resOpt {K L : Type} (P : K → Option (Tm S)) (σ : Nat → Tm S) (g : L → K) : L → Option (Tm S) :=
  fun l => (P (g l)).map (·.subst σ)

theorem Choice.Part.res {Q : Choice Δ} {K L : Type} {θ : World.Hom Δ' Δ} {P : K → Option (Tm S)}
    (h : Q.Part θ P) (σ : World.Hom Δ'' Δ') (g : L → K) :
    Q.Part (θ.comp σ) (resOpt P σ.sub g) := by
  intro l p e
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 e
  exact Q.ok_res (h _ _ hq) σ

/-- The same choices, seen from the later world. -/
theorem Choice.Part.base {Q : Choice Δ} {K : Type} {θ : World.Hom Δ' Δ} {P : K → Option (Tm S)}
    (h : Q.Part θ P) : (Q.res θ).Part (.id Δ') P := fun k p e => by
  have := h k p e
  rwa [← World.Hom.comp_id θ] at this

theorem Choice.fill_res {Q : Choice Δ} {K L : Type} (P : K → Option (Tm S))
    (θ : World.Hom Δ' Δ) (g : L → K) (σ : World.Hom Δ'' Δ') (l : L) :
    (Q.res θ).fill (resOpt P θ.sub g) σ l = Q.fill P (θ.comp σ) (g l) := by
  unfold Choice.fill resOpt
  cases P (g l) with
  | none => rfl
  | some p => exact (World.Hom.subst_comp p θ σ).symm

/-! ## Arrows between corners -/

variable {F : Fibres.{u, v, w} S R T}

namespace Corners

variable {K : Type} (Z : Corners F Δ K) {b : PointOf Δ T} {i j k : K} {x y z : F.Fib b}

/-- The data at a corner, as data of an equal point. -/
def objAt (h : Z.pt = b) (k : K) : F.Fib b := h ▸ Z.obj k

theorem objAt_heq (h : Z.pt = b) (k : K) : HEq (Z.obj k) (Z.objAt h k) := by subst h; rfl

theorem arr_type (h : Z.pt = b) (hx : HEq (Z.obj i) x) (hy : HEq (Z.obj j) y) :
    (Z.obj i ⟶ Z.obj j) = (x ⟶ y) := by
  subst h; obtain rfl := eq_of_heq hx; obtain rfl := eq_of_heq hy; rfl

/-- The arrow between two corners, between equal data. -/
def arr (h : Z.pt = b) (hx : HEq (Z.obj i) x) (hy : HEq (Z.obj j) y) : x ⟶ y :=
  cast (Z.arr_type h hx hy) (Z.map i j)

theorem arr_heq (h : Z.pt = b) (hx : HEq (Z.obj i) x) (hy : HEq (Z.obj j) y) :
    HEq (Z.map i j) (Z.arr h hx hy) := (cast_heq _ _).symm

variable {Z}

theorem comp_heq (h : Z.pt = b) (hx : HEq (Z.obj i) x) (hy : HEq (Z.obj j) y)
    (hz : HEq (Z.obj k) z) {m : x ⟶ y} {n : y ⟶ z} (hm : HEq (Z.map i j) m)
    (hn : HEq (Z.map j k) n) : HEq (Z.map i k) (m ≫ n) := by
  subst h; obtain rfl := eq_of_heq hx; obtain rfl := eq_of_heq hy; obtain rfl := eq_of_heq hz
  obtain rfl := eq_of_heq hm; obtain rfl := eq_of_heq hn
  exact heq_of_eq (Z.map_comp _ _ _).symm

theorem id_heq (h : Z.pt = b) (hx : HEq (Z.obj i) x) : HEq (𝟙 (Z.obj i)) (𝟙 x) := by
  subst h; obtain rfl := eq_of_heq hx; rfl

theorem res_obj_heq (h : Z.pt = b) (hx : HEq (Z.obj i) x) (θ : World.Hom Δ' Δ) (b' : PointOf Δ' T)
    (e : b'.1 = b.1.subst θ.sub) : HEq ((Z.res θ).obj i) ((F.res θ b b' e).obj x) := by
  subst h; obtain rfl := eq_of_heq hx
  exact obj_heq (Z.res_eq θ b' e) i

theorem res_map_heq (h : Z.pt = b) (hx : HEq (Z.obj i) x) (hy : HEq (Z.obj j) y) {m : x ⟶ y}
    (hm : HEq (Z.map i j) m) (θ : World.Hom Δ' Δ) (b' : PointOf Δ' T)
    (e : b'.1 = b.1.subst θ.sub) : HEq ((Z.res θ).map i j) ((F.res θ b b' e).map m) := by
  subst h; obtain rfl := eq_of_heq hx; obtain rfl := eq_of_heq hy; obtain rfl := eq_of_heq hm
  exact map_heq (Z.res_eq θ b' e) i j

end Corners

/-! ## Families of data for all choices -/

/-- Data of the point `a` in every later world, for one choice at each corner. -/
structure ChoiceFam (F : Fibres.{u, v, w} S R T) (a : PointOf Δ T) (K : Type) (Q : Choice Δ) where
  /-- The data. -/
  val : ∀ {Δ' : World S R} (θ : World.Hom Δ' Δ) {L : Type} [Nonempty L] (_ : L → K) (p : L → Tm S),
    (∀ l, Q.Ok θ (p l)) → Corners F Δ' L
  /-- They are data of the restricted point. -/
  pt : ∀ {Δ' : World S R} (θ : World.Hom Δ' Δ) {L : Type} [Nonempty L] (f : L → K) (p : L → Tm S)
    (hp : ∀ l, Q.Ok θ (p l)), (val θ f p hp).pt.1 = a.1.subst θ.sub
  /-- They commute with restriction. -/
  nat : ∀ {Δ' Δ'' : World S R} (θ : World.Hom Δ' Δ) {L L' : Type} [Nonempty L] [Nonempty L']
    (f : L → K) (p : L → Tm S) (hp : ∀ l, Q.Ok θ (p l)) (σ : World.Hom Δ'' Δ') (g : L' → L),
      ((val θ f p hp).res σ).along g = val (θ.comp σ) (f ∘ g) (fun l => (p (g l)).subst σ.sub)
        fun _ => Q.ok_res (hp _) σ

namespace ChoiceFam

variable {a : PointOf Δ T} {K : Type} {Q : Choice Δ} (U : ChoiceFam F a K Q)

/-- Restriction. -/
def res (θ : World.Hom Δ' Δ) {L : Type} (g : L → K) : ChoiceFam F (F.pt θ a) L (Q.res θ) where
  val σ _ _ f p hp := U.val (θ.comp σ) (g ∘ f) p hp
  pt σ _ _ f p hp := (U.pt _ _ _ _).trans (World.Hom.subst_comp _ _ _)
  nat σ _ _ _ _ f p hp τ g' := by
    refine (U.nat _ _ _ _ τ g').trans ?_
    exact congr_val (World.Hom.assoc _ _ _) rfl _ _
where
  congr_val {U : ChoiceFam F a K Q} {Δ' : World S R} {θ θ' : World.Hom Δ' Δ} (h : θ = θ')
      {L : Type} [Nonempty L] {f : L → K} {p p' : L → Tm S} (h' : p = p') (hp : ∀ l, Q.Ok θ (p l))
      (hp' : ∀ l, Q.Ok θ' (p' l)) : U.val θ f p hp = U.val θ' f p' hp' := by
    subst h h'; rfl

variable {U}

theorem val_congr {θ θ' : World.Hom Δ' Δ} (h : θ = θ') {L : Type} [Nonempty L] {f f' : L → K}
    (h'' : f = f') {p p' : L → Tm S} (h' : p = p') (hp : ∀ l, Q.Ok θ (p l))
    (hp' : ∀ l, Q.Ok θ' (p' l)) : U.val θ f p hp = U.val θ' f' p' hp' := by
  subst h h' h''; rfl

variable (U)

/-- The data at some of the corners. -/
theorem val_along {θ : World.Hom Δ' Δ} {L L' : Type} [Nonempty L] [Nonempty L'] (f : L → K)
    (p : L → Tm S) (hp : ∀ l, Q.Ok θ (p l)) (g : L' → L) :
    (U.val θ f p hp).along g = U.val θ (f ∘ g) (p ∘ g) fun _ => hp _ := by
  rw [← Corners.res_id (U.val θ f p hp), U.nat]
  exact val_congr (World.Hom.comp_id _) rfl (funext fun l => Exp.subst_var _) _ _

/-- Restriction to a later world. -/
theorem val_res {θ : World.Hom Δ' Δ} {L : Type} [Nonempty L] (f : L → K) (p : L → Tm S)
    (hp : ∀ l, Q.Ok θ (p l)) (σ : World.Hom Δ'' Δ') : (U.val θ f p hp).res σ =
      U.val (θ.comp σ) f (fun l => (p l).subst σ.sub) fun _ => Q.ok_res (hp _) σ :=
  U.nat θ f p hp σ _root_.id

variable [Nonempty K] {P : K → Option (Tm S)} (hP : Q.Part (.id Δ) P)

/-! ### Data in all later worlds -/

/-- The data in the later world `w`. -/
def node (w : Later a) : Corners F w.world K :=
  U.val w.map _root_.id (Q.fill P w.map) (hP.fill w.map)

theorem node_pt (w : Later a) : (U.node hP w).pt = w.pt :=
  Subtype.ext ((U.pt _ _ _ _).trans w.eq.symm)

variable {x y z : Later a} (f : x ⟶ y) (g : y ⟶ z)

omit [Nonempty K] in
include hP in
/-- The choices at `x`, restricted to `y`. -/
theorem fill_ok (k : K) : Q.Ok y.map ((Q.fill P x.map k).subst (Later.Map.map f).sub) := by
  have := Q.ok_res (hP.fill x.map k) (Later.Map.map f)
  rwa [Later.Map.eq f] at this

/-- The link from the data at `x` to those at `y`. -/
def edge : Corners F y.world (K × Bool) :=
  U.val y.map Prod.fst (fun k => bif k.2 then Q.fill P y.map k.1 else
    (Q.fill P x.map k.1).subst (Later.Map.map f).sub) (by
      rintro ⟨k, _ | _⟩
      · exact fill_ok hP f k
      · exact hP.fill y.map k)

theorem edge_pt : (U.edge hP f).pt = y.pt := Subtype.ext ((U.pt _ _ _ _).trans y.eq.symm)

theorem edge_start : (U.edge hP f).along (fun k => (k, false)) =
    (U.node hP x).res (Later.Map.map f) := by
  rw [edge, U.val_along, node, U.val_res]
  exact val_congr (Later.Map.eq f).symm rfl rfl _ _

theorem edge_end : (U.edge hP f).along (fun k => (k, true)) = U.node hP y := by
  rw [edge, U.val_along]; rfl

/-- The three links between `x`, `y` and `z`. -/
def face : Corners F z.world (K × Three) :=
  U.val z.map Prod.fst (fun k => match k.2 with
    | .mid => (Q.fill P x.map k.1).subst (Later.Map.map (f ≫ g)).sub
    | .end => (Q.fill P y.map k.1).subst (Later.Map.map g).sub
    | .far => Q.fill P z.map k.1) (by
      rintro ⟨k, _ | _ | _⟩
      · exact fill_ok hP (f ≫ g) k
      · exact fill_ok hP g k
      · exact hP.fill z.map k)

theorem face_pt : (U.face hP f g).pt = z.pt := Subtype.ext ((U.pt _ _ _ _).trans z.eq.symm)

theorem face_fst : (U.face hP f g).along (Prod.map _root_.id Three.one) =
    (U.edge hP f).res (Later.Map.map g) := by
  rw [face, U.val_along, edge, U.val_res]
  refine val_congr (Later.Map.eq g).symm rfl (funext ?_) _ _
  · rintro ⟨k, _ | _⟩
    · exact World.Hom.subst_comp _ _ _
    · rfl

theorem face_snd : (U.face hP f g).along (Prod.map _root_.id (Three.two false)) =
    U.edge hP g := by
  rw [face, U.val_along]
  exact val_congr rfl rfl (funext fun ⟨k, i⟩ => by cases i <;> rfl) _ _

theorem face_out : (U.face hP f g).along (Three.ends K) = U.edge hP (f ≫ g) := by
  rw [face, U.val_along]
  exact val_congr rfl rfl (funext fun ⟨k, i⟩ => by cases i <;> rfl) _ _

/-- The data at `x` at a corner. -/
def nodeAt (k : K) (x : Later a) : F.Fib x.pt := (U.node hP x).objAt (U.node_pt hP x) k

theorem edge_obj_start (k : K) : HEq ((U.edge hP f).obj (k, false))
    (((F.data a).step f).obj (U.nodeAt hP k x)) :=
  (Corners.obj_heq (U.edge_start hP f) k).trans
    (Corners.res_obj_heq (U.node_pt hP x) (Corners.objAt_heq _ _ _) _ _ _)

theorem edge_obj_end (k : K) : HEq ((U.edge hP f).obj (k, true)) (U.nodeAt hP k y) :=
  (Corners.obj_heq (U.edge_end hP f) k).trans (Corners.objAt_heq _ _ _)

/-- The arrow from the data at `x` to those at `y`. -/
def edgeAt (k l : K) : ((F.data a).step f).obj (U.nodeAt hP k x) ⟶ U.nodeAt hP l y :=
  (U.edge hP f).arr (U.edge_pt hP f) (U.edge_obj_start hP f k) (U.edge_obj_end hP f l)

theorem edgeAt_heq (k l : K) : HEq ((U.edge hP f).map (k, false) (l, true)) (U.edgeAt hP f k l) :=
  Corners.arr_heq _ _ _ _

/-- The arrow between two corners at `x`. -/
def sideAt (k l : K) (x : Later a) : U.nodeAt hP k x ⟶ U.nodeAt hP l x :=
  (U.node hP x).arr (U.node_pt hP x) (Corners.objAt_heq _ _ _) (Corners.objAt_heq _ _ _)

theorem sideAt_heq (k l : K) (x : Later a) : HEq ((U.node hP x).map k l) (U.sideAt hP k l x) :=
  Corners.arr_heq _ _ _ _

theorem edgeAt_comp (k l m : K) : U.edgeAt hP (f ≫ g) k m =
    eqToHom ((F.data a).step_obj rfl _) ≫ ((F.data a).step g).map (U.edgeAt hP f k l) ≫
      U.edgeAt hP g l m := by
  have e₁ := Corners.res_map_heq (U.edge_pt hP f) (U.edge_obj_start hP f k) (U.edge_obj_end hP f l)
    (U.edgeAt_heq hP f k l) (Later.Map.map g) z.pt (Later.compat a g)
  have o₁ := Corners.res_obj_heq (U.edge_pt hP f) (U.edge_obj_start hP f k)
    (Later.Map.map g) z.pt (Later.compat a g)
  have h := Corners.comp_heq (Z := U.face hP f g) (i := (k, .mid)) (j := (l, .end)) (k := (m, .far))
    (U.face_pt hP f g) (x := ((F.data a).step g).obj (((F.data a).step f).obj (U.nodeAt hP k x)))
    (y := ((F.data a).step g).obj (U.nodeAt hP l y)) (z := U.nodeAt hP m z)
    (m := ((F.data a).step g).map (U.edgeAt hP f k l)) (n := U.edgeAt hP g l m)
    ((Corners.obj_heq (U.face_fst hP f g) (k, false)).trans o₁)
    ((Corners.obj_heq (U.face_snd hP f g) (l, false)).trans (U.edge_obj_start hP g l))
    ((Corners.obj_heq (U.face_snd hP f g) (m, true)).trans (U.edge_obj_end hP g m))
    ((Corners.map_heq (U.face_fst hP f g) (k, false) (l, true)).trans e₁)
    ((Corners.map_heq (U.face_snd hP f g) (l, false) (m, true)).trans (U.edgeAt_heq hP g l m))
  refine eq_of_heq ((U.edgeAt_heq hP (f ≫ g) k m).symm.trans ?_)
  refine (Corners.map_heq (U.face_out hP f g) (k, false) (m, true)).symm.trans (h.trans ?_)
  exact (eqToHom_comp_heq _ _).symm

theorem edgeAt_side (k l m : K) : U.edgeAt hP f k l ≫ U.sideAt hP l m y = U.edgeAt hP f k m :=
  eq_of_heq ((Corners.comp_heq (Z := U.edge hP f) (i := (k, false)) (j := (l, true))
      (k := (m, true))
    (U.edge_pt hP f) (U.edge_obj_start hP f k) (U.edge_obj_end hP f l) (U.edge_obj_end hP f m)
    (U.edgeAt_heq hP f k l) ((Corners.map_heq (U.edge_end hP f) l m).trans
      (U.sideAt_heq hP l m y))).symm.trans (U.edgeAt_heq hP f k m))

theorem side_edgeAt (k l m : K) : ((F.data a).step f).map (U.sideAt hP k l x) ≫ U.edgeAt hP f l m =
    U.edgeAt hP f k m :=
  eq_of_heq ((Corners.comp_heq (Z := U.edge hP f) (i := (k, false)) (j := (l, false))
      (k := (m, true))
    (U.edge_pt hP f) (U.edge_obj_start hP f k) (U.edge_obj_start hP f l) (U.edge_obj_end hP f m)
    ((Corners.map_heq (U.edge_start hP f) k l).trans (Corners.res_map_heq (U.node_pt hP x)
      (Corners.objAt_heq _ _ _) (Corners.objAt_heq _ _ _) (U.sideAt_heq hP k l x) _ _ _))
    (U.edgeAt_heq hP f l m)).symm.trans (U.edgeAt_heq hP f k m))

theorem side_side (k l m : K) (x : Later a) : U.sideAt hP k l x ≫ U.sideAt hP l m x =
    U.sideAt hP k m x :=
  eq_of_heq ((Corners.comp_heq (Z := U.node hP x) (U.node_pt hP x) (Corners.objAt_heq _ _ _)
    (Corners.objAt_heq _ _ _) (Corners.objAt_heq _ _ _) (U.sideAt_heq hP k l x)
    (U.sideAt_heq hP l m x)).symm.trans (U.sideAt_heq hP k m x))

/-- **The data for the choices `P`, in all later worlds.** -/
def glue : Corners F.sections Δ K where
  pt := a
  obj k := (⟨U.nodeAt hP k, fun f => U.edgeAt hP f k k, fun f g => U.edgeAt_comp hP f g k k k⟩ :
    Sys.Sec (F.data a))
  map k l := Sys.Sec.mkHom (P := F.data a) (U.sideAt hP k l) fun f =>
    (U.edgeAt_side hP f k k l).trans (U.side_edgeAt hP f k l l).symm
  map_comp k l m := Sys.Sec.hom_ext (P := F.data a) fun x => U.side_side hP k l m x

omit [Nonempty K] in
theorem objAt_congr {b b' : PointOf Δ T} {D D' : Corners F Δ K} (h : D = D') (e : D.pt = b)
    (e' : D'.pt = b') (k : K) : HEq (D.objAt e k) (D'.objAt e' k) := by
  subst h e e'; rfl

/-- **The data commute strictly with restriction.** -/
theorem glue_res (θ : World.Hom Δ' Δ) {L : Type} [Nonempty L] (g : L → K)
    (hP' : (Q.res θ).Part (.id Δ') (resOpt P θ.sub g)) :
    ((U.glue hP).res θ).along g = (U.res θ g).glue hP' := by
  let r : Later (F.pt θ a) → Later a := (Later.Shift.of θ rfl).functor.obj
  have hn : ∀ w : Later (F.pt θ a), (U.res θ g).node hP' w = (U.node hP (r w)).along g :=
      fun w => by
    refine Eq.trans ?_ (U.val_along _ _ _ g).symm
    exact val_congr rfl rfl (funext fun k => Q.fill_res P θ g w.map k) _ _
  have he : ∀ {w w' : Later (F.pt θ a)} (f : w ⟶ w'), (U.res θ g).edge hP' f =
      (U.edge hP ((Later.Shift.of θ rfl).functor.map f)).along (Prod.map g _root_.id) :=
    fun {w w'} f => by
      refine Eq.trans ?_ (U.val_along _ _ _ (Prod.map g _root_.id)).symm
      refine val_congr rfl rfl (funext fun ⟨k, i⟩ => ?_) _ _
      cases i
      · exact congrArg (Exp.subst · _) (Q.fill_res P θ g w.map k)
      · exact Q.fill_res P θ g w'.map k
  have ho : ∀ (k : L) (w : Later (F.pt θ a)), HEq (U.nodeAt hP (g k) (r w))
      ((U.res θ g).nodeAt hP' k w) := fun k w =>
    objAt_congr (hn w).symm (U.node_pt hP (r w)) _ k
  have hk : ∀ k : L, (((U.glue hP).res θ).along g).obj k = ((U.res θ g).glue hP').obj k := fun k =>
    Sys.Sec.ext_heq (fun w => eq_of_heq (ho k w)) fun {w w'} f => by
      refine (U.edgeAt_heq hP _ (g k) (g k)).symm.trans
        (HEq.trans ?_ ((U.res θ g).edgeAt_heq _ f k k))
      exact (Corners.map_heq (he f) (k, false) (k, true)).symm
  refine Corners.ext' rfl (fun k => heq_of_eq (hk k)) fun k l => ?_
  refine Sys.Sec.hom_heq (hk k) (hk l) fun w => ?_
  refine (U.sideAt_heq hP _ _ (r w)).symm.trans (HEq.trans ?_ ((U.res θ g).sideAt_heq _ k l w))
  exact (Corners.map_heq (hn w) k l).symm

end ChoiceFam

/-! ## From data in all later worlds to data -/

/-- The restrictions of a datum. -/
def Fibres.diag (F : Fibres.{u, v, w} S R T) (a : PointOf Δ T) (d : F.Fib a) :
    Sys.Sec (F.data a) :=
  Sys.Sec.const Later.toFirst Later.toFirst_comp (P := F.data a) (o := Later.first a) d

/-- **Data in all later worlds give data**, in a strictly natural way. -/
structure Fibres.Descent (F : Fibres.{u, v, w} S R T) where
  /-- The datum. -/
  fn : ∀ {Δ : World S R} (a : PointOf Δ T), Sys.Sec (F.data a) ⥤ F.Fib a
  /-- It commutes with restriction. -/
  res : ∀ {Δ Δ' : World S R} (θ : World.Hom Δ' Δ) (a : PointOf Δ T) (b : PointOf Δ' T)
    (e : b.1 = a.1.subst θ.sub), F.shift (.of θ e) ⋙ fn b = fn a ⋙ F.res θ a b e
  /-- The restrictions of a datum give this datum. -/
  diag_obj : ∀ {Δ : World S R} (a : PointOf Δ T) (d : F.Fib a), (fn a).obj (F.diag a d) = d
  /-- The same for arrows. -/
  diag_map : ∀ {Δ : World S R} (a : PointOf Δ T) {d d' : F.Fib a} (m : d ⟶ d')
    (M : F.diag a d ⟶ F.diag a d'),
      (∀ w, Sys.Sec.Hom.app M w = ((F.data a).step (Later.toFirst w)).map m) →
      HEq ((fn a).map M) m

theorem Fibres.Descent.diag_heq (D : F.Descent) {a : PointOf Δ T} {s s' : Sys.Sec (F.data a)}
    {d d' : F.Fib a} (hs : s = F.diag a d) (hs' : s' = F.diag a d') (M : s ⟶ s') (m : d ⟶ d')
    (h : ∀ w, HEq (Sys.Sec.Hom.app M w) (((F.data a).step (Later.toFirst w)).map m)) :
    HEq ((D.fn a).map M) m := by
  subst hs hs'; exact D.diag_map a m M fun w => eq_of_heq (h w)

namespace ChoiceFam

variable {a : PointOf Δ T} {K : Type} {Q : Choice Δ} (U : ChoiceFam F a K Q) (D : F.Descent)
  [Nonempty K] {P : K → Option (Tm S)} (hP : Q.Part (.id Δ) P)

theorem map_heq {C C' : Type*} [Category C] [Category C'] {E E' : C ⥤ C'} (h : E = E') {x y : C}
    (m : x ⟶ y) : HEq (E.map m) (E'.map m) := by subst h; rfl

theorem eqToHom_heq_id {C : Type*} [Category C] {x y : C} (h : x = y) : HEq (eqToHom h) (𝟙 y) := by
  subst h; rfl

theorem eq_eqToHom {C : Type*} [Category C] {x y : C} (h : x = y) {m : x ⟶ y} (e : HEq m (𝟙 y)) :
    m = eqToHom h := by subst h; exact eq_of_heq e

/-- Data in all later worlds at the corners give data at the corners. -/
def _root_.ComputationalPaths.DependentPath.Corners.descend (E : Corners F.sections Δ K)
    (D : F.Descent) : Corners F Δ K where
  pt := E.pt
  obj k := (D.fn E.pt).obj (E.obj k)
  map k l := (D.fn E.pt).map (E.map k l)
  map_comp k l m := ((D.fn E.pt).map_comp _ _).symm.trans (congrArg _ (E.map_comp k l m))

/-- **The data for the choices `P`.** -/
def desc : Corners F Δ K := (U.glue hP).descend D

/-- They commute strictly with restriction. -/
theorem desc_res (θ : World.Hom Δ' Δ) {L : Type} [Nonempty L] (g : L → K)
    (hP' : (Q.res θ).Part (.id Δ') (resOpt P θ.sub g)) :
    ((U.desc D hP).res θ).along g = (U.res θ g).desc D hP' := by
  have h := D.res θ a (F.pt θ a) rfl
  have h₁ : ((U.desc D hP).res θ).along g =
      (((U.glue hP).res θ).along g).descend D := by
    refine Corners.ext' rfl (fun k => heq_of_eq ?_) fun k l => ?_
    · exact (Functor.congr_obj h ((U.glue hP).obj (g k))).symm
    · exact (map_heq h ((U.glue hP).map (g k) (g l))).symm
  exact h₁.trans (congrArg (fun E : Corners F.sections Δ' L => E.descend D) (U.glue_res hP θ g hP'))

theorem desc_pt : (U.desc D hP).pt = a := rfl

/-- **If every corner has a choice, then these are the old data.** -/
theorem desc_some (p : K → Tm S) (hp : ∀ k, Q.Ok (.id Δ) (p k))
    (hP : Q.Part (.id Δ) fun k => some (p k)) :
    U.desc D hP = U.val (.id Δ) _root_.id p hp := by
  let E := U.val (.id Δ) _root_.id p hp
  have ea : E.pt = a := Subtype.ext ((U.pt _ _ _ _).trans (Exp.subst_var _))
  have hn : ∀ w : Later a, U.node hP w = E.res w.map := fun w =>
    (U.val_res (θ := .id Δ) _root_.id p hp w.map).symm
  have hob : ∀ (k : K) (w : Later a), U.nodeAt hP k w =
      ((F.data a).step (Later.toFirst w)).obj (E.objAt ea k) := fun k w =>
    eq_of_heq ((Corners.objAt_heq _ _ _).symm.trans ((Corners.obj_heq (hn w) k).trans
      (Corners.res_obj_heq ea (Corners.objAt_heq _ _ _) _ _ _)))
  have he : ∀ {x y : Later a} (f : x ⟶ y), U.edge hP f = (U.node hP y).along Prod.fst :=
    fun {x y} f => by
      refine Eq.trans ?_ (U.val_along _ _ _ Prod.fst).symm
      refine val_congr rfl rfl (funext fun ⟨k, i⟩ => ?_) _ _
      cases i
      · refine (World.Hom.subst_comp (p k) _ _).symm.trans ?_
        exact congrArg (fun θ => (p k).subst θ.sub) (Later.Map.eq f)
      · rfl
  have hs : ∀ k : K, (U.glue hP).obj k = F.diag a (E.objAt ea k) := fun k => by
    refine Sys.Sec.ext_heq (hob k) fun {x y} f => ?_
    refine (U.edgeAt_heq hP f k k).symm.trans
      ((Corners.map_heq (he f) (k, false) (k, true)).trans ?_)
    refine (heq_of_eq ((U.node hP y).map_self k)).trans ?_
    refine (Corners.id_heq (U.node_pt hP y)
      ((Corners.objAt_heq _ (U.node_pt hP y) k).trans (heq_of_eq (hob k y)))).trans ?_
    exact (eqToHom_heq_id (C := F.Fib y.pt)
      ((F.data a).step_obj (Later.toFirst_comp f) _).symm).symm
  refine Corners.ext' ea.symm (fun k => ?_) fun k l => ?_
  · refine (heq_of_eq ((congrArg (D.fn a).obj (hs k)).trans (D.diag_obj a _))).trans ?_
    exact (Corners.objAt_heq E ea k).symm
  · have ex := Corners.objAt_heq E ea k
    have ey := Corners.objAt_heq E ea l
    refine (D.diag_heq (hs k) (hs l) ((U.glue hP).map k l) (E.arr ea ex ey) fun w => ?_).trans
      (Corners.arr_heq E ea ex ey).symm
    refine (U.sideAt_heq hP k l w).symm.trans ((Corners.map_heq (hn w) k l).trans ?_)
    exact Corners.res_map_heq ea ex ey (Corners.arr_heq E ea ex ey) _ _ _

end ChoiceFam

end ComputationalPaths.DependentPath
