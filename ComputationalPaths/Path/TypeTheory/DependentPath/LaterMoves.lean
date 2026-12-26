/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.BaseMoves

/-!
# Moving data along a path, in all later worlds

`BaseMoves.lean` moves the data of one world.  Here a path `q` from `a` to `b` moves the data of `b`
in all later worlds to data of `a`: in each later world with the restricted path.

* `Spot.push q`: this functor.  It is full and faithful.
* `Spot.unit`, `Spot.assoc`, `Spot.cell`: the laws of this operation, as natural arrows.
* `Spot.push_res`, `Spot.unit_res`, `Spot.assoc_res`, `Spot.cell_res`: all this commutes with maps
  of worlds.
-/

namespace ComputationalPaths.DependentPath

open TypedPath hiding Hom
open Judgement World TwoComplex CategoryTheory Bicategory

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {Δ Δ' : World S X.rel}

/-! ## Data of equal points -/

namespace World.Data

variable {a b b' d d' : PointOf Δ .base}

theorem push_obj_heq (hb : b = b') {q : PathOf a b} {q' : PathOf a b'} (hq : q.1 = q'.1)
    {x : Δ.Data b} {x' : Δ.Data b'} (hx : HEq x x') : (push q).obj x = (push q').obj x' := by
  subst hb; obtain rfl : q = q' := Subtype.ext hq; obtain rfl := eq_of_heq hx; rfl

theorem push_map_heq (hb : b = b') {q : PathOf a b} {q' : PathOf a b'} (hq : q.1 = q'.1)
    {x y : Δ.Data b} {x' y' : Δ.Data b'} (hx : HEq x x') (hy : HEq y y') {f : x ⟶ y} {f' : x' ⟶ y'}
    (hf : HEq f f') : HEq ((push q).map f) ((push q').map f') := by
  subst hb; obtain rfl : q = q' := Subtype.ext hq
  obtain rfl := eq_of_heq hx; obtain rfl := eq_of_heq hy; obtain rfl := eq_of_heq hf; rfl

theorem cellArr_heq (hb : b = b') {q r : PathOf a b} {q' r' : PathOf a b'} (hq : q.1 = q'.1)
    (hr : r.1 = r'.1) {t : q ⟶ r} {t' : q' ⟶ r'} (ht : HEq t t') {x : Δ.Data b} {x' : Δ.Data b'}
    (hx : HEq x x') : HEq (cellArr t x) (cellArr t' x') := by
  subst hb; obtain rfl : q = q' := Subtype.ext hq; obtain rfl : r = r' := Subtype.ext hr
  obtain rfl := eq_of_heq hx; obtain rfl := eq_of_heq ht; rfl

theorem assocArr_heq (hb : b = b') (hd : d = d') {p : PathOf a b} {p' : PathOf a b'}
    (hp : p.1 = p'.1) {q : PathOf b d} {q' : PathOf b' d'} (hq : q.1 = q'.1) {x : Δ.Data d}
    {x' : Δ.Data d'} (hx : HEq x x') : HEq (assocArr p q x) (assocArr p' q' x') := by
  subst hb hd; obtain rfl : q = q' := Subtype.ext hq; obtain rfl : p = p' := Subtype.ext hp
  obtain rfl := eq_of_heq hx; rfl

end World.Data

theorem Cell.on_on {Δ'' : World S X.rel} {θ : World.Hom Δ' Δ} {ρ : World.Hom Δ'' Δ'}
    {τ : World.Hom Δ'' Δ} (h : θ.comp ρ = τ)
    {a b : PointOf Δ .base} {a' b' : PointOf Δ' .base} {a₁ b₁ b₂ : PointOf Δ'' .base}
    {q r : PathOf a b} {q' r' : PathOf a' b'} {q₁ r₁ : PathOf a₁ b₁} {q₂ r₂ : PathOf a₁ b₂}
    (ea : a'.1 = a.1.subst θ.sub) (eb : b'.1 = b.1.subst θ.sub) (hq : q'.1 = q.1.subst θ.sub)
    (hr : r'.1 = r.1.subst θ.sub) (ea₁ : a₁.1 = a'.1.subst ρ.sub) (eb₁ : b₁.1 = b'.1.subst ρ.sub)
    (hq₁ : q₁.1 = q'.1.subst ρ.sub) (hr₁ : r₁.1 = r'.1.subst ρ.sub)
    (ea₂ : a₁.1 = a.1.subst τ.sub) (eb₂ : b₂.1 = b.1.subst τ.sub)
    (hq₂ : q₂.1 = q.1.subst τ.sub) (hr₂ : r₂.1 = r.1.subst τ.sub) (t : q ⟶ r) :
    HEq (Cell.on ea₂ eb₂ hq₂ hr₂ t) (Cell.on ea₁ eb₁ hq₁ hr₁ (Cell.on ea eb hq hr t)) := by
  subst h
  obtain rfl : b₁ = b₂ := Subtype.ext (by rw [eb₁, eb, eb₂, ← World.Hom.subst_comp])
  obtain rfl : q₁ = q₂ := Subtype.ext (by rw [hq₁, hq, hq₂, ← World.Hom.subst_comp])
  obtain rfl : r₁ = r₂ := Subtype.ext (by rw [hr₁, hr, hr₂, ← World.Hom.subst_comp])
  induction t using Cell.ind with | _ s hs =>
    exact heq_of_eq (Cell.mk_congr (World.Hom.subst_comp s θ ρ))

/-- An equation between composites, up to equality of the objects. -/
theorem comp_eq_of_heq {C : Type*} [Category C] {a b c d a' b' c' d' : C} {f : a ⟶ b} {g : b ⟶ d}
    {k : a ⟶ c} {l : c ⟶ d} {f' : a' ⟶ b'} {g' : b' ⟶ d'} {k' : a' ⟶ c'} {l' : c' ⟶ d'}
    (h : f' ≫ g' = k' ≫ l') (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (hf : HEq f f') (hg : HEq g g') (hk : HEq k k') (hl : HEq l l') : f ≫ g = k ≫ l := by
  subst ha hb hc hd
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hk
  obtain rfl := eq_of_heq hl
  exact h

theorem comp_eqToHom_heq {C : Type*} [Category C] {a b c : C} (h : b = c) (m : a ⟶ b) :
    HEq (m ≫ eqToHom h) m := by subst h; simp

theorem map_comp_eqToHom_heq {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {a b c : C}
    (h : b = c) (m : a ⟶ b) : HEq (F.map (m ≫ eqToHom h)) (F.map m) := by subst h; simp

theorem comp_heq_of_heq {C : Type*} [Category C] {a b c a' b' c' : C} {f : a ⟶ b} {g : b ⟶ c}
    {f' : a' ⟶ b'} {g' : b' ⟶ c'} (ha : a = a') (hb : b = b')
    (hc : c = c') (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ g) (f' ≫ g') := by
  subst ha hb hc; obtain rfl := eq_of_heq hf; obtain rfl := eq_of_heq hg; rfl

theorem eqToHom_comp_heq {C : Type*} [Category C] {a b c : C} (h : a = b) (m : b ⟶ c) :
    HEq (eqToHom h ≫ m) m := by subst h; simp

/-! ## The data of a point in all later worlds -/

namespace Later

variable {a b d : PointOf Δ .base}

/-- Later worlds are given by a map: the restricted point is determined. -/
theorem cases {motive : Later a → Prop}
    (h : ∀ (Γ : World S X.rel) (m : World.Hom Γ Δ), motive ⟨Γ, m, bpt m a, rfl⟩) (x : Later a) :
    motive x := by
  obtain ⟨Γ, m, p, e⟩ := x
  obtain rfl : p = bpt m a := Subtype.ext e
  exact h Γ m

/-- The same for a map of later worlds. -/
theorem cases₂ {motive : ∀ {x y : Later a}, (x ⟶ y) → Prop}
    (h : ∀ {Γ Γ' : World S X.rel} {m : World.Hom Γ Δ} {m' : World.Hom Γ' Δ}
      (f : (⟨Γ, m, bpt m a, rfl⟩ : Later a) ⟶ ⟨Γ', m', bpt m' a, rfl⟩), motive f)
    {x y : Later a} (f : x ⟶ y) : motive f := by
  obtain ⟨Γ, m, p, e⟩ := x
  obtain ⟨Γ', m', p', e'⟩ := y
  obtain rfl : p = bpt m a := Subtype.ext e
  obtain rfl : p' = bpt m' a := Subtype.ext e'
  exact h f

/-- A later world for the point `a` is one for the point `b`. -/
def turn (a b : PointOf Δ .base) : Later a ⥤ Later b where
  obj x := ⟨x.world, x.map, bpt x.map b, rfl⟩
  map {x y} f := ⟨Map.map (x := x) (y := y) f, Map.eq (x := x) (y := y) f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem turn_self (x : Later a) : (turn a a).obj x = x :=
  ext' rfl HEq.rfl

/-- The restricted path. -/
def path (x : Later a) (q : PathOf a b) : PathOf x.pt (bpt x.map b) :=
  ⟨q.1.subst x.map.sub, by
    have := q.2.sub x.map
    have e : (Exp.id .base a.1 b.1).subst x.map.sub = .id .base x.pt.1 (b.1.subst x.map.sub) :=
      congrArg (fun t => Exp.id .base t (b.1.subst x.map.sub)) x.eq.symm
    exact e.subst (motive := x.world.Has _) this⟩

theorem path_res {x y : Later a} (f : x ⟶ y) (q : PathOf a b) : (y.path q).1 =
    (x.path q).1.subst (Map.map (x := x) (y := y) f).sub :=
  (congrArg (fun θ : World.Hom y.world Δ => q.1.subst θ.sub)
    (Map.eq (x := x) (y := y) f).symm).trans
    (World.Hom.subst_comp _ _ _)

theorem path_comp (x : Later a) (p : PathOf a b) (q : PathOf b d) :
    ((x.path p).comp (((turn a b).obj x).path q)).1 = (x.path (p.comp q)).1 :=
  (congrArg (fun t => Tm.trans .base t _ _ _ _) x.eq).trans
    (Tm.trans_subst (S := S) .base a.1 b.1 d.1 p.1 q.1 x.map.sub).symm

/-- The restricted path between paths. -/
def cell (x : Later a) {q r : PathOf a b} : (q ⟶ r) → (x.path q ⟶ x.path r) :=
  Cell.on x.eq rfl rfl rfl

end Later

/-- Data of the point `a` of the base in all later worlds. -/
abbrev World.Spot (Δ : World S X.rel) (a : PointOf Δ .base) : Type u := (baseData S).Fib a

namespace Spot

open World (Data)

variable {a b d : PointOf Δ .base}

/-- The moves along the restrictions of `q`. -/
noncomputable def moves (q : PathOf a b) :
    (((rawBase S).data b).comap (Later.turn a b)).Mor ((rawBase S).data a) where
  app x := Data.push (x.path q)
  nat f := raw_push (Later.compat a f) (Later.compat b ((Later.turn a b).map f))
    (Later.path_res f q)

/-- **Moving data along a path, in all later worlds.** -/
noncomputable def push (q : PathOf a b) : Δ.Spot b ⥤ Δ.Spot a :=
  Sys.Sec.comap (P := (rawBase S).data b) (Later.turn a b) ⋙ Sys.Sec.push (moves q)

theorem push_map_app (q : PathOf a b) (s : Δ.Spot b) {x y : Later a} (f : x ⟶ y) :
    HEq (((push q).obj s).map f) ((Data.push (y.path q)).map (s.map ((Later.turn a b).map f))) :=
  eqToHom_comp_heq _ _

theorem push_faithful (q : PathOf a b) : (push (S := S) q).Faithful := by
  have h₁ : (Sys.Sec.comap (P := (rawBase S).data b) (Later.turn a b)).Faithful :=
    Sys.Sec.comap_faithful _ fun x => ⟨(Later.turn b a).obj x, Later.turn_self x⟩
  have h₂ : (Sys.Sec.push (moves q)).Faithful :=
    Sys.Sec.push_faithful _ fun x => Under.push_faithful (F := x.world.reading) (x.path q)
  exact @Functor.Faithful.comp _ _ _ _ _ _ _ _ h₁ h₂

theorem push_full (q : PathOf a b) : (push (S := S) q).Full := by
  have h₁ : (Sys.Sec.comap (P := (rawBase S).data b) (Later.turn a b)).Full :=
    Sys.Sec.comap_full _ (Later.turn b a) Later.turn_self (Later.cases₂ (motive := fun f =>
      HEq ((Later.turn a b).map ((Later.turn b a).map f)) f) fun _ => HEq.rfl) Later.turn_self
  have h₂ : (Sys.Sec.push (moves q)).Full :=
    Sys.Sec.push_full _ (fun x => Under.push_faithful (F := x.world.reading) (x.path q))
      fun x => Under.push_full (F := x.world.reading) (x.path q)
  exact @Functor.Full.comp _ _ _ _ _ _ _ _ h₁ h₂

/-! ## The laws -/

/-- Moving data along two paths with a path between them. -/
noncomputable def cell {q r : PathOf a b} (t : q ⟶ r) (s : Δ.Spot b) :
    (push q).obj s ⟶ (push r).obj s :=
  Sys.Sec.mkHom (fun x => Data.cellArr (x.cell t)
    (s.obj ((Later.turn a b).obj x))) fun {x y} f => by
    have ea := Later.compat a f
    have eb := Later.compat b ((Later.turn a b).map f)
    refine comp_eq_of_heq (Under.ofCell_right (F := y.world.reading) (y.cell t)
      (s.map ((Later.turn a b).map f))) ?_ rfl ?_ rfl (push_map_app q s f) HEq.rfl ?_
      (push_map_app r s f)
    · exact raw_push_obj ea eb (Later.path_res f q) _
    · exact raw_push_obj ea eb (Later.path_res f r) _
    · refine (raw_cell ea eb (Later.path_res f q) (Later.path_res f r) (x.cell t) _).trans ?_
      exact heq_of_eq (congrArg (Data.cellArr · _) (eq_of_heq
        (Cell.on_on (Later.Map.eq f) _ _ _ _ ea eb _ _ _ _ _ _ t)).symm)

/-- Moving data along two paths, and along their composite. -/
noncomputable def assoc (p : PathOf a b) (q : PathOf b d) (s : Δ.Spot d) :
    (push p).obj ((push q).obj s) ⟶ (push (p.comp q)).obj s :=
  Sys.Sec.mkHom (fun x => Data.assocArr (x.path p) (((Later.turn a b).obj x).path q)
      (s.obj ((Later.turn a d).obj x)) ≫ eqToHom (Data.push_obj_heq rfl
        (x.path_comp p q) HEq.rfl)) fun {x y} f => by
    have ea := Later.compat a f
    have eb := Later.compat b ((Later.turn a b).map f)
    have ed := Later.compat d ((Later.turn a d).map f)
    have ep := Later.path_res f p
    have eq := Later.path_res ((Later.turn a b).map f) q
    refine comp_eq_of_heq (Under.ofCell_assoc (F := y.world.reading) (a := y.pt)
      (b := bpt y.map b) (c := bpt y.map d) (y.path p) (((Later.turn a b).obj y).path q)
      (s.map ((Later.turn a d).map f))) ?_ rfl ?_ ?_ ?_ (comp_eqToHom_heq _ _) ?_ ?_
    · exact (raw_push_obj ea eb ep _).trans (congrArg _ (raw_push_obj eb ed eq _))
    · exact (raw_push_obj ea ed (Later.path_res f (p.comp q)) _).trans
        (Data.push_obj_heq rfl (y.path_comp p q).symm HEq.rfl)
    · exact Data.push_obj_heq rfl (y.path_comp p q).symm HEq.rfl
    · exact (push_map_app p _ f).trans (Data.push_map_heq rfl rfl
        (heq_of_eq (raw_push_obj eb ed eq _)) HEq.rfl (push_map_app q s _))
    · exact (map_comp_eqToHom_heq _ _ _).trans (raw_assoc ea eb ed ep eq _)
    · exact (push_map_app (p.comp q) s f).trans
        (Data.push_map_heq rfl (y.path_comp p q).symm HEq.rfl HEq.rfl HEq.rfl)

theorem unit_eq (s : Δ.Spot a) (x : Later a) : (Data.push (.one x.pt)).obj (s.obj x) =
    (Data.push (x.path (.one a))).obj (s.obj ((Later.turn a a).obj x)) :=
  x.cases (motive := fun x => (Data.push (.one x.pt)).obj (s.obj x) =
    (Data.push (x.path (.one a))).obj (s.obj ((Later.turn a a).obj x))) fun _ _ => rfl

/-- Moving data along the trivial path. -/
noncomputable def unit (s : Δ.Spot a) : s ⟶ (push (.one a)).obj s :=
  Sys.Sec.mkHom (fun x => Data.unitArr (s.obj x) ≫ eqToHom (unit_eq s x)) fun {x y} f => by
    have ea := Later.compat a f
    refine comp_eq_of_heq (Under.ofCell_unit (F := y.world.reading) (s.map f)) rfl rfl ?_
      (unit_eq s y).symm HEq.rfl (comp_eqToHom_heq _ _) ?_ ?_
    · exact (congrArg _ (unit_eq s x).symm).trans
        (raw_push_obj ea ea (congrArg Exp.refl ea) (s.obj x))
    · exact (map_comp_eqToHom_heq _ _ _).trans (raw_unit ea _)
    · refine (push_map_app (.one a) s f).trans ?_
      exact Later.cases₂ (motive := fun {x y} f => HEq ((Data.push (y.path (.one a))).map
        (s.map ((Later.turn a a).map f))) ((Data.push (.one y.pt)).map (s.map f)))
        (fun _ => HEq.rfl) f

theorem unit_app (s : Δ.Spot a) {Γ : World S X.rel} (m : World.Hom Γ Δ) :
    (unit s).app ⟨Γ, m, bpt m a, rfl⟩ = Data.unitArr (s.obj ⟨Γ, m, bpt m a, rfl⟩) :=
  eq_of_heq (comp_eqToHom_heq _ _)

theorem unit_heq (s : Δ.Spot a) (x : Later a) :
    HEq ((unit s).app x) (Data.unitArr (s.obj x)) := comp_eqToHom_heq _ _

theorem assoc_app (p : PathOf a b) (q : PathOf b d) (s : Δ.Spot d) (x : Later a) :
    HEq ((assoc p q s).app x) (Data.assocArr (x.path p) (((Later.turn a b).obj x).path q)
      (s.obj ((Later.turn a d).obj x))) := comp_eqToHom_heq _ _

theorem unit_nat {s s' : Δ.Spot a} (m : s ⟶ s') : m ≫ unit s' = unit s ≫ (push (.one a)).map m :=
  Sys.Sec.hom_ext fun x => x.cases (motive := fun x => m.app x ≫ (unit s').app x =
    (unit s).app x ≫ ((push (.one a)).map m).app x) fun Γ m₀ => by
      rw [unit_app, unit_app]
      exact Under.ofCell_unit (F := Γ.reading) (m.app ⟨Γ, m₀, bpt m₀ a, rfl⟩)

theorem assoc_nat (p : PathOf a b) (q : PathOf b d) {s s' : Δ.Spot d} (m : s ⟶ s') :
    (push p).map ((push q).map m) ≫ assoc p q s' = assoc p q s ≫ (push (p.comp q)).map m :=
  Sys.Sec.hom_ext fun x => comp_eq_of_heq (Under.ofCell_assoc (F := x.world.reading) (a := x.pt)
    (b := bpt x.map b) (c := bpt x.map d) (x.path p) (((Later.turn a b).obj x).path q)
      (m.app ((Later.turn a d).obj x))) rfl rfl
        (Data.push_obj_heq rfl (x.path_comp p q).symm HEq.rfl)
        (Data.push_obj_heq rfl (x.path_comp p q).symm HEq.rfl) HEq.rfl (assoc_app p q s' x)
        (assoc_app p q s x) (Data.push_map_heq rfl (x.path_comp p q).symm HEq.rfl HEq.rfl HEq.rfl)

theorem cell_nat {q r : PathOf a b} (t : q ⟶ r) {s s' : Δ.Spot b} (m : s ⟶ s') :
    (push q).map m ≫ cell t s' = cell t s ≫ (push r).map m :=
  Sys.Sec.hom_ext fun x => Under.ofCell_right (F := x.world.reading) (x.cell t)
    (m.app ((Later.turn a b).obj x))

theorem cell_id (q : PathOf a b) (s : Δ.Spot b) : cell (𝟙 q) s = 𝟙 _ :=
  Sys.Sec.hom_ext fun x => by
    have h : x.cell (𝟙 q) = 𝟙 (x.path q) := Cell.on_id _ _ _
    exact (congrArg (Data.cellArr · _) h).trans ((congrArg (Under.ofCell (F := x.world.reading))
      (Cell.right_one _ _)).trans (Under.ofCell_id _))

theorem cell_comp {q r r' : PathOf a b} (t : q ⟶ r) (t' : r ⟶ r') (s : Δ.Spot b) :
    cell t s ≫ cell t' s = cell (t ≫ t') s :=
  Sys.Sec.hom_ext fun x => by
    have h : x.cell (t ≫ t') = x.cell t ≫ x.cell t' := Cell.on_comp _ _ _ _ _ _ _
    refine Eq.trans ?_ (congrArg (Data.cellArr · _) h).symm
    exact ((congrArg (Under.ofCell (F := x.world.reading)) (Cell.right_comp _ _ _)).trans
      (Under.ofCell_comp (F := x.world.reading) _ _)).symm

/-- The trivial path at the end of `p` can be left out. -/
theorem unit_assoc (p : PathOf a b) (s : Δ.Spot b) :
    (push p).map (unit s) ≫ assoc p (.one b) s = cell (CategoryTheory.inv (Cell.runit p)) s := by
  refine Sys.Sec.hom_ext fun x => ?_
  let z := (Later.turn a b).obj x
  let d : x.world.Data z.pt := s.obj z
  have law : (Data.push (x.path p)).map (Data.unitArr d) ≫ Data.assocArr (x.path p) (.one z.pt) d =
      Data.cellArr (CategoryTheory.inv (Cell.runit (x.path p))) d := by
    refine (congrArg (· ≫ _) (Under.push_ofCell (F := x.world.reading) (x.path p) _)).trans
      ((Under.ofCell_comp (F := x.world.reading) _ _).symm.trans (congrArg _ ?_))
    exact triangle_assoc_comp_left_inv (B := PointOf x.world .base) (x.path p) d.arrow
  refine eq_of_heq (HEq.trans ?_ ((heq_of_eq law).trans ?_))
  · refine comp_heq_of_heq rfl rfl (Data.push_obj_heq rfl (x.path_comp p (.one b)).symm HEq.rfl)
      (heq_of_eq (congrArg (Data.push (x.path p)).map (unit_app s x.map))) ?_
    exact assoc_app p (.one b) s x
  · exact Data.cellArr_heq rfl rfl (x.path_comp p (.one b))
      (Cell.on_inv_runit x.eq rfl rfl rfl).symm
      HEq.rfl

/-! ## Restriction -/

section Restrict

variable {θ : World.Hom Δ' Δ} {a' b' d' : PointOf Δ' .base} (ea : a'.1 = a.1.subst θ.sub)
  (eb : b'.1 = b.1.subst θ.sub) (ed : d'.1 = d.1.subst θ.sub)

/-- Restriction of data of the base. -/
noncomputable abbrev res (ea : a'.1 = a.1.subst θ.sub) : Δ.Spot a ⥤ Δ'.Spot a' :=
  (baseData S).res θ a a' ea

/-- A later world of the restricted point, as a later world of the point. -/
abbrev up (ea : a'.1 = a.1.subst θ.sub) : Later a' ⥤ Later a := (Later.Shift.of θ ea).functor

theorem up_turn : up ea ⋙ Later.turn a b = Later.turn a' b' ⋙ up eb :=
  Later.functor_ext (fun _ => rfl) (fun _ => HEq.rfl) fun _ => HEq.rfl

include eb in
theorem pt_up (x : Later a') : bpt ((up ea).obj x).map b = bpt x.map b' :=
  Subtype.ext ((World.Hom.subst_comp _ _ _).trans (congrArg (Exp.subst · _) eb.symm))

theorem path_up {q : PathOf a b} {q' : PathOf a' b'} (hq : q'.1 = q.1.subst θ.sub) (x : Later a') :
    (((up ea).obj x).path q).1 = (x.path q').1 :=
  (World.Hom.subst_comp _ _ _).trans (congrArg (Exp.subst · _) hq.symm)

theorem obj_up (s : Δ.Spot b) (x : Later a') : HEq (s.obj ((Later.turn a b).obj ((up ea).obj x)))
    (s.obj ((up eb).obj ((Later.turn a' b').obj x))) := by
  have h := up_turn ea eb
  change HEq (s.obj ((up ea ⋙ Later.turn a b).obj x)) (s.obj ((Later.turn a' b' ⋙ up eb).obj x))
  rw [h]

theorem map_up (s : Δ.Spot b) {x y : Later a'} (f : x ⟶ y) :
    HEq (s.map ((Later.turn a b).map ((up ea).map f)))
      (s.map ((up eb).map ((Later.turn a' b').map f))) := by
  have h := up_turn ea eb
  change HEq (s.map ((up ea ⋙ Later.turn a b).map f)) (s.map ((Later.turn a' b' ⋙ up eb).map f))
  rw [h]

theorem step_up (s : Δ.Spot b) {x y : Later a'} (f : x ⟶ y) :
    HEq ((((rawBase S).data b).step ((Later.turn a b).map ((up ea).map f))).obj
        (s.obj ((Later.turn a b).obj ((up ea).obj x))))
      ((((rawBase S).data b).step ((up eb).map ((Later.turn a' b').map f))).obj
        (s.obj ((up eb).obj ((Later.turn a' b').obj x)))) := by
  have h := up_turn ea eb
  change HEq ((((rawBase S).data b).step ((up ea ⋙ Later.turn a b).map f)).obj
    (s.obj ((up ea ⋙ Later.turn a b).obj x))) ((((rawBase S).data b).step
      ((Later.turn a' b' ⋙ up eb).map f)).obj (s.obj ((Later.turn a' b' ⋙ up eb).obj x)))
  rw [h]

theorem app_up {s s' : Δ.Spot b} (m : s ⟶ s') (x : Later a') :
    HEq (m.app ((Later.turn a b).obj ((up ea).obj x)))
      (m.app ((up eb).obj ((Later.turn a' b').obj x))) := by
  have h := up_turn ea eb
  change HEq (m.app ((up ea ⋙ Later.turn a b).obj x)) (m.app ((Later.turn a' b' ⋙ up eb).obj x))
  rw [h]

include ea eb in
theorem push_res_obj {q : PathOf a b} {q' : PathOf a' b'} (hq : q'.1 = q.1.subst θ.sub)
    (s : Δ.Spot b) : (res ea).obj ((push q).obj s) = (push q').obj ((res eb).obj s) :=
  Sys.Sec.ext_heq (fun x => Data.push_obj_heq (pt_up ea eb x) (path_up ea hq x) (obj_up ea eb s x))
    fun {x y} f => by
      refine (push_map_app q s ((up ea).map f)).trans (HEq.trans ?_
        (push_map_app q' ((res eb).obj s) f).symm)
      refine Data.push_map_heq (pt_up ea eb y) (path_up ea hq y) (step_up ea eb s f)
        (obj_up ea eb s y) (map_up ea eb s f)

theorem push_res {q : PathOf a b} {q' : PathOf a' b'} (hq : q'.1 = q.1.subst θ.sub)
    {s s' : Δ.Spot b} (m : s ⟶ s') : HEq ((res ea).map ((push q).map m))
      ((push q').map ((res eb).map m)) := by
  refine Sys.Sec.hom_heq (push_res_obj ea eb hq s) (push_res_obj ea eb hq s') fun x => ?_
  exact Data.push_map_heq (pt_up ea eb x) (path_up ea hq x) (obj_up ea eb s x) (obj_up ea eb s' x)
    (app_up ea eb m x)

theorem unit_res (s : Δ.Spot a) : HEq ((res ea).map (unit s)) (unit ((res ea).obj s)) := by
  refine Sys.Sec.hom_heq rfl (push_res_obj ea ea (congrArg Exp.refl ea) s) fun x => ?_
  exact (unit_heq s ((up ea).obj x)).trans (unit_heq ((res ea).obj s) x).symm

theorem cell_res {q r : PathOf a b} {q' r' : PathOf a' b'} (hq : q'.1 = q.1.subst θ.sub)
    (hr : r'.1 = r.1.subst θ.sub) (t : q ⟶ r) (s : Δ.Spot b) :
    HEq ((res ea).map (cell t s)) (cell (Cell.on ea eb hq hr t) ((res eb).obj s)) := by
  refine Sys.Sec.hom_heq (push_res_obj ea eb hq s) (push_res_obj ea eb hr s) fun x => ?_
  exact Data.cellArr_heq (pt_up ea eb x) (path_up ea hq x) (path_up ea hr x)
    (Cell.on_on rfl _ _ _ _ _ _ _ _ _ _ _ _ t) (obj_up ea eb s x)

include eb in
theorem assoc_res {p : PathOf a b} {q : PathOf b d} {p' : PathOf a' b'} {q' : PathOf b' d'}
    (hp : p'.1 = p.1.subst θ.sub) (hq : q'.1 = q.1.subst θ.sub) (s : Δ.Spot d) :
    HEq ((res ea).map (assoc p q s)) (assoc p' q' ((res ed).obj s)) := by
  have hc : (p'.comp q').1 = (p.comp q).1.subst θ.sub := by
    have key : ∀ {a₁ b₁ d₁ p₁ q₁ : Tm S}, a₁ = a.1.subst θ.sub → b₁ = b.1.subst θ.sub →
        d₁ = d.1.subst θ.sub → p₁ = p.1.subst θ.sub → q₁ = q.1.subst θ.sub →
          Tm.trans .base a₁ b₁ d₁ p₁ q₁ = (Tm.trans .base a.1 b.1 d.1 p.1 q.1).subst θ.sub := by
      rintro _ _ _ _ _ rfl rfl rfl rfl rfl
      exact (Tm.trans_subst (S := S) .base a.1 b.1 d.1 p.1 q.1 θ.sub).symm
    exact key ea eb ed hp hq
  refine Sys.Sec.hom_heq ((push_res_obj ea eb hp _).trans (congrArg _ (push_res_obj eb ed hq s)))
    (push_res_obj ea ed hc s) fun x => ?_
  refine (assoc_app p q s ((up ea).obj x)).trans (HEq.trans ?_ (assoc_app p' q' _ x).symm)
  exact Data.assocArr_heq (pt_up ea eb x) (pt_up ea ed x) (path_up ea hp x)
    ((World.Hom.subst_comp _ _ _).trans (congrArg (Exp.subst · _) hq.symm)) (obj_up ea ed s x)

end Restrict

end Spot

end ComputationalPaths.DependentPath
