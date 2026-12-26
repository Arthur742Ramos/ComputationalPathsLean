/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.FunctionModel
import ComputationalPaths.Path.TypeTheory.DependentPath.NumberModel

/-!
# The groupoid model: a universe of sets

* `SemTy.univ`: the universe, which denotes the groupoid of sets and bijections.
* `SemTy.mem a`: the elements of the set `a`.
* `SemTy.Flat`: a type without loops and with few enough points.  Such a type has a code in
  the universe, `SemTm.code`, and its points correspond to the elements of the code
  (`SemTm.pack` and `SemTm.unpack`).
* `SemTm.ua`: a function between two sets with an inverse gives an arrow of the universe, and
  transport along this arrow applies the function (`transport_ua`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {M : Model S} {C : SemCtx M} {A B : SemTy M}

/-! ## The universe and its elements -/

/-- The universe: the groupoid of sets and bijections. -/
noncomputable def SemTy.univ (M : Model S) : SemTy M := .gpd (N := setGpd.{u}) .set .set .bij

theorem IsCopy.univ : IsCopy (M := M) (N := setGpd.{u}) .set .set .bij :=
  ⟨fun _ => rfl, fun _ => rfl, Pt.set_inj, Ar.bij_inj, fun _ => rfl, Ar.mul_bij⟩

theorem GoodTy.univ : GoodTy C (.univ M) := .gpd .univ

/-- At pairs of sets the eta step permutes the first one. -/
theorem GoodTm.eta_univ (hC : GoodCtx C) {s : SemTm M}
    (hs : GoodTm C (.sig (.univ M) (.univ M)) s) :
    GoodTm C (.id (.sig (.univ M) (.univ M)) (.pair (.fst s) (.snd s)) s) (.eta s) :=
  .eta_gpd hC .univ (l := fun X => .loop (M.setTurn X)) (fun _ => rfl) (fun _ => rfl)
    (SetAr.loop_natural M.setTurn_natural) (fun _ _ => rfl) hs

theorem SemTy.Bends.univ : (SemTy.univ M).Bends C :=
  .gpd .univ (l := fun X => .loop (M.setBend X)) (fun _ => rfl) (fun _ => rfl)
    (SetAr.loop_natural M.setBend_natural) fun _ => rfl

/-- The elements of the set `a`. -/
noncomputable def SemTy.mem (a : SemTm M) : SemTy M :=
  .discrete .mem (fun γ x => ∃ e : SetPt.{u}, a.obj γ = .set e.set ∧ x = .mem e)
    fun g x y => (a.arr g).act x = y

theorem GoodTm.univ_hom {a : SemTm M} (ha : GoodTm C (.univ M) a) {g : EHom M}
    (hg : C.Hom g) : ∃ p : SetAr.{u}, a.obj g.src = .set p.src ∧ a.obj g.tgt = .set p.tgt ∧
      a.arr g = .bij p :=
  let ⟨p, e⟩ := ha.hom hg
  ⟨p, congrArg Arrow.src e, congrArg Arrow.tgt e, congrArg Arrow.ar e⟩

theorem GoodTy.mem (hC : GoodCtx C) {a : SemTm M} (ha : GoodTm C (.univ M) a) :
    GoodTy C (.mem a) := by
  refine .discrete hC ?_ ?_ ?_ ?_ ?_
  · rintro _ _ _ ⟨e, _, rfl⟩; rfl
  · rintro γ _ hγ ⟨e, hv, rfl⟩
    rw [ha.one hγ, hv]
    exact congrArg Pt.mem (SetPt.act_one e)
  · rintro g h _ y z hg hh e ⟨x, hv, rfl⟩ _ _ rfl
    obtain ⟨p, h₁, h₂, h₃⟩ := ha.univ_hom hg
    obtain ⟨q, k₁, k₂, k₃⟩ := ha.univ_hom hh
    have hx : p.src = x.set := Pt.set_inj (h₁.symm.trans hv)
    have k : p.tgt = q.src := Pt.set_inj (h₂.symm.trans ((congrArg a.obj e).trans k₁))
    have : a.arr (C.mul g h) = .bij (setGpd.mul p q k) := by
      rw [ha.mul hg hh e]
      exact (congr2 Ar.mul h₃ k₃).trans (Ar.mul_bij k)
    rw [this, h₃, k₃]
    change Pt.mem _ = z ↔ Pt.mem _ = z
    rw [SetPt.act_mul k hx.symm]
  · rintro g _ hg ⟨x, hv, rfl⟩
    obtain ⟨p, h₁, h₂, h₃⟩ := ha.univ_hom hg
    have hx : p.src = x.set := Pt.set_inj (h₁.symm.trans hv)
    exact ⟨_, ⟨x.act p, by rw [h₂, SetPt.act_set hx.symm], by rw [h₃]; rfl⟩, rfl⟩
  · rintro g x y z _ _ _ _ rfl rfl; rfl

/-! ## Types with few points -/

/-- There are few enough points over each environment, and few enough arrows over each
arrow of environments. -/
structure SemTy.IsSmall (A : SemTy M) : Prop where
  ob : ∀ γ, Small.{u} {x // A.Ob γ x}
  hom : ∀ g, Small.{u} {r // A.Hom g r}

/-- A type has few points if they are determined by a value of a small type. -/
theorem small_of {α : Type _} {β : Type _} {P : α → Prop} [Small.{u} β] (f : {x // P x} → β)
    (h : ∀ x y, f x = f y → x.1 = y.1) : Small.{u} {x // P x} :=
  small_of_injective (f := f) fun x y e => Subtype.ext (h x y e)

theorem SemTy.IsSmall.discrete {k : Skel} {Ob : Env M → Pt M → Prop}
    {Rel : EHom M → Pt M → Pt M → Prop} (h : ∀ γ, Small.{u} {x // Ob γ x}) :
    (SemTy.discrete k Ob Rel).IsSmall where
  ob := h
  hom g := by
    have := h g.src
    have := h g.tgt
    refine small_of (β := {x // Ob g.src x} × {x // Ob g.tgt x})
      (fun r => (⟨_, r.2.1⟩, ⟨_, r.2.2.1⟩)) fun r s e => ?_
    have e₁ : r.1.src = s.1.src := congrArg (fun p => p.1.1) e
    have e₂ : r.1.tgt = s.1.tgt := congrArg (fun p => p.2.1) e
    exact Arrow.ext e₁ e₂ (r.2.2.2.2.trans ((congrArg _ e₂).trans s.2.2.2.2.symm))

theorem SemTy.IsSmall.base : (SemTy.base M).IsSmall where
  ob _ := small_of (β := M.B.Ob) (fun x => x.2.choose) fun x y e =>
    x.2.choose_spec.trans ((congrArg Pt.ob e).trans y.2.choose_spec.symm)
  hom _ := small_of (β := M.B.Ar) (fun x => x.2.choose) fun x y e =>
    x.2.choose_spec.trans ((congrArg (fun p => (⟨.ob (M.B.src p), .ob (M.B.tgt p), .ar p⟩ :
      Arrow M)) e).trans y.2.choose_spec.symm)

theorem SemTy.IsSmall.fam {F : S.Sym} {a : SemTm M} : (SemTy.fam F a).IsSmall :=
  .discrete fun _ => small_of (β := M.El) (fun x => x.2.choose_spec.choose) fun x y e =>
    x.2.choose_spec.choose_spec.2.1.trans ((congrArg Pt.el e).trans
      y.2.choose_spec.choose_spec.2.1.symm)

theorem SemTy.IsSmall.mem {a : SemTm M} : (SemTy.mem a).IsSmall := .discrete fun γ => by
  by_cases h : ∃ X : Type u, a.obj γ = .set X
  · obtain ⟨X, h⟩ := h
    have k : ∀ x : {x : Pt M // ∃ e : SetPt.{u}, a.obj γ = .set e.set ∧ x = .mem e},
        ∃ y : X, x.1 = Pt.mem ⟨X, y⟩ := by
      rintro ⟨_, ⟨Y, y⟩, h', rfl⟩
      obtain rfl : X = Y := Pt.set_inj (h.symm.trans h')
      exact ⟨y, rfl⟩
    exact small_of (β := X) (fun x => (k x).choose) fun x y e =>
      (k x).choose_spec.trans ((congrArg (fun y => Pt.mem ⟨X, y⟩) e).trans (k y).choose_spec.symm)
  · exact small_of (β := PUnit.{u + 1}) (fun _ => ⟨⟩) fun x _ _ =>
      absurd ⟨_, x.2.choose_spec.1⟩ h

theorem SemTy.IsSmall.id (h : A.IsSmall) {a b : SemTm M} : (SemTy.id A a b).IsSmall :=
  .discrete fun γ => by
    have := h.hom γ.one
    refine small_of (β := {r // A.Hom γ.one r}) (fun p => ⟨_, p.2.2⟩) fun p q e => ?_
    rw [← Pt.toPt_toAr p.2.1, ← Pt.toPt_toAr q.2.1]
    exact congrArg (fun r => (Arrow.ar r.1).toPt) e

theorem SemTy.IsSmall.sig (hA : A.IsSmall) (hB : B.IsSmall) : (SemTy.sig A B).IsSmall where
  ob γ := by
    have := hA.ob γ
    have := fun x : {x // A.Ob γ x} => hB.ob (.cons x.1 γ)
    refine small_of (β := Σ x : {x // A.Ob γ x}, {y // B.Ob (.cons x.1 γ) y})
      (fun x => ⟨⟨_, x.2.2.1⟩, ⟨_, x.2.2.2⟩⟩) fun x y e => ?_
    rw [← Pt.pair_eta x.2.1, ← Pt.pair_eta y.2.1]
    exact congr2 Pt.pair (congrArg (fun p => p.1.1) e) (congrArg (fun p => p.2.1) e)
  hom g := by
    have := hA.hom g
    have := fun x : {x // A.Hom g x} => hB.hom (.cons x.1 g)
    refine small_of (β := Σ x : {x // A.Hom g x}, {y // B.Hom (.cons x.1 g) y})
      (fun x => ⟨⟨_, x.2.2.1⟩, ⟨_, x.2.2.2⟩⟩) fun x y e => ?_
    rw [← Arrow.pair_eta x.2.1, ← Arrow.pair_eta y.2.1]
    exact congr2 Arrow.pair (congrArg (fun p => p.1.1) e) (congrArg (fun p => p.2.1) e)

theorem SemTy.IsSmall.pi (hA : A.IsSmall) (hB : B.IsSmall) : (SemTy.pi A B).IsSmall := by
  have ob : ∀ γ, Small.{u} {f // PiOb A B γ f} := fun γ => by
    have := hA.ob γ
    have := hA.hom γ.one
    have := fun x : {x // A.Ob γ x} => hB.ob (.cons x.1 γ)
    have := fun x : {x // A.Hom γ.one x} => hB.hom (.cons x.1 γ.one)
    refine small_of (β := ((x : {x // A.Ob γ x}) → {y // B.Ob (.cons x.1 γ) y}) ×
      ((r : {x // A.Hom γ.one x}) → {y // B.Hom (.cons r.1 γ.one) y}))
      (fun f => (fun x => ⟨_, f.2.ob x.2⟩, fun r => ⟨_, f.2.hom r.2⟩)) fun f f' e => ?_
    refine Pt.fn_ext f.2.sk f'.2.sk (fun x hx => ?_) fun r hr => ?_
    · by_cases h : A.Ob γ x
      · exact congrArg (fun p => (p.1 ⟨x, h⟩).1) e
      · rw [f.2.ob_dflt h hx, f'.2.ob_dflt h hx]
    · by_cases h : A.Hom γ.one r
      · exact congrArg (fun p => (p.2 ⟨r, h⟩).1.ar) e
      · rw [f.2.hom_dflt h hr, f'.2.hom_dflt h hr]
  refine ⟨ob, fun g => ?_⟩
  have := ob g.src
  have := ob g.tgt
  have := hA.hom g
  have := fun x : {x // A.Hom g x} => hB.hom (.cons x.1 g)
  refine small_of (β := {f // PiOb A B g.src f} × {f // PiOb A B g.tgt f} ×
    ((r : {x // A.Hom g x}) → {y // B.Hom (.cons r.1 g) y}))
    (fun α => (⟨_, α.2.src⟩, ⟨_, α.2.tgt⟩, fun r => ⟨_, α.2.hom r.2⟩)) fun α β e => ?_
  exact PiHom.ext α.2 β.2 (congrArg (fun p => p.1.1) e) (congrArg (fun p => p.2.1.1) e)
    fun {r} hr => congrArg (fun p => (p.2.2 ⟨r, hr⟩).1.ar) e

theorem SemTy.IsSmall.nat : (SemTy.nat M).IsSmall := .discrete fun _ =>
  small_of (β := ULift.{u} Nat) (fun x => ⟨x.2.choose⟩) fun x y e =>
    x.2.choose_spec.trans ((congrArg (fun k : ULift.{u} Nat => Pt.num k.down) e).trans
      y.2.choose_spec.symm)

/-! ## Types without loops -/

/-- A type without loops: its shape has only one arrow value, and arrows over an identity
arrow start and end at the same point. -/
structure SemTy.Flat (C : SemCtx M) (A : SemTy M) : Prop where
  plain : A.sk.Plain
  eq : ∀ {γ r}, C.Ob γ → A.Hom γ.one r → r.src = r.tgt

theorem SemTy.Flat.fam {F : S.Sym} {a : SemTm M} (ha : GoodTm C (.base M) a) :
    (SemTy.fam F a).Flat C where
  plain := trivial
  eq := by
    rintro γ ⟨x, y, _⟩ hγ ⟨⟨v, e, hv, h, he⟩, _, k, _⟩
    obtain rfl : x = .el e := h
    refine Eq.trans ?_ k
    change Pt.el e = Ar.act (a.arr γ.one) (.el e)
    rw [ha.one hγ, show a.obj γ = _ from hv]
    exact congrArg Pt.el (M.act_one he).symm

theorem SemTy.Flat.nat : (SemTy.nat M).Flat C where
  plain := trivial
  eq _ h := h.2.2.1

theorem SemTy.Flat.mem {a : SemTm M} (ha : GoodTm C (.univ M) a) : (SemTy.mem a).Flat C where
  plain := trivial
  eq := by
    rintro γ ⟨x, y, _⟩ hγ ⟨⟨e, hv, h⟩, _, k, _⟩
    obtain rfl : x = .mem e := h
    refine Eq.trans ?_ k
    change Pt.mem e = Ar.act (a.arr γ.one) (.mem e)
    rw [ha.one hγ, show a.obj γ = _ from hv]
    exact congrArg Pt.mem (SetPt.act_one e).symm

theorem SemTy.Flat.id (hC : GoodCtx C) (hA : GoodTy C A) {a b : SemTm M} (ha : GoodTm C A a)
    (hb : GoodTm C A b) : (SemTy.id A a b).Flat C where
  plain := trivial
  eq := by
    rintro γ ⟨p, q, r⟩ hγ ⟨hp, hq, e, _⟩
    have o := hC.one hγ
    have hp' : A.Hom γ.one (a.path b γ p) := hp.2
    have hq' : A.Hom γ.one (a.path b γ q) := hq.2
    have e : A.mul γ.one γ.one (a.hom γ.one) (a.path b γ q) =
      A.mul γ.one γ.one (a.path b γ p) (b.hom γ.one) := e
    rw [ha.hom_one hγ, hb.hom_one hγ] at e
    have e := (hA.one_mul o hq').symm.trans (e.trans (hA.mul_one o hp'))
    change p = q
    rw [← Pt.toPt_toAr (show p.sk = _ from hp.1), ← Pt.toPt_toAr (show q.sk = _ from hq.1)]
    exact congrArg (fun r => (Arrow.ar r).toPt) e.symm

theorem SemTy.Flat.sig (hC : GoodCtx C) (hA : GoodTy C A) (fA : A.Flat C)
    (fB : B.Flat (C.ext A)) : (SemTy.sig A B).Flat C where
  plain := ⟨fA.plain, fB.plain⟩
  eq := by
    rintro γ r hγ ⟨hr, h₁, h₂⟩
    have e := fA.eq hγ h₁
    have k : r.fst = .one r.fst.src := Arrow.ext rfl e.symm (Ar.eq_of_plain fA.plain
      (hA.hom_sk (hC.one hγ) h₁) (hA.ob_sk hγ (hA.src (hC.one hγ) h₁)))
    have e' := fB.eq (γ := .cons r.fst.src γ) (r := r.snd)
      ⟨_, _, rfl, hγ, hA.src (hC.one hγ) h₁⟩ (by rw [k] at h₂; exact h₂)
    rw [← Pt.pair_eta hr.src, ← Pt.pair_eta hr.tgt]
    exact congr2 Pt.pair e e'

theorem SemTy.Flat.pi (hA : GoodTy C A) (fB : B.Flat (C.ext A)) : (SemTy.pi A B).Flat C where
  plain := fB.plain
  eq := by
    rintro γ α hγ h
    refine Pt.fn_ext h.src.sk h.tgt.sk (fun x hx => ?_) fun r _ =>
      Ar.eq_of_plain fB.plain (Ar.app_sk h.src.sk r) (Ar.app_sk h.tgt.sk r)
    by_cases k : A.Ob γ x
    · exact fB.eq (γ := .cons x γ) (r := α.app (.one x)) ⟨_, _, rfl, hγ, k⟩
        (h.hom (hA.one hγ k))
    · have h₁ := h.src.ob_dflt k hx
      have h₂ := h.tgt.ob_dflt k hx
      exact h₁.trans h₂.symm

/-- Without loops, the arrows over an arrow of environments are a one to one relation. -/
theorem SemTy.Flat.oneToOne (hC : GoodCtx C) (hA : GoodTy C A) (fA : A.Flat C) {g : EHom M}
    (hg : C.Hom g) : OneToOne (A.Ob g.src) (A.Ob g.tgt)
      fun x y => ∃ r, A.Hom g r ∧ r.src = x ∧ r.tgt = y where
  right hx := by
    obtain ⟨r, hr, e⟩ := hA.ex_lift hg hx
    exact ⟨_, hA.tgt hg hr, r, hr, e, rfl⟩
  left hy := by
    obtain ⟨r, hr, e⟩ := hA.back hC hg hy
    exact ⟨_, hA.src hg hr, r, hr, rfl, e⟩
  unique := by
    rintro x y z _ _ _ ⟨r, hr, e₁, e₂⟩ ⟨s, hs, k₁, k₂⟩
    have o := hC.one (hC.tgt hg)
    obtain ⟨t, ht, f, f'⟩ := hA.div (t := s) hg o rfl hr (by rw [hC.mul_one hg]; exact hs)
      (e₁.trans k₁.symm)
    have := fA.eq (hC.tgt hg) ht
    rw [← e₂, ← k₂, ← f, this]
    exact (congrArg Arrow.tgt f' :)
  unique' := by
    rintro x y z _ _ _ ⟨r, hr, e₁, e₂⟩ ⟨s, hs, k₁, k₂⟩
    obtain ⟨t, ht, f, f', _⟩ := hA.rdiv hC hg hr hs (e₂.trans k₂.symm)
    have := fA.eq (hC.src hg) ht
    rw [← e₁, ← k₁, ← f, ← f', this]

/-- Two paths between the same points of a type without loops are equal. -/
theorem SemTy.Flat.path_hom (hC : GoodCtx C) (hA : GoodTy C A) (fA : A.Flat C)
    {a b p q : SemTm M} (hp : GoodTm C (.id A a b) p) (hq : GoodTm C (.id A a b) q) {g : EHom M}
    (hg : C.Hom g) : p.hom g = q.hom g := by
  have e : ∀ {γ}, C.Ob γ → p.obj γ = q.obj γ := fun {γ} hγ => by
    have h := hp.ob hγ
    have h' := hq.ob hγ
    rw [← Pt.toPt_toAr (show (p.obj γ).sk = _ from h.1),
      ← Pt.toPt_toAr (show (q.obj γ).sk = _ from h'.1)]
    exact congrArg Ar.toPt (Ar.eq_of_plain fA.plain (hA.hom_sk (hC.one hγ) h.2)
      (hA.hom_sk (hC.one hγ) h'.2))
  refine Arrow.ext (e (hC.src hg)) (e (hC.tgt hg)) ?_
  change p.arr g = q.arr g
  rw [hp.arr_id hg, hq.arr_id hg, e (hC.tgt hg)]

/-! ## Codes -/

/-- The set of points of a type. -/
noncomputable def SemTm.code (A : SemTy M) : SemTm M where
  obj γ := .set (copyOf (A.Ob γ))
  arr g := .bij (copyAr (A.Ob g.src) (A.Ob g.tgt) (.dflt M A.sk) (.dflt M A.sk)
    fun x y => ∃ r, A.Hom g r ∧ r.src = x ∧ r.tgt = y)

/-- The element that a point is. -/
noncomputable def SemTm.pack (A : SemTy M) (a : SemTm M) : SemTm M where
  obj γ := .mem (enc (A.Ob γ) (a.obj γ))
  arr _ := ⟨.mem, ⟨⟩⟩

/-- The element that a value is, and a fixed one for values of other shapes. -/
def Pt.toMem : Pt M → SetPt.{u}
  | ⟨.mem, some x⟩ => x
  | _ => ⟨PUnit, ⟨⟩⟩

/-- The point that an element is. -/
noncomputable def SemTm.unpack (A : SemTy M) (x : SemTm M) : SemTm M where
  obj γ := dec (A.Ob γ) (.dflt M A.sk) (x.obj γ).toMem
  arr g := (dec (A.Ob g.tgt) (.dflt M A.sk) (x.obj g.tgt).toMem).one

section Code

variable (hC : GoodCtx C) (hA : GoodTy C A) (sA : A.IsSmall) (fA : A.Flat C)
include hC hA sA fA

private theorem code_spec {g : EHom M} (hg : C.Hom g) :
    Follows (A.Ob g.src) (A.Ob g.tgt) (.dflt M A.sk) (.dflt M A.sk)
      (fun x y => ∃ r, A.Hom g r ∧ r.src = x ∧ r.tgt = y)
      (copyAr.{u} (A.Ob g.src) (A.Ob g.tgt) (.dflt M A.sk) (.dflt M A.sk)
        fun x y => ∃ r, A.Hom g r ∧ r.src = x ∧ r.tgt = y) :=
  copyAr_spec (sA.ob _) (sA.ob _) (fA.oneToOne hC hA hg)

theorem GoodTm.code : GoodTm C (.univ M) (.code A) where
  ob _ := ⟨_, rfl⟩
  hom {g} hg := by
    have h := code_spec hC hA sA fA hg
    exact ⟨_, Arrow.ext (congrArg Pt.set h.1.symm) (congrArg Pt.set h.2.1.symm) rfl⟩
  one {γ} hγ := by
    have o := hC.one hγ
    refine congrArg Ar.bij ((code_spec hC hA sA fA o).eq (sA.ob _) (sA.ob _)
      (fA.oneToOne hC hA o) ⟨rfl, rfl, fun s hs => ⟨.one _, hA.one hγ (dec_mem (sA.ob _) hs), rfl,
        ?_⟩⟩)
    exact congrArg (dec _ _) ((congrArg (fun X => SetPt.act (setGpd.one X) s) hs.symm).trans
      (SetPt.act_one s)).symm
  mul {g h} hg hh e := by
    have h₁ := code_spec hC hA sA fA hg
    have h₂ := code_spec hC hA sA fA hh
    have m := hC.mul hg hh e
    have k : SetAr.tgt _ = SetAr.src _ := h₁.2.1.trans
      ((congrArg (fun γ => copyOf (A.Ob γ)) e).trans h₂.1.symm)
    refine Eq.trans (congrArg Ar.bij ?_) (Ar.mul_bij k).symm
    refine (code_spec hC hA sA fA m).eq (sA.ob _) (sA.ob _) (fA.oneToOne hC hA m)
      ⟨h₁.1, h₂.2.1, fun s hs => ?_⟩
    obtain ⟨r, hr, e₁, e₂⟩ := h₁.2.2 s hs
    have hs' := (SetPt.act_set (hs.trans h₁.1.symm)).trans k
    obtain ⟨t, ht, f₁, f₂⟩ := h₂.2.2 _ (hs'.trans h₂.1)
    rw [SetPt.act_mul k (hs.trans h₁.1.symm)]
    refine ⟨A.mul g h r t, hA.mul hg hh e hr ht (e₂.trans ?_), e₁, f₂⟩
    rw [f₁, e]

theorem GoodTm.pack {a : SemTm M} (ha : GoodTm C A a) :
    GoodTm C (.mem (.code A)) (.pack A a) :=
  .discrete hC (fun hγ => ⟨_, congrArg Pt.set (enc_set (sA.ob _) (ha.ob hγ)).symm, rfl⟩)
    fun hg => congrArg Pt.mem ((code_spec hC hA sA fA hg).act_enc (sA.ob _) (sA.ob _)
      (fA.oneToOne hC hA hg) (ha.ob (hC.src hg)) (ha.ob (hC.tgt hg)) ⟨_, ha.hom hg, rfl, rfl⟩)

omit hC hA sA fA in
private theorem code_elem {x : SemTm M} (hx : GoodTm C (.mem (.code A)) x) {γ : Env M}
    (hγ : C.Ob γ) : (x.obj γ).toMem.set = copyOf (A.Ob γ) ∧ x.obj γ = .mem (x.obj γ).toMem := by
  obtain ⟨e, h, k⟩ := hx.ob hγ
  rw [k]; exact ⟨(Pt.set_inj h).symm, rfl⟩

theorem GoodTm.unpack {x : SemTm M} (hx : GoodTm C (.mem (.code A)) x) :
    GoodTm C A (.unpack A x) := by
  have ob : ∀ {γ}, C.Ob γ → A.Ob γ ((SemTm.unpack A x).obj γ) := fun hγ =>
    dec_mem (sA.ob _) (code_elem hx hγ).1
  have hom : ∀ {g}, C.Hom g → A.Hom g ((SemTm.unpack A x).hom g) := by
    intro g hg
    have hs := code_elem hx (hC.src hg)
    have ht := code_elem hx (hC.tgt hg)
    obtain ⟨r, hr, e₁, e₂⟩ := (code_spec hC hA sA fA hg).2.2 _ hs.1
    have k := (hx.hom hg).2.2.1
    change Ar.act (.bij _) (x.obj g.src) = x.obj g.tgt at k
    rw [hs.2, ht.2] at k
    rw [Pt.mem_inj k] at e₂
    have : (SemTm.unpack A x).hom g = r := Arrow.ext e₁.symm e₂.symm
      (Ar.eq_of_plain fA.plain (hA.ob_sk (hC.tgt hg) (ob (hC.tgt hg))) (hA.hom_sk hg hr))
    rw [this]; exact hr
  refine ⟨ob, hom, fun _ => rfl, fun {g h} hg hh e => ?_⟩
  exact Ar.eq_of_plain fA.plain (hA.hom_sk (hC.mul hg hh e) (hom (hC.mul hg hh e)))
    (hA.hom_sk (hC.mul hg hh e) (hA.mul hg hh e (hom hg) (hom hh)
      (congrArg (SemTm.unpack A x).obj e)))

/-- A point of the type does not change on the way to its element and back. -/
theorem unpack_pack {a : SemTm M} (ha : GoodTm C A a) {g : EHom M} (hg : C.Hom g) :
    (SemTm.unpack A (.pack A a)).hom g = a.hom g := by
  have e : ∀ {γ}, C.Ob γ → (SemTm.unpack A (.pack A a)).obj γ = a.obj γ := fun hγ =>
    dec_enc (sA.ob _) (ha.ob hγ)
  have h := GoodTm.unpack hC hA sA fA (.pack hC hA sA fA ha)
  exact Arrow.ext (e (hC.src hg)) (e (hC.tgt hg))
    (Ar.eq_of_plain fA.plain (hA.hom_sk hg (h.hom hg)) (hA.hom_sk hg (ha.hom hg)))

/-- An element does not change on the way to its point and back. -/
theorem pack_unpack {x : SemTm M} (hx : GoodTm C (.mem (.code A)) x) {g : EHom M}
    (hg : C.Hom g) : (SemTm.pack A (.unpack A x)).hom g = x.hom g := by
  have e : ∀ {γ}, C.Ob γ → (SemTm.pack A (.unpack A x)).obj γ = x.obj γ := fun hγ =>
    have h := code_elem hx hγ
    (congrArg Pt.mem (enc_dec (sA.ob _) h.1)).trans h.2.symm
  have h := GoodTm.pack hC hA sA fA (.unpack hC hA sA fA hx)
  exact Arrow.ext (e (hC.src hg)) (e (hC.tgt hg)) (Ar.eq_of_plain (k := .mem) trivial
    rfl ((GoodTy.mem hC (.code hC hA sA fA)).hom_sk hg (hx.hom hg)))

end Code

/-! ## Univalence -/

/-- The set that a value is, and a fixed one for values of other shapes. -/
def Pt.toSet : Pt M → Type u
  | ⟨.set, X⟩ => X
  | _ => PUnit

/-- `p` is a bijection from the set `x` to the set `y` that acts as the function `f`. -/
def IsGraph (x y f : Pt M) (p : SetAr.{u}) : Prop :=
  x = .set p.src ∧ y = .set p.tgt ∧ ∀ s : SetPt.{u}, s.set = p.src → f.app (.mem s) = .mem (s.act p)

/-- The path between two sets that a function with an inverse gives. -/
noncomputable def SemTm.ua (a b f : SemTm M) : SemTm M := .ofPath fun γ =>
  (Ar.bij (Classical.epsilon (IsGraph (a.obj γ) (b.obj γ) (f.obj γ)))).toPt

/-- The composite of `f` and `g` at the most recent variable. -/
noncomputable abbrev SemTm.comp (f g : SemTm M) : SemTm M := .app g.wk (.app f.wk (.var M 0))

section Univalence

variable {a b f g h h' : SemTm M} (hC : GoodCtx C) (ha : GoodTm C (.univ M) a)
  (hb : GoodTm C (.univ M) b) (hf : GoodTm C (.pi (.mem a) (.mem b.wk)) f)
include hC ha hb hf

omit hC ha hb hf in
/-- The value of a function at an element of a set is an element of a set. -/
private theorem app_elem (hf : GoodTm C (.pi (.mem a) (.mem b.wk)) f) {γ : Env M} (hγ : C.Ob γ)
    {X Y : Type u} (hX : a.obj γ = .set X) (hY : b.obj γ = .set Y) (x : X) :
    ∃ y : Y, (f.obj γ).app (.mem ⟨X, x⟩) = .mem ⟨Y, y⟩ := by
  obtain ⟨⟨Z, z⟩, h₁, h₂⟩ := (hf.ob hγ).ob (x := .mem ⟨X, x⟩) ⟨⟨X, x⟩, hX, rfl⟩
  obtain rfl : Y = Z := Pt.set_inj (hY.symm.trans h₁)
  exact ⟨z, h₂⟩

omit hb hf in
private theorem app_app (hh : GoodTm C (.pi (.mem a) (.id (.mem a.wk) (.comp f g) (.var M 0))) h)
    {γ : Env M} (hγ : C.Ob γ) {x : Pt M} (hx : (SemTy.mem a).Ob γ x) :
    (g.obj γ).app ((f.obj γ).app x) = x := by
  have hA := GoodTy.mem hC ha
  have hγ' : (C.ext (.mem a)).Ob (.cons x γ) := ⟨_, _, rfl, hγ, hx⟩
  exact (SemTy.Flat.mem (a := a.wk) ha.wk).eq hγ' ((hh.ob hγ).ob hx).2

variable (hg : GoodTm C (.pi (.mem b) (.mem a.wk)) g)
  (hh : GoodTm C (.pi (.mem a) (.id (.mem a.wk) (.comp f g) (.var M 0))) h)
  (hh' : GoodTm C (.pi (.mem b) (.id (.mem b.wk) (.comp g f) (.var M 0))) h')
include hg hh hh'

private theorem ua_spec {γ : Env M} (hγ : C.Ob γ) : IsGraph (a.obj γ) (b.obj γ) (f.obj γ)
    (Classical.epsilon (IsGraph (a.obj γ) (b.obj γ) (f.obj γ))) := by
  refine Classical.epsilon_spec ?_
  obtain ⟨X, hX⟩ : ∃ X : Type u, a.obj γ = .set X := ha.ob hγ
  obtain ⟨Y, hY⟩ : ∃ Y : Type u, b.obj γ = .set Y := hb.ob hγ
  have F := app_elem hf hγ hX hY
  have K := app_elem hg hγ hY hX
  refine ⟨⟨X, Y, fun x => (F x).choose, fun y => (K y).choose, fun x => ?_, fun y => ?_⟩, hX, hY,
    ?_⟩
  · have e := app_app hC ha hh hγ ⟨⟨X, x⟩, hX, rfl⟩
    rw [(F x).choose_spec, (K _).choose_spec] at e
    exact SetPt.mk_inj (Pt.mem_inj e)
  · have e := app_app hC hb hh' hγ ⟨⟨Y, y⟩, hY, rfl⟩
    rw [(K y).choose_spec, (F _).choose_spec] at e
    exact SetPt.mk_inj (Pt.mem_inj e)
  · rintro ⟨Z, x⟩ hZ
    obtain rfl : Z = X := hZ
    rw [SetPt.act_mk]; exact (F x).choose_spec

theorem GoodTm.ua : GoodTm C (.id (.univ M) a b) (.ua a b f) := by
  have sp := fun {γ} hγ => ua_spec (γ := γ) hC ha hb hf hg hh hh' hγ
  refine .ofPath hC .univ (fun _ => rfl) (fun hγ => ?_) fun {k} hk => ?_
  · exact ⟨_, Arrow.ext (sp hγ).1 (sp hγ).2.1 rfl⟩
  · refine Arrow.ext rfl rfl ?_
    obtain ⟨p, p₁, p₂, p₃⟩ := ha.univ_hom hk
    obtain ⟨q, q₁, q₂, q₃⟩ := hb.univ_hom hk
    obtain ⟨s₁, s₂, s₃⟩ := sp (hC.src hk)
    obtain ⟨t₁, t₂, t₃⟩ := sp (hC.tgt hk)
    have e : p.tgt = SetAr.src _ := Pt.set_inj (p₂.symm.trans t₁)
    have e' : SetAr.tgt _ = q.src := Pt.set_inj (s₂.symm.trans q₁)
    change (a.arr k).mul (.bij _) = (Ar.bij _).mul (b.arr k)
    rw [p₃, q₃, Ar.mul_bij e, Ar.mul_bij e']
    have ep : p.src = SetAr.src _ := Pt.set_inj (p₁.symm.trans s₁)
    refine congrArg Ar.bij (SetAr.ext_act ep (Pt.set_inj (t₂.symm.trans q₂)) fun x hx => ?_)
    have hx : x.set = p.src := hx
    rw [SetPt.act_mul e hx, SetPt.act_mul e' (hx.trans ep)]
    refine Pt.mem_inj (M := M) ?_
    rw [← t₃ _ ((SetPt.act_set hx).trans e)]
    have hr : (SemTy.mem a).Hom k ⟨.mem x, .mem (x.act p), (Pt.mem (x.act p)).one⟩ :=
      ⟨⟨x, by rw [p₁, hx], rfl⟩, ⟨x.act p, by rw [p₂, SetPt.act_set hx], rfl⟩,
        by change (a.arr k).act (.mem x) = _; rw [p₃]; rfl, rfl⟩
    have := ((hf.hom hk).hom hr).2.2.1
    change (b.arr k).act ((f.obj k.src).app (.mem x)) = (f.obj k.tgt).app (.mem (x.act p)) at this
    rw [← this, s₃ x (hx.trans ep), q₃]; rfl

/-- **Transport along `ua` applies the function.** -/
theorem transport_ua {x : SemTm M} (hx : GoodTm C (.mem a) x) {k : EHom M} (hk : C.Hom k) :
    (SemTm.J (.mem (.var M 1)) a x b (.ua a b f)).hom k = (SemTm.app f x).hom k := by
  have hU := GoodTm.ua hC ha hb hf hg hh hh'
  have hT : GoodTy (motiveCtx C (.univ M) a) (.mem (.var M 1)) :=
    .mem (.motive hC .univ ha) (GoodTm.var_zero (T := .univ M)).wk
  have hJ := GoodTm.J hC .univ ha hb hU hT (d := x) hx
  have hap := GoodTm.app hC (GoodTy.mem hC ha)
    (GoodTy.mem (hC.ext (.mem hC ha)) hb.wk) hf hx
  have ob : ∀ {γ}, C.Ob γ → (SemTm.J (.mem (.var M 1)) a x b (.ua a b f)).obj γ =
      (SemTm.app f x).obj γ := by
    intro γ hγ
    have hP := hom_path hC ha .univ hU hγ
    obtain ⟨e, h₁, h₂⟩ := hx.ob hγ
    have L := hT.lift hP (x := x.obj γ) ⟨e, h₁, h₂⟩
    have k := L.1.2.2.1
    rw [L.2, h₂] at k
    have sp := ua_spec hC ha hb hf hg hh hh' hγ
    change ((SemTy.mem (.var M 1)).lift (pathHom a b (.ua a b f) γ) (x.obj γ)).tgt =
      (f.obj γ).app (x.obj γ)
    rw [h₂]
    refine k.symm.trans ?_
    exact (sp.2.2 e (Pt.set_inj (h₁.symm.trans sp.1))).symm
  refine Arrow.ext (ob (hC.src hk)) (ob (hC.tgt hk)) ?_
  have e₁ := (hJ.hom hk).2.2.2
  have e₂ := (hap.hom hk).2.2.2
  exact e₁.trans ((congrArg Pt.one (ob (hC.tgt hk))).trans e₂.symm)

end Univalence

end ComputationalPaths.DependentPath
