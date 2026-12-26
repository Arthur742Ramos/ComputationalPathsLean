/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Values

/-!
# The groupoid model: contexts and types

A context denotes a groupoid of environments, and a type denotes a fibration of
groupoids over it: a set of points over each environment, and a set of arrows over
each arrow of environments.  This is the model of Hofmann and Streicher, for base
types, families with an action, dependent pairs and identity types.  The file
`FunctionModel.lean` adds dependent functions, and `UniverseModel.lean` adds the universe.

* `Env M`, `EHom M`: environments, and arrows between them.  An environment carries
  its identity arrow.
* `SemTy M`, `SemTm M`: types and terms, for all environments.
* `GoodCtx`, `GoodTy`, `GoodTm`: the laws of a groupoid, of a fibration and of a
  section.
* `SemTy.lift g x`: an arrow over `g` that starts at `x`.  Transport is its end.  It
  is the identity whenever that is possible, so transport along an identity arrow
  does nothing.  No other law of transport is needed.
* `GoodTy.sig`, `GoodTy.id` and so on: each type former preserves these laws.
-/

namespace ComputationalPaths.DependentPath

open TypedPath

universe u v

variable {G : Graph.{u}} {S : Families.{u} G} {M : Model S}

/-! ## Environments -/

/-- Environments: a point for every variable, and its identity arrow. -/
@[ext] structure Env (M : Model S) where
  /-- The points. -/
  pt : Nat → Pt M
  /-- The identity arrows. -/
  id : Nat → Ar M

/-- Arrows of environments. -/
@[ext] structure EHom (M : Model S) where
  /-- Where it starts. -/
  src : Env M
  /-- Where it ends. -/
  tgt : Env M
  /-- An arrow for every variable. -/
  ar : Nat → Ar M

namespace Env

/-- Add a point. -/
def cons (x : Pt M) (γ : Env M) : Env M :=
  ⟨DependentPath.cons x γ.pt, DependentPath.cons x.one γ.id⟩

/-- Forget the most recent variable. -/
def tail (γ : Env M) : Env M := ⟨fun i => γ.pt (i + 1), fun i => γ.id (i + 1)⟩

/-- The identity arrow. -/
def one (γ : Env M) : EHom M := ⟨γ, γ, γ.id⟩

theorem cons_inj {x y : Pt M} {γ δ : Env M} (h : cons x γ = cons y δ) : x = y ∧ γ = δ :=
  ⟨congrArg (fun e => e.pt 0) h, congrArg tail h⟩

end Env

namespace EHom

/-- Add an arrow. -/
def cons (r : Arrow M) (g : EHom M) : EHom M :=
  ⟨.cons r.src g.src, .cons r.tgt g.tgt, DependentPath.cons r.ar g.ar⟩

/-- Forget the most recent variable. -/
def tail (g : EHom M) : EHom M := ⟨g.src.tail, g.tgt.tail, fun i => g.ar (i + 1)⟩

/-- The arrow of the most recent variable. -/
def head (g : EHom M) : Arrow M := ⟨g.src.pt 0, g.tgt.pt 0, g.ar 0⟩

theorem cons_inj {r s : Arrow M} {g h : EHom M} (e : cons r g = cons s h) : r = s ∧ g = h :=
  ⟨congrArg head e, congrArg tail e⟩

theorem cons_comp {r s : Arrow M} {g h : EHom M} (e : (cons r g).tgt = (cons s h).src) :
    g.tgt = h.src ∧ r.tgt = s.src := (Env.cons_inj e).symm

end EHom

/-! ## Types, terms and contexts -/

/-- Semantic types. -/
@[ext] structure SemTy (M : Model S) where
  /-- The shape of the points. -/
  sk : Skel
  /-- The points over an environment. -/
  Ob : Env M → Pt M → Prop
  /-- The arrows over an arrow of environments. -/
  Hom : EHom M → Arrow M → Prop
  /-- The composite of an arrow over `g` and an arrow over `h`, without its ends. -/
  mulAr : EHom M → EHom M → Arrow M → Arrow M → Ar M

namespace SemTy

variable (T : SemTy M)

/-- The composite of an arrow over `g` and an arrow over `h`. -/
def mul (g h : EHom M) (r s : Arrow M) : Arrow M := ⟨r.src, s.tgt, T.mulAr g h r s⟩

open Classical in
/-- An arrow over `g` that starts at `x`, and the identity if that is one. -/
noncomputable def lift (g : EHom M) (x : Pt M) : Arrow M :=
  if T.Hom g (.one x) then .one x else Classical.epsilon fun r => T.Hom g r ∧ r.src = x

end SemTy

/-- Semantic terms: a point for each environment, and an arrow for each arrow of
environments. -/
@[ext] structure SemTm (M : Model S) where
  /-- The point. -/
  obj : Env M → Pt M
  /-- The action on arrows. -/
  arr : EHom M → Ar M

/-- The action of a term on arrows, with the ends. -/
def SemTm.hom (t : SemTm M) (g : EHom M) : Arrow M := ⟨t.obj g.src, t.obj g.tgt, t.arr g⟩

/-- Semantic contexts: which environments are points, which are arrows, and how
arrows compose. -/
structure SemCtx (M : Model S) where
  /-- The points. -/
  Ob : Env M → Prop
  /-- The arrows. -/
  Hom : EHom M → Prop
  /-- The composite of two arrows, without its ends. -/
  mulAr : EHom M → EHom M → Nat → Ar M

/-- The composite of two arrows. -/
def SemCtx.mul (C : SemCtx M) (g h : EHom M) : EHom M := ⟨g.src, h.tgt, C.mulAr g h⟩

/-- The laws of a groupoid.  Inverses come from division (`div` and `cancel`). -/
structure GoodCtx (C : SemCtx M) : Prop where
  src : ∀ {g}, C.Hom g → C.Ob g.src
  tgt : ∀ {g}, C.Hom g → C.Ob g.tgt
  one : ∀ {γ}, C.Ob γ → C.Hom γ.one
  mul : ∀ {g h}, C.Hom g → C.Hom h → g.tgt = h.src → C.Hom (C.mul g h)
  one_mul : ∀ {g}, C.Hom g → C.mul g.src.one g = g
  mul_one : ∀ {g}, C.Hom g → C.mul g g.tgt.one = g
  assoc : ∀ {g h k}, C.Hom g → C.Hom h → C.Hom k → g.tgt = h.src → h.tgt = k.src →
    C.mul (C.mul g h) k = C.mul g (C.mul h k)
  div : ∀ {g k}, C.Hom g → C.Hom k → g.src = k.src →
    ∃ h, C.Hom h ∧ h.src = g.tgt ∧ C.mul g h = k
  cancel : ∀ {g h h'}, C.Hom g → C.Hom h → C.Hom h' → g.tgt = h.src → g.tgt = h'.src →
    C.mul g h = C.mul g h' → h = h'

/-- The laws of a fibration of groupoids. -/
structure GoodTy (C : SemCtx M) (T : SemTy M) : Prop where
  ob_sk : ∀ {γ x}, C.Ob γ → T.Ob γ x → x.sk = T.sk
  hom_sk : ∀ {g r}, C.Hom g → T.Hom g r → r.ar.sk = T.sk
  src : ∀ {g r}, C.Hom g → T.Hom g r → T.Ob g.src r.src
  tgt : ∀ {g r}, C.Hom g → T.Hom g r → T.Ob g.tgt r.tgt
  one : ∀ {γ x}, C.Ob γ → T.Ob γ x → T.Hom γ.one (.one x)
  mul : ∀ {g h r s}, C.Hom g → C.Hom h → g.tgt = h.src → T.Hom g r → T.Hom h s →
    r.tgt = s.src → T.Hom (C.mul g h) (T.mul g h r s)
  one_mul : ∀ {g r}, C.Hom g → T.Hom g r → T.mul g.src.one g (.one r.src) r = r
  mul_one : ∀ {g r}, C.Hom g → T.Hom g r → T.mul g g.tgt.one r (.one r.tgt) = r
  assoc : ∀ {g h k r s t}, C.Hom g → C.Hom h → C.Hom k → g.tgt = h.src → h.tgt = k.src →
    T.Hom g r → T.Hom h s → T.Hom k t → r.tgt = s.src → s.tgt = t.src →
    T.mul (C.mul g h) k (T.mul g h r s) t = T.mul g (C.mul h k) r (T.mul h k s t)
  div : ∀ {g h r t}, C.Hom g → C.Hom h → g.tgt = h.src → T.Hom g r → T.Hom (C.mul g h) t →
    r.src = t.src → ∃ s, T.Hom h s ∧ s.src = r.tgt ∧ T.mul g h r s = t
  cancel : ∀ {g h r s s'}, C.Hom g → C.Hom h → g.tgt = h.src → T.Hom g r → T.Hom h s →
    T.Hom h s' → r.tgt = s.src → r.tgt = s'.src → T.mul g h r s = T.mul g h r s' → s = s'
  ex_lift : ∀ {g x}, C.Hom g → T.Ob g.src x → ∃ r, T.Hom g r ∧ r.src = x

/-- The laws of a section. -/
structure GoodTm (C : SemCtx M) (T : SemTy M) (t : SemTm M) : Prop where
  ob : ∀ {γ}, C.Ob γ → T.Ob γ (t.obj γ)
  hom : ∀ {g}, C.Hom g → T.Hom g (t.hom g)
  one : ∀ {γ}, C.Ob γ → t.arr γ.one = (t.obj γ).one
  mul : ∀ {g h}, C.Hom g → C.Hom h → g.tgt = h.src →
    t.arr (C.mul g h) = T.mulAr g h (t.hom g) (t.hom h)

section Laws

variable {C : SemCtx M} {T : SemTy M} {t : SemTm M}

theorem GoodTm.hom_one (ht : GoodTm C T t) {γ : Env M} (hγ : C.Ob γ) :
    t.hom γ.one = .one (t.obj γ) := Arrow.ext rfl rfl (ht.one hγ)

theorem GoodTm.hom_mul (ht : GoodTm C T t) {g h : EHom M} (hg : C.Hom g) (hh : C.Hom h)
    (e : g.tgt = h.src) : t.hom (C.mul g h) = T.mul g h (t.hom g) (t.hom h) :=
  Arrow.ext rfl rfl (ht.mul hg hh e)

theorem GoodTy.of (hC : GoodCtx C) (hT : GoodTy C T) {g : EHom M} {r : Arrow M} (hg : C.Hom g)
    (hr : T.Hom g r) : r.Of T.sk :=
  ⟨hT.ob_sk (hC.src hg) (hT.src hg hr), hT.ob_sk (hC.tgt hg) (hT.tgt hg hr), hT.hom_sk hg hr⟩

theorem GoodTy.lift (hT : GoodTy C T) {g : EHom M} {x : Pt M} (hg : C.Hom g)
    (hx : T.Ob g.src x) : T.Hom g (T.lift g x) ∧ (T.lift g x).src = x := by
  unfold SemTy.lift
  split
  · exact ⟨‹_›, rfl⟩
  · exact Classical.epsilon_spec (hT.ex_lift hg hx)

theorem GoodTy.lift_one (hT : GoodTy C T) {γ : Env M} {x : Pt M} (hγ : C.Ob γ)
    (hx : T.Ob γ x) : T.lift γ.one x = .one x := if_pos (hT.one hγ hx)

/-- Every arrow has an inverse. -/
theorem GoodCtx.inv (hC : GoodCtx C) {g : EHom M} (hg : C.Hom g) : ∃ h, C.Hom h ∧
    h.src = g.tgt ∧ h.tgt = g.src ∧ C.mul g h = g.src.one ∧ C.mul h g = g.tgt.one := by
  obtain ⟨h, hh, e, e'⟩ := hC.div hg (hC.one (hC.src hg)) rfl
  have et : h.tgt = g.src := congrArg EHom.tgt e'
  have hhg := hC.mul hh hg et
  refine ⟨h, hh, e, et, e', hC.cancel hg hhg (hC.one (hC.tgt hg)) e.symm rfl ?_⟩
  rw [← hC.assoc hg hh hg e.symm et, e', hC.one_mul hg, hC.mul_one hg]

/-- Every arrow has an inverse over each inverse of the arrow of environments. -/
theorem GoodTy.inv (hC : GoodCtx C) (hT : GoodTy C T) {g h : EHom M} {r : Arrow M}
    (hg : C.Hom g) (hh : C.Hom h) (e : h.src = g.tgt) (et : h.tgt = g.src)
    (e₁ : C.mul g h = g.src.one) (e₂ : C.mul h g = g.tgt.one) (hr : T.Hom g r) :
    ∃ s, T.Hom h s ∧ s.src = r.tgt ∧ s.tgt = r.src ∧ T.mul g h r s = .one r.src ∧
      T.mul h g s r = .one r.tgt := by
  have hγ := hC.src hg
  obtain ⟨s, hs, es, es'⟩ := hT.div (t := .one r.src) hg hh e.symm hr
    (by rw [e₁]; exact hT.one hγ (hT.src hg hr)) rfl
  have est : s.tgt = r.src := congrArg Arrow.tgt es'
  refine ⟨s, hs, es, est, es', ?_⟩
  have hsr := hT.mul hh hg et hs hr est
  rw [e₂] at hsr
  refine hT.cancel hg (hC.one (hC.tgt hg)) rfl hr hsr (hT.one (hC.tgt hg) (hT.tgt hg hr)) es.symm
    rfl ?_
  rw [← e₂, ← hT.assoc hg hh hg e.symm et hr hs hr es.symm est, es', e₁, hT.one_mul hg hr, e₂,
    hT.mul_one hg hr]

/-- Division on the right: an arrow over `g` factors through each arrow over `g` with
the same end. -/
theorem GoodTy.rdiv (hC : GoodCtx C) (hT : GoodTy C T) {g : EHom M} {r t : Arrow M}
    (hg : C.Hom g) (hr : T.Hom g r) (ht : T.Hom g t) (e : r.tgt = t.tgt) :
    ∃ s, T.Hom g.src.one s ∧ s.src = t.src ∧ s.tgt = r.src ∧ T.mul g.src.one g s r = t := by
  obtain ⟨h, hh, e₁, e₂, e₃, e₄⟩ := hC.inv hg
  obtain ⟨s, hs, k₁, k₂, k₃, k₄⟩ := hT.inv hC hg hh e₁ e₂ e₃ e₄ hr
  have hts := hT.mul hg hh e₁.symm ht hs (e.symm.trans k₁.symm)
  rw [e₃] at hts
  refine ⟨_, hts, rfl, k₂, ?_⟩
  rw [← e₃, hT.assoc hg hh hg e₁.symm e₂ ht hs hr (e.symm.trans k₁.symm) k₂, k₄, e₄, e,
    hT.mul_one hg ht]

theorem GoodTy.rcancel (hC : GoodCtx C) (hT : GoodTy C T) {g : EHom M} {r s s' : Arrow M}
    (hg : C.Hom g) (hr : T.Hom g r) (hs : T.Hom g.src.one s) (hs' : T.Hom g.src.one s')
    (e : s.tgt = r.src) (e' : s'.tgt = r.src)
    (h : T.mul g.src.one g s r = T.mul g.src.one g s' r) : s = s' := by
  obtain ⟨k, hk, e₁, e₂, e₃, e₄⟩ := hC.inv hg
  obtain ⟨t, ht, k₁, k₂, k₃, k₄⟩ := hT.inv hC hg hk e₁ e₂ e₃ e₄ hr
  have o := hC.one (hC.src hg)
  have key : ∀ {s}, T.Hom g.src.one s → s.tgt = r.src →
      T.mul (C.mul g.src.one g) k (T.mul g.src.one g s r) t = s := by
    intro s hs e
    rw [hT.assoc o hg hk rfl e₁.symm hs hr ht e k₁.symm, k₃, e₃, ← e]
    exact hT.mul_one o hs
  rw [← key hs e, h, key hs' e']

/-- Associativity, for given composites of the arrows of environments. -/
theorem GoodTy.assoc' (hT : GoodTy C T) {g h k m n : EHom M} {r s t : Arrow M} (hg : C.Hom g)
    (hh : C.Hom h) (hk : C.Hom k) (e : g.tgt = h.src) (f : h.tgt = k.src) (hr : T.Hom g r)
    (hs : T.Hom h s) (ht : T.Hom k t) (e' : r.tgt = s.src) (f' : s.tgt = t.src)
    (em : C.mul g h = m) (en : C.mul h k = n) :
    T.mul m k (T.mul g h r s) t = T.mul g n r (T.mul h k s t) := by
  subst em en; exact hT.assoc hg hh hk e f hr hs ht e' f'

/-- Composition, for a given composite of the arrows of environments. -/
theorem GoodTy.mul' (hT : GoodTy C T) {g h m : EHom M} {r s : Arrow M} (hg : C.Hom g)
    (hh : C.Hom h) (e : g.tgt = h.src) (hr : T.Hom g r) (hs : T.Hom h s) (e' : r.tgt = s.src)
    (em : C.mul g h = m) : T.Hom m (T.mul g h r s) := em ▸ hT.mul hg hh e hr hs e'

/-- There is an arrow to each point over the end of an arrow of environments. -/
theorem GoodTy.back (hC : GoodCtx C) (hT : GoodTy C T) {g : EHom M} {y : Pt M} (hg : C.Hom g)
    (hy : T.Ob g.tgt y) : ∃ r, T.Hom g r ∧ r.tgt = y := by
  obtain ⟨h, hh, e₁, e₂, e₃, e₄⟩ := hC.inv hg
  obtain ⟨s, hs, k⟩ := hT.ex_lift (x := y) hh (e₁ ▸ hy)
  obtain ⟨r, hr, _, k', _⟩ := hT.inv hC hh hg e₂.symm e₁.symm (by rw [e₄, e₁]) (by rw [e₃, e₂]) hs
  exact ⟨r, hr, k'.trans k⟩

/-- An arrow over a composite is a composite. -/
theorem GoodTy.split (hC : GoodCtx C) (hT : GoodTy C T) {g h : EHom M} {t : Arrow M}
    (hg : C.Hom g) (hh : C.Hom h) (e : g.tgt = h.src) (ht : T.Hom (C.mul g h) t) :
    ∃ r s, T.Hom g r ∧ T.Hom h s ∧ r.tgt = s.src ∧ T.mul g h r s = t := by
  obtain ⟨r, hr, k⟩ := hT.ex_lift (x := t.src) hg (hT.src (hC.mul hg hh e) ht :)
  obtain ⟨s, hs, k', k''⟩ := hT.div hg hh e hr ht k
  exact ⟨r, s, hr, hs, k'.symm, k''⟩

end Laws

/-! ## Contexts and substitutions -/

/-- The environment without variables. -/
def Env.nil (M : Model S) : Env M := ⟨fun _ => .dflt M .el, fun _ => .dflt M .el⟩

/-- The empty context. -/
def SemCtx.nil (M : Model S) : SemCtx M where
  Ob γ := γ = .nil M
  Hom g := g = (Env.nil M).one
  mulAr _ _ := (Env.nil M).id

theorem GoodCtx.nil : GoodCtx (SemCtx.nil M) where
  src := by rintro _ rfl; rfl
  tgt := by rintro _ rfl; rfl
  one := by rintro _ rfl; rfl
  mul := by rintro _ _ rfl rfl _; rfl
  one_mul := by rintro _ rfl; rfl
  mul_one := by rintro _ rfl; rfl
  assoc := by rintro _ _ _ rfl rfl rfl _ _; rfl
  div := by rintro _ _ rfl rfl _; exact ⟨_, rfl, rfl, rfl⟩
  cancel := by rintro _ _ _ rfl rfl rfl _ _ _; rfl

/-- Extend a context by a type. -/
def SemCtx.ext (C : SemCtx M) (T : SemTy M) : SemCtx M where
  Ob δ := ∃ x γ, δ = .cons x γ ∧ C.Ob γ ∧ T.Ob γ x
  Hom k := ∃ r g, k = .cons r g ∧ C.Hom g ∧ T.Hom g r
  mulAr g h := cons (T.mulAr g.tail h.tail g.head h.head) (C.mulAr g.tail h.tail)

theorem SemCtx.ext_mul (C : SemCtx M) (T : SemTy M) (r s : Arrow M) (g h : EHom M) :
    (C.ext T).mul (.cons r g) (.cons s h) = .cons (T.mul g h r s) (C.mul g h) := rfl

theorem GoodCtx.ext {C : SemCtx M} {T : SemTy M} (hC : GoodCtx C) (hT : GoodTy C T) :
    GoodCtx (C.ext T) where
  src := by rintro _ ⟨r, g, rfl, hg, hr⟩; exact ⟨_, _, rfl, hC.src hg, hT.src hg hr⟩
  tgt := by rintro _ ⟨r, g, rfl, hg, hr⟩; exact ⟨_, _, rfl, hC.tgt hg, hT.tgt hg hr⟩
  one := by rintro _ ⟨x, γ, rfl, hγ, hx⟩; exact ⟨.one x, _, rfl, hC.one hγ, hT.one hγ hx⟩
  mul := by
    rintro _ _ ⟨r, g, rfl, hg, hr⟩ ⟨s, h, rfl, hh, hs⟩ e
    obtain ⟨e, e'⟩ := EHom.cons_comp e
    exact ⟨_, _, rfl, hC.mul hg hh e, hT.mul hg hh e hr hs e'⟩
  one_mul := by
    rintro _ ⟨r, g, rfl, hg, hr⟩
    exact congr2 EHom.cons (hT.one_mul hg hr) (hC.one_mul hg)
  mul_one := by
    rintro _ ⟨r, g, rfl, hg, hr⟩
    exact congr2 EHom.cons (hT.mul_one hg hr) (hC.mul_one hg)
  assoc := by
    rintro _ _ _ ⟨r, g, rfl, hg, hr⟩ ⟨s, h, rfl, hh, hs⟩ ⟨t, k, rfl, hk, ht⟩ e f
    obtain ⟨e, e'⟩ := EHom.cons_comp e
    obtain ⟨f, f'⟩ := EHom.cons_comp f
    exact congr2 EHom.cons (hT.assoc hg hh hk e f hr hs ht e' f') (hC.assoc hg hh hk e f)
  div := by
    rintro _ _ ⟨r, g, rfl, hg, hr⟩ ⟨t, k, rfl, hk, ht⟩ e
    obtain ⟨e', e⟩ := Env.cons_inj e
    obtain ⟨h, hh, e₁, rfl⟩ := hC.div hg hk e
    obtain ⟨s, hs, e₂, rfl⟩ := hT.div hg hh e₁.symm hr ht e'
    exact ⟨_, ⟨s, h, rfl, hh, hs⟩, congr2 Env.cons e₂ e₁, rfl⟩
  cancel := by
    rintro _ _ _ ⟨r, g, rfl, hg, hr⟩ ⟨s, h, rfl, hh, hs⟩ ⟨s', h', rfl, hh', hs'⟩ e f k
    obtain ⟨e, e'⟩ := EHom.cons_comp e
    obtain ⟨f, f'⟩ := EHom.cons_comp f
    rw [SemCtx.ext_mul, SemCtx.ext_mul] at k
    obtain ⟨k', k⟩ := EHom.cons_inj k
    obtain rfl := hC.cancel hg hh hh' e f k
    rw [hT.cancel hg hh e hr hs hs' e' f' k']

/-- Semantic substitutions: a term for every variable. -/
abbrev SemSub (M : Model S) := Nat → SemTm M

namespace SemSub

/-- The action on points. -/
def ob (σ : SemSub M) (γ : Env M) : Env M :=
  ⟨fun i => (σ i).obj γ, fun i => (σ i).arr γ.one⟩

/-- The action on arrows. -/
def hom (σ : SemSub M) (g : EHom M) : EHom M := ⟨σ.ob g.src, σ.ob g.tgt, fun i => (σ i).arr g⟩

end SemSub

/-- Change the environment of a type. -/
def SemTy.pull (T : SemTy M) (σ : SemSub M) : SemTy M where
  sk := T.sk
  Ob γ := T.Ob (σ.ob γ)
  Hom g := T.Hom (σ.hom g)
  mulAr g h := T.mulAr (σ.hom g) (σ.hom h)

/-- Change the environment of a term. -/
def SemTm.pull (t : SemTm M) (σ : SemSub M) : SemTm M :=
  ⟨fun γ => t.obj (σ.ob γ), fun g => t.arr (σ.hom g)⟩

/-- A variable. -/
def SemTm.var (M : Model S) (i : Nat) : SemTm M := ⟨fun γ => γ.pt i, fun g => g.ar i⟩

/-- Weakening of a type. -/
def SemTy.wk (T : SemTy M) : SemTy M where
  sk := T.sk
  Ob γ := T.Ob γ.tail
  Hom g := T.Hom g.tail
  mulAr g h := T.mulAr g.tail h.tail

/-- Weakening of a term. -/
def SemTm.wk (t : SemTm M) : SemTm M := ⟨fun γ => t.obj γ.tail, fun g => t.arr g.tail⟩

/-- Extend a substitution under a binder. -/
def SemSub.up (σ : SemSub M) : SemSub M := cons (SemTm.var M 0) fun i => (σ i).wk

theorem SemSub.up_ob (σ : SemSub M) (x : Pt M) (γ : Env M) :
    σ.up.ob (.cons x γ) = .cons x (σ.ob γ) := by
  refine Env.ext ?_ ?_ <;> funext i <;> cases i <;> rfl

theorem SemSub.up_hom (σ : SemSub M) (r : Arrow M) (g : EHom M) :
    σ.up.hom (.cons r g) = .cons r (σ.hom g) := by
  refine EHom.ext (σ.up_ob _ _) (σ.up_ob _ _) ?_
  funext i; cases i <;> rfl

/-- Functors between contexts. -/
structure GoodSub (C D : SemCtx M) (σ : SemSub M) : Prop where
  ob : ∀ {γ}, C.Ob γ → D.Ob (σ.ob γ)
  hom : ∀ {g}, C.Hom g → D.Hom (σ.hom g)
  mul : ∀ {g h}, C.Hom g → C.Hom h → g.tgt = h.src →
    σ.hom (C.mul g h) = D.mul (σ.hom g) (σ.hom h)

section Sub

variable {C D : SemCtx M} {σ : SemSub M} {T A : SemTy M} {t : SemTm M}

theorem GoodSub.id : GoodSub C C (.var M) := ⟨fun h => h, fun h => h, fun _ _ _ => rfl⟩

theorem GoodTy.pull (hσ : GoodSub C D σ) (hT : GoodTy D T) :
    GoodTy C (T.pull σ) where
  ob_sk hγ := hT.ob_sk (hσ.ob hγ)
  hom_sk hg := hT.hom_sk (hσ.hom hg)
  src hg := hT.src (hσ.hom hg)
  tgt hg := hT.tgt (hσ.hom hg)
  one hγ := hT.one (hσ.ob hγ)
  mul hg hh e hr hs e' := by
    change T.Hom (σ.hom _) _
    rw [hσ.mul hg hh e]
    exact hT.mul (hσ.hom hg) (hσ.hom hh) (congrArg σ.ob e) hr hs e'
  one_mul hg := hT.one_mul (hσ.hom hg)
  mul_one hg := hT.mul_one (hσ.hom hg)
  assoc {g h k r s t} hg hh hk e f hr hs ht e' f' := by
    change T.mul (σ.hom _) (σ.hom _) (T.mul (σ.hom _) (σ.hom _) r s) t =
      T.mul (σ.hom _) (σ.hom _) r (T.mul (σ.hom _) (σ.hom _) s t)
    rw [hσ.mul hg hh e, hσ.mul hh hk f]
    exact hT.assoc (hσ.hom hg) (hσ.hom hh) (hσ.hom hk) (congrArg σ.ob e) (congrArg σ.ob f)
      hr hs ht e' f'
  div {g h r t} hg hh e hr ht e' := by
    change T.Hom (σ.hom _) t at ht
    rw [hσ.mul hg hh e] at ht
    exact hT.div (hσ.hom hg) (hσ.hom hh) (congrArg σ.ob e) hr ht e'
  cancel hg hh e := hT.cancel (hσ.hom hg) (hσ.hom hh) (congrArg σ.ob e)
  ex_lift hg := hT.ex_lift (hσ.hom hg)

theorem GoodTm.pull (hσ : GoodSub C D σ) (ht : GoodTm D T t) : GoodTm C (T.pull σ) (t.pull σ) where
  ob hγ := ht.ob (hσ.ob hγ)
  hom hg := ht.hom (hσ.hom hg)
  one hγ := ht.one (hσ.ob hγ)
  mul hg hh e := by
    change t.arr (σ.hom _) = _
    rw [hσ.mul hg hh e]
    exact ht.mul (hσ.hom hg) (hσ.hom hh) (congrArg σ.ob e)

theorem SemSub.cons_ob (ht : GoodTm C T t) {γ : Env M} (hγ : C.Ob γ) :
    SemSub.ob (cons t σ) γ = .cons (t.obj γ) (σ.ob γ) := by
  refine Env.ext ?_ ?_ <;> funext i <;> cases i
  · rfl
  · rfl
  · exact ht.one hγ
  · rfl

theorem SemSub.cons_hom (hC : GoodCtx C) (ht : GoodTm C T t) {g : EHom M} (hg : C.Hom g) :
    SemSub.hom (cons t σ) g = .cons (t.hom g) (σ.hom g) := by
  refine EHom.ext (cons_ob ht (hC.src hg)) (cons_ob ht (hC.tgt hg)) ?_
  funext i; cases i <;> rfl

theorem GoodSub.cons (hC : GoodCtx C) (hσ : GoodSub C D σ) (ht : GoodTm C (T.pull σ) t) :
    GoodSub C (D.ext T) (cons t σ) where
  ob hγ := ⟨_, _, SemSub.cons_ob ht hγ, hσ.ob hγ, ht.ob hγ⟩
  hom hg := ⟨_, _, SemSub.cons_hom hC ht hg, hσ.hom hg, ht.hom hg⟩
  mul hg hh e := by
    rw [SemSub.cons_hom hC ht (hC.mul hg hh e), SemSub.cons_hom hC ht hg,
      SemSub.cons_hom hC ht hh, SemCtx.ext_mul, hσ.mul hg hh e, ht.hom_mul hg hh e]
    rfl

theorem GoodSub.wk : GoodSub (C.ext A) C fun i => .var M (i + 1) where
  ob := by rintro _ ⟨x, γ, rfl, hγ, _⟩; exact hγ
  hom := by rintro _ ⟨r, g, rfl, hg, _⟩; exact hg
  mul _ _ _ := rfl

theorem GoodTy.wk (hT : GoodTy C T) : GoodTy (C.ext A) T.wk := hT.pull .wk

theorem GoodTm.wk (ht : GoodTm C T t) : GoodTm (C.ext A) T.wk t.wk := ht.pull .wk

theorem GoodTm.var_zero : GoodTm (C.ext T) T.wk (.var M 0) where
  ob := by rintro _ ⟨x, γ, rfl, _, hx⟩; exact hx
  hom := by rintro _ ⟨r, g, rfl, _, hr⟩; exact hr
  one := by rintro _ ⟨x, γ, rfl, _, hx⟩; rfl
  mul := by rintro _ _ ⟨r, g, rfl, _, hr⟩ ⟨s, h, rfl, _, hs⟩ _; rfl

/-- Substitution under a variable. -/
theorem GoodSub.up {σ : SemSub M} (hσ : GoodSub C D σ) :
    GoodSub (C.ext (T.pull σ)) (D.ext T) σ.up where
  ob := by
    rintro _ ⟨x, γ, rfl, hγ, hx⟩
    rw [SemSub.up_ob]; exact ⟨_, _, rfl, hσ.ob hγ, hx⟩
  hom := by
    rintro _ ⟨r, g, rfl, hg, hr⟩
    rw [SemSub.up_hom]; exact ⟨_, _, rfl, hσ.hom hg, hr⟩
  mul := by
    rintro _ _ ⟨r, g, rfl, hg, _⟩ ⟨s, h, rfl, hh, _⟩ e
    have k := hσ.mul hg hh (Env.cons_inj e).2
    rw [SemSub.up_hom, SemSub.up_hom, SemCtx.ext_mul, SemCtx.ext_mul, SemSub.up_hom, k]; rfl

/-- Forgetting the most recent variable after filling it in changes nothing. -/
theorem GoodSub.inst (hC : GoodCtx C) (ht : GoodTm C T t) :
    GoodSub C (C.ext T) (DependentPath.cons t (SemTm.var M)) := .cons (T := T) hC .id ht

end Sub

/-! ## Types without loops -/

/-- A type without loops, from its points and from the relation that says which points
an arrow of environments connects. -/
def SemTy.discrete (sk : Skel) (Ob : Env M → Pt M → Prop) (Rel : EHom M → Pt M → Pt M → Prop) :
    SemTy M where
  sk := sk
  Ob := Ob
  Hom g r := Ob g.src r.src ∧ Ob g.tgt r.tgt ∧ Rel g r.src r.tgt ∧ r.ar = r.tgt.one
  mulAr _ _ _ s := s.tgt.one

theorem GoodTy.discrete {C : SemCtx M} (hC : GoodCtx C) {sk : Skel} {Ob : Env M → Pt M → Prop}
    {Rel : EHom M → Pt M → Pt M → Prop}
    (ob_sk : ∀ {γ x}, C.Ob γ → Ob γ x → x.sk = sk)
    (one : ∀ {γ x}, C.Ob γ → Ob γ x → Rel γ.one x x)
    (mul : ∀ {g h x y z}, C.Hom g → C.Hom h → g.tgt = h.src → Ob g.src x → Ob g.tgt y →
      Ob h.tgt z → Rel g x y → (Rel (C.mul g h) x z ↔ Rel h y z))
    (ex : ∀ {g x}, C.Hom g → Ob g.src x → ∃ y, Ob g.tgt y ∧ Rel g x y)
    (unique : ∀ {g x y z}, C.Hom g → Ob g.src x → Ob g.tgt y → Ob g.tgt z →
      Rel g x y → Rel g x z → y = z) :
    GoodTy C (.discrete sk Ob Rel) where
  ob_sk := ob_sk
  hom_sk hg h := by rw [h.2.2.2]; exact ob_sk (hC.tgt hg) h.2.1
  src _ h := h.1
  tgt _ h := h.2.1
  one hγ h := ⟨h, h, one hγ h, rfl⟩
  mul hg hh e hr hs e' :=
    ⟨hr.1, hs.2.1, (mul hg hh e hr.1 hr.2.1 hs.2.1 hr.2.2.1).2 (e' ▸ hs.2.2.1), rfl⟩
  one_mul _ hr := Arrow.ext rfl rfl hr.2.2.2.symm
  mul_one _ hr := Arrow.ext rfl rfl hr.2.2.2.symm
  assoc _ _ _ _ _ _ _ _ _ _ := rfl
  div {g h r t} hg hh e hr ht e' := by
    refine ⟨⟨r.tgt, t.tgt, t.tgt.one⟩, ⟨e ▸ hr.2.1, ht.2.1, ?_, rfl⟩, rfl,
      Arrow.ext e' rfl ht.2.2.2.symm⟩
    exact (mul hg hh e hr.1 hr.2.1 ht.2.1 hr.2.2.1).1 (e' ▸ ht.2.2.1)
  cancel {g h r s s'} _ hh _ _ hs hs' e e' _ := by
    have k : s.tgt = s'.tgt := unique hh hs.1 hs.2.1 hs'.2.1 hs.2.2.1
      (e.symm.trans e' ▸ hs'.2.2.1)
    exact Arrow.ext (e.symm.trans e') k (by rw [hs.2.2.2, hs'.2.2.2, k])
  ex_lift hg hx :=
    let ⟨y, hy, e⟩ := ex hg hx
    ⟨⟨_, y, y.one⟩, ⟨hx, hy, e, rfl⟩, rfl⟩

/-- A term of a type without loops, from its points. -/
theorem GoodTm.discrete {C : SemCtx M} {sk : Skel} {Ob : Env M → Pt M → Prop}
    {Rel : EHom M → Pt M → Pt M → Prop} {t : Env M → Pt M} (hC : GoodCtx C)
    (ob : ∀ {γ}, C.Ob γ → Ob γ (t γ))
    (hom : ∀ {g}, C.Hom g → Rel g (t g.src) (t g.tgt)) :
    GoodTm C (.discrete sk Ob Rel) ⟨t, fun g => (t g.tgt).one⟩ where
  ob := ob
  hom hg := ⟨ob (hC.src hg), ob (hC.tgt hg), hom hg, rfl⟩
  one _ := rfl
  mul _ _ _ := rfl

/-! ## The base type and families -/

/-- A groupoid `N` given by points and arrows of the shape `k`, the same in every
context. -/
noncomputable def SemTy.gpd {N : Gpd.{v}} (k : Skel) (pt : N.Ob → Pt M) (ar : N.Ar → Ar M) :
    SemTy M where
  sk := k
  Ob _ x := ∃ v, x = pt v
  Hom _ r := ∃ p, r = ⟨pt (N.src p), pt (N.tgt p), ar p⟩
  mulAr _ _ r s := r.ar.mul s.ar

/-- The points `pt` and the arrows `ar` are a copy of the groupoid `N`. -/
structure IsCopy {N : Gpd.{v}} (k : Skel) (pt : N.Ob → Pt M) (ar : N.Ar → Ar M) : Prop where
  pt_sk : ∀ x, (pt x).sk = k
  ar_sk : ∀ p, (ar p).sk = k
  pt_inj : ∀ {x y}, pt x = pt y → x = y
  ar_inj : ∀ {p q}, ar p = ar q → p = q
  one : ∀ x, (pt x).one = ar (N.one x)
  mul : ∀ {p q} (h : N.tgt p = N.src q), (ar p).mul (ar q) = ar (N.mul p q h)

theorem GoodTy.gpd {C : SemCtx M} {N : Gpd.{v}} {k : Skel} {pt : N.Ob → Pt M} {ar : N.Ar → Ar M}
    (c : IsCopy k pt ar) : GoodTy C (.gpd k pt ar) where
  ob_sk := by rintro _ _ _ ⟨v, rfl⟩; exact c.pt_sk v
  hom_sk := by rintro _ _ _ ⟨p, rfl⟩; exact c.ar_sk p
  src := by rintro _ _ _ ⟨p, rfl⟩; exact ⟨_, rfl⟩
  tgt := by rintro _ _ _ ⟨p, rfl⟩; exact ⟨_, rfl⟩
  one := by
    rintro _ _ _ ⟨v, rfl⟩
    exact ⟨N.one v, by rw [N.src_one, N.tgt_one, ← c.one]; rfl⟩
  mul := by
    rintro _ _ _ _ _ _ _ ⟨p, rfl⟩ ⟨q, rfl⟩ e
    have e := c.pt_inj e
    exact ⟨N.mul p q e, Arrow.ext (by rw [N.src_mul]; rfl) (by rw [N.tgt_mul]; rfl) (c.mul e)⟩
  one_mul := by
    rintro _ _ _ ⟨p, rfl⟩
    refine Arrow.ext rfl rfl ?_
    change (pt _).one.mul (ar p) = ar p
    rw [c.one, c.mul (by simp), N.one_mul]
  mul_one := by
    rintro _ _ _ ⟨p, rfl⟩
    refine Arrow.ext rfl rfl ?_
    change (ar p).mul (pt _).one = ar p
    rw [c.one, c.mul (by simp), N.mul_one]
  assoc := by
    rintro _ _ _ _ _ _ _ _ _ _ _ ⟨p, rfl⟩ ⟨q, rfl⟩ ⟨r, rfl⟩ e f
    have e := c.pt_inj e
    have f := c.pt_inj f
    refine Arrow.ext rfl rfl ?_
    change ((ar p).mul (ar q)).mul (ar r) = (ar p).mul ((ar q).mul (ar r))
    rw [c.mul e, c.mul f, c.mul (by simpa using f), c.mul (by simpa using e), N.assoc]
  div := by
    rintro _ _ _ _ _ _ _ ⟨p, rfl⟩ ⟨q, rfl⟩ e
    have e := c.pt_inj e
    have k : N.tgt (N.inv p) = N.src q := by simpa using e
    refine ⟨_, ⟨N.mul (N.inv p) q k, rfl⟩, by simp, Arrow.ext (congrArg pt e) (by
      simp [SemTy.mul]) ((c.mul (by simp)).trans (congrArg ar ?_))⟩
    rw [← N.assoc _ _ _ (by simp) (by simpa using e),
      N.mul_congr (N.mul_inv p (by simp)) rfl _ (by simpa using e)]
    simp
  cancel := by
    rintro _ _ _ _ _ _ _ _ ⟨p, rfl⟩ ⟨q, rfl⟩ ⟨q', rfl⟩ e e' h
    have e := c.pt_inj e
    have e' := c.pt_inj e'
    have h : (ar p).mul (ar q) = (ar p).mul (ar q') := congrArg Arrow.ar h
    rw [c.mul e, c.mul e'] at h
    have h := c.ar_inj h
    have k : ∀ {q} (e : N.tgt p = N.src q), N.mul (N.inv p) (N.mul p q e) (by simp) = q := by
      intro q e
      rw [← N.assoc _ _ _ (by simp) (by simpa using e),
        N.mul_congr (N.inv_mul p (by simp)) rfl _ (by simpa using e)]
      simp
    have : q = q' := by
      rw [← k e, N.mul_congr rfl h _ (by simp), k e']
    rw [this]
  ex_lift := by
    rintro _ _ _ ⟨v, rfl⟩
    exact ⟨_, ⟨N.one v, rfl⟩, by simp⟩

/-- The base type: the groupoid `M.B`. -/
noncomputable def SemTy.base (M : Model S) : SemTy M := .gpd (N := M.B) .base .ob .ar

theorem IsCopy.base : IsCopy (M := M) (N := M.B) .base .ob .ar :=
  ⟨fun _ => rfl, fun _ => rfl, Pt.ob_inj, Ar.ar_inj, fun _ => rfl, Ar.mul_ar⟩

theorem GoodTy.base {C : SemCtx M} : GoodTy C (.base M) := .gpd .base

/-- The family `F` at a point of the base. -/
def SemTy.fam (F : S.Sym) (a : SemTm M) : SemTy M :=
  .discrete .el (fun γ x => ∃ v e, a.obj γ = .ob v ∧ x = .el e ∧ M.Fib F v e)
    fun g x y => (a.arr g).act x = y

theorem GoodTm.base_hom {C : SemCtx M} {a : SemTm M} (ha : GoodTm C (.base M) a) {g : EHom M}
    (hg : C.Hom g) : ∃ p, a.obj g.src = .ob (M.B.src p) ∧ a.obj g.tgt = .ob (M.B.tgt p) ∧
      a.arr g = .ar p :=
  let ⟨p, e⟩ := ha.hom hg
  ⟨p, congrArg Arrow.src e, congrArg Arrow.tgt e, congrArg Arrow.ar e⟩

theorem GoodTy.fam {C : SemCtx M} (hC : GoodCtx C) (F : S.Sym) {a : SemTm M}
    (ha : GoodTm C (.base M) a) : GoodTy C (.fam F a) := by
  refine .discrete hC ?_ ?_ ?_ ?_ ?_
  · rintro _ _ _ ⟨v, e, _, rfl, _⟩; rfl
  · rintro γ _ hγ ⟨v, e, hv, rfl, he⟩
    rw [ha.one hγ, hv]
    exact congrArg Pt.el (M.act_one he)
  · rintro g h _ y z hg hh e ⟨v, x, hv, rfl, hx⟩ _ _ rfl
    obtain ⟨p, h₁, h₂, h₃⟩ := ha.base_hom hg
    obtain ⟨q, k₁, k₂, k₃⟩ := ha.base_hom hh
    obtain rfl : M.B.src p = v := Pt.ob_inj (h₁.symm.trans hv)
    have k : M.B.tgt p = M.B.src q := Pt.ob_inj (h₂.symm.trans ((congrArg a.obj e).trans k₁))
    have : a.arr (C.mul g h) = .ar (M.B.mul p q k) := by
      rw [ha.mul hg hh e]
      exact (congr2 Ar.mul h₃ k₃).trans (Ar.mul_ar k)
    rw [this, h₃, k₃]
    change Pt.el _ = z ↔ Pt.el _ = z
    rw [M.act_mul k hx]
  · rintro g _ hg ⟨v, x, hv, rfl, hx⟩
    obtain ⟨p, h₁, h₂, h₃⟩ := ha.base_hom hg
    obtain rfl : M.B.src p = v := Pt.ob_inj (h₁.symm.trans hv)
    exact ⟨_, ⟨_, _, h₂, by rw [h₃]; rfl, M.act_fib hx⟩, rfl⟩
  · rintro g x y z _ _ _ _ rfl rfl; rfl

/-! ## Dependent pairs -/

/-- Dependent pairs. -/
def SemTy.sig (A B : SemTy M) : SemTy M where
  sk := .pair A.sk B.sk
  Ob γ x := x.sk = .pair A.sk B.sk ∧ A.Ob γ x.fst ∧ B.Ob (.cons x.fst γ) x.snd
  Hom g r := r.Of (.pair A.sk B.sk) ∧ A.Hom g r.fst ∧ B.Hom (.cons r.fst g) r.snd
  mulAr g h r s := (A.mulAr g h r.fst s.fst).pair
    (B.mulAr (.cons r.fst g) (.cons s.fst h) r.snd s.snd)

theorem GoodTy.sig {C : SemCtx M} (hC : GoodCtx C) {A B : SemTy M} (hA : GoodTy C A)
    (hB : GoodTy (C.ext A) B) : GoodTy C (.sig A B) := by
  have L : ∀ {g r}, C.Hom g → A.Hom g r → (C.ext A).Hom (.cons r g) :=
    fun hg hr => ⟨_, _, rfl, hg, hr⟩
  have mk : ∀ {g r s}, C.Hom g → A.Hom g r → B.Hom (.cons r g) s →
      (SemTy.sig A B).Hom g (r.pair s) := by
    intro g r s hg hr hs
    have h₁ := hA.of hC hg hr
    have h₂ := hB.of (hC.ext hA) (L hg hr) hs
    exact ⟨⟨congr2 Skel.pair h₁.src h₂.src, congr2 Skel.pair h₁.tgt h₂.tgt,
      congr2 Skel.pair h₁.ar h₂.ar⟩, hr, hs⟩
  have cmp : ∀ {g h : EHom M} {r s : Arrow M}, g.tgt = h.src → r.tgt = s.src →
      (EHom.cons r.fst g).tgt = (EHom.cons s.fst h).src :=
    fun e e' => congr2 Env.cons (congrArg Pt.fst e') e
  have mul : ∀ {g h r s}, C.Hom g → C.Hom h → g.tgt = h.src → (SemTy.sig A B).Hom g r →
      (SemTy.sig A B).Hom h s → r.tgt = s.src →
      (SemTy.sig A B).Hom (C.mul g h) ((SemTy.sig A B).mul g h r s) := by
    intro g h r s hg hh e hr hs e'
    have h₁ := hA.mul hg hh e hr.2.1 hs.2.1 (congrArg Pt.fst e')
    have h₂ := hB.mul (L hg hr.2.1) (L hh hs.2.1) (cmp e e') hr.2.2 hs.2.2 (congrArg Pt.snd e')
    refine ⟨⟨hr.1.src, hs.1.tgt, ?_⟩, h₁, h₂⟩
    exact congr2 Skel.pair (hA.hom_sk (hC.mul hg hh e) h₁)
      (hB.hom_sk ((hC.ext hA).mul (L hg hr.2.1) (L hh hs.2.1) (cmp e e')) h₂)
  constructor
  case ob_sk => exact fun _ h => h.1
  case hom_sk => exact fun _ h => h.1.ar
  case src =>
    exact fun hg h => ⟨h.1.src, hA.src hg h.2.1, hB.src (L hg h.2.1) h.2.2⟩
  case tgt =>
    exact fun hg h => ⟨h.1.tgt, hA.tgt hg h.2.1, hB.tgt (L hg h.2.1) h.2.2⟩
  case one =>
    intro γ x hγ h
    have := mk (hC.one hγ) (hA.one hγ h.2.1) (hB.one ⟨_, _, rfl, hγ, h.2.1⟩ h.2.2)
    rwa [show (Arrow.one x.fst).pair (.one x.snd) = Arrow.one x by
      rw [← Pt.pair_eta h.1]; rfl] at this
  case mul => exact mul
  case one_mul =>
    intro g r hg hr
    have hs := (hA.src hg hr.2.1)
    have o : (SemTy.sig A B).Hom g.src.one ((Arrow.one r.src.fst).pair (.one r.src.snd)) :=
      mk (hC.one (hC.src hg)) (hA.one (hC.src hg) hs)
        (hB.one (γ := .cons r.src.fst g.src) ⟨_, _, rfl, hC.src hg, hs⟩
          (hB.src (L hg hr.2.1) hr.2.2))
    have e : (Arrow.one r.src.fst).pair (.one r.src.snd) = Arrow.one r.src := by
      rw [← Pt.pair_eta hr.1.src]; rfl
    rw [e] at o
    have k := mul (hC.one (hC.src hg)) hg rfl o hr rfl
    have f : (Arrow.one r.src).fst = .one r.src.fst := by rw [← e]; rfl
    have f' : (Arrow.one r.src).snd = .one r.src.snd := by rw [← e]; rfl
    refine Arrow.pair_ext k.1 hr.1 ?_ ?_
    · change A.mul g.src.one g (Arrow.one r.src).fst r.fst = _
      rw [f]; exact hA.one_mul hg hr.2.1
    · change B.mul (.cons (Arrow.one r.src).fst g.src.one) (.cons r.fst g) (Arrow.one r.src).snd
        r.snd = _
      rw [f, f']; exact hB.one_mul (L hg hr.2.1) hr.2.2
  case mul_one =>
    intro g r hg hr
    have hs := (hA.tgt hg hr.2.1)
    have o : (SemTy.sig A B).Hom g.tgt.one ((Arrow.one r.tgt.fst).pair (.one r.tgt.snd)) :=
      mk (hC.one (hC.tgt hg)) (hA.one (hC.tgt hg) hs)
        (hB.one (γ := .cons r.tgt.fst g.tgt) ⟨_, _, rfl, hC.tgt hg, hs⟩
          (hB.tgt (L hg hr.2.1) hr.2.2))
    have e : (Arrow.one r.tgt.fst).pair (.one r.tgt.snd) = Arrow.one r.tgt := by
      rw [← Pt.pair_eta hr.1.tgt]; rfl
    rw [e] at o
    have k := mul hg (hC.one (hC.tgt hg)) rfl hr o rfl
    have f : (Arrow.one r.tgt).fst = .one r.tgt.fst := by rw [← e]; rfl
    have f' : (Arrow.one r.tgt).snd = .one r.tgt.snd := by rw [← e]; rfl
    refine Arrow.pair_ext k.1 hr.1 ?_ ?_
    · change A.mul g g.tgt.one r.fst (Arrow.one r.tgt).fst = _
      rw [f]; exact hA.mul_one hg hr.2.1
    · change B.mul (.cons r.fst g) (.cons (Arrow.one r.tgt).fst g.tgt.one) r.snd
        (Arrow.one r.tgt).snd = _
      rw [f, f']; exact hB.mul_one (L hg hr.2.1) hr.2.2
  case assoc =>
    intro g h k r s t hg hh hk e f hr hs ht e' f'
    have k₁ := mul (hC.mul hg hh e) hk f (mul hg hh e hr hs e') ht f'
    have k₂ := mul hg (hC.mul hh hk f) e hr (mul hh hk f hs ht f') e'
    rw [← hC.assoc hg hh hk e f] at k₂
    exact Arrow.pair_ext k₁.1 k₂.1
      (hA.assoc hg hh hk e f hr.2.1 hs.2.1 ht.2.1 (congrArg Pt.fst e') (congrArg Pt.fst f'))
      (hB.assoc (L hg hr.2.1) (L hh hs.2.1) (L hk ht.2.1) (cmp e e') (cmp f f') hr.2.2 hs.2.2
        ht.2.2 (congrArg Pt.snd e') (congrArg Pt.snd f'))
  case div =>
    intro g h r t hg hh e hr ht e'
    obtain ⟨s, hs, k, k'⟩ := hA.div hg hh e hr.2.1 ht.2.1 (congrArg Pt.fst e')
    have ht₂ := ht.2.2
    rw [← k', ← SemCtx.ext_mul] at ht₂
    obtain ⟨s₂, hs₂, l, l'⟩ := hB.div (L hg hr.2.1) (L hh hs) (congr2 Env.cons k.symm e) hr.2.2
      ht₂ (congrArg Pt.snd e')
    have hss := mk hh hs hs₂
    have es : (s.pair s₂).src = r.tgt := by
      rw [← Pt.pair_eta hr.1.tgt]; exact congr2 Pt.pair k l
    exact ⟨_, hss, es, Arrow.pair_ext (mul hg hh e hr hss es.symm).1 ht.1 k' l'⟩
  case cancel =>
    intro g h r s s' hg hh e hr hs hs' e₁ e₂ k
    have k₁ := hA.cancel hg hh e hr.2.1 hs.2.1 hs'.2.1 (congrArg Pt.fst e₁) (congrArg Pt.fst e₂)
      (congrArg Arrow.fst k)
    have k₂ := congrArg Arrow.snd k
    change B.mul (.cons r.fst g) (.cons s.fst h) r.snd s.snd =
      B.mul (.cons r.fst g) (.cons s'.fst h) r.snd s'.snd at k₂
    have hs₂ := hs'.2.2
    rw [← k₁] at k₂ hs₂
    exact Arrow.pair_ext hs.1 hs'.1 k₁ (hB.cancel (L hg hr.2.1) (L hh hs.2.1) (cmp e e₁) hr.2.2
      hs.2.2 hs₂ (congrArg Pt.snd e₁) (congrArg Pt.snd e₂) k₂)
  case ex_lift =>
    intro g x hg hx
    obtain ⟨r, hr, k⟩ := hA.ex_lift hg hx.2.1
    obtain ⟨s, hs, l⟩ := hB.ex_lift (x := x.snd) (L hg hr) (by
      change B.Ob (.cons r.src g.src) _; rw [k]; exact hx.2.2)
    exact ⟨_, mk hg hr hs, by rw [← Pt.pair_eta hx.1]; exact congr2 Pt.pair k l⟩

/-! ## Identity types -/

/-- A point of an identity type as an arrow from `a` to `b`. -/
def SemTm.path (a b : SemTm M) (γ : Env M) (p : Pt M) : Arrow M := ⟨a.obj γ, b.obj γ, p.toAr⟩

/-- Identity types: the arrows from `a` to `b`.  An arrow of environments connects `p`
and `q` if the square of `p`, `q` and the actions of `a` and `b` commutes. -/
def SemTy.id (A : SemTy M) (a b : SemTm M) : SemTy M :=
  .discrete (.id A.sk) (fun γ p => p.sk = .id A.sk ∧ A.Hom γ.one (a.path b γ p))
    fun g p q => A.mul g g.tgt.one (a.hom g) (a.path b g.tgt q) =
      A.mul g.src.one g (a.path b g.src p) (b.hom g)

theorem GoodTy.id {C : SemCtx M} (hC : GoodCtx C) {A : SemTy M} {a b : SemTm M} (hA : GoodTy C A)
    (ha : GoodTm C A a) (hb : GoodTm C A b) : GoodTy C (.id A a b) := by
  have inj : ∀ {γ : Env M} {p q : Pt M}, p.sk = .id A.sk → q.sk = .id A.sk →
      a.path b γ p = a.path b γ q →
      p = q := by
    intro γ p q h h' e
    rw [← Pt.toPt_toAr h, ← Pt.toPt_toAr h', show p.toAr = q.toAr from congrArg Arrow.ar e]
  refine .discrete hC (fun _ h => h.1) ?_ ?_ ?_ ?_
  · rintro γ p hγ ⟨_, h⟩
    rw [ha.hom_one hγ, hb.hom_one hγ]
    exact (hA.one_mul (hC.one hγ) h).trans (hA.mul_one (hC.one hγ) h).symm
  · rintro g h x y z hg hh e ⟨_, hx⟩ ⟨_, hy⟩ ⟨_, hz⟩ k
    have o₁ := hC.one (hC.src hg)
    have o₂ := hC.one (hC.tgt hg)
    have o₃ := hC.one (hC.tgt hh)
    have ea := congrArg a.obj e
    have eb := congrArg b.obj e
    have hy' : A.Hom h.src.one (a.path b h.src y) := e ▸ hy
    have l : A.mul (C.mul g h) h.tgt.one (a.hom (C.mul g h)) (a.path b h.tgt z) =
        A.mul g h (a.hom g) (A.mul h h.tgt.one (a.hom h) (a.path b h.tgt z)) := by
      rw [ha.hom_mul hg hh e, hA.assoc hg hh o₃ e rfl (ha.hom hg) (ha.hom hh) hz ea rfl,
        hC.mul_one hh]
    have r : A.mul g.src.one (C.mul g h) (a.path b g.src x) (b.hom (C.mul g h)) =
        A.mul g h (a.hom g) (A.mul h.src.one h (a.path b h.src y) (b.hom h)) := by
      have c₁ := hC.one_mul hg
      have c₂ := hC.mul_one hg
      have c₃ := hC.one_mul hh
      rw [hb.hom_mul hg hh e, ← hA.assoc o₁ hg hh rfl e hx (hb.hom hg) (hb.hom hh) rfl eb, ← k,
        c₁]
      have := hA.assoc hg o₂ hh rfl e (ha.hom hg) hy (hb.hom hh) rfl eb
      rw [c₂] at this
      rw [this, e, c₃]
    have hl : A.Hom h (A.mul h h.tgt.one (a.hom h) (a.path b h.tgt z)) := by
      have := hA.mul hh o₃ rfl (ha.hom hh) hz rfl
      rwa [hC.mul_one hh] at this
    have hr : A.Hom h (A.mul h.src.one h (a.path b h.src y) (b.hom h)) := by
      have := hA.mul (hC.one (hC.src hh)) hh rfl hy' (hb.hom hh) rfl
      rwa [hC.one_mul hh] at this
    constructor
    · intro t
      exact hA.cancel hg hh e (ha.hom hg) hl hr ea ea (l.symm.trans (t.trans r))
    · intro t
      exact l.trans ((congrArg _ t).trans r.symm)
  · rintro g x hg ⟨_, hx⟩
    have o₂ := hC.one (hC.tgt hg)
    have ht := hA.mul (hC.one (hC.src hg)) hg rfl hx (hb.hom hg) rfl
    rw [hC.one_mul hg, ← hC.mul_one hg] at ht
    obtain ⟨s, hs, e, k⟩ := hA.div hg o₂ rfl (ha.hom hg) ht rfl
    have et : s.tgt = b.obj g.tgt := congrArg Arrow.tgt k
    have : a.path b g.tgt s.ar.toPt = s := Arrow.ext e.symm et.symm rfl
    refine ⟨s.ar.toPt, ⟨congrArg Skel.id (hA.hom_sk o₂ hs), ?_⟩, ?_⟩
    · rw [this]; exact hs
    · rw [this, k, hC.mul_one hg]
  · rintro g x y z hg _ ⟨h, hy⟩ ⟨h', hz⟩ k k'
    exact inj h h' (hA.cancel hg (hC.one (hC.tgt hg)) rfl (ha.hom hg) hy hz rfl rfl
      (k.trans k'.symm))

end ComputationalPaths.DependentPath
