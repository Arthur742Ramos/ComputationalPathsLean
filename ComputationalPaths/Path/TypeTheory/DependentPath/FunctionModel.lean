/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.TermModel
import Mathlib.Tactic.Choose

/-!
# The groupoid model: dependent functions

* A point of `Π A B` is a functor: it sends points to points and arrows to arrows,
  and it respects identities and composites (`PiOb`).
* An arrow `α` from `f` to `f'` is a natural transformation.  It is stored as a value
  `α r` for each arrow `r` of the domain, not only for each point.  Naturality says
  `α (u ∘ r) = f u ∘ α r` and `α (r ∘ u) = α r ∘ f' u` (`PiHom`).  In this form
  application and abstraction need no transport.
* Outside its domain a function has a fixed value, so two functions are equal as soon
  as they agree on the domain.
* `GoodTy.pi`, `GoodTm.lam`, `GoodTm.app`, `GoodTm.fnExt`: the laws.  Application of
  an abstraction computes on the nose, and extensionality holds because an arrow
  between functions is determined by its values at the points.
-/

namespace ComputationalPaths.DependentPath

open TypedPath

universe u w

variable {G : Graph.{u}} {S : Families.{u} G} {M : Model S} {C : SemCtx M} {A B : SemTy M}

/-! ## The type -/

/-- Functors from `A` to `B` over an environment. -/
structure PiOb (A B : SemTy M) (γ : Env M) (f : Pt M) : Prop where
  sk : f.sk = .fn A.sk B.sk
  ob : ∀ {x}, A.Ob γ x → B.Ob (.cons x γ) (f.app x)
  ob_dflt : ∀ {x}, ¬ A.Ob γ x → x.sk = A.sk → f.app x = .dflt M B.sk
  hom : ∀ {r}, A.Hom γ.one r → B.Hom (.cons r γ.one) ((Arrow.one f).app r)
  hom_dflt : ∀ {r}, ¬ A.Hom γ.one r → r.Of A.sk → f.one.app r = .dflt M B.sk
  one : ∀ {x}, A.Ob γ x → (Arrow.one f).app (.one x) = .one (f.app x)
  mul : ∀ {r s}, A.Hom γ.one r → A.Hom γ.one s → r.tgt = s.src →
    (Arrow.one f).app (A.mul γ.one γ.one r s) =
      B.mul (.cons r γ.one) (.cons s γ.one) ((Arrow.one f).app r) ((Arrow.one f).app s)

/-- Natural transformations over an arrow of environments. -/
structure PiHom (A B : SemTy M) (g : EHom M) (α : Arrow M) : Prop where
  src : PiOb A B g.src α.src
  tgt : PiOb A B g.tgt α.tgt
  sk : α.ar.sk = .fn A.sk B.sk
  hom : ∀ {r}, A.Hom g r → B.Hom (.cons r g) (α.app r)
  dflt : ∀ {r}, ¬ A.Hom g r → r.Of A.sk → α.ar.app r = .dflt M B.sk
  left : ∀ {u r}, A.Hom g.src.one u → A.Hom g r → u.tgt = r.src →
    α.app (A.mul g.src.one g u r) =
      B.mul (.cons u g.src.one) (.cons r g) ((Arrow.one α.src).app u) (α.app r)
  right : ∀ {r u}, A.Hom g r → A.Hom g.tgt.one u → r.tgt = u.src →
    α.app (A.mul g g.tgt.one r u) =
      B.mul (.cons r g) (.cons u g.tgt.one) (α.app r) ((Arrow.one α.tgt).app u)

open Classical in
/-- The composite of natural transformations at an arrow of the domain.  The arrow is split
into two, and the result does not depend on how. -/
noncomputable def piMulAt (A B : SemTy M) (g h : EHom M) (α β t : Arrow M) : Ar M :=
  if H : ∃ q : Arrow M × Arrow M, A.Hom g q.1 ∧ A.Hom h q.2 ∧ q.1.tgt = q.2.src ∧
      A.mul g h q.1 q.2 = t then
    B.mulAr (.cons H.choose.1 g) (.cons H.choose.2 h) (α.app H.choose.1) (β.app H.choose.2)
  else .dflt M B.sk

/-- Dependent functions. -/
noncomputable def SemTy.pi (A B : SemTy M) : SemTy M where
  sk := .fn A.sk B.sk
  Ob := PiOb A B
  Hom := PiHom A B
  mulAr g h α β := .fn A.sk B.sk (piMulAt A B g h α β)

/-- An arrow over an extended context. -/
theorem SemCtx.ext_hom {g : EHom M} {r : Arrow M} (hg : C.Hom g) (hr : A.Hom g r) :
    (C.ext A).Hom (.cons r g) := ⟨_, _, rfl, hg, hr⟩

theorem SemCtx.ext_mul' {g h m : EHom M} {r s : Arrow M} (e : C.mul g h = m) :
    (C.ext A).mul (.cons r g) (.cons s h) = .cons (A.mul g h r s) m := by subst e; rfl

section Pi

variable (hC : GoodCtx C) (hA : GoodTy C A) (hB : GoodTy (C.ext A) B)
include hC hA hB

omit hC hA hB in
/-- Natural transformations are equal if they agree on the arrows of the domain. -/
theorem PiHom.ext {g : EHom M} {α β : Arrow M} (hα : PiHom A B g α)
    (hβ : PiHom A B g β) (h : α.src = β.src) (h' : α.tgt = β.tgt)
    (e : ∀ {r}, A.Hom g r → α.ar.app r = β.ar.app r) : α = β := by
  refine Arrow.ext h h' (Ar.fn_ext hα.sk hβ.sk fun r hr => ?_)
  by_cases k : A.Hom g r
  · exact e k
  · rw [hα.dflt k hr, hβ.dflt k hr]

/-- The composite of natural transformations, at a composite. -/
theorem piMul_app {g h : EHom M} {α β r s : Arrow M} (hg : C.Hom g) (hh : C.Hom h)
    (e : g.tgt = h.src) (hα : PiHom A B g α) (hβ : PiHom A B h β) (eα : α.tgt = β.src)
    (hr : A.Hom g r) (hs : A.Hom h s) (e' : r.tgt = s.src) :
    ((SemTy.pi A B).mul g h α β).app (A.mul g h r s) =
      B.mul (.cons r g) (.cons s h) (α.app r) (β.app s) := by
  have L := fun {g r} => SemCtx.ext_hom (C := C) (A := A) (g := g) (r := r)
  have key : ∀ {r' s'}, A.Hom g r' → A.Hom h s' → r'.tgt = s'.src →
      A.mul g h r' s' = A.mul g h r s →
      B.mul (.cons r' g) (.cons s' h) (α.app r') (β.app s') =
        B.mul (.cons r g) (.cons s h) (α.app r) (β.app s) := by
    intro r' s' hr' hs' f k
    have o := hC.one (hC.tgt hg)
    obtain ⟨u, hu, k₁, k₂⟩ := hA.div (t := r') hg o rfl hr (by rw [hC.mul_one hg]; exact hr')
      (congrArg Arrow.src k.symm :)
    have ku : u.tgt = s'.src := (congrArg Arrow.tgt k₂ :).trans f
    have hu' : A.Hom h.src.one u := e ▸ hu
    have eo : C.mul g.tgt.one h = h := by rw [e]; exact hC.one_mul hh
    have hus := hA.mul' o hh e hu hs' ku eo
    have es : A.mul g.tgt.one h u s' = s := by
      refine hA.cancel hg hh e hr hus hs k₁.symm e' ?_
      rw [← hA.assoc' hg o hh rfl e hr hu hs' k₁.symm ku (hC.mul_one hg) eo, k₂, k]
    rw [← k₂, hα.right hr hu k₁.symm, ← es, show A.mul g.tgt.one h u s' =
      A.mul h.src.one h u s' by rw [e], hβ.left hu' hs' ku, ← eα]
    have := hB.assoc' (L hg hr) (L o hu) (L hh hs') (congr2 Env.cons k₁.symm rfl)
      (congr2 Env.cons ku e) (hα.hom hr) (hα.tgt.hom hu) (hβ.hom hs')
      (congrArg α.tgt.app k₁.symm) (by
        change α.tgt.app u.tgt = β.src.app s'.src; rw [eα, ku])
      (SemCtx.ext_mul' (hC.mul_one hg)) (SemCtx.ext_mul' eo)
    rw [this, e]
  refine Arrow.ext (by rfl) (by rfl) ?_
  have H : ∃ q : Arrow M × Arrow M, A.Hom g q.1 ∧ A.Hom h q.2 ∧ q.1.tgt = q.2.src ∧
      A.mul g h q.1 q.2 = A.mul g h r s := ⟨(r, s), hr, hs, e', rfl⟩
  have k := key H.choose_spec.1 H.choose_spec.2.1 H.choose_spec.2.2.1 H.choose_spec.2.2.2
  have hq := hB.mul (L hg H.choose_spec.1) (L hh H.choose_spec.2.1)
    (congr2 Env.cons H.choose_spec.2.2.1 e) (hα.hom H.choose_spec.1) (hβ.hom H.choose_spec.2.1)
    (by change α.tgt.app _ = β.src.app _; rw [eα, H.choose_spec.2.2.1])
  have hrs := hA.mul hg hh e hr hs e'
  refine (Ar.app_fn (φ := piMulAt A B g h α β) (hA.of hC (hC.mul hg hh e) hrs) ?_).trans ?_
  · rw [piMulAt, dif_pos H]
    refine hB.hom_sk ((hC.ext hA).mul (L hg H.choose_spec.1) (L hh H.choose_spec.2.1) ?_) hq
    exact congr2 Env.cons H.choose_spec.2.2.1 e
  · rw [piMulAt, dif_pos H]; exact congrArg Arrow.ar k

/-- Natural transformations compose. -/
theorem PiHom.mul {g h : EHom M} {α β : Arrow M} (hg : C.Hom g) (hh : C.Hom h)
    (e : g.tgt = h.src) (hα : PiHom A B g α) (hβ : PiHom A B h β) (eα : α.tgt = β.src) :
    PiHom A B (C.mul g h) ((SemTy.pi A B).mul g h α β) := by
  have L := fun {g r} => SemCtx.ext_hom (C := C) (A := A) (g := g) (r := r)
  have hgh := hC.mul hg hh e
  have P := fun {r s} => piMul_app (r := r) (s := s) hC hA hB hg hh e hα hβ eα
  have sp := fun {t} (ht : A.Hom (C.mul g h) t) => hA.split hC hg hh e ht
  refine ⟨hα.src, hβ.tgt, rfl, fun {t} ht => ?_, fun {t} ht k => ?_, fun {u t} hu ht k => ?_,
    fun {t u} ht hu k => ?_⟩
  · obtain ⟨r, s, hr, hs, e', rfl⟩ := sp ht
    rw [P hr hs e']
    exact hB.mul (L hg hr) (L hh hs) (congr2 Env.cons e' e) (hα.hom hr) (hβ.hom hs)
      (by change α.tgt.app _ = β.src.app _; rw [eα, e'])
  · have H : ¬ ∃ q : Arrow M × Arrow M, A.Hom g q.1 ∧ A.Hom h q.2 ∧ q.1.tgt = q.2.src ∧
        A.mul g h q.1 q.2 = t := by
      rintro ⟨q, h₁, h₂, h₃, rfl⟩
      exact ht (hA.mul hg hh e h₁ h₂ h₃)
    refine (Ar.app_fn (φ := piMulAt A B g h α β) k ?_).trans (dif_neg H)
    rw [piMulAt, dif_neg H]; rfl
  · obtain ⟨r, s, hr, hs, e', rfl⟩ := sp ht
    have o := hC.one (hC.src hg)
    have o₁ := hC.one_mul hg
    have k : u.tgt = r.src := k
    have hu : A.Hom g.src.one u := hu
    have a := hA.assoc' o hg hh rfl e hu hr hs k e' o₁ (rfl : C.mul g h = _)
    change _ = B.mul (.cons u g.src.one) (.cons _ _) ((Arrow.one α.src).app u) _
    change ((SemTy.pi A B).mul g h α β).app (A.mul g.src.one (C.mul g h) u _) = _
    rw [← a, P (hA.mul' o hg rfl hu hr k o₁) hs e', P hr hs e', hα.left hu hr k]
    exact hB.assoc' (L o hu) (L hg hr) (L hh hs) (congr2 Env.cons k rfl) (congr2 Env.cons e' e)
      (hα.src.hom hu) (hα.hom hr) (hβ.hom hs) (congrArg α.src.app k)
      (by change α.tgt.app _ = β.src.app _; rw [eα, e']) (SemCtx.ext_mul' o₁)
      (SemCtx.ext_mul' rfl)
  · obtain ⟨r, s, hr, hs, e', rfl⟩ := sp ht
    have o := hC.one (hC.tgt hh)
    have o₁ := hC.mul_one hh
    have k : s.tgt = u.src := k
    have hu : A.Hom h.tgt.one u := hu
    have a := hA.assoc' hg hh o e rfl hr hs hu e' k (rfl : C.mul g h = _) o₁
    change _ = B.mul (.cons _ _) (.cons u h.tgt.one) _ ((Arrow.one β.tgt).app u)
    change ((SemTy.pi A B).mul g h α β).app (A.mul (C.mul g h) h.tgt.one _ u) = _
    rw [a, P hr (hA.mul' hh o rfl hs hu k o₁) e', P hr hs e', hβ.right hs hu k]
    exact (hB.assoc' (L hg hr) (L hh hs) (L o hu) (congr2 Env.cons e' e) (congr2 Env.cons k rfl)
      (hα.hom hr) (hβ.hom hs) (hβ.tgt.hom hu)
      (by change α.tgt.app _ = β.src.app _; rw [eα, e']) (congrArg β.tgt.app k)
      (SemCtx.ext_mul' rfl) (SemCtx.ext_mul' o₁)).symm

omit hC hA hB in
/-- The identity transformation of a functor. -/
theorem PiOb.toHom {γ : Env M} {f : Pt M} (hf : PiOb A B γ f) : PiHom A B γ.one (.one f) where
  src := hf
  tgt := hf
  sk := by
    have := hf.sk
    obtain ⟨_, f⟩ := f; cases this; rfl
  hom := hf.hom
  dflt := hf.hom_dflt
  left := hf.mul
  right := hf.mul

/-- A natural transformation whose values are solutions of an equation: for `α` over `g`
and `τ` over `g ∘ h` with the same start there is `β` over `h` with `α ∘ β = τ`. -/
private theorem PiHom.div {g h : EHom M} {α τ : Arrow M} (hg : C.Hom g) (hh : C.Hom h)
    (e : g.tgt = h.src) (hα : PiHom A B g α) (hτ : PiHom A B (C.mul g h) τ)
    (eα : α.src = τ.src) :
    ∃ β, PiHom A B h β ∧ β.src = α.tgt ∧ (SemTy.pi A B).mul g h α β = τ := by
  have L := fun {g r} => SemCtx.ext_hom (C := C) (A := A) (g := g) (r := r)
  have hgh := hC.mul hg hh e
  have hE := hC.ext hA
  have back := fun {s} (hs : A.Hom h s) => hA.back hC (y := s.src) hg (e ▸ hA.src hh hs)
  -- the defining property of the value at `s`
  let Q : Arrow M → Arrow M → Prop := fun s q => ∀ {r}, A.Hom g r → r.tgt = s.src →
    B.mul (.cons r g) (.cons s h) (α.app r) q = τ.app (A.mul g h r s)
  have ex : ∀ s, ∃ q, A.Hom h s →
      B.Hom (.cons s h) q ∧ q.src = α.tgt.app s.src ∧ q.tgt = τ.tgt.app s.tgt ∧ Q s q := by
    intro s
    refine (Classical.em (A.Hom h s)).elim (fun hs => ?_) fun hs => ⟨s, fun k => absurd k hs⟩
    obtain ⟨r, hr, k⟩ := back hs
    have hrs := hA.mul hg hh e hr hs k
    have t := hτ.hom hrs
    rw [← SemCtx.ext_mul' (C := C) (A := A) rfl] at t
    obtain ⟨q, hq, k₁, k₂⟩ := hB.div (L hg hr) (L hh hs) (congr2 Env.cons k e) (hα.hom hr) t
      (congrArg (fun f => f.app r.src) eα :)
    refine ⟨q, fun _ => ⟨hq, k₁.trans (congrArg α.tgt.app k :), (congrArg Arrow.tgt k₂ :),
      fun {r'} hr' k' => ?_⟩⟩
    obtain ⟨u, hu, l₁, l₂, l₃⟩ := hA.rdiv hC hg hr hr' (k.trans k'.symm)
    have o := hC.one (hC.src hg)
    have o₁ := hC.one_mul hg
    have o₂ : C.mul g.src.one (C.mul g h) = C.mul g h := hC.one_mul hgh
    rw [← l₃, hα.left hu hr l₂, hA.assoc' o hg hh rfl e hu hr hs l₂ k o₁ rfl]
    rw [hB.assoc' (L o hu) (L hg hr) (L hh hs) (congr2 Env.cons l₂ rfl) (congr2 Env.cons k e)
      (hα.src.hom hu) (hα.hom hr) hq (congrArg α.src.app l₂) k₁.symm (SemCtx.ext_mul' o₁)
      (SemCtx.ext_mul' rfl), k₂, eα]
    exact (hτ.left (u := u) hu hrs l₂).symm
  choose q hq using ex
  have uniq : ∀ {s p p'}, A.Hom h s → B.Hom (.cons s h) p → B.Hom (.cons s h) p' →
      p.src = α.tgt.app s.src → p'.src = α.tgt.app s.src →
      (∀ {r}, A.Hom g r → r.tgt = s.src → B.mul (.cons r g) (.cons s h) (α.app r) p =
        B.mul (.cons r g) (.cons s h) (α.app r) p') → p = p' := by
    intro s p p' hs hp hp' k k' l
    obtain ⟨r, hr, m⟩ := back hs
    exact hB.cancel (L hg hr) (L hh hs) (congr2 Env.cons m e) (hα.hom hr) hp hp'
      ((congrArg α.tgt.app m).trans k.symm) ((congrArg α.tgt.app m).trans k'.symm) (l hr m)
  classical
  let β : Arrow M := ⟨α.tgt, τ.tgt, .fn A.sk B.sk fun s =>
    if A.Hom h s then (q s).ar else .dflt M B.sk⟩
  have app : ∀ {s}, A.Hom h s → β.app s = q s := by
    intro s hs
    refine Arrow.ext (hq s hs).2.1.symm (hq s hs).2.2.1.symm ?_
    refine (Ar.app_fn (φ := fun s => if A.Hom h s then (q s).ar else .dflt M B.sk)
      (hA.of hC hh hs) ?_).trans (if_pos hs)
    rw [if_pos hs]; exact hB.hom_sk (L hh hs) (hq s hs).1
  have hβ : PiHom A B h β := by
    refine ⟨e ▸ hα.tgt, hτ.tgt, rfl, fun hs => app hs ▸ (hq _ hs).1, fun {s} hs k => ?_,
      fun {u s} hu hs k => ?_, fun {s v} hs hv k => ?_⟩
    · refine (Ar.app_fn (φ := fun s => if A.Hom h s then (q s).ar else .dflt M B.sk) k
        ?_).trans (if_neg hs)
      rw [if_neg hs]; rfl
    · have o := hC.one (hC.src hh)
      have o₁ := hC.one_mul hh
      have o₂ : C.mul g h.src.one = g := by rw [← e]; exact hC.mul_one hg
      have hα' : PiOb A B h.src α.tgt := e ▸ hα.tgt
      have hus := hA.mul' o hh rfl hu hs k o₁
      have hqs := hq s hs
      have m : ((Arrow.one α.tgt).app u).tgt = (q s).src :=
        (congrArg α.tgt.app k).trans hqs.2.1.symm
      rw [app hus, app hs]
      refine uniq hus (hq _ hus).1 (hB.mul' (L o hu) (L hh hs) (congr2 Env.cons k rfl)
        (hα'.hom hu) hqs.1 m (SemCtx.ext_mul' o₁)) (hq _ hus).2.1 rfl fun {r} hr l => ?_
      have l : r.tgt = u.src := l
      rw [(hq _ hus).2.2.2 hr l]
      have a := hB.assoc' (L hg hr) (L o hu) (L hh hs) (congr2 Env.cons l e)
        (congr2 Env.cons k rfl) (hα.hom hr) (hα'.hom hu) hqs.1 (congrArg α.tgt.app l) m
        (SemCtx.ext_mul' o₂) (SemCtx.ext_mul' o₁)
      have c := hα.right hr (e ▸ hu) l
      rw [e] at c
      rw [← a, ← c, hqs.2.2.2 (hA.mul' hg o e hr hu l o₂) k,
        hA.assoc' hg o hh e rfl hr hu hs l k o₂ o₁]
    · have o := hC.one (hC.tgt hh)
      have o₁ := hC.mul_one hh
      have hsv := hA.mul' hh o rfl hs hv k o₁
      have hqs := hq s hs
      have m : (q s).tgt = ((Arrow.one τ.tgt).app v).src :=
        hqs.2.2.1.trans (congrArg τ.tgt.app k)
      rw [app hsv, app hs]
      refine uniq hsv (hq _ hsv).1 (hB.mul' (L hh hs) (L o hv) (congr2 Env.cons k rfl)
        hqs.1 (hτ.tgt.hom hv) m (SemCtx.ext_mul' o₁)) (hq _ hsv).2.1 hqs.2.1 fun {r} hr l => ?_
      have l : r.tgt = s.src := l
      have hrs := hA.mul hg hh e hr hs l
      rw [(hq _ hsv).2.2.2 hr l]
      have a := hB.assoc' (L hg hr) (L hh hs) (L o hv) (congr2 Env.cons l e)
        (congr2 Env.cons k rfl) (hα.hom hr) hqs.1 (hτ.tgt.hom hv)
        ((congrArg α.tgt.app l).trans hqs.2.1.symm) m (SemCtx.ext_mul' rfl) (SemCtx.ext_mul' o₁)
      rw [← a, hqs.2.2.2 hr l, ← hA.assoc' hg hh o e rfl hr hs hv l k rfl o₁]
      exact hτ.right (r := A.mul g h r s) hrs hv k
  refine ⟨β, hβ, rfl, PiHom.ext (PiHom.mul hC hA hB hg hh e hα hβ rfl) hτ eα rfl
    fun {t} ht => ?_⟩
  obtain ⟨r, s, hr, hs, e', rfl⟩ := hA.split hC hg hh e ht
  have k := piMul_app hC hA hB hg hh e hα hβ rfl hr hs e'
  rw [app hs, (hq s hs).2.2.2 hr e'] at k
  exact (congrArg Arrow.ar k :)

/-- A functor can be moved along an arrow of environments. -/
private theorem PiOb.ex_lift {g : EHom M} {f : Pt M} (hg : C.Hom g) (hf : PiOb A B g.src f) :
    ∃ α, PiHom A B g α ∧ α.src = f := by
  have L := fun {g r} => SemCtx.ext_hom (C := C) (A := A) (g := g) (r := r)
  have hE := hC.ext hA
  have o := hC.one (hC.src hg)
  have o' := hC.one (hC.tgt hg)
  have o₁ := hC.one_mul hg
  have o₂ := hC.mul_one hg
  have o₃ : C.mul g.src.one g.src.one = g.src.one := hC.one_mul o
  have o₄ : C.mul g.tgt.one g.tgt.one = g.tgt.one := hC.one_mul o'
  -- for each `y` an arrow `ρ y` to it, and an arrow `l y` over that one from `f`
  have ex : ∀ y, ∃ q : Arrow M × Arrow M, A.Ob g.tgt y → A.Hom g q.1 ∧ q.1.tgt = y ∧
      B.Hom (.cons q.1 g) q.2 ∧ q.2.src = f.app q.1.src := by
    intro y
    refine (Classical.em (A.Ob g.tgt y)).elim (fun hy => ?_)
      fun hy => ⟨(.one y, .one y), fun k => absurd k hy⟩
    obtain ⟨r, hr, k⟩ := hA.back hC hg hy
    obtain ⟨q, hq, k'⟩ := hB.ex_lift (x := f.app r.src) (L hg hr) (hf.ob (hA.src hg hr))
    exact ⟨(r, q), fun _ => ⟨hr, k, hq, k'⟩⟩
  choose q hq using ex
  let ρ := fun y => (q y).1
  let l := fun y => (q y).2
  have hρ : ∀ {y}, A.Ob g.tgt y → A.Hom g (ρ y) := fun hy => (hq _ hy).1
  have eρ : ∀ {y}, A.Ob g.tgt y → (ρ y).tgt = y := fun hy => (hq _ hy).2.1
  have hl : ∀ {y}, A.Ob g.tgt y → B.Hom (.cons (ρ y) g) (l y) := fun hy => (hq _ hy).2.2.1
  have el : ∀ {y}, A.Ob g.tgt y → (l y).src = f.app (ρ y).src := fun hy => (hq _ hy).2.2.2
  let F := fun u => (Arrow.one f).app u
  -- the values of the transformation
  have ex : ∀ r, ∃ a, A.Hom g r → B.Hom (.cons r g) a ∧ a.src = f.app r.src ∧
      a.tgt = (l r.tgt).tgt ∧ ∀ {u}, A.Hom g.src.one u → u.tgt = (ρ r.tgt).src →
        A.mul g.src.one g u (ρ r.tgt) = r →
          a = B.mul (.cons u g.src.one) (.cons (ρ r.tgt) g) (F u) (l r.tgt) := by
    intro r
    refine (Classical.em (A.Hom g r)).elim (fun hr => ?_) fun hr => ⟨r, fun k => absurd k hr⟩
    have hy := hA.tgt hg hr
    obtain ⟨u, hu, k₁, k₂, k₃⟩ := hA.rdiv hC hg (hρ hy) hr (eρ hy)
    refine ⟨B.mul (.cons u g.src.one) (.cons (ρ r.tgt) g) (F u) (l r.tgt), fun _ => ⟨?_,
      congrArg f.app k₁, rfl, fun {u'} hu' k k' => ?_⟩⟩
    · have := hB.mul' (L o hu) (L hg (hρ hy)) (congr2 Env.cons k₂ rfl) (hf.hom hu) (hl hy)
        ((congrArg f.app k₂).trans (el hy).symm) (SemCtx.ext_mul' o₁)
      rwa [k₃] at this
    · rw [hA.rcancel hC hg (hρ hy) hu hu' k₂ k (k₃.trans k'.symm)]
  choose a ha using ex
  have aLeft : ∀ {u r}, A.Hom g.src.one u → A.Hom g r → u.tgt = r.src →
      a (A.mul g.src.one g u r) = B.mul (.cons u g.src.one) (.cons r g) (F u) (a r) := by
    intro u r hu hr k
    have hy := hA.tgt hg hr
    have hur := hA.mul' o hg rfl hu hr k o₁
    obtain ⟨v, hv, k₁, k₂, k₃⟩ := hA.rdiv hC hg (hρ hy) hr (eρ hy)
    have k' := k.trans k₁.symm
    have huv := hA.mul' o o rfl hu hv k' o₃
    rw [(ha r hr).2.2.2 hv k₂ k₃, (ha _ hur).2.2.2 (u := A.mul g.src.one g.src.one u v) huv k₂
      (by rw [show (A.mul g.src.one g u r).tgt = r.tgt from rfl,
        hA.assoc' o o hg rfl rfl hu hv (hρ hy) k' k₂ o₃ o₁, k₃])]
    change B.mul _ _ ((Arrow.one f).app (A.mul g.src.one g.src.one u v)) _ = _
    rw [hf.mul hu hv k']
    have := hB.assoc' (L o hu) (L o hv) (L hg (hρ hy)) (congr2 Env.cons k' rfl)
      (congr2 Env.cons k₂ rfl) (hf.hom hu) (hf.hom hv) (hl hy) (congrArg f.app k')
      ((congrArg f.app k₂).trans (el hy).symm) (SemCtx.ext_mul' o₃) (SemCtx.ext_mul' o₁)
    rw [k₃] at this
    exact this
  -- the values of the new functor on arrows
  have ex : ∀ v, ∃ b, A.Hom g.tgt.one v → B.Hom (.cons v g.tgt.one) b ∧
      b.src = (l v.src).tgt ∧ b.tgt = (l v.tgt).tgt ∧ ∀ {r}, A.Hom g r → r.tgt = v.src →
        B.mul (.cons r g) (.cons v g.tgt.one) (a r) b = a (A.mul g g.tgt.one r v) := by
    intro v
    refine (Classical.em (A.Hom g.tgt.one v)).elim (fun hv => ?_)
      fun hv => ⟨v, fun k => absurd k hv⟩
    have hy : A.Ob g.tgt v.src := hA.src o' hv
    have hrv := hA.mul' hg o' rfl (hρ hy) hv (eρ hy) o₂
    have h₁ := ha _ (hρ hy)
    have h₂ := ha _ hrv
    have t := h₂.1
    rw [← SemCtx.ext_mul' (C := C) (A := A) o₂] at t
    obtain ⟨b, hb, k₁, k₂⟩ := hB.div (L hg (hρ hy)) (L o' hv) (congr2 Env.cons (eρ hy) rfl) h₁.1
      t (h₁.2.1.trans h₂.2.1.symm)
    have k₁ : b.src = (l v.src).tgt := by rw [k₁, h₁.2.2.1, eρ hy]
    refine ⟨b, fun _ => ⟨hb, k₁, (congrArg Arrow.tgt k₂ :).trans h₂.2.2.1, fun {r} hr k => ?_⟩⟩
    obtain ⟨u, hu, m₁, m₂, m₃⟩ := hA.rdiv hC hg (hρ hy) hr ((eρ hy).trans k.symm)
    rw [← m₃, aLeft hu (hρ hy) m₂]
    have := hB.assoc' (L o hu) (L hg (hρ hy)) (L o' hv) (congr2 Env.cons m₂ rfl)
      (congr2 Env.cons (eρ hy) rfl) (hf.hom hu) h₁.1 hb
      ((congrArg f.app m₂).trans h₁.2.1.symm) (by rw [h₁.2.2.1, eρ hy, k₁])
      (SemCtx.ext_mul' o₁) (SemCtx.ext_mul' o₂)
    refine this.trans ?_
    rw [k₂, hA.assoc' o hg o' rfl rfl hu (hρ hy) hv m₂ (eρ hy) o₁ o₂]
    exact (aLeft hu hrv m₂).symm
  choose b hb using ex
  have uniq : ∀ {v p p'}, A.Hom g.tgt.one v → B.Hom (.cons v g.tgt.one) p →
      B.Hom (.cons v g.tgt.one) p' → p.src = (l v.src).tgt → p'.src = (l v.src).tgt →
      (∀ {r}, A.Hom g r → r.tgt = v.src → B.mul (.cons r g) (.cons v g.tgt.one) (a r) p =
        B.mul (.cons r g) (.cons v g.tgt.one) (a r) p') → p = p' := by
    intro v p p' hv hp hp' k k' m
    have hy : A.Ob g.tgt v.src := hA.src o' hv
    have h₁ := ha _ (hρ hy)
    have e : (a (ρ v.src)).tgt = (l v.src).tgt := by rw [h₁.2.2.1, eρ hy]
    exact hB.cancel (L hg (hρ hy)) (L o' hv) (congr2 Env.cons (eρ hy) rfl) h₁.1 hp hp'
      (e.trans k.symm) (e.trans k'.symm) (m (hρ hy) (eρ hy))
  classical
  let f' : Pt M := .fn A.sk B.sk (fun y => if A.Ob g.tgt y then (l y).tgt else .dflt M B.sk)
    fun v => if A.Hom g.tgt.one v then (b v).ar else .dflt M B.sk
  have obl : ∀ {y}, A.Ob g.tgt y → B.Ob (.cons y g.tgt) (l y).tgt := by
    intro y hy
    have := hB.tgt (L hg (hρ hy)) (hl hy)
    change B.Ob (.cons (ρ y).tgt g.tgt) _ at this
    rwa [eρ hy] at this
  have app : ∀ {y}, A.Ob g.tgt y → f'.app y = (l y).tgt := by
    intro y hy
    refine (Pt.app_fn (f := fun y => if A.Ob g.tgt y then (l y).tgt else .dflt M B.sk)
      (hA.ob_sk (hC.tgt hg) hy) ?_).trans (if_pos hy)
    rw [if_pos hy]; exact hB.ob_sk ⟨_, _, rfl, hC.tgt hg, hy⟩ (obl hy)
  have app₁ : ∀ {v}, A.Hom g.tgt.one v → (Arrow.one f').app v = b v := by
    intro v hv
    refine Arrow.ext ((app (hA.src o' hv)).trans (hb v hv).2.1.symm)
      ((app (hA.tgt o' hv :)).trans (hb v hv).2.2.1.symm) ?_
    refine (Ar.app_fn (φ := fun v => if A.Hom g.tgt.one v then (b v).ar else .dflt M B.sk)
      (hA.of hC o' hv) ?_).trans (if_pos hv)
    rw [if_pos hv]; exact hB.hom_sk (L o' hv) (hb v hv).1
  have aOne : ∀ {r}, A.Hom g r →
      B.mul (.cons r g) (.cons (.one r.tgt) g.tgt.one) (a r) (.one (a r).tgt) = a r :=
    fun hr => hB.mul_one (L hg hr) (ha _ hr).1
  have hf' : PiOb A B g.tgt f' := by
    refine ⟨rfl, fun hy => app hy ▸ obl hy, fun {y} hy k => ?_, fun hv => app₁ hv ▸ (hb _ hv).1,
      fun {v} hv k => ?_, fun {y} hy => ?_, fun {v w} hv hw k => ?_⟩
    · refine (Pt.app_fn (f := fun y => if A.Ob g.tgt y then (l y).tgt else .dflt M B.sk) k
        ?_).trans (if_neg hy)
      rw [if_neg hy]; rfl
    · refine (Ar.app_fn (φ := fun v => if A.Hom g.tgt.one v then (b v).ar else .dflt M B.sk)
        k ?_).trans (if_neg hv)
      rw [if_neg hv]; rfl
    · have h1 := hA.one (hC.tgt hg) hy
      have hyE : (C.ext A).Ob (.cons y g.tgt) := ⟨_, _, rfl, hC.tgt hg, hy⟩
      rw [app₁ h1, app hy]
      refine uniq h1 (hb _ h1).1 (hB.one hyE (obl hy)) (hb _ h1).2.1 rfl fun {r} hr m => ?_
      have m : r.tgt = y := m
      subst m
      rw [(hb _ h1).2.2.2 hr rfl, hA.mul_one hg hr, ← (ha r hr).2.2.1, aOne hr]
    · have hvw := hA.mul' o' o' rfl hv hw k o₄
      have e₁ : (b v).tgt = (b w).src := by rw [(hb v hv).2.2.1, (hb w hw).2.1, k]
      rw [app₁ hvw, app₁ hv, app₁ hw]
      refine uniq hvw (hb _ hvw).1 (hB.mul' (L o' hv) (L o' hw) (congr2 Env.cons k rfl)
        (hb v hv).1 (hb w hw).1 e₁ (SemCtx.ext_mul' o₄)) (hb _ hvw).2.1 (hb v hv).2.1
        fun {r} hr m => ?_
      have m : r.tgt = v.src := m
      have e₂ : (a r).tgt = (b v).src := by rw [(ha r hr).2.2.1, (hb v hv).2.1, m]
      have hrv := hA.mul' hg o' rfl hr hv m o₂
      rw [(hb _ hvw).2.2.2 hr m]
      have := hB.assoc' (L hg hr) (L o' hv) (L o' hw) (congr2 Env.cons m rfl)
        (congr2 Env.cons k rfl) (ha r hr).1 (hb v hv).1 (hb w hw).1 e₂ e₁ (SemCtx.ext_mul' o₂)
        (SemCtx.ext_mul' o₄)
      rw [← this, (hb v hv).2.2.2 hr m, (hb w hw).2.2.2 hrv k,
        hA.assoc' hg o' o' rfl rfl hr hv hw m k o₂ o₄]
  let α : Arrow M := ⟨f, f', .fn A.sk B.sk fun r => if A.Hom g r then (a r).ar else .dflt M B.sk⟩
  have appα : ∀ {r}, A.Hom g r → α.app r = a r := by
    intro r hr
    refine Arrow.ext (ha r hr).2.1.symm ((app (hA.tgt hg hr)).trans (ha r hr).2.2.1.symm) ?_
    refine (Ar.app_fn (φ := fun r => if A.Hom g r then (a r).ar else .dflt M B.sk)
      (hA.of hC hg hr) ?_).trans (if_pos hr)
    rw [if_pos hr]; exact hB.hom_sk (L hg hr) (ha r hr).1
  refine ⟨α, ⟨hf, hf', rfl, fun hr => appα hr ▸ (ha _ hr).1, fun {r} hr k => ?_,
    fun hu hr k => ?_, fun {r v} hr hv k => ?_⟩, rfl⟩
  · refine (Ar.app_fn (φ := fun r => if A.Hom g r then (a r).ar else .dflt M B.sk) k
      ?_).trans (if_neg hr)
    rw [if_neg hr]; rfl
  · rw [appα (hA.mul' o hg rfl hu hr k o₁), appα hr]
    exact aLeft hu hr k
  · rw [appα (hA.mul' hg o' rfl hr hv k o₂), appα hr]
    change _ = B.mul _ _ _ ((Arrow.one f').app v)
    rw [app₁ hv]
    exact ((hb v hv).2.2.2 hr k).symm

/-- **Dependent functions** form a fibration of groupoids. -/
theorem GoodTy.pi : GoodTy C (.pi A B) := by
  have mul := fun {g h α β} (hg : C.Hom g) (hh : C.Hom h) (e : g.tgt = h.src)
    (hα : PiHom A B g α) (hβ : PiHom A B h β) (e' : α.tgt = β.src) =>
      PiHom.mul hC hA hB hg hh e hα hβ e'
  have L := fun {g r} => SemCtx.ext_hom (C := C) (A := A) (g := g) (r := r)
  refine ⟨fun _ h => h.sk, fun _ h => h.sk, fun _ h => h.src, fun _ h => h.tgt,
    fun _ h => h.toHom, mul, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g α hg hα
    have o := hC.one (hC.src hg)
    have k := mul o hg rfl (hα.src.toHom) hα rfl
    rw [hC.one_mul hg] at k
    refine PiHom.ext k hα rfl rfl fun {r} hr => ?_
    have h1 := hA.one (hC.src hg) (hA.src hg hr)
    have := piMul_app hC hA hB o hg rfl (hα.src.toHom) hα rfl h1 hr rfl
    rw [hA.one_mul hg hr, hα.src.one (hA.src hg hr)] at this
    exact congrArg Arrow.ar (this.trans (hB.one_mul (L hg hr) (hα.hom hr)))
  · intro g α hg hα
    have o := hC.one (hC.tgt hg)
    have k := mul hg o rfl hα (hα.tgt.toHom) rfl
    rw [hC.mul_one hg] at k
    refine PiHom.ext k hα rfl rfl fun {r} hr => ?_
    have h1 := hA.one (hC.tgt hg) (hA.tgt hg hr)
    have := piMul_app hC hA hB hg o rfl hα (hα.tgt.toHom) rfl hr h1 rfl
    rw [hA.mul_one hg hr, hα.tgt.one (hA.tgt hg hr)] at this
    exact congrArg Arrow.ar (this.trans (hB.mul_one (L hg hr) (hα.hom hr)))
  · intro g h k α β τ hg hh hk e f hα hβ hτ e' f'
    have hgh := hC.mul hg hh e
    have hhk := hC.mul hh hk f
    have h₁ := mul hgh hk f (mul hg hh e hα hβ e') hτ f'
    have h₂ := mul hg hhk e hα (mul hh hk f hβ hτ f') e'
    rw [hC.assoc hg hh hk e f] at h₁
    refine PiHom.ext h₁ h₂ rfl rfl fun {t} ht => ?_
    obtain ⟨r, s, hr, hs, l, rfl⟩ := hA.split hC hg hhk e ht
    obtain ⟨s, w, hs', hw, l', rfl⟩ := hA.split hC hh hk f hs
    have l : r.tgt = s.src := l
    have hrs := hA.mul hg hh e hr hs' l
    have k₂ := piMul_app hC hA hB hg hhk e hα (mul hh hk f hβ hτ f') e' hr hs l
    rw [piMul_app hC hA hB hh hk f hβ hτ f' hs' hw l'] at k₂
    have k₁ := piMul_app hC hA hB hgh hk f (mul hg hh e hα hβ e') hτ f' hrs hw l'
    rw [piMul_app hC hA hB hg hh e hα hβ e' hr hs' l, hA.assoc hg hh hk e f hr hs' hw l l'] at k₁
    refine congrArg Arrow.ar (k₁.trans (Eq.trans ?_ k₂.symm))
    exact hB.assoc (L hg hr) (L hh hs') (L hk hw) (congr2 Env.cons l e) (congr2 Env.cons l' f)
      (hα.hom hr) (hβ.hom hs') (hτ.hom hw) (by change α.tgt.app _ = β.src.app _; rw [e', l])
      (by change β.tgt.app _ = τ.src.app _; rw [f', l'])
  · intro g h α τ hg hh e hα hτ e'
    exact PiHom.div hC hA hB hg hh e hα hτ e'
  · intro g h α β β' hg hh e hα hβ hβ' e₁ e₂ k
    refine PiHom.ext hβ hβ' (e₁.symm.trans e₂) (congrArg Arrow.tgt k :) fun {s} hs => ?_
    obtain ⟨r, hr, l⟩ := hA.back hC (y := s.src) hg (e ▸ hA.src hh hs)
    have k₁ := piMul_app hC hA hB hg hh e hα hβ e₁ hr hs l
    have k₂ := piMul_app hC hA hB hg hh e hα hβ' e₂ hr hs l
    rw [k] at k₁
    exact congrArg Arrow.ar (hB.cancel (L hg hr) (L hh hs) (congr2 Env.cons l e) (hα.hom hr)
      (hβ.hom hs) (hβ'.hom hs) (by change α.tgt.app _ = β.src.app _; rw [e₁, l])
      (by change α.tgt.app _ = β'.src.app _; rw [e₂, l]) (k₁.symm.trans k₂))
  · intro g f hg hf
    exact hf.ex_lift hC hA hB hg

end Pi

/-! ## Terms -/

open Classical in
/-- Abstraction. -/
noncomputable def SemTm.lam (A B : SemTy M) (b : SemTm M) : SemTm M where
  obj γ := .fn A.sk B.sk (fun x => if A.Ob γ x then b.obj (.cons x γ) else .dflt M B.sk)
    fun r => if A.Hom γ.one r then b.arr (.cons r γ.one) else .dflt M B.sk
  arr g := .fn A.sk B.sk fun r => if A.Hom g r then b.arr (.cons r g) else .dflt M B.sk

/-- An abstraction at a point of the domain. -/
theorem SemTm.lam_app_obj {b : SemTm M} {γ : Env M} {x : Pt M} (hk : x.sk = A.sk)
    (hx : A.Ob γ x) (hb : (b.obj (.cons x γ)).sk = B.sk) :
    ((SemTm.lam A B b).obj γ).app x = b.obj (.cons x γ) := by
  classical
  refine (Pt.app_fn (f := fun x => if A.Ob γ x then b.obj (.cons x γ) else .dflt M B.sk)
    (φ := fun r => if A.Hom γ.one r then b.arr (.cons r γ.one) else .dflt M B.sk)
    hk ?_).trans (if_pos hx)
  rw [if_pos hx]; exact hb

/-- An abstraction at an arrow of the domain. -/
theorem SemTm.lam_app_arr {b : SemTm M} {g : EHom M} {r : Arrow M} (hk : r.Of A.sk)
    (hr : A.Hom g r) (hb : (b.arr (.cons r g)).sk = B.sk) :
    ((SemTm.lam A B b).arr g).app r = b.arr (.cons r g) := by
  classical
  refine (Ar.app_fn (φ := fun r => if A.Hom g r then b.arr (.cons r g) else .dflt M B.sk)
    hk ?_).trans (if_pos hr)
  rw [if_pos hr]; exact hb

/-- Application. -/
noncomputable def SemTm.app (f a : SemTm M) : SemTm M :=
  ⟨fun γ => (f.obj γ).app (a.obj γ), fun g => (f.arr g).app (a.hom g)⟩

/-- The value at a point of a term of `Π x, Id (f x) (f' x)`, as an arrow.  A path of
the base gets the loop `M.bend`. -/
noncomputable def SemTm.pathAt (f f' h : SemTm M) (γ : Env M) (x : Pt M) : Arrow M :=
  .bend ⟨(f.obj γ).app x, (f'.obj γ).app x, ((h.obj γ).app x).toAr⟩

/-- The value of a path `p` between functions at `a`. -/
noncomputable def SemTm.valueAt (p a : SemTm M) : SemTm M :=
  .ofPath fun γ => ((p.obj γ).toAr.app (.one (a.obj γ))).toPt

open Classical in
/-- Extensionality: a path `h x` between `f x` and `f' x` for each `x` gives a path from
`f` to `f'`.  Its value at an arrow is the value of `f` followed by `h` at the end. -/
noncomputable def SemTm.fnExt (A B : SemTy M) (f f' h : SemTm M) : SemTm M := .ofPath fun γ =>
  (Ar.fn A.sk B.sk fun r =>
    if A.Hom γ.one r then B.mulAr (.cons r γ.one) (Env.cons r.tgt γ).one
      ((Arrow.one (f.obj γ)).app r) (f.pathAt f' h γ r.tgt)
    else .dflt M B.sk).toPt

/-- The value of an extensionality path at an arrow of the domain. -/
theorem SemTm.fnExt_app {f f' h : SemTm M} {γ : Env M} {r : Arrow M} (hk : r.Of A.sk)
    (hr : A.Hom γ.one r) (hb : (B.mulAr (.cons r γ.one) (Env.cons r.tgt γ).one
      ((Arrow.one (f.obj γ)).app r) (f.pathAt f' h γ r.tgt)).sk = B.sk) :
    ((SemTm.fnExt A B f f' h).obj γ).toAr.app r = B.mulAr (.cons r γ.one) (Env.cons r.tgt γ).one
      ((Arrow.one (f.obj γ)).app r) (f.pathAt f' h γ r.tgt) := by
  classical
  refine (Ar.app_fn (φ := fun r => if A.Hom γ.one r then B.mulAr (.cons r γ.one)
    (Env.cons r.tgt γ).one ((Arrow.one (f.obj γ)).app r) (f.pathAt f' h γ r.tgt)
      else .dflt M B.sk) hk ?_).trans (if_pos hr)
  rw [if_pos hr]; exact hb

/-- Arrows of the type `B` can bend. -/
structure SemTy.Bends (C : SemCtx M) (B : SemTy M) : Prop where
  hom : ∀ {g r}, C.Hom g → B.Hom g r → B.Hom g r.bend
  /-- Bent sides keep a square commutative. -/
  square : ∀ {g : EHom M} {p q a b : Arrow M}, C.Hom g.src.one → C.Hom g.tgt.one →
    B.Hom g p → B.Hom g q → B.Hom g.src.one a → B.Hom g.tgt.one b → p.tgt = b.src →
    a.tgt = q.src → B.mul g g.tgt.one p b = B.mul g.src.one g a q →
      B.mul g g.tgt.one p b.bend = B.mul g.src.one g a.bend q

private theorem bend_hom (hB : GoodTy C B) (h : B.sk ≠ .base) (h' : B.sk ≠ .set) {g : EHom M}
    {r : Arrow M} (hg : C.Hom g) (hr : B.Hom g r) : r.bend = r :=
  Arrow.ext rfl rfl (Ar.bend_of_ne (by rwa [hB.hom_sk hg hr]) (by rwa [hB.hom_sk hg hr]))

private theorem bend_square (hB : GoodTy C B) (h : B.sk ≠ .base) (h' : B.sk ≠ .set) {g : EHom M}
    {p q a b : Arrow M} (h₀ : C.Hom g.src.one) (h₁ : C.Hom g.tgt.one) (ha : B.Hom g.src.one a)
    (hb : B.Hom g.tgt.one b) (e : B.mul g g.tgt.one p b = B.mul g.src.one g a q) :
    B.mul g g.tgt.one p b.bend = B.mul g.src.one g a.bend q := by
  rw [bend_hom hB h h' h₀ ha, bend_hom hB h h' h₁ hb]; exact e

/-- Away from the base and the universe nothing bends. -/
theorem SemTy.Bends.of_ne (hB : GoodTy C B) (h : B.sk ≠ .base) (h' : B.sk ≠ .set) : B.Bends C :=
  ⟨fun hg hr => (bend_hom hB h h' hg hr).symm ▸ hr,
    fun h₀ h₁ _ _ ha hb _ _ e => bend_square hB h h' h₀ h₁ ha hb e⟩

/-- Arrows of a groupoid can bend by a natural loop. -/
theorem SemTy.Bends.gpd {N : Gpd.{w}} {k : Skel} {pt : N.Ob → Pt M} {ar : N.Ar → Ar M}
    (c : IsCopy k pt ar) {l : N.Ob → N.Ar} (sl : ∀ v, N.src (l v) = v) (tl : ∀ v, N.tgt (l v) = v)
    (nat : ∀ p, N.mul (l (N.src p)) p (tl _) = N.mul p (l (N.tgt p)) (sl _).symm)
    (hb : ∀ p, (ar p).bend = ar (N.mul p (l (N.tgt p)) (sl _).symm)) :
    (SemTy.gpd k pt ar).Bends C where
  hom := by
    rintro _ _ _ ⟨p, rfl⟩
    refine ⟨N.mul p (l (N.tgt p)) (sl _).symm, ?_⟩
    rw [N.src_mul, N.tgt_mul, tl, ← hb]; rfl
  square := by
    rintro _ _ _ _ _ _ _ ⟨p, rfl⟩ ⟨q, rfl⟩ ⟨a, rfl⟩ ⟨b, rfl⟩ e e' h
    have e : N.tgt p = N.src b := c.pt_inj e
    have e' : N.tgt a = N.src q := c.pt_inj e'
    refine Arrow.ext (congrArg Arrow.src h :) (congrArg Arrow.tgt h :) ?_
    have h : Ar.mul (ar p) (ar b) = Ar.mul (ar a) (ar q) := congrArg Arrow.ar h
    rw [c.mul e, c.mul e'] at h
    change Ar.mul (ar p) (Ar.bend (ar b)) = Ar.mul (Ar.bend (ar a)) (ar q)
    rw [hb, hb, c.mul (by simp [e]), c.mul (by simp [e', tl])]
    exact congrArg ar (Gpd.loop_square sl tl nat e e' (c.ar_inj h) _ _)

theorem SemTy.Bends.base : (SemTy.base M).Bends C :=
  .gpd .base M.src_bend M.tgt_bend M.bend_natural fun _ => rfl

section Terms

variable (hC : GoodCtx C) (hA : GoodTy C A) (hB : GoodTy (C.ext A) B)
include hC hA hB

omit hC in
private theorem lam_obj {b : SemTm M} (hb : GoodTm (C.ext A) B b) {γ : Env M} {x : Pt M}
    (hγ : C.Ob γ) (hx : A.Ob γ x) : ((SemTm.lam A B b).obj γ).app x = b.obj (.cons x γ) :=
  have o : (C.ext A).Ob (.cons x γ) := ⟨_, _, rfl, hγ, hx⟩
  SemTm.lam_app_obj (hA.ob_sk hγ hx) hx (hB.ob_sk o (hb.ob o))

private theorem lam_hom {b : SemTm M} (hb : GoodTm (C.ext A) B b) {g : EHom M} {r : Arrow M}
    (hg : C.Hom g) (hr : A.Hom g r) :
    ((SemTm.lam A B b).hom g).app r = b.hom (.cons r g) :=
  Arrow.ext (lam_obj hA hB hb (hC.src hg) (hA.src hg hr))
    (lam_obj hA hB hb (hC.tgt hg) (hA.tgt hg hr)) (SemTm.lam_app_arr (hA.of hC hg hr) hr
      (hB.hom_sk (SemCtx.ext_hom hg hr) (hb.hom (SemCtx.ext_hom hg hr))))

/-- Abstraction is a section. -/
theorem GoodTm.lam {b : SemTm M} (hb : GoodTm (C.ext A) B b) :
    GoodTm C (.pi A B) (.lam A B b) := by
  classical
  have L := fun {g r} => SemCtx.ext_hom (C := C) (A := A) (g := g) (r := r)
  have app := fun {g r} (hg : C.Hom g) (hr : A.Hom g r) => lam_hom hC hA hB hb hg hr
  have dflt : ∀ {g r}, ¬ A.Hom g r → r.Of A.sk →
      ((SemTm.lam A B b).arr g).app r = .dflt M B.sk := by
    intro g r hr k
    refine (Ar.app_fn (φ := fun r => if A.Hom g r then b.arr (.cons r g) else .dflt M B.sk) k
      ?_).trans (if_neg hr)
    rw [if_neg hr]; rfl
  have mul : ∀ {g h m r s}, C.Hom g → C.Hom h → g.tgt = h.src → A.Hom g r → A.Hom h s →
      r.tgt = s.src → C.mul g h = m → C.Hom m →
      ((SemTm.lam A B b).hom m).app (A.mul g h r s) =
        B.mul (.cons r g) (.cons s h) (((SemTm.lam A B b).hom g).app r)
          (((SemTm.lam A B b).hom h).app s) := by
    intro g h m r s hg hh e hr hs e' em hm
    rw [app hm (hA.mul' hg hh e hr hs e' em), app hg hr, app hh hs, ← SemCtx.ext_mul' em]
    exact hb.hom_mul (L hg hr) (L hh hs) (congr2 Env.cons e' e)
  have ob : ∀ {γ}, C.Ob γ → PiOb A B γ ((SemTm.lam A B b).obj γ) := by
    intro γ hγ
    have o := hC.one hγ
    refine ⟨rfl, fun hx => ?_, fun {x} hx k => ?_, fun hr => ?_, dflt, fun {x} hx => ?_,
      fun hr hs k => mul o o rfl hr hs k (hC.one_mul o) o⟩
    · rw [lam_obj hA hB hb hγ hx]; exact hb.ob ⟨_, _, rfl, hγ, hx⟩
    · refine (Pt.app_fn (f := fun x => if A.Ob γ x then b.obj (.cons x γ) else .dflt M B.sk)
    (φ := fun r => if A.Hom γ.one r then b.arr (.cons r γ.one) else .dflt M B.sk)
        k ?_).trans (if_neg hx)
      rw [if_neg hx]; rfl
    · exact (app o hr).symm ▸ hb.hom (L o hr)
    · refine (app o (hA.one hγ hx)).trans ((hb.hom_one ⟨x, γ, rfl, hγ, hx⟩).trans ?_)
      rw [lam_obj hA hB hb hγ hx]
  have hom : ∀ {g}, C.Hom g → PiHom A B g ((SemTm.lam A B b).hom g) := fun {g} hg =>
    ⟨ob (hC.src hg), ob (hC.tgt hg), rfl, fun hr => (app hg hr).symm ▸ hb.hom (L hg hr), dflt,
      fun hu hr k => mul (hC.one (hC.src hg)) hg rfl hu hr k (hC.one_mul hg) hg,
      fun hr hu k => mul hg (hC.one (hC.tgt hg)) rfl hr hu k (hC.mul_one hg) hg⟩
  refine ⟨ob, hom, fun _ => rfl, fun {g h} hg hh e => ?_⟩
  have hgh := hC.mul hg hh e
  have e' := congrArg (SemTm.lam A B b).obj e
  refine congrArg Arrow.ar (PiHom.ext (hom hgh)
    (PiHom.mul hC hA hB hg hh e (hom hg) (hom hh) e') rfl rfl fun {t} ht => ?_)
  obtain ⟨r, s, hr, hs, k, rfl⟩ := hA.split hC hg hh e ht
  exact congrArg Arrow.ar ((mul hg hh e hr hs k rfl hgh).trans
    (piMul_app hC hA hB hg hh e (hom hg) (hom hh) e' hr hs k).symm)

/-- Application is a section. -/
theorem GoodTm.app {f a : SemTm M} (hf : GoodTm C (.pi A B) f) (ha : GoodTm C A a) :
    GoodTm C (B.pull (cons a (.var M))) (.app f a) where
  ob {γ} hγ := by
    change B.Ob (SemSub.ob _ γ) _
    rw [SemSub.cons_ob ha hγ]; exact (hf.ob hγ).ob (ha.ob hγ)
  hom {g} hg := by
    change B.Hom (SemSub.hom _ g) _
    rw [SemSub.cons_hom hC ha hg]; exact (hf.hom hg).hom (ha.hom hg)
  one {γ} hγ := by
    change ((f.hom γ.one).app (a.hom γ.one)).ar = _
    rw [hf.hom_one hγ, ha.hom_one hγ, (hf.ob hγ).one (ha.ob hγ)]; rfl
  mul {g h} hg hh e := by
    change ((f.hom (C.mul g h)).app (a.hom (C.mul g h))).ar = _
    rw [hf.hom_mul hg hh e, ha.hom_mul hg hh e]
    refine (congrArg Arrow.ar (piMul_app hC hA hB hg hh e (hf.hom hg) (hf.hom hh)
      (congrArg f.obj e) (ha.hom hg) (ha.hom hh) (congrArg a.obj e))).trans ?_
    change _ = B.mulAr (SemSub.hom _ g) (SemSub.hom _ h) _ _
    rw [SemSub.cons_hom hC ha hg, SemSub.cons_hom hC ha hh]; rfl

/-- An abstraction applied to `a` is the substitution of `a`. -/
theorem app_lam {a b : SemTm M} (hb : GoodTm (C.ext A) B b) (ha : GoodTm C A a) {g : EHom M}
    (hg : C.Hom g) : (SemTm.app (.lam A B b) a).hom g = (b.pull (cons a (.var M))).hom g := by
  refine (lam_hom hC hA hB hb hg (ha.hom hg)).trans ?_
  exact (congrArg b.hom (SemSub.cons_hom (σ := .var M) hC ha hg)).symm

/-- The value of an extensionality path at a point. -/
theorem fnExt_one {f f' h : SemTm M} (hf : GoodTm C (.pi A B) f)
    (hP : ∀ {γ x}, C.Ob γ → A.Ob γ x → B.Hom (Env.cons x γ).one (f.pathAt f' h γ x))
    {γ : Env M} {x : Pt M} (hγ : C.Ob γ) (hx : A.Ob γ x) :
    ((SemTm.fnExt A B f f' h).obj γ).toAr.app (.one x) = (f.pathAt f' h γ x).ar := by
  have hE := (hC.ext hA).one (γ := .cons x γ) ⟨_, _, rfl, hγ, hx⟩
  have e : B.mul (Env.cons x γ).one (Env.cons x γ).one ((Arrow.one (f.obj γ)).app (.one x))
      (f.pathAt f' h γ x) = f.pathAt f' h γ x := by
    rw [(hf.ob hγ).one hx]; exact hB.one_mul hE (hP hγ hx)
  have e := congrArg Arrow.ar e
  have k := hA.one hγ hx
  exact (SemTm.fnExt_app (hA.of hC (hC.one hγ) k) k
    ((congrArg Ar.sk e).trans (hB.hom_sk hE (hP hγ hx)))).trans e

/-- The extensionality path for the values of a natural transformation is that natural
transformation. -/
theorem fnExt_eta {f f' h p : SemTm M} {γ : Env M}
    (hE : PiHom A B γ.one (f.path f' γ ((SemTm.fnExt A B f f' h).obj γ)))
    (hp : PiHom A B γ.one (f.path f' γ (p.obj γ)))
    (e : ∀ {x}, A.Ob γ x → (f.pathAt f' h γ x).ar = (p.obj γ).toAr.app (.one x)) (hγ : C.Ob γ) :
    ((SemTm.fnExt A B f f' h).obj γ).toAr = (p.obj γ).toAr := by
  have o := hC.one hγ
  refine congrArg Arrow.ar (PiHom.ext hE hp rfl rfl fun {r} hr => ?_)
  have hy := hA.tgt o hr
  have k := hp.left hr (hA.one hγ hy) rfl
  have m : A.mul γ.one γ.one r (.one r.tgt) = r := hA.mul_one o hr
  have k : (f.path f' γ (p.obj γ)).app r = _ := (congrArg _ m.symm).trans k
  have k' : ((p.obj γ).toAr.app r) = B.mulAr (.cons r γ.one) (Env.cons r.tgt γ).one
      ((Arrow.one (f.obj γ)).app r) (f.pathAt f' h γ r.tgt) := by
    refine (congrArg Arrow.ar k).trans (congrArg (B.mulAr _ _ _) ?_)
    exact Arrow.ext rfl rfl (e hy).symm
  refine (SemTm.fnExt_app (hA.of hC o hr) hr ?_).trans k'.symm
  exact (congrArg Ar.sk k').symm.trans (hB.hom_sk (SemCtx.ext_hom o hr) (hp.hom hr))

/-- **Function extensionality** in the model. -/
theorem GoodTm.fnExt (hb : B.Bends (C.ext A)) {f f' h : SemTm M}
    (hf : GoodTm C (.pi A B) f)
    (hf' : GoodTm C (.pi A B) f')
    (hh : GoodTm C (.pi A (.id B (.app f.wk (.var M 0)) (.app f'.wk (.var M 0)))) h) :
    GoodTm C (.id (.pi A B) f f') (.fnExt A B f f' h) := by
  classical
  have L := fun {g r} => SemCtx.ext_hom (C := C) (A := A) (g := g) (r := r)
  let P := f.pathAt f' h
  have hE := hC.ext hA
  have oE : ∀ {γ x}, C.Ob γ → A.Ob γ x → (C.ext A).Hom (Env.cons x γ).one :=
    fun hγ hx => hE.one ⟨_, _, rfl, hγ, hx⟩
  have hP : ∀ {γ x}, C.Ob γ → A.Ob γ x → B.Hom (Env.cons x γ).one (P γ x) :=
    fun hγ hx => hb.hom (oE hγ hx) ((hh.ob hγ).ob hx).2
  have sq : ∀ {g r}, C.Hom g → A.Hom g r →
      B.mul (.cons r g) (Env.cons r.tgt g.tgt).one ((f.hom g).app r) (P g.tgt r.tgt) =
        B.mul (Env.cons r.src g.src).one (.cons r g) (P g.src r.src) ((f'.hom g).app r) :=
    fun {g r} hg hr => hb.square (g := .cons r g)
      (oE (hC.src hg) (hA.src hg hr)) (oE (hC.tgt hg) (hA.tgt hg hr)) ((hf.hom hg).hom hr)
      ((hf'.hom hg).hom hr) ((hh.ob (hC.src hg)).ob (hA.src hg hr)).2
      ((hh.ob (hC.tgt hg)).ob (hA.tgt hg hr)).2 rfl rfl ((hh.hom hg).hom hr).2.2.1
  let N := f.path f'
  let n := fun γ => N γ ((SemTm.fnExt A B f f' h).obj γ)
  have app : ∀ {γ r}, C.Ob γ → A.Hom γ.one r → B.Hom (.cons r γ.one) ((n γ).app r) ∧
      (n γ).app r = B.mul (.cons r γ.one) (Env.cons r.tgt γ).one ((Arrow.one (f.obj γ)).app r)
        (P γ r.tgt) := by
    intro γ r hγ hr
    have o := hC.one hγ
    have hy : A.Ob γ r.tgt := hA.tgt o hr
    have hm := hB.mul (L o hr) (hE.one ⟨_, _, rfl, hγ, hy⟩) rfl ((hf.ob hγ).hom hr) (hP hγ hy) rfl
    have em : (C.ext A).mul (.cons r γ.one) (Env.cons r.tgt γ).one = .cons r γ.one :=
      hE.mul_one (L o hr)
    rw [em] at hm
    have k : (n γ).app r = B.mul (.cons r γ.one) (Env.cons r.tgt γ).one
        ((Arrow.one (f.obj γ)).app r) (P γ r.tgt) := by
      exact Arrow.ext rfl rfl (SemTm.fnExt_app (hA.of hC o hr) hr (hB.hom_sk (L o hr) hm))
    exact ⟨k ▸ hm, k⟩
  have hn : ∀ {γ}, C.Ob γ → PiHom A B γ.one (n γ) := by
    intro γ hγ
    have o := hC.one hγ
    have o₁ := hC.one_mul o
    refine ⟨hf.ob hγ, hf'.ob hγ, rfl, fun hr => (app hγ hr).1, fun {r} hr k => ?_,
      fun {u r} hu hr k => ?_, fun {r v} hr hv k => ?_⟩
    · refine (Ar.app_fn (φ := fun r => if A.Hom γ.one r then B.mulAr (.cons r γ.one)
        (Env.cons r.tgt γ).one ((Arrow.one (f.obj γ)).app r) (P γ r.tgt) else .dflt M B.sk)
        k ?_).trans (if_neg hr)
      rw [if_neg hr]; rfl
    · have hy : A.Ob γ r.tgt := hA.tgt o hr
      have oy := hE.one (γ := .cons r.tgt γ) ⟨_, _, rfl, hγ, hy⟩
      change (n γ).app (A.mul γ.one γ.one u r) = B.mul _ _ _ ((n γ).app r)
      rw [(app hγ (hA.mul' o o rfl hu hr k o₁)).2, (app hγ hr).2]
      rw [(hf.ob hγ).mul hu hr k]
      exact hB.assoc' (L o hu) (L o hr) oy (congr2 Env.cons k rfl) rfl ((hf.ob hγ).hom hu)
        ((hf.ob hγ).hom hr) (hP hγ hy) (congrArg (f.obj γ).app k) rfl (SemCtx.ext_mul' o₁)
        (hE.mul_one (L o hr))
    · have k : r.tgt = v.src := k
      have hy : A.Ob γ v.src := hA.src o hv
      have hz : A.Ob γ v.tgt := hA.tgt o hv
      have oy := hE.one (γ := .cons v.src γ) ⟨_, _, rfl, hγ, hy⟩
      have oz := hE.one (γ := .cons v.tgt γ) ⟨_, _, rfl, hγ, hz⟩
      change (n γ).app (A.mul γ.one γ.one r v) = B.mul _ _ ((n γ).app r) _
      rw [(app hγ (hA.mul' o o rfl hr hv k o₁)).2, (app hγ hr).2]
      change B.mul _ _ ((Arrow.one (f.obj γ)).app (A.mul γ.one γ.one r v)) (P γ v.tgt) =
        B.mul _ _ (B.mul _ _ _ _) ((Arrow.one (f'.obj γ)).app v)
      rw [(hf.ob hγ).mul hr hv k, k]
      have s := sq o hv
      rw [hf.hom_one hγ, hf'.hom_one hγ] at s
      have a₁ := hB.assoc' (L o hr) (L o hv) oz (congr2 Env.cons k rfl) rfl ((hf.ob hγ).hom hr)
        ((hf.ob hγ).hom hv) (hP hγ hz) (congrArg (f.obj γ).app k) rfl (SemCtx.ext_mul' o₁)
        (hE.mul_one (L o hv))
      have em : (C.ext A).mul (.cons r γ.one) (Env.cons v.src γ).one = .cons r γ.one := by
        rw [← k]; exact hE.mul_one (L o hr)
      have a₂ := hB.assoc' (L o hr) oy (L o hv) (congr2 Env.cons k rfl) rfl ((hf.ob hγ).hom hr)
        (hP hγ hy) ((hf'.ob hγ).hom hv) (congrArg (f.obj γ).app k) rfl em
        (hE.one_mul (L o hv))
      exact a₁.trans ((congrArg _ s).trans a₂.symm)
  have none : ∀ {γ x}, C.Ob γ → A.Ob γ x → (n γ).app (.one x) = P γ x := by
    intro γ x hγ hx
    rw [(app hγ (hA.one hγ hx)).2, (hf.ob hγ).one hx]
    exact hB.one_mul (g := (Env.cons x γ).one) (hE.one ⟨_, _, rfl, hγ, hx⟩) (hP hγ hx)
  refine .ofPath hC (.pi hC hA hB) (fun _ => rfl) hn fun {g} hg => ?_
  have hγ := hC.src hg
  have hγ' := hC.tgt hg
  have o := hC.one hγ
  have o' := hC.one hγ'
  have h₁ := PiHom.mul hC hA hB hg o' rfl (hf.hom hg) (hn hγ') rfl
  have h₂ := PiHom.mul hC hA hB o hg rfl (hn hγ) (hf'.hom hg) rfl
  rw [hC.mul_one hg] at h₁
  rw [hC.one_mul hg] at h₂
  refine PiHom.ext h₁ h₂ rfl rfl fun {t} ht => ?_
  have hx := hA.src hg ht
  have hy := hA.tgt hg ht
  have k₁ := piMul_app hC hA hB hg o' rfl (hf.hom hg) (hn hγ') rfl ht (hA.one hγ' hy) rfl
  have k₂ := piMul_app hC hA hB o hg rfl (hn hγ) (hf'.hom hg) rfl (hA.one hγ hx) ht rfl
  rw [hA.mul_one hg ht, none hγ' hy] at k₁
  rw [hA.one_mul hg ht, none hγ hx] at k₂
  exact congrArg Arrow.ar (k₁.trans ((sq hg ht).trans k₂.symm))

/-- Extensionality of a family of trivial paths is the trivial path. -/
theorem fnExt_trivial {f h : SemTm M} (hf : GoodTm C (.pi A B) f)
    (he : GoodTm C (.id (.pi A B) f f) (.fnExt A B f f h))
    (hr : GoodTm C (.id (.pi A B) f f) (.step f))
    (hP : ∀ {γ x}, C.Ob γ → A.Ob γ x → f.pathAt f h γ x = .one ((f.obj γ).app x))
    {γ : Env M} (hγ : C.Ob γ) :
    (SemTm.fnExt A B f f h).obj γ = (SemTm.step f).obj γ := by
  obtain ⟨s, H⟩ := he.ob hγ
  obtain ⟨s', H'⟩ := hr.ob hγ
  rw [← Pt.toPt_toAr s, ← Pt.toPt_toAr s']
  refine congrArg (fun r => Ar.toPt (Arrow.ar r)) (PiHom.ext H H' rfl rfl fun {r} hr => ?_)
  have o := hC.one hγ
  have k := SemCtx.ext_hom (C := C) o hr
  have hy : A.Ob γ r.tgt := hA.tgt o hr
  have hm := (hf.ob hγ).hom hr
  have e : B.mul (.cons r γ.one) (Env.cons r.tgt γ).one ((Arrow.one (f.obj γ)).app r)
      (f.pathAt f h γ r.tgt) = (Arrow.one (f.obj γ)).app r := by
    rw [hP hγ hy]; exact hB.mul_one k hm
  have e := congrArg Arrow.ar e
  exact (SemTm.fnExt_app (hA.of hC o hr) hr ((congrArg Ar.sk e).trans (hB.hom_sk k hm))).trans e

end Terms

end ComputationalPaths.DependentPath
