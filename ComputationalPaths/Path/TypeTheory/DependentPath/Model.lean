/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Values

/-!
# The groupoid model: types and terms

A context denotes a groupoid of environments.  A type denotes a family of
groupoids over it with a strict transport operation, and a term denotes a section
of such a family.  This is the model of Hofmann and Streicher, for base types,
families with an action, dependent pairs and identity types.

* `SemTy M`, `SemTm M`: types and terms, as functions of an environment.  An
  arrow of environments is an environment of arrows.
* `GoodCtx`, `GoodTy`, `GoodTm`: the laws of a groupoid, of a family with
  transport and of a section.
* `GoodTy.sig`, `GoodTy.id`, `GoodTm.J` and so on: each type and term former
  preserves these laws.

Path induction `J` denotes transport in the motive, along the arrow from
`(a, refl a)` to `(b, p)` whose first component is `p` itself.  This is why it
exists for every motive with transport, and why it says nothing about loops.
-/

namespace ComputationalPaths.DependentPath

open TypedPath

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {M : Model S}

/-! ## Environments -/

/-- Environments: a value for every variable.  They serve for points and for
arrows. -/
abbrev Env (M : Model S) := Nat → Val M

namespace Env

/-- Forget the most recent variable. -/
def tail (γ : Env M) : Env M := fun i => γ (i + 1)

/-- The identity arrow of an environment. -/
def one (γ : Env M) : Env M := fun i => (γ i).one

/-- The composite of two arrows of environments. -/
noncomputable def mul (g h : Env M) : Env M := fun i => (g i).mul (h i)

@[simp] theorem tail_cons (x : Val M) (γ : Env M) : tail (cons x γ) = γ := rfl

@[simp] theorem cons_tail (γ : Env M) : cons (γ 0) (tail γ) = γ := by
  funext i; cases i <;> rfl

theorem one_cons (x : Val M) (γ : Env M) : one (cons x γ) = cons x.one (one γ) := by
  funext i; cases i <;> rfl

theorem mul_cons (x y : Val M) (g h : Env M) :
    mul (cons x g) (cons y h) = cons (x.mul y) (mul g h) := by
  funext i; cases i <;> rfl

@[simp] theorem one_mul_one (γ : Env M) : mul (one γ) (one γ) = one γ :=
  funext fun _ => Val.one_mul_one _

end Env

/-! ## Types and terms at an environment -/

/-- A type at an environment `γ`: its groupoid, and transport into it along each
arrow of environments that ends at `γ`. -/
@[ext] structure TyAt (M : Model S) where
  /-- Transport into this fiber. -/
  tr : Env M → Val M → Val M
  /-- Its points. -/
  Ob : Val M → Prop
  /-- `Hom x y r`: the value `r` is an arrow from `x` to `y`. -/
  Hom : Val M → Val M → Val M → Prop

/-- A term at an environment `γ`: its value, and its action on each arrow of
environments that ends at `γ`. -/
@[ext] structure TmAt (M : Model S) where
  /-- The value. -/
  obj : Val M
  /-- The action on arrows. -/
  arr : Env M → Val M

/-- Semantic types. -/
abbrev SemTy (M : Model S) := Env M → TyAt M

/-- Semantic terms. -/
abbrev SemTm (M : Model S) := Env M → TmAt M

/-- Semantic contexts: which environments are points, and which are arrows. -/
structure SemCtx (M : Model S) where
  /-- The points. -/
  Ob : Env M → Prop
  /-- `Hom γ γ' g`: the environment `g` is an arrow from `γ` to `γ'`. -/
  Hom : Env M → Env M → Env M → Prop

/-- The groupoid laws for a context that the model uses. -/
structure GoodCtx (C : SemCtx M) : Prop where
  src : ∀ {γ γ' g}, C.Hom γ γ' g → C.Ob γ
  tgt : ∀ {γ γ' g}, C.Hom γ γ' g → C.Ob γ'
  one : ∀ {γ}, C.Ob γ → C.Hom γ γ γ.one
  mul : ∀ {γ γ' γ'' g h}, C.Hom γ γ' g → C.Hom γ' γ'' h → C.Hom γ γ'' (g.mul h)
  one_mul : ∀ {γ γ' g}, C.Hom γ γ' g → γ.one.mul g = g
  mul_one : ∀ {γ γ' g}, C.Hom γ γ' g → g.mul γ'.one = g

/-- A family of groupoids with strict transport over a context. -/
structure GoodTy (C : SemCtx M) (T : SemTy M) : Prop where
  src : ∀ {γ x y r}, C.Ob γ → (T γ).Hom x y r → (T γ).Ob x
  tgt : ∀ {γ x y r}, C.Ob γ → (T γ).Hom x y r → (T γ).Ob y
  one : ∀ {γ x}, C.Ob γ → (T γ).Ob x → (T γ).Hom x x x.one
  mul : ∀ {γ x y z r s}, C.Ob γ → (T γ).Hom x y r → (T γ).Hom y z s → (T γ).Hom x z (r.mul s)
  inv : ∀ {γ x y r}, C.Ob γ → (T γ).Hom x y r → (T γ).Hom y x r.inv
  one_mul : ∀ {γ x y r}, C.Ob γ → (T γ).Hom x y r → x.one.mul r = r
  mul_one : ∀ {γ x y r}, C.Ob γ → (T γ).Hom x y r → r.mul y.one = r
  mul_inv : ∀ {γ x y r}, C.Ob γ → (T γ).Hom x y r → r.mul r.inv = x.one
  inv_mul : ∀ {γ x y r}, C.Ob γ → (T γ).Hom x y r → r.inv.mul r = y.one
  /-- An arrow has a trivial identity: arrows of arrows carry no information. -/
  one_hom : ∀ {γ x y r}, C.Ob γ → (T γ).Hom x y r → r.one = x.one.one
  tr_ob : ∀ {γ γ' g x}, C.Hom γ γ' g → (T γ).Ob x → (T γ').Ob ((T γ').tr g x)
  tr_hom : ∀ {γ γ' g x y r}, C.Hom γ γ' g → (T γ).Hom x y r →
    (T γ').Hom ((T γ').tr g x) ((T γ').tr g y) r
  tr_one : ∀ {γ x}, C.Ob γ → (T γ).Ob x → (T γ).tr γ.one x = x
  tr_mul : ∀ {γ γ' γ'' g h x}, C.Hom γ γ' g → C.Hom γ' γ'' h → (T γ).Ob x →
    (T γ'').tr (g.mul h) x = (T γ'').tr h ((T γ').tr g x)

/-- A section of a family. -/
structure GoodTm (C : SemCtx M) (T : SemTy M) (t : SemTm M) : Prop where
  ob : ∀ {γ}, C.Ob γ → (T γ).Ob (t γ).obj
  hom : ∀ {γ γ' g}, C.Hom γ γ' g →
    (T γ').Hom ((T γ').tr g (t γ).obj) (t γ').obj ((t γ').arr g)
  one : ∀ {γ}, C.Ob γ → (t γ).arr γ.one = (t γ).obj.one
  mul : ∀ {γ γ' γ'' g h}, C.Hom γ γ' g → C.Hom γ' γ'' h →
    (t γ'').arr (g.mul h) = ((t γ').arr g).mul ((t γ'').arr h)

section Basic

variable {C D : SemCtx M} {T T' : SemTy M} {t : SemTm M}

/-- Transport does not change the identity arrow, as a value. -/
theorem GoodTy.one_tr (hC : GoodCtx C) (hT : GoodTy C T) {γ γ' : Env M} {g : Env M} {x : Val M}
    (hg : C.Hom γ γ' g) (hx : (T γ).Ob x) : ((T γ').tr g x).one = x.one := by
  have hγ' := hC.tgt hg
  have h := hT.tr_hom hg (hT.one (hC.src hg) hx)
  have e := hT.one_mul hγ' h
  rw [← hT.inv_mul hγ' h, Val.mul_assoc, Val.one_mul_one] at e
  exact (hT.inv_mul hγ' h).symm.trans e

theorem GoodTy.congr (hC : GoodCtx C) (h : ∀ γ, C.Ob γ → T γ = T' γ) (hT : GoodTy C T) :
    GoodTy C T' where
  src hγ := h _ hγ ▸ hT.src hγ
  tgt hγ := h _ hγ ▸ hT.tgt hγ
  one hγ := h _ hγ ▸ hT.one hγ
  mul hγ := h _ hγ ▸ hT.mul hγ
  inv hγ := h _ hγ ▸ hT.inv hγ
  one_mul hγ := h _ hγ ▸ hT.one_mul hγ
  mul_one hγ := h _ hγ ▸ hT.mul_one hγ
  mul_inv hγ := h _ hγ ▸ hT.mul_inv hγ
  inv_mul hγ := h _ hγ ▸ hT.inv_mul hγ
  one_hom hγ := h _ hγ ▸ hT.one_hom hγ
  tr_ob hg := h _ (hC.src hg) ▸ h _ (hC.tgt hg) ▸ hT.tr_ob hg
  tr_hom hg := h _ (hC.src hg) ▸ h _ (hC.tgt hg) ▸ hT.tr_hom hg
  tr_one hγ := h _ hγ ▸ hT.tr_one hγ
  tr_mul hg hg' := h _ (hC.src hg) ▸ h _ (hC.tgt hg) ▸ h _ (hC.tgt hg') ▸ hT.tr_mul hg hg'

theorem GoodTm.congr (hC : GoodCtx C) (h : ∀ γ, C.Ob γ → T γ = T' γ) (ht : GoodTm C T t) :
    GoodTm C T' t where
  ob hγ := h _ hγ ▸ ht.ob hγ
  hom hg := h _ (hC.tgt hg) ▸ ht.hom hg
  one := ht.one
  mul := ht.mul

theorem GoodTm.congr_tm {t' : SemTm M} (hC : GoodCtx C) (h : ∀ γ, C.Ob γ → t' γ = t γ)
    (ht : GoodTm C T t) : GoodTm C T t' where
  ob hγ := h _ hγ ▸ ht.ob hγ
  hom hg := by rw [h _ (hC.src hg), h _ (hC.tgt hg)]; exact ht.hom hg
  one hγ := h _ hγ ▸ ht.one hγ
  mul hg hh := by rw [h _ (hC.tgt hg), h _ (hC.tgt hh)]; exact ht.mul hg hh

end Basic

/-! ## Contexts and substitutions -/

/-- The empty context. -/
def SemCtx.nil (M : Model S) : SemCtx M where
  Ob γ := γ = fun _ => .star
  Hom γ γ' g := γ = (fun _ => .star) ∧ γ' = (fun _ => .star) ∧ g = fun _ => .star

theorem GoodCtx.nil : GoodCtx (SemCtx.nil M) where
  src h := h.1
  tgt h := h.2.1
  one h := by subst h; exact ⟨rfl, rfl, rfl⟩
  mul := by rintro _ _ _ _ _ ⟨rfl, rfl, rfl⟩ ⟨_, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  one_mul := by rintro _ _ _ ⟨rfl, rfl, rfl⟩; rfl
  mul_one := by rintro _ _ _ ⟨rfl, rfl, rfl⟩; rfl

/-- Extend a context by a type. -/
def SemCtx.ext (C : SemCtx M) (T : SemTy M) : SemCtx M where
  Ob γ := C.Ob γ.tail ∧ (T γ.tail).Ob (γ 0)
  Hom γ γ' g := C.Hom γ.tail γ'.tail g.tail ∧ (T γ.tail).Ob (γ 0) ∧
    (T γ'.tail).Hom ((T γ'.tail).tr g.tail (γ 0)) (γ' 0) (g 0)

theorem GoodCtx.ext {C : SemCtx M} {T : SemTy M} (hC : GoodCtx C) (hT : GoodTy C T) :
    GoodCtx (C.ext T) where
  src h := ⟨hC.src h.1, h.2.1⟩
  tgt h := ⟨hC.tgt h.1, hT.tgt (hC.tgt h.1) h.2.2⟩
  one {γ} h := ⟨hC.one h.1, h.2, by
    change (T γ.tail).Hom ((T γ.tail).tr γ.tail.one (γ 0)) (γ 0) (γ 0).one
    rw [hT.tr_one h.1 h.2]; exact hT.one h.1 h.2⟩
  mul {γ γ' γ'' g h} hg hh := ⟨hC.mul hg.1 hh.1, hg.2.1, by
    change (T γ''.tail).Hom ((T γ''.tail).tr (g.tail.mul h.tail) (γ 0)) (γ'' 0) ((g 0).mul (h 0))
    rw [hT.tr_mul hg.1 hh.1 hg.2.1]
    exact hT.mul (hC.tgt hh.1) (hT.tr_hom hh.1 hg.2.2) hh.2.2⟩
  one_mul {γ γ' g} hg := by
    rw [← Env.cons_tail g, ← Env.cons_tail γ, Env.one_cons, Env.mul_cons, hC.one_mul hg.1,
      ← hT.one_tr hC hg.1 hg.2.1, hT.one_mul (hC.tgt hg.1) hg.2.2]
  mul_one {γ γ' g} hg := by
    rw [← Env.cons_tail g, ← Env.cons_tail γ', Env.one_cons, Env.mul_cons, hC.mul_one hg.1,
      hT.mul_one (hC.tgt hg.1) hg.2.2]

section Ext

variable {C : SemCtx M} {T : SemTy M} (hC : GoodCtx C) (hT : GoodTy C T)
include hC hT

/-- An arrow in the last component alone. -/
theorem hom_last {γ : Env M} {x y r : Val M} (hγ : C.Ob γ) (h : (T γ).Hom x y r) :
    (C.ext T).Hom (cons x γ) (cons y γ) (cons r γ.one) :=
  ⟨hC.one hγ, hT.src hγ h, by
    change (T γ).Hom ((T γ).tr γ.one x) y r
    rwa [hT.tr_one hγ (hT.src hγ h)]⟩

/-- The arrow that transports the last component. -/
theorem hom_tr {γ γ' g : Env M} {x : Val M} (hg : C.Hom γ γ' g) (hx : (T γ).Ob x) :
    (C.ext T).Hom (cons x γ) (cons ((T γ').tr g x) γ') (cons ((T γ').tr g x).one g) :=
  ⟨hg, hx, hT.one (hC.tgt hg) (hT.tr_ob hg hx)⟩

end Ext

/-- Semantic substitutions. -/
structure SemSub (M : Model S) where
  /-- The action on points. -/
  ob : Env M → Env M
  /-- `ar γ g`: the action on an arrow `g` that ends at `γ`. -/
  ar : Env M → Env M → Env M

/-- Functors between contexts. -/
structure GoodSub (C D : SemCtx M) (σ : SemSub M) : Prop where
  ob : ∀ {γ}, C.Ob γ → D.Ob (σ.ob γ)
  hom : ∀ {γ γ' g}, C.Hom γ γ' g → D.Hom (σ.ob γ) (σ.ob γ') (σ.ar γ' g)
  one : ∀ {γ}, C.Ob γ → σ.ar γ γ.one = (σ.ob γ).one
  mul : ∀ {γ γ' γ'' g h}, C.Hom γ γ' g → C.Hom γ' γ'' h →
    σ.ar γ'' (g.mul h) = (σ.ar γ' g).mul (σ.ar γ'' h)

/-- Change the environment of a type. -/
def SemTy.pull (T : SemTy M) (σ : SemSub M) : SemTy M := fun γ =>
  { tr := fun g => (T (σ.ob γ)).tr (σ.ar γ g), Ob := (T (σ.ob γ)).Ob, Hom := (T (σ.ob γ)).Hom }

/-- Change the environment of a term. -/
def SemTm.pull (t : SemTm M) (σ : SemSub M) : SemTm M := fun γ =>
  { obj := (t (σ.ob γ)).obj, arr := fun g => (t (σ.ob γ)).arr (σ.ar γ g) }

namespace SemSub

/-- The identity substitution. -/
def id (M : Model S) : SemSub M := ⟨fun γ => γ, fun _ g => g⟩

/-- Forget the most recent variable. -/
def wk (M : Model S) : SemSub M := ⟨Env.tail, fun _ g => g.tail⟩

/-- Add a term to a substitution. -/
def cons (t : SemTm M) (σ : SemSub M) : SemSub M :=
  ⟨fun γ => DependentPath.cons (t γ).obj (σ.ob γ),
    fun γ g => DependentPath.cons ((t γ).arr g) (σ.ar γ g)⟩

end SemSub

section Sub

variable {C D : SemCtx M} {σ : SemSub M} {T : SemTy M} {t : SemTm M}

theorem GoodSub.id : GoodSub C C (SemSub.id M) :=
  ⟨fun h => h, fun h => h, fun _ => rfl, fun _ _ => rfl⟩

theorem GoodSub.wk : GoodSub (C.ext T) C (SemSub.wk M) :=
  ⟨fun h => h.1, fun h => h.1, fun _ => rfl, fun _ _ => rfl⟩

theorem GoodTy.pull (hσ : GoodSub C D σ) (hT : GoodTy D T) : GoodTy C (T.pull σ) where
  src hγ := hT.src (hσ.ob hγ)
  tgt hγ := hT.tgt (hσ.ob hγ)
  one hγ := hT.one (hσ.ob hγ)
  mul hγ := hT.mul (hσ.ob hγ)
  inv hγ := hT.inv (hσ.ob hγ)
  one_mul hγ := hT.one_mul (hσ.ob hγ)
  mul_one hγ := hT.mul_one (hσ.ob hγ)
  mul_inv hγ := hT.mul_inv (hσ.ob hγ)
  inv_mul hγ := hT.inv_mul (hσ.ob hγ)
  one_hom hγ := hT.one_hom (hσ.ob hγ)
  tr_ob hg := hT.tr_ob (hσ.hom hg)
  tr_hom hg := hT.tr_hom (hσ.hom hg)
  tr_one hγ hx := by
    change (T _).tr (σ.ar _ _) _ = _
    rw [hσ.one hγ]; exact hT.tr_one (hσ.ob hγ) hx
  tr_mul hg hh hx := by
    change (T _).tr (σ.ar _ _) _ = _
    rw [hσ.mul hg hh]; exact hT.tr_mul (hσ.hom hg) (hσ.hom hh) hx

theorem GoodTm.pull (hσ : GoodSub C D σ) (ht : GoodTm D T t) : GoodTm C (T.pull σ) (t.pull σ) where
  ob hγ := ht.ob (hσ.ob hγ)
  hom hg := ht.hom (hσ.hom hg)
  one hγ := (congrArg _ (hσ.one hγ)).trans (ht.one (hσ.ob hγ))
  mul hg hh := (congrArg _ (hσ.mul hg hh)).trans (ht.mul (hσ.hom hg) (hσ.hom hh))

theorem GoodSub.cons (hC : GoodCtx C) (hσ : GoodSub C D σ) (ht : GoodTm C (T.pull σ) t) :
    GoodSub C (D.ext T) (.cons t σ) where
  ob hγ := ⟨hσ.ob hγ, ht.ob hγ⟩
  hom hg := ⟨hσ.hom hg, ht.ob (hC.src hg), ht.hom hg⟩
  one hγ := by
    simp only [SemSub.cons, hσ.one hγ, ht.one hγ, Env.one_cons]
  mul hg hh := by
    simp only [SemSub.cons, hσ.mul hg hh, ht.mul hg hh, Env.mul_cons]

end Sub

/-! ## Type formers -/

/-- A type without loops, from its transport and its points. -/
def SemTy.discrete (tr : Env M → Env M → Val M → Val M) (Ob : Env M → Val M → Prop) : SemTy M :=
  fun γ => { tr := tr γ, Ob := Ob γ, Hom := fun x y r => Ob γ x ∧ x = y ∧ r = x.one }

theorem GoodTy.discrete {C : SemCtx M} {tr : Env M → Env M → Val M → Val M}
    {Ob : Env M → Val M → Prop}
    (tr_ob : ∀ {γ γ' g x}, C.Hom γ γ' g → Ob γ x → Ob γ' (tr γ' g x))
    (one_tr : ∀ {γ γ' g x}, C.Hom γ γ' g → Ob γ x → (tr γ' g x).one = x.one)
    (tr_one : ∀ {γ x}, C.Ob γ → Ob γ x → tr γ γ.one x = x)
    (tr_mul : ∀ {γ γ' γ'' g h x}, C.Hom γ γ' g → C.Hom γ' γ'' h → Ob γ x →
      tr γ'' (g.mul h) x = tr γ'' h (tr γ' g x)) : GoodTy C (.discrete tr Ob) where
  src _ h := h.1
  tgt := by rintro _ _ _ _ _ ⟨h, rfl, _⟩; exact h
  one _ h := ⟨h, rfl, rfl⟩
  mul := by rintro _ _ _ _ _ _ _ ⟨h, rfl, rfl⟩ ⟨_, rfl, rfl⟩; exact ⟨h, rfl, by simp⟩
  inv := by rintro _ _ _ _ _ ⟨h, rfl, rfl⟩; exact ⟨h, rfl, Val.inv_one _⟩
  one_mul := by rintro _ _ _ _ _ ⟨h, rfl, rfl⟩; simp
  mul_one := by rintro _ _ _ _ _ ⟨h, rfl, rfl⟩; simp
  mul_inv := by rintro _ _ _ _ _ ⟨h, rfl, rfl⟩; simp [Val.inv_one]
  inv_mul := by rintro _ _ _ _ _ ⟨h, rfl, rfl⟩; simp [Val.inv_one]
  one_hom := by rintro _ _ _ _ _ ⟨h, rfl, rfl⟩; rfl
  tr_ob := tr_ob
  tr_hom := by
    rintro _ _ _ _ _ _ hg ⟨h, rfl, rfl⟩
    exact ⟨tr_ob hg h, rfl, (one_tr hg h).symm⟩
  tr_one := tr_one
  tr_mul := tr_mul

/-- The base type: the groupoid `M.B`, the same in every context. -/
def SemTy.base (M : Model S) : SemTy M := fun _ =>
  { tr := fun _ x => x
    Ob := fun x => ∃ v, x = .ob v
    Hom := fun x y r => ∃ p, x = .ob (M.B.src p) ∧ y = .ob (M.B.tgt p) ∧ r = .ar p }

theorem GoodTy.base {C : SemCtx M} : GoodTy C (.base M) where
  src := by rintro _ _ _ _ _ ⟨p, rfl, rfl, rfl⟩; exact ⟨_, rfl⟩
  tgt := by rintro _ _ _ _ _ ⟨p, rfl, rfl, rfl⟩; exact ⟨_, rfl⟩
  one := by rintro _ _ _ ⟨v, rfl⟩; exact ⟨M.B.one v, by simp, by simp, rfl⟩
  mul := by
    rintro _ _ _ _ _ _ _ ⟨p, rfl, rfl, rfl⟩ ⟨q, h, rfl, rfl⟩
    injection h with h
    exact ⟨M.B.mul p q h, by simp, by simp, Val.mul_ar h⟩
  inv := by rintro _ _ _ _ _ ⟨p, rfl, rfl, rfl⟩; exact ⟨M.B.inv p, by simp, by simp, rfl⟩
  one_mul := by
    rintro _ _ _ _ _ ⟨p, rfl, rfl, rfl⟩
    exact (Val.mul_ar (by simp)).trans (by simp)
  mul_one := by
    rintro _ _ _ _ _ ⟨p, rfl, rfl, rfl⟩
    exact (Val.mul_ar (by simp)).trans (by simp)
  mul_inv := by
    rintro _ _ _ _ _ ⟨p, rfl, rfl, rfl⟩
    exact (Val.mul_ar (by simp)).trans (by simp [Val.one])
  inv_mul := by
    rintro _ _ _ _ _ ⟨p, rfl, rfl, rfl⟩
    exact (Val.mul_ar (by simp)).trans (by simp [Val.one])
  one_hom := by rintro _ _ _ _ _ ⟨p, rfl, rfl, rfl⟩; rfl
  tr_ob _ h := h
  tr_hom _ h := h
  tr_one _ _ := rfl
  tr_mul _ _ _ := rfl

/-- The family `F` at a point of the base. -/
def SemTy.fam (F : S.Sym) (a : SemTm M) : SemTy M :=
  .discrete (fun γ g x => ((a γ).arr g).act x)
    fun γ x => ∃ v e, (a γ).obj = .ob v ∧ x = .el e ∧ M.Fib F v e

theorem GoodTy.fam {C : SemCtx M} (_hC : GoodCtx C) (F : S.Sym) {a : SemTm M}
    (ha : GoodTm C (.base M) a) : GoodTy C (.fam F a) := by
  have key : ∀ {γ γ' g}, C.Hom γ γ' g → ∃ p, (a γ).obj = .ob (M.B.src p) ∧
      (a γ').obj = .ob (M.B.tgt p) ∧ (a γ').arr g = .ar p := fun hg => ha.hom hg
  refine .discrete ?_ ?_ ?_ ?_
  · rintro γ γ' g _ hg ⟨v, e, hv, rfl, he⟩
    obtain ⟨p, h, h', h''⟩ := key hg
    obtain rfl : M.B.src p = v := by rw [h] at hv; injection hv
    exact ⟨_, _, h', by rw [h'']; rfl, M.act_fib he⟩
  · rintro γ γ' g _ hg ⟨v, e, hv, rfl, he⟩
    obtain ⟨p, h, h', h''⟩ := key hg
    rw [h'']; rfl
  · rintro γ _ hγ ⟨v, e, hv, rfl, he⟩
    rw [ha.one hγ, hv]
    exact congrArg Val.el (M.act_one he)
  · rintro γ γ' γ'' g h _ hg hh ⟨v, e, hv, rfl, he⟩
    obtain ⟨p, h₁, h₂, h₃⟩ := key hg
    obtain ⟨q, k₁, k₂, k₃⟩ := key hh
    obtain rfl : M.B.src p = v := by rw [h₁] at hv; injection hv
    have e : M.B.tgt p = M.B.src q := by rw [h₂] at k₁; injection k₁
    rw [ha.mul hg hh, h₃, k₃, Val.mul_ar e]
    exact congrArg Val.el (M.act_mul e he)

/-- Dependent pairs. -/
def SemTy.sig (A B : SemTy M) : SemTy M := fun γ =>
  { tr := fun g x =>
      let y := (A γ).tr g x.fst
      .pair y ((B (cons y γ)).tr (cons y.one g) x.snd)
    Ob := fun x => ∃ y z, x = .pair y z ∧ (A γ).Ob y ∧ (B (cons y γ)).Ob z
    Hom := fun x y r => ∃ x₁ x₂ y₁ y₂ r₁ r₂, x = .pair x₁ x₂ ∧ y = .pair y₁ y₂ ∧ r = .pair r₁ r₂ ∧
      (A γ).Hom x₁ y₁ r₁ ∧ (B (cons x₁ γ)).Ob x₂ ∧
      (B (cons y₁ γ)).Hom ((B (cons y₁ γ)).tr (cons r₁ γ.one) x₂) y₂ r₂ }

theorem GoodTy.sig {C : SemCtx M} (hC : GoodCtx C) {A B : SemTy M} (hA : GoodTy C A)
    (hB : GoodTy (C.ext A) B) : GoodTy C (.sig A B) := by
  have hE := hC.ext hA
  have ob : ∀ {γ x}, C.Ob γ → (A γ).Ob x → (C.ext A).Ob (cons x γ) := fun h h' => ⟨h, h'⟩
  have L := fun {γ x y r} (hγ : C.Ob γ) (h : (A γ).Hom x y r) => hom_last hC hA hγ h
  constructor
  case src =>
    rintro _ _ _ _ hγ ⟨x₁, x₂, y₁, y₂, r₁, r₂, rfl, rfl, rfl, h₁, hx, h₂⟩
    exact ⟨_, _, rfl, hA.src hγ h₁, hx⟩
  case tgt =>
    rintro _ _ _ _ hγ ⟨x₁, x₂, y₁, y₂, r₁, r₂, rfl, rfl, rfl, h₁, hx, h₂⟩
    exact ⟨_, _, rfl, hA.tgt hγ h₁, hB.tgt (ob hγ (hA.tgt hγ h₁)) h₂⟩
  case one =>
    rintro γ _ hγ ⟨y, z, rfl, hy, hz⟩
    refine ⟨_, _, _, _, _, _, rfl, rfl, rfl, hA.one hγ hy, hz, ?_⟩
    rw [← Env.one_cons, hB.tr_one (ob hγ hy) hz]
    exact hB.one (ob hγ hy) hz
  case mul =>
    rintro γ _ _ _ _ _ hγ ⟨x₁, x₂, y₁, y₂, r₁, r₂, rfl, rfl, rfl, h₁, hx, h₂⟩
      ⟨_, _, z₁, z₂, s₁, s₂, e, rfl, rfl, k₁, hy, k₂⟩
    injection e with e e'
    subst e e'
    refine ⟨_, _, _, _, _, _, rfl, rfl, rfl, hA.mul hγ h₁ k₁, hx, ?_⟩
    have := hB.tr_mul (L hγ h₁) (L hγ k₁) hx
    rw [Env.mul_cons, Env.one_mul_one] at this
    rw [this]
    exact hB.mul (ob hγ (hA.tgt hγ k₁)) (hB.tr_hom (L hγ k₁) h₂) k₂
  case inv =>
    rintro γ _ _ _ hγ ⟨x₁, x₂, y₁, y₂, r₁, r₂, rfl, rfl, rfl, h₁, hx, h₂⟩
    have oy := ob hγ (hA.tgt hγ h₁)
    have ox := ob hγ (hA.src hγ h₁)
    refine ⟨_, _, _, _, _, _, rfl, rfl, rfl, hA.inv hγ h₁, hB.tgt oy h₂, ?_⟩
    have := hB.tr_hom (L hγ (hA.inv hγ h₁)) (hB.inv oy h₂)
    have e := hB.tr_mul (L hγ h₁) (L hγ (hA.inv hγ h₁)) hx
    rw [Env.mul_cons, Env.one_mul_one, hA.mul_inv hγ h₁, ← Env.one_cons, hB.tr_one ox hx] at e
    rwa [← e] at this
  case one_mul =>
    rintro γ _ _ _ hγ ⟨x₁, x₂, y₁, y₂, r₁, r₂, rfl, rfl, rfl, h₁, hx, h₂⟩
    refine congr2 Val.pair (hA.one_mul hγ h₁) ?_
    rw [← hB.one_tr hE (L hγ h₁) hx]
    exact hB.one_mul (ob hγ (hA.tgt hγ h₁)) h₂
  case mul_one =>
    rintro γ _ _ _ hγ ⟨x₁, x₂, y₁, y₂, r₁, r₂, rfl, rfl, rfl, h₁, hx, h₂⟩
    exact congr2 Val.pair (hA.mul_one hγ h₁) (hB.mul_one (ob hγ (hA.tgt hγ h₁)) h₂)
  case mul_inv =>
    rintro γ _ _ _ hγ ⟨x₁, x₂, y₁, y₂, r₁, r₂, rfl, rfl, rfl, h₁, hx, h₂⟩
    refine congr2 Val.pair (hA.mul_inv hγ h₁) ?_
    rw [← hB.one_tr hE (L hγ h₁) hx]
    exact hB.mul_inv (ob hγ (hA.tgt hγ h₁)) h₂
  case inv_mul =>
    rintro γ _ _ _ hγ ⟨x₁, x₂, y₁, y₂, r₁, r₂, rfl, rfl, rfl, h₁, hx, h₂⟩
    exact congr2 Val.pair (hA.inv_mul hγ h₁) (hB.inv_mul (ob hγ (hA.tgt hγ h₁)) h₂)
  case one_hom =>
    rintro γ _ _ _ hγ ⟨x₁, x₂, y₁, y₂, r₁, r₂, rfl, rfl, rfl, h₁, hx, h₂⟩
    refine congr2 Val.pair (hA.one_hom hγ h₁) ?_
    rw [← hB.one_tr hE (L hγ h₁) hx]
    exact hB.one_hom (ob hγ (hA.tgt hγ h₁)) h₂
  case tr_ob =>
    rintro γ γ' g _ hg ⟨y, z, rfl, hy, hz⟩
    exact ⟨_, _, rfl, hA.tr_ob hg hy, hB.tr_ob (hom_tr hC hA hg hy) hz⟩
  case tr_hom =>
    rintro γ γ' g _ _ _ hg ⟨x₁, x₂, y₁, y₂, r₁, r₂, rfl, rfl, rfl, h₁, hx, h₂⟩
    have hγ := hC.src hg
    have hγ' := hC.tgt hg
    have h₁' := hA.tr_hom hg h₁
    have tx := hom_tr hC hA hg (hA.src hγ h₁)
    have ty := hom_tr hC hA hg (hA.tgt hγ h₁)
    refine ⟨_, _, _, _, _, _, rfl, rfl, rfl, h₁', hB.tr_ob tx hx, ?_⟩
    have := hB.tr_hom ty h₂
    have e₁ := hB.tr_mul tx (L hγ' h₁') hx
    have e₂ := hB.tr_mul (L hγ h₁) ty hx
    rw [Env.mul_cons, hC.mul_one hg, hA.one_mul hγ' h₁'] at e₁
    rw [Env.mul_cons, hC.one_mul hg, hA.mul_one hγ' h₁'] at e₂
    rw [← e₂, e₁] at this
    exact this
  case tr_one =>
    rintro γ _ hγ ⟨y, z, rfl, hy, hz⟩
    simp only [SemTy.sig, Val.fst, Val.snd]
    rw [hA.tr_one hγ hy, ← Env.one_cons, hB.tr_one (ob hγ hy) hz]
  case tr_mul =>
    rintro γ γ' γ'' g h _ hg hh ⟨y, z, rfl, hy, hz⟩
    have hy' := hA.tr_ob hg hy
    have := hB.tr_mul (hom_tr hC hA hg hy) (hom_tr hC hA hh hy') hz
    rw [Env.mul_cons, ← hA.one_tr hC hh hy', Val.one_mul_one] at this
    simp only [SemTy.sig, Val.fst, Val.snd]
    rw [hA.tr_mul hg hh hy, this, hA.one_tr hC hh hy']

/-- Identity types: the arrows from `a` to `b`. -/
noncomputable def SemTy.id (A : SemTy M) (a b : SemTm M) : SemTy M :=
  .discrete (fun γ g x => ((a γ).arr g).inv.mul (x.mul ((b γ).arr g)))
    fun γ x => (A γ).Hom (a γ).obj (b γ).obj x

theorem GoodTy.id {C : SemCtx M} (hC : GoodCtx C) {A : SemTy M} {a b : SemTm M} (hA : GoodTy C A)
    (ha : GoodTm C A a) (hb : GoodTm C A b) : GoodTy C (.id A a b) := by
  have key : ∀ {γ γ' g x}, C.Hom γ γ' g → (A γ).Hom (a γ).obj (b γ).obj x →
      (A γ').Hom (a γ').obj (b γ').obj (((a γ').arr g).inv.mul (x.mul ((b γ').arr g))) := by
    intro γ γ' g x hg h
    have hγ' := hC.tgt hg
    exact hA.mul hγ' (hA.inv hγ' (ha.hom hg)) (hA.mul hγ' (hA.tr_hom hg h) (hb.hom hg))
  refine .discrete key ?_ ?_ ?_
  · intro γ γ' g x hg h
    have hγ := hC.src hg
    have hγ' := hC.tgt hg
    rw [hA.one_hom hγ' (key hg h), ← hA.one_hom hγ' (hA.inv hγ' (ha.hom hg)), Val.one_inv,
      hA.one_hom hγ' (ha.hom hg), hA.one_tr hC hg (ha.ob hγ), hA.one_hom hγ h]
  · intro γ x hγ h
    rw [ha.one hγ, hb.one hγ, hA.mul_one hγ h, Val.inv_one, hA.one_mul hγ h]
  · intro γ γ' γ'' g h x hg hh _
    rw [ha.mul hg hh, hb.mul hg hh, Val.inv_mul_rev]
    simp only [Val.mul_assoc]

/-! ## Term formers -/

section Terms

variable {C : SemCtx M} (hC : GoodCtx C)

/-- A variable. -/
def SemTm.var (M : Model S) (i : Nat) : SemTm M := fun γ => { obj := γ i, arr := fun g => g i }

/-- A value that does not depend on the environment. -/
def SemTm.const (x : Val M) : SemTm M := fun _ => { obj := x, arr := fun _ => x.one }

/-- The computation step to `t`: the identity path. -/
def SemTm.step (t : SemTm M) : SemTm M := fun γ =>
  { obj := (t γ).obj.one, arr := fun _ => (t γ).obj.one.one }

/-- The eta step to `s`: the identity path, or a turn of the first component. -/
def SemTm.eta (s : SemTm M) : SemTm M := fun γ =>
  { obj := (s γ).obj.turn, arr := fun _ => (s γ).obj.turn.one }

/-- The triangle for `h` at the components of `s`: the identity path of an identity
path of the value of `h`. -/
def SemTm.triangle (h s : SemTm M) : SemTm M := fun γ =>
  let x := (h (cons (s γ).obj.snd (cons (s γ).obj.fst γ))).obj
  { obj := x.one.one, arr := fun _ => x.one.one.one }

/-- A pair. -/
def SemTm.pair (a b : SemTm M) : SemTm M := fun γ =>
  { obj := .pair (a γ).obj (b γ).obj, arr := fun g => .pair ((a γ).arr g) ((b γ).arr g) }

/-- The first projection. -/
def SemTm.fst (s : SemTm M) : SemTm M := fun γ =>
  { obj := (s γ).obj.fst, arr := fun g => ((s γ).arr g).fst }

/-- The second projection. -/
def SemTm.snd (s : SemTm M) : SemTm M := fun γ =>
  { obj := (s γ).obj.snd, arr := fun g => ((s γ).arr g).snd }

/-- Path induction: transport in the motive along the arrow from `(a, refl a)` to
`(b, p)`. -/
def SemTm.J (T : SemTy M) (d b p : SemTm M) : SemTm M := fun γ =>
  { obj := (T (cons (p γ).obj (cons (b γ).obj γ))).tr
      (cons (p γ).obj.one (cons (p γ).obj γ.one)) (d γ).obj
    arr := (d γ).arr }

theorem GoodTm.var_zero {T : SemTy M} :
    GoodTm (C.ext T) (T.pull (.wk M)) (.var M 0) where
  ob h := h.2
  hom h := h.2.2
  one _ := rfl
  mul _ _ := rfl

theorem GoodTm.vertex (v : G.Vertex) : GoodTm C (.base M) (.const (.ob (M.vertex v))) where
  ob _ := ⟨_, rfl⟩
  hom _ := ⟨M.B.one (M.vertex v), by simp [SemTm.const, SemTy.base], by simp [SemTm.const], rfl⟩
  one _ := rfl
  mul _ _ := (Val.one_mul_one _).symm

theorem GoodTm.point {F : S.Sym} {v : G.Vertex} (x : S.Pt F v) :
    GoodTm C (.fam F (.const (.ob (M.vertex v)))) (.const (.el (M.pt x))) where
  ob _ := ⟨_, _, rfl, rfl, M.pt_fib x⟩
  hom _ := by
    have e := congrArg (Val.el (M := M)) (M.act_one (M.pt_fib x))
    exact ⟨⟨_, _, rfl, e, M.pt_fib x⟩, e, rfl⟩
  one _ := rfl
  mul _ _ := rfl

include hC

omit hC in
/-- The action of a path on arrows is determined by its value. -/
theorem GoodTm.arr_id {A : SemTy M} {a b p : SemTm M} (hp : GoodTm C (.id A a b) p)
    {γ γ' g : Env M} (hg : C.Hom γ γ' g) : (p γ').arr g = (p γ').obj.one := by
  obtain ⟨_, e, e'⟩ := hp.hom hg
  rw [e', e]

/-- Two terms with the same denotation are connected by a computation step. -/
theorem GoodTm.step {T : SemTy M} {s t : SemTm M} (hT : GoodTy C T) (ht : GoodTm C T t)
    (h : ∀ γ, C.Ob γ → (s γ).obj = (t γ).obj)
    (h' : ∀ γ γ' g, C.Hom γ γ' g → (s γ').arr g = (t γ').arr g) :
    GoodTm C (.id T s t) (.step t) where
  ob {γ} hγ := by
    change (T γ).Hom (s γ).obj (t γ).obj (t γ).obj.one
    rw [h γ hγ]; exact hT.one hγ (ht.ob hγ)
  hom {γ γ' g} hg := by
    have hγ := hC.src hg
    have hγ' := hC.tgt hg
    have k := ht.hom hg
    have e : ((s γ').arr g).inv.mul ((t γ).obj.one.mul ((t γ').arr g)) = (t γ').obj.one := by
      rw [h' _ _ _ hg, ← hT.one_tr hC hg (ht.ob hγ), hT.one_mul hγ' k, hT.inv_mul hγ' k]
    have o : (T γ').Hom (s γ').obj (t γ').obj (t γ').obj.one := by
      rw [h γ' hγ']; exact hT.one hγ' (ht.ob hγ')
    refine ⟨?_, e, ?_⟩
    · change (T γ').Hom (s γ').obj (t γ').obj
        (((s γ').arr g).inv.mul ((t γ).obj.one.mul ((t γ').arr g)))
      rw [e]; exact o
    · exact (congrArg Val.one e).symm
  one _ := rfl
  mul {γ γ' γ'' g h} hg hh := by
    have hγ' := hC.tgt hg
    change (t γ'').obj.one.one = (t γ').obj.one.one.mul (t γ'').obj.one.one
    have k := ht.hom hh
    rw [← hT.one_hom (hC.tgt hh) (hT.inv (hC.tgt hh) k), Val.one_inv, hT.one_hom (hC.tgt hh) k,
      hT.one_tr hC hh (ht.ob hγ'), Val.one_mul_one]

theorem GoodTm.pair {A B : SemTy M} {a b : SemTm M} (hA : GoodTy C A) (hB : GoodTy (C.ext A) B)
    (ha : GoodTm C A a) (hb : GoodTm C (B.pull (.cons a (.id M))) b) :
    GoodTm C (.sig A B) (.pair a b) where
  ob hγ := ⟨_, _, rfl, ha.ob hγ, hb.ob hγ⟩
  hom {γ γ' g} hg := by
    have hγ := hC.src hg
    have hγ' := hC.tgt hg
    have tx := hom_tr hC hA hg (ha.ob hγ)
    refine ⟨_, _, _, _, _, _, rfl, rfl, rfl, ha.hom hg, hB.tr_ob tx (hb.ob hγ), ?_⟩
    have := hB.tr_mul tx (hom_last hC hA hγ' (ha.hom hg)) (hb.ob hγ)
    rw [Env.mul_cons, hC.mul_one hg, hA.one_mul hγ' (ha.hom hg)] at this
    exact this ▸ hb.hom hg
  one hγ := congr2 Val.pair (ha.one hγ) (hb.one hγ)
  mul hg hh := congr2 Val.pair (ha.mul hg hh) (hb.mul hg hh)

omit hC in
theorem GoodTm.fst {A B : SemTy M} {s : SemTm M} (hs : GoodTm C (.sig A B) s) :
    GoodTm C A (.fst s) where
  ob {γ} hγ := by
    obtain ⟨y, z, e, hy, hz⟩ := hs.ob hγ
    simp only [SemTm.fst, e]; exact hy
  hom {γ γ' g} hg := by
    obtain ⟨_, _, _, _, _, _, e₁, e₂, e₃, h₁, _, _⟩ := hs.hom hg
    injection e₁ with e₁ _
    simp only [SemTm.fst, e₂, e₃]
    rw [e₁]; exact h₁
  one hγ := by
    obtain ⟨y, z, e, hy, hz⟩ := hs.ob hγ
    simp only [SemTm.fst, hs.one hγ, e]; rfl
  mul hg hh := by
    obtain ⟨_, _, _, _, _, _, _, _, e, _, _, _⟩ := hs.hom hg
    obtain ⟨_, _, _, _, _, _, _, _, e', _, _, _⟩ := hs.hom hh
    simp only [SemTm.fst, hs.mul hg hh, e, e']; rfl

theorem GoodTm.snd {A B : SemTy M} {s : SemTm M} (hA : GoodTy C A) (hB : GoodTy (C.ext A) B)
    (hs : GoodTm C (.sig A B) s) : GoodTm C (B.pull (.cons (.fst s) (.id M))) (.snd s) where
  ob {γ} hγ := by
    obtain ⟨y, z, e, hy, hz⟩ := hs.ob hγ
    simp only [SemTy.pull, SemSub.cons, SemSub.id, SemTm.fst, SemTm.snd, e]; exact hz
  hom {γ γ' g} hg := by
    have hγ' := hC.tgt hg
    obtain ⟨y, z, e, hy, hz⟩ := hs.ob (hC.src hg)
    obtain ⟨_, _, _, _, _, _, e₁, e₂, e₃, h₁, _, h₂⟩ := hs.hom hg
    rw [e] at e₁
    injection e₁ with e₁ e₁'
    subst e₁ e₁'
    change (A γ').Hom ((A γ').tr g y) _ _ at h₁
    simp only [SemTy.pull, SemSub.cons, SemSub.id, SemTm.fst, SemTm.snd, e, e₂, e₃]
    have := hB.tr_mul (hom_tr hC hA hg hy) (hom_last hC hA hγ' h₁) hz
    rw [Env.mul_cons, hC.mul_one hg, hA.one_mul hγ' h₁] at this
    exact this ▸ h₂
  one hγ := by
    obtain ⟨y, z, e, hy, hz⟩ := hs.ob hγ
    simp only [SemTm.snd, hs.one hγ, e]; rfl
  mul hg hh := by
    obtain ⟨_, _, _, _, _, _, _, _, e, _, _, _⟩ := hs.hom hg
    obtain ⟨_, _, _, _, _, _, _, _, e', _, _, _⟩ := hs.hom hh
    simp only [SemTm.snd, hs.mul hg hh, e, e']; rfl

/-- The arrow from `(a, refl a)` to `(b, p)`.  Its first component is `p`. -/
theorem hom_path {A : SemTy M} {a b p : SemTm M} (hA : GoodTy C A) (ha : GoodTm C A a)
    (hp : GoodTm C (.id A a b) p) {γ : Env M} (hγ : C.Ob γ) :
    ((C.ext A).ext (.id (A.pull (.wk M)) (a.pull (.wk M)) (.var M 0))).Hom
      (cons (a γ).obj.one (cons (a γ).obj γ)) (cons (p γ).obj (cons (b γ).obj γ))
      (cons (p γ).obj.one (cons (p γ).obj γ.one)) := by
  have h : (A γ).Hom (a γ).obj (b γ).obj (p γ).obj := hp.ob hγ
  have h' := hA.one hγ (ha.ob hγ)
  have e : ((a γ).arr γ.one).inv.mul ((a γ).obj.one.mul (p γ).obj) = (p γ).obj := by
    rw [ha.one hγ, Val.inv_one, hA.one_mul hγ h, hA.one_mul hγ h]
  refine ⟨hom_last hC hA hγ h, h', ?_, e, ?_⟩
  · change (A γ).Hom (a γ).obj (b γ).obj (((a γ).arr γ.one).inv.mul ((a γ).obj.one.mul (p γ).obj))
    rw [e]; exact h
  · exact (congrArg Val.one e).symm

/-- **Path induction** in the model. -/
theorem GoodTm.J {A T : SemTy M} {a b d p r : SemTm M} (hA : GoodTy C A) (ha : GoodTm C A a)
    (hb : GoodTm C A b) (hp : GoodTm C (.id A a b) p) (hr : r = .step a)
    (hT : GoodTy ((C.ext A).ext (.id (A.pull (.wk M)) (a.pull (.wk M)) (.var M 0))) T)
    (hd : GoodTm C (T.pull (.cons r (.cons a (.id M)))) d) :
    GoodTm C (T.pull (.cons p (.cons b (.id M)))) (.J T d b p) where
  ob hγ := hT.tr_ob (hom_path hC hA ha hp hγ) (by subst hr; exact hd.ob hγ)
  hom {γ γ' g} hg := by
    subst hr
    have hγ := hC.src hg
    have hγ' := hC.tgt hg
    have W : GoodSub (C.ext A) C (.wk M) := .wk
    have hE := hC.ext hA
    have sA : GoodSub C (C.ext A) (.cons a (.id M)) := .cons hC .id ha
    have sB : GoodSub C (C.ext A) (.cons b (.id M)) := .cons hC .id hb
    have sa : GoodSub C _ (.cons (.step a) (.cons a (.id M))) :=
      sA.cons (T := .id (A.pull (.wk M)) (a.pull (.wk M)) (.var M 0)) hC
        (GoodTm.step hC hA ha (fun _ _ => rfl) fun _ _ _ _ => rfl)
    have sb : GoodSub C _ (.cons p (.cons b (.id M))) :=
      sB.cons (T := .id (A.pull (.wk M)) (a.pull (.wk M)) (.var M 0)) hC hp
    have K := hom_path hC hA ha hp hγ
    have K' := hom_path hC hA ha hp hγ'
    obtain ⟨_, ep, ep'⟩ := hp.hom hg
    change ((a γ').arr g).inv.mul ((p γ).obj.mul ((b γ').arr g)) = (p γ').obj at ep
    change (p γ').arr g = (((a γ').arr g).inv.mul ((p γ).obj.mul ((b γ').arr g))).one at ep'
    have h : (A γ).Hom (a γ).obj (b γ).obj (p γ).obj := hp.ob hγ
    have h' : (A γ').Hom (a γ').obj (b γ').obj (p γ').obj := hp.ob hγ'
    have hpb := hA.mul hγ' (hA.tr_hom hg h) (hb.hom hg)
    have square : (p γ).obj.mul ((b γ').arr g) = ((a γ').arr g).mul (p γ').obj := by
      rw [← ep, ← Val.mul_assoc, hA.mul_inv hγ' (ha.hom hg), hA.one_mul hγ' hpb]
    have o : (p γ).obj.one = (p γ').obj.one := by
      rw [hA.one_hom hγ h, hA.one_hom hγ' h', ← hA.one_tr hC hg (ha.ob hγ),
        ← hA.one_hom hγ' (ha.hom hg), ← Val.one_inv, hA.one_hom hγ' (hA.inv hγ' (ha.hom hg))]
    have comp : Env.mul (cons (p γ).obj.one (cons (p γ).obj γ.one))
          (cons ((p γ').arr g) (cons ((b γ').arr g) g)) =
        Env.mul (cons (a γ').obj.one.one (cons ((a γ').arr g) g))
          (cons (p γ').obj.one (cons (p γ').obj γ'.one)) := by
      simp only [Env.mul_cons]
      rw [ep', ep, o, square, hC.one_mul hg, hC.mul_one hg, ← hA.one_hom hγ' h', Val.one_mul_one]
    have := hT.tr_hom K' (hd.hom hg)
    have e₁ := hT.tr_mul K (sb.hom hg) (hd.ob hγ)
    have e₂ := hT.tr_mul (sa.hom hg) K' (hd.ob hγ)
    simp only [SemSub.cons, SemSub.id, SemTm.step] at e₁ e₂
    rw [comp] at e₁
    have e := e₁.symm.trans e₂
    simp only [SemTy.pull, SemSub.cons, SemSub.id, SemTm.J, SemTm.step] at this ⊢
    rw [e]; exact this
  one {γ} hγ := by
    subst hr
    refine (hd.one hγ).trans ?_
    have sa : GoodCtx ((C.ext A).ext (.id (A.pull (.wk M)) (a.pull (.wk M)) (.var M 0))) :=
      (hC.ext hA).ext (.id (hC.ext hA) (hA.pull .wk) (ha.pull .wk) .var_zero)
    exact (hT.one_tr sa (hom_path hC hA ha hp hγ) (hd.ob hγ)).symm
  mul hg hh := hd.mul hg hh

/-! ### The eta step -/

/-- Away from pairs of base points the eta step is an identity path. -/
theorem GoodTm.eta_step {A B : SemTy M} {s : SemTm M} (hA : GoodTy C A)
    (hB : GoodTy (C.ext A) B) (hs : GoodTm C (.sig A B) s) :
    GoodTm C (.id (.sig A B) (.pair (.fst s) (.snd s)) s) (.step s) := by
  refine .step hC (.sig hC hA hB) hs (fun γ hγ => ?_) fun γ γ' g hg => ?_
  · obtain ⟨y, z, e, _, _⟩ := hs.ob hγ
    simp only [SemTm.pair, SemTm.fst, SemTm.snd, e, Val.fst, Val.snd]
  · obtain ⟨_, _, _, _, _, _, _, _, e, _, _, _⟩ := hs.hom hg
    simp only [SemTm.pair, SemTm.fst, SemTm.snd, e, Val.fst, Val.snd]

/-- At pairs of base points the eta step turns the first component. -/
theorem GoodTm.eta_base {s : SemTm M} (hs : GoodTm C (.sig (.base M) (.base M)) s) :
    GoodTm C (.id (.sig (.base M) (.base M)) (.pair (.fst s) (.snd s)) s) (.eta s) := by
  have ob : ∀ {γ}, C.Ob γ → (SemTy.id (.sig (.base M) (.base M)) (.pair (.fst s) (.snd s)) s γ).Ob
      (s γ).obj.turn := by
    intro γ hγ
    obtain ⟨_, _, e, ⟨v, rfl⟩, ⟨w, rfl⟩⟩ := hs.ob hγ
    simp only [SemTy.id, SemTy.discrete, SemTm.pair, SemTm.fst, SemTm.snd, e, Val.fst, Val.snd,
      Val.turn]
    exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, ⟨M.turn v, by simp, by simp, rfl⟩, ⟨w, rfl⟩,
      ⟨M.B.one w, by simp [SemTy.base], by simp, rfl⟩⟩
  have turn_one : ∀ {γ}, C.Ob γ → (s γ).obj.turn.one = .pair .star .star := by
    intro γ hγ
    obtain ⟨_, _, e, ⟨v, rfl⟩, ⟨w, rfl⟩⟩ := hs.ob hγ
    rw [e]; rfl
  refine ⟨ob, fun {γ γ' g} hg => ?_, fun _ => rfl, fun hg hh => ?_⟩
  · have key : (SemTy.id (.sig (.base M) (.base M)) (.pair (.fst s) (.snd s)) s γ').tr g
        (s γ).obj.turn = (s γ').obj.turn := by
      obtain ⟨_, _, e, ⟨v, rfl⟩, ⟨w, rfl⟩⟩ := hs.ob (hC.src hg)
      obtain ⟨_, _, _, _, _, _, e₁, e₂, e₃, ⟨p, rfl, rfl, rfl⟩, _, ⟨q, e₄, rfl, rfl⟩⟩ := hs.hom hg
      rw [e] at e₁
      simp only [SemTy.sig, SemTy.base, Val.fst, Val.snd, Val.pair.injEq, Val.ob.injEq] at e₁ e₄
      obtain ⟨rfl, rfl⟩ := e₁
      injection e₄ with e₄
      subst e₄
      simp only [SemTy.id, SemTy.discrete, SemTm.pair, SemTm.fst, SemTm.snd, e, e₂, e₃, Val.fst,
        Val.snd, Val.turn, Val.inv, Val.mul_pair]
      refine congr2 Val.pair ?_ ?_
      · rw [Val.mul_ar (by simp), Val.mul_ar (by simp)]
        refine congrArg Val.ar ?_
        rw [M.B.mul_congr rfl (M.turn_natural p) _ (by simp),
          ← M.B.assoc _ _ _ (by simp) (by simp),
          M.B.mul_congr (M.B.inv_mul p (by simp)) rfl _ (by simp)]
        simp
      · rw [Val.mul_ar (by simp), Val.mul_ar (by simp)]
        refine congrArg Val.ar ?_
        rw [M.B.mul_congr rfl (M.B.one_mul _ q (by simp)) _ (by simp), M.B.inv_mul]
    exact ⟨key.symm ▸ ob (hC.tgt hg), key, congrArg Val.one key.symm⟩
  · change (s _).obj.turn.one = (s _).obj.turn.one.mul (s _).obj.turn.one
    rw [turn_one (hC.tgt hg), turn_one (hC.tgt hh)]; rfl

end Terms

end ComputationalPaths.DependentPath
