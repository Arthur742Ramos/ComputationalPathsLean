/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.TypedPath.Coherence

/-!
# Normal forms of points, and changing the constants

The proof of `PathEq.coherence` evaluates a point term and quotes the value back.
This file uses the term that comes out, `Tm.nf t`.

* `Tm.conv_nf`: every point computes to its normal form.
* `Tm.conv_iff_nf`: two points are convertible exactly when their normal forms are
  the same term.
* `Tm.nf_map`: normalisation commutes with changing the constants, that is, with
  `Tm.map f` for any map `f` of vertices.
* `Tm.zip` and `Tm.map_ext₂`: a term over pairs of constants is the same as two
  terms that agree up to their constants.

"Normal form" means the chosen representative of a conversion class.  That it has
no redex is not proved here and not needed.
-/

namespace ComputationalPaths.TypedPath

universe u

variable {G H K : Graph.{u}} {Γ Δ Θ : Ctx} {A B : Ty}

/-- The graph with vertices `C` and no edges.  Terms over it are the simply typed
lambda terms with constants in `C`. -/
abbrev consts (C : Type u) : Graph.{u} := ⟨C, fun _ _ => PEmpty⟩

/-! ## Changing the constants -/

namespace Tm

/-- Replace every vertex `v` by `f v`. -/
def map (f : G.Vertex → H.Vertex) : {Γ : Ctx} → {A : Ty} → Tm G Γ A → Tm H Γ A
  | _, _, .var x => .var x
  | _, _, .vertex v => .vertex (f v)
  | _, _, .pair a b => .pair (map f a) (map f b)
  | _, _, .fst a => .fst (map f a)
  | _, _, .snd a => .snd (map f a)
  | _, _, .lam b => .lam (map f b)
  | _, _, .app g a => .app (map f g) (map f a)

theorem map_map (f : G.Vertex → H.Vertex) (g : H.Vertex → K.Vertex) (t : Tm G Γ A) :
    (t.map f).map g = (t.map (g ∘ f) : Tm K Γ A) := by
  induction t with
  | _ => simp_all [map]

theorem map_id (t : Tm G Γ A) : (t.map id : Tm G Γ A) = t := by
  induction t with
  | _ => simp_all [map]

theorem map_congr {f g : G.Vertex → H.Vertex} (h : ∀ v, f v = g v) (t : Tm G Γ A) :
    (t.map f : Tm H Γ A) = t.map g := by
  rw [funext h]

theorem map_ren (f : G.Vertex → H.Vertex) (t : Tm G Γ A) : ∀ {Δ : Ctx} (ρ : Ren Γ Δ),
    ((t.ren ρ).map f : Tm H Δ A) = (t.map f).ren ρ := by
  induction t with
  | _ => intros; simp_all [map, ren]

end Tm

/-- Replace the constants of a substitution. -/
abbrev Sub.map (f : G.Vertex → H.Vertex) (σ : Sub G Γ Δ) : Sub H Γ Δ := fun A x => (σ A x).map f

theorem Sub.map_lift (f : G.Vertex → H.Vertex) (σ : Sub G Γ Δ) :
    (Sub.map f σ.lift : Sub H (B :: Γ) (B :: Δ)) = (Sub.map f σ).lift := by
  funext A x
  cases x with
  | zero => rfl
  | succ x => exact (σ A x).map_ren f wk

theorem Sub.map_inst (f : G.Vertex → H.Vertex) (u : Tm G Γ B) :
    (Sub.map f (inst u) : Sub H (B :: Γ) Γ) = inst (u.map f) := by
  funext A x; cases x <;> rfl

theorem Tm.map_subst (f : G.Vertex → H.Vertex) (t : Tm G Γ A) : ∀ {Δ : Ctx} (σ : Sub G Γ Δ),
    ((t.subst σ).map f : Tm H Δ A) = (t.map f).subst (Sub.map f σ) := by
  induction t with
  | lam b ih => intro Δ σ; simp only [subst, map, ih, Sub.map_lift]
  | _ => intros; simp_all [map, subst]

/-- Conversion is stable under a change of constants. -/
theorem Conv.map (f : G.Vertex → H.Vertex) {a b : Tm G Γ A} :
    Conv a b → Conv (a.map f : Tm H Γ A) (b.map f) := by
  rintro ⟨p, h⟩
  induction p with
  | edge e => exact h.elim
  | refl a => exact ⟨.refl _⟩
  | fstBeta a b => exact ⟨.fstBeta _ _⟩
  | sndBeta a b => exact ⟨.sndBeta _ _⟩
  | pairEta a => exact ⟨.pairEta _⟩
  | beta b a e =>
      have e' := (congrArg (Tm.map f) e).trans ((b.map_subst f _).trans
        (congrArg (Tm.subst _) (Sub.map_inst f a)))
      exact ⟨⟨.beta (b.map f) (a.map f) e', trivial⟩⟩
  | eta g e =>
      have e' := (congrArg (Tm.map f) e).trans (congrArg (fun k => Tm.lam (.app k (.var .zero)))
        (g.map_ren f wk))
      exact ⟨⟨.eta (g.map f) e', trivial⟩⟩
  | symm p ih => exact (ih h).elim fun h => ⟨h.symm⟩
  | trans p q ih ih' => exact (ih h.1).elim fun k => (ih' h.2).elim fun k' => ⟨k.trans k'⟩
  | pair p q ih ih' =>
      exact (ih h.1).elim fun k => (ih' h.2).elim fun k' => ⟨⟨k.1.pair k'.1, k.2, k'.2⟩⟩
  | fst p ih => exact (ih h).elim fun h => ⟨h.fst⟩
  | snd p ih => exact (ih h).elim fun h => ⟨h.snd⟩
  | lam p ih => exact (ih h).elim fun h => ⟨⟨h.1.lam, h.2⟩⟩
  | app p q ih ih' => exact (ih h.1).elim fun k => (ih' h.2).elim fun k' => ⟨k.app k'⟩

/-! ## Normal forms -/

/-- The identity environment. -/
def idEnv (G : Graph.{u}) (Γ : Ctx) : Env (fun _ x => .var x : Sub G Γ Γ) :=
  fun A _ => (val G A).reflect (.refl _)

/-- Evaluate a point and quote its value. -/
def Tm.nf (t : Tm G Γ A) : Tm G Γ A :=
  ((val G A).quote ((fund t).ev (fun _ x => .var x) (idEnv G Γ))).tm

@[simp] theorem Tm.nf_vertex (v : G.Vertex) : (Tm.vertex v : Tm G Γ .base).nf = .vertex v := rfl

/-- Convertible points have the same normal form. -/
theorem Conv.nf_eq {a b : Tm G Γ A} : Conv a b → a.nf = b.nf := fun ⟨h⟩ =>
  congrArg NF.tm ((congrArg (val G A).quote (fund_comp h.1 h.2 _ (idEnv G Γ))).trans
    ((val G A).quote_star _ _))

/-! ### Normal forms and constants

Evaluation over two graphs is related by a logical relation that compares the
quoted terms and ignores the paths. -/

/-- Two values over different graphs agree up to the map `f` of constants. -/
def VRel (f : G.Vertex → H.Vertex) : (A : Ty) → {Γ : Ctx} → {t : Tm G Γ A} → {t' : Tm H Γ A} →
    (val G A).El t → (val H A).El t' → Prop
  | .base, _, _, _, x, y => (NF.tm x).map f = NF.tm y
  | .prod A B, _, _, _, x, y => VRel f A x.1 y.1 ∧ VRel f B x.2 y.2
  | .arr A B, Γ, t, t', x, y => ∀ {Δ : Ctx} (ρ : Ren Γ Δ) {a : Tm G Δ A} {s : Tm G Δ (.arr A B)}
      {a' : Tm H Δ A} {s' : Tm H Δ (.arr A B)} (h : Hom s (t.ren ρ)) (h' : Hom s' (t'.ren ρ))
      (d : (val G A).El a) (d' : (val H A).El a'), VRel f A d d' →
        VRel f B (Val.Arr.fn x ρ h d) (Val.Arr.fn y ρ h' d')

namespace VRel

variable {f : G.Vertex → H.Vertex}

theorem star : ∀ {A : Ty} {t s : Tm G Γ A} {t' s' : Tm H Γ A} (p : Hom s t) (p' : Hom s' t')
    {x : (val G A).El t} {y : (val H A).El t'}, VRel f A x y →
    VRel f A ((val G A).star p x) ((val H A).star p' y)
  | .base, _, _, _, _, _, _, _, _, h => h
  | .prod _ _, _, _, _, _, _, _, _, _, h => ⟨star _ _ h.1, star _ _ h.2⟩
  | .arr _ _, _, _, _, _, _, _, _, _, h => fun ρ _ _ _ _ _ _ d d' hd => h ρ _ _ d d' hd

theorem ren : ∀ {A : Ty} {t : Tm G Γ A} {t' : Tm H Γ A} {x : (val G A).El t}
    {y : (val H A).El t'} (_ : VRel f A x y) {Δ : Ctx} (ρ : Ren Γ Δ),
    VRel f A ((val G A).ren x ρ) ((val H A).ren y ρ)
  | .base, _, _, _, _, h, _, ρ => (Tm.map_ren f _ ρ).trans (congrArg (Tm.ren · ρ) h)
  | .prod _ _, _, _, _, _, h, _, ρ => ⟨ren h.1 ρ, ren h.2 ρ⟩
  | .arr _ _, _, _, _, _, h, _, _ => fun _ _ _ _ _ _ _ d d' hd => h _ _ _ d d' hd

theorem quote_reflect (f : G.Vertex → H.Vertex) (A : Ty) :
    (∀ {Γ : Ctx} {t : Tm G Γ A} {t' : Tm H Γ A} {x : (val G A).El t} {y : (val H A).El t'},
      VRel f A x y → ((val G A).quote x).tm.map f = ((val H A).quote y).tm) ∧
    (∀ {Γ : Ctx} {t n : Tm G Γ A} {t' n' : Tm H Γ A} (c : Hom t n) (c' : Hom t' n'),
      n.map f = n' → VRel f A ((val G A).reflect c) ((val H A).reflect c')) := by
  induction A with
  | base => exact ⟨fun h => h, fun _ _ h => h⟩
  | prod A B ihA ihB =>
      exact ⟨fun h => congr (congrArg Tm.pair (ihA.1 h.1)) (ihB.1 h.2),
        fun _ _ h => ⟨ihA.2 _ _ (congrArg Tm.fst h), ihB.2 _ _ (congrArg Tm.snd h)⟩⟩
  | arr A B ihA ihB =>
      refine ⟨fun h => congrArg Tm.lam (ihB.1 (h _ _ _ _ _ (ihA.2 _ _ rfl))), ?_⟩
      intro Γ t n t' n' c c' h Δ ρ a s a' s' k k' d d' hd
      exact ihB.2 _ _ (congr (congrArg Tm.app ((Tm.map_ren f n ρ).trans (congrArg (Tm.ren · ρ) h)))
        (ihA.1 hd))

/-- Evaluation respects the relation. -/
theorem fund (t : Tm G Γ A) : ∀ {Δ : Ctx} {σ : Sub G Γ Δ} {σ' : Sub H Γ Δ} {e : Env σ}
    {e' : Env σ'}, (∀ A x, VRel f A (e A x) (e' A x)) →
      VRel f A ((TypedPath.fund t).ev σ e) ((TypedPath.fund (t.map f)).ev σ' e') := by
  induction t with
  | var x => exact fun h => h _ x
  | vertex v => exact fun _ => rfl
  | pair a b ih ih' => exact fun h => ⟨star _ _ (ih h), star _ _ (ih' h)⟩
  | fst a ih => exact fun h => (ih h).1
  | snd a ih => exact fun h => (ih h).2
  | app g a ih ih' => exact fun h => ih h _ _ _ _ _ (ih' h)
  | lam b ih =>
      intro Δ σ σ' e e' h Θ ρ a s a' s' k k' d d' hd
      refine star _ _ (ih fun C x => ?_)
      cases x with
      | zero => exact hd
      | succ x => exact ren (h _ x) ρ

end VRel

namespace Tm

/-- Normalisation commutes with changing the constants. -/
theorem nf_map (f : G.Vertex → H.Vertex) (t : Tm G Γ A) :
    ((t.map f : Tm H Γ A)).nf = t.nf.map f := by
  refine Eq.symm ((VRel.quote_reflect f A).1 ?_)
  exact VRel.fund t fun B _ => (VRel.quote_reflect f B).2 _ _ rfl

/-- Without edges every path term is a computation. -/
theorem _root_.ComputationalPaths.TypedPath.PathTm.isComp_consts {C : Type u}
    {a b : Tm (consts C) Γ A} (p : PathTm a b) : p.IsComp := by
  induction p with
  | edge e => exact e.elim
  | _ => simp_all [PathTm.IsComp]

/-- Every point computes to its normal form. -/
theorem conv_nf (t : Tm G Γ A) : Conv t t.nf := by
  let t₀ : Tm (consts G.Vertex) Γ A := Tm.map (G := G) (H := consts G.Vertex) id t
  obtain ⟨p, -⟩ := Quotient.exists_rep
    ((val _ A).quote ((fund t₀).ev (fun _ x => .var x) (idEnv _ Γ))).hom
  have h : Conv t₀ t₀.nf := by
    have : Conv (t₀.subst fun _ x => .var x) t₀.nf := ⟨⟨p, p.isComp_consts⟩⟩
    rwa [t₀.subst_var] at this
  have := h.map (G := consts G.Vertex) (H := G) id
  rwa [← nf_map (G := consts G.Vertex) (H := G) id t₀, map_map, Function.comp_id, map_id] at this

/-- Two points are convertible exactly when they have the same normal form. -/
theorem conv_iff_nf {a b : Tm G Γ A} : Conv a b ↔ a.nf = b.nf := by
  refine ⟨Conv.nf_eq, fun h => ?_⟩
  obtain ⟨p⟩ := a.conv_nf
  obtain ⟨q⟩ := b.conv_nf
  rw [h] at p
  exact ⟨p.trans q.symm⟩

@[simp] theorem nf_nf (t : Tm G Γ A) : t.nf.nf = t.nf := t.conv_nf.nf_eq.symm

/-- The normal form as a library `Path`: convertible points have separately
computed normal forms that agree.  It fails for two different vertices. -/
noncomputable def nfPath {a b : Tm G Γ A} (h : Conv a b) : Path a.nf b.nf :=
  Path.stepChain h.nf_eq

end Tm

/-! ## Terms over pairs of constants -/

/-- Pairs of constants that `f` and `g` send to the same constant. -/
abbrev Agree {X Y Z : Type u} (f : X → Z) (g : Y → Z) : Type u :=
  { x : X × Y // f x.1 = g x.2 }

/-- The first component. -/
abbrev Agree.fst {X Y Z : Type u} {f : X → Z} {g : Y → Z} (x : Agree f g) : X := x.1.1

/-- The second component. -/
abbrev Agree.snd {X Y Z : Type u} {f : X → Z} {g : Y → Z} (x : Agree f g) : Y := x.1.2

namespace Tm

/-- Two terms that agree after mapping their constants come from one term over the
pairs of constants that agree. -/
theorem zip (f : G.Vertex → K.Vertex) (g : H.Vertex → K.Vertex) (t : Tm G Γ A) :
    ∀ u : Tm H Γ A, (t.map f : Tm K Γ A) = u.map g →
      ∃ z : Tm (consts (Agree f g)) Γ A,
        z.map (H := G) Agree.fst = t ∧ z.map (H := H) Agree.snd = u := by
  induction t with
  | var x =>
      intro u h
      cases u <;> simp only [map, reduceCtorEq, var.injEq] at h
      subst h; exact ⟨.var x, rfl, rfl⟩
  | vertex v =>
      intro u h
      cases u <;> simp only [map, reduceCtorEq, vertex.injEq] at h
      exact ⟨.vertex ⟨(v, _), h⟩, rfl, rfl⟩
  | pair a b ih ih' =>
      intro u h
      cases u <;> simp only [map, reduceCtorEq, pair.injEq] at h
      obtain ⟨x, rfl, rfl⟩ := ih _ h.1
      obtain ⟨y, rfl, rfl⟩ := ih' _ h.2
      exact ⟨.pair x y, rfl, rfl⟩
  | fst a ih =>
      intro u h
      cases u <;> simp only [map, reduceCtorEq, fst.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨x, rfl, rfl⟩ := ih _ (eq_of_heq h)
      exact ⟨.fst x, rfl, rfl⟩
  | snd a ih =>
      intro u h
      cases u <;> simp only [map, reduceCtorEq, snd.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨x, rfl, rfl⟩ := ih _ (eq_of_heq h)
      exact ⟨.snd x, rfl, rfl⟩
  | lam b ih =>
      intro u h
      cases u <;> simp only [map, reduceCtorEq, lam.injEq] at h
      obtain ⟨x, rfl, rfl⟩ := ih _ h
      exact ⟨.lam x, rfl, rfl⟩
  | app k a ih ih' =>
      intro u h
      cases u <;> simp only [map, reduceCtorEq, app.injEq] at h
      obtain ⟨rfl, h, h'⟩ := h
      obtain ⟨x, rfl, rfl⟩ := ih _ (eq_of_heq h)
      obtain ⟨y, rfl, rfl⟩ := ih' _ (eq_of_heq h')
      exact ⟨.app x y, rfl, rfl⟩

/-- A term is determined by two images whose maps of constants are jointly
injective. -/
theorem map_ext₂ {f : G.Vertex → H.Vertex} {g : G.Vertex → K.Vertex}
    (inj : ∀ v w, f v = f w → g v = g w → v = w) (t : Tm G Γ A) :
    ∀ u : Tm G Γ A, (t.map f : Tm H Γ A) = u.map f → (t.map g : Tm K Γ A) = u.map g → t = u := by
  induction t with
  | var x => intro u h _; cases u <;> simp_all [map]
  | vertex v =>
      intro u h h'
      cases u <;> simp only [map, reduceCtorEq, vertex.injEq] at h h'
      rw [inj _ _ h h']
  | pair a b ih ih' =>
      intro u h h'
      cases u <;> simp only [map, reduceCtorEq, pair.injEq] at h h'
      rw [ih _ h.1 h'.1, ih' _ h.2 h'.2]
  | fst a ih =>
      intro u h h'
      cases u <;> simp only [map, reduceCtorEq, fst.injEq] at h h'
      obtain ⟨rfl, h⟩ := h
      rw [ih _ (eq_of_heq h) (eq_of_heq h'.2)]
  | snd a ih =>
      intro u h h'
      cases u <;> simp only [map, reduceCtorEq, snd.injEq] at h h'
      obtain ⟨rfl, h⟩ := h
      rw [ih _ (eq_of_heq h) (eq_of_heq h'.2)]
  | lam b ih =>
      intro u h h'
      cases u <;> simp only [map, reduceCtorEq, lam.injEq] at h h'
      rw [ih _ h h']
  | app k a ih ih' =>
      intro u h h'
      cases u <;> simp only [map, reduceCtorEq, app.injEq] at h h'
      obtain ⟨rfl, h, h₁⟩ := h
      rw [ih _ (eq_of_heq h) (eq_of_heq h'.2.1), ih' _ (eq_of_heq h₁) (eq_of_heq h'.2.2)]

end Tm

end ComputationalPaths.TypedPath
