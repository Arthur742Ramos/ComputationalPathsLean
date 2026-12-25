/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.TypedPath.NormalForm
import ComputationalPaths.Path.TypeTheory.TypedPath.Presented

/-!
# Reading an open path term

`PathTm.read R p` turns a path term `p : a ⟶ b`, in any context and at any type,
into a point term whose constants are arrows of the presented groupoid.  An edge
becomes a constant, a computation becomes an identity, composition is taken
constant by constant, and the result is normalised.

* `read_dom`, `read_cod`: replacing each arrow in `p.read R` by its source or its
  target gives the normal form of `a` or of `b`.
* `read_sound`: provably equal path terms have the same reading.

`Open.lean` shows that the reading loses nothing.
-/

namespace ComputationalPaths.TypedPath

universe u

variable {G H : Graph.{u}} {Γ Δ Θ : Ctx} {A B : Ty}

/-! ## Conversion and substitution -/

theorem PathTm.IsComp.subst {a b : Tm G Γ A} {p : PathTm a b} (h : p.IsComp) :
    ∀ {Δ : Ctx} (σ : Sub G Γ Δ), (p.subst σ).IsComp := by
  induction p with
  | edge e => exact h.elim
  | symm p ih => exact fun σ => ih h σ
  | fst p ih => exact fun σ => ih h σ
  | snd p ih => exact fun σ => ih h σ
  | lam p ih => exact fun σ => ih h _
  | trans p q ih ih' => exact fun σ => ⟨ih h.1 σ, ih' h.2 σ⟩
  | pair p q ih ih' => exact fun σ => ⟨ih h.1 σ, ih' h.2 σ⟩
  | app p q ih ih' => exact fun σ => ⟨ih h.1 σ, ih' h.2 σ⟩
  | _ => exact fun _ => trivial

theorem PathTm.IsComp.ren {a b : Tm G Γ A} {p : PathTm a b} (h : p.IsComp) :
    ∀ {Δ : Ctx} (ρ : Ren Γ Δ), (p.ren ρ).IsComp := by
  induction p with
  | edge e => exact h.elim
  | symm p ih => exact fun σ => ih h σ
  | fst p ih => exact fun σ => ih h σ
  | snd p ih => exact fun σ => ih h σ
  | lam p ih => exact fun σ => ih h _
  | trans p q ih ih' => exact fun σ => ⟨ih h.1 σ, ih' h.2 σ⟩
  | pair p q ih ih' => exact fun σ => ⟨ih h.1 σ, ih' h.2 σ⟩
  | app p q ih ih' => exact fun σ => ⟨ih h.1 σ, ih' h.2 σ⟩
  | _ => exact fun _ => trivial

namespace Conv

theorem refl (a : Tm G Γ A) : Conv a a := ⟨.refl a⟩

theorem symm {a b : Tm G Γ A} : Conv a b → Conv b a := fun ⟨h⟩ => ⟨h.symm⟩

theorem trans {a b c : Tm G Γ A} : Conv a b → Conv b c → Conv a c := fun ⟨h⟩ ⟨h'⟩ => ⟨h.trans h'⟩

theorem pair {a a' : Tm G Γ A} {b b' : Tm G Γ B} :
    Conv a a' → Conv b b' → Conv (Tm.pair a b) (.pair a' b') :=
  fun ⟨h⟩ ⟨h'⟩ => ⟨⟨h.1.pair h'.1, h.2, h'.2⟩⟩

theorem fst {a b : Tm G Γ (.prod A B)} : Conv a b → Conv a.fst b.fst := fun ⟨h⟩ => ⟨h.fst⟩

theorem snd {a b : Tm G Γ (.prod A B)} : Conv a b → Conv a.snd b.snd := fun ⟨h⟩ => ⟨h.snd⟩

theorem lam {a b : Tm G (A :: Γ) B} : Conv a b → Conv (Tm.lam a) (.lam b) :=
  fun ⟨h⟩ => ⟨⟨h.1.lam, h.2⟩⟩

theorem app {f g : Tm G Γ (.arr A B)} {a b : Tm G Γ A} :
    Conv f g → Conv a b → Conv (Tm.app f a) (.app g b) := fun ⟨h⟩ ⟨h'⟩ => ⟨h.app h'⟩

theorem subst {a b : Tm G Γ A} (σ : Sub G Γ Δ) : Conv a b → Conv (a.subst σ) (b.subst σ) :=
  fun ⟨h⟩ => ⟨⟨h.1.subst σ, h.2.subst σ⟩⟩

theorem ren {a b : Tm G Γ A} (ρ : Ren Γ Δ) : Conv a b → Conv (a.ren ρ) (b.ren ρ) :=
  fun ⟨h⟩ => ⟨⟨h.1.ren ρ, h.2.ren ρ⟩⟩

theorem env (t : Tm G Γ A) : ∀ {Δ : Ctx} {σ τ : Sub G Γ Δ}, (∀ A x, Conv (σ A x) (τ A x)) →
    Conv (t.subst σ) (t.subst τ) := by
  induction t with
  | var x => exact fun h => h _ x
  | vertex v => exact fun _ => .refl _
  | pair a b ih ih' => exact fun h => (ih h).pair (ih' h)
  | fst a ih => exact fun h => (ih h).fst
  | snd a ih => exact fun h => (ih h).snd
  | app f a ih ih' => exact fun h => (ih h).app (ih' h)
  | lam b ih =>
      refine fun h => (ih fun C x => ?_).lam
      cases x with
      | zero => exact .refl _
      | succ x => exact (h _ x).ren wk

end Conv

namespace Tm

@[simp] theorem nf_pair (a : Tm G Γ A) (b : Tm G Γ B) : (Tm.pair a.nf b.nf).nf = (Tm.pair a b).nf :=
  (a.conv_nf.pair b.conv_nf).nf_eq.symm

@[simp] theorem nf_fst (a : Tm G Γ (.prod A B)) : a.nf.fst.nf = a.fst.nf := a.conv_nf.fst.nf_eq.symm

@[simp] theorem nf_snd (a : Tm G Γ (.prod A B)) : a.nf.snd.nf = a.snd.nf := a.conv_nf.snd.nf_eq.symm

@[simp] theorem nf_lam (b : Tm G (A :: Γ) B) : (Tm.lam b.nf).nf = (Tm.lam b).nf :=
  b.conv_nf.lam.nf_eq.symm

@[simp] theorem nf_app (f : Tm G Γ (.arr A B)) (a : Tm G Γ A) :
    (Tm.app f.nf a.nf).nf = (Tm.app f a).nf := (f.conv_nf.app a.conv_nf).nf_eq.symm

theorem nf_subst (t : Tm G Γ A) (σ : Sub G Γ Δ) : (t.nf.subst σ).nf = (t.subst σ).nf :=
  (t.conv_nf.subst σ).nf_eq.symm

theorem nf_ren (t : Tm G Γ A) (ρ : Ren Γ Δ) : (t.nf.ren ρ).nf = (t.ren ρ).nf :=
  (t.conv_nf.ren ρ).nf_eq.symm

theorem nf_env (t : Tm G Γ A) {σ τ : Sub G Γ Δ} (h : ∀ A x, (σ A x).nf = (τ A x).nf) :
    (t.subst σ).nf = (t.subst τ).nf :=
  (Conv.env t fun A x => conv_iff_nf.2 (h A x)).nf_eq

end Tm

/-! ## Terms whose constants are arrows -/

namespace Relations.Arrow

variable {R : Relations G}

variable (R) in
/-- The identity arrow at a vertex. -/
def one (v : G.Vertex) : R.Arrow := R.gpd.one v

/-- The inverse arrow. -/
def inv (x : R.Arrow) : R.Arrow := R.gpd.inv x

/-- The composite of two arrows. -/
def mul (x y : R.Arrow) (h : x.cod = y.dom) : R.Arrow := R.gpd.mul x y h

theorem one_mul (x : R.Arrow) : mul (one R x.dom) x rfl = x := R.gpd.one_mul _ _ _

theorem mul_one (x : R.Arrow) : mul x (one R x.cod) rfl = x := R.gpd.mul_one _ _ _

theorem mul_inv (x : R.Arrow) : mul x x.inv rfl = one R x.dom := R.gpd.mul_inv _ _

theorem inv_mul (x : R.Arrow) : mul x.inv x rfl = one R x.cod := R.gpd.inv_mul _ _

theorem mul_assoc (x y z : R.Arrow) (h : x.cod = y.dom) (k : y.cod = z.dom) :
    mul (mul x y h) z k = mul x (mul y z k) h := R.gpd.assoc _ _ _ _ _ _ _

theorem inv_one (v : G.Vertex) : inv (one R v) = one R v :=
  (Gpd.eq_inv_of_mul R.gpd (x := v) rfl (R.gpd.one_mul _ _ _)).symm

end Relations.Arrow

/-- Point terms with arrows of the presented groupoid as constants. -/
abbrev ArrowTm (R : Relations G) (Γ : Ctx) (A : Ty) := Tm (consts R.Arrow) Γ A

/-- Composable pairs of arrows. -/
abbrev ArrowPair (R : Relations G) :=
  Agree (Relations.Arrow.cod (R := R)) (Relations.Arrow.dom (R := R))

namespace ArrowTm

variable {R : Relations G}

/-- Replace each arrow by its source. -/
abbrev dom (t : ArrowTm R Γ A) : Tm G Γ A := t.map (H := G) Relations.Arrow.dom

/-- Replace each arrow by its target. -/
abbrev cod (t : ArrowTm R Γ A) : Tm G Γ A := t.map (H := G) Relations.Arrow.cod

/-- Replace each arrow by its inverse. -/
abbrev inv (t : ArrowTm R Γ A) : ArrowTm R Γ A := t.map (H := consts R.Arrow) Relations.Arrow.inv

variable (R) in
/-- Replace each vertex by its identity arrow. -/
abbrev one (a : Tm G Γ A) : ArrowTm R Γ A := a.map (H := consts R.Arrow) (Relations.Arrow.one R)

open Classical in
/-- Compose two terms constant by constant.  This is meaningful if the targets of
the first are the sources of the second, and otherwise returns the first. -/
noncomputable def mul (t u : ArrowTm R Γ A) : ArrowTm R Γ A :=
  if h : ∃ z : Tm (consts (ArrowPair R)) Γ A,
      z.map (H := consts R.Arrow) Agree.fst = t ∧ z.map (H := consts R.Arrow) Agree.snd = u then
    h.choose.map (H := consts R.Arrow) fun x : ArrowPair R => x.fst.mul x.snd x.2
  else t

/-- Composition is computed on a common term of constants. -/
theorem mul_map {C : Type u} (z : Tm (consts C) Γ A) (f g : C → R.Arrow)
    (h : ∀ c, (f c).cod = (g c).dom) :
    mul (z.map (H := consts R.Arrow) f) (z.map (H := consts R.Arrow) g) =
      z.map (H := consts R.Arrow) fun c : C => (f c).mul (g c) (h c) := by
  let z' := z.map (H := consts (ArrowPair R))
    fun c : C => ⟨(f c, g c), h c⟩
  have e : z'.map (H := consts R.Arrow) Agree.fst = z.map (H := consts R.Arrow) f :=
    Tm.map_map _ _ _
  have e' : z'.map (H := consts R.Arrow) Agree.snd = z.map (H := consts R.Arrow) g :=
    Tm.map_map _ _ _
  have ex : ∃ z : Tm (consts (ArrowPair R)) Γ A,
      z.map (H := consts R.Arrow) Agree.fst = z'.map (H := consts R.Arrow) Agree.fst ∧
        z.map (H := consts R.Arrow) Agree.snd = z'.map (H := consts R.Arrow) Agree.snd :=
    ⟨z', rfl, rfl⟩
  rw [← e, ← e', mul, dif_pos ex]
  have : ex.choose = z' := by
    refine Tm.map_ext₂ (H := consts R.Arrow) (K := consts R.Arrow) ?_ _ _
      ex.choose_spec.1 ex.choose_spec.2
    rintro ⟨⟨a, b⟩, _⟩ ⟨⟨a', b'⟩, _⟩ h h'
    exact Subtype.ext (Prod.ext h h')
  rw [this]
  exact Tm.map_map _ _ _

/-- Two composable terms come from one term over composable pairs. -/
theorem exists_pairs {t u : ArrowTm R Γ A} (h : t.cod = u.dom) :
    ∃ z : Tm (consts (ArrowPair R)) Γ A,
      z.map (H := consts R.Arrow) Agree.fst = t ∧ z.map (H := consts R.Arrow) Agree.snd = u :=
  Tm.zip (G := consts R.Arrow) (H := consts R.Arrow) (K := G) _ _ t u h

end ArrowTm

/-! ## The reading -/

variable (R : Relations G)

open ArrowTm

/-- The arrow term that a path term denotes. -/
noncomputable def PathTm.read : {Γ : Ctx} → {A : Ty} → {a b : Tm G Γ A} → PathTm a b → ArrowTm R Γ A
  | _, _, _, _, .edge e => .vertex ⟨_, _, .mk (.edge e)⟩
  | _, _, _, _, .refl a => (one R a).nf
  | _, _, _, _, .fstBeta a b => (one R (Tm.pair a b).fst).nf
  | _, _, _, _, .sndBeta a b => (one R (Tm.pair a b).snd).nf
  | _, _, _, _, .pairEta a => (one R a).nf
  | _, _, _, _, .beta b a _ => (one R (.app (.lam b) a)).nf
  | _, _, _, _, .eta f _ => (one R f).nf
  | _, _, _, _, .symm p => (p.read).inv
  | _, _, _, _, .trans p q => mul p.read q.read
  | _, _, _, _, .pair p q => (Tm.pair p.read q.read).nf
  | _, _, _, _, .fst p => p.read.fst.nf
  | _, _, _, _, .snd p => p.read.snd.nf
  | _, _, _, _, .lam p => (Tm.lam p.read).nf
  | _, _, _, _, .app p q => (Tm.app p.read q.read).nf

variable {R}

theorem Conv.one {a b : Tm G Γ A} (h : Conv a b) : (one R a).nf = (one R b).nf :=
  (h.map (H := consts R.Arrow) _).nf_eq

theorem dom_one (a : Tm G Γ A) : dom (one R a).nf = a.nf := by
  refine (Tm.nf_map _ _).symm.trans (congrArg Tm.nf ?_)
  exact (Tm.map_map _ _ _).trans a.map_id

theorem cod_one (a : Tm G Γ A) : cod (one R a).nf = a.nf := by
  refine (Tm.nf_map _ _).symm.trans (congrArg Tm.nf ?_)
  exact (Tm.map_map _ _ _).trans a.map_id

/-- The ends of a reading, and that it is a normal form. -/
theorem PathTm.read_spec {a b : Tm G Γ A} (p : PathTm a b) :
    (p.read R).dom = a.nf ∧ (p.read R).cod = b.nf ∧ (p.read R).nf = p.read R := by
  induction p with
  | edge e => exact ⟨rfl, rfl, rfl⟩
  | refl a => exact ⟨dom_one _, cod_one _, Tm.nf_nf _⟩
  | fstBeta a b => exact ⟨dom_one _, (cod_one _).trans (Conv.nf_eq ⟨.fstBeta a b⟩), Tm.nf_nf _⟩
  | sndBeta a b => exact ⟨dom_one _, (cod_one _).trans (Conv.nf_eq ⟨.sndBeta a b⟩), Tm.nf_nf _⟩
  | pairEta a => exact ⟨dom_one _, (cod_one _).trans (Conv.nf_eq ⟨.pairEta a⟩), Tm.nf_nf _⟩
  | beta b a h =>
      exact ⟨dom_one _, (cod_one _).trans (Conv.nf_eq ⟨⟨.beta b a h, trivial⟩⟩), Tm.nf_nf _⟩
  | eta f h =>
      exact ⟨dom_one _, (cod_one _).trans (Conv.nf_eq ⟨⟨.eta f h, trivial⟩⟩), Tm.nf_nf _⟩
  | symm p ih =>
      refine ⟨(Tm.map_map _ _ _).trans ih.2.1, (Tm.map_map _ _ _).trans ih.1, ?_⟩
      exact (Tm.nf_map _ _).trans (congrArg _ ih.2.2)
  | trans p q ih ih' =>
      obtain ⟨z, h, h'⟩ := exists_pairs (ih.2.1.trans ih'.1.symm)
      have e : z.nf = z := by
        refine Tm.map_ext₂ (H := consts R.Arrow) (K := consts R.Arrow)
          (f := Agree.fst) (g := Agree.snd) ?_ _ _ ?_ ?_
        · rintro ⟨⟨a, b⟩, _⟩ ⟨⟨a', b'⟩, _⟩ h h'
          exact Subtype.ext (Prod.ext h h')
        · rw [← Tm.nf_map, h, ih.2.2]
        · rw [← Tm.nf_map, h', ih'.2.2]
      simp only [read]
      rw [← h] at ih ⊢
      rw [← h'] at ih' ⊢
      rw [mul_map z _ _ fun c => c.2]
      refine ⟨(Tm.map_map _ _ _).trans ((Tm.map_map _ _ _).symm.trans ih.1),
        (Tm.map_map _ _ _).trans ((Tm.map_map _ _ _).symm.trans ih'.2.1), ?_⟩
      exact (Tm.nf_map _ _).trans (congrArg _ e)
  | pair p q ih ih' =>
      refine ⟨?_, ?_, Tm.nf_nf _⟩ <;> refine (Tm.nf_map _ _).symm.trans ?_
      · exact (congrArg Tm.nf (congr (congrArg Tm.pair ih.1) ih'.1)).trans (Tm.nf_pair _ _)
      · exact (congrArg Tm.nf (congr (congrArg Tm.pair ih.2.1) ih'.2.1)).trans (Tm.nf_pair _ _)
  | fst p ih =>
      refine ⟨?_, ?_, Tm.nf_nf _⟩ <;> refine (Tm.nf_map _ _).symm.trans ?_
      · exact (congrArg (fun t => (Tm.fst t).nf) ih.1).trans (Tm.nf_fst _)
      · exact (congrArg (fun t => (Tm.fst t).nf) ih.2.1).trans (Tm.nf_fst _)
  | snd p ih =>
      refine ⟨?_, ?_, Tm.nf_nf _⟩ <;> refine (Tm.nf_map _ _).symm.trans ?_
      · exact (congrArg (fun t => (Tm.snd t).nf) ih.1).trans (Tm.nf_snd _)
      · exact (congrArg (fun t => (Tm.snd t).nf) ih.2.1).trans (Tm.nf_snd _)
  | lam p ih =>
      refine ⟨?_, ?_, Tm.nf_nf _⟩ <;> refine (Tm.nf_map _ _).symm.trans ?_
      · exact (congrArg (fun t => (Tm.lam t).nf) ih.1).trans (Tm.nf_lam _)
      · exact (congrArg (fun t => (Tm.lam t).nf) ih.2.1).trans (Tm.nf_lam _)
  | app p q ih ih' =>
      refine ⟨?_, ?_, Tm.nf_nf _⟩ <;> refine (Tm.nf_map _ _).symm.trans ?_
      · exact (congrArg Tm.nf (congr (congrArg Tm.app ih.1) ih'.1)).trans (Tm.nf_app _ _)
      · exact (congrArg Tm.nf (congr (congrArg Tm.app ih.2.1) ih'.2.1)).trans (Tm.nf_app _ _)

section Reading

variable {a b c : Tm G Γ A}

/-- The sources of a reading form the normal form of the source. -/
theorem PathTm.read_dom (p : PathTm a b) : (p.read R).dom = a.nf := p.read_spec.1

/-- The targets of a reading form the normal form of the target. -/
theorem PathTm.read_cod (p : PathTm a b) : (p.read R).cod = b.nf := p.read_spec.2.1

/-- A reading is a normal form. -/
@[simp] theorem PathTm.read_nf (p : PathTm a b) : (p.read R).nf = p.read R := p.read_spec.2.2

theorem PathTm.read_pairs (p : PathTm a b) (q : PathTm b c) :
    ∃ z : Tm (consts (ArrowPair R)) Γ A,
      z.map (H := consts R.Arrow) Agree.fst = p.read R ∧
        z.map (H := consts R.Arrow) Agree.snd = q.read R :=
  exists_pairs (p.read_cod.trans q.read_dom.symm)

/-- The reading of a base path is the arrow it presents. -/
theorem read_embed {v w : G.Vertex} (p : BasePath G v w) :
    (embed (Γ := Γ) p).read R = .vertex ⟨v, w, .mk p⟩ := by
  induction p with
  | edge e => rfl
  | refl v => rfl
  | symm p ih => exact congrArg ArrowTm.inv ih
  | @trans v w x p q ih ih' =>
      refine (congr (congrArg mul ih) ih').trans ?_
      exact mul_map (R := R) (C := PUnit) (.vertex ⟨⟩) (fun _ => ⟨v, w, .mk p⟩)
        (fun _ => ⟨w, x, .mk q⟩) fun _ => rfl

/-! ### Groupoid laws -/

theorem one_nf_eq_dom (p : PathTm a b) :
    (one R a).nf = (p.read R).map (H := consts R.Arrow) fun x :
    R.Arrow => Relations.Arrow.one R x.dom := by
  refine (Tm.nf_map (H := consts R.Arrow) _ a).trans ?_
  rw [← p.read_dom (R := R)]
  exact Tm.map_map _ _ _

theorem one_nf_eq_cod (p : PathTm a b) :
    (one R b).nf = (p.read R).map (H := consts R.Arrow) fun x :
    R.Arrow => Relations.Arrow.one R x.cod := by
  refine (Tm.nf_map (H := consts R.Arrow) _ b).trans ?_
  rw [← p.read_cod (R := R)]
  exact Tm.map_map _ _ _

theorem one_mul_read (p : PathTm a b) : mul (one R a).nf (p.read R) = p.read R := by
  have e := mul_map (p.read R) (fun x : R.Arrow => Relations.Arrow.one R x.dom) id fun _ => rfl
  rw [Tm.map_id] at e
  rw [one_nf_eq_dom p, e]
  refine Eq.trans (Tm.map_congr (G := consts R.Arrow) (H := consts R.Arrow) (g := id) ?_ _)
    (Tm.map_id _)
  exact fun x : R.Arrow => x.one_mul

theorem mul_one_read (p : PathTm a b) : mul (p.read R) (one R b).nf = p.read R := by
  have e := mul_map (p.read R) id (fun x : R.Arrow => Relations.Arrow.one R x.cod) fun _ => rfl
  rw [Tm.map_id] at e
  rw [one_nf_eq_cod p, e]
  refine Eq.trans (Tm.map_congr (G := consts R.Arrow) (H := consts R.Arrow) (g := id) ?_ _)
    (Tm.map_id _)
  exact fun x : R.Arrow => x.mul_one

theorem mul_inv_read (p : PathTm a b) : mul (p.read R) (p.read R).inv = (one R a).nf := by
  have e := mul_map (p.read R) id Relations.Arrow.inv fun _ => rfl
  rw [Tm.map_id] at e
  rw [one_nf_eq_dom p, e]
  exact Tm.map_congr (G := consts R.Arrow) (H := consts R.Arrow)
    (fun x : R.Arrow => x.mul_inv) _

theorem inv_mul_read (p : PathTm a b) : mul (p.read R).inv (p.read R) = (one R b).nf := by
  have e := mul_map (p.read R) Relations.Arrow.inv id fun _ => rfl
  rw [Tm.map_id] at e
  rw [one_nf_eq_cod p, e]
  exact Tm.map_congr (G := consts R.Arrow) (H := consts R.Arrow)
    (fun x : R.Arrow => x.inv_mul) _

theorem mul_assoc_read {d : Tm G Γ A} (p : PathTm a b) (q : PathTm b c) (r : PathTm c d) :
    mul (mul (p.read R) (q.read R)) (r.read R) = mul (p.read R) (mul (q.read R) (r.read R)) := by
  obtain ⟨z, h, h'⟩ := p.read_pairs (R := R) q
  have k : z.map (H := G) (fun x : ArrowPair R => x.snd.cod) = (r.read R).dom := by
    rw [r.read_dom, ← q.read_cod (R := R), ← h']
    exact (Tm.map_map (G := consts (ArrowPair R)) (H := consts R.Arrow) (K := G) _ _ z).symm
  obtain ⟨w, rfl, hr⟩ := Tm.zip _ _ z (r.read R) k
  rw [← h, ← h', ← hr]
  rw [Tm.map_map, Tm.map_map]
  let D := Agree (fun x : ArrowPair R => x.snd.cod) (Relations.Arrow.dom (R := R))
  let x₁ : D → R.Arrow := fun x => x.fst.fst
  let x₂ : D → R.Arrow := fun x => x.fst.snd
  let x₃ : D → R.Arrow := fun x => x.snd
  have h₁ : ∀ x, (x₁ x).cod = (x₂ x).dom := fun x => x.fst.2
  have h₂ : ∀ x, (x₂ x).cod = (x₃ x).dom := fun x => x.2
  refine (congrArg (mul · _) (mul_map w x₁ x₂ h₁)).trans ?_
  refine (mul_map w (fun x => (x₁ x).mul (x₂ x) (h₁ x)) x₃ h₂).trans ?_
  refine Eq.trans ?_ (congrArg (mul _) (mul_map w x₂ x₃ h₂)).symm
  refine Eq.trans ?_ (mul_map w x₁ (fun x => (x₂ x).mul (x₃ x) (h₂ x)) h₁).symm
  exact Tm.map_congr (G := consts D) (H := consts R.Arrow)
    (fun x => Relations.Arrow.mul_assoc _ _ _ (h₁ x) (h₂ x)) w

/-- A computation reads as an identity. -/
theorem PathTm.read_comp (p : PathTm a b) : p.IsComp → p.read R = (one R a).nf := by
  induction p with
  | edge e => exact False.elim
  | refl a => exact fun _ => rfl
  | fstBeta a b => exact fun _ => rfl
  | sndBeta a b => exact fun _ => rfl
  | pairEta a => exact fun _ => rfl
  | beta b a h => exact fun _ => rfl
  | eta f h => exact fun _ => rfl
  | symm p ih =>
      intro h
      have e := ih h
      rw [(Conv.one ⟨⟨p, h⟩⟩ : (one R _).nf = _)] at e
      refine (congrArg ArrowTm.inv e).trans ?_
      refine (Tm.nf_map _ _).symm.trans (congrArg Tm.nf ((Tm.map_map _ _ _).trans ?_))
      refine Tm.map_congr (fun v => ?_) _
      exact Relations.Arrow.inv_one v
  | trans p q ih ih' =>
      intro h
      refine (congrArg (mul · _) (ih h.1)).trans ?_
      rw [(Conv.one ⟨⟨p, h.1⟩⟩ : (one R _).nf = _), one_mul_read]
      exact ih' h.2
  | pair p q ih ih' =>
      intro h; simp only [read, ih h.1, ih' h.2]; exact Tm.nf_pair _ _
  | fst p ih => intro h; simp only [read, ih h]; exact Tm.nf_fst _
  | snd p ih => intro h; simp only [read, ih h]; exact Tm.nf_snd _
  | lam p ih => intro h; simp only [read, ih h]; exact Tm.nf_lam _
  | app p q ih ih' =>
      intro h; simp only [read, ih h.1, ih' h.2]; exact Tm.nf_app _ _

/-- Computations at the ends do not change the reading. -/
theorem PathTm.read_conj {a' b' : Tm G Γ A} (h : Comp a a') (p : PathTm a' b') (h' : Comp b' b) :
    (PathTm.conj h.1 p h'.1).read R = p.read R := by
  simp only [read]
  rw [h.1.read_comp h.2, h'.1.read_comp h'.2, mul_one_read]
  rw [(Conv.one ⟨h⟩ : (one R _).nf = _), one_mul_read]

end Reading

/-! ### Substitution -/

theorem read_heq {a b a' b' : Tm G Γ A} (ha : a = a') (hb : b = b') {p : PathTm a b}
    {q : PathTm a' b'} (h : HEq p q) : p.read R = q.read R := by
  subst ha hb; cases h; rfl

/-- The reading of a substituted path term. -/
theorem PathTm.read_subst {a b : Tm G Γ A} (p : PathTm a b) : ∀ {Δ : Ctx} (σ : Sub G Γ Δ),
    (p.subst σ).read R = ((p.read R).subst fun A x => one R (σ A x)).nf := by
  have pt : ∀ {Γ : Ctx} {A : Ty} (t : Tm G Γ A) {Δ : Ctx} (σ : Sub G Γ Δ),
      (one R (t.subst σ)).nf = ((one R t).nf.subst fun A x => one R (σ A x)).nf := by
    intro Γ A t Δ σ
    rw [Tm.nf_subst]; exact congrArg Tm.nf (t.map_subst _ σ)
  induction p with
  | edge e => exact fun _ => rfl
  | refl a => exact pt a
  | fstBeta a b => exact pt (Tm.pair a b).fst
  | sndBeta a b => exact pt (Tm.pair a b).snd
  | pairEta a => exact pt a
  | beta b a h => exact pt (.app (.lam b) a)
  | eta f h => exact pt f
  | symm p ih =>
      intro Δ σ
      refine (congrArg ArrowTm.inv (ih σ)).trans ((Tm.nf_map _ _).symm.trans (congrArg Tm.nf ?_))
      refine (Tm.map_subst _ _ _).trans (congrArg _ (funext fun A => funext fun x => ?_))
      refine (Tm.map_map _ _ _).trans (Tm.map_congr (fun v => ?_) _)
      exact Relations.Arrow.inv_one v
  | trans p q ih ih' =>
      intro Δ σ
      obtain ⟨z, h, h'⟩ := p.read_pairs (R := R) q
      simp only [read, subst]
      rw [ih, ih', ← h, ← h', mul_map z _ _ fun x => x.2]
      let τ : Sub (consts (ArrowPair R)) _ Δ :=
        fun A x => (σ A x).map (H := consts (ArrowPair R)) fun v =>
          ⟨(Relations.Arrow.one R v, Relations.Arrow.one R v), rfl⟩
      have e : ∀ f : ArrowPair R → R.Arrow,
          (∀ v, f ⟨(Relations.Arrow.one R v, Relations.Arrow.one R v), rfl⟩ =
            Relations.Arrow.one R v) →
          ((z.map (H := consts R.Arrow) f).subst fun A x => one R (σ A x)).nf =
            (z.subst τ).nf.map (H := consts R.Arrow) f := by
        intro f hf
        rw [← Tm.nf_map, Tm.map_subst]
        refine congrArg (fun s => (Tm.subst _ s).nf) (funext fun A => funext fun x => ?_)
        exact ((Tm.map_map _ _ _).trans (Tm.map_congr hf _)).symm
      rw [e _ fun _ => rfl, e _ fun _ => rfl, e _ fun v => (Relations.Arrow.one R v).one_mul]
      exact mul_map _ _ _ fun x => x.2
  | pair p q ih ih' =>
      intro Δ σ
      simp only [read, subst]
      rw [ih, ih', Tm.nf_pair, Tm.nf_subst]; rfl
  | fst p ih => intro Δ σ; simp only [read, subst]; rw [ih, Tm.nf_fst, Tm.nf_subst]; rfl
  | snd p ih => intro Δ σ; simp only [read, subst]; rw [ih, Tm.nf_snd, Tm.nf_subst]; rfl
  | app p q ih ih' =>
      intro Δ σ
      simp only [read, subst]
      rw [ih, ih', Tm.nf_app, Tm.nf_subst]; rfl
  | lam p ih =>
      intro Δ σ
      simp only [read, subst]
      rw [ih, Tm.nf_lam, Tm.nf_subst]
      exact congrArg (fun s => (Tm.lam (Tm.subst _ s)).nf) (Sub.map_lift _ σ)

/-- The reading of a renamed path term. -/
theorem PathTm.read_ren {a b : Tm G Γ A} (p : PathTm a b) (ρ : Ren Γ Δ) :
    (p.ren ρ).read R = ((p.read R).ren ρ).nf := by
  have h : HEq (p.ren ρ) (p.subst fun A x => .var (ρ A x)) := by
    have e := (p.ren ρ).subst_var
    exact e.symm.trans (p.subst_ren ρ _)
  have e : ∀ {H : Graph.{u}} (t : Tm H Γ A), t.ren ρ = t.subst fun A x => .var (ρ A x) :=
    fun t => (Tm.subst_var _).symm.trans (t.subst_ren ρ _)
  rw [read_heq (e a) (e b) h, read_subst, e]
  rfl

/-- The reading of the action of a point term on paths. -/
theorem Tm.read_act (t : Tm G Γ A) : ∀ {Δ : Ctx} {σ τ : Sub G Γ Δ} (q : SubPath σ τ),
    (t.act q).read R = ((one R t).subst fun A x => (q A x).read R).nf := by
  induction t with
  | var x => exact fun q => (q _ x).read_nf.symm
  | vertex v => exact fun _ => rfl
  | pair a b ih ih' =>
      intro Δ σ τ q; simp only [act, PathTm.read]; rw [ih, ih', nf_pair]; rfl
  | fst a ih => intro Δ σ τ q; simp only [act, PathTm.read]; rw [ih, nf_fst]; rfl
  | snd a ih => intro Δ σ τ q; simp only [act, PathTm.read]; rw [ih, nf_snd]; rfl
  | app f a ih ih' =>
      intro Δ σ τ q; simp only [act, PathTm.read]; rw [ih, ih', nf_app]; rfl
  | lam b ih =>
      intro Δ σ τ q
      simp only [act, PathTm.read]
      rw [ih, nf_lam]
      refine Conv.nf_eq (Conv.lam (Conv.env _ fun C x => ?_))
      cases x with
      | zero => exact (conv_nf _).symm
      | succ x =>
          exact conv_iff_nf.2 (((q _ x).ren wk).read_nf.trans ((q _ x).read_ren wk))

/-! ## Soundness -/

/-- Composition goes through any former that acts constant by constant. -/
theorem read_former₂ {C : Ctx} {D E : Ty} {F : {K : Graph.{u}} → Tm K Γ A → Tm K C D → Tm K Δ E}
    (hF : ∀ {K K' : Graph.{u}} (f : K.Vertex → K'.Vertex) t u,
      ((F t u).map f : Tm K' Δ E) = F (t.map f) (u.map f))
    {a b c : Tm G Γ A} {a' b' c' : Tm G C D} (p : PathTm a b) (q : PathTm b c)
    (p' : PathTm a' b') (q' : PathTm b' c') :
    (F (mul (p.read R) (q.read R)) (mul (p'.read R) (q'.read R))).nf =
      mul (F (p.read R) (p'.read R)).nf (F (q.read R) (q'.read R)).nf := by
  obtain ⟨z, h, h'⟩ := p.read_pairs (R := R) q
  obtain ⟨w, k, k'⟩ := p'.read_pairs (R := R) q'
  rw [← h, ← h', ← k, ← k', mul_map z _ _ fun x => x.2, mul_map w _ _ fun x => x.2,
    ← hF, ← hF, ← hF, Tm.nf_map, Tm.nf_map, Tm.nf_map, mul_map _ _ _ fun x => x.2]

theorem read_sound_law {a b : Tm G Γ A} {p q : PathTm a b} (h : PathEq p q) :
    p.read R = q.read R := by
  induction h with
  | rfl p => rfl
  | sym _ ih => exact ih.symm
  | tr _ _ ih ih' => exact ih.trans ih'
  | symm_congr _ ih => simp only [PathTm.read, ih]
  | trans_congr _ _ ih ih' => simp only [PathTm.read, ih, ih']
  | pair_congr _ _ ih ih' => simp only [PathTm.read, ih, ih']
  | fst_congr _ ih => simp only [PathTm.read, ih]
  | snd_congr _ ih => simp only [PathTm.read, ih]
  | lam_congr _ ih => simp only [PathTm.read, ih]
  | app_congr _ _ ih ih' => simp only [PathTm.read, ih, ih']
  | assoc p q r => exact mul_assoc_read p q r
  | refl_trans p => exact one_mul_read p
  | trans_refl p => exact mul_one_read p
  | trans_symm p => exact mul_inv_read p
  | symm_trans p => exact inv_mul_read p
  | pair_trans p p' q q' => exact read_former₂ (F := Tm.pair) (fun _ _ _ => rfl) p p' q q'
  | fst_trans p p' => exact read_former₂ (F := fun t _ => Tm.fst t) (fun _ _ _ => rfl) p p' p p'
  | snd_trans p p' => exact read_former₂ (F := fun t _ => Tm.snd t) (fun _ _ _ => rfl) p p' p p'
  | lam_trans p p' => exact read_former₂ (F := fun t _ => Tm.lam t) (fun _ _ _ => rfl) p p' p p'
  | app_trans p p' q q' => exact read_former₂ (F := Tm.app) (fun _ _ _ => rfl) p p' q q'
  | pair_triangle a b =>
      exact PathTm.read_comp
        (.trans (.pairEta (.pair a b)) (.pair (.fstBeta a b) (.sndBeta a b)))
        ⟨trivial, trivial, trivial⟩
  | lam_triangle b => exact PathTm.read_comp _ ⟨trivial, trivial⟩
  | fst_beta p q =>
      refine Eq.trans ?_ (PathTm.read_conj (.fstBeta _ _) p (Comp.fstBeta _ _).symm).symm
      simp only [PathTm.read, Tm.nf_fst]
      exact (Conv.nf_eq ⟨.fstBeta _ _⟩).trans p.read_nf
  | snd_beta p q =>
      refine Eq.trans ?_ (PathTm.read_conj (.sndBeta _ _) q (Comp.sndBeta _ _).symm).symm
      simp only [PathTm.read, Tm.nf_snd]
      exact (Conv.nf_eq ⟨.sndBeta _ _⟩).trans q.read_nf
  | pair_eta p =>
      refine Eq.trans ?_ (PathTm.read_conj (.pairEta _) _ (Comp.pairEta _).symm).symm
      simp only [PathTm.read, Tm.nf_pair]
      exact p.read_nf.symm.trans (Conv.nf_eq ⟨.pairEta _⟩)
  | @beta Γ A B b b' p a =>
      refine Eq.trans ?_ (PathTm.read_conj (.beta b a) _ (Comp.beta b' a).symm).symm
      rw [PathTm.read_subst]
      simp only [PathTm.read, Tm.nf_app]
      refine (Conv.nf_eq ⟨.beta _ _⟩).trans (congrArg (fun s => (Tm.subst _ s).nf) ?_)
      exact (Sub.map_inst _ a).symm
  | @beta_act Γ A B b a a' q =>
      refine Eq.trans ?_ (PathTm.read_conj (.beta b a) _ (Comp.beta b a').symm).symm
      rw [Tm.read_act]
      simp only [PathTm.read]
      rw [← q.read_nf, Tm.nf_app]
      refine (Conv.nf_eq ⟨.beta _ _⟩).trans (Conv.nf_eq (Conv.env _ fun C x => ?_))
      cases x with
      | zero => exact .refl _
      | succ x => exact Tm.conv_nf _
  | @eta Γ A B f f' p =>
      refine Eq.trans ?_ (PathTm.read_conj (.eta f) _ (Comp.eta f').symm).symm
      simp only [PathTm.read]
      rw [PathTm.read_ren, Tm.nf_app, Tm.nf_lam]
      exact p.read_nf.symm.trans (Conv.nf_eq ⟨.eta _⟩)

/-- **Soundness of the reading.**  Path terms that are equal in the calculus over
the presented groupoid have the same reading. -/
theorem read_sound {a b : Tm G Γ A} {p q : PathTm a b} (h : PathEqR R p q) :
    p.read R = q.read R := by
  induction h with
  | law h => exact read_sound_law h
  | @rel Γ v w p q h =>
      rw [read_embed, read_embed]
      exact congrArg (fun c : R.Class v w => Tm.vertex (G := consts R.Arrow) ⟨v, w, c⟩)
        (Relations.Class.mk_eq_iff.2 (.rel h))
  | sym _ ih => exact ih.symm
  | tr _ _ ih ih' => exact ih.trans ih'
  | symm_congr _ ih => simp only [PathTm.read, ih]
  | trans_congr _ _ ih ih' => simp only [PathTm.read, ih, ih']
  | pair_congr _ _ ih ih' => simp only [PathTm.read, ih, ih']
  | fst_congr _ ih => simp only [PathTm.read, ih]
  | snd_congr _ ih => simp only [PathTm.read, ih]
  | lam_congr _ ih => simp only [PathTm.read, ih]
  | app_congr _ _ ih ih' => simp only [PathTm.read, ih, ih']

/-- Soundness as a library `Path` between the two separately computed readings. -/
noncomputable def readPath {a b : Tm G Γ A} {p q : PathTm a b} (h : PathEqR R p q) :
    Path (p.read R) (q.read R) :=
  Path.stepChain (read_sound h)

end ComputationalPaths.TypedPath
