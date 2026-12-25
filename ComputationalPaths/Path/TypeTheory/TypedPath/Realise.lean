/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.TypedPath.Reading
import ComputationalPaths.Path.TypeTheory.TypedPath.Full

/-!
# Realising an arrow term as a path term

`ArrowTm.real t` goes back from the arrow terms of `Reading.lean` to path terms:
it chooses a base path for every arrow in `t`, embeds it, and keeps the rest of
`t`.  The two theorems used in `Open.lean` are

* `read_real`: the reading of `t.real` is the normal form of `t`;
* `sim_read`: every path term equals the realisation of its reading, up to
  computations at the two ends.

Path terms with different ends are compared by `Sim`: a square with computations
as its sides.  For equal ends it is `PathEqR`, by the coherence theorem.
-/

namespace ComputationalPaths.TypedPath

universe u

variable {G : Graph.{u}} {R : Relations G} {Γ Δ Θ : Ctx} {A B : Ty}

/-! ## Equality up to computations at the ends -/

namespace PathEqR

theorem rfl {a b : Tm G Γ A} (p : PathTm a b) : PathEqR R p p := .law (.rfl p)

theorem of_eq {a b : Tm G Γ A} {p q : PathTm a b} (h : p = q) : PathEqR R p q := h ▸ .rfl p

/-- Move the sides of a commuting square to the other end. -/
theorem move {a b c d : Tm G Γ A} {p : PathTm a b} {q : PathTm b d} {r : PathTm a c}
    {s : PathTm c d} (h : PathEqR R (p.trans q) (r.trans s)) :
    PathEqR R (r.symm.trans p) (s.trans q.symm) := by
  have h₁ : PathEqR R p ((p.trans q).trans q.symm) := .sym <|
    (PathEqR.law (.assoc _ _ _)).tr <|
      (PathEqR.trans_congr (.rfl _) (.law (.trans_symm q))).tr (.law (.trans_refl p))
  refine (PathEqR.trans_congr (.rfl _) (h₁.tr (.trans_congr h (.rfl _)))).tr ?_
  refine (PathEqR.trans_congr (.rfl _) (.law (.assoc _ _ _))).tr ?_
  refine (PathEqR.law (PathEq.assoc _ _ _).sym).tr ?_
  exact (PathEqR.trans_congr (.law (.symm_trans r)) (.rfl _)).tr (.law (.refl_trans _))

end PathEqR

theorem embed_ren {v w : G.Vertex} (p : BasePath G v w) (ρ : Ren Γ Δ) :
    (embed (Γ := Γ) p).ren ρ = embed p := by
  induction p with
  | edge e => rfl
  | refl v => rfl
  | symm p ih => exact congrArg PathTm.symm ih
  | trans p q ih ih' => exact congr (congrArg PathTm.trans ih) ih'

/-- Provable equations over a presented groupoid are stable under renaming. -/
theorem PathEqR.ren {a b : Tm G Γ A} {p q : PathTm a b} (h : PathEqR R p q) :
    ∀ {Δ : Ctx} (ρ : Ren Γ Δ), PathEqR R (p.ren ρ) (q.ren ρ) := by
  induction h with
  | law h => exact fun ρ => .law (h.ren ρ)
  | rel h => intro Δ ρ; rw [embed_ren, embed_ren]; exact .rel h
  | sym _ ih => exact fun ρ => (ih ρ).sym
  | tr _ _ ih ih' => exact fun ρ => (ih ρ).tr (ih' ρ)
  | symm_congr _ ih => exact fun ρ => .symm_congr (ih ρ)
  | trans_congr _ _ ih ih' => exact fun ρ => .trans_congr (ih ρ) (ih' ρ)
  | pair_congr _ _ ih ih' => exact fun ρ => .pair_congr (ih ρ) (ih' ρ)
  | fst_congr _ ih => exact fun ρ => .fst_congr (ih ρ)
  | snd_congr _ ih => exact fun ρ => .snd_congr (ih ρ)
  | lam_congr _ ih => exact fun ρ => .lam_congr (ih ρ.lift)
  | app_congr _ _ ih ih' => exact fun ρ => .app_congr (ih ρ) (ih' ρ)

variable (R) in
/-- Two path terms are equal up to computations at their ends. -/
def Sim {a b a' b' : Tm G Γ A} (p : PathTm a b) (p' : PathTm a' b') : Prop :=
  ∃ (c : Comp a a') (c' : Comp b b'), PathEqR R (p.trans c'.1) (c.1.trans p')

namespace Sim

variable {a b c a' b' c' a'' b'' : Tm G Γ A}

theorem of_eq {p q : PathTm a b} (h : PathEqR R p q) : Sim R p q :=
  ⟨.refl _, .refl _, (PathEqR.law (.trans_refl _)).tr (h.tr (.law (PathEq.refl_trans _).sym))⟩

theorem rfl (p : PathTm a b) : Sim R p p := of_eq (.rfl p)

/-- For equal ends, `Sim` is `PathEqR`, because computations are coherent. -/
theorem to_eq {p q : PathTm a b} : Sim R p q → PathEqR R p q := fun ⟨c, c', h⟩ =>
  (PathEqR.law (PathEq.trans_refl _).sym).tr <|
    (PathEqR.trans_congr (.rfl _) (.law (.coherence (.refl _) c'))).tr <| h.tr <|
      (PathEqR.trans_congr (.law (.coherence c (.refl _))) (.rfl _)).tr (.law (.refl_trans _))

theorem symm {p : PathTm a b} {q : PathTm a' b'} : Sim R p q → Sim R q p := fun ⟨c, c', h⟩ =>
  ⟨c.symm, c'.symm, h.move.sym⟩

theorem trans {p : PathTm a b} {q : PathTm a' b'} {r : PathTm a'' b''} :
    Sim R p q → Sim R q r → Sim R p r := fun ⟨c, c', h⟩ ⟨d, d', k⟩ =>
  ⟨c.trans d, c'.trans d', (PathEqR.law (PathEq.assoc _ _ _).sym).tr <|
    (PathEqR.trans_congr h (.rfl _)).tr <| (PathEqR.law (.assoc _ _ _)).tr <|
      (PathEqR.trans_congr (.rfl _) k).tr (.law (PathEq.assoc _ _ _).sym)⟩

theorem eq_left {p p' : PathTm a b} {q : PathTm a' b'} (h : PathEq p p') (k : Sim R p' q) :
    Sim R p q := (of_eq (.law h)).trans k

theorem eq_right {p : PathTm a b} {q q' : PathTm a' b'} (k : Sim R p q) (h : PathEq q q') :
    Sim R p q' := k.trans (of_eq (.law h))

/-- Computations between equal points are equal to each other and to reflexivity. -/
theorem comp {p : PathTm a b} (h : p.IsComp) : Sim R p (.refl a) :=
  ⟨.refl a, Comp.symm ⟨p, h⟩, (PathEqR.law (.trans_symm p)).tr (.law (PathEq.trans_refl _).sym)⟩

theorem refl (h : Comp a a') : Sim R (.refl a) (.refl a') :=
  ⟨h, h, (PathEqR.law (.refl_trans _)).tr (.law (PathEq.trans_refl _).sym)⟩

theorem of_conj {p : PathTm a b} {q : PathTm a' b'} (h : Comp a a') (h' : Comp b b')
    (e : PathEq p (.conj h.1 q h'.1.symm)) : Sim R p q :=
  eq_left e <| symm ⟨h.symm, h'.symm, .sym <| (PathEqR.law (PathEq.assoc _ _ _).sym).tr <|
    (PathEqR.trans_congr (.law (.symm_trans _)) (.rfl _)).tr (.law (.refl_trans _))⟩

theorem symm_congr {p : PathTm a b} {q : PathTm a' b'} : Sim R p q → Sim R p.symm q.symm :=
  fun ⟨c, c', h⟩ => ⟨c', c, h.sym.move⟩

theorem trans_congr {p : PathTm a b} {q : PathTm b c} {p' : PathTm a' b'} {q' : PathTm b' c'} :
    Sim R p p' → Sim R q q' → Sim R (p.trans q) (p'.trans q') := fun ⟨u, m, h⟩ ⟨m', v, k⟩ =>
  ⟨u, v, (PathEqR.law (.assoc _ _ _)).tr <| (PathEqR.trans_congr (.rfl _) k).tr <|
    (PathEqR.law (PathEq.assoc _ _ _).sym).tr <|
      (PathEqR.trans_congr ((PathEqR.trans_congr (.rfl _) (.law (.coherence m' m))).tr h)
        (.rfl _)).tr (.law (.assoc _ _ _))⟩

theorem pair {d e d' e' : Tm G Γ B} {p : PathTm a b} {p' : PathTm a' b'} {q : PathTm d e}
    {q' : PathTm d' e'} : Sim R p p' → Sim R q q' → Sim R (p.pair q) (p'.pair q') :=
  fun ⟨u, v, h⟩ ⟨u', v', k⟩ => ⟨⟨u.1.pair u'.1, u.2, u'.2⟩, ⟨v.1.pair v'.1, v.2, v'.2⟩,
    (PathEqR.law (PathEq.pair_trans _ _ _ _).sym).tr <|
      (PathEqR.pair_congr h k).tr (.law (.pair_trans _ _ _ _))⟩

theorem fst {a b a' b' : Tm G Γ (.prod A B)} {p : PathTm a b} {p' : PathTm a' b'} :
    Sim R p p' → Sim R p.fst p'.fst := fun ⟨u, v, h⟩ => ⟨u.fst, v.fst,
  (PathEqR.law (PathEq.fst_trans _ _).sym).tr <| (PathEqR.fst_congr h).tr (.law (.fst_trans _ _))⟩

theorem snd {a b a' b' : Tm G Γ (.prod A B)} {p : PathTm a b} {p' : PathTm a' b'} :
    Sim R p p' → Sim R p.snd p'.snd := fun ⟨u, v, h⟩ => ⟨u.snd, v.snd,
  (PathEqR.law (PathEq.snd_trans _ _).sym).tr <| (PathEqR.snd_congr h).tr (.law (.snd_trans _ _))⟩

theorem lam {a b a' b' : Tm G (B :: Γ) A} {p : PathTm a b} {p' : PathTm a' b'} :
    Sim R p p' → Sim R p.lam p'.lam := fun ⟨u, v, h⟩ => ⟨⟨u.1.lam, u.2⟩, ⟨v.1.lam, v.2⟩,
  (PathEqR.law (PathEq.lam_trans _ _).sym).tr <| (PathEqR.lam_congr h).tr (.law (.lam_trans _ _))⟩

theorem app {d e d' e' : Tm G Γ (.arr A B)} {q : PathTm d e} {q' : PathTm d' e'}
    {p : PathTm a b} {p' : PathTm a' b'} : Sim R q q' → Sim R p p' → Sim R (q.app p) (q'.app p') :=
  fun ⟨u, v, h⟩ ⟨u', v', k⟩ => ⟨u.app u', v.app v',
    (PathEqR.law (PathEq.app_trans _ _ _ _).sym).tr <|
      (PathEqR.app_congr h k).tr (.law (.app_trans _ _ _ _))⟩

theorem ren {p : PathTm a b} {q : PathTm a' b'} (ρ : Ren Γ Δ) :
    Sim R p q → Sim R (p.ren ρ) (q.ren ρ) := fun ⟨u, v, h⟩ =>
  ⟨⟨u.1.ren ρ, u.2.ren ρ⟩, ⟨v.1.ren ρ, v.2.ren ρ⟩, h.ren ρ⟩

/-- The action of a point term on paths respects `Sim`. -/
theorem act (t : Tm G Γ A) : ∀ {Δ : Ctx} {σ τ σ' τ' : Sub G Γ Δ} {q : SubPath σ τ}
    {q' : SubPath σ' τ'}, (∀ A x, Sim R (q A x) (q' A x)) → Sim R (t.act q) (t.act q') := by
  induction t with
  | var x => exact fun h => h _ x
  | vertex v => exact fun _ => .rfl _
  | pair a b ih ih' => exact fun h => (ih h).pair (ih' h)
  | fst a ih => exact fun h => (ih h).fst
  | snd a ih => exact fun h => (ih h).snd
  | app f a ih ih' => exact fun h => (ih h).app (ih' h)
  | lam b ih =>
      refine fun h => (ih fun C x => ?_).lam
      cases x with
      | zero => exact .rfl _
      | succ x => exact (h _ x).ren wk

theorem subst_eq (p : PathTm a b) {σ τ : Sub G Γ Δ} (h : σ = τ) :
    Sim R (p.subst σ) (p.subst τ) := by
  subst h; exact .rfl _

end Sim

/-- The computation given by an equation between points. -/
def Comp.ofEq {a b : Tm G Γ A} (h : a = b) : Comp a b := h ▸ .refl a

/-! ## Realisation -/

/-- A chosen base path that presents the class. -/
noncomputable def Relations.Class.out {v w : G.Vertex} (c : R.Class v w) : BasePath G v w :=
  (Quotient.exists_rep c).choose

theorem Relations.Class.mk_out {v w : G.Vertex} (c : R.Class v w) : mk c.out = c :=
  (Quotient.exists_rep c).choose_spec

namespace ArrowTm

/-- Embed a chosen base path at every arrow. -/
noncomputable def real : {Γ : Ctx} → {A : Ty} → (t : ArrowTm R Γ A) → PathTm t.dom t.cod
  | _, _, .var x => .refl (.var x)
  | _, _, .vertex x => embed x.cls.out
  | _, _, .pair a b => .pair (real a) (real b)
  | _, _, .fst a => .fst (real a)
  | _, _, .snd a => .snd (real a)
  | _, _, .lam b => .lam (real b)
  | _, _, .app f a => .app (real f) (real a)

/-- Embedded representatives of the same arrow are equal. -/
theorem embed_out {v w : G.Vertex} (p : BasePath G v w) :
    PathEqR R (embed (Γ := Γ) (Relations.Class.mk p : R.Class v w).out) (embed p) :=
  embedR_congr (Relations.Class.mk_eq_iff.1 (Relations.Class.mk_out _))

/-- The reading of a realisation is the normal form. -/
theorem read_real (t : ArrowTm R Γ A) : t.real.read R = t.nf := by
  induction t with
  | var x => rfl
  | vertex x =>
      refine (read_embed _).trans (congrArg (fun c : R.Class x.dom x.cod => Tm.vertex
        (G := consts R.Arrow) ⟨_, _, c⟩) ?_)
      exact x.cls.mk_out
  | pair a b ih ih' => simp only [real, PathTm.read, ih, ih']; exact Tm.nf_pair _ _
  | fst a ih => simp only [real, PathTm.read, ih]; exact Tm.nf_fst _
  | snd a ih => simp only [real, PathTm.read, ih]; exact Tm.nf_snd _
  | lam b ih => simp only [real, PathTm.read, ih]; exact Tm.nf_lam _
  | app f a ih ih' => simp only [real, PathTm.read, ih, ih']; exact Tm.nf_app _ _

/-- `read_real` as a library `Path` between the reading and the normal form, which
are computed separately. -/
noncomputable def realPath (t : ArrowTm R Γ A) : Path (t.real.read R) t.nf :=
  Path.stepChain (read_real t)

/-! ### Realisation respects the operations of the calculus -/

theorem real_one (a : Tm G Γ A) : Sim R (one R a).real (.refl a) := by
  induction a with
  | var x => exact .rfl _
  | vertex v => exact .of_eq (embed_out (.refl v))
  | pair a b ih ih' => exact (ih.pair ih').eq_right (.pair_refl _ _)
  | fst a ih => exact ih.fst.eq_right (.fst_refl _)
  | snd a ih => exact ih.snd.eq_right (.snd_refl _)
  | lam b ih => exact ih.lam.eq_right (.lam_refl _)
  | app f a ih ih' => exact (ih.app ih').eq_right (.app_refl _ _)

theorem real_inv (t : ArrowTm R Γ A) : Sim R t.inv.real t.real.symm := by
  induction t with
  | var x => exact .symm (.comp trivial)
  | vertex x =>
      obtain ⟨v, w, c⟩ := x
      have e : BaseEqR R c.symm.out c.out.symm := Relations.Class.mk_eq_iff.1 <|
        c.symm.mk_out.trans (congrArg Relations.Class.symm c.mk_out).symm
      exact .of_eq (embedR_congr e)
  | pair a b ih ih' =>
      refine (ih.pair ih').eq_right (.inv_unique ?_)
      exact (PathEq.pair_trans _ _ _ _).sym.tr <|
        (PathEq.pair_congr (.symm_trans _) (.symm_trans _)).tr (.pair_refl _ _)
  | fst a ih => exact ih.fst.eq_right (.fst_symm _)
  | snd a ih => exact ih.snd.eq_right (.snd_symm _)
  | lam b ih =>
      refine ih.lam.eq_right (.inv_unique ?_)
      exact (PathEq.lam_trans _ _).sym.tr <| (PathEq.lam_congr (.symm_trans _)).tr (.lam_refl _)
  | app f a ih ih' =>
      refine (ih.app ih').eq_right (.inv_unique ?_)
      exact (PathEq.app_trans _ _ _ _).sym.tr <|
        (PathEq.app_congr (.symm_trans _) (.symm_trans _)).tr (.app_refl _ _)

theorem ends_meet (z : Tm (consts (ArrowPair R)) Γ A) :
    cod (z.map (H := consts R.Arrow) Agree.fst) = dom (z.map (H := consts R.Arrow) Agree.snd) :=
  (Tm.map_map _ _ _).trans <| (Tm.map_congr (fun x : ArrowPair R => x.2) _).trans
    (Tm.map_map _ _ _).symm

/-- The realisation of a composite. -/
theorem real_mul (z : Tm (consts (ArrowPair R)) Γ A) :
    ∀ c : Comp (cod (z.map (H := consts R.Arrow) Agree.fst))
      (dom (z.map (H := consts R.Arrow) Agree.snd)),
    Sim R (real (z.map (H := consts R.Arrow) fun x : ArrowPair R => x.fst.mul x.snd x.2))
      ((real (z.map (H := consts R.Arrow) Agree.fst)).trans
        (c.1.trans (real (z.map (H := consts R.Arrow) Agree.snd)))) := by
  induction z with
  | var x =>
      refine fun c => .symm (.comp ⟨trivial, c.2, trivial⟩)
  | vertex x =>
      intro c
      obtain ⟨⟨⟨v, w, p⟩, ⟨w', x, q⟩⟩, h⟩ := x
      obtain rfl : w = w' := h
      refine .of_eq (PathEqR.tr ?_ (.trans_congr (.rfl _) (.sym
        ((PathEqR.trans_congr (.law (.coherence c (.refl _))) (.rfl _)).tr
          (.law (.refl_trans _))))))
      have e : BaseEqR R (p.trans q).out (p.out.trans q.out) := Relations.Class.mk_eq_iff.1 <|
        (p.trans q).mk_out.trans (congr2 Relations.Class.trans p.mk_out q.mk_out).symm
      exact embedR_congr e
  | pair a b ih ih' =>
      intro c
      let k := Comp.ofEq (ends_meet a)
      let k' := Comp.ofEq (ends_meet b)
      refine ((ih k).pair (ih' k')).eq_right ?_
      refine (PathEq.pair_trans _ _ _ _).tr (.trans_congr (.rfl _) ?_)
      refine (PathEq.pair_trans _ _ _ _).tr (.trans_congr ?_ (.rfl _))
      exact .coherence ⟨k.1.pair k'.1, k.2, k'.2⟩ c
  | fst a ih =>
      intro c
      let k := Comp.ofEq (ends_meet a)
      refine (ih k).fst.eq_right ((PathEq.fst_trans _ _).tr (.trans_congr (.rfl _) ?_))
      exact (PathEq.fst_trans _ _).tr (.trans_congr (.coherence k.fst c) (.rfl _))
  | snd a ih =>
      intro c
      let k := Comp.ofEq (ends_meet a)
      refine (ih k).snd.eq_right ((PathEq.snd_trans _ _).tr (.trans_congr (.rfl _) ?_))
      exact (PathEq.snd_trans _ _).tr (.trans_congr (.coherence k.snd c) (.rfl _))
  | lam a ih =>
      intro c
      let k := Comp.ofEq (ends_meet a)
      refine (ih k).lam.eq_right ((PathEq.lam_trans _ _).tr (.trans_congr (.rfl _) ?_))
      exact (PathEq.lam_trans _ _).tr (.trans_congr (.coherence ⟨k.1.lam, k.2⟩ c) (.rfl _))
  | app a b ih ih' =>
      intro c
      let k := Comp.ofEq (ends_meet a)
      let k' := Comp.ofEq (ends_meet b)
      refine ((ih k).app (ih' k')).eq_right ?_
      refine (PathEq.app_trans _ _ _ _).tr (.trans_congr (.rfl _) ?_)
      exact (PathEq.app_trans _ _ _ _).tr (.trans_congr (.coherence (k.app k') c) (.rfl _))

theorem real_ren (t : ArrowTm R Γ A) : ∀ {Δ : Ctx} (ρ : Ren Γ Δ),
    Sim R (real (t.ren ρ)) (t.real.ren ρ) := by
  induction t with
  | var x => exact fun _ => .rfl _
  | vertex x => exact fun ρ => .of_eq (.of_eq (embed_ren x.cls.out ρ).symm)
  | pair a b ih ih' => exact fun ρ => (ih ρ).pair (ih' ρ)
  | fst a ih => exact fun ρ => (ih ρ).fst
  | snd a ih => exact fun ρ => (ih ρ).snd
  | lam b ih => exact fun ρ => (ih ρ.lift).lam
  | app f a ih ih' => exact fun ρ => (ih ρ).app (ih' ρ)

theorem embed_subst {v w : G.Vertex} (p : BasePath G v w) (σ : Sub G Γ Δ) :
    (embed (Γ := Γ) p).subst σ = embed p := by
  induction p with
  | edge e => rfl
  | refl v => rfl
  | symm p ih => exact congrArg PathTm.symm ih
  | trans p q ih ih' => exact congr (congrArg PathTm.trans ih) ih'

/-- The realisation of a substituted term: first move the constants, then the
substituted terms. -/
theorem real_subst (t : ArrowTm R Γ A) : ∀ {Δ : Ctx} (σ : Sub (consts R.Arrow) Γ Δ),
    Sim R (real (t.subst σ))
      ((t.real.subst (Sub.map (H := G) Relations.Arrow.dom σ)).trans
        (t.cod.act (τ := Sub.map (H := G) Relations.Arrow.cod σ) fun A x => real (σ A x))) := by
  induction t with
  | var x => exact fun σ => (Sim.rfl _).eq_right (PathEq.refl_trans _).sym
  | vertex x =>
      intro Δ σ
      have e := embed_subst x.cls.out (Sub.map (H := G) Relations.Arrow.dom σ)
      exact (Sim.of_eq (.of_eq e.symm)).eq_right (PathEq.trans_refl _).sym
  | pair a b ih ih' => exact fun σ => ((ih σ).pair (ih' σ)).eq_right (.pair_trans _ _ _ _)
  | fst a ih => exact fun σ => (ih σ).fst.eq_right (.fst_trans _ _)
  | snd a ih => exact fun σ => (ih σ).snd.eq_right (.snd_trans _ _)
  | app f a ih ih' => exact fun σ => ((ih σ).app (ih' σ)).eq_right (.app_trans _ _ _ _)
  | lam b ih =>
      intro Δ σ
      refine ((ih σ.lift).trans ?_).lam.eq_right (.lam_trans _ _)
      refine (Sim.subst_eq _ (Sub.map_lift _ σ)).trans_congr (.act _ fun C x => ?_)
      cases x with
      | zero => exact .rfl _
      | succ x => exact real_ren _ wk

/-- Convertible arrow terms have equal realisations. -/
theorem real_conv {t u : ArrowTm R Γ A} : Conv t u → Sim R t.real u.real := by
  rintro ⟨p, h⟩
  clear h
  induction p with
  | edge e => exact e.elim
  | refl a => exact .rfl _
  | fstBeta a b => exact .of_conj (.fstBeta _ _) (.fstBeta _ _) (.fst_beta _ _)
  | sndBeta a b => exact .of_conj (.sndBeta _ _) (.sndBeta _ _) (.snd_beta _ _)
  | pairEta a => exact .of_conj (.pairEta _) (.pairEta _) (.pair_eta _)
  | beta b a h =>
      subst h
      refine .eq_left (.app_split _ _) ?_
      refine .trans ?_ (real_subst b (inst a)).symm
      refine .trans_congr ?_ ?_
      · refine .trans (.of_conj (.beta _ _) (.beta _ _) (.beta (real b) (dom a))) ?_
        exact .subst_eq _ (Sub.map_inst _ a).symm
      · refine .trans (.of_conj (.beta _ _) (.beta _ _) (.beta_act (cod b) (real a))) ?_
        refine .act _ fun C x => ?_
        cases x with
        | zero => exact .rfl _
        | succ x => exact .rfl _
  | eta f h =>
      subst h
      refine .trans (.of_conj (.eta _) (.eta _) (.eta (real f))) ?_
      exact ((real_ren f wk).symm.app (.rfl _)).lam
  | symm p ih => exact ih.symm
  | trans p q ih ih' => exact ih.trans ih'
  | pair p q ih ih' => exact ih.pair ih'
  | fst p ih => exact ih.fst
  | snd p ih => exact ih.snd
  | lam p ih => exact ih.lam
  | app p q ih ih' => exact ih.app ih'

theorem real_nf (t : ArrowTm R Γ A) : Sim R (real t.nf) (real t) := (real_conv t.conv_nf).symm

end ArrowTm

/-! ## Every path term is realised by its reading -/

open ArrowTm

/-- A computation is the realisation of an identity. -/
theorem sim_comp {a b : Tm G Γ A} (p : PathTm a b) (h : p.IsComp) :
    Sim R p (real (one R a).nf) :=
  (Sim.comp h).trans ((real_nf _).trans (real_one a)).symm

/-- **Every path term equals the realisation of its reading**, up to computations
at the ends. -/
theorem sim_read {a b : Tm G Γ A} (p : PathTm a b) : Sim R p (p.read R).real := by
  induction p with
  | edge e => exact .symm (.of_eq (embed_out (.edge e)))
  | refl a => exact sim_comp _ trivial
  | fstBeta a b => exact sim_comp (.fstBeta a b) trivial
  | sndBeta a b => exact sim_comp (.sndBeta a b) trivial
  | pairEta a => exact sim_comp (.pairEta a) trivial
  | beta b a h => exact sim_comp (.beta b a h) trivial
  | eta f h => exact sim_comp (.eta f h) trivial
  | symm p ih => exact ih.symm_congr.trans (real_inv _).symm
  | trans p q ih ih' =>
      obtain ⟨z, h, h'⟩ := p.read_pairs (R := R) q
      simp only [PathTm.read]
      rw [← h] at ih ⊢
      rw [← h'] at ih' ⊢
      rw [mul_map z _ _ fun x => x.2]
      let c := Comp.ofEq (ends_meet z)
      refine .trans ?_ (real_mul z c).symm
      refine ih.trans_congr (ih'.trans ?_)
      exact ⟨c.symm, .refl _, (PathEqR.law (.trans_refl _)).tr <| .sym <|
        (PathEqR.law (PathEq.assoc _ _ _).sym).tr <|
          (PathEqR.trans_congr (.law (.symm_trans _)) (.rfl _)).tr (.law (.refl_trans _))⟩
  | pair p q ih ih' => exact (ih.pair ih').trans (real_nf (.pair (p.read R) (q.read R))).symm
  | fst p ih => exact ih.fst.trans (real_nf (.fst (p.read R))).symm
  | snd p ih => exact ih.snd.trans (real_nf (.snd (p.read R))).symm
  | lam p ih => exact ih.lam.trans (real_nf (.lam (p.read R))).symm
  | app p q ih ih' => exact (ih.app ih').trans (real_nf (.app (p.read R) (q.read R))).symm

/-- Path terms that are equal up to computations at the ends have the same
reading. -/
theorem read_sim {a b a' b' : Tm G Γ A} {p : PathTm a b} {q : PathTm a' b'} (h : Sim R p q) :
    p.read R = q.read R := by
  obtain ⟨c, c', h⟩ := h
  have e := read_sound h
  simp only [PathTm.read] at e
  rwa [c'.1.read_comp c'.2, c.1.read_comp c.2,
    mul_one_read, (Conv.one ⟨c⟩ : (one R a).nf = _), one_mul_read] at e

end ComputationalPaths.TypedPath
