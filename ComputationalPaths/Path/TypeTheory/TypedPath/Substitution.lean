/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.TypedPath.Syntax

/-!
# Substitution in path terms

Lemmas that `Coherence.lean` and `Full.lean` share.

* How renaming, substitution and the action of a term on paths commute.  Both
  sides have end points that agree only up to a provable equation, so these are
  heterogeneous equalities.
* `PathEq.ren` and `PathEq.subst`: provable equations are stable under renaming
  and substitution.  For the two triangles this is a check on the rules, since
  the rule `beta_act` substitutes under binders.
* The unit laws `pair_refl`, `fst_refl`, `snd_refl`, `lam_refl`, `app_refl`:
  each term former sends reflexivity to reflexivity.  These could be rules, but
  they follow from the rules that make the term formers commute with composition.
-/

namespace ComputationalPaths.TypedPath

universe u

variable {G : Graph.{u}} {Γ Δ Θ : Ctx} {A B : Ty}

/-! ## Substitution lemmas for path terms

The ends of the two sides agree by the lemmas for points, so the statements use
heterogeneous equality. -/

section HEq

variable {a a' b b' c c' : Tm G Γ A}

theorem heq_refl (ha : a = a') : HEq (PathTm.refl a) (PathTm.refl a') := by
  subst ha; rfl

theorem heq_fstBeta {d d' : Tm G Γ B} (ha : a = a') (hd : d = d') :
    HEq (PathTm.fstBeta a d) (PathTm.fstBeta a' d') := by
  subst ha hd; rfl

theorem heq_sndBeta {d d' : Tm G Γ B} (ha : a = a') (hd : d = d') :
    HEq (PathTm.sndBeta a d) (PathTm.sndBeta a' d') := by
  subst ha hd; rfl

theorem heq_pairEta {a a' : Tm G Γ (.prod A B)} (ha : a = a') :
    HEq (PathTm.pairEta a) (PathTm.pairEta a') := by
  subst ha; rfl

theorem heq_beta {d d' : Tm G (A :: Γ) B} {e e' : Tm G Γ B} (hd : d = d') (ha : a = a')
    (he : e = e') (h : e = d.subst (inst a)) (h' : e' = d'.subst (inst a')) :
    HEq (PathTm.beta d a h) (PathTm.beta d' a' h') := by
  subst hd ha he; rfl

theorem heq_eta {f f' g g' : Tm G Γ (.arr A B)} (hf : f = f') (hg : g = g')
    (h : g = .lam (.app (f.ren wk) (.var .zero)))
    (h' : g' = .lam (.app (f'.ren wk) (.var .zero))) :
    HEq (PathTm.eta f h) (PathTm.eta f' h') := by
  subst hf hg; rfl

theorem heq_symm (ha : a = a') (hb : b = b') {p : PathTm a b} {p' : PathTm a' b'}
    (h : HEq p p') : HEq p.symm p'.symm := by
  subst ha hb; cases h; rfl

theorem heq_trans (ha : a = a') (hb : b = b') (hc : c = c')
    {p : PathTm a b} {p' : PathTm a' b'} {q : PathTm b c} {q' : PathTm b' c'}
    (h : HEq p p') (h' : HEq q q') : HEq (p.trans q) (p'.trans q') := by
  subst ha hb hc; cases h; cases h'; rfl

theorem heq_pair (ha : a = a') (hb : b = b') {d d' e e' : Tm G Γ B} (hd : d = d') (he : e = e')
    {p : PathTm a b} {p' : PathTm a' b'} {q : PathTm d e} {q' : PathTm d' e'}
    (h : HEq p p') (h' : HEq q q') : HEq (p.pair q) (p'.pair q') := by
  subst ha hb hd he; cases h; cases h'; rfl

theorem heq_fst {a a' b b' : Tm G Γ (.prod A B)} (ha : a = a') (hb : b = b')
    {p : PathTm a b} {p' : PathTm a' b'} (h : HEq p p') : HEq p.fst p'.fst := by
  subst ha hb; cases h; rfl

theorem heq_snd {a a' b b' : Tm G Γ (.prod A B)} (ha : a = a') (hb : b = b')
    {p : PathTm a b} {p' : PathTm a' b'} (h : HEq p p') : HEq p.snd p'.snd := by
  subst ha hb; cases h; rfl

theorem heq_lam {a a' b b' : Tm G (A :: Γ) B} (ha : a = a') (hb : b = b')
    {p : PathTm a b} {p' : PathTm a' b'} (h : HEq p p') : HEq p.lam p'.lam := by
  subst ha hb; cases h; rfl

theorem heq_app {f f' g g' : Tm G Γ (.arr A B)} (hf : f = f') (hg : g = g')
    (ha : a = a') (hb : b = b')
    {p : PathTm f g} {p' : PathTm f' g'} {q : PathTm a b} {q' : PathTm a' b'}
    (h : HEq p p') (h' : HEq q q') : HEq (p.app q) (p'.app q') := by
  subst hf hg ha hb; cases h; cases h'; rfl

end HEq

namespace PathTm

theorem ren_ren {a b : Tm G Γ A} (p : PathTm a b) :
    ∀ {Δ Θ : Ctx} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ),
      HEq ((p.ren ρ).ren ρ') (p.ren fun A x => ρ' A (ρ A x)) := by
  induction p with
  | edge e => exact fun _ _ => .rfl
  | refl a => exact fun _ _ => heq_refl (Tm.ren_ren _ _ _)
  | fstBeta a b => exact fun _ _ => heq_fstBeta (Tm.ren_ren _ _ _) (Tm.ren_ren _ _ _)
  | sndBeta a b => exact fun _ _ => heq_sndBeta (Tm.ren_ren _ _ _) (Tm.ren_ren _ _ _)
  | pairEta a => exact fun _ _ => heq_pairEta (Tm.ren_ren _ _ _)
  | beta b a h =>
      exact fun _ _ => heq_beta (by
        rw [Tm.ren_ren, Ren.lift_comp]) (Tm.ren_ren _ _ _) (Tm.ren_ren _ _ _) _ _
  | eta f h => exact fun _ _ => heq_eta (Tm.ren_ren _ _ _) (Tm.ren_ren _ _ _) _ _
  | symm p ih => exact fun ρ ρ' => heq_symm (Tm.ren_ren _ _ _) (Tm.ren_ren _ _ _) (ih ρ ρ')
  | trans p q ih ih' =>
      exact fun ρ ρ' => heq_trans (Tm.ren_ren _ _ _) (Tm.ren_ren _ _ _) (Tm.ren_ren _ _ _)
        (ih ρ ρ') (ih' ρ ρ')
  | pair p q ih ih' =>
      exact fun ρ ρ' => heq_pair (Tm.ren_ren _ _ _) (Tm.ren_ren _ _ _) (Tm.ren_ren _ _ _)
        (Tm.ren_ren _ _ _) (ih ρ ρ') (ih' ρ ρ')
  | fst p ih => exact fun ρ ρ' => heq_fst (Tm.ren_ren _ _ _) (Tm.ren_ren _ _ _) (ih ρ ρ')
  | snd p ih => exact fun ρ ρ' => heq_snd (Tm.ren_ren _ _ _) (Tm.ren_ren _ _ _) (ih ρ ρ')
  | lam p ih =>
      intro Δ Θ ρ ρ'
      have h := ih ρ.lift ρ'.lift
      rw [Ren.lift_comp] at h
      refine heq_lam ?_ ?_ h <;> rw [Tm.ren_ren, Ren.lift_comp]
  | app p q ih ih' =>
      exact fun ρ ρ' => heq_app (Tm.ren_ren _ _ _) (Tm.ren_ren _ _ _) (Tm.ren_ren _ _ _)
        (Tm.ren_ren _ _ _) (ih ρ ρ') (ih' ρ ρ')

theorem subst_ren {a b : Tm G Γ A} (p : PathTm a b) :
    ∀ {Δ Θ : Ctx} (ρ : Ren Γ Δ) (σ : Sub G Δ Θ),
      HEq ((p.ren ρ).subst σ) (p.subst fun A x => σ A (ρ A x)) := by
  induction p with
  | edge e => exact fun _ _ => .rfl
  | refl a => exact fun _ _ => heq_refl (Tm.subst_ren _ _ _)
  | fstBeta a b => exact fun _ _ => heq_fstBeta (Tm.subst_ren _ _ _) (Tm.subst_ren _ _ _)
  | sndBeta a b => exact fun _ _ => heq_sndBeta (Tm.subst_ren _ _ _) (Tm.subst_ren _ _ _)
  | pairEta a => exact fun _ _ => heq_pairEta (Tm.subst_ren _ _ _)
  | beta b a h =>
      exact fun _ _ => heq_beta (by
        rw [Tm.subst_ren, Sub.lift_ren]) (Tm.subst_ren _ _ _) (Tm.subst_ren _ _ _) _ _
  | eta f h => exact fun _ _ => heq_eta (Tm.subst_ren _ _ _) (Tm.subst_ren _ _ _) _ _
  | symm p ih => exact fun ρ σ => heq_symm (Tm.subst_ren _ _ _) (Tm.subst_ren _ _ _) (ih ρ σ)
  | trans p q ih ih' =>
      exact fun ρ σ => heq_trans (Tm.subst_ren _ _ _) (Tm.subst_ren _ _ _) (Tm.subst_ren _ _ _)
        (ih ρ σ) (ih' ρ σ)
  | pair p q ih ih' =>
      exact fun ρ σ => heq_pair (Tm.subst_ren _ _ _) (Tm.subst_ren _ _ _) (Tm.subst_ren _ _ _)
        (Tm.subst_ren _ _ _) (ih ρ σ) (ih' ρ σ)
  | fst p ih => exact fun ρ σ => heq_fst (Tm.subst_ren _ _ _) (Tm.subst_ren _ _ _) (ih ρ σ)
  | snd p ih => exact fun ρ σ => heq_snd (Tm.subst_ren _ _ _) (Tm.subst_ren _ _ _) (ih ρ σ)
  | lam p ih =>
      intro Δ Θ ρ σ
      have h := ih ρ.lift σ.lift
      rw [Sub.lift_ren] at h
      refine heq_lam ?_ ?_ h <;> rw [Tm.subst_ren, Sub.lift_ren]
  | app p q ih ih' =>
      exact fun ρ σ => heq_app (Tm.subst_ren _ _ _) (Tm.subst_ren _ _ _) (Tm.subst_ren _ _ _)
        (Tm.subst_ren _ _ _) (ih ρ σ) (ih' ρ σ)

theorem ren_subst {a b : Tm G Γ A} (p : PathTm a b) :
    ∀ {Δ Θ : Ctx} (σ : Sub G Γ Δ) (ρ : Ren Δ Θ),
      HEq ((p.subst σ).ren ρ) (p.subst fun A x => (σ A x).ren ρ) := by
  induction p with
  | edge e => exact fun _ _ => .rfl
  | refl a => exact fun _ _ => heq_refl (Tm.ren_subst _ _ _)
  | fstBeta a b => exact fun _ _ => heq_fstBeta (Tm.ren_subst _ _ _) (Tm.ren_subst _ _ _)
  | sndBeta a b => exact fun _ _ => heq_sndBeta (Tm.ren_subst _ _ _) (Tm.ren_subst _ _ _)
  | pairEta a => exact fun _ _ => heq_pairEta (Tm.ren_subst _ _ _)
  | beta b a h =>
      exact fun _ _ => heq_beta (by
        rw [Tm.ren_subst, Sub.ren_lift]) (Tm.ren_subst _ _ _) (Tm.ren_subst _ _ _) _ _
  | eta f h => exact fun _ _ => heq_eta (Tm.ren_subst _ _ _) (Tm.ren_subst _ _ _) _ _
  | symm p ih => exact fun σ ρ => heq_symm (Tm.ren_subst _ _ _) (Tm.ren_subst _ _ _) (ih σ ρ)
  | trans p q ih ih' =>
      exact fun σ ρ => heq_trans (Tm.ren_subst _ _ _) (Tm.ren_subst _ _ _) (Tm.ren_subst _ _ _)
        (ih σ ρ) (ih' σ ρ)
  | pair p q ih ih' =>
      exact fun σ ρ => heq_pair (Tm.ren_subst _ _ _) (Tm.ren_subst _ _ _) (Tm.ren_subst _ _ _)
        (Tm.ren_subst _ _ _) (ih σ ρ) (ih' σ ρ)
  | fst p ih => exact fun σ ρ => heq_fst (Tm.ren_subst _ _ _) (Tm.ren_subst _ _ _) (ih σ ρ)
  | snd p ih => exact fun σ ρ => heq_snd (Tm.ren_subst _ _ _) (Tm.ren_subst _ _ _) (ih σ ρ)
  | lam p ih =>
      intro Δ Θ σ ρ
      have h := ih σ.lift ρ.lift
      rw [Sub.ren_lift] at h
      refine heq_lam ?_ ?_ h <;> rw [Tm.ren_subst, Sub.ren_lift]
  | app p q ih ih' =>
      exact fun σ ρ => heq_app (Tm.ren_subst _ _ _) (Tm.ren_subst _ _ _) (Tm.ren_subst _ _ _)
        (Tm.ren_subst _ _ _) (ih σ ρ) (ih' σ ρ)

theorem subst_subst {a b : Tm G Γ A} (p : PathTm a b) :
    ∀ {Δ Θ : Ctx} (σ : Sub G Γ Δ) (τ : Sub G Δ Θ),
      HEq ((p.subst σ).subst τ) (p.subst fun A x => (σ A x).subst τ) := by
  induction p with
  | edge e => exact fun _ _ => .rfl
  | refl a => exact fun _ _ => heq_refl (Tm.subst_subst _ _ _)
  | fstBeta a b => exact fun _ _ => heq_fstBeta (Tm.subst_subst _ _ _) (Tm.subst_subst _ _ _)
  | sndBeta a b => exact fun _ _ => heq_sndBeta (Tm.subst_subst _ _ _) (Tm.subst_subst _ _ _)
  | pairEta a => exact fun _ _ => heq_pairEta (Tm.subst_subst _ _ _)
  | beta b a h =>
      exact fun _ _ => heq_beta (by
        rw [Tm.subst_subst, Sub.lift_subst]) (Tm.subst_subst _ _ _) (Tm.subst_subst _ _ _) _ _
  | eta f h => exact fun _ _ => heq_eta (Tm.subst_subst _ _ _) (Tm.subst_subst _ _ _) _ _
  | symm p ih =>
      exact fun σ τ => heq_symm (Tm.subst_subst _ _ _) (Tm.subst_subst _ _ _) (ih σ τ)
  | trans p q ih ih' =>
      exact fun σ τ => heq_trans (Tm.subst_subst _ _ _) (Tm.subst_subst _ _ _)
        (Tm.subst_subst _ _ _) (ih σ τ) (ih' σ τ)
  | pair p q ih ih' =>
      exact fun σ τ => heq_pair (Tm.subst_subst _ _ _) (Tm.subst_subst _ _ _)
        (Tm.subst_subst _ _ _) (Tm.subst_subst _ _ _) (ih σ τ) (ih' σ τ)
  | fst p ih => exact fun σ τ => heq_fst (Tm.subst_subst _ _ _) (Tm.subst_subst _ _ _) (ih σ τ)
  | snd p ih => exact fun σ τ => heq_snd (Tm.subst_subst _ _ _) (Tm.subst_subst _ _ _) (ih σ τ)
  | lam p ih =>
      intro Δ Θ σ τ
      have h := ih σ.lift τ.lift
      rw [Sub.lift_subst] at h
      refine heq_lam ?_ ?_ h <;> rw [Tm.subst_subst, Sub.lift_subst]
  | app p q ih ih' =>
      exact fun σ τ => heq_app (Tm.subst_subst _ _ _) (Tm.subst_subst _ _ _)
        (Tm.subst_subst _ _ _) (Tm.subst_subst _ _ _) (ih σ τ) (ih' σ τ)

theorem subst_var {a b : Tm G Γ A} (p : PathTm a b) : HEq (p.subst fun _ x => .var x) p := by
  induction p with
  | edge e => exact .rfl
  | refl a => exact heq_refl (Tm.subst_var _)
  | fstBeta a b => exact heq_fstBeta (Tm.subst_var _) (Tm.subst_var _)
  | sndBeta a b => exact heq_sndBeta (Tm.subst_var _) (Tm.subst_var _)
  | pairEta a => exact heq_pairEta (Tm.subst_var _)
  | beta b a h => exact heq_beta (by
      rw [Sub.lift_var, Tm.subst_var]) (Tm.subst_var _) (Tm.subst_var _) _ _
  | eta f h => exact heq_eta (Tm.subst_var _) (Tm.subst_var _) _ _
  | symm p ih => exact heq_symm (Tm.subst_var _) (Tm.subst_var _) ih
  | trans p q ih ih' =>
      exact heq_trans (Tm.subst_var _) (Tm.subst_var _) (Tm.subst_var _) ih ih'
  | pair p q ih ih' =>
      exact heq_pair (Tm.subst_var _) (Tm.subst_var _) (Tm.subst_var _) (Tm.subst_var _) ih ih'
  | fst p ih => exact heq_fst (Tm.subst_var _) (Tm.subst_var _) ih
  | snd p ih => exact heq_snd (Tm.subst_var _) (Tm.subst_var _) ih
  | lam p ih =>
      rw [← Sub.lift_var] at ih
      refine heq_lam ?_ ?_ ih <;> rw [Sub.lift_var, Tm.subst_var]
  | app p q ih ih' =>
      exact heq_app (Tm.subst_var _) (Tm.subst_var _) (Tm.subst_var _) (Tm.subst_var _) ih ih'

theorem subst_wk_inst {a b : Tm G Γ A} (p : PathTm a b) (u : Tm G Γ B) :
    HEq ((p.ren wk).subst (inst u)) p :=
  (p.subst_ren wk (inst u)).trans p.subst_var

end PathTm

/-! ### The action of a term on paths -/

theorem Tm.act_heq (t : Tm G Γ A) {σ σ' τ τ' : Sub G Γ Δ} (hσ : σ = σ') (hτ : τ = τ')
    {q : SubPath σ τ} {q' : SubPath σ' τ'} (h : ∀ A x, HEq (q A x) (q' A x)) :
    HEq (t.act q) (t.act q') := by
  subst hσ hτ
  have : q = q' := funext fun A => funext fun x => eq_of_heq (h A x)
  subst this; rfl

theorem Tm.act_ren (t : Tm G Γ A) : ∀ {Δ Θ : Ctx} {σ τ : Sub G Γ Δ} (q : SubPath σ τ)
    (ρ : Ren Δ Θ), HEq ((t.act q).ren ρ) (t.act fun A x => (q A x).ren ρ) := by
  induction t with
  | var x => exact fun _ _ => .rfl
  | vertex v => exact fun _ _ => .rfl
  | pair a b ih ih' =>
      exact fun q ρ => heq_pair (Tm.ren_subst _ _ _) (Tm.ren_subst _ _ _) (Tm.ren_subst _ _ _)
        (Tm.ren_subst _ _ _) (ih q ρ) (ih' q ρ)
  | fst a ih => exact fun q ρ => heq_fst (Tm.ren_subst _ _ _) (Tm.ren_subst _ _ _) (ih q ρ)
  | snd a ih => exact fun q ρ => heq_snd (Tm.ren_subst _ _ _) (Tm.ren_subst _ _ _) (ih q ρ)
  | lam b ih =>
      intro Δ Θ σ τ q ρ
      refine heq_lam ?_ ?_ ((ih q.lift ρ.lift).trans
        (b.act_heq (Sub.ren_lift σ ρ) (Sub.ren_lift τ ρ) fun C x => ?_))
      · rw [Tm.ren_subst, Sub.ren_lift]
      · rw [Tm.ren_subst, Sub.ren_lift]
      · cases x with
        | zero => rfl
        | succ x => exact ((q _ x).ren_ren wk ρ.lift).trans ((q _ x).ren_ren ρ wk).symm
  | app f a ih ih' =>
      exact fun q ρ => heq_app (Tm.ren_subst _ _ _) (Tm.ren_subst _ _ _) (Tm.ren_subst _ _ _)
        (Tm.ren_subst _ _ _) (ih q ρ) (ih' q ρ)

theorem Tm.act_subst (t : Tm G Γ A) : ∀ {Δ Θ : Ctx} {σ τ : Sub G Γ Δ} (q : SubPath σ τ)
    (ς : Sub G Δ Θ), HEq ((t.act q).subst ς) (t.act fun A x => (q A x).subst ς) := by
  induction t with
  | var x => exact fun _ _ => .rfl
  | vertex v => exact fun _ _ => .rfl
  | pair a b ih ih' =>
      exact fun q ς => heq_pair (Tm.subst_subst _ _ _) (Tm.subst_subst _ _ _)
        (Tm.subst_subst _ _ _) (Tm.subst_subst _ _ _) (ih q ς) (ih' q ς)
  | fst a ih => exact fun q ς => heq_fst (Tm.subst_subst _ _ _) (Tm.subst_subst _ _ _) (ih q ς)
  | snd a ih => exact fun q ς => heq_snd (Tm.subst_subst _ _ _) (Tm.subst_subst _ _ _) (ih q ς)
  | lam b ih =>
      intro Δ Θ σ τ q ς
      refine heq_lam ?_ ?_ ((ih q.lift ς.lift).trans
        (b.act_heq (Sub.lift_subst σ ς) (Sub.lift_subst τ ς) fun C x => ?_))
      · rw [Tm.subst_subst, Sub.lift_subst]
      · rw [Tm.subst_subst, Sub.lift_subst]
      · cases x with
        | zero => rfl
        | succ x => exact ((q _ x).subst_ren wk ς.lift).trans ((q _ x).ren_subst ς wk).symm
  | app f a ih ih' =>
      exact fun q ς => heq_app (Tm.subst_subst _ _ _) (Tm.subst_subst _ _ _)
        (Tm.subst_subst _ _ _) (Tm.subst_subst _ _ _) (ih q ς) (ih' q ς)

theorem Tm.ren_act (t : Tm G Γ A) : ∀ {Δ Θ : Ctx} (ρ : Ren Γ Δ) {σ τ : Sub G Δ Θ}
    (q : SubPath σ τ), HEq ((t.ren ρ).act q) (t.act fun A x => q A (ρ A x)) := by
  induction t with
  | var x => exact fun _ _ _ _ => .rfl
  | vertex v => exact fun _ _ _ _ => .rfl
  | pair a b ih ih' =>
      exact fun ρ _ _ q => heq_pair (Tm.subst_ren _ _ _) (Tm.subst_ren _ _ _)
        (Tm.subst_ren _ _ _) (Tm.subst_ren _ _ _) (ih ρ q) (ih' ρ q)
  | fst a ih => exact fun ρ _ _ q => heq_fst (Tm.subst_ren _ _ _) (Tm.subst_ren _ _ _) (ih ρ q)
  | snd a ih => exact fun ρ _ _ q => heq_snd (Tm.subst_ren _ _ _) (Tm.subst_ren _ _ _) (ih ρ q)
  | lam b ih =>
      intro Δ Θ ρ σ τ q
      refine heq_lam ?_ ?_ ((ih ρ.lift q.lift).trans
        (b.act_heq (Sub.lift_ren ρ σ) (Sub.lift_ren ρ τ) fun C x => ?_))
      · rw [Tm.subst_ren, Sub.lift_ren]
      · rw [Tm.subst_ren, Sub.lift_ren]
      · cases x <;> rfl
  | app f a ih ih' =>
      exact fun ρ _ _ q => heq_app (Tm.subst_ren _ _ _) (Tm.subst_ren _ _ _)
        (Tm.subst_ren _ _ _) (Tm.subst_ren _ _ _) (ih ρ q) (ih' ρ q)

theorem Tm.subst_act (t : Tm G Γ A) : ∀ {Δ Θ : Ctx} (ς : Sub G Γ Δ) {σ τ : Sub G Δ Θ}
    (q : SubPath σ τ), HEq ((t.subst ς).act q) (t.act fun A x => (ς A x).act q) := by
  induction t with
  | var x => exact fun _ _ _ _ => .rfl
  | vertex v => exact fun _ _ _ _ => .rfl
  | pair a b ih ih' =>
      exact fun ς _ _ q => heq_pair (Tm.subst_subst _ _ _) (Tm.subst_subst _ _ _)
        (Tm.subst_subst _ _ _) (Tm.subst_subst _ _ _) (ih ς q) (ih' ς q)
  | fst a ih =>
      exact fun ς _ _ q => heq_fst (Tm.subst_subst _ _ _) (Tm.subst_subst _ _ _) (ih ς q)
  | snd a ih =>
      exact fun ς _ _ q => heq_snd (Tm.subst_subst _ _ _) (Tm.subst_subst _ _ _) (ih ς q)
  | lam b ih =>
      intro Δ Θ ς σ τ q
      refine heq_lam ?_ ?_ ((ih ς.lift q.lift).trans
        (b.act_heq (Sub.lift_subst ς σ) (Sub.lift_subst ς τ) fun C x => ?_))
      · rw [Tm.subst_subst, Sub.lift_subst]
      · rw [Tm.subst_subst, Sub.lift_subst]
      · cases x with
        | zero => rfl
        | succ x => exact ((ς _ x).ren_act wk q.lift).trans ((ς _ x).act_ren q wk).symm
  | app f a ih ih' =>
      exact fun ς _ _ q => heq_app (Tm.subst_subst _ _ _) (Tm.subst_subst _ _ _)
        (Tm.subst_subst _ _ _) (Tm.subst_subst _ _ _) (ih ς q) (ih' ς q)

/-! ## The equations are stable under renaming and substitution -/

namespace PathEq

/-- Equations may be moved along equalities of the end points. -/
theorem of_heq {a a' b b' : Tm G Γ A} (ha : a = a') (hb : b = b') {p q : PathTm a b}
    {p' q' : PathTm a' b'} (hp : HEq p p') (hq : HEq q q') (h : PathEq p q) : PathEq p' q' := by
  subst ha hb; cases hp; cases hq; exact h

/-- The rule `beta`, with the results of the two beta steps given up to an equation. -/
theorem beta' {b b' : Tm G (A :: Γ) B} (p : PathTm b b') (a : Tm G Γ A) {c c' : Tm G Γ B}
    (h : c = b.subst (inst a)) (h' : c' = b'.subst (inst a)) {m : PathTm c c'}
    (hm : HEq (p.subst (inst a)) m) :
    PathEq (p.lam.app (.refl a)) (.conj (.beta b a h) m (PathTm.beta b' a h').symm) := by
  subst h h'; cases hm; exact .beta p a

/-- The rule `beta_act`, with the results given up to an equation. -/
theorem beta_act' (b : Tm G (A :: Γ) B) {a a' : Tm G Γ A} (q : PathTm a a') {c c' : Tm G Γ B}
    (h : c = b.subst (inst a)) (h' : c' = b.subst (inst a')) {m : PathTm c c'}
    (hm : HEq (b.act (instPath q)) m) :
    PathEq ((PathTm.refl (.lam b)).app q) (.conj (.beta b a h) m (PathTm.beta b a' h').symm) := by
  subst h h'; cases hm; exact .beta_act b q

/-- The rule `eta`, with the results given up to an equation. -/
theorem eta' {f f' g g' : Tm G Γ (.arr A B)} (p : PathTm f f')
    (h : g = .lam (.app (f.ren wk) (.var .zero)))
    (h' : g' = .lam (.app (f'.ren wk) (.var .zero))) {m : PathTm g g'}
    (hm : HEq (PathTm.lam ((p.ren wk).app (.refl (.var .zero)))) m) :
    PathEq p (.conj (.eta f h) m (PathTm.eta f' h').symm) := by
  subst h h'; cases hm; exact .eta p

/-- The rule `lam_triangle`, for any presentation of the two steps. -/
theorem lam_triangle' {b : Tm G (A :: Γ) B} {d : Tm G (A :: A :: Γ) B}
    (hd : d = b.ren (Ren.lift wk))
    (h : (Tm.lam (.app (.lam d) (.var .zero)) : Tm G Γ (.arr A B)) =
      .lam (.app ((Tm.lam b).ren wk) (.var .zero)))
    (h' : b = d.subst (inst (.var .zero))) :
    PathEq ((PathTm.eta (.lam b) h).trans (.lam (.beta d (.var .zero) h'))) (.refl (.lam b)) := by
  subst hd; exact .lam_triangle b

/-- Provable equations are stable under renaming. -/
theorem ren {a b : Tm G Γ A} {p q : PathTm a b} (h : PathEq p q) :
    ∀ {Δ : Ctx} (ρ : Ren Γ Δ), PathEq (p.ren ρ) (q.ren ρ) := by
  induction h with
  | rfl p => exact fun _ => .rfl _
  | sym _ ih => exact fun ρ => (ih ρ).sym
  | tr _ _ ih ih' => exact fun ρ => (ih ρ).tr (ih' ρ)
  | symm_congr _ ih => exact fun ρ => .symm_congr (ih ρ)
  | trans_congr _ _ ih ih' => exact fun ρ => .trans_congr (ih ρ) (ih' ρ)
  | pair_congr _ _ ih ih' => exact fun ρ => .pair_congr (ih ρ) (ih' ρ)
  | fst_congr _ ih => exact fun ρ => .fst_congr (ih ρ)
  | snd_congr _ ih => exact fun ρ => .snd_congr (ih ρ)
  | lam_congr _ ih => exact fun ρ => .lam_congr (ih ρ.lift)
  | app_congr _ _ ih ih' => exact fun ρ => .app_congr (ih ρ) (ih' ρ)
  | assoc p q r => exact fun _ => .assoc _ _ _
  | refl_trans p => exact fun _ => .refl_trans _
  | trans_refl p => exact fun _ => .trans_refl _
  | trans_symm p => exact fun _ => .trans_symm _
  | symm_trans p => exact fun _ => .symm_trans _
  | pair_trans p p' q q' => exact fun _ => .pair_trans _ _ _ _
  | fst_trans p p' => exact fun _ => .fst_trans _ _
  | snd_trans p p' => exact fun _ => .snd_trans _ _
  | lam_trans p p' => exact fun _ => .lam_trans _ _
  | app_trans p p' q q' => exact fun _ => .app_trans _ _ _ _
  | pair_triangle a b => exact fun _ => .pair_triangle _ _
  | lam_triangle b =>
      intro Δ ρ
      refine .lam_triangle' ?_ _ _
      simp only [Tm.ren_ren, Ren.lift_comp]
      rfl
  | fst_beta p q => exact fun _ => .fst_beta _ _
  | snd_beta p q => exact fun _ => .snd_beta _ _
  | pair_eta p => exact fun _ => .pair_eta _
  | beta p a =>
      intro Δ ρ
      refine .beta' (p.ren ρ.lift) (a.ren ρ) _ _ ?_
      refine (p.subst_ren ρ.lift (inst (a.ren ρ))).trans
        (HEq.trans ?_ (p.ren_subst (inst a) ρ).symm)
      have e : (fun C x => inst (a.ren ρ) C (ρ.lift C x)) = fun C x => (inst a C x).ren ρ := by
        funext C x; cases x <;> rfl
      rw [e]
  | beta_act b q =>
      intro Δ ρ
      refine .beta_act' (b.ren ρ.lift) (q.ren ρ) _ _ ?_
      refine (b.ren_act ρ.lift (instPath (q.ren ρ))).trans
        ((b.act_heq ?_ ?_ ?_).trans (b.act_ren (instPath q) ρ).symm)
      · funext C x; cases x <;> rfl
      · funext C x; cases x <;> rfl
      · intro C x; cases x <;> rfl
  | @eta Γ A B f f' p =>
      intro Δ ρ
      refine .eta' (p.ren ρ) _ _ ?_
      have e : ∀ t : Tm G Γ (.arr A B), (t.ren ρ).ren wk = (t.ren (wk (B := A))).ren ρ.lift :=
        fun t => by
        simp only [Tm.ren_ren]; rfl
      have k : HEq ((p.ren ρ).ren wk) ((p.ren wk).ren ρ.lift) :=
        (p.ren_ren ρ (wk (B := A))).trans (p.ren_ren (wk (B := A)) (ρ.lift (B := A))).symm
      exact heq_lam (congrArg (Tm.app · _) (e _)) (congrArg (Tm.app · _) (e _))
        (heq_app (e _) (e _) (Eq.refl _) (Eq.refl _) k HEq.rfl)

end PathEq

/-! ### Unit laws

Each term former commutes with composition, so its value at reflexivity is
idempotent, and an idempotent in a groupoid is an identity.  No rule is needed
for this. -/

namespace PathEq

theorem of_idem {a : Tm G Γ A} {p : PathTm a a} (h : PathEq p (p.trans p)) :
    PathEq p (.refl a) :=
  (PathEq.refl_trans p).sym.tr <| (PathEq.trans_congr (PathEq.symm_trans p).sym (.rfl p)).tr <|
    (PathEq.assoc _ _ _).tr <| (PathEq.trans_congr (.rfl _) h.sym).tr (.symm_trans p)

theorem pair_refl (a : Tm G Γ A) (b : Tm G Γ B) :
    PathEq ((PathTm.refl a).pair (.refl b)) (.refl (.pair a b)) :=
  of_idem <| (PathEq.pair_congr (PathEq.refl_trans _).sym (PathEq.refl_trans _).sym).tr
    (.pair_trans _ _ _ _)

theorem fst_refl (a : Tm G Γ (.prod A B)) : PathEq (PathTm.refl a).fst (.refl a.fst) :=
  of_idem <| (PathEq.fst_congr (PathEq.refl_trans _).sym).tr (.fst_trans _ _)

theorem snd_refl (a : Tm G Γ (.prod A B)) : PathEq (PathTm.refl a).snd (.refl a.snd) :=
  of_idem <| (PathEq.snd_congr (PathEq.refl_trans _).sym).tr (.snd_trans _ _)

theorem lam_refl (b : Tm G (A :: Γ) B) : PathEq (PathTm.refl b).lam (.refl (.lam b)) :=
  of_idem <| (PathEq.lam_congr (PathEq.refl_trans _).sym).tr (.lam_trans _ _)

theorem app_refl (f : Tm G Γ (.arr A B)) (a : Tm G Γ A) :
    PathEq ((PathTm.refl f).app (.refl a)) (.refl (.app f a)) :=
  of_idem <| (PathEq.app_congr (PathEq.refl_trans _).sym (PathEq.refl_trans _).sym).tr
    (.app_trans _ _ _ _)

end PathEq

/-- A term sends reflexivity to reflexivity. -/
theorem Tm.act_refl (t : Tm G Γ A) : ∀ {Δ : Ctx} (σ : Sub G Γ Δ),
    PathEq (t.act fun A x => .refl (σ A x)) (.refl (t.subst σ)) := by
  induction t with
  | var x => exact fun _ => .rfl _
  | vertex v => exact fun _ => .rfl _
  | pair a b ih ih' => exact fun σ => .tr (.pair_congr (ih σ) (ih' σ)) (.pair_refl _ _)
  | fst a ih => exact fun σ => .tr (.fst_congr (ih σ)) (.fst_refl _)
  | snd a ih => exact fun σ => .tr (.snd_congr (ih σ)) (.snd_refl _)
  | @lam Γ C D b ih =>
      intro Δ σ
      have e : SubPath.lift (B := C) (fun A x => PathTm.refl (σ A x)) =
          fun A x => PathTm.refl (σ.lift (B := C) A x) := by
        funext A x; cases x <;> rfl
      simp only [Tm.act, e]
      exact .tr (.lam_congr (ih σ.lift)) (.lam_refl _)
  | app f a ih ih' => exact fun σ => .tr (.app_congr (ih σ) (ih' σ)) (.app_refl _ _)

/-- The action of a term respects provable equations. -/
theorem Tm.act_congr (t : Tm G Γ A) : ∀ {Δ : Ctx} {σ τ : Sub G Γ Δ} {q q' : SubPath σ τ},
    (∀ A x, PathEq (q A x) (q' A x)) → PathEq (t.act q) (t.act q') := by
  induction t with
  | var x => exact fun h => h _ x
  | vertex v => exact fun _ => .rfl _
  | pair a b ih ih' => exact fun h => .pair_congr (ih h) (ih' h)
  | fst a ih => exact fun h => .fst_congr (ih h)
  | snd a ih => exact fun h => .snd_congr (ih h)
  | app f a ih ih' => exact fun h => .app_congr (ih h) (ih' h)
  | lam b ih =>
      refine fun h => .lam_congr (ih fun A x => ?_)
      cases x with
      | zero => exact .rfl _
      | succ x => exact (h _ x).ren wk

/-- `p` and `q` are provably equal once their end points are identified. -/
def PathEqOver {a b a' b' : Tm G Γ A} (p : PathTm a b) (q : PathTm a' b') : Prop :=
  ∃ r : PathTm a' b', HEq p r ∧ PathEq r q

namespace PathEqOver

theorem of_heq_left {a b a' b' c d : Tm G Γ A} {p : PathTm a b} {q : PathTm a' b'}
    {p' : PathTm c d} (h : PathEqOver p q) (e : HEq p p') (hc : a = c) (hd : b = d) :
    PathEqOver p' q := by
  subst hc hd; cases e; exact h

theorem of_heq_right {a b a' b' c d : Tm G Γ A} {p : PathTm a b} {q : PathTm a' b'}
    {q' : PathTm c d} (h : PathEqOver p q) (e : HEq q q') (hc : a' = c) (hd : b' = d) :
    PathEqOver p q' := by
  subst hc hd; cases e; exact h

theorem act (t : Tm G Γ A) {σ σ' τ τ' : Sub G Γ Δ} (hσ : σ = σ') (hτ : τ = τ')
    {q : SubPath σ τ} {q' : SubPath σ' τ'} (h : ∀ A x, PathEqOver (q A x) (q' A x)) :
    PathEqOver (t.act q) (t.act q') := by
  subst hσ hτ
  refine ⟨_, .rfl, t.act_congr fun A x => ?_⟩
  obtain ⟨r, hr, e⟩ := h A x
  cases hr; exact e

/-- Moving along a path of a variable that `s` does not mention does nothing. -/
theorem act_wk (s : Tm G Γ A) {u u' : Tm G Γ B} (q : PathTm u u') :
    PathEqOver ((s.ren wk).act (instPath q)) (.refl s) := by
  have h : HEq ((s.ren wk).act (instPath q)) (s.act fun A x => .refl (.var x)) :=
    s.ren_act wk (instPath q)
  have e := s.subst_var
  have k := s.act_refl fun _ x => .var x
  revert h k
  generalize (s.act fun A x => PathTm.refl (.var x)) = r
  revert r
  rw [e]
  exact fun r h k => ⟨r, h, k⟩

end PathEqOver

namespace PathEq

/-- Provable equations are stable under substitution of points. -/
theorem subst {a b : Tm G Γ A} {p q : PathTm a b} (h : PathEq p q) :
    ∀ {Δ : Ctx} (σ : Sub G Γ Δ), PathEq (p.subst σ) (q.subst σ) := by
  induction h with
  | rfl p => exact fun _ => .rfl _
  | sym _ ih => exact fun σ => (ih σ).sym
  | tr _ _ ih ih' => exact fun σ => (ih σ).tr (ih' σ)
  | symm_congr _ ih => exact fun σ => .symm_congr (ih σ)
  | trans_congr _ _ ih ih' => exact fun σ => .trans_congr (ih σ) (ih' σ)
  | pair_congr _ _ ih ih' => exact fun σ => .pair_congr (ih σ) (ih' σ)
  | fst_congr _ ih => exact fun σ => .fst_congr (ih σ)
  | snd_congr _ ih => exact fun σ => .snd_congr (ih σ)
  | lam_congr _ ih => exact fun σ => .lam_congr (ih σ.lift)
  | app_congr _ _ ih ih' => exact fun σ => .app_congr (ih σ) (ih' σ)
  | assoc p q r => exact fun _ => .assoc _ _ _
  | refl_trans p => exact fun _ => .refl_trans _
  | trans_refl p => exact fun _ => .trans_refl _
  | trans_symm p => exact fun _ => .trans_symm _
  | symm_trans p => exact fun _ => .symm_trans _
  | pair_trans p p' q q' => exact fun _ => .pair_trans _ _ _ _
  | fst_trans p p' => exact fun _ => .fst_trans _ _
  | snd_trans p p' => exact fun _ => .snd_trans _ _
  | lam_trans p p' => exact fun _ => .lam_trans _ _
  | app_trans p p' q q' => exact fun _ => .app_trans _ _ _ _
  | pair_triangle a b => exact fun _ => .pair_triangle _ _
  | lam_triangle b =>
      intro Δ σ
      refine .lam_triangle' ?_ _ _
      simp only [Tm.subst_ren, Tm.ren_subst, Sub.lift_ren, Sub.ren_lift]
      rfl
  | fst_beta p q => exact fun _ => .fst_beta _ _
  | snd_beta p q => exact fun _ => .snd_beta _ _
  | pair_eta p => exact fun _ => .pair_eta _
  | beta p a =>
      intro Δ σ
      refine .beta' (p.subst σ.lift) (a.subst σ) _ _ ?_
      refine (p.subst_subst σ.lift (inst (a.subst σ))).trans
        (HEq.trans ?_ (p.subst_subst (inst a) σ).symm)
      have e : (fun C x => (σ.lift C x).subst (inst (a.subst σ))) =
          fun C x => (inst a C x).subst σ := by
        funext C x
        cases x with
        | zero => rfl
        | succ x => exact Tm.subst_wk_inst _ _
      rw [e]
  | @beta_act Γ A B b a a' q =>
      intro Δ σ
      have e : ∀ u : Tm G Γ A, (fun C x => (σ.lift C x).subst (inst (u.subst σ))) =
          fun C x => (inst u C x).subst σ := fun u => by
        funext C x
        cases x with
        | zero => rfl
        | succ x => exact Tm.subst_wk_inst _ _
      have h : PathEqOver (b.act fun C x => (σ.lift C x).act (instPath (q.subst σ)))
          (b.act fun C x => (instPath q C x).subst σ) := by
        refine .act b (e a) (e a') fun C x => ?_
        cases x with
        | zero => exact ⟨_, .rfl, .rfl _⟩
        | succ x => exact .act_wk (σ _ x) (q.subst σ)
      obtain ⟨r, hr, k⟩ := (h.of_heq_left (b.subst_act σ.lift _).symm
          (Tm.subst_subst _ _ _).symm (Tm.subst_subst _ _ _).symm).of_heq_right
        (b.act_subst (instPath q) σ).symm (Tm.subst_subst _ _ _).symm (Tm.subst_subst _ _ _).symm
      exact (PathEq.beta_act' (b.subst σ.lift) (q.subst σ) _ _ hr).tr
        (.trans_congr (.rfl _) (.trans_congr k (.rfl _)))
  | @eta Γ A B f f' p =>
      intro Δ σ
      refine .eta' (p.subst σ) _ _ ?_
      have e : ∀ t : Tm G Γ (.arr A B), (t.subst σ).ren wk = (t.ren (wk (B := A))).subst σ.lift :=
        fun t => by
        simp only [Tm.ren_subst, Tm.subst_ren]; rfl
      have k : HEq ((p.subst σ).ren wk) ((p.ren wk).subst σ.lift) :=
        (p.ren_subst σ (wk (B := A))).trans (p.subst_ren (wk (B := A)) (σ.lift (B := A))).symm
      exact heq_lam (congrArg (Tm.app · _) (e _)) (congrArg (Tm.app · _) (e _))
        (heq_app (e _) (e _) (Eq.refl _) (Eq.refl _) k HEq.rfl)

end PathEq

/-- Substituting after a beta step, or before it.  The two terms are computed
separately, and the lift on the right cannot be dropped. -/
noncomputable def substInstPath (t : Tm G (B :: Γ) A) (u : Tm G Γ B) (σ : Sub G Γ Δ) :
    Path ((t.subst (inst u)).subst σ) ((t.subst σ.lift).subst (inst (u.subst σ))) :=
  Path.stepChain (t.subst_inst u σ)

end ComputationalPaths.TypedPath
