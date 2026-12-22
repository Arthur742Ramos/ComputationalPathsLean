import ComputationalPaths.Path.TypeTheory.TypedPath.Faithful

/-!
# No new loops

`embed_full`: every closed path term between two vertices, however it uses
products and functions, equals an embedded base path.  With faithfulness this
gives `baseEquivTyped`: base paths up to the groupoid laws are the same as
closed typed paths up to `PathEq`.

The proof is a logical relation.  A closed path at base type is *good* if it is
an embedded base path up to computation of its ends; at a product, if both
projections are good; at a function type, if it sends good paths to good paths.
Every term sends good arguments to good results (`act_good`, `subst_good`), so
every closed path term is good.

The statement is about closed terms.  Nothing is claimed here about paths in a
nonempty context or about loops at function types.
-/

namespace ComputationalPaths.TypedPath

universe u

variable {G : Graph.{u}} {Γ Δ Θ : Ctx} {A B : Ty}

/-! ## Substitution lemmas for path terms

The ends of the two sides agree by the lemmas for points, so the statements use
heterogeneous equality. -/

section HEq

variable {a a' b b' c c' : Tm G Γ A}

theorem heq_conv (ha : a = a') (hb : b = b') (h : Conv a b) (h' : Conv a' b') :
    HEq (PathTm.conv h) (PathTm.conv h') := by
  subst ha hb; rfl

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
  | conv h => exact fun _ _ => heq_conv (Tm.ren_ren _ _ _) (Tm.ren_ren _ _ _) _ _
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
  | conv h => exact fun _ _ => heq_conv (Tm.subst_ren _ _ _) (Tm.subst_ren _ _ _) _ _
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
  | conv h => exact fun _ _ => heq_conv (Tm.ren_subst _ _ _) (Tm.ren_subst _ _ _) _ _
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
  | conv h => exact fun _ _ => heq_conv (Tm.subst_subst _ _ _) (Tm.subst_subst _ _ _) _ _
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
  | conv h => exact heq_conv (Tm.subst_var _) (Tm.subst_var _) _ _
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

/-- A term sends reflexivity to reflexivity. -/
theorem Tm.act_refl (t : Tm G Γ A) : ∀ {Δ : Ctx} (σ : Sub G Γ Δ),
    PathEq (t.act fun A x => .refl (σ A x)) (.refl (t.subst σ)) := by
  induction t with
  | var x => exact fun _ => .rfl _
  | vertex v => exact fun _ => .rfl _
  | pair a b ih ih' => exact fun σ => .tr (.pair_congr (ih σ) (ih' σ)) (.pair_conv _ _)
  | fst a ih => exact fun σ => .tr (.fst_congr (ih σ)) (.fst_conv _)
  | snd a ih => exact fun σ => .tr (.snd_congr (ih σ)) (.snd_conv _)
  | @lam Γ C D b ih =>
      intro Δ σ
      have e : SubPath.lift (B := C) (fun A x => PathTm.refl (σ A x)) =
          fun A x => PathTm.refl (σ.lift (B := C) A x) := by
        funext A x; cases x <;> rfl
      simp only [Tm.act, e]
      exact .tr (.lam_congr (ih σ.lift)) (.lam_conv _)
  | app f a ih ih' => exact fun σ => .tr (.app_congr (ih σ) (ih' σ)) (.app_conv _ _)

/-! ## Derived equations -/

namespace PathEq

theorem inv_unique {a b : Tm G Γ A} {p : PathTm a b} {q : PathTm b a}
    (h : PathEq (p.trans q) (.refl a)) : PathEq p q.symm :=
  (PathEq.trans_refl p).sym.tr <|
    (PathEq.trans_congr (.rfl p) (PathEq.trans_symm q).sym).tr <|
      (PathEq.assoc p q q.symm).sym.tr <|
        (PathEq.trans_congr h (.rfl _)).tr (.refl_trans _)

theorem conj_refl {a b : Tm G Γ A} (p : PathTm a b) (h : Conv a a) (h' : Conv b b) :
    PathEq (.conj h p h') p :=
  (PathEq.refl_trans _).tr (.trans_refl _)

theorem conj_congr {a a' b b' : Tm G Γ A} {p q : PathTm a' b'} (h : Conv a a') (h' : Conv b' b)
    (e : PathEq p q) : PathEq (.conj h p h') (.conj h q h') :=
  .trans_congr (.rfl _) (.trans_congr e (.rfl _))

theorem conj_conj {a a' a'' b b' b'' : Tm G Γ A} (p : PathTm a'' b'') (h : Conv a a')
    (k : Conv a' a'') (k' : Conv b'' b') (h' : Conv b' b) :
    PathEq (.conj h (.conj k p k') h') (.conj (h.trans k) p (k'.trans h')) :=
  (PathEq.trans_congr (.rfl _) ((PathEq.assoc _ _ _).tr
    (.trans_congr (.rfl _) ((PathEq.assoc _ _ _).tr
      (.trans_congr (.rfl _) (.conv_trans _ _)))))).tr <|
    (PathEq.assoc _ _ _).sym.tr (.trans_congr (.conv_trans _ _) (.rfl _))

theorem conj_trans {a a' b c c' m : Tm G Γ A} (p : PathTm a' m) (q : PathTm m c')
    (h : Conv a a') (k : Conv m b) (k' : Conv b m) (h' : Conv c' c) :
    PathEq ((PathTm.conj h p k).trans (.conj k' q h')) (.conj h (p.trans q) h') :=
  have mid : PathEq ((PathTm.conv k).trans (.conj k' q h')) (q.trans (.conv h')) :=
    (PathEq.assoc _ _ _).sym.tr <|
      (PathEq.trans_congr (.conv_trans _ _) (.rfl _)).tr (.refl_trans _)
  (PathEq.assoc _ _ _).tr <| .trans_congr (.rfl _) <|
    (PathEq.assoc _ _ _).tr <| (PathEq.trans_congr (.rfl _) mid).tr (PathEq.assoc _ _ _).sym

theorem conj_symm {a a' b b' : Tm G Γ A} (p : PathTm a' b') (h : Conv a a') (h' : Conv b' b) :
    PathEq (PathTm.conj h p h').symm (.conj h'.symm p.symm h.symm) :=
  .sym <| inv_unique <| (conj_trans _ _ _ _ _ _).tr <|
    (conj_congr _ _ (.symm_trans p)).tr <|
      (PathEq.trans_congr (.rfl _) (.refl_trans _)).tr (.conv_trans _ _)

theorem fst_conj {a a' b b' : Tm G Γ (.prod A B)} (p : PathTm a' b') (h : Conv a a')
    (h' : Conv b' b) : PathEq (PathTm.conj h p h').fst (.conj h.fst p.fst h'.fst) :=
  (PathEq.fst_trans _ _).tr <| .trans_congr (.fst_conv _) <|
    (PathEq.fst_trans _ _).tr <| .trans_congr (.rfl _) (.fst_conv _)

theorem snd_conj {a a' b b' : Tm G Γ (.prod A B)} (p : PathTm a' b') (h : Conv a a')
    (h' : Conv b' b) : PathEq (PathTm.conj h p h').snd (.conj h.snd p.snd h'.snd) :=
  (PathEq.snd_trans _ _).tr <| .trans_congr (.snd_conv _) <|
    (PathEq.snd_trans _ _).tr <| .trans_congr (.rfl _) (.snd_conv _)

theorem app_conj {f f' g g' : Tm G Γ (.arr A B)} {a b : Tm G Γ A} (p : PathTm f' g')
    (h : Conv f f') (h' : Conv g' g) (q : PathTm a b) :
    PathEq ((PathTm.conj h p h').app q)
      (.conj (h.app (.refl a)) (p.app q) (h'.app (.refl b))) :=
  (PathEq.app_congr (.rfl _) (conj_refl q (.refl a) (.refl b)).sym).tr <|
    (PathEq.app_trans _ _ _ _).tr <| .trans_congr (.app_conv _ _) <|
      (PathEq.app_trans _ _ _ _).tr <| .trans_congr (.rfl _) (.app_conv _ _)

theorem fst_symm {a b : Tm G Γ (.prod A B)} (p : PathTm a b) : PathEq p.symm.fst p.fst.symm :=
  inv_unique <| (PathEq.fst_trans _ _).sym.tr <|
    (PathEq.fst_congr (.symm_trans p)).tr (.fst_conv _)

theorem snd_symm {a b : Tm G Γ (.prod A B)} (p : PathTm a b) : PathEq p.symm.snd p.snd.symm :=
  inv_unique <| (PathEq.snd_trans _ _).sym.tr <|
    (PathEq.snd_congr (.symm_trans p)).tr (.snd_conv _)

theorem app_symm {f g : Tm G Γ (.arr A B)} {a b : Tm G Γ A} (p : PathTm f g) (q : PathTm a b) :
    PathEq (p.symm.app q) (p.app q.symm).symm :=
  inv_unique <| (PathEq.app_trans _ _ _ _).sym.tr <|
    (PathEq.app_congr (.symm_trans p) (.trans_symm q)).tr (.app_conv _ _)

/-- Apply a path of functions at the source, then move the argument. -/
theorem app_split {f g : Tm G Γ (.arr A B)} {a b : Tm G Γ A} (p : PathTm f g) (q : PathTm a b) :
    PathEq (p.app q) ((p.app (.refl a)).trans ((PathTm.refl g).app q)) :=
  (PathEq.app_congr (PathEq.trans_refl p).sym (PathEq.refl_trans q).sym).tr
    (.app_trans _ _ _ _)

end PathEq

/-! ## Good paths -/

/-- The logical relation on closed path terms. -/
def Good : (A : Ty) → {a b : Tm G [] A} → PathTm a b → Prop
  | .base, a, b, p => ∃ (v w : G.Vertex) (h : Conv a (.vertex v)) (h' : Conv (.vertex w) b)
      (e : BasePath G v w), PathEq p (.conj h (embed e) h')
  | .prod A B, _, _, p => Good A p.fst ∧ Good B p.snd
  | .arr A B, _, _, p => ∀ {u u' : Tm G [] A} (q : PathTm u u'), Good A q → Good B (p.app q)

namespace Good

theorem congr : ∀ {A : Ty} {a b : Tm G [] A} {p q : PathTm a b},
    PathEq p q → Good A p → Good A q
  | .base, _, _, _, _, e, ⟨v, w, h, h', x, hx⟩ => ⟨v, w, h, h', x, e.sym.tr hx⟩
  | .prod _ _, _, _, _, _, e, ⟨h, h'⟩ => ⟨h.congr (.fst_congr e), h'.congr (.snd_congr e)⟩
  | .arr _ _, _, _, _, _, e, h => fun r hr => (h r hr).congr (.app_congr e (.rfl r))

theorem of_heq {a a' b b' : Tm G [] A} (ha : a = a') (hb : b = b') {p : PathTm a b}
    {p' : PathTm a' b'} (e : HEq p p') (h : Good A p) : Good A p' := by
  subst ha hb; cases e; exact h

theorem conj : ∀ {A : Ty} {a a' b b' : Tm G [] A} {p : PathTm a' b'} (h : Conv a a')
    (h' : Conv b' b), Good A p → Good A (.conj h p h')
  | .base, _, _, _, _, _, k, k', ⟨v, w, h, h', x, hx⟩ =>
      ⟨v, w, k.trans h, h'.trans k', x, (PathEq.conj_congr _ _ hx).tr (.conj_conj _ _ _ _ _)⟩
  | .prod _ _, _, _, _, _, _, k, k', ⟨h, h'⟩ =>
      ⟨(h.conj k.fst k'.fst).congr (PathEq.fst_conj _ _ _).sym,
        (h'.conj k.snd k'.snd).congr (PathEq.snd_conj _ _ _).sym⟩
  | .arr _ _, _, _, _, _, _, k, k', h => fun r hr =>
      ((h r hr).conj (k.app (.refl _)) (k'.app (.refl _))).congr (PathEq.app_conj _ _ _ _).sym

theorem symm_trans (A : Ty) :
    (∀ {a b : Tm G [] A} {p : PathTm a b}, Good A p → Good A p.symm) ∧
    (∀ {a b c : Tm G [] A} {p : PathTm a b} {q : PathTm b c},
      Good A p → Good A q → Good A (p.trans q)) := by
  induction A with
  | base =>
      constructor
      · rintro a b p ⟨v, w, h, h', x, hx⟩
        exact ⟨w, v, h'.symm, h.symm, x.symm, (PathEq.symm_congr hx).tr (.conj_symm _ _ _)⟩
      · rintro a b c p q ⟨v, w, h, h', x, hx⟩ ⟨v', w', k, k', y, hy⟩
        obtain rfl : w = v' := vertex_injective (h'.trans k)
        exact ⟨v, w', h, k', x.trans y, (PathEq.trans_congr hx hy).tr (.conj_trans _ _ _ _ _ _)⟩
  | prod A B ihA ihB =>
      exact ⟨fun h => ⟨(ihA.1 h.1).congr (PathEq.fst_symm _).sym,
          (ihB.1 h.2).congr (PathEq.snd_symm _).sym⟩,
        fun h h' => ⟨(ihA.2 h.1 h'.1).congr (PathEq.fst_trans _ _).sym,
          (ihB.2 h.2 h'.2).congr (PathEq.snd_trans _ _).sym⟩⟩
  | arr A B ihA ihB =>
      constructor
      · intro a b p h u u' r hr
        exact (ihB.1 (h r.symm (ihA.1 hr))).congr (PathEq.app_symm _ _).sym
      · intro a b c p q h h' u u' r hr
        have hu : Good A (PathTm.refl u') := (ihA.2 (ihA.1 hr) hr).congr (.symm_trans r)
        exact (ihB.2 (h r hr) (h' _ hu)).congr
          ((PathEq.app_trans _ _ _ _).sym.tr (.app_congr (.rfl _) (.trans_refl r)))

theorem symm {a b : Tm G [] A} {p : PathTm a b} (h : Good A p) : Good A p.symm :=
  (symm_trans A).1 h

theorem trans {a b c : Tm G [] A} {p : PathTm a b} {q : PathTm b c} (h : Good A p)
    (h' : Good A q) : Good A (p.trans q) :=
  (symm_trans A).2 h h'

theorem src {a b : Tm G [] A} {p : PathTm a b} (h : Good A p) : Good A (.refl a) :=
  (h.trans h.symm).congr (.trans_symm p)

theorem tgt {a b : Tm G [] A} {p : PathTm a b} (h : Good A p) : Good A (.refl b) :=
  (h.symm.trans h).congr (.symm_trans p)

theorem refl_vertex (v : G.Vertex) : Good .base (PathTm.refl (.vertex v : Tm G [] .base)) :=
  ⟨v, v, .refl _, .refl _, .refl v, (PathEq.conj_refl _ _ _).sym⟩

theorem pair {a a' : Tm G [] A} {b b' : Tm G [] B} {p : PathTm a a'} {q : PathTm b b'}
    (h : Good A p) (h' : Good B q) : Good (.prod A B) (p.pair q) :=
  ⟨(h.conj _ _).congr (PathEq.fst_beta p q).sym, (h'.conj _ _).congr (PathEq.snd_beta p q).sym⟩

/-- Goodness of an abstraction, from its body at a point and the action of its
target on a path. -/
theorem lam {b b' : Tm G [A] B} {p : PathTm b b'}
    (h : ∀ u : Tm G [] A, Good A (.refl u) → Good B (p.subst (inst u)))
    (h' : ∀ {u u' : Tm G [] A} (r : PathTm u u'), Good A r → Good B (b'.act (instPath r))) :
    Good (.arr A B) p.lam := fun r hr =>
  (((h _ hr.src).conj _ _).congr (PathEq.beta p _).sym |>.trans <|
    ((h' r hr).conj _ _).congr (PathEq.beta_act b' r).sym).congr (PathEq.app_split _ r).sym

end Good

/-- Every point term sends good paths to good paths. -/
theorem act_good (t : Tm G Γ A) : ∀ {σ τ : Sub G Γ []} (q : SubPath σ τ),
    (∀ A x, Good A (q A x)) → Good A (t.act q) := by
  induction t with
  | var x => exact fun q h => h _ x
  | vertex v => exact fun _ _ => .refl_vertex v
  | pair a b ih ih' => exact fun q h => .pair (ih q h) (ih' q h)
  | fst a ih => exact fun q h => (ih q h).1
  | snd a ih => exact fun q h => (ih q h).2
  | app f a ih ih' => exact fun q h => ih q h _ (ih' q h)
  | lam b ih =>
      intro σ τ q h
      refine Good.lam (fun u hu => ?_) (fun {u u'} r hr => ?_)
      · refine Good.of_heq (Tm.subst_subst _ _ _).symm (Tm.subst_subst _ _ _).symm
          (b.act_subst q.lift (inst u)).symm (ih _ fun C x => ?_)
        cases x with
        | zero => exact hu
        | succ x =>
            exact Good.of_heq (Tm.subst_wk_inst _ _).symm (Tm.subst_wk_inst _ _).symm
              ((q _ x).subst_wk_inst u).symm (h _ x)
      · refine Good.of_heq (Tm.subst_subst _ _ _).symm (Tm.subst_subst _ _ _).symm
          (b.subst_act τ.lift (instPath r)).symm (ih _ fun C x => ?_)
        cases x with
        | zero => exact hr
        | succ x =>
            have e := (Tm.subst_var (τ _ x)).symm
            have h₁ : Good _ (PathTm.refl ((τ _ x).subst fun _ y => .var y)) :=
              Good.of_heq e e (heq_conv e e _ _) (h _ x).tgt
            exact Good.of_heq (Tm.subst_ren _ _ _).symm (Tm.subst_ren _ _ _).symm
              ((τ _ x).ren_act wk (instPath r)).symm (h₁.congr ((τ _ x).act_refl _).sym)

/-- Every path term, closed by good points, is good. -/
theorem subst_good {a b : Tm G Γ A} (p : PathTm a b) : ∀ (σ : Sub G Γ []),
    (∀ A x, Good A (.refl (σ A x))) → Good A (p.subst σ) := by
  induction p with
  | edge e => exact fun _ _ => ⟨_, _, .refl _, .refl _, .edge e, (PathEq.conj_refl _ _ _).sym⟩
  | @conv Γ A a b h =>
      intro σ hσ
      have ha : Good A (.refl (a.subst σ)) := (act_good a _ hσ).congr (a.act_refl σ)
      exact (ha.conj (.refl _) (h.subst σ)).congr
        ((PathEq.refl_trans _).tr (.refl_trans _))
  | symm p ih => exact fun σ hσ => (ih σ hσ).symm
  | trans p q ih ih' => exact fun σ hσ => (ih σ hσ).trans (ih' σ hσ)
  | pair p q ih ih' => exact fun σ hσ => .pair (ih σ hσ) (ih' σ hσ)
  | fst p ih => exact fun σ hσ => (ih σ hσ).1
  | snd p ih => exact fun σ hσ => (ih σ hσ).2
  | app p q ih ih' => exact fun σ hσ => ih σ hσ _ (ih' σ hσ)
  | @lam Γ A B b b' p ih =>
      intro σ hσ
      refine Good.lam (fun u hu => ?_) (fun {u u'} r hr => act_good _ _ fun C x => ?_)
      · refine Good.of_heq (Tm.subst_subst _ _ _).symm (Tm.subst_subst _ _ _).symm
          (p.subst_subst σ.lift (inst u)).symm (ih _ fun C x => ?_)
        cases x with
        | zero => exact hu
        | succ x =>
            have e := (Tm.subst_wk_inst (σ _ x) u).symm
            exact Good.of_heq e e (heq_conv e e _ _) (hσ _ x)
      · cases x with
        | zero => exact hr
        | succ x => cases x

/-- Every closed path term is good. -/
theorem closed_good {a b : Tm G [] A} (p : PathTm a b) : Good A p :=
  Good.of_heq (Tm.subst_var a) (Tm.subst_var b) p.subst_var
    (subst_good p _ fun _ x => by cases x)

/-! ## Fullness -/

/-- **No new loops.**  Every closed path term between two vertices equals an
embedded base path. -/
theorem embed_full {v w : G.Vertex}
    (p : PathTm (G := G) (Γ := []) (.vertex v) (.vertex w)) :
    ∃ e : BasePath G v w, PathEq p (embed e) := by
  obtain ⟨v', w', h, h', e, he⟩ := closed_good p
  obtain rfl := vertex_injective h
  obtain rfl := vertex_injective h'
  exact ⟨e, he.tr (.conj_refl _ _ _)⟩

/-- Every closed point of base type computes to exactly one vertex, so there
are no new base points either. -/
theorem closed_base_point (a : Tm G [] .base) :
    ∃ v : G.Vertex, Conv a (.vertex v) ∧ ∀ w, Conv a (.vertex w) → w = v := by
  obtain ⟨v, _, h, _⟩ := closed_good (PathTm.refl a)
  exact ⟨v, h, fun w h' => vertex_injective (h'.symm.trans h)⟩

/-! ## The two theorems together -/

/-- Closed typed paths between two vertices, up to `PathEq`. -/
def TypedClass (G : Graph.{u}) (v w : G.Vertex) : Type u :=
  Quotient (α := PathTm (G := G) (Γ := []) (.vertex v) (.vertex w)) ⟨PathEq, .rfl, .sym, .tr⟩

/-- The class of a typed path. -/
def TypedClass.mk {v w : G.Vertex} (p : PathTm (G := G) (Γ := []) (.vertex v) (.vertex w)) :
    TypedClass G v w :=
  Quotient.mk _ p

/-- Composition of typed classes. -/
def TypedClass.trans {v w x : G.Vertex} :
    TypedClass G v w → TypedClass G w x → TypedClass G v x :=
  Quotient.lift₂ (fun p q => .mk (p.trans q))
    fun _ _ _ _ h h' => Quotient.sound (.trans_congr h h')

/-- The embedding on classes. -/
def embedClass {v w : G.Vertex} : BaseClass G v w → TypedClass G v w :=
  Quotient.lift (fun p => .mk (embed p)) fun _ _ h => Quotient.sound (embed_congr h)

theorem embedClass_trans {v w x : G.Vertex} (p : BaseClass G v w) (q : BaseClass G w x) :
    embedClass (p.trans q) = (embedClass p).trans (embedClass q) := by
  induction p using Quotient.ind
  induction q using Quotient.ind
  rfl

theorem embedClass_injective {v w : G.Vertex} {p q : BaseClass G v w}
    (h : embedClass p = embedClass q) : p = q := by
  induction p using Quotient.ind
  induction q using Quotient.ind
  exact Quotient.sound (embed_faithful (Quotient.exact h))

theorem embedClass_surjective {v w : G.Vertex} (p : TypedClass G v w) :
    ∃ e, embedClass e = p := by
  induction p using Quotient.ind with | _ p =>
  obtain ⟨e, he⟩ := embed_full p
  exact ⟨e.cls, Quotient.sound he.sym⟩

/-- **Conservativity and fullness.**  Base paths up to the groupoid laws are the
closed typed paths up to `PathEq`.  At `v = w` this compares the loops at `v`,
and by `embedClass_trans` it respects composition. -/
noncomputable def baseEquivTyped (G : Graph.{u}) (v w : G.Vertex) :
    Path.SimpleEquiv (BaseClass G v w) (TypedClass G v w) where
  toFun := embedClass
  invFun p := (embedClass_surjective p).choose
  left_inv p := embedClass_injective (embedClass_surjective (embedClass p)).choose_spec
  right_inv p := (embedClass_surjective p).choose_spec

/-! ## A loop that goes through a function -/

/-- Send the circle's loop through `fun x => (x, x).2` applied to a vertex, and
move the ends back to the vertex. -/
def detour : PathTm (G := circle) (Γ := []) (.vertex ()) (.vertex ()) :=
  let f : Tm circle [] (.arr .base .base) := .lam (.snd (.pair (.var .zero) (.var .zero)))
  have h : Conv (.app f (.vertex ())) (.vertex ()) := (Conv.beta _ _).trans (.snd_beta _ _)
  .conj h.symm ((PathTm.refl f).app (.edge ())) h

/-- The detour is the loop itself. -/
theorem detour_eq : PathEq detour (embed circleLoop) :=
  (PathEq.conj_congr _ _ (.beta_act _ _)).tr <| (PathEq.conj_conj _ _ _ _ _).tr <|
    (PathEq.conj_congr _ _ (.snd_beta _ _)).tr <| (PathEq.conj_conj _ _ _ _ _).tr
      (.conj_refl _ _ _)

/-- Any base path that `embed_full` may return for the detour winds once. -/
noncomputable def detourWinding {e : BasePath circle () ()} (h : PathEq detour (embed e)) :
    Path (winding e) 1 :=
  Path.stepChain (winding_eq (embed_faithful (h.sym.tr detour_eq)))

end ComputationalPaths.TypedPath
