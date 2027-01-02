/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.CanonicalNumbers
import ComputationalPaths.Path.TypeTheory.DependentPath.Functions
import ComputationalPaths.Path.TypeTheory.DependentPath.SplitTyping

/-!
# Numbers without a universe

Without a universe, every closed number has a path to a numeral **in every calculus**
(`hasNumerals_of_not_universe`).  Neither the triangle rule for pairs nor the value rule for
extensionality is needed.

The proof gives each type a predicate on its closed terms, by recursion on the form of the type
(`Canon`). A number is good if it has a path to a numeral. A pair is good if its components are,
and a function if it sends good points to good points. Every point of the base, of a family and of
an identity type is good. Since all computation rules are points of identity types, there is
nothing to check for them. What has to be checked is that the predicates pass along paths
(`CanonMoves`).

This uses that substitution keeps the form of a type.  For the elements `el a` of a point of a
universe it does not, and there the rules matter (`hasNumerals_iff`).

* `hasNumerals_iff_of_numbers`: the exact condition, with a universe or without it.
-/

-- Lean 4.37's sparse matcher depends on choice through core bitwise arithmetic.
-- Use ordinary constructor splitting to retain constructive axiom dependencies.
set_option backward.match.sparseCases false

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-! ## Canon points -/

/-- **The good closed points of a type** `A` whose variables have the values `σ`. -/
def Canon (R : Relations G) : {k : Kind} → Exp S k → (Nat → Tm S) → Tm S → Prop
  | _, .nat, _, t => ∃ n, Connected R [] .nat t (numeral S n)
  | _, .sig A B, σ, t => Canon R A σ (.fst t) ∧ Canon R B (cons (.fst t) σ) (.snd t)
  | _, .pi A B, σ, t => ∀ a, Derivable R (tm [] a (A.subst σ)) → Canon R A σ a →
      Canon R B (cons a σ) (.app t a)
  | _, _, _, _ => True

private theorem canon_term (e : Tm S) (σ : Nat → Tm S) (t : Tm S) : Canon R e σ t := by
  cases e <;> trivial

theorem Canon.subst_iff {k : Kind} {A : Exp S k} {τ σ : Nat → Tm S} {t : Tm S} :
    Canon R (A.subst τ) σ t ↔ Canon R A (fun i => (τ i).subst σ) t := by
  have e : ∀ (τ σ : Nat → Tm S) (x : Tm S), (fun i => (lift τ i).subst (cons x σ)) =
      cons x fun i => (τ i).subst σ := by
    intro τ σ x
    funext i
    cases i with
    | zero => rfl
    | succ i => exact wk_subst_cons _ _ _
  induction A generalizing τ σ t with
  | nat => exact Iff.rfl
  | sig A B iA iB => simp only [Exp.subst, Canon, iA, iB, e]
  | pi A B iA iB => simp only [Exp.subst, Canon, iA, iB, e, Exp.subst_subst]
  | var i => exact ⟨fun _ => trivial, fun _ => canon_term _ _ _⟩
  | _ => exact Iff.rfl

theorem Canon.wk_iff {k : Kind} {A : Exp S k} {σ : Nat → Tm S} {x t : Tm S} :
    Canon R A.wk (cons x σ) t ↔ Canon R A σ t := by
  rw [Exp.wk, Exp.ren_eq_subst, Canon.subst_iff]; exact Iff.rfl

theorem Canon.inst_iff {k : Kind} {A : Exp S k} {σ : Nat → Tm S} {a t : Tm S} :
    Canon R (A.subst (inst a)) σ t ↔ Canon R A (cons (a.subst σ) σ) t := by
  rw [Canon.subst_iff, show (fun i => (inst a i).subst σ) = cons (a.subst σ) σ by
    funext i; cases i <;> rfl]

theorem Canon.inst₂_iff {k : Kind} {A : Exp S k} {σ : Nat → Tm S} {b p t : Tm S} :
    Canon R (A.subst (inst₂ b p)) σ t ↔ Canon R A (cons (p.subst σ) (cons (b.subst σ) σ)) t := by
  rw [Canon.subst_iff, show (fun i => (inst₂ b p i).subst σ) =
    cons (p.subst σ) (cons (b.subst σ) σ) by funext i; rcases i with _ | _ | i <;> rfl]

/-! ## Canon points move along paths -/

/-- The predicate for the type `C` passes along paths: let `g` be a term over the end `y` of a path
`q` that starts at `a`.  If its value at `(a, refl a)` is good, so is its value at `(b, p)`. -/
def CanonMoves (R : Relations G) (C : Ty S) : Prop :=
  ∀ ⦃Γ : World S R⦄, Derivable R (ty Γ.ctx C) → ∀ ⦃A : Ty S⦄ ⦃a b p g : Tm S⦄
    (h : (World.closed S R).Has a A) (hp : (World.closed S R).Has p (.id A a b))
    (σ : Hom ((World.closed S R).path h) Γ), ((World.closed S R).path h).Has g (C.subst σ.sub) →
    Canon R C (σ.comp (.base h)).sub (g.subst (Hom.base h).sub) →
    Canon R C (σ.comp (.at h hp)).sub (g.subst (Hom.at h hp).sub)

namespace CanonMoves

variable {C A : Ty S} {Γ : World S R} {a b p g s t : Tm S}

/-- A point connected to a good point is good. -/
theorem connected (H : CanonMoves R C) (hC : Derivable R (ty Γ.ctx C))
    (σ : Hom (World.closed S R) Γ) (e : Connected R [] (C.subst σ.sub) s t)
    (hs : Canon R C σ.sub s) : Canon R C σ.sub t := by
  obtain ⟨p, hp⟩ := e
  have hp : (World.closed S R).Has p (.id (C.subst σ.sub) s t) := hp
  have h : (World.closed S R).Has s (C.subst σ.sub) := hp.regular.2.id_inv.2.1
  have := H hC h hp (σ.comp (.back h)) (g := .var 1)
    (by rw [Hom.subst_comp, Hom.subst_back]; exact Hom.end_ok h)
  rw [World.Hom.assoc, World.Hom.assoc] at this
  have e₁ : (Hom.back h).comp (.base h) = .id _ := rfl
  have e₂ : (Hom.back h).comp (.at h hp) = .id _ := rfl
  rw [e₁, e₂, Hom.comp_id] at this
  exact this hs

/-- Canon points move back along paths. -/
theorem back (H : CanonMoves R C) (hC : Derivable R (ty Γ.ctx C)) (h : (World.closed S R).Has a A)
    (hp : (World.closed S R).Has p (.id A a b)) (σ : Hom ((World.closed S R).path h) Γ)
    (hg : ((World.closed S R).path h).Has g (C.subst σ.sub))
    (k : Canon R C (σ.comp (.at h hp)).sub (g.subst (Hom.at h hp).sub)) :
    Canon R C (σ.comp (.base h)).sub (g.subst (Hom.base h).sub) := by
  refine Hom.chain h (fun θ => Canon R C (σ.comp θ).sub (g.subst θ.sub)) (fun h' hp' m k => ?_) hp k
  have hg' : ((World.closed S R).path h').Has (g.subst m.sub) (C.subst (σ.comp m).sub) := by
    rw [Hom.subst_comp]; exact hg.sub m
  have := H hC h' hp' (σ.comp m) hg'
  simp only [← Hom.subst_comp, World.Hom.assoc] at this
  exact this k

end CanonMoves

/-- One more variable, with the value `x`. -/
def World.Hom.extend {Δ Γ : World S R} (σ : Hom Δ Γ) {X : Ty S} (hX : Derivable R (ty Γ.ctx X))
    {x : Tm S} (hx : Δ.Has x (X.subst σ.sub)) : Hom Δ (Γ.more hX) := ⟨cons x σ.sub, σ.ok.cons hx⟩

theorem World.Hom.extend_comp {Δ Δ' Γ : World S R} (σ : Hom Δ Γ) {X : Ty S}
    (hX : Derivable R (ty Γ.ctx X)) {x : Tm S} (hx : Δ.Has x (X.subst σ.sub)) (θ : Hom Δ' Δ) :
    ((σ.extend hX hx).comp θ).sub = cons (x.subst θ.sub) (σ.comp θ).sub := by
  funext i; cases i <;> rfl

/-- Move the value of the last variable along a path. -/
theorem CanonMoves.last {Y : Ty S} (H : CanonMoves R Y) {Γ : World S R} {X : Ty S}
    (hX : Derivable R (ty Γ.ctx X)) (hY : Derivable R (ty (X :: Γ.ctx) Y))
    (ρ : Hom (World.closed S R) Γ) {t x y : Tm S}
    (ht : Derivable R (tm [X.subst ρ.sub] t (Y.subst (lift ρ.sub))))
    (e : Connected R [] (X.subst ρ.sub) x y) (k : Canon R Y (cons x ρ.sub) (t.subst (inst x))) :
    Canon R Y (cons y ρ.sub) (t.subst (inst y)) := by
  obtain ⟨q, hq⟩ := e
  have hq : (World.closed S R).Has q (.id (X.subst ρ.sub) x y) := hq
  have h : (World.closed S R).Has x (X.subst ρ.sub) := hq.regular.2.id_inv.2.1
  have hv : (World.path _ h).Has (.var 1) (X.subst (ρ.comp (.back h)).sub) := by
    rw [Hom.subst_comp, Hom.subst_back]; exact Hom.end_ok h
  have hg : (World.path _ h).Has t.wk (Y.subst ((ρ.comp (.back h)).extend hX hv).sub) := by
    have := ht.wk_tm (World.path _ h).ok
    rwa [show (Y.subst (lift ρ.sub)).wk =
      Y.subst ((ρ.comp (.back h)).extend hX hv).sub from ?_] at this
    rw [Exp.wk, Exp.ren_subst]
    refine Exp.subst_congr _ ?_
    rintro (_ | i)
    · rfl
    · exact (Hom.subst_back _ h).symm
  have := H (Γ := Γ.more hX) hY h hq _ hg
  have e₁ : ∀ {b p : Tm S} (hp : (World.closed S R).Has p (.id (X.subst ρ.sub) x b)),
      (((ρ.comp (.back h)).extend hX hv).comp (.at h hp)).sub = cons b ρ.sub := by
    intro b p hp
    rw [Hom.extend_comp, World.Hom.assoc, Hom.back_at, Hom.comp_id]; rfl
  have e₂ : ∀ {b p : Tm S} (hp : (World.closed S R).Has p (.id (X.subst ρ.sub) x b)),
      t.wk.subst (Hom.at h hp).sub = t.subst (inst b) := fun _ => wk_subst_inst₂ _ _ _
  rw [Hom.base, e₁, e₁, e₂, e₂] at this
  exact this k

-- Generalize over the expression index so Lean can use the structural recursor.
private abbrev CanonMovesAt (R : Relations G) : {k : Kind} → Exp S k → Prop
  | .ty, C => CanonMoves R C
  | .tm, _ => True

private theorem canonMovesAt : ∀ {k : Kind} (C : Exp S k), CanonMovesAt R C
  | .tm, _ => trivial
  | .ty, .base | .ty, .fam _ _ | .ty, .id _ _ _ | .ty, .univ | .ty, .el _ =>
      fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  | .ty, .nat => by
      intro Γ hC A a b p g h hp σ hg ⟨n, k⟩
      have hN : S.Numbers := by cases hC; assumption
      refine ⟨n, ?_⟩
      have := Connected.along hp h hg (.numeral hN (World.path _ h).ok n) (by
        rw [numeral_subst]; exact k)
      rwa [numeral_subst] at this
  | .ty, .sig X Y => by
      intro Γ hC A a b p g h hp σ hg ⟨k, k'⟩
      obtain ⟨hX, hY⟩ := hC.sig_inv
      obtain ⟨hX', hY'⟩ := hg.regular.2.sig_inv
      have h₁ := Derivable.fst hX' hY' hg
      have iX : CanonMoves R X := canonMovesAt X
      have iY : CanonMoves R Y := canonMovesAt Y
      refine ⟨iX hX h hp σ h₁ k, ?_⟩
      have h₂ := Derivable.snd hX' hY' hg
      rw [lift_subst_inst] at h₂
      have := iY (Γ := Γ.more hX) hY h hp (σ.extend hX h₁) h₂
      rw [Hom.extend_comp, Hom.extend_comp] at this
      exact this k'
  | .ty, .pi X Y => by
      intro Γ hC A a b p g h hp σ hg k x hx kx
      obtain ⟨hF, hX, hY⟩ := hC.pi_inv
      obtain ⟨-, hX', hY'⟩ := hg.regular.2.pi_inv
      -- a term over the path whose value at its end is connected to `x`
      have hx : (World.closed S R).Has x ((X.subst σ.sub).subst (Hom.at h hp).sub) := by
        rw [← Hom.subst_comp]; exact hx
      obtain ⟨z, hz, e⟩ := exists_filler h hX' hp hx
      have hf := (jOver_spec h hX' hz).1
      rw [← jOver_inst₂] at e
      have hv := Derivable.app hF hX' hY' hg hf
      rw [lift_subst_inst] at hv
      have iX : CanonMoves R X := canonMovesAt X
      have iY : CanonMoves R Y := canonMovesAt Y
      have kf : Canon R X (σ.comp (.at h hp)).sub _ :=
        iX.connected hX (σ.comp (.at h hp)) (by rw [Hom.subst_comp]; exact e.flip) kx
      have := iY (Γ := Γ.more hX) hY h hp (σ.extend hX hf) hv
      rw [Hom.extend_comp, Hom.extend_comp] at this
      have kv := this (k _ (by rw [Hom.subst_comp]; exact hf.sub (Hom.base h))
        (iX.back hX h hp σ hf kf))
      -- then the argument moves to `x`
      have hg' := hg.sub (Hom.at h hp)
      rw [← Hom.subst_comp] at hg' e
      obtain ⟨-, hX₁, hY₁⟩ := hg'.regular.2.pi_inv
      have ht := Derivable.app_var hF .nil hX₁ hY₁ hg'
      have e₁ : ∀ x f : Tm S, (Exp.app f.wk (.var 0)).subst (inst x) = .app f x := fun x f => by
        change Exp.app (f.wk.subst (inst x)) x = _
        rw [Exp.wk_inst]
      have := iY.last hX hY (σ.comp (.at h hp)) ht e (by rw [e₁]; exact kv)
      rwa [e₁] at this
termination_by structural _ C => C

theorem canonMoves : ∀ C : Ty S, CanonMoves R C := fun C => canonMovesAt C

/-! ## Every term is good -/

/-- Substitutions by good points give good points. -/
private def Sound (R : Relations G) : Judgement S → Prop
  | .ctx _ => True
  | .ty _ _ => True
  | .tm Γ t A => ∀ σ, SubOk R Γ [] σ → (∀ i B, Lookup Γ i B → Canon R B σ (σ i)) →
      Canon R A σ (t.subst σ)

section Rules

variable {Γ : Ctx S} {A B C : Ty S} {a b d p s x z : Tm S} {σ : Nat → Tm S}

/-- A substitution as a map of worlds. -/
private abbrev toHom (hΓ : Derivable R (ctx Γ)) (h : SubOk R Γ [] σ) :
    Hom (World.closed S R) ⟨Γ, hΓ⟩ := ⟨σ, h⟩

private theorem canon_connected (hA : Derivable R (ty Γ A)) (h : SubOk R Γ [] σ)
    (e : Connected R [] (A.subst σ) a b) (k : Canon R A σ a) : Canon R A σ b :=
  (canonMoves A).connected hA (toHom hA.ctx_of_ty h) e k

/-- Path induction: the result is good exactly when the given term is. -/
private theorem canon_J (hC : Derivable R (ty (pathCtx Γ A a) C)) (ha : Derivable R (tm Γ a A))
    (hp : Derivable R (tm Γ p (.id A a b)))
    (hd : Derivable R (tm Γ d (C.subst (inst₂ a (.refl a))))) (h : SubOk R Γ [] σ) :
    Canon R C (cons (.refl (a.subst σ)) (cons (a.subst σ) σ)) (d.subst σ) ↔
      Canon R C (cons (p.subst σ) (cons (b.subst σ) σ)) ((Exp.J C a d b p).subst σ) := by
  let Δ : World S R := ⟨Γ, ha.regular.1⟩
  let θ : Hom (World.closed S R) Δ := ⟨σ, h⟩
  have ha' : Δ.Has a A := ha
  have h₀ := Has.sub ha' θ
  have h₁ : (World.closed S R).Has (p.subst σ) (.id (A.subst σ) (a.subst σ) (b.subst σ)) :=
    Has.sub (Δ := Δ) hp θ
  let m : Hom (World.path _ h₀) (Δ.path ha') := Hom.over ha' θ h₀ rfl rfl
  have hC₁ : Derivable R (ty (World.path _ h₀).ctx (C.subst m.sub)) :=
    hC.subStable _ _ (World.path _ h₀).ok m.ok
  have e : ∀ {b p : Tm S} (hp : (World.closed S R).Has p (.id (A.subst σ) (a.subst σ) b)),
      (m.comp (.at h₀ hp)).sub = cons p (cons b σ) := fun hp => by
    rw [Hom.over_at]; rfl
  have hd₁ : (World.closed S R).Has (d.subst σ) ((C.subst m.sub).subst (Hom.base h₀).sub) := by
    have := Has.sub (Δ := Δ) hd θ
    rw [← Hom.subst_comp, Hom.base, e]
    rwa [Exp.subst_subst, show (fun i => (inst₂ a (.refl a) i).subst σ) =
      cons (.refl (a.subst σ)) (cons (a.subst σ) σ) by
        funext i; rcases i with _ | _ | i <;> rfl] at this
  obtain ⟨hj, c⟩ := jOver_spec h₀ hC₁ hd₁
  have ej : (jOver (C.subst m.sub) (a.subst σ) (d.subst σ)).subst (Hom.at h₀ h₁).sub =
      (Exp.J C a d b p).subst σ := by
    refine (jOver_inst₂ _ _ _ _ _).trans ?_
    rw [Hom.over_sub]; rfl
  have k₁ := canonMoves C hC h₀ h₁ m hj
  have k₂ := (canonMoves C).back hC h₀ h₁ m hj
  have k₃ := (canonMoves C).connected hC (m.comp (.base h₀)) (by rw [Hom.subst_comp]; exact c)
  have k₄ := (canonMoves C).connected hC (m.comp (.base h₀)) (by rw [Hom.subst_comp]; exact c.flip)
  have e₀ : (m.comp (.base h₀)).sub = cons (.refl (a.subst σ)) (cons (a.subst σ) σ) := e _
  rw [e₀] at k₁ k₂ k₃ k₄
  rw [e] at k₁ k₂
  rw [← ej]
  exact ⟨fun k => k₁ (k₄ k), fun k => k₃ (k₂ k)⟩

/-- Transport: the result is good exactly when the given point is. -/
private theorem canon_transport (hB : Derivable R (ty (A :: Γ) B))
    (hp : Derivable R (tm Γ p (.id A a b))) (hx : Derivable R (tm Γ x (B.subst (inst a))))
    (h : SubOk R Γ [] σ) : Canon R B (cons (a.subst σ) σ) (x.subst σ) ↔
      Canon R B (cons (b.subst σ) σ) ((Tm.transport B a b p x).subst σ) := by
  obtain ⟨hA, ha, -⟩ := hp.regular.2.id_inv
  have := canon_J (hB.wk_ty (.pathCtx hp.regular.1 hA ha)) ha hp (d := x)
    (by rwa [Exp.wk_inst₂]) h
  rwa [Canon.wk_iff, Canon.wk_iff] at this

/-- A closed connection, after substitution. -/
private theorem conn_sub (e : Connected R Γ A s x) (h : SubOk R Γ [] σ) :
    Connected R [] (A.subst σ) (s.subst σ) (x.subst σ) :=
  let ⟨_, h'⟩ := e
  Connected.sub (Δ := ⟨Γ, h'.regular.1⟩) e (toHom h'.regular.1 h)

private theorem env_cons (g : ∀ i B, Lookup Γ i B → Canon R B σ (σ i)) (k : Canon R A σ x) :
    ∀ i B, Lookup (A :: Γ) i B → Canon R B (cons x σ) (cons x σ i) := by
  intro i B l
  cases l with
  | zero => exact Canon.wk_iff.2 k
  | succ l => exact Canon.wk_iff.2 (g _ _ l)

end Rules

private theorem sound (hU : ¬ S.Universe) {j : Judgement S} (h : Derivable R j) : Sound R j := by
  induction h with
  | nil | cons | base | fam | sig | id | pi | univ | el | nat => trivial
  | var _ l => exact fun σ _ g => g _ _ l
  | vertex | point | edge | rel | over | refl | fstBeta | sndBeta | pairEta | jBeta | triangle
  | lamBeta | fnExt | fnExtBeta | fnExtRefl | fnExtEta | fnExtTriangle | fnExtReflTriangle
  | unpackPack | packUnpack | codeTriangle | uaBeta | isSet | zeroBeta | succBeta | splitBeta =>
      exact fun _ _ _ => trivial
  | code t | pack t | unpack t | ua t => exact absurd t hU
  | @pair Γ A B a b hA hB ha hb _ _ ia ib =>
      intro σ h g
      have k := ia σ h g
      have e₁ : Connected R Γ A (.fst (.pair B a b)) a := ⟨_, .fstBeta hA hB ha hb⟩
      have c₁ := conn_sub e₁ h
      refine ⟨canon_connected hA h (Connected.flip (Δ := .closed S R) c₁) k, ?_⟩
      have hs := Derivable.pair hA hB ha hb
      have c₂ := Connected.flip (Δ := .closed S R) (conn_sub ⟨_, .sndBeta hA hB ha hb⟩ h)
      exact (canon_transport hB (.fstBeta hA hB ha hb) (.snd hA hB hs) h).2
        (Canon.inst_iff.1 (canon_connected (.inst_ty hA.ctx_of_ty hB ha) h c₂ (ib σ h g)))
  | fst _ _ _ _ _ is => exact fun σ h g => (is σ h g).1
  | snd _ _ _ _ _ is => exact fun σ h g => Canon.inst_iff.2 (is σ h g).2
  | J _ ha _ hp hC hd _ _ _ _ _ id =>
      exact fun σ h g =>
        Canon.inst₂_iff.2 ((canon_J hC ha hp hd h).1 (Canon.inst₂_iff.1 (id σ h g)))
  | lam t hA hB hb _ _ ib =>
      intro σ h g x hx kx
      have h' := h.cons hx
      have k := ib _ h' (env_cons g kx)
      have hA' := hA.subStable _ _ .nil h
      have hc := Derivable.nil.cons hA'
      have hB' := hB.subStable _ _ hc (h.lift hc)
      have hb' := hb.subStable _ _ hc (h.lift hc)
      have c : Connected R [] _ _ _ := ⟨_, .lamBeta t hA' hB' hb' hx⟩
      rw [lift_subst_inst, lift_subst_inst] at c
      exact canon_connected hB h' (Connected.flip (Δ := .closed S R) c) k
  | app t hA hB _ ha _ _ ih ia =>
      exact fun σ h g => Canon.inst_iff.2 (ih σ h g _ (ha.subStable _ _ .nil h) (ia σ h g))
  | zero t => exact fun σ _ _ => ⟨0, .rfl (.nat t .nil) (.zero t .nil)⟩
  | succ t _ ih =>
      intro σ h g
      obtain ⟨n, e⟩ := ih σ h g
      exact ⟨n + 1, Connected.succ (Δ := .closed S R) t e⟩
  | @natRec Γ C z s n t hC hz hs hn iC iz is i =>
      intro σ h g
      have hΓ := hn.regular.1
      have hNat := Derivable.nat (R := R) t hΓ
      -- the result at a numeral is good
      have key : ∀ k, Canon R C (cons (numeral S k) σ)
          ((Exp.natRec C z s (numeral S k)).subst σ) := by
        intro k
        induction k with
        | zero =>
            have c := Connected.flip (Δ := .closed S R) (conn_sub ⟨_, .zeroBeta t hC hz hs⟩ h)
            exact Canon.inst_iff.1 (canon_connected hz.regular.2 h c (iz σ h g))
        | succ k ih =>
            have hk := Derivable.numeral t hΓ k
            have hr := Derivable.natRec t hC hz hs hk
            have hb := Derivable.succBeta t hC hz hs hk
            have c := Connected.flip (Δ := .closed S R) (conn_sub ⟨_, hb⟩ h)
            have hk' := hk.subStable _ _ .nil h
            have hr' := hr.subStable _ _ .nil h
            have ek := numeral_subst σ k
            have g₁ := env_cons (A := .nat) g (x := numeral S k) ⟨k, .self (Δ := .closed S R)
              (.numeral t .nil k)⟩
            have o₁ := h.cons (A := .nat) (a := numeral S k) (.numeral t .nil k)
            rw [Derivable.inst_subst, ek, lift_subst_inst] at hr'
            have ks := is _ (o₁.cons hr') (env_cons g₁ ih)
            have := canon_connected (hb.regular.2.id_inv.1) h c (by
              rw [Canon.inst_iff]
              rw [Ty.atSucc, Canon.subst_iff] at ks
              have e₁ : (s.subst (inst₂ (numeral S k) (.natRec C z s (numeral S k)))).subst σ =
                  s.subst (cons ((Exp.natRec C z s (numeral S k)).subst σ)
                    (cons (numeral S k) σ)) := by
                rw [Exp.subst_subst]
                refine Exp.subst_congr _ ?_
                rintro (_ | _ | i)
                · rfl
                · exact ek
                · rfl
              have e₂ : (fun i => (succSub S i).subst
                  (cons ((Exp.natRec C z s (numeral S k)).subst σ) (cons (numeral S k) σ))) =
                  cons ((Exp.succ (numeral S k)).subst σ) σ := by
                funext i
                cases i with
                | zero => exact (congrArg Exp.succ ek).symm
                | succ i => rfl
              rw [e₁, ← e₂]
              exact ks)
            have := Canon.inst_iff.1 this
            rwa [show (Exp.succ (numeral S k)).subst σ = numeral S (k + 1) from
              congrArg Exp.succ ek] at this
      -- the number has a path to a numeral, and the result moves along it
      obtain ⟨k, e⟩ := i σ h g
      have hc := Derivable.nil.cons (.nat (R := R) t .nil)
      have hC' := hC.subStable _ _ hc (h.lift (A := .nat) hc)
      have hz' := hz.subStable _ _ .nil h
      have hs' := hs.subStable _ _ (hc.cons hC') ((h.lift (A := .nat) hc).lift (hc.cons hC'))
      rw [Derivable.inst_subst] at hz'
      rw [Ty.atSucc_subst] at hs'
      have := (canonMoves C).last (Γ := ⟨Γ, hΓ⟩) (X := .nat) hNat hC (toHom hΓ h)
        (.recFn t hC' hz' hs')
        (Connected.flip (Δ := .closed S R) e) (by
          have := key k
          simp only [Exp.subst, numeral_subst] at this
          rw [recFn_inst]; exact this)
      rw [recFn_inst] at this
      exact Canon.inst_iff.2 this
  | @split Γ A B C c s hP hA hB hC hc hs _ _ _ ic is =>
      intro σ h g
      have hΓ := hs.regular.1
      have hZ := Derivable.sig hA hB
      have hf := Derivable.fst hA hB hs
      have hn := Derivable.snd hA hB hs
      -- the result at the pair of the projections is good
      have k := is σ h g
      have hf' := hf.subStable _ _ .nil h
      have hn' := hn.subStable _ _ .nil h
      rw [Derivable.inst_subst, lift_subst_inst] at hn'
      have k₀ := ic _ ((h.cons hf').cons hn') (env_cons (env_cons g k.1) k.2)
      have k₁ : Canon R (C.subst (inst (Tm.eta B s))) σ ((Tm.at₂ c (.fst s) (.snd s)).subst σ) := by
        rw [Canon.inst_iff, Tm.at₂, Exp.subst_subst]
        rw [Exp.atPair, Canon.subst_iff] at k₀
        have e₁ : (fun i => (cons (Tm.pairVars B) (fun i => .var (i + 2)) i).subst
            (cons ((Exp.snd s).subst σ) (cons ((Exp.fst s).subst σ) σ))) =
              cons ((Tm.eta B s).subst σ) σ := by
          funext i
          cases i with
          | zero =>
              refine congrArg (fun t => Exp.pair t _ _) ?_
              rw [Exp.ren_ren, Exp.subst_ren]
              refine Exp.subst_congr _ ?_
              rintro (_ | i) <;> rfl
          | succ i => rfl
        rw [e₁] at k₀
        refine Eq.mp (congrArg _ (Exp.subst_congr _ ?_)) k₀
        rintro (_ | _ | i) <;> rfl
      have hβ := Derivable.splitBeta hP hA hB hC hc hf hn
      have k₂ := Canon.inst_iff.1 (canon_connected hβ.regular.2.id_inv.1 h
        (Connected.flip (Δ := .closed S R) (conn_sub ⟨_, hβ⟩ h)) k₁)
      -- and it moves along the eta step
      have e := conn_sub ⟨_, .pairEta hA hB hs⟩ h
      have hv := Derivable.splitAtVar hP hA hB hC hc
      have hcZ := Derivable.nil.cons (hZ.subStable _ _ .nil h)
      have hv' := hv.subStable _ _ hcZ (h.lift hcZ)
      have e₂ : ∀ t : Tm S, ((Tm.splitAtVar A B C c).subst (lift σ)).subst (inst (t.subst σ)) =
          (Exp.split A B C c t).subst σ := fun t => by
        rw [← Derivable.inst_subst, Tm.splitAtVar_inst]
      have := (canonMoves C).last (Γ := ⟨Γ, hΓ⟩) hZ hC (toHom hΓ h) hv' e
        (by rw [e₂]; exact k₂)
      rw [e₂] at this
      exact Canon.inst_iff.2 this

/-! ## Canonicity -/

/-- **Canonicity without a universe.**  In every calculus without a universe, every closed number
has a path to a numeral. -/
theorem hasNumerals_of_not_universe (hU : ¬ S.Universe) (R : Relations G) : HasNumerals R S := by
  intro t h
  have := sound hU h .var (.id .nil) (fun _ _ l => nomatch l)
  rwa [t.subst_var] at this

/-- **When canonicity holds.**  In a calculus with numbers, every closed number has a path to a
numeral if and only if the calculus has no universe, or has the triangle rule for pairs and, if it
has functions, one of the two value rules for extensionality. -/
theorem hasNumerals_iff_of_numbers (hN : S.Numbers) :
    HasNumerals R S ↔ (S.Universe → S.Coherent) := by
  refine ⟨fun h hU => (hasNumerals_iff hN hU).1 h, fun h => ?_⟩
  by_cases hU : S.Universe
  · exact (h hU).hasNumerals R
  · exact hasNumerals_of_not_universe hU R

end ComputationalPaths.DependentPath
