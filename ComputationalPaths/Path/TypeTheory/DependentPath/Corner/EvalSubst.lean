/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.EvalStage

/-!
# Values are stable under substitution

* `Ev.map`: if the values of a substitution fit the environment, then the substituted expression
  has the same value.
* `Ev.ren`, `Ev.wk`, `Ev.subst`: renaming, weakening and substitution.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
open TypedPath
variable {K L M N : St} {G : Graph.{u}} {S : Families.{u} G} {I : Interp.{u, v} G}

theorem isB_subst {k : Kind} (A : Exp S k) (h : k = .ty) (σ : Nat → Tm S) :
    isB (A.subst σ) = isB A := by
  subst h; cases A <;> rfl

theorem isPB_subst (A : Exp S .ty) (σ : Nat → Tm S) : isPB (A.subst σ) = isPB A := by
  cases A with
  | id A a b => exact isB_subst A rfl σ
  | _ => rfl

/-- Extended environments, for a relation between environments along a substitution. -/
structure Lifts (R : {K : St} → Env.{w} K → Env.{w} K → (Nat → Tm S) → Prop) : Prop where
  sub : ∀ {K L : St} {ρ' ρ : Env K} {σ} (f : L → K), R ρ' ρ σ → R (ρ'.sub f) (ρ.sub f) σ
  cons : ∀ {K : St} {ρ' ρ : Env K} {σ} (v : Dv K), R ρ' ρ σ →
    R (cons v ρ') (cons v ρ) (lift σ)

set_option maxHeartbeats 1000000 in
/-- **Values are stable under substitution**, for a relation with values for the variables. -/
theorem Ev.map {R : {K : St} → Env.{v + 1} K → Env.{v + 1} K → (Nat → Tm S) → Prop} (hR : Lifts R)
    (hv : ∀ {K : St} {ρ' ρ : Env K} {σ}, R ρ' ρ σ → ∀ i, Ev (k := .tm) I ρ (σ i) (ρ' i))
    {k : Kind} {ρ' : Env.{v + 1} K} {t : Exp S k} {v : Val K k} (h : Ev I ρ' t v) :
    ∀ {ρ : Env K} {σ : Nat → Tm S}, R ρ' ρ σ → Ev I ρ (t.subst σ) v := by
  induction h with
  | base => intro ρ σ r; exact .base
  | fam => intro ρ σ r; exact .fam
  | sig _ _ iA iB =>
    intro ρ σ r; exact .sig (iA r) fun f u => iB f u (hR.cons _ (hR.sub f r))
  | pi _ _ iA iB =>
    intro ρ σ r; exact .pi (iA r) fun f u => iB f u (hR.cons _ (hR.sub f r))
  | id _ _ _ iA ia ib => intro ρ σ r; exact .id (iA r) (ia r) (ib r)
  | univ => intro ρ σ r; exact .univ
  | el _ ia => intro ρ σ r; exact .el (ia r)
  | var => intro ρ σ r; exact hv r _
  | vertex => intro ρ σ r; exact .vertex
  | point => intro ρ σ r; exact .point
  | edge => intro ρ σ r; exact .edge
  | rel c _ _ e ip iq =>
    intro ρ σ r
    have i := ip r; have j := iq r
    rw [quote_subst] at i j
    exact .rel c i j e
  | over => intro ρ σ r; exact .over
  | refl _ ia => intro ρ σ r; exact .refl (ia r)
  | pair _ _ _ ia iB ib =>
    intro ρ σ r; exact .pair (ia r) (fun f u => iB f u (hR.cons _ (hR.sub f r))) (ib r)
  | fst _ i => intro ρ σ r; exact .fst (i r)
  | snd _ i => intro ρ σ r; exact .snd (i r)
  | J _ _ _ ip iC id =>
    intro ρ σ r; exact .J (ip r) (iC (hR.cons _ (hR.cons _ (hR.sub pr r)))) (id r)
  | fstBeta _ ia => intro ρ σ r; exact .fstBeta (ia r)
  | sndBeta _ ib => intro ρ σ r; exact .sndBeta (ib r)
  | jBeta _ ib => intro ρ σ r; exact .jBeta (ib r)
  | @pairEta _ _ A B _ _ e _ i =>
    intro ρ σ r
    have j := i r
    rw [Tm.obsBeta_subst, Tm.pairVars_subst] at j
    exact .pairEta (by rw [isPB_subst, isB_subst B rfl]; exact e) j
  | pairEtaT _ i =>
    intro ρ σ r
    have j := i r
    rw [Tm.obsBeta_subst, Tm.pairVars_subst] at j
    exact .pairEtaT j
  | triangle _ i => intro ρ σ r; exact .triangle (i r)
  | lam _ _ iA ib =>
    intro ρ σ r; exact .lam (iA r) fun f u => ib f u (hR.cons _ (hR.sub f r))
  | app _ _ ih ia => intro ρ σ r; exact .app (ih r) (ia r)
  | lamBeta _ _ ia ib => intro ρ σ r; exact .lamBeta (ia r) (ib (hR.cons _ r))
  | @fnExt _ _ _ B _ _ _ _ _ _ _ _ e _ _ _ i i' ih =>
    intro ρ σ r; exact .fnExt (by rw [isPB_subst]; exact e) (i r) (i' r) (ih r)
  | fnExtT _ _ _ i i' ih => intro ρ σ r; exact .fnExtT (i r) (i' r) (ih r)
  | fnExtBeta e _ i =>
    intro ρ σ r; exact .fnExtBeta (by rw [isB_subst _ rfl]; exact e) (i r)
  | fnExtBetaT _ e i => intro ρ σ r; exact .fnExtBetaT (i r) e
  | fnExtRefl _ i => intro ρ σ r; exact .fnExtRefl (i r)
  | @fnExtEta _ _ _ B _ _ _ _ _ _ _ _ _ _ e _ h i =>
    intro ρ σ r; exact .fnExtEta (by rw [isB_subst B rfl]; exact e) (i r) h
  | fnExtEtaT _ h i => intro ρ σ r; exact .fnExtEtaT (i r) h
  | @fnExtTriangle _ _ _ B _ _ _ _ _ _ _ _ _ _ e _ _ i j =>
    intro ρ σ r; exact .fnExtTriangle (by rw [isB_subst B rfl]; exact e) (i r) (j r)
  | fnExtTriangleT _ _ i j => intro ρ σ r; exact .fnExtTriangleT (i r) (j r)
  | fnExtReflTriangle _ i => intro ρ σ r; exact .fnExtReflTriangle (i r)
  | code h _ i => intro ρ σ r; exact .code h (i r)
  | pack h _ i => intro ρ σ r; exact .pack h (i r)
  | unpack h _ _ i j => intro ρ σ r; exact .unpack h (i r) (j r)
  | unpackPack _ i => intro ρ σ r; exact .unpackPack (i r)
  | packUnpack e _ i =>
    intro ρ σ r; exact .packUnpack (by rw [isPB_subst]; exact e) (i r)
  | packUnpackT h _ _ _ i j k => intro ρ σ r; exact .packUnpackT h (i r) (j r) (k r)
  | codeTriangle _ i => intro ρ σ r; exact .codeTriangle (i r)
  | ua _ _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ i₆ =>
    intro ρ σ r; exact .ua (i₁ r) (i₂ r) (i₃ r) (i₄ r) (i₅ r) (i₆ r)
  | uaBeta _ _ _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ i₆ i₇ =>
    intro ρ σ r; exact .uaBeta (i₁ r) (i₂ r) (i₃ r) (i₄ r) (i₅ r) (i₆ r) (i₇ r)
  | nat => intro ρ σ r; exact .nat
  | zero => intro ρ σ r; exact .zero
  | succ _ i => intro ρ σ r; exact .succ (i r)
  | natRec v _ _ _ i iz is =>
    intro ρ σ r; exact .natRec v (i r) (iz r) fun j h => is j h (hR.cons _ (hR.cons _ r))
  | zeroBeta _ i => intro ρ σ r; exact .zeroBeta (i r)
  | succBeta _ i => intro ρ σ r; exact .succBeta (i r)
  | split _ _ is ic =>
    intro ρ σ r; exact .split (is r) (ic (hR.cons _ (hR.cons _ r)))
  | splitBeta _ i => intro ρ σ r; exact .splitBeta (i r)

/-- Values are stable under renaming. -/
theorem Ev.ren {k : Kind} {ρ : Env.{v + 1} K} {t : Exp S k} {v : Val K k} (r : Nat → Nat)
    (h : Ev I (fun i => ρ (r i)) t v) : Ev I ρ (t.ren r) v := by
  rw [Exp.ren_eq_subst]
  refine Ev.map (R := fun {K} ρ' ρ σ => ∃ r : Nat → Nat, σ = (fun i => .var (r i)) ∧ ρ' =
      fun i => ρ (r i))
    ⟨?_, ?_⟩ ?_ h ⟨r, rfl, rfl⟩
  · rintro K L _ ρ _ f ⟨r, rfl, rfl⟩; exact ⟨r, rfl, rfl⟩
  · rintro K _ ρ _ v ⟨r, rfl, rfl⟩
    exact ⟨liftRen r, Exp.lift_var_comp r, by funext i; cases i <;> rfl⟩
  · rintro K _ ρ _ ⟨r, rfl, rfl⟩ i; exact .var

theorem Ev.wk {k : Kind} {ρ : Env.{v + 1} K} {t : Exp S k} {v : Val K k} (x : Dv K)
    (h : Ev I ρ t v) : Ev I (cons x ρ) t.wk v := Ev.ren Nat.succ h

/-- **Values are stable under substitution.** -/
theorem Ev.subst {k : Kind} {ρ ρ' : Env.{v + 1} K} {σ : Nat → Tm S} {t : Exp S k} {v : Val K k}
    (hσ : ∀ i, Ev (k := .tm) I ρ (σ i) (ρ' i)) (h : Ev I ρ' t v) : Ev I ρ (t.subst σ) v := by
  refine Ev.map (R := fun {K} ρ' ρ σ => ∀ i, Ev (k := .tm) I ρ (σ i) (ρ' i)) ⟨?_, ?_⟩
    (fun r => r) h hσ
  · exact fun f r i => (r i).sub f
  · intro K ρ' ρ σ v r i
    cases i with
    | zero => exact .var
    | succ i => exact (r i).wk v

end ComputationalPaths.DependentPath.Corner
