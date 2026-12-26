/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.WorldWitness

/-!
# Witnesses lift along paths

**A witness at `(a, refl a)` comes from exactly one witness over `Δ.path a`**, for types of
every form (`Lifts.all`).  Base types and pairs are in `WorldWitness.lean`, and this file has
the functions (`Lifts.fn`) and the universe (`Lifts.univ`).

A witness `φ` of a function over `Δ` has to give values in every world over `Δ.path a`.  Such
a world names an end `b` with a path from `a`, and an argument `c` at this end.  Four steps
lead from there to a value of `φ`:

1. `c` is the end of a path `k` from a transport `ĉ[b, p]`, so its witness comes from a
   witness at the start of `k`;
2. `ĉ[b, p]` is `ĉ` at the end of a path, so its witness comes from a witness of `ĉ`, which
   at `(a, refl a)` is over `Δ` (`Back`);
3. the value of `φ` there has one lift to `ĉ`;
4. the value at `(b, p)` has one lift along `k`, and the end of `k` is the point `c`
   (`Forth`).

The transport and the path `k` come from one universal case (`exists_universal_filler`), so
the steps commute strictly with maps of worlds.  `points_ind` is the matching induction: a
property of points that moves along paths holds everywhere if it holds over `Δ`.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ Δ' Δ'' : World S R} {A X Y : Ty S} {a c f : Tm S} {s t : Form}

/-! ## A filler that commutes with substitution -/

/-- The point of `Δ.path a` under `ρ`, moved back to `(a, refl a)`. -/
abbrev startSub (a : Tm S) (ρ : Nat → Tm S) : Nat → Tm S :=
  cons (.refl (a.subst fun i => ρ (i + 2))) (cons (a.subst fun i => ρ (i + 2)) fun i => ρ (i + 2))

/-- The transport of `z` from `(a, refl a)` to `ρ`. -/
abbrev alongSub (X : Ty S) (a z : Tm S) (ρ : Nat → Tm S) : Tm S :=
  .J (X.subst (lift (lift fun i => ρ (i + 2)))) (a.subst fun i => ρ (i + 2)) z (ρ 1) (ρ 0)

/-- **One filler for all worlds.**  There are terms `z` and `k` over `Δ.path a` with one more
variable `c : X`, such that `k` is a path from the transport of `z` to `c`. -/
theorem exists_universal_filler (h : Δ.Has a A) (hX : Derivable R (ty (Δ.path h).ctx X)) :
    ∃ z k : Tm S, ∀ {Δ' : World S R} (ρ : Hom Δ' (Δ.path h)) {c : Tm S},
      Δ'.Has c (X.subst ρ.sub) →
      Δ'.Has (z.subst (cons c ρ.sub)) (X.subst (startSub a ρ.sub)) ∧
      Δ'.Has (k.subst (cons c ρ.sub)) (.id (X.subst ρ.sub)
        (alongSub X a (z.subst (cons c ρ.sub)) ρ.sub) c) := by
  let U : World S R := ⟨X :: (Δ.path h).ctx, (Δ.path h).ok.cons hX⟩
  let π : Hom U (Δ.path h) := ⟨fun i => .var (i + 1), fun i B l => by
    have := Derivable.var (R := R) U.ok (.succ (B := X) l)
    rwa [Exp.wk, Exp.ren_eq_subst] at this⟩
  have eπ : X.wk = X.subst π.sub := Exp.ren_eq_subst _ _
  have hc : U.Has (.var 0) (X.subst π.sub) := eπ ▸ .var U.ok .zero
  obtain ⟨hp, ep⟩ := Hom.eq_pt h π
  have h₀ := h.sub ((Hom.back h).comp π)
  let m := Hom.over h ((Hom.back h).comp π) h₀ rfl rfl
  have em : m.comp (Hom.at h₀ hp) = π := (Hom.over_at h _ h₀ rfl rfl hp).trans ep.symm
  have hB : Derivable R (ty (U.path h₀).ctx (X.subst m.sub)) := hX.subStable _ _ (U.path h₀).ok m.ok
  rw [← em, Hom.subst_comp] at hc
  obtain ⟨z, hz, k, hk⟩ := exists_filler h₀ hB hp hc
  rw [← Hom.subst_comp, em] at hk
  rw [← Hom.subst_comp] at hz
  refine ⟨z, k, fun {Δ'} ρ {c} hc' => ?_⟩
  let κ : Hom Δ' U := ⟨cons c ρ.sub, ρ.ok.cons hc'⟩
  have hz' : Δ'.Has _ _ := Has.sub hz κ
  have hk' : Δ'.Has _ _ := Has.sub hk κ
  rw [← Hom.subst_comp] at hz'
  constructor
  · rwa [show ((m.comp (Hom.base h₀)).comp κ).sub = startSub a ρ.sub from ?_] at hz'
    funext i
    rcases i with _ | _ | i
    · change Exp.refl ((a.subst _).subst _) = Exp.refl _
      rw [Exp.subst_subst]; rfl
    · change (a.subst _).subst _ = _
      rw [Exp.subst_subst]; rfl
    · rfl
  · have e₁ : (X.subst π.sub).subst κ.sub = X.subst ρ.sub := by rw [Exp.subst_subst]; rfl
    have e₂ : (X.subst m.sub).subst (lift (lift κ.sub)) =
        X.subst (lift (lift fun i => ρ.sub (i + 2))) := by
      rw [Hom.over_sub, Exp.subst_subst]
      congr 1; funext i; rcases i with _ | _ | i <;> rfl
    have e₃ : (a.subst ((Hom.back h).comp π).sub).subst κ.sub =
        a.subst fun i => ρ.sub (i + 2) := by rw [Exp.subst_subst]; rfl
    simp only [Exp.subst, e₁, e₂, e₃] at hk'
    exact hk'

theorem subst_lift₂_comp {k : Kind} (u : Exp S k) (σ τ : Nat → Tm S) :
    u.subst (lift (lift fun i => (σ i).subst τ)) =
      (u.subst (lift (lift σ))).subst (lift (lift τ)) := by
  rw [Exp.subst_subst]
  congr 1; funext i
  rcases i with _ | _ | i
  · rfl
  · rfl
  · simp only [lift_succ, wk_subst_lift]

/-! ## The four steps from a point over `Δ.path a` to a point over `Δ` -/

theorem _root_.ComputationalPaths.DependentPath.Derivable.pi_inv {Γ : Ctx S}
    (h : Derivable R (ty Γ (.pi X Y))) :
    S.Functions ∧ Derivable R (ty Γ X) ∧ Derivable R (ty (X :: Γ) Y) := by
  cases h with | pi hF hX hY => exact ⟨hF, hX, hY⟩

theorem World.Has.ap (hf : Δ.Has f (.pi X Y)) (hc : Δ.Has c X) :
    Δ.Has (.app f c) (Y.subst (inst c)) :=
  let ⟨hF, hX, hY⟩ := hf.regular.2.pi_inv
  Derivable.app hF hX hY hf hc

/-- A map of worlds over a square, filled in at the end and the path. -/
theorem World.Hom.over_at_eq {A' : Ty S} {a' b b' p p' : Tm S} (h : Δ.Has a A) (θ : Hom Δ' Δ)
    (h' : Δ'.Has a' A') (eA : A' = A.subst θ.sub) (ea : a' = a.subst θ.sub)
    (hp : Δ.Has p (.id A a b)) (hp' : Δ'.Has p' (.id A' a' b')) (eb : b' = b.subst θ.sub)
    (ep : p' = p.subst θ.sub) :
    (Hom.over h θ h' eA ea).comp (Hom.at h' hp') = (Hom.at h hp).comp θ := by
  refine Hom.ext (funext fun i => ?_)
  rcases i with _ | _ | i
  · exact ep
  · exact eb
  · exact ((Exp.subst_subst _ _ _).trans (Exp.subst_var _))

/-- The same at the start. -/
theorem World.Hom.over_base_eq {A' : Ty S} {a' : Tm S} (h : Δ.Has a A) (θ : Hom Δ' Δ)
    (h' : Δ'.Has a' A') (eA : A' = A.subst θ.sub) (ea : a' = a.subst θ.sub) :
    (Hom.over h θ h' eA ea).comp (Hom.base h') = (Hom.base h).comp θ :=
  Hom.over_at_eq h θ h' eA ea _ _ ea (by rw [ea]; rfl)

section Steps

variable (h : Δ.Has a A) (ρ : Hom Δ' (Δ.path h))

/-- The start of the path that `ρ` names. -/
theorem start_ok : Δ'.Has (a.subst ((Hom.back h).comp ρ).sub) (A.subst ((Hom.back h).comp ρ).sub) :=
  h.sub _

/-- The path that `ρ` names. -/
theorem along_ok : Δ'.Has (ρ.sub 0) (.id (A.subst ((Hom.back h).comp ρ).sub)
    (a.subst ((Hom.back h).comp ρ).sub) (ρ.sub 1)) := (Hom.eq_pt h ρ).1

/-- The square under `ρ`. -/
abbrev square : Hom (Δ'.path (start_ok h ρ)) (Δ.path h) :=
  Hom.over h ((Hom.back h).comp ρ) (start_ok h ρ) rfl rfl

theorem square_at : (square h ρ).comp (Hom.at _ (along_ok h ρ)) = ρ :=
  (Hom.over_at h _ _ rfl rfl _).trans (Hom.eq_pt h ρ).2.symm

theorem square_base :
    (square h ρ).comp (Hom.base (start_ok h ρ)) = (Hom.base h).comp ((Hom.back h).comp ρ) :=
  Hom.over_base_eq h _ _ rfl rfl

/-- The filler over the path variable. -/
abbrev filler (X : Ty S) (a z : Tm S) (ρ : Nat → Tm S) : Tm S :=
  jOver (X.subst (lift (lift fun i => ρ (i + 2)))) (a.subst fun i => ρ (i + 2)) z

variable {h ρ}

theorem filler_ok {z : Tm S} (hX : Derivable R (ty (Δ.path h).ctx X))
    (hz : Δ'.Has z (X.subst (startSub a ρ.sub))) :
    (Δ'.path (start_ok h ρ)).Has (filler X a z ρ.sub) (X.subst (square h ρ).sub) := by
  have e : X.subst (lift (lift fun i => ρ.sub (i + 2))) = X.subst (square h ρ).sub := by
    rw [Hom.over_sub]; rfl
  rw [filler, e]
  refine .jOver (start_ok h ρ) (hX.subStable _ _ (Δ'.path (start_ok h ρ)).ok (square h ρ).ok) ?_
  change Δ'.Has _ ((X.subst (square h ρ).sub).subst (Hom.base (start_ok h ρ)).sub)
  rw [← Hom.subst_comp, square_base]
  rwa [show ((Hom.base h).comp ((Hom.back h).comp ρ)).sub = startSub a ρ.sub from ?_]
  funext i
  rcases i with _ | _ | i <;> rfl

/-- The filler at the start, a term over `Δ`. -/
abbrev startArg (X : Ty S) (a z : Tm S) (ρ : Nat → Tm S) : Tm S :=
  .J (X.subst (lift (lift fun i => ρ (i + 2)))) (a.subst fun i => ρ (i + 2)) z
    (a.subst fun i => ρ (i + 2)) (.refl (a.subst fun i => ρ (i + 2)))

end Steps

/-- What a filler for all worlds gives. -/
def IsFiller (h : Δ.Has a A) (X : Ty S) (z k : Tm S) : Prop :=
  ∀ {Δ' : World S R} (ρ : Hom Δ' (Δ.path h)) {c : Tm S}, Δ'.Has c (X.subst ρ.sub) →
    Δ'.Has (z.subst (cons c ρ.sub)) (X.subst (startSub a ρ.sub)) ∧
    Δ'.Has (k.subst (cons c ρ.sub)) (.id (X.subst ρ.sub)
      (alongSub X a (z.subst (cons c ρ.sub)) ρ.sub) c)

section Terms

variable {h : Δ.Has a A} {z k : Tm S} {ρ : Hom Δ' (Δ.path h)}

/-- The end of the first step has a type. -/
theorem app_end_ok (hf : (Δ.path h).Has f (.pi X Y)) {e : Tm S} (h₁ : Δ'.Has e (X.subst ρ.sub)) :
    ∃ T, (Δ'.path h₁).Has (.app (f.subst (ρ.comp (Hom.back h₁)).sub) (.var 1)) T ∧
      form T = form Y := by
  have w := Hom.end_ok h₁
  rw [← Hom.subst_back _ h₁, ← Hom.subst_comp] at w
  exact ⟨_, Has.ap (hf.sub (ρ.comp (Hom.back h₁))) w, by simp only [form_subst]⟩

/-- The end of the second step has a type. -/
theorem app_filler_ok (hf : (Δ.path h).Has f (.pi X Y))
    (hz : Δ'.Has z (X.subst (startSub a ρ.sub))) :
    ∃ T, (Δ'.path (start_ok h ρ)).Has (.app (f.subst (square h ρ).sub) (filler X a z ρ.sub)) T ∧
      form T = form Y :=
  ⟨_, Has.ap (hf.sub (square h ρ)) (filler_ok hf.regular.2.pi_inv.2.1 hz), by
    simp only [form_subst]⟩

theorem filler_at (X : Ty S) (z : Tm S) :
    (filler X a z ρ.sub).subst (Hom.at (start_ok h ρ) (along_ok h ρ)).sub = alongSub X a z ρ.sub :=
  jOver_inst₂ _ _ _ _ _

theorem filler_base (X : Ty S) (z : Tm S) :
    (filler X a z ρ.sub).subst (Hom.base (start_ok h ρ)).sub = startArg X a z ρ.sub :=
  jOver_inst₂ _ _ _ _ _

/-- The application at the start. -/
theorem app_start (f : Tm S) (X : Ty S) (z : Tm S) :
    (Exp.app (f.subst (square h ρ).sub) (filler X a z ρ.sub)).subst (Hom.base (start_ok h ρ)).sub =
      .app ((f.subst (Hom.base h).sub).subst ((Hom.back h).comp ρ).sub)
        (startArg X a z ρ.sub) := by
  rw [Exp.subst, filler_base, ← Hom.subst_comp, ← Hom.subst_comp, square_base]

variable (F : IsFiller h X z k) (θ : Hom Δ'' Δ')

theorem subst_cons_comp {k : Kind} (u : Exp S k) (c : Tm S) :
    u.subst (cons (c.subst θ.sub) (ρ.comp θ).sub) = (u.subst (cons c ρ.sub)).subst θ.sub := by
  rw [Exp.subst_subst]
  congr 1; funext i; cases i <;> rfl

theorem alongSub_subst (X : Ty S) (a z : Tm S) (ρ τ : Nat → Tm S) :
    alongSub X a (z.subst τ) (fun i => (ρ i).subst τ) = (alongSub X a z ρ).subst τ := by
  have := subst_lift₂_comp X (fun i => ρ (i + 2)) τ
  simp only [alongSub, Exp.subst, ← this, Exp.subst_subst a]

theorem startArg_subst (X : Ty S) (a z : Tm S) (ρ τ : Nat → Tm S) :
    startArg X a (z.subst τ) (fun i => (ρ i).subst τ) = (startArg X a z ρ).subst τ := by
  have := subst_lift₂_comp X (fun i => ρ (i + 2)) τ
  simp only [startArg, Exp.subst, ← this, Exp.subst_subst a]

theorem filler_subst (X : Ty S) (a z : Tm S) (ρ τ : Nat → Tm S) :
    filler X a (z.subst τ) (fun i => (ρ i).subst τ) =
      (filler X a z ρ).subst (lift (lift τ)) := by
  have := subst_lift₂_comp X (fun i => ρ (i + 2)) τ
  simp only [filler, jOver_subst, ← this, Exp.subst_subst a]

/-- The square under `ρ`, restricted along `θ`. -/
abbrev squareMap (h : Δ.Has a A) (ρ : Hom Δ' (Δ.path h)) (θ : Hom Δ'' Δ') :
    Hom (Δ''.path (start_ok h (ρ.comp θ))) (Δ'.path (start_ok h ρ)) :=
  Hom.over (start_ok h ρ) θ (start_ok h (ρ.comp θ))
    (by rw [← Hom.subst_comp, Hom.assoc]) (by rw [← Hom.subst_comp, Hom.assoc])

theorem square_comp : (square h ρ).comp (squareMap h ρ θ) = square h (ρ.comp θ) := by
  refine Hom.ext (funext fun i => ?_)
  rcases i with _ | _ | i
  · rfl
  · rfl
  · change ((ρ.sub (i + 2)).subst (Hom.back (start_ok h ρ)).sub).subst (squareMap h ρ θ).sub =
      ((ρ.sub (i + 2)).subst θ.sub).subst (Hom.back (start_ok h (ρ.comp θ))).sub
    rw [Exp.subst_subst, Exp.subst_subst]; rfl

theorem squareMap_at : (squareMap h ρ θ).comp (Hom.at _ (along_ok h (ρ.comp θ))) =
    (Hom.at _ (along_ok h ρ)).comp θ := Hom.over_at_eq _ θ _ _ _ _ _ rfl rfl

theorem squareMap_base : (squareMap h ρ θ).comp (Hom.base (start_ok h (ρ.comp θ))) =
    (Hom.base (start_ok h ρ)).comp θ := Hom.over_base_eq _ θ _ _ _

theorem filler_squareMap (X : Ty S) (z c : Tm S) :
    (filler X a (z.subst (cons c ρ.sub)) ρ.sub).subst (squareMap h ρ θ).sub =
      filler X a (z.subst (cons (c.subst θ.sub) (ρ.comp θ).sub)) (ρ.comp θ).sub := by
  rw [Hom.over_sub, ← filler_subst, ← subst_cons_comp]; rfl

include F in
/-- The first path of the four steps, restricted along `θ`. -/
theorem exists_stepMap (hc : Δ'.Has c (X.subst ρ.sub))
    (h₁ : Δ'.Has (alongSub X a (z.subst (cons c ρ.sub)) ρ.sub) (X.subst ρ.sub))
    (hk : Δ'.Has (k.subst (cons c ρ.sub)) (.id (X.subst ρ.sub)
      (alongSub X a (z.subst (cons c ρ.sub)) ρ.sub) c)) :
    ∃ (h₁' : Δ''.Has (alongSub X a (z.subst (cons (c.subst θ.sub) (ρ.comp θ).sub))
        (ρ.comp θ).sub) (X.subst (ρ.comp θ).sub))
      (hk' : Δ''.Has (k.subst (cons (c.subst θ.sub) (ρ.comp θ).sub)) (.id (X.subst (ρ.comp θ).sub)
        (alongSub X a (z.subst (cons (c.subst θ.sub) (ρ.comp θ).sub)) (ρ.comp θ).sub)
        (c.subst θ.sub)))
      (θ₁ : Hom (Δ''.path h₁') (Δ'.path h₁)), θ₁.sub 1 = .var 1 ∧
        θ₁.comp (Hom.at h₁' hk') = (Hom.at h₁ hk).comp θ ∧
        θ₁.comp (Hom.base h₁') = (Hom.base h₁).comp θ ∧
        (Hom.back h₁).comp θ₁ = θ.comp (Hom.back h₁') := by
  have hc' : Δ''.Has (c.subst θ.sub) (X.subst (ρ.comp θ).sub) := by
    rw [Hom.subst_comp]; exact hc.sub θ
  have hk' := (F (ρ.comp θ) hc').2
  have h₁' := hk'.regular.2.id_inv.2.1
  have eA : alongSub X a (z.subst (cons (c.subst θ.sub) (ρ.comp θ).sub)) (ρ.comp θ).sub =
      (alongSub X a (z.subst (cons c ρ.sub)) ρ.sub).subst θ.sub := by
    rw [← alongSub_subst, ← subst_cons_comp]; rfl
  exact ⟨h₁', hk', Hom.over h₁ θ h₁' (Hom.subst_comp _ _ _) eA, rfl,
    Hom.over_at_eq h₁ θ h₁' _ _ hk hk' rfl (subst_cons_comp θ k c),
    Hom.over_base_eq h₁ θ h₁' _ _, rfl⟩

/-- The argument of an application has the type that the function expects. -/
theorem World.Has.arg_ok {T : Ty S} (hf : Δ.Has f (.pi X Y)) (h : Δ.Has (.app f c) T) :
    Δ.Has c X := by
  cases h with
  | app _ _ _ hf' hc =>
      obtain ⟨rfl, _⟩ := Exp.pi.inj (hf.unique hf')
      exact hc

end Terms

/-! ## The same steps for witnesses -/

attribute [local irreducible] World.path

section Values

variable {Δ Δ' Δ'' : LiveWorld S R} {h : Δ.Has a A} {z k : Tm S} {ρ : LiveWorld.Hom Δ' (Δ.path h)}
  {x x' x₃ : Val s Δ'} {y y' y₃ : Val t Δ'}

/-- **The argument goes back.**  The witness `x` of `c` moves along `k` to a witness of a
transport, and from there back along the path of `ρ` to a witness `x₃` over `Δ`. -/
def Back (h : Δ.Has a A) (X : Ty S) (z k : Tm S) (ρ : LiveWorld.Hom Δ' (Δ.path h)) (c : Tm S)
    (x x₃ : Val s Δ') : Prop :=
  ∃ (h₁ : Δ'.Has (alongSub X a (z.subst (cons c ρ.sub)) ρ.sub) (X.subst ρ.sub))
    (hk : Δ'.Has (k.subst (cons c ρ.sub)) (.id (X.subst ρ.sub)
      (alongSub X a (z.subst (cons c ρ.sub)) ρ.sub) c))
    (x₁ : Val s (Δ'.path h₁)) (x₂ : Val s (Δ'.path (start_ok h ρ))),
    (Good s (.var 1) x₁ ∧ res (Hom.at h₁ hk) x₁ = x) ∧
    (Good s (filler X a (z.subst (cons c ρ.sub)) ρ.sub) x₂ ∧
      res (Hom.at _ (along_ok h ρ)) x₂ = res (Hom.base h₁) x₁) ∧
    res (Hom.base (start_ok h ρ)) x₂ = x₃

/-- **The value goes forth.**  The witness `y₃` of the value over `Δ` moves along the path of
`ρ`, and from there along `k` to a witness `y` of the value at `c`. -/
def Forth (h : Δ.Has a A) (f : Tm S) (X : Ty S) (z k : Tm S) (ρ : LiveWorld.Hom Δ' (Δ.path h))
    (c : Tm S)
    (y₃ y : Val t Δ') : Prop :=
  ∃ (h₁ : Δ'.Has (alongSub X a (z.subst (cons c ρ.sub)) ρ.sub) (X.subst ρ.sub))
    (hk : Δ'.Has (k.subst (cons c ρ.sub)) (.id (X.subst ρ.sub)
      (alongSub X a (z.subst (cons c ρ.sub)) ρ.sub) c))
    (y₂ : Val t (Δ'.path (start_ok h ρ))) (y₁ : Val t (Δ'.path h₁)),
    (Good t (.app (f.subst (square h ρ).sub) (filler X a (z.subst (cons c ρ.sub)) ρ.sub)) y₂ ∧
      res (Hom.base (start_ok h ρ)) y₂ = y₃) ∧
    (Good t (.app (f.subst (ρ.comp (Hom.back h₁)).sub) (.var 1)) y₁ ∧
      res (Hom.base h₁) y₁ = res (Hom.at _ (along_ok h ρ)) y₂) ∧
    res (Hom.at h₁ hk) y₁ = y

section Argument

variable (F : IsFiller h X z k) (hX : Derivable R (ty (Δ.path h).ctx X)) (Hs : Lifts S R s)
  (es : form X = s)

include F hX Hs es

theorem Back.unique (hc : Δ'.Has c (X.subst ρ.sub)) {x₃' : Val s Δ'}
    (H : Back h X z k ρ c x x₃) (H' : Back h X z k ρ c x x₃') : x₃ = x₃' := by
  obtain ⟨h₁, hk, x₁, x₂, a₁, a₂, rfl⟩ := H
  obtain ⟨_, _, x₁', x₂', a₁', a₂', rfl⟩ := H'
  obtain rfl : x₁ = x₁' := Hs.at_inj h₁ (Hom.end_ok h₁) (by simpa only [form_ren, form_subst]) hk
    a₁.1 a₁'.1 (a₁.2.trans a₁'.2.symm)
  obtain rfl : x₂ = x₂' := Hs.at_inj _ (filler_ok hX (F ρ hc).1)
    ((form_subst _ _).trans es) (along_ok h ρ) a₂.1 a₂'.1 (a₂.2.trans a₂'.2.symm)
  rfl

theorem Back.exists (hc : Δ'.Has c (X.subst ρ.sub)) (hx : Good s c x) :
    ∃ x₃, Back h X z k ρ c x x₃ := by
  obtain ⟨hz, hk⟩ := F ρ hc
  have h₁ := hk.regular.2.id_inv.2.1
  obtain ⟨x₁, a₁, e₁⟩ := Hs.at_surj h₁ (Hom.end_ok h₁) (by simpa only [form_ren, form_subst]) hk hx
  obtain ⟨x₂, a₂, e₂⟩ := Hs.at_surj _ (filler_ok hX hz) ((form_subst _ _).trans es) (along_ok h ρ)
    (y := res (Hom.base h₁) x₁) (by rw [filler_at]; exact a₁.res (Hom.base h₁))
  exact ⟨_, h₁, hk, x₁, x₂, ⟨a₁, e₁⟩, ⟨a₂, e₂⟩, rfl⟩

omit F hX Hs es in
theorem Back.good (H : Back h X z k ρ c x x₃) :
    Good s (startArg X a (z.subst (cons c ρ.sub)) ρ.sub) x₃ := by
  obtain ⟨h₁, hk, x₁, x₂, a₁, a₂, rfl⟩ := H
  rw [← filler_base]; exact a₂.1.res _

/-- **Induction along the four steps.**  Let `Q` be a property of the points over `Δ.path a`.
Suppose that `Q` passes from a path to its end, and from the start of a path to the whole path.
If `Q` holds for the points over `Δ`, then it holds for all. -/
theorem points_ind
    (Q : ∀ {Δ' : LiveWorld S R}, LiveWorld.Hom Δ' (Δ.path h) → Tm S → Val s Δ' → Prop)
    (toEnd : ∀ {Δ' : LiveWorld S R} {A' : Ty S} {a' b' p' : Tm S} (h' : Δ'.Has a' A')
      (hp' : Δ'.Has p' (.id A' a' b')) (ρ : LiveWorld.Hom (Δ'.path h') (Δ.path h)) (c : Tm S)
      (x : Val s (Δ'.path h')), (Δ'.path h').Has c (X.subst ρ.sub) → Good s c x → Q ρ c x →
        Q (ρ.comp (Hom.at h' hp')) (c.subst (Hom.at h' hp').sub) (res (Hom.at h' hp') x))
    (fromStart : ∀ {Δ' : LiveWorld S R} {A' : Ty S} {a' : Tm S} (h' : Δ'.Has a' A')
      (ρ : LiveWorld.Hom (Δ'.path h') (Δ.path h)) (c : Tm S) (x : Val s (Δ'.path h')),
      (Δ'.path h').Has c (X.subst ρ.sub) → Good s c x →
        Q (ρ.comp (Hom.base h')) (c.subst (Hom.base h').sub) (res (Hom.base h') x) → Q ρ c x)
    (start : ∀ {Δ' : LiveWorld S R} (θ : LiveWorld.Hom Δ' Δ) (c : Tm S) (x : Val s Δ'),
      Δ'.Has c (X.subst ((Hom.base h).comp θ).sub) → Good s c x → Q ((Hom.base h).comp θ) c x)
    (hc : Δ'.Has c (X.subst ρ.sub)) (hx : Good s c x) : Q ρ c x := by
  obtain ⟨x₃, H⟩ := Back.exists F hX Hs es hc hx
  have g₃ := H.good
  obtain ⟨h₁, hk, x₁, x₂, a₁, a₂, rfl⟩ := H
  have hF := filler_ok hX (F ρ hc).1
  have q₂ : Q (square h ρ) (filler X a (z.subst (cons c ρ.sub)) ρ.sub) x₂ := by
    refine fromStart (start_ok h ρ) (square h ρ) _ x₂ hF a₂.1 ?_
    have := hF.sub (Hom.base (start_ok h ρ))
    rw [← Hom.subst_comp] at this
    rw [square_base] at this ⊢
    exact start ((Hom.back h).comp ρ) _ _ this (a₂.1.res _)
  have q₁ := toEnd _ (along_ok h ρ) _ _ _ hF a₂.1 q₂
  rw [square_at, a₂.2, filler_at] at q₁
  have w := Hom.end_ok h₁
  rw [← Hom.subst_back _ h₁, ← Hom.subst_comp] at w
  have q₀ := toEnd _ hk _ _ _ w a₁.1 (fromStart h₁ (ρ.comp (Hom.back h₁)) (.var 1) x₁ w a₁.1 (by
    rw [Hom.assoc, Hom.base, Hom.back_at, Hom.comp_id]; exact q₁))
  rw [Hom.assoc, Hom.back_at, Hom.comp_id, a₁.2] at q₀
  exact q₀

end Argument

section Value

variable (F : IsFiller h X z k) (hf : (Δ.path h).Has f (.pi X Y)) (Ht : Lifts S R t)
  (et : form Y = t)

include F hf Ht et

theorem Forth.unique (hc : Δ'.Has c (X.subst ρ.sub)) (H : Forth h f X z k ρ c y₃ y)
    (H' : Forth h f X z k ρ c y₃ y') : y = y' := by
  obtain ⟨h₁, hk, y₂, y₁, b₂, b₁, rfl⟩ := H
  obtain ⟨_, _, y₂', y₁', b₂', b₁', rfl⟩ := H'
  obtain ⟨T, hT, e⟩ := app_filler_ok hf (F ρ hc).1
  obtain rfl : y₂ = y₂' := Ht.base_inj _ hT (e.trans et) b₂.1 b₂'.1 (b₂.2.trans b₂'.2.symm)
  obtain ⟨T, hT, e⟩ := app_end_ok hf h₁
  obtain rfl : y₁ = y₁' := Ht.base_inj _ hT (e.trans et) b₁.1 b₁'.1 (b₁.2.trans b₁'.2.symm)
  rfl

theorem Forth.exists (hc : Δ'.Has c (X.subst ρ.sub))
    (hy : Good t (.app ((f.subst (Hom.base h).sub).subst ((Hom.back h).comp ρ).sub)
      (startArg X a (z.subst (cons c ρ.sub)) ρ.sub)) y₃) : ∃ y, Forth h f X z k ρ c y₃ y := by
  obtain ⟨hz, hk⟩ := F ρ hc
  have h₁ := hk.regular.2.id_inv.2.1
  obtain ⟨T, hT, e⟩ := app_filler_ok hf hz
  obtain ⟨y₂, b₂, d₂, _⟩ := Ht _ hT (e.trans et) y₃ (by rw [app_start]; exact hy)
  obtain ⟨T, hT, e⟩ := app_end_ok hf h₁
  obtain ⟨y₁, b₁, d₁, _⟩ := Ht _ hT (e.trans et) (res (Hom.at _ (along_ok h ρ)) y₂) (by
    have := b₂.res (Hom.at _ (along_ok h ρ))
    simp only [Exp.subst, filler_at, ← Hom.subst_comp, square_at] at this ⊢
    rwa [Hom.assoc, Hom.base, Hom.back_at, Hom.comp_id])
  exact ⟨_, h₁, hk, y₂, y₁, ⟨b₂, d₂⟩, ⟨b₁, d₁⟩, rfl⟩

omit F hf Ht et in
theorem Forth.good (H : Forth h f X z k ρ c y₃ y) : Good t (.app (f.subst ρ.sub) c) y := by
  obtain ⟨h₁, hk, y₂, y₁, b₂, b₁, rfl⟩ := H
  have := b₁.1.res (Hom.at h₁ hk)
  simp only [Exp.subst, ← Hom.subst_comp] at this
  rwa [Hom.assoc, Hom.back_at, Hom.comp_id] at this

end Value

section Restrict

variable (F : IsFiller h X z k) (θ : LiveWorld.Hom Δ'' Δ')

include F

theorem Back.res (hc : Δ'.Has c (X.subst ρ.sub)) (H : Back h X z k ρ c x x₃) :
    Back h X z k (ρ.comp θ) (c.subst θ.sub) (DependentPath.res θ x)
      (DependentPath.res θ x₃) := by
  obtain ⟨h₁, hk, x₁, x₂, a₁, a₂, rfl⟩ := H
  obtain ⟨h₁', hk', θ₁, e, at₁, ba₁, _⟩ := exists_stepMap F θ hc h₁ hk
  refine ⟨h₁', hk', DependentPath.res θ₁ x₁, DependentPath.res (squareMap h ρ θ) x₂, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ?_⟩
  · have := a₁.1.res θ₁
    rwa [Exp.subst, e] at this
  · rw [res_res, at₁, ← res_res, a₁.2]
  · rw [← filler_squareMap (h := h)]; exact a₂.1.res _
  · rw [res_res, res_res, squareMap_at, ba₁, ← res_res, a₂.2, res_res]
  · rw [res_res, res_res, squareMap_base]

theorem Forth.res (hc : Δ'.Has c (X.subst ρ.sub)) (H : Forth h f X z k ρ c y₃ y) :
    Forth h f X z k (ρ.comp θ) (c.subst θ.sub) (DependentPath.res θ y₃)
      (DependentPath.res θ y) := by
  obtain ⟨h₁, hk, y₂, y₁, b₂, b₁, rfl⟩ := H
  obtain ⟨h₁', hk', θ₁, e, at₁, ba₁, bk⟩ := exists_stepMap F θ hc h₁ hk
  refine ⟨h₁', hk', DependentPath.res (squareMap h ρ θ) y₂, DependentPath.res θ₁ y₁, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ?_⟩
  · have := b₂.1.res (squareMap h ρ θ)
    rwa [Exp.subst, filler_squareMap, ← Hom.subst_comp, square_comp] at this
  · rw [res_res, squareMap_base, ← res_res, b₂.2]
  · have := b₁.1.res θ₁
    rwa [Exp.subst, Exp.subst, e, ← Hom.subst_comp, Hom.assoc, bk, ← Hom.assoc] at this
  · rw [res_res, res_res, ba₁, squareMap_at, ← res_res, b₁.2, res_res]
  · rw [res_res, res_res, at₁]

end Restrict

end Values

/-! ## All witnesses lift -/

variable {Δ Δ' Δ'' : LiveWorld S R}

section Fn

variable {φ : Val (.fn s t) Δ}

/-- A witness of a function that has a value at the end of a path has a value along the
path. -/
theorem Good.of_end (hφ : Good (.fn s t) f φ) (h : Δ'.Has a A) {b p : Tm S}
    (hp : Δ'.Has p (.id A a b)) (ρ : LiveWorld.Hom (Δ'.path h) Δ) {x : Val s (Δ'.path h)}
    {y : Val t Δ'}
    (hT : ∃ T, (Δ'.path h).Has (.app (f.subst ρ.sub) c) T) (hx : Good s c x)
    (H : φ Δ' (ρ.comp (Hom.at h hp)) (c.subst (Hom.at h hp).sub)
      (DependentPath.res (Hom.at h hp) x) y) :
    ∃ y', φ (Δ'.path h) ρ c x y' ∧ DependentPath.res (Hom.at h hp) y' = y := by
  obtain ⟨y₀, H₀⟩ := Hom.chain h
    (fun θ => ∃ y, φ Δ' (ρ.comp θ) (c.subst θ.sub) (DependentPath.res θ x) y)
    (fun h' hp' m ⟨y, hy⟩ => by
      rw [← Hom.assoc, Hom.subst_comp, ← res_res] at hy ⊢
      obtain ⟨y', hy'⟩ := hφ.2.2 _ _ _ h' (ρ.comp m) (c.subst m.sub) (DependentPath.res m x) y (by
        obtain ⟨T, hT⟩ := hT
        have := hT.sub m
        rw [Exp.subst, ← Hom.subst_comp] at this
        exact ⟨_, this⟩) (hx.res m) hy
      exact ⟨_, (hφ.1 _ _ _ _ _ hy').2 _ (Hom.at h' hp')⟩) hp ⟨y, H⟩
  obtain ⟨y', hy'⟩ := hφ.2.2 _ _ _ h ρ c x y₀ hT hx H₀
  exact ⟨y', hy', hφ.2.1 _ _ _ _ _ _ ((hφ.1 _ _ _ _ _ hy').2 _ (Hom.at h hp)) H⟩

/-- If the values of `φ` at the start of a path are values of `ψ`, then so are the values of
`φ` along the path. -/
theorem agree_of_start (Ht : Lifts S R t) {φ ψ : Val (.fn s t) Δ} (hφ : Good (.fn s t) f φ)
    (hψ : Good (.fn s t) f ψ) (h : Δ'.Has a A) {ρ : LiveWorld.Hom (Δ'.path h) Δ}
        {x : Val s (Δ'.path h)}
    {y : Val t (Δ'.path h)} (hT : ∃ T, (Δ'.path h).Has (.app (f.subst ρ.sub) c) T ∧ form T = t)
    (H : ∀ y, φ Δ' (ρ.comp (Hom.base h)) (c.subst (Hom.base h).sub) (res (Hom.base h) x) y →
      ψ Δ' (ρ.comp (Hom.base h)) (c.subst (Hom.base h).sub) (res (Hom.base h) x) y)
    (H' : φ (Δ'.path h) ρ c x y) : ψ (Δ'.path h) ρ c x y := by
  obtain ⟨⟨_, hx, gy⟩, n⟩ := hφ.1 _ _ _ _ _ H'
  obtain ⟨T, hT, e⟩ := hT
  have H₀ := H _ (n _ (Hom.base h))
  obtain ⟨Y, hY⟩ := hψ.2.2 _ _ _ h ρ c x _ ⟨T, hT⟩ hx H₀
  obtain ⟨⟨_, _, gY⟩, n'⟩ := hψ.1 _ _ _ _ _ hY
  rwa [Ht.base_inj h hT e gy gY (hψ.2.1 _ _ _ _ _ _ H₀ (n' _ (Hom.base h)))]

theorem Lifts.fn (Hs : Lifts S R s) (Ht : Lifts S R t) : Lifts S R (.fn s t) := by
  intro Δ A T a f h hf eT φ hφ
  obtain ⟨X, Y, rfl⟩ : ∃ X Y, T = .pi X Y := by
    cases T <;> simp only [form, reduceCtorEq] at eT ⊢
    exact ⟨_, _, rfl⟩
  simp only [form, Form.fn.injEq] at eT
  obtain ⟨es, et⟩ := eT
  have hX := hf.regular.2.pi_inv.2.1
  obtain ⟨z, k, F⟩ := exists_universal_filler h hX
  have F : IsFiller h X z k := F
  have hc : ∀ {Δ' : LiveWorld S R} {ρ : LiveWorld.Hom Δ' (Δ.path h)} {c : Tm S},
      (∃ T, Δ'.Has (.app (f.subst ρ.sub) c) T) → Δ'.Has c (X.subst ρ.sub) := fun {_ ρ _} ⟨T, hT⟩ =>
    Has.arg_ok (hf.sub ρ) hT
  have hT : ∀ {Δ' : LiveWorld S R} {ρ : LiveWorld.Hom Δ' (Δ.path h)} {c : Tm S},
      Δ'.Has c (X.subst ρ.sub) →
      ∃ T, Δ'.Has (.app (f.subst ρ.sub) c) T ∧ form T = t := fun {_ ρ _} hc =>
    ⟨_, Has.ap (hf.sub ρ) hc, by simpa only [form_subst]⟩
  let ψ : Val (.fn s t) (Δ.path h) := fun Δ' ρ c x y =>
    Δ'.Has c (X.subst ρ.sub) ∧ Good s c x ∧ ∃ x₃ y₃, Back h X z k ρ c x x₃ ∧
      φ Δ' ((Hom.back h).comp ρ) (startArg X a (z.subst (cons c ρ.sub)) ρ.sub) x₃ y₃ ∧
      Forth h f X z k ρ c y₃ y
  -- at the start, the four steps give the values of `φ`
  have toφ : ∀ {Δ' : LiveWorld S R} {θ : LiveWorld.Hom Δ' Δ} {c x y},
      ψ Δ' ((Hom.base h).comp θ) c x y →
      φ Δ' θ c x y := by
    rintro Δ' θ c x y ⟨hc', hx, x₃, y₃, ⟨h₁, hk, x₁, x₂, a₁, a₂, rfl⟩, H,
      ⟨_, _, y₂, y₁, b₂, b₁, rfl⟩⟩
    have eb : Hom.at _ (along_ok h ((Hom.base h).comp θ)) =
        Hom.base (start_ok h ((Hom.base h).comp θ)) := rfl
    have eθ : (θ.comp (Hom.back h₁)).comp (Hom.base h₁) = θ :=
      (Hom.assoc _ _ _).trans (Hom.comp_id θ)
    have ef : f.subst (((Hom.base h).comp θ).comp (Hom.back h₁)).sub =
        (f.subst (Hom.base h).sub).subst (θ.comp (Hom.back h₁)).sub := by
      rw [Hom.assoc, Hom.subst_comp]
    obtain ⟨T, hT, e⟩ := app_end_ok hf h₁
    obtain ⟨Y, hY⟩ := hφ.2.2 _ _ _ h₁ (θ.comp (Hom.back h₁)) (.var 1) x₁ y₃ ⟨_, ef ▸ hT⟩ a₁.1 (by
      rw [eθ, ← a₂.2]; exact H)
    obtain ⟨⟨_, _, g⟩, n⟩ := hφ.1 _ _ _ _ _ hY
    rw [← ef] at g
    have n₀ := n _ (Hom.base h₁)
    rw [eθ, ← a₂.2] at n₀
    obtain rfl := Ht.base_inj _ hT (e.trans et) b₁.1 g (by
      rw [b₁.2, eb, b₂.2]; exact hφ.2.1 _ _ _ _ _ _ H n₀)
    have n₁ := n _ (Hom.at h₁ hk)
    rw [a₁.2, Hom.assoc, Hom.back_at, Hom.comp_id] at n₁
    exact n₁
  have ofφ : ∀ {Δ' : LiveWorld S R} {θ : LiveWorld.Hom Δ' Δ} {c x y}, φ Δ' θ c x y →
      ψ Δ' ((Hom.base h).comp θ) c x y := by
    intro Δ' θ c x y H
    obtain ⟨⟨hT', hx, _⟩, _⟩ := hφ.1 _ _ _ _ _ H
    rw [← Hom.subst_comp] at hT'
    have hc' := hc hT'
    obtain ⟨x₃, B⟩ := Back.exists F hX Hs es hc' hx
    have ⟨h₁, hk, x₁, x₂, a₁, a₂, e₃⟩ := B
    have eθ : (θ.comp (Hom.back h₁)).comp (Hom.base h₁) = θ :=
      (Hom.assoc _ _ _).trans (Hom.comp_id θ)
    have ef : f.subst (((Hom.base h).comp θ).comp (Hom.back h₁)).sub =
        (f.subst (Hom.base h).sub).subst (θ.comp (Hom.back h₁)).sub := by
      rw [Hom.assoc, Hom.subst_comp]
    obtain ⟨T, hT, e⟩ := app_end_ok hf h₁
    obtain ⟨Y, hY, _⟩ := hφ.of_end h₁ hk (θ.comp (Hom.back h₁)) ⟨_, ef ▸ hT⟩ a₁.1 (y := y) (by
      rw [Hom.assoc, Hom.back_at, Hom.comp_id, a₁.2]; exact H)
    have n₀ := (hφ.1 _ _ _ _ _ hY).2 _ (Hom.base h₁)
    rw [eθ, ← a₂.2] at n₀
    have n₀ : φ Δ' θ _ _ _ := n₀
    obtain ⟨y', hy'⟩ := Forth.exists F hf Ht et hc' (hφ.1 _ _ _ _ _ n₀).1.2.2
    have : ψ Δ' ((Hom.base h).comp θ) c x y' := ⟨hc', hx, x₃, _, B, e₃ ▸ n₀, hy'⟩
    rwa [hφ.2.1 _ _ _ _ _ _ H (toφ this)]
  have fn : ∀ {Δ' : LiveWorld S R} {ρ : LiveWorld.Hom Δ' (Δ.path h)} {c x y y'},
      ψ Δ' ρ c x y → ψ Δ' ρ c x y' →
      y = y' := by
    rintro Δ' ρ c x y y' ⟨hc, hx, x₃, y₃, B, H, V⟩ ⟨_, _, x₃', y₃', B', H', V'⟩
    obtain rfl := B.unique F hX Hs es hc B'
    obtain rfl := hφ.2.1 _ _ _ _ _ _ H H'
    exact V.unique F hf Ht et hc V'
  have hψ : Good (.fn s t) f ψ := by
    refine ⟨fun Δ' ρ c x y ⟨hc', hx, x₃, y₃, B, H, V⟩ => ⟨⟨(hT hc').imp fun _ h => h.1, hx, V.good⟩,
      fun Δ'' θ => ⟨?_, hx.res θ, _, _, B.res F θ hc', ?_, V.res F θ hc'⟩⟩, fun _ _ _ _ _ _ => fn,
      fun Δ' A' a' h' ρ c x y hT' hx ⟨hc₀, hx₀, x₃, y₃, B, H, V⟩ => ?_⟩
    · rw [Hom.subst_comp]; exact hc'.sub θ
    · have := (hφ.1 _ _ _ _ _ H).2 _ θ
      rwa [Hom.assoc, ← startArg_subst, ← subst_cons_comp] at this
    · have hc' := hc hT'
      obtain ⟨x₃', B'⟩ := Back.exists F hX Hs es hc' hx
      obtain rfl := B.unique F hX Hs es hc₀ (B'.res F (Hom.base h') hc')
      obtain ⟨T, hT₁, _⟩ := app_filler_ok hf (F ρ hc').1
      have hT₁ := hT₁.sub (Hom.base (start_ok h ρ))
      rw [app_start] at hT₁
      obtain ⟨Y, hY⟩ := hφ.2.2 _ _ _ h' ((Hom.back h).comp ρ) _ x₃' y₃ ⟨_, hT₁⟩ B'.good (by
        rwa [Hom.assoc, ← startArg_subst, ← subst_cons_comp])
      obtain ⟨y', hy'⟩ := Forth.exists F hf Ht et hc' (hφ.1 _ _ _ _ _ hY).1.2.2
      exact ⟨y', hc', hx, _, _, B', hY, hy'⟩
  have eq : res (Hom.base h) ψ = φ :=
    funext fun Δ' => funext fun θ => funext fun c => funext fun x => funext fun y =>
      propext ⟨toφ, ofφ⟩
  refine ⟨ψ, hψ, eq, fun ψ' hψ' eψ => ?_⟩
  have key : ∀ {Δ' : LiveWorld S R} {ρ : LiveWorld.Hom Δ' (Δ.path h)} {c : Tm S} {x : Val s Δ'},
      Δ'.Has c (X.subst ρ.sub) → Good s c x → ∀ y, ψ' Δ' ρ c x y ↔ ψ Δ' ρ c x y :=
    points_ind F hX Hs es (fun ρ c x => ∀ y, ψ' _ ρ c x y ↔ ψ _ ρ c x y)
      (fun h' hp' ρ c x hc' hx H y =>
        have hT' := (hT hc').imp fun _ h => h.1
        ⟨fun H' => let ⟨_, hY, e⟩ := hψ'.of_end h' hp' ρ hT' hx H'
          e ▸ (hψ.1 _ _ _ _ _ ((H _).1 hY)).2 _ _,
        fun H' => let ⟨_, hY, e⟩ := hψ.of_end h' hp' ρ hT' hx H'
          e ▸ (hψ'.1 _ _ _ _ _ ((H _).2 hY)).2 _ _⟩)
      (fun h' ρ c x hc' hx H y =>
        ⟨agree_of_start Ht hψ' hψ h' (hT hc') fun y => (H y).1,
          agree_of_start Ht hψ hψ' h' (hT hc') fun y => (H y).2⟩)
      (fun θ c x _ _ y => (show ψ' _ ((Hom.base h).comp θ) c x y ↔ φ _ θ c x y by
        rw [← eψ]; rfl).trans ⟨ofφ, toφ⟩)
  funext Δ' ρ c x y
  refine propext ⟨fun H => ?_, fun H => (key H.1 H.2.1 y).2 H⟩
  obtain ⟨hT', hx, _⟩ := (hψ'.1 _ _ _ _ _ H).1
  exact (key (hc hT') hx y).1 H

end Fn

section Univ

variable {P : Val .univ Δ} {u c c' : Tm S}

/-- A point that is right at the end of a path is right along the path. -/
theorem Good.univ_of_end (hP : Good .univ u P) (h : Δ'.Has a A) {b p : Tm S}
    (hp : Δ'.Has p (.id A a b)) (ρ : LiveWorld.Hom (Δ'.path h) Δ)
    (hc : (Δ'.path h).Has c (.el (u.subst ρ.sub)))
    (H : P Δ' (ρ.comp (Hom.at h hp)) (c.subst (Hom.at h hp).sub)) : P (Δ'.path h) ρ c := by
  refine hP.2.1 _ _ _ h ρ c hc (Hom.chain h (fun θ => P Δ' (ρ.comp θ) (c.subst θ.sub))
    (fun h' hp' m H => ?_) hp H)
  rw [← Hom.assoc, Hom.subst_comp] at H ⊢
  refine (hP.1 _ _ _ (hP.2.1 _ _ _ h' (ρ.comp m) (c.subst m.sub) ?_ H)).2 _ _
  have := hc.sub m
  rwa [Exp.subst, ← Hom.subst_comp] at this

/-- Points that are connected to a right one are right. -/
theorem Good.univ_congr (hP : Good .univ u P) {ρ : LiveWorld.Hom Δ' Δ}
    (e : Connected R Δ'.ctx (.el (u.subst ρ.sub)) c c') (H : P Δ' ρ c) : P Δ' ρ c' := by
  obtain ⟨q, hq⟩ := e
  have hq : Δ'.Has q _ := hq
  have h := hq.regular.2.id_inv.2.1
  have w := Hom.end_ok h
  rw [← Hom.subst_back _ h, Exp.subst, ← Hom.subst_comp] at w
  have := (hP.1 _ _ _ (hP.2.1 _ _ _ h (ρ.comp (Hom.back h)) (.var 1) w (by
    rw [Hom.assoc, Hom.base, Hom.back_at, Hom.comp_id]; exact H))).2 _ (Hom.at h hq)
  rw [Hom.assoc, Hom.back_at, Hom.comp_id] at this
  exact this

theorem Lifts.univ : Lifts S R .univ := by
  intro Δ A T a u h hu eT φ hφ
  obtain rfl : T = .univ := by cases T <;> simp only [form, reduceCtorEq] at eT ⊢
  have hU : S.Universe := by cases hu.regular.2 with | univ hU _ => exact hU
  have hX : Derivable R (.ty (Δ.path h).ctx (.el u)) := .el hU hu
  obtain ⟨z, k, F⟩ := exists_universal_filler h hX
  have F : IsFiller h (.el u) z k := F
  let ψ : Val .univ (Δ.path h) := fun Δ' ρ c => Δ'.Has c (.el (u.subst ρ.sub)) ∧
    φ Δ' ((Hom.back h).comp ρ) (startArg (.el u) a (z.subst (cons c ρ.sub)) ρ.sub)
  -- at the start, the four steps give a point connected to the given one
  have conn : ∀ {Δ' : LiveWorld S R} {θ : LiveWorld.Hom Δ' Δ} {c},
      Δ'.Has c (.el (u.subst ((Hom.base h).comp θ).sub)) →
      Connected R Δ'.ctx (.el ((u.subst (Hom.base h).sub).subst θ.sub))
        (startArg (.el u) a (z.subst (cons c ((Hom.base h).comp θ).sub))
          ((Hom.base h).comp θ).sub) c :=
    fun {_ θ _} hc => by
      have := (F ((Hom.base h).comp θ) hc).2
      rw [← Hom.subst_comp]
      exact ⟨_, this⟩
  have iff : ∀ {Δ' : LiveWorld S R} {θ : LiveWorld.Hom Δ' Δ} {c},
      ψ Δ' ((Hom.base h).comp θ) c ↔ φ Δ' θ c := by
    refine fun {Δ' θ c} => ⟨fun ⟨hc, H⟩ => hφ.univ_congr (conn hc) H, fun H => ?_⟩
    have hc := (hφ.1 _ _ _ H).1
    rw [← Hom.subst_comp] at hc
    exact ⟨hc, hφ.univ_congr (conn hc).flip H⟩
  have start : ∀ {Δ' : LiveWorld S R} (ρ : LiveWorld.Hom Δ' (Δ.path h)) {c : Tm S},
      Δ'.Has c (.el (u.subst ρ.sub)) → Δ'.Has (startArg (.el u) a (z.subst (cons c ρ.sub)) ρ.sub)
        (.el ((u.subst (Hom.base h).sub).subst ((Hom.back h).comp ρ).sub)) := fun {_} ρ {c} hc => by
    have := (filler_ok (ρ := ρ) hX (F ρ hc).1).sub (Hom.base (start_ok h ρ))
    rw [filler_base, ← Hom.subst_comp, square_base, Hom.subst_comp] at this
    exact this
  have hψ : Good .univ u ψ := by
    refine ⟨fun Δ' ρ c ⟨hc, H⟩ => ⟨hc, fun Δ'' θ => ⟨?_, ?_⟩⟩,
      fun Δ' A' a' h' ρ c hc ⟨_, H⟩ => ⟨hc, ?_⟩, fun hcol Δ' ρ c hc => ⟨hc, ?_⟩⟩
    · rw [Hom.subst_comp]; exact hc.sub θ
    · have := (hφ.1 _ _ _ H).2 _ θ
      rwa [Hom.assoc, ← startArg_subst, ← subst_cons_comp] at this
    · exact hφ.2.1 _ _ _ h' ((Hom.back h).comp ρ) _ (start ρ hc) (by
        rwa [Hom.assoc, ← startArg_subst, ← subst_cons_comp])
    · exact hφ.2.2 hcol _ ((Hom.back h).comp ρ) _ (start ρ hc)
  refine ⟨ψ, hψ, funext fun Δ' => funext fun θ => funext fun c => propext iff, fun ψ' hψ' eψ => ?_⟩
  have key : ∀ {Δ' : LiveWorld S R} {ρ : LiveWorld.Hom Δ' (Δ.path h)} {c : Tm S},
      Δ'.Has c (.el (u.subst ρ.sub)) → (ψ' Δ' ρ c ↔ ψ Δ' ρ c) := fun hc =>
    points_ind (s := .none) (x := ⟨⟩) F hX Lifts.none rfl (fun ρ c _ => ψ' _ ρ c ↔ ψ _ ρ c)
      (fun h' hp' ρ c x hc' _ H =>
        ⟨fun H' => (hψ.1 _ _ _ (H.1 (hψ'.univ_of_end h' hp' ρ hc' H'))).2 _ _,
          fun H' => (hψ'.1 _ _ _ (H.2 (hψ.univ_of_end h' hp' ρ hc' H'))).2 _ _⟩)
      (fun h' ρ c x hc' _ H =>
        ⟨fun H' => hψ.2.1 _ _ _ h' ρ c hc' (H.1 ((hψ'.1 _ _ _ H').2 _ _)),
          fun H' => hψ'.2.1 _ _ _ h' ρ c hc' (H.2 ((hψ.1 _ _ _ H').2 _ _))⟩)
      (fun θ c x _ _ => (show ψ' _ ((Hom.base h).comp θ) c ↔ φ _ θ c by
        rw [← eψ]; rfl).trans iff.symm)
      hc trivial
  funext Δ' ρ c
  exact propext ⟨fun H => (key (hψ'.1 _ _ _ H).1).1 H, fun H => (key H.1).2 H⟩

end Univ

/-- **Witnesses of every form lift along paths**, each in exactly one way. -/
theorem Lifts.all : ∀ s : Form, Lifts S R s
  | .leaf => Lifts.leaf
  | .pair s t => Lifts.pair (all s) (all t)
  | .fn s t => Lifts.fn (all s) (all t)
  | .univ => Lifts.univ
  | .nat => Lifts.nat
  | .none => Lifts.none

end ComputationalPaths.DependentPath
