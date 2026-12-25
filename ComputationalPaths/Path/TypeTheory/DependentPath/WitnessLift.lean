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
the functions (`Lifts.fn`).

A witness `φ` of a function over `Δ` has to give values in every world over `Δ.path a`.  Such
a world names an end `b` with a path from `a`, and an argument `c` at this end.  Four steps
lead from there to a value of `φ` (`Steps`):

1. `c` is the end of a path `k` from a transport `ĉ[b, p]`, so its witness comes from a
   witness at the start of `k`;
2. `ĉ[b, p]` is `ĉ` at the end of a path, so its witness comes from a witness of `ĉ`;
3. `ĉ` at `(a, refl a)` is over `Δ`, so `φ` gives a value there, which has one lift to `ĉ`;
4. the value at `(b, p)` has one lift along `k`, and the end of `k` is the point `c`.

The transport and the path `k` come from one universal case (`exists_universal_filler`), so
the steps commute strictly with maps of worlds (`Steps.res`).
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

/-- `y` is the value at `(ρ, c, x)` that the function `φ` over `Δ` gives: `(ρ, c, x)` moves
along `k` to a transport, and from there back along the path of `ρ` to a point over `Δ`. -/
def Steps (h : Δ.Has a A) (f : Tm S) (X : Ty S) (z k : Tm S) (φ : Val (.fn s t) Δ)
    (ρ : Hom Δ' (Δ.path h)) (c : Tm S) (x : Val s Δ') (y : Val t Δ') : Prop :=
  ∃ (h₁ : Δ'.Has (alongSub X a (z.subst (cons c ρ.sub)) ρ.sub) (X.subst ρ.sub))
    (hk : Δ'.Has (k.subst (cons c ρ.sub)) (.id (X.subst ρ.sub)
      (alongSub X a (z.subst (cons c ρ.sub)) ρ.sub) c))
    (x₁ : Val s (Δ'.path h₁)) (x₂ : Val s (Δ'.path (start_ok h ρ)))
    (y₂ : Val t (Δ'.path (start_ok h ρ))) (y₁ : Val t (Δ'.path h₁)),
    (Good s (.var 1) x₁ ∧ res (Hom.at h₁ hk) x₁ = x) ∧
    (Good s (filler X a (z.subst (cons c ρ.sub)) ρ.sub) x₂ ∧
      res (Hom.at _ (along_ok h ρ)) x₂ = res (Hom.base h₁) x₁) ∧
    (Good t (.app (f.subst (square h ρ).sub) (filler X a (z.subst (cons c ρ.sub)) ρ.sub)) y₂ ∧
      res (Hom.base (start_ok h ρ)) y₂ = φ Δ' ((Hom.back h).comp ρ)
        ((filler X a (z.subst (cons c ρ.sub)) ρ.sub).subst (Hom.base (start_ok h ρ)).sub)
        (res (Hom.base (start_ok h ρ)) x₂)) ∧
    (Good t (.app (f.subst (ρ.comp (Hom.back h₁)).sub) (.var 1)) y₁ ∧
      res (Hom.base h₁) y₁ = res (Hom.at _ (along_ok h ρ)) y₂) ∧
    res (Hom.at h₁ hk) y₁ = y

end Steps

/-- What a filler for all worlds gives. -/
def IsFiller (h : Δ.Has a A) (X : Ty S) (z k : Tm S) : Prop :=
  ∀ {Δ' : World S R} (ρ : Hom Δ' (Δ.path h)) {c : Tm S}, Δ'.Has c (X.subst ρ.sub) →
    Δ'.Has (z.subst (cons c ρ.sub)) (X.subst (startSub a ρ.sub)) ∧
    Δ'.Has (k.subst (cons c ρ.sub)) (.id (X.subst ρ.sub)
      (alongSub X a (z.subst (cons c ρ.sub)) ρ.sub) c)

section Values

variable {h : Δ.Has a A} {z k : Tm S} {φ : Val (.fn s t) Δ} {ρ : Hom Δ' (Δ.path h)}
  {x : Val s Δ'} {y y' : Val t Δ'}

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

variable (F : IsFiller h X z k) (hf : (Δ.path h).Has f (.pi X Y)) (Hs : Lifts S R s)
  (Ht : Lifts S R t) (es : form X = s) (et : form Y = t)

include F hf Hs Ht es et

theorem Steps.unique (hc : Δ'.Has c (X.subst ρ.sub)) (H : Steps h f X z k φ ρ c x y)
    (H' : Steps h f X z k φ ρ c x y') : y = y' := by
  obtain ⟨h₁, hk, x₁, x₂, y₂, y₁, a₁, a₂, b₂, b₁, rfl⟩ := H
  obtain ⟨_, _, x₁', x₂', y₂', y₁', a₁', a₂', b₂', b₁', rfl⟩ := H'
  have hz := (F ρ hc).1
  obtain rfl : x₁ = x₁' := Hs.at_inj h₁ (Hom.end_ok h₁) (by simpa only [form_ren, form_subst]) hk
    a₁.1 a₁'.1 (a₁.2.trans a₁'.2.symm)
  obtain rfl : x₂ = x₂' := Hs.at_inj _ (filler_ok hf.regular.2.pi_inv.2.1 hz)
    ((form_subst _ _).trans es) (along_ok h ρ) a₂.1 a₂'.1 (a₂.2.trans a₂'.2.symm)
  obtain ⟨T, hT, e⟩ := app_filler_ok hf hz
  obtain rfl : y₂ = y₂' := Ht.base_inj _ hT (e.trans et) b₂.1 b₂'.1 (b₂.2.trans b₂'.2.symm)
  obtain ⟨T, hT, e⟩ := app_end_ok hf h₁
  obtain rfl : y₁ = y₁' := Ht.base_inj _ hT (e.trans et) b₁.1 b₁'.1 (b₁.2.trans b₁'.2.symm)
  rfl

theorem Steps.exists (hφ : Good (.fn s t) (f.subst (Hom.base h).sub) φ)
    (hc : Δ'.Has c (X.subst ρ.sub)) (hx : Good s c x) : ∃ y, Steps h f X z k φ ρ c x y := by
  obtain ⟨hz, hk⟩ := F ρ hc
  have h₁ := hk.regular.2.id_inv.2.1
  obtain ⟨x₁, a₁, e₁⟩ := Hs.at_surj h₁ (Hom.end_ok h₁) (by simpa only [form_ren, form_subst]) hk hx
  have hF := filler_ok hf.regular.2.pi_inv.2.1 hz
  obtain ⟨x₂, a₂, e₂⟩ := Hs.at_surj _ hF ((form_subst _ _).trans es) (along_ok h ρ)
    (y := res (Hom.base h₁) x₁) (by rw [filler_at]; exact a₁.res (Hom.base h₁))
  obtain ⟨T, hT, e⟩ := app_filler_ok hf hz
  have eb : (f.subst (square h ρ).sub).subst (Hom.base (start_ok h ρ)).sub =
      (f.subst (Hom.base h).sub).subst ((Hom.back h).comp ρ).sub := by
    rw [← Hom.subst_comp, ← Hom.subst_comp, square_base]
  obtain ⟨y₂, b₂, d₂, _⟩ := Ht _ hT (e.trans et) (φ Δ' ((Hom.back h).comp ρ)
      ((filler X a (z.subst (cons c ρ.sub)) ρ.sub).subst (Hom.base (start_ok h ρ)).sub)
      (res (Hom.base (start_ok h ρ)) x₂)) (by
    have hT := hT.sub (Hom.base (start_ok h ρ))
    simp only [Exp.subst, eb] at hT ⊢
    exact (hφ.1 _ _ _ _ ⟨_, hT⟩ (a₂.res _)).1)
  obtain ⟨T, hT, e⟩ := app_end_ok hf h₁
  obtain ⟨y₁, b₁, d₁, _⟩ := Ht _ hT (e.trans et) (res (Hom.at _ (along_ok h ρ)) y₂) (by
    have := b₂.res (Hom.at _ (along_ok h ρ))
    simp only [Exp.subst, filler_at, ← Hom.subst_comp, square_at] at this ⊢
    rwa [Hom.assoc, Hom.base, Hom.back_at, Hom.comp_id])
  exact ⟨_, h₁, hk, x₁, x₂, y₂, y₁, ⟨a₁, e₁⟩, ⟨a₂, e₂⟩, ⟨b₂, d₂⟩, ⟨b₁, d₁⟩, rfl⟩

omit F hf Hs Ht es et in
theorem Steps.good (H : Steps h f X z k φ ρ c x y) : Good t (.app (f.subst ρ.sub) c) y := by
  obtain ⟨h₁, hk, x₁, x₂, y₂, y₁, a₁, a₂, b₂, b₁, rfl⟩ := H
  have := b₁.1.res (Hom.at h₁ hk)
  simp only [Exp.subst, ← Hom.subst_comp] at this
  rwa [Hom.assoc, Hom.back_at, Hom.comp_id] at this

/-- **Restriction does not depend on the way.**  If `φ` is the restriction of a witness `ψ`
over `Δ.path a`, then the four steps give the values of `ψ`. -/
theorem Steps.eq_of_good {ψ : Val (.fn s t) (Δ.path h)} (hψ : Good (.fn s t) f ψ)
    (hc : Δ'.Has c (X.subst ρ.sub)) (H : Steps h f X z k (res (Hom.base h) ψ) ρ c x y) :
    y = ψ Δ' ρ c x := by
  obtain ⟨h₁, hk, x₁, x₂, y₂, y₁, a₁, a₂, b₂, b₁, rfl⟩ := H
  have hz := (F ρ hc).1
  have hF := filler_ok hf.regular.2.pi_inv.2.1 hz
  obtain ⟨T, hT, e⟩ := app_filler_ok hf hz
  obtain ⟨g₂, n₂⟩ := hψ.1 _ (square h ρ) _ x₂ ⟨_, hT⟩ a₂.1
  obtain rfl := Ht.base_inj _ hT (e.trans et) b₂.1 g₂ (by
    rw [b₂.2, ← n₂, square_base]; rfl)
  obtain ⟨T, hT, e⟩ := app_end_ok hf h₁
  obtain ⟨g₁, n₁⟩ := hψ.1 _ (ρ.comp (Hom.back h₁)) _ x₁ ⟨_, hT⟩ a₁.1
  obtain rfl := Ht.base_inj _ hT (e.trans et) b₁.1 g₁ (by
    rw [b₁.2, ← n₂, ← n₁, a₂.2, filler_at, square_at, Hom.assoc, Hom.base, Hom.back_at,
      Hom.comp_id]; rfl)
  rw [← n₁, a₁.2, Hom.assoc, Hom.back_at, Hom.comp_id]; rfl

/-- Over `Δ` itself the four steps give the values of `φ`. -/
theorem Steps.eq_of_base (hφ : Good (.fn s t) (f.subst (Hom.base h).sub) φ) {θ : Hom Δ' Δ}
    (hc : Δ'.Has c (X.subst ((Hom.base h).comp θ).sub))
    (H : Steps h f X z k φ ((Hom.base h).comp θ) c x y) : y = φ Δ' θ c x := by
  obtain ⟨h₁, hk, x₁, x₂, y₂, y₁, a₁, a₂, b₂, b₁, rfl⟩ := H
  have eb : Hom.at _ (along_ok h ((Hom.base h).comp θ)) =
      Hom.base (start_ok h ((Hom.base h).comp θ)) := rfl
  obtain ⟨T, hT, e⟩ := app_end_ok hf h₁
  have ef : f.subst (((Hom.base h).comp θ).comp (Hom.back h₁)).sub =
      (f.subst (Hom.base h).sub).subst (θ.comp (Hom.back h₁)).sub := by
    rw [Hom.assoc, Hom.subst_comp]
  obtain ⟨g₁, n₁⟩ := hφ.1 _ (θ.comp (Hom.back h₁)) _ x₁ ⟨_, ef ▸ hT⟩ a₁.1
  rw [← ef] at g₁
  obtain rfl := Ht.base_inj _ hT (e.trans et) b₁.1 g₁ (by
    have eθ : (θ.comp (Hom.back h₁)).comp (Hom.base h₁) = θ :=
      (Hom.assoc _ _ _).trans (Hom.comp_id θ)
    rw [b₁.2, eb, b₂.2, ← n₁, ← a₂.2, eb, eθ]
    exact congrArg (fun q => φ Δ' θ q (DependentPath.res (Hom.base _) x₂)) (filler_at X _))
  rw [← n₁, a₁.2, Hom.assoc, Hom.back_at, Hom.comp_id]; rfl

omit hf Hs Ht es et in
/-- The four steps commute with maps of worlds. -/
theorem Steps.res (hf : (Δ.path h).Has f (.pi X Y))
    (hφ : Good (.fn s t) (f.subst (Hom.base h).sub) φ)
    (hc : Δ'.Has c (X.subst ρ.sub)) (θ : Hom Δ'' Δ') (H : Steps h f X z k φ ρ c x y) :
    Steps h f X z k φ (ρ.comp θ) (c.subst θ.sub) (DependentPath.res θ x)
      (DependentPath.res θ y) := by
  obtain ⟨h₁, hk, x₁, x₂, y₂, y₁, a₁, a₂, b₂, b₁, rfl⟩ := H
  have hz := (F ρ hc).1
  have hF := filler_ok hf.regular.2.pi_inv.2.1 hz
  have hc' : Δ''.Has (c.subst θ.sub) (X.subst (ρ.comp θ).sub) := by
    rw [Hom.subst_comp]; exact hc.sub θ
  have hk' := (F (ρ.comp θ) hc').2
  have h₁' := hk'.regular.2.id_inv.2.1
  have es : ∀ u : Tm S, u.subst (cons (c.subst θ.sub) (ρ.comp θ).sub) =
      (u.subst (cons c ρ.sub)).subst θ.sub := fun u => by
    rw [Exp.subst_subst]
    congr 1; funext i; cases i <;> rfl
  have eA : alongSub X a (z.subst (cons (c.subst θ.sub) (ρ.comp θ).sub)) (ρ.comp θ).sub =
      (alongSub X a (z.subst (cons c ρ.sub)) ρ.sub).subst θ.sub := by
    have e₁ := subst_lift₂_comp X (fun i => ρ.sub (i + 2)) θ.sub
    have e₂ := Exp.subst_subst a (fun i => ρ.sub (i + 2)) θ.sub
    simp only [es, alongSub, Exp.subst, ← e₁, e₂]; rfl
  have eF : filler X a (z.subst (cons (c.subst θ.sub) (ρ.comp θ).sub)) (ρ.comp θ).sub =
      (filler X a (z.subst (cons c ρ.sub)) ρ.sub).subst (lift (lift θ.sub)) := by
    have e₁ := subst_lift₂_comp X (fun i => ρ.sub (i + 2)) θ.sub
    have e₂ := Exp.subst_subst a (fun i => ρ.sub (i + 2)) θ.sub
    simp only [es, filler, jOver_subst, ← e₁, e₂]; rfl
  let θ₁ := Hom.over h₁ θ h₁' (Hom.subst_comp _ _ _) eA
  let θ₀ := Hom.over (start_ok h ρ) θ (start_ok h (ρ.comp θ)) (by
    rw [← Hom.subst_comp, Hom.assoc]) (by rw [← Hom.subst_comp, Hom.assoc])
  have sq : (square h ρ).comp θ₀ = square h (ρ.comp θ) := by
    refine Hom.ext (funext fun i => ?_)
    rcases i with _ | _ | i
    · rfl
    · rfl
    · change ((ρ.sub (i + 2)).subst (Hom.back (start_ok h ρ)).sub).subst θ₀.sub =
        ((ρ.sub (i + 2)).subst θ.sub).subst (Hom.back (start_ok h (ρ.comp θ))).sub
      rw [Exp.subst_subst, Exp.subst_subst]; rfl
  have eF' : (filler X a (z.subst (cons c ρ.sub)) ρ.sub).subst θ₀.sub =
      filler X a (z.subst (cons (c.subst θ.sub) (ρ.comp θ).sub)) (ρ.comp θ).sub := by
    rw [eF, Hom.over_sub]
  have at₁ : θ₁.comp (Hom.at h₁' hk') = (Hom.at h₁ hk).comp θ :=
    Hom.over_at_eq h₁ θ h₁' _ _ hk hk' rfl (es k)
  have at₀ : θ₀.comp (Hom.at _ (along_ok h (ρ.comp θ))) = (Hom.at _ (along_ok h ρ)).comp θ :=
    Hom.over_at_eq _ θ _ _ _ _ _ rfl rfl
  have ba₁ : θ₁.comp (Hom.base h₁') = (Hom.base h₁).comp θ := Hom.over_base_eq h₁ θ h₁' _ _
  have ba₀ : θ₀.comp (Hom.base (start_ok h (ρ.comp θ))) = (Hom.base (start_ok h ρ)).comp θ :=
    Hom.over_base_eq _ θ _ _ _
  refine ⟨h₁', hk', DependentPath.res θ₁ x₁, DependentPath.res θ₀ x₂, DependentPath.res θ₀ y₂,
    DependentPath.res θ₁ y₁, ⟨a₁.1.res θ₁, ?_⟩, ⟨eF' ▸ a₂.1.res θ₀, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [res_res, at₁, ← res_res, a₁.2]
  · rw [res_res, res_res, at₀, ba₁, ← res_res, a₂.2, res_res]
  · have := b₂.1.res θ₀
    simp only [Exp.subst, eF', ← Hom.subst_comp, sq] at this
    exact this
  · obtain ⟨T, hT, _⟩ := app_filler_ok hf hz
    have hT := hT.sub (Hom.base (start_ok h ρ))
    have eb : (f.subst (square h ρ).sub).subst (Hom.base (start_ok h ρ)).sub =
        (f.subst (Hom.base h).sub).subst ((Hom.back h).comp ρ).sub := by
      rw [← Hom.subst_comp, ← Hom.subst_comp, square_base]
    simp only [Exp.subst, eb] at hT
    rw [res_res, res_res, ba₀, ← res_res, ← res_res, b₂.2,
      ← (hφ.1 _ _ _ _ ⟨_, hT⟩ (a₂.1.res _)).2, ← eF', ← Hom.subst_comp, ← Hom.subst_comp, ba₀,
      Hom.assoc]
  · have := b₁.1.res θ₁
    simp only [Exp.subst, ← Hom.subst_comp] at this
    rwa [Hom.assoc, show (Hom.back h₁).comp θ₁ = θ.comp (Hom.back h₁') from rfl,
      ← Hom.assoc] at this
  · rw [res_res, res_res, ba₁, at₀, ← res_res, b₁.2, res_res]
  · rw [res_res, res_res, at₁]

end Values

/-! ## All witnesses lift -/

/-- The argument of an application has the type that the function expects. -/
theorem World.Has.arg_ok {T : Ty S} (hf : Δ.Has f (.pi X Y)) (h : Δ.Has (.app f c) T) :
    Δ.Has c X := by
  cases h with
  | app _ _ _ hf' hc =>
      obtain ⟨rfl, _⟩ := Exp.pi.inj (hf.unique hf')
      exact hc

open Classical in
theorem Lifts.fn (Hs : Lifts S R s) (Ht : Lifts S R t) : Lifts S R (.fn s t) := by
  intro Δ A T a f h hf eT φ hφ
  obtain ⟨X, Y, rfl⟩ : ∃ X Y, T = .pi X Y := by
    cases T <;> simp only [form, reduceCtorEq] at eT ⊢
    exact ⟨_, _, rfl⟩
  simp only [form, Form.fn.injEq] at eT
  obtain ⟨es, et⟩ := eT
  obtain ⟨z, k, F⟩ := exists_universal_filler h hf.regular.2.pi_inv.2.1
  have F : IsFiller h X z k := F
  let ψ : Val (.fn s t) (Δ.path h) := fun Δ' ρ c x =>
    if H : (∃ T, Δ'.Has (.app (f.subst ρ.sub) c) T) ∧ Good s c x ∧
      ∃ y, Steps h f X z k φ ρ c x y then H.2.2.choose else .dflt t Δ'
  have hc : ∀ {Δ' : World S R} {ρ : Hom Δ' (Δ.path h)} {c : Tm S},
      (∃ T, Δ'.Has (.app (f.subst ρ.sub) c) T) → Δ'.Has c (X.subst ρ.sub) := fun {_ ρ _} ⟨T, hT⟩ =>
    Has.arg_ok (hf.sub ρ) hT
  have hψ : ∀ {Δ' : World S R} {ρ : Hom Δ' (Δ.path h)} {c : Tm S} {x : Val s Δ'},
      (∃ T, Δ'.Has (.app (f.subst ρ.sub) c) T) → Good s c x →
        Steps h f X z k φ ρ c x (ψ Δ' ρ c x) := by
    intro Δ' ρ c x hT hx
    have H := Steps.exists F hf Hs Ht es et hφ (hc hT) hx
    simp only [ψ, dif_pos (show _ ∧ _ ∧ _ from ⟨hT, hx, H⟩)]
    exact Exists.choose_spec _
  refine ⟨ψ, ⟨fun Δ' ρ c x hT hx => ⟨(hψ hT hx).good, fun Δ'' θ => ?_⟩, fun Δ' ρ c x hn => ?_⟩,
    ?_, fun ψ' hψ' eψ => ?_⟩
  · refine Steps.unique F hf Hs Ht es et (hc ?_) (hψ ?_ (hx.res θ))
      ((hψ hT hx).res F hf hφ (hc hT) θ) <;>
    · obtain ⟨T, hT⟩ := hT
      have := hT.sub θ
      rw [Exp.subst, ← Hom.subst_comp] at this
      exact ⟨_, this⟩
  · exact dif_neg fun H => hn ⟨H.1, H.2.1⟩
  · funext Δ' θ c x
    by_cases H : (∃ T, Δ'.Has (.app (f.subst ((Hom.base h).comp θ).sub) c) T) ∧ Good s c x
    · exact Steps.eq_of_base F hf Hs Ht es et hφ (hc H.1) (hψ H.1 H.2)
    · rw [show res (Hom.base h) ψ Δ' θ c x = ψ Δ' ((Hom.base h).comp θ) c x from rfl,
        show ψ Δ' ((Hom.base h).comp θ) c x = .dflt t Δ' from
          dif_neg fun H' => H ⟨H'.1, H'.2.1⟩]
      rw [Hom.subst_comp] at H
      exact (hφ.2 Δ' θ c x H).symm
  · funext Δ' ρ c x
    by_cases H : (∃ T, Δ'.Has (.app (f.subst ρ.sub) c) T) ∧ Good s c x
    · subst eψ
      exact (Steps.eq_of_good F hf Hs Ht es et hψ' (hc H.1) (hψ H.1 H.2)).symm
    · rw [hψ'.2 Δ' ρ c x H]
      exact (show ψ Δ' ρ c x = .dflt t Δ' from dif_neg fun H' => H ⟨H'.1, H'.2.1⟩).symm

/-- **Witnesses of every form lift along paths**, each in exactly one way. -/
theorem Lifts.all : ∀ s : Form, Lifts S R s
  | .leaf => Lifts.leaf
  | .pair s t => Lifts.pair (all s) (all t)
  | .fn s t => Lifts.fn (all s) (all t)
  | .none => Lifts.none

end ComputationalPaths.DependentPath
