/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.OpenOldPaths
import ComputationalPaths.Path.TypeTheory.DependentPath.NoNewLoopsFunctions
import ComputationalPaths.Path.TypeTheory.DependentPath.Triangle

/-!
# When an added constant creates nothing

Let `D` be a type of the calculus in a context `Γ`.  To add a constant of type `D` is to work in
the context `D :: Γ`.  The constant *adds nothing* (`AddsNothing R Γ D`) if every term that uses it,
of any type of the old context, is connected to a term that does not use it.

* `addsNothing_iff`: a constant of type `D` adds nothing exactly when `D` is contractible, that is
  when the choices for the constant are unique up to paths.
* `addsNothing₂_iff`: the same for a group of two constants, such as a constant and a path that
  comes with it.  The choices for the group are the pairs.
* `addsNothing₂_singleton`: a constant together with a path to it from an old term adds nothing.
* `Contractible.pi_addsNothing`: a constant with a parameter adds nothing if its value at each
  argument is unique up to paths.
* `path_adds`: a new path between two vertices always adds something, in a calculus whose own rules
  create no path between vertices.
* `AddsNothing.connected`: if a constant of type `D` adds nothing, any two old terms of type `D` are
  connected.  So a new loop at a vertex adds something as soon as there is a nontrivial loop there
  (`not_addsNothing_of_loop`).

The terms of *all* old types have to be tested.  It is not enough to look at the paths between base
points: a new point of a family without points creates no new path between base points, but it does
add something, namely itself (`point_adds_no_basePath`, `point_adds`).

These results are about constants of one type.  With functions and a universe this includes a rule
for all types with a code, and for all families of them, since such a rule is one function.  A rule
for *all* types, such as the triangle rule for pairs, is not a constant in this sense and is not
covered here.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement Relations Exp

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-- **The choices are unique up to paths**: `D` has a term that is connected to a variable of type
`D`. -/
def Contractible (R : Relations G) (Γ : Ctx S) (D : Ty S) : Prop :=
  ∃ a, Derivable R (tm Γ a D) ∧ Connected R (D :: Γ) D.wk a.wk (.var 0)

/-- **A constant of type `D` adds nothing**: every term that uses it, of an old type, is connected
to an old term. -/
def AddsNothing (R : Relations G) (Γ : Ctx S) (D : Ty S) : Prop :=
  ∀ (A : Ty S) (t : Tm S), Derivable R (ty Γ A) → Derivable R (tm (D :: Γ) t A.wk) →
    ∃ t₀, Derivable R (tm Γ t₀ A) ∧ Connected R (D :: Γ) A.wk t₀.wk t

/-- **A group of two constants adds nothing.**  The type `E` of the second constant may mention
the first one. -/
def AddsNothing₂ (R : Relations G) (Γ : Ctx S) (D E : Ty S) : Prop :=
  ∀ (A : Ty S) (t : Tm S), Derivable R (ty Γ A) → Derivable R (tm (E :: D :: Γ) t A.wk.wk) →
    ∃ t₀, Derivable R (tm Γ t₀ A) ∧ Connected R (E :: D :: Γ) A.wk.wk t₀.wk.wk t

variable {Γ : Ctx S} {A D E : Ty S}

/-! ## One constant -/

/-- A term under a binder, moved to the context that already has that variable. -/
theorem wkUnder_inst_wk {k : Kind} (t : Exp S k) (a : Tm S) :
    (t.ren (liftRen Nat.succ)).subst (inst a.wk) = (t.subst (inst a)).wk := by
  exact (Derivable.inst_ren t a Nat.succ).symm

/-- A term of an old type that uses the constant, applied to another variable of that type. -/
theorem Derivable.wkUnder_tm {t : Tm S} (hΓ : Derivable R (ctx Γ)) (hD : Derivable R (ty Γ D))
    (ht : Derivable R (tm (D :: Γ) t A.wk)) :
    Derivable R (tm (D.wk :: D :: Γ) (t.ren (liftRen Nat.succ)) A.wk.wk) := by
  have := ht.renStable _ _ ((hΓ.cons hD).cons (hD.wk_ty (hΓ.cons hD))) ((RenOk.wk Γ D).lift D)
  rwa [Derivable.wk_ren] at this

/-- **Enough**: a constant whose choices are unique up to paths adds nothing. -/
theorem Contractible.addsNothing (hΓ : Derivable R (ctx Γ)) (hD : Derivable R (ty Γ D))
    (h : Contractible R Γ D) : AddsNothing R Γ D := by
  obtain ⟨a, ha, h⟩ := h
  intro A t hA ht
  have hc := hΓ.cons hD
  have := Connected.map hc (hD.wk_ty hc) (hA.wk_ty hc) (ha.wk_tm hc) (.var hc .zero)
    (Derivable.wkUnder_tm hΓ hD ht) h
  rw [wkUnder_inst_wk, wkUnder_inst_zero] at this
  exact ⟨t.subst (inst a), by simpa using Derivable.inst_tm hΓ ht ha, this⟩

/-- **A constant adds nothing exactly when the choices for it are unique up to paths.** -/
theorem addsNothing_iff (hΓ : Derivable R (ctx Γ)) (hD : Derivable R (ty Γ D)) :
    AddsNothing R Γ D ↔ Contractible R Γ D :=
  ⟨fun h => h D (.var 0) hD (.var (hΓ.cons hD) .zero), fun h => h.addsNothing hΓ hD⟩

/-- Any two terms of a contractible type are connected. -/
theorem Contractible.connected (hΓ : Derivable R (ctx Γ)) (hD : Derivable R (ty Γ D))
    (h : Contractible R Γ D) {x y : Tm S} (hx : Derivable R (tm Γ x D))
    (hy : Derivable R (tm Γ y D)) : Connected R Γ D x y := by
  obtain ⟨a, ha, p, hp⟩ := h
  have key : ∀ {z : Tm S}, Derivable R (tm Γ z D) → Connected R Γ D a z := fun {z} hz =>
    ⟨_, by simpa [Exp.subst] using Derivable.inst_tm hΓ hp hz⟩
  exact ((key hx).sym hΓ hD ha hx).tr hΓ hD hx ha hy (key hy)

/-- If a constant of type `D` adds nothing, any two old terms of type `D` are connected. -/
theorem AddsNothing.connected (hΓ : Derivable R (ctx Γ)) (hD : Derivable R (ty Γ D))
    (h : AddsNothing R Γ D) {x y : Tm S} (hx : Derivable R (tm Γ x D))
    (hy : Derivable R (tm Γ y D)) : Connected R Γ D x y :=
  ((addsNothing_iff hΓ hD).1 h).connected hΓ hD hx hy

/-- **A new loop at a vertex adds something** if the presented groupoid has a nontrivial loop
there. -/
theorem not_addsNothing_of_loop {v : G.Vertex} {p : BasePath G v v}
    (hp : ¬ BaseEqR R p (.refl v)) :
    ¬ AddsNothing R [] (.id .base (.vertex v) (.vertex v) : Ty S) := fun h =>
  hp ((connected_quote_iff_of_generated .nil .nil).1
    (h.connected .nil (.id (.base .nil) (.vertex v .nil) (.vertex v .nil))
      (.quote .nil p) (.quote .nil (.refl v))))

/-! ## A constant and what comes with it -/

theorem subst_shift {k : Kind} (t : Exp S k) : t.subst (fun i => .var (i + 1)) = t.wk := by
  rw [Exp.wk, Exp.ren_eq_subst]

theorem SubOk.shift (hΓ : Derivable R (ctx (A :: Γ))) :
    SubOk R Γ (A :: Γ) (fun i => .var (i + 1)) := fun i C l => by
  rw [subst_shift]; exact .var hΓ l.succ

section Two

variable (hΓ : Derivable R (ctx Γ)) (hD : Derivable R (ty Γ D)) (hE : Derivable R (ty (D :: Γ) E))
include hΓ hD hE

/-- The type of the second constant, over the context of the group. -/
theorem Derivable.wkUnder₂_group :
    Derivable R (ty (D.wk.wk :: E :: D :: Γ) E.wkUnder.wkUnder) :=
  .wkUnder ((hΓ.cons hD).cons hE) (hD.wk_ty (hΓ.cons hD)) (.wkUnder (hΓ.cons hD) hD hE)

/-- The pair of the two constants. -/
theorem Derivable.pair_group : Derivable R (tm (E :: D :: Γ)
    (.pair E.wkUnder.wkUnder (.var 1) (.var 0)) (Exp.sig D E).wk.wk) := by
  have hc := (hΓ.cons hD).cons hE
  exact .pair ((hD.wk_ty (hΓ.cons hD)).wk_ty hc) (.wkUnder₂_group hΓ hD hE) (.var hc (.succ .zero))
    (by rw [wkUnder_end]; exact .var hc .zero)

/-- The two components of a variable pair take the place of the two constants. -/
theorem SubOk.components : SubOk R (E :: D :: Γ) (.sig D E :: Γ)
    (DependentPath.cons (.snd (.var 0)) (DependentPath.cons (.fst (.var 0))
      fun i => .var (i + 1))) := by
  have hc := hΓ.cons (.sig hD hE)
  have hD' := hD.wk_ty hc
  have hE' := Derivable.wkUnder hc hD hE
  have hs := Derivable.var hc .zero
  refine ((SubOk.shift hc).cons (by rw [subst_shift]; exact .fst hD' hE' hs)).cons ?_
  have e : E.subst (DependentPath.cons (.fst (.var 0)) fun i => .var (i + 1)) =
      E.wkUnder.subst (inst (.fst (.var 0))) := by
    rw [Exp.wkUnder, Exp.subst_ren]
    exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)
  rw [e]
  exact .snd hD' hE' hs

/-- **Enough, for two constants**: if the pairs are unique up to paths, the group adds nothing. -/
theorem Contractible.addsNothing₂ (h : Contractible R Γ (.sig D E)) : AddsNothing₂ R Γ D E := by
  intro A t hA ht
  have hS := Derivable.sig hD hE
  have hc := (hΓ.cons hD).cons hE
  have hD' := (hD.wk_ty (hΓ.cons hD)).wk_ty hc
  have hE' := Derivable.wkUnder₂_group hΓ hD hE
  have hA' := (hA.wk_ty (hΓ.cons hD)).wk_ty hc
  have hP := Derivable.pair_group hΓ hD hE
  -- replace the constants in `t` by the components of one variable pair
  have ht' := ht.subStable _ _ (hΓ.cons hS) (.components hΓ hD hE)
  rw [wk_subst_cons, wk_subst_cons, subst_shift] at ht'
  obtain ⟨t₀, ht₀, p, hp⟩ := h.addsNothing hΓ hS A _ hA ht'
  refine ⟨t₀, ht₀, ?_⟩
  -- and the variable pair by the pair of the constants
  have hp' := hp.subStable _ _ hc ((SubOk.shift₂ hc).cons (by rw [subst_shift₂]; exact hP))
  simp only [Exp.subst, wk_subst_cons, subst_shift₂] at hp'
  -- the components of that pair are the constants, up to the two beta steps
  have hv₁ : Derivable R (tm (E :: D :: Γ) (.var 1) D.wk.wk) := .var hc (.succ .zero)
  have hv₀ : Derivable R (tm (E :: D :: Γ) (.var 0) (E.wkUnder.wkUnder.subst (inst (.var 1)))) := by
    rw [wkUnder_end]; exact .var hc .zero
  have hh := ht.renStable (D.wk.wk :: E :: D :: Γ |> (E.wkUnder.wkUnder :: ·))
    (liftRen (liftRen (· + 2))) (hc.cons hD' |>.cons hE') (by
      have h₂ : RenOk Γ (E :: D :: Γ) (· + 2) := fun i C l => by
        have : C.ren (· + 2) = C.wk.wk := by rw [Exp.wk, Exp.wk, Exp.ren_ren]
        rw [this]; exact l.succ.succ
      have e₁ : D.ren (· + 2) = D.wk.wk := by rw [Exp.wk, Exp.wk, Exp.ren_ren]
      have e₂ : E.ren (liftRen (· + 2)) = E.wkUnder.wkUnder := by
        rw [Exp.wkUnder, Exp.wkUnder, Exp.ren_ren]
        exact congrArg E.ren (by funext i; cases i <;> rfl)
      have := (h₂.lift D).lift E
      rwa [e₁, e₂] at this)
  have e₃ : A.wk.wk.ren (liftRen (liftRen (· + 2))) = A.wk.wk.wk.wk := by
    simp only [Exp.wk, Exp.ren_ren]; rfl
  rw [e₃] at hh
  have hβ := Derivable.map₂ hc hD' hE' hh hA' (.fst hD' hE' hP) hv₁ (.fstBeta hD' hE' hv₁ hv₀)
    (.snd hD' hE' hP) hv₀ (.sndBeta hD' hE' hv₁ hv₀)
  have e₄ : ∀ a b : Tm S, Tm.at₂ (t.ren (liftRen (liftRen (· + 2)))) a b =
      t.subst (DependentPath.cons b (DependentPath.cons a fun i => .var (i + 2))) := fun a b => by
    rw [Tm.at₂, Exp.subst_ren]
    exact Exp.subst_congr _ (by rintro (_ | _ | i) <;> rfl)
  have e₅ : t.subst (DependentPath.cons (.var 0) (DependentPath.cons (.var 1)
      fun i => .var (i + 2))) = t :=
    (Exp.subst_congr _ (by rintro (_ | _ | i) <;> rfl)).trans t.subst_var
  rw [e₄, e₄, e₅] at hβ
  have e₆ : (t.subst (DependentPath.cons (.snd (.var 0)) (DependentPath.cons (.fst (.var 0))
      fun i => .var (i + 1)))).subst (DependentPath.cons
        (.pair E.wkUnder.wkUnder (.var 1) (.var 0)) fun i => .var (i + 2)) =
      t.subst (DependentPath.cons (.snd (.pair E.wkUnder.wkUnder (.var 1) (.var 0)))
        (DependentPath.cons (.fst (.pair E.wkUnder.wkUnder (.var 1) (.var 0)))
          fun i => .var (i + 2))) := by
    rw [Exp.subst_subst]
    exact Exp.subst_congr _ (by rintro (_ | _ | i) <;> rfl)
  rw [e₆] at hp'
  exact Connected.tr hc hA' ((ht₀.wk_tm (hΓ.cons hD)).wk_tm hc)
    (by rw [← e₄]; exact .at₂ hc hh (.fst hD' hE' hP) (.snd hD' hE' hP)) ht ⟨_, hp'⟩ ⟨_, hβ⟩

/-- **Needed, for two constants.** -/
theorem AddsNothing₂.contractible (h : AddsNothing₂ R Γ D E) : Contractible R Γ (.sig D E) := by
  have hS := Derivable.sig hD hE
  have hcS := hΓ.cons hS
  have hs := Derivable.var (R := R) hcS .zero
  obtain ⟨s₀, hs₀, p, hp⟩ := h _ _ hS (.pair_group hΓ hD hE)
  refine ⟨s₀, hs₀, ?_⟩
  have hp' := hp.subStable _ _ hcS (.components hΓ hD hE)
  have e : (E.wkUnder.wkUnder).subst (lift (DependentPath.cons (.snd (.var 0))
      (DependentPath.cons (.fst (.var 0)) fun i => .var (i + 1)))) = E.wkUnder := by
    simp only [Exp.wkUnder, Exp.ren_ren, Exp.subst_ren]
    rw [Exp.ren_eq_subst]
    exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)
  rw [Exp.subst, wk_subst_cons, wk_subst_cons, wk_subst_cons, wk_subst_cons, subst_shift,
    subst_shift, Exp.subst, e] at hp'
  have hD' := hD.wk_ty hcS
  have hE' := Derivable.wkUnder hcS hD hE
  have hη := Derivable.pairEta hD' hE' hs
  exact Connected.tr hcS (hS.wk_ty hcS) (hs₀.wk_tm hcS)
    (.pair hD' hE' (.fst hD' hE' hs) (.snd hD' hE' hs)) hs ⟨_, hp'⟩ ⟨_, hη⟩

/-- **A group of two constants adds nothing exactly when the choices for the group are unique up to
paths.** -/
theorem addsNothing₂_iff : AddsNothing₂ R Γ D E ↔ Contractible R Γ (.sig D E) :=
  ⟨fun h => h.contractible hΓ hD hE, fun h => h.addsNothing₂ hΓ hD hE⟩

end Two

/-! ## A constant with a path to an old term -/

/-- A path from `a` gives a path from `(a, refl a)`. -/
theorem Connected.pair_path {a b p : Tm S} (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
    (ha : Derivable R (tm Γ a A)) (hb : Derivable R (tm Γ b A))
    (hp : Derivable R (tm Γ p (.id A a b))) :
    Connected R Γ (.sig A (.id A.wk a.wk (.var 0))) (.pair (.id A.wk a.wk (.var 0)) a (.refl a))
      (.pair (.id A.wk a.wk (.var 0)) b p) := by
  have hc := hΓ.cons hA
  have hE := Derivable.id (hA.wk_ty hc) (ha.wk_tm hc) (.var hc .zero)
  have hS := Derivable.sig hA hE
  have hs : Derivable R (tm Γ (.pair (.id A.wk a.wk (.var 0)) a (.refl a))
      (.sig A (.id A.wk a.wk (.var 0)))) :=
    .pair hA hE ha (by simpa [Exp.subst] using Derivable.refl hA ha)
  have := Connected.ind hA ha hb hp (.wk₂_ty hΓ hA ha hS) (.wk₂_tm hΓ hA ha hs)
    (Derivable.pair_group hΓ hA hE) (by
      simp only [Exp.wk_wk_inst₂, Exp.subst, wkUnder_lift_inst₂, cons_zero, cons_succ]
      exact .rfl hS hs)
  simpa only [Exp.wk_wk_inst₂, Exp.subst, wkUnder_lift_inst₂, cons_zero, cons_succ] using this

/-- The end of a path from `a`, together with the path, is unique up to paths. -/
theorem contractible_singleton {a : Tm S} (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
    (ha : Derivable R (tm Γ a A)) :
    Contractible R Γ (.sig A (.id A.wk a.wk (.var 0))) := by
  have hc := hΓ.cons hA
  have hE := Derivable.id (hA.wk_ty hc) (ha.wk_tm hc) (.var hc .zero)
  have hS := Derivable.sig hA hE
  have hcS := hΓ.cons hS
  have hsg : Derivable R (tm Γ (.pair (.id A.wk a.wk (.var 0)) a (.refl a))
      (.sig A (.id A.wk a.wk (.var 0)))) :=
    .pair hA hE ha (by simpa [Exp.subst] using Derivable.refl hA ha)
  refine ⟨_, hsg, ?_⟩
  have hA' := hA.wk_ty hcS
  have ha' := ha.wk_tm hcS
  have hE' := Derivable.wkUnder hcS hA hE
  have hs := Derivable.var (R := R) hcS .zero
  have h₁ := Derivable.fst hA' hE' hs
  have h₂ := Derivable.snd hA' hE' hs
  have hη := Derivable.pairEta hA' hE' hs
  have hw := hsg.wk_tm hcS
  have hq := Derivable.pair hA' hE' h₁ h₂
  have hSw := hS.wk_ty hcS
  simp only [Exp.wkUnder, Exp.ren, Derivable.wk_ren, Exp.subst, Exp.wk_inst, liftRen,
    cons_zero] at h₂ hη hq hw hSw hs
  have := Connected.pair_path hcS hA' ha' h₁ h₂
  simp only [Exp.ren, Derivable.wk_ren, liftRen]
  exact this.tr hcS hSw hw hq hs ⟨_, hη⟩

/-- **A constant together with a path to it from an old term adds nothing**, whatever its type
is. -/
theorem addsNothing₂_singleton {a : Tm S} (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
    (ha : Derivable R (tm Γ a A)) : AddsNothing₂ R Γ A (.id A.wk a.wk (.var 0)) :=
  (contractible_singleton hΓ hA ha).addsNothing₂ hΓ hA
    (.id (hA.wk_ty (hΓ.cons hA)) (ha.wk_tm (hΓ.cons hA)) (.var (hΓ.cons hA) .zero))

/-! ## A constant with parameters

With dependent functions, a constant that takes an argument `x : A` is a constant of type `.pi A B`.
With a universe, `A` may be `.univ` or a type of functions into it.  So this covers rules for all
types with a code, and for families of them. -/

/-- **Functions into types whose choices are unique**: if `B` is contractible over a variable of
type `A`, then `.pi A B` is contractible.  No rule on the values of extensionality is needed. -/
theorem Contractible.pi {B : Ty S} (hF : S.Functions) (hΓ : Derivable R (ctx Γ))
    (hA : Derivable R (ty Γ A)) (hB : Derivable R (ty (A :: Γ) B))
    (h : Contractible R (A :: Γ) B) : Contractible R Γ (.pi A B) := by
  obtain ⟨b, hb, p, hp⟩ := h
  have hc := hΓ.cons hA
  have hP := Derivable.pi hF hA hB
  have hf := Derivable.lam hF hA hB hb
  have hcP := hΓ.cons hP
  refine ⟨_, hf, ?_⟩
  have hA' := hA.wk_ty hcP
  have hB' := Derivable.wkUnder hcP hA hB
  have hv := Derivable.var (R := R) hcP .zero
  have hcA := hcP.cons hA'
  refine Connected.fnExt hF hcP hA' hB' (hf.wk_tm hcP) hv ?_
  -- the centre at the argument
  obtain ⟨q, hβ⟩ := Connected.lam_app_var hF hΓ hA hB hb
  have hβ' := hβ.renStable _ _ hcA ((RenOk.wk Γ (.pi A B)).lift A)
  change Derivable R (tm _ _ (.id _ (.app ((Exp.lam A B b).wk.ren (liftRen Nat.succ)) (.var 0))
    _)) at hβ'
  rw [Derivable.wk_ren] at hβ'
  -- the path from the centre to the value of the variable function
  have hw := Derivable.app_var hF hcP hA' hB' hv
  have hσ : SubOk R (B :: A :: Γ) (A.wk :: .pi A B :: Γ) (DependentPath.cons
      (.app (Exp.var 0).wk (.var 0)) (DependentPath.cons (.var 0) fun i => .var (i + 2))) :=
    ((SubOk.shift₂ hcA).cons (by rw [subst_shift₂]; exact .var hcA .zero)).cons (by
      have e : B.subst (DependentPath.cons (.var 0) fun i => .var (i + 2)) = B.wkUnder := by
        rw [Exp.wkUnder, Exp.ren_eq_subst]
        exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)
      rw [e]; exact hw)
  have hp' := hp.subStable _ _ hcA hσ
  have e : ∀ {k : Kind} (X : Exp S k), X.subst (DependentPath.cons (.var 0) fun i => .var (i + 2)) =
      X.ren (liftRen Nat.succ) := fun X => by
    rw [Exp.ren_eq_subst]
    exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)
  simp only [Exp.subst, wk_subst_cons, e, cons_zero] at hp'
  have hb' := hb.renStable _ _ hcA ((RenOk.wk Γ (.pi A B)).lift A)
  exact Connected.tr hcA hB' (.app_var hF hcP hA' hB' (hf.wk_tm hcP)) hb' hw
    ⟨_, hβ'⟩ ⟨_, hp'⟩

/-- **A constant with a parameter adds nothing** if its value at each argument is unique up to
paths. -/
theorem Contractible.pi_addsNothing {B : Ty S} (hF : S.Functions) (hΓ : Derivable R (ctx Γ))
    (hA : Derivable R (ty Γ A)) (hB : Derivable R (ty (A :: Γ) B))
    (h : Contractible R (A :: Γ) B) : AddsNothing R Γ (.pi A B) :=
  (h.pi hF hΓ hA hB).addsNothing hΓ (.pi hF hA hB)

/-! ## Paths between base points are not enough -/

/-- The type of the only variable of a context with one variable. -/
theorem Lookup.eq_of_single {i : Nat} {B : Ty S} (l : Lookup [A] i B) : B = A.wk := by
  cases l with
  | zero => rfl
  | succ l => cases l

/-- In a context with one point of a family, every composite is a composite of old edges. -/
theorem exists_oldPath {F : S.Sym} {v : G.Vertex}
    {a b : (genGraph [(.fam F (.vertex v) : Ty S)]).Vertex}
    (p : BasePath (genGraph _) a b) : ∃ (x y : G.Vertex) (q : BasePath G x y),
      (⟨a, b, p⟩ : Σ a b, BasePath (genGraph [(.fam F (.vertex v) : Ty S)]) a b) =
        ⟨.old x, .old y, oldPath _ q⟩ := by
  have hv : ∀ a : GenVertex [(.fam F (.vertex v) : Ty S)], ∃ x, a = .old x := by
    rintro (x | ⟨i, l⟩)
    · exact ⟨x, rfl⟩
    · exact nomatch (show _ = Exp.fam F (.vertex v) from l.eq_of_single)
  induction p with
  | edge e =>
    cases e with
    | old e => exact ⟨_, _, .edge e, rfl⟩
    | var i l => exact nomatch (show _ = Exp.fam F (.vertex v) from l.eq_of_single)
  | refl a => obtain ⟨x, rfl⟩ := hv a; exact ⟨x, x, .refl x, rfl⟩
  | symm p ih => obtain ⟨x, y, q, h⟩ := ih; cases h; exact ⟨_, _, .symm q, rfl⟩
  | trans p p' ih ih' =>
    obtain ⟨x, y, q, h⟩ := ih
    obtain ⟨y', z, q', h'⟩ := ih'
    cases h; cases h'
    exact ⟨_, _, .trans q q', rfl⟩

/-- **A new point of a family creates no new path between base points**, in a calculus whose rules
create none. -/
theorem point_adds_no_basePath (hS : S.Coherent) {F : S.Sym} {v x y : G.Vertex} {t : Tm S}
    (h : Derivable R (tm [.fam F (.vertex v)] t (.id .base (.vertex x) (.vertex y)))) :
    ∃ p : BasePath G x y, Connected R [.fam F (.vertex v)] (.id .base (.vertex x) (.vertex y)) t
      (quote S p) := by
  have hΓ : Derivable R (ctx [(.fam F (.vertex v) : Ty S)]) := .cons .nil (.fam F (.vertex v .nil))
  obtain ⟨p, hp⟩ := hS.exists_connected_ctxPath (a := .old x) (b := .old y) hΓ
    (Generated.nil.cons (.inr (.inr ⟨F, .old v, rfl⟩))) h
  obtain ⟨x', y', q, e⟩ := exists_oldPath p
  cases e
  exact ⟨q, by rwa [ctxPath_oldPath] at hp⟩

/-- **But it adds something** if the family has no points: the new point is connected to no old
term. -/
theorem point_adds (hS : S.Coherent) {F : S.Sym} (hF : ∀ v, IsEmpty (S.Pt F v)) (v : G.Vertex) :
    ¬ AddsNothing R [] (.fam F (.vertex v) : Ty S) := fun h =>
  have hD := Derivable.fam (R := R) F (.vertex v .nil)
  let ⟨_, ha, _⟩ := (addsNothing_iff .nil hD).1 h
  let ⟨w, _, x, _⟩ := hS.exists_connected_transport ha
  (hF w).elim x

/-! ## A new path between base points always adds something -/

/-- How often a composite uses the variable, with sign, in a context with one variable. -/
def newUses {v w : G.Vertex} : {a b : GenVertex [(.id .base (.vertex v) (.vertex w) : Ty S)]} →
    BasePath (genGraph _) a b → ℤ
  | _, _, .edge (.old _) => 0
  | _, _, .edge (.var _ _) => 1
  | _, _, .refl _ => 0
  | _, _, .symm p => -newUses p
  | _, _, .trans p q => newUses p + newUses q

theorem newUses_oldPath {v w x y : G.Vertex} (p : BasePath G x y) :
    newUses (S := S) (v := v) (w := w) (oldPath _ p) = 0 := by
  induction p with
  | edge | refl => rfl
  | symm p ih => simp only [oldPath, newUses, ih, neg_zero]
  | trans p q ih ih' => simp only [oldPath, newUses, ih, ih', add_zero]

theorem newUses_eq {v w : G.Vertex} {a b : (genGraph [(.id .base (.vertex v) (.vertex w) :
    Ty S)]).Vertex} {p q : BasePath (genGraph _) a b} (h : BaseEqR (genRel R _) p q) :
    newUses p = newUses q := by
  induction h with
  | law h =>
    induction h with
    | rfl => rfl
    | sym _ ih => exact ih.symm
    | tr _ _ ih ih' => exact ih.trans ih'
    | symm_congr _ ih => simp only [newUses, ih]
    | trans_congr _ _ ih ih' => simp only [newUses, ih, ih']
    | assoc => exact add_assoc _ _ _
    | refl_trans => exact zero_add _
    | trans_refl => exact add_zero _
    | trans_symm => exact add_neg_cancel _
    | symm_trans => exact neg_add_cancel _
  | rel r => obtain ⟨r⟩ := r; rw [newUses_oldPath, newUses_oldPath]
  | sym _ ih => exact ih.symm
  | tr _ _ ih ih' => exact ih.trans ih'
  | symm_congr _ ih => simp only [newUses, ih]
  | trans_congr _ _ ih ih' => simp only [newUses, ih, ih']

/-- **A new path between two vertices always adds something**, in a calculus whose own rules create
no path between vertices: it is connected to no old path. -/
theorem path_adds (hS : S.Coherent) (v w : G.Vertex) :
    ¬ AddsNothing R [] (.id .base (.vertex v) (.vertex w) : Ty S) := by
  intro h
  have hB := Derivable.base (S := S) (R := R) .nil
  have hv := Derivable.vertex (S := S) (R := R) v .nil
  have hw := Derivable.vertex (S := S) (R := R) w .nil
  have hD := Derivable.id hB hv hw
  have hΓ := Derivable.nil.cons hD
  have hg : Generated [(.id .base (.vertex v) (.vertex w) : Ty S)] :=
    Generated.nil.cons (.inr (.inl ⟨.old v, .old w, rfl⟩))
  obtain ⟨a, ha, h⟩ := (addsNothing_iff .nil hD).1 h
  obtain ⟨p, u, hu⟩ := hS.exists_connected_quote ha
  have hu := hu.wk_tm hΓ
  simp only [Exp.wk, Exp.ren, quote_ren] at hu h
  have hx := Derivable.var (R := R) hΓ .zero
  have h' : Connected R _ (.id .base (.vertex v) (.vertex w)) (.var 0) (quote S p) :=
    (h.sym hΓ (hD.wk_ty hΓ) (ha.wk_tm hΓ) hx).tr hΓ (hD.wk_ty hΓ) hx (ha.wk_tm hΓ) (.quote hΓ p)
      ⟨_, hu⟩
  have e := newUses_eq ((connected_ctxPath_iff (a := .old v) (b := .old w) hΓ hg
    (p := .edge (.var 0 .zero)) (q := oldPath _ p)).1 (by rw [ctxPath_oldPath]; exact h'))
  rw [newUses_oldPath] at e
  exact absurd e (by decide : (1 : ℤ) ≠ 0)

end ComputationalPaths.DependentPath
