/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Exact
import ComputationalPaths.Path.TypeTheory.DependentPath.Printed.PairLoop

/-!
# A new path between paths, by the printed rules for functions

The printed rules for functions (Figure 5 of arXiv 2303.05623, Figure 3 of arXiv 2507.07208) give
extensionality two computation paths.  For a family `z` of paths there is `β`, from the family
of the values of `funext(z)` to `z`.  For a path `q` between functions there is `η`, from `q` to
`funext(λx.ev(q, x))`.  The figures list no law between them.

Let `b` be an atomic term and `q` the trivial path of the function `λx.b`.  The value of
`funext(λx.ev(q, x))` at `b` is connected to the value of `q` at `b` in two ways: by `η`, and by
`β` and the computation of functions.  Together they are a closed path, and the computation
paths move it to a path from `r(b)` to itself.

* `expansionLoop G v`: this closed path at the vertex `v`, and `Derivable.expansionLoop` for its
  type.
* `expansionLoop_not_connected`: **it is not connected to the trivial path of `r(b)`.**  This holds
  for both printed forms of the rules for pairs, which are not used.
-/

namespace ComputationalPaths.DependentPath.Printed

open TypedPath World
open Printed.Judgement

universe u

variable {G : Graph.{u}}

/-! ## The closed path -/

/-- The function with the constant value `v`. -/
abbrev constFn (G : Graph.{u}) (v : G.Vertex) : Tm G := .lam .base .base (.vertex v)

/-- The value of `constFn` at `v`. -/
abbrev constVal (G : Graph.{u}) (v : G.Vertex) : Tm G := .app (constFn G v) (.vertex v)

/-- The loops at this value. -/
abbrev constLoops (G : Graph.{u}) (v : G.Vertex) : Ty G := .id .base (constVal G v) (constVal G v)

/-- The family of the values of a path from `constFn` to itself. -/
abbrev valuesOf (G : Graph.{u}) (v : G.Vertex) (q : Tm G) : Tm G :=
  Tm.values .base .base (constFn G v) (constFn G v) q

/-- The value at `v` of a path from `constFn` to itself. -/
abbrev valueOf (G : Graph.{u}) (v : G.Vertex) (q : Tm G) : Tm G :=
  Tm.valueAt .base (constFn G v) (constFn G v) q (.vertex v)

/-- The trivial path of `constFn`. -/
abbrev constRefl (G : Graph.{u}) (v : G.Vertex) : Tm G := .refl (constFn G v)

/-- The path that extensionality gives for the values of the trivial path. -/
abbrev constExt (G : Graph.{u}) (v : G.Vertex) : Tm G :=
  .funext .base .base (constFn G v) (constFn G v) (valuesOf G v (constRefl G v))

/-- The computation of the family of values at `v`. -/
abbrev valuesBeta (G : Graph.{u}) (v : G.Vertex) (q : Tm G) : Tm G :=
  .lamBeta (Tm.valueAt .base (constFn G v) (constFn G v) q.wk (.var 0)) (.vertex v)

/-- The path by the expansion path of extensionality, inverted. -/
abbrev sideOne (G : Graph.{u}) (v : G.Vertex) : Tm G :=
  Tm.symm (constLoops G v) (valueOf G v (constRefl G v)) (valueOf G v (constExt G v))
    (Tm.ap (constLoops G v) (Tm.valueAt .base (constFn G v) (constFn G v) (.var 0) (.vertex v))
      (constRefl G v) (constExt G v)
      (.funextEta .base .base (constFn G v) (constFn G v) (constRefl G v)))

/-- The value at `v` of the computation path of extensionality. -/
abbrev betaValue (G : Graph.{u}) (v : G.Vertex) : Tm G :=
  Tm.valueAt (.id .base (.app (constFn G v) (.var 0)) (.app (constFn G v) (.var 0)))
    (valuesOf G v (constExt G v)) (valuesOf G v (constRefl G v))
    (.funextBeta .base .base (constFn G v) (constFn G v) (valuesOf G v (constRefl G v))) (.vertex v)

/-- The path by the computation path of extensionality. -/
abbrev sideTwo (G : Graph.{u}) (v : G.Vertex) : Tm G :=
  Tm.trans (constLoops G v) (valueOf G v (constExt G v))
    (.app (valuesOf G v (constExt G v)) (.vertex v)) (valueOf G v (constRefl G v))
    (Tm.symm (constLoops G v) (.app (valuesOf G v (constExt G v)) (.vertex v))
      (valueOf G v (constExt G v)) (valuesBeta G v (constExt G v)))
    (Tm.trans (constLoops G v) (.app (valuesOf G v (constExt G v)) (.vertex v))
      (.app (valuesOf G v (constRefl G v)) (.vertex v)) (valueOf G v (constRefl G v))
      (betaValue G v) (valuesBeta G v (constRefl G v)))

/-- The value of the trivial path of `constFn` computes to the trivial path. -/
abbrev valueBeta (G : Graph.{u}) (v : G.Vertex) : Tm G :=
  .jBeta (.id .base (.app (.var 2) (.vertex v)) (.app (.var 1) (.vertex v)))
    (.refl (.app (.var 0) (.vertex v))) (constFn G v)

/-- Both sides together, as a closed path at the trivial path of `constVal`. -/
abbrev expansionLoopAt (G : Graph.{u}) (v : G.Vertex) : Tm G :=
  let L := constLoops G v
  let r := Exp.refl (constVal G v)
  let s := valueOf G v (constRefl G v)
  let t := valueOf G v (constExt G v)
  Tm.trans L r s r (Tm.symm L s r (valueBeta G v))
    (Tm.trans L s s r (Tm.trans L s t s (Tm.symm L t s (sideTwo G v)) (sideOne G v))
      (valueBeta G v))

/-- The type of the closed paths from the trivial path to itself, at a point of the atomic type. -/
abbrev loops₂ (G : Graph.{u}) : Ty G :=
  .id (.id .base (.var 0) (.var 0)) (.refl (.var 0)) (.refl (.var 0))

/-- **The closed path from the trivial path of an atomic term to itself**, by the printed rules. -/
def expansionLoop (G : Graph.{u}) (v : G.Vertex) : Tm G :=
  Tm.push (loops₂ G) (constVal G v) (.vertex v) (.lamBeta (.vertex v) (.vertex v))
    (expansionLoopAt G v)

/-! ## Its type -/

section Typing

variable {P : PairForm} {Γ : Ctx G}

/-- The closed path has its type, in every context. -/
theorem Derivable.expansionLoop (hΓ : Derivable P (ctx Γ)) (v : G.Vertex) :
    Derivable P (tm Γ (expansionLoop G v)
      (.id (.id .base (.vertex v) (.vertex v)) (.refl (.vertex v)) (.refl (.vertex v)))) := by
  have hA := Derivable.base hΓ
  have hc := hΓ.cons hA
  have hB := Derivable.base hc
  have hv := Derivable.vertex v hΓ
  have hf := Derivable.lam hA hB (.vertex v hc)
  have hP := Derivable.pi hA hB
  have hw := Derivable.app hA hB hf hv
  have hL : Derivable P (ty Γ (constLoops G v)) := .id hA hw hw
  have hr : Derivable P (tm Γ (.refl (constVal G v)) (constLoops G v)) := .refl hA hw
  have hq : Derivable P (tm Γ (constRefl G v) (.id (.pi .base .base) (constFn G v)
    (constFn G v))) := .refl hP hf
  have value : ∀ {q : Tm G}, Derivable P (tm Γ q (.id (.pi .base .base) (constFn G v)
      (constFn G v))) → Derivable P (tm Γ (valueOf G v q) (constLoops G v)) := fun hq =>
    .valueAt hΓ hA hB hf hf hv hq
  have hh := Derivable.values hΓ hA hB hf hf hq
  have he : Derivable P (tm Γ (constExt G v) (.id (.pi .base .base) (constFn G v)
    (constFn G v))) := .funext hA hB hf hf hh
  have hh' := Derivable.values hΓ hA hB hf hf he
  have hf' := Derivable.lam (P := P) (Γ := .base :: Γ) (.base hc) (.base (hc.cons (.base hc)))
    (.vertex v (hc.cons (.base hc)))
  have hx : Derivable P (tm (.base :: Γ) (.var 0) .base) := .var hc .zero
  have hB' := Derivable.base (hc.cons (.base hc))
  have hV : Derivable P (ty (.base :: Γ) (.id .base (.app (constFn G v) (.var 0))
      (.app (constFn G v) (.var 0)))) :=
    .id hB (.app hB hB' hf' hx) (.app hB hB' hf' hx)
  -- the computation of the family of values
  have beta : ∀ {q : Tm G}, Derivable P (tm Γ q (.id (.pi .base .base) (constFn G v)
      (constFn G v))) → Derivable P (tm Γ (valuesBeta G v q) (.id (constLoops G v)
        (.app (valuesOf G v q) (.vertex v)) (valueOf G v q))) := fun {q} hq => by
    have := Derivable.lamBeta hA hV (.valueAt hc hB hB' hf' hf' hx (hq.wk_tm hc)) hv
    rw [Tm.valueAt_subst, Exp.wk_inst] at this
    exact this
  have h₀ : Derivable P (tm Γ (valueBeta G v) (.id (constLoops G v)
      (valueOf G v (constRefl G v)) (.refl (constVal G v)))) := by
    have hc₁ := hΓ.cons hP
    have hc₂ := hc₁.cons (hP.wk_ty hc₁)
    have hc₃ := hΓ.pathCtx hP
    have at₃ : ∀ {Γ' : Ctx G} {g : Tm G}, Derivable P (ctx Γ') →
        Derivable P (tm Γ' g (.pi .base .base)) →
        Derivable P (tm Γ' (.app g (.vertex v)) .base) := fun hΓ' hg =>
      .app (.base hΓ') (.base (hΓ'.cons (.base hΓ'))) hg (.vertex v hΓ')
    exact .jBeta hP (.id (.base hc₃) (at₃ hc₃ (.var hc₃ (.succ (.succ .zero))))
      (at₃ hc₃ (.var hc₃ (.succ .zero)))) (.refl (.base hc₁) (at₃ hc₁ (.var hc₁ .zero))) hf
  have hI := Derivable.id hP hf hf
  have h₁ : Derivable P (tm Γ (sideOne G v) (.id (constLoops G v) (valueOf G v (constExt G v))
      (valueOf G v (constRefl G v)))) := by
    have hd := hΓ.cons hI
    have hk := Derivable.valueAt hd (.base hd) (.base (hd.cons (.base hd))) (hf.wk_tm hd)
      (hf.wk_tm hd) (.vertex v hd) (.var hd .zero)
    exact .symm hΓ hL (value hq) (value he)
      (.ap hΓ hI hL hk hq he (.funextEta hA hB hf hf hq))
  have h₂ : Derivable P (tm Γ (sideTwo G v) (.id (constLoops G v) (valueOf G v (constExt G v))
      (valueOf G v (constRefl G v)))) :=
    have a₁ := Derivable.app hA hV hh' hv
    have a₂ := Derivable.app hA hV hh hv
    .trans hΓ hL (value he) a₁ (value hq) (.symm hΓ hL a₁ (value he) (beta he))
      (.trans hΓ hL a₁ a₂ (value hq)
        (.valueAt hΓ hA hV hh' hh hv (.funextBeta hA hB hf hf hh)) (beta hq))
  have h₃ : Derivable P (tm Γ (expansionLoopAt G v)
      (.id (constLoops G v) (.refl (constVal G v)) (.refl (constVal G v)))) :=
    .trans hΓ hL hr (value hq) hr (.symm hΓ hL (value hq) hr h₀)
      (.trans hΓ hL (value hq) (value hq) hr (.trans hΓ hL (value hq) (value he) (value hq)
        (.symm hΓ hL (value he) (value hq) h₂) h₁) h₀)
  exact .push hΓ hA (B := loops₂ G) (.id (.id hB hx hx) (.refl hB hx) (.refl hB hx)) hw hv
    (.lamBeta hA hB (.vertex v hc) hv) h₃

end Typing

/-! ## It is new -/

section New

variable (R : Relations G) (v : G.Vertex)

/-- `tr_trans_connected'`, with other names for the type and the ends. -/
private theorem comp {A : Ty G} {a b c p q : Tm G} {A' : DependentPath.Ty (target G)}
    {a' b' c' p' q' : DependentPath.Tm (target G)} (eA : A.tr = A') (ea : a.tr = a')
    (eb : b.tr = b') (ec : c.tr = c')
    (hp : DependentPath.Connected R [] (.id A' a' b') p.tr p')
    (hq : DependentPath.Connected R [] (.id A' b' c') q.tr q') :
    DependentPath.Connected R [] (.id A' a' c') (Tm.trans A a b c p q).tr
      (DependentPath.Tm.trans A' a' b' c' p' q') := by
  subst eA ea eb ec
  exact tr_trans_connected' (Δ := .empty _ R) hp hq

/-- `Tm.tr_symm`, with other names for the type and the ends. -/
private theorem inv {A : Ty G} {a b p : Tm G} {A' : DependentPath.Ty (target G)}
    {a' b' p' : DependentPath.Tm (target G)} (eA : A.tr = A') (ea : a.tr = a') (eb : b.tr = b')
    (hp : DependentPath.Connected R [] (.id A' a' b') p.tr p') :
    DependentPath.Connected R [] (.id A' b' a') (Tm.symm A a b p).tr
      (DependentPath.Tm.symm A' a' b' p') := by
  subst eA ea eb
  rw [Tm.tr_symm]
  exact .symm₂ (Δ := .empty _ R) hp

private theorem tr_reflAt :
    (valueOf G v (constRefl G v)).tr = Plot.reflAt (target G) v := by
  rw [Tm.tr_valueAt]; rfl

private theorem tr_values : (valuesOf G v (constRefl G v)).tr =
    DependentPath.Tm.values .base .base (Plot.constFn (target G) v) (Plot.constFn (target G) v)
      (.refl (Plot.constFn (target G) v)) := by
  rw [Tm.tr_values]; rfl

private theorem tr_ext : (constExt G v).tr =
    .fnExt .base .base (Plot.constFn (target G) v) (Plot.constFn (target G) v)
      (DependentPath.Tm.values .base .base (Plot.constFn (target G) v) (Plot.constFn (target G) v)
        (.refl (Plot.constFn (target G) v))) := by
  rw [Exp.tr, tr_values]; rfl

private theorem tr_extAt : (valueOf G v (constExt G v)).tr = Plot.extAt (target G) v := by
  rw [Tm.tr_valueAt, tr_ext]; rfl

/-- The family of the values of `Plot.extAt`. -/
private abbrev extValues (G : Graph.{u}) (v : G.Vertex) : DependentPath.Tm (target G) :=
  DependentPath.Tm.values .base .base (Plot.constFn (target G) v) (Plot.constFn (target G) v)
    (.fnExt .base .base (Plot.constFn (target G) v) (Plot.constFn (target G) v)
      (DependentPath.Tm.values .base .base (Plot.constFn (target G) v) (Plot.constFn (target G) v)
        (.refl (Plot.constFn (target G) v))))

private theorem tr_extValues : (valuesOf G v (constExt G v)).tr = extValues G v := by
  rw [Tm.tr_values, tr_ext]; rfl

private theorem tr_sideOne : DependentPath.Connected R []
    (.id (Plot.constLoops (target G) v) (Plot.extAt (target G) v) (Plot.reflAt (target G) v))
    (sideOne G v).tr (Plot.sideOne (target G) v) := by
  let Δ : World (target G) R := .empty _ R
  have hF : (target G).Functions := trivial
  have hp := Plot.constRefl_ok (S := target G) (R := R) hF v
  have hη := hp.fnExtEta₁ trivial trivial
  have hv : Δ.Has (.vertex v) .base := .vertex v .nil
  have hI := hp.regular.2
  have hL := (hp.valueAt₁ hv).regular.2
  have hd := Δ.ok.cons hI
  have hf := (Plot.constFn_ok (S := target G) (R := R) hF v).wk_tm hd
  have hk : (Δ.more hI).Has (DependentPath.Tm.valueAt .base (Plot.constFn (target G) v)
      (Plot.constFn (target G) v) (.var 0) (.vertex v)) (Plot.constLoops (target G) v).wk :=
    DependentPath.Derivable.valueAt hF hd (.base hd) (.base (hd.cons (.base hd))) hf hf
      (.vertex v hd) (.var hd .zero)
  have h := Connected.ap_symm (Δ := Δ) hL hk hη
  have e : (Tm.ap (constLoops G v) (Tm.valueAt .base (constFn G v) (constFn G v) (.var 0)
      (.vertex v)) (constRefl G v) (constExt G v)
      (.funextEta .base .base (constFn G v) (constFn G v) (constRefl G v))).tr =
      DependentPath.Tm.ap (constLoops G v).tr (Tm.valueAt .base (constFn G v) (constFn G v) (.var 0)
        (.vertex v)).tr (constRefl G v).tr (constExt G v).tr
        (Exp.funextEta .base .base (constFn G v) (constFn G v) (constRefl G v)).tr := by
    rw [Tm.tr_ap]
  rw [Tm.tr_valueAt, tr_ext] at e
  have h' : DependentPath.Connected R [] (.id (Plot.constLoops (target G) v)
      (Plot.reflAt (target G) v) (Plot.extAt (target G) v)) (Tm.ap (constLoops G v)
        (Tm.valueAt .base (constFn G v) (constFn G v) (.var 0) (.vertex v)) (constRefl G v)
        (constExt G v) (.funextEta .base .base (constFn G v) (constFn G v) (constRefl G v))).tr
      (DependentPath.Tm.symm (Plot.constLoops (target G) v) (Plot.extAt (target G) v)
        (Plot.reflAt (target G) v) (Plot.sideOne (target G) v)) := by
    rw [e]; exact h
  have hs : Δ.Has (Plot.sideOne (target G) v) (.id (Plot.constLoops (target G) v)
      (Plot.extAt (target G) v) (Plot.reflAt (target G) v)) := World.Has.ap₁ hL hk hη
  exact (inv R (A := constLoops G v) rfl (tr_reflAt v) (tr_extAt v) h').then (Δ := Δ)
    (.symm_symm₂ (Δ := Δ) hs)

private theorem tr_sideTwo : DependentPath.Connected R []
    (.id (Plot.constLoops (target G) v) (Plot.extAt (target G) v) (Plot.reflAt (target G) v))
    (sideTwo G v).tr (Plot.sideTwo (target G) v) := by
  let Δ : World (target G) R := .empty _ R
  have hF : (target G).Functions := trivial
  have hE : (target G).ExtBeta := trivial
  have hf := Plot.constFn_ok (S := target G) (R := R) hF v
  have hp := Plot.constRefl_ok (S := target G) (R := R) hF v
  have hv : Δ.Has (.vertex v) .base := .vertex v .nil
  have hh := hp.values
  have he := hf.fnExt₁ hf hh
  -- the computations of the two families, and the value rule
  have h₁ := he.valuesBeta₂ hv
  have h₂ := hp.valuesBeta₁ hE hv
  have h₃ := hp.valuesBeta₂ hv
  have e₁ := Connected.extFamily_at (Δ := Δ) hE hf hf hh hv
  have t₁ : (valuesBeta G v (constExt G v)).tr = .lamBeta (DependentPath.Tm.valueVar .base
      (Plot.constFn (target G) v) (Plot.constFn (target G) v) (constExt G v).tr) (.vertex v) := by
    rw [Exp.tr, Tm.tr_valueAt, Exp.tr_wk]; rfl
  have t₃ : (valuesBeta G v (constRefl G v)).tr = .lamBeta (DependentPath.Tm.valueVar .base
      (Plot.constFn (target G) v) (Plot.constFn (target G) v) (.refl (Plot.constFn (target G) v)))
        (.vertex v) := by
    rw [Exp.tr, Tm.tr_valueAt, Exp.tr_wk]; rfl
  have t₂ : (betaValue G v).tr = DependentPath.Tm.valueAt (DependentPath.Ty.valuePath .base
      (Plot.constFn (target G) v) (Plot.constFn (target G) v)) (extValues G v)
      (DependentPath.Tm.values .base .base (Plot.constFn (target G) v) (Plot.constFn (target G) v)
        (.refl (Plot.constFn (target G) v)))
      (DependentPath.Tm.extFamily .base .base (Plot.constFn (target G) v)
        (Plot.constFn (target G) v) (DependentPath.Tm.values .base .base (Plot.constFn (target G) v)
          (Plot.constFn (target G) v) (.refl (Plot.constFn (target G) v)))) (.vertex v) := by
    rw [Tm.tr_valueAt, tr_extValues, Exp.tr, tr_values]; rfl
  rw [tr_ext] at t₁
  have a₁ : (Exp.app (valuesOf G v (constExt G v)) (.vertex v)).tr =
      .app (extValues G v) (.vertex v) := by rw [Exp.tr, tr_extValues]; rfl
  have a₂ : (Exp.app (valuesOf G v (constRefl G v)) (.vertex v)).tr =
      Plot.valuesAt (target G) v := by rw [Exp.tr, tr_values]; rfl
  have e₂ := comp R (A := constLoops G v) rfl a₁ a₂ (tr_reflAt v) (by rw [t₂]; exact e₁)
    (by rw [t₃]; exact .self (Δ := Δ) h₃)
  have e₃ := comp R (A := constLoops G v) rfl (tr_extAt v) a₁ (tr_reflAt v)
    (inv R rfl a₁ (tr_extAt v) (by rw [t₁]; exact .self (Δ := Δ) h₁)) e₂
  exact Connected.then (Δ := Δ) e₃ ((Connected.trans₂ (Δ := Δ) (.self h₁.symm₂)
    (.assoc₂ h₁ h₂ h₃)).then (.symm_trans_cancel h₁ (h₂.trans₂ h₃)))

private theorem tr_valueBeta : (valueBeta G v).tr = Plot.reflAtBeta (target G) v := rfl

/-- The translation of the closed path is connected to the closed path of our calculus. -/
theorem tr_expansionLoop : DependentPath.Connected R []
    (.id (.id .base (.vertex v) (.vertex v)) (.refl (.vertex v)) (.refl (.vertex v)))
    (expansionLoop G v).tr (Plot.expansionLoop (target G) v) := by
  let Δ : World (target G) R := .empty _ R
  have hF : (target G).Functions := trivial
  have hβ : DependentPath.Connected R [] (.id (Plot.constLoops (target G) v)
      (Plot.reflAt (target G) v) (.refl (Plot.constVal (target G) v))) (valueBeta G v).tr (Plot.reflAtBeta (target G) v) := by
    rw [tr_valueBeta]; exact .self (Δ := Δ) (Plot.reflAtBeta_ok (S := target G) (R := R) hF v)
  have hv : Δ.Has (.vertex v) .base := .vertex v .nil
  have hA := hv.regular.2
  have hc := Δ.ok.cons hA
  have hB := DependentPath.Derivable.base hc
  have hx : DependentPath.Derivable R (.tm [.base] (.var 0) (.base : DependentPath.Ty (target G))) :=
    .var hc .zero
  have hM : DependentPath.Derivable R (.ty (.base :: Δ.ctx) (Plot.loops₂ (target G))) :=
    .id (.id hB hx hx) (.refl hB hx) (.refl hB hx)
  have hl : Δ.Has (.lamBeta (.vertex v) (.vertex v)) (.id .base (Plot.constVal (target G) v)
      (.vertex v)) := DependentPath.Derivable.lamBeta hF hA hB (.vertex v hc) hv
  -- the closed path before the last transport
  have e : DependentPath.Connected R []
      (.id (Plot.constLoops (target G) v) (.refl (Plot.constVal (target G) v))
        (.refl (Plot.constVal (target G) v))) (expansionLoopAt G v).tr
      (Plot.expansionLoopAt (target G) v) :=
    comp R (A := constLoops G v) rfl rfl (tr_reflAt v) rfl (inv R rfl (tr_reflAt v) rfl hβ)
      (comp R rfl (tr_reflAt v) (tr_reflAt v) rfl
        (comp R rfl (tr_reflAt v) (tr_extAt v) (tr_reflAt v)
          (inv R rfl (tr_extAt v) (tr_reflAt v) (tr_sideTwo R v)) (tr_sideOne R v)) hβ)
  have hr := (e.has (Δ := Δ)).2
  obtain ⟨m, hm⟩ := e
  have e₁ := World.Has.cong (Δ := Δ) (hl.pushFn hF hM) hm
  have e₂ := Connected.pushFn (Δ := Δ) hF hM hl hr
  rw [expansionLoop, Tm.tr_push]
  exact Connected.then (Δ := Δ) ⟨_, e₁⟩ e₂

/-- **The closed path is new.**  For every graph of atomic terms and paths and every vertex `v`, the
closed path `expansionLoop G v` is not connected to the trivial path of `r(v)`, by the printed
rules with either form of the rules for pairs. -/
theorem expansionLoop_not_connected (P : PairForm) (v : G.Vertex) :
    ¬ Connected P [] (.id (.id .base (.vertex v) (.vertex v)) (.refl (.vertex v))
      (.refl (.vertex v))) (expansionLoop G v) (.refl (.refl (.vertex v))) := fun h => by
  -- the complex with the graph `G` and no cells
  let X : TwoComplex.{u} := ⟨G, fun _ _ => PEmpty, fun c => c.elim, fun c => c.elim⟩
  let d : TwoComplex.Deriv X (.refl v) (.refl v) := .law (.rfl _)
  have hd : (World.empty (target G) X.rel).Has (derivTerm (target G) d)
      (.id (.id .base (.vertex v) (.vertex v)) (.refl (.vertex v)) (.refl (.vertex v))) :=
    derivTerm_isPath d
  -- a derivation after its reverse has the trivial path as its term
  have e := Connected.symm_trans₂ hd
  exact expansionLoop_not_derivation (X := X) (S := target G) id id id (d.symm.trans d)
    (e.then ((h.tr X.rel).flip.then (Δ := .empty _ X.rel) (tr_expansionLoop X.rel v)))

end New

end ComputationalPaths.DependentPath.Printed
