/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.PlotSound

/-!
# A model with spaces: constant values

If all inputs of an operation on paths are constant, then its result is constant
(`Plot.sTrans_const`, `Plot.sMap_const`, `Plot.sObsBeta_const`).  So base paths are constant if the
edges are (`Plot.eval_quote_const`).
-/

namespace ComputationalPaths.DependentPath

open unitInterval TypedPath

universe u w

namespace Plot

variable {X : Type w} [Inhabited X]

/-- A value that does not change when it is carried along a path. -/
structure Fixed (Y : STy X) (y : V X) : Prop where
  sh : y.1 = Y.sh
  T : ∀ γ s t, Y.T γ s t y = y

omit [Inhabited X] in
theorem Fixed.pull {Y : STy X} {y : V X} (h : Fixed Y y) (f : Env X → Env X) :
    Fixed (Y.pull f) y := ⟨h.sh, fun _ => h.T _⟩

theorem refl_eq {Y : STy X} {y : V X} (h : y.1 = Y.sh) {g : I → V X} (hg : ∀ τ, g τ = y) :
    V.path Y.sh g = y.refl := by
  rw [funext hg, V.refl, h.symm]
  exact congrArg (Sigma.mk _) (funext fun _ => V.to_mk _ _)

theorem Fixed.base (𝕏 : PlotSpace X) (x : X) : Fixed (.base 𝕏) (.dot x) := ⟨rfl, fun _ _ _ => rfl⟩

/-- Carrying a constant path. -/
theorem Fixed.id {Y : STy X} {y : V X} (h : Fixed Y y) :
    Fixed (Y.id (fun _ => y) fun _ => y) y.refl := by
  refine ⟨congrArg ValShape.path h.sh, fun γ s t => refl_eq h.sh fun τ => ?_⟩
  unfold STy.idT
  split_ifs
  · exact h.T _ _ _
  · exact h.T _ _ _
  · exact h.T _ _ _

omit [Inhabited X] in
theorem Fixed.sig {A B : STy X} {x y : V X} (h : Fixed A x) (h' : Fixed B y) :
    Fixed (A.sig B) (x.pair y) :=
  ⟨congrArg₂ ValShape.pair h.sh h'.sh, fun _ _ _ => congrArg₂ V.pair (h.T _ _ _) (h'.T _ _ _)⟩

section

variable {A Y B : STy X} {a a' p q u h z : STm X} {ρ : Env X} {x y : V X}

theorem sTransport_const (hB : Fixed B y) (hz : z ρ = y) : sTransport B p z ρ = y := by
  unfold sTransport sJ
  rw [hz]; exact hB.T _ _ _

theorem sJBeta_const (hB : Fixed B y) (hz : z ρ = y) : sJBeta B a z ρ = y.refl := by
  unfold sJBeta
  rw [hz]; exact refl_eq hB.sh fun τ => hB.T _ _ _

theorem sSymm_const (hA : Fixed A x) (ha : a ρ = x) (hp : p ρ = x.refl) :
    sSymm A a p ρ = x.refl := by
  unfold sSymm sJ
  rw [hp]
  refine refl_eq hA.sh fun τ => ?_
  unfold STy.idT sRefl
  rw [ha]
  split_ifs
  · exact hA.T _ _ _
  · exact hA.T _ _ _
  · exact (congrArg _ ha).trans (hA.T _ _ _)

theorem sTrans_const (hA : Fixed A x) (ha : a ρ = x) (hp : p ρ = x.refl) (hq : q ρ = x.refl) :
    sTrans A a p q ρ = x.refl := by
  unfold sTrans sJ
  rw [hp, hq]
  refine refl_eq hA.sh fun τ => ?_
  unfold STy.idT
  split_ifs
  · exact (congrArg _ ha).trans (hA.T _ _ _)
  · exact hA.T _ _ _
  · exact hA.T _ _ _

theorem sMap_const (hY : Fixed Y y) (ha : a ρ = x) (hp : p ρ = x.refl)
    (hu : u (cons x.refl (cons x ρ)) = y) : sMap Y u a p ρ = y.refl := by
  have hu' : u (at₂ a (sRefl a) ρ) = y := by unfold at₂ sRefl; rw [ha]; exact hu
  unfold sMap sJ sRefl
  rw [hp]
  refine refl_eq hY.sh fun τ => ?_
  unfold STy.idT
  split_ifs
  · exact (congrArg _ hu').trans (hY.T _ _ _)
  · refine Eq.trans (congrArg _ ?_) (hY.T _ _ _)
    exact hu'
  · exact (congrArg _ hu).trans (hY.T _ _ _)

/-- The two beta steps of a pair of constant values. -/
theorem sObsBeta_const {s : STm X} {z₀ : V X} (hY : Fixed Y y) (hB : Fixed B z₀)
    (hs : s ρ = x.pair z₀) (hh : h (cons z₀ (cons x ρ)) = y) :
    sObsBeta Y B h s ρ = y.refl := by
  have h₁ : (s ρ).fst = x := by rw [hs]; rfl
  have h₂ : (s ρ).snd = z₀ := by rw [hs]; rfl
  have t : ∀ p : STm X, sTransport B p (fun ρ => (s ρ).snd) ρ = z₀ := fun p =>
    sTransport_const hB h₂
  have b := sJBeta_const (a := fun ρ => (s ρ).fst) (z := fun ρ => (s ρ).snd) (hB.pull tl) h₂
  have e : ∀ q, sOnSnd h (fun ρ => (s ρ).fst) (cons q (cons z₀ ρ)) = y := fun q => by
    change h (cons z₀ (cons (s ρ).fst ρ)) = y
    rw [h₁]; exact hh
  unfold sObsBeta sMap₂
  refine sTrans_const hY ?_ (sSymm_const hY ?_ ?_) (sTrans_const hY ?_ ?_ ?_)
  · unfold at₂; beta_reduce; rw [h₁, h₂]; exact hh
  · unfold at₂; beta_reduce; rw [h₁, t]; exact hh
  · exact sMap_const hY (t _) b (e _)
  · unfold at₂; beta_reduce; rw [h₁, t]; exact hh
  · refine sMap_const hY h₁ (congrArg V.refl h₁) ?_
    unfold sOnFst
    refine Eq.trans (congrArg (fun q => h (cons q _)) ?_) hh
    exact sTransport_const (hB.pull _) h₂
  · exact sMap_const hY (t _) b (e _)

end

/-- The space with one value for all vertices, and constant paths. -/
theorem eval_quote_const {G : Graph.{u}} {S : Families.{u} G} {M : Interp G X} {x : X}
    (hv : ∀ v, M.vertex v = x) (he : ∀ {v w} (e : G.Edge v w) s, M.edge e s = x)
    {v w : G.Vertex} (p : BasePath G v w) (ρ : Env X) :
    (eval M (quote S p)).2 ρ = (V.dot x).refl := by
  have hx := Fixed.base M.space x
  have hv' : ∀ v, (eval M (.vertex v : Tm S)).2 ρ = .dot x := fun v => congrArg V.dot (hv v)
  induction p with
  | edge e => exact refl_eq hx.sh fun τ => congrArg V.dot (he e τ)
  | refl a => exact congrArg V.refl (hv' a)
  | symm p ih => rw [quote, eval_symm]; exact sSymm_const hx (hv' _) ih
  | trans p q ih ih' => rw [quote, eval_trans]; exact sTrans_const hx (hv' _) ih ih'

end Plot

end ComputationalPaths.DependentPath
