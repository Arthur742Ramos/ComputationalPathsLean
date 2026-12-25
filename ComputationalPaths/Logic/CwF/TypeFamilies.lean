/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Categories with Families from Computational Paths

A category with families where contexts are types, substitutions are functions,
types-in-context are dependent families, and terms are sections. Identity
types are interpreted by `Path`, with elimination and type formers witnessed
through explicit `Step`/`RwEq` proofs.

`CategoryWithFamilies` is Dybjer's definition (*Internal type theory*, 1996), and `typeFamilies`
shows that types and dependent families satisfy it.  Initiality of a CwF built from syntax is not
treated in this file.
-/

namespace ComputationalPaths.CwF

open ComputationalPaths
open ComputationalPaths.Path

/-- Alias for the rewrite step relation to disambiguate from Core.Step. -/
private abbrev RwStep := @ComputationalPaths.Path.Step

universe u

/-! ## Core CwF data from computational paths -/

/-- Contexts are types. -/
abbrev Ctx := Type u
/-- Substitutions are functions. -/
abbrev Sub (Δ Γ : Ctx) := Δ → Γ
/-- Types over a context are families. -/
abbrev Ty (Γ : Ctx) := Γ → Type u
/-- Terms are sections of a family. -/
abbrev Tm (Γ : Ctx) (A : Ty Γ) := (γ : Γ) → A γ

/-- The identity substitution. -/
@[simp] noncomputable def subId (Γ : Ctx) : Sub Γ Γ := fun γ => γ

/-- The composite of two substitutions. -/
@[simp] noncomputable def subComp {Γ Δ Θ : Ctx} (σ : Sub Δ Γ) (τ : Sub Θ Δ) : Sub Θ Γ :=
  fun θ => σ (τ θ)

/-- Substitution in a type. -/
@[simp] noncomputable def tySub {Γ Δ : Ctx} (A : Ty Γ) (σ : Sub Δ Γ) : Ty Δ :=
  fun δ => A (σ δ)

/-- Substitution in a term. -/
@[simp] noncomputable def tmSub {Γ Δ : Ctx} {A : Ty Γ} (t : Tm Γ A) (σ : Sub Δ Γ) :
    Tm Δ (tySub A σ) :=
  fun δ => t (σ δ)

/-- Context extension: the total space of the family. -/
noncomputable def ctxExt (Γ : Ctx) (A : Ty Γ) : Ctx := Sigma A

/-- The projection from an extended context. -/
noncomputable def projSub {Γ : Ctx} (A : Ty Γ) : Sub (ctxExt Γ A) Γ := Sigma.fst

/-- The last variable of an extended context. -/
noncomputable def varTm {Γ : Ctx} (A : Ty Γ) : Tm (ctxExt Γ A) (tySub A (projSub A)) := Sigma.snd

/-- Extend a substitution with a term. -/
noncomputable def extSub {Γ Δ : Ctx} {A : Ty Γ} (σ : Sub Δ Γ) (t : Tm Δ (tySub A σ)) :
    Sub Δ (ctxExt Γ A) :=
  fun δ => ⟨σ δ, t δ⟩

/-! ## The definition of a category with families -/

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- A category with families: a category of contexts with a terminal object, types and terms over
each context with functorial substitution, and context extension with its universal property.
Laws between terms whose types agree only by a previous law are stated with `HEq`. -/
structure CategoryWithFamilies.{a, b, c, d} where
  Con : Type a
  /-- Substitutions from `Δ` to `Γ`. -/
  Hom : Con → Con → Type b
  id : (Γ : Con) → Hom Γ Γ
  /-- `comp σ τ` applies `τ` first. -/
  comp : {Γ Δ Θ : Con} → Hom Δ Γ → Hom Θ Δ → Hom Θ Γ
  id_comp : ∀ {Γ Δ : Con} (σ : Hom Δ Γ), comp (id Γ) σ = σ
  comp_id : ∀ {Γ Δ : Con} (σ : Hom Δ Γ), comp σ (id Δ) = σ
  comp_assoc : ∀ {Γ Δ Θ Ξ : Con} (σ : Hom Δ Γ) (τ : Hom Θ Δ) (ρ : Hom Ξ Θ),
    comp (comp σ τ) ρ = comp σ (comp τ ρ)
  empty : Con
  toEmpty : (Γ : Con) → Hom Γ empty
  toEmpty_unique : ∀ {Γ : Con} (σ : Hom Γ empty), σ = toEmpty Γ
  Typ : Con → Type c
  typSub : {Γ Δ : Con} → Typ Γ → Hom Δ Γ → Typ Δ
  typSub_id : ∀ {Γ : Con} (A : Typ Γ), typSub A (id Γ) = A
  typSub_comp : ∀ {Γ Δ Θ : Con} (A : Typ Γ) (σ : Hom Δ Γ) (τ : Hom Θ Δ),
    typSub A (comp σ τ) = typSub (typSub A σ) τ
  Term : (Γ : Con) → Typ Γ → Type d
  termSub : {Γ Δ : Con} → {A : Typ Γ} → Term Γ A → (σ : Hom Δ Γ) → Term Δ (typSub A σ)
  termSub_id : ∀ {Γ : Con} {A : Typ Γ} (t : Term Γ A), HEq (termSub t (id Γ)) t
  termSub_comp : ∀ {Γ Δ Θ : Con} {A : Typ Γ} (t : Term Γ A) (σ : Hom Δ Γ) (τ : Hom Θ Δ),
    HEq (termSub t (comp σ τ)) (termSub (termSub t σ) τ)
  /-- The context `Γ, x : A`. -/
  ext : (Γ : Con) → Typ Γ → Con
  proj : {Γ : Con} → (A : Typ Γ) → Hom (ext Γ A) Γ
  var : {Γ : Con} → (A : Typ Γ) → Term (ext Γ A) (typSub A (proj A))
  pair : {Γ Δ : Con} → {A : Typ Γ} → (σ : Hom Δ Γ) → Term Δ (typSub A σ) → Hom Δ (ext Γ A)
  proj_pair : ∀ {Γ Δ : Con} {A : Typ Γ} (σ : Hom Δ Γ) (t : Term Δ (typSub A σ)),
    comp (proj A) (pair σ t) = σ
  var_pair : ∀ {Γ Δ : Con} {A : Typ Γ} (σ : Hom Δ Γ) (t : Term Δ (typSub A σ)),
    HEq (termSub (var A) (pair σ t)) t
  /-- A substitution into `Γ, x : A` is determined by its two parts. -/
  pair_unique : ∀ {Γ Δ : Con} {A : Typ Γ} (σ τ : Hom Δ (ext Γ A)),
    comp (proj A) σ = comp (proj A) τ → HEq (termSub (var A) σ) (termSub (var A) τ) → σ = τ

private theorem sigma_fun_ext {Δ Γ : Type u} {A : Γ → Type u} :
    ∀ {a a' : Δ → Γ} (b : ∀ δ, A (a δ)) (b' : ∀ δ, A (a' δ)), a = a' → HEq b b' →
      (fun δ => (⟨a δ, b δ⟩ : Sigma A)) = fun δ => ⟨a' δ, b' δ⟩ := by
  rintro a _ b _ rfl h
  cases h
  rfl

/-- Types, functions, dependent families and sections form a category with families. -/
noncomputable def typeFamilies : CategoryWithFamilies.{u + 1, u, u + 1, u} where
  Con := Ctx.{u}
  Hom := fun Δ Γ => Sub Δ Γ
  id := subId
  comp := fun σ τ => subComp σ τ
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  empty := PUnit
  toEmpty := fun _ _ => PUnit.unit
  toEmpty_unique := fun _ => rfl
  Typ := fun Γ => Ty.{u, u} Γ
  typSub := fun A σ => tySub A σ
  typSub_id := fun _ => rfl
  typSub_comp := fun _ _ _ => rfl
  Term := fun Γ A => Tm Γ A
  termSub := fun t σ => tmSub t σ
  termSub_id := fun _ => HEq.rfl
  termSub_comp := fun _ _ _ => HEq.rfl
  ext := fun Γ A => ctxExt Γ A
  proj := fun A => projSub A
  var := fun A => varTm A
  pair := fun σ t => extSub σ t
  proj_pair := fun _ _ => rfl
  var_pair := fun _ _ => HEq.rfl
  pair_unique := fun {_ _ A} σ τ h k =>
    sigma_fun_ext (A := A) (fun δ => (σ δ).2) (fun δ => (τ δ).2) h k

/-- The family of empty types has no term over the empty context, so not every type of
`typeFamilies` has a term. -/
theorem no_term_of_empty : ¬ Nonempty (Tm PUnit.{u + 1} (fun _ => PEmpty.{u + 1})) := by
  rintro ⟨t⟩
  exact PEmpty.elim (t PUnit.unit)

/-! ## Identity type former from computational paths -/

/-- The identity type of two terms: the paths between them. -/
noncomputable def IdTy {Γ : Ctx} {A : Ty Γ} (a b : Tm Γ A) : Ty Γ :=
  fun γ => Path (a γ) (b γ)

/-- The reflexivity term. -/
noncomputable def idRefl {Γ : Ctx} {A : Ty Γ} (a : Tm Γ A) : Tm Γ (IdTy a a) :=
  fun γ => Path.refl (a γ)

/-- An identity type can have different terms, so uniqueness of identity proofs fails for this
interpretation: the path with one step differs from the reflexive path. -/
theorem exists_ne_idRefl {Γ : Ctx} {A : Ty Γ} (a : Tm Γ A) (γ₀ : Γ) :
    ∃ t : Tm Γ (IdTy a a), t ≠ idRefl a := by
  refine ⟨fun γ => Path.stepChain (rfl : a γ = a γ), fun h => ?_⟩
  have h' : (Path.stepChain (rfl : a γ₀ = a γ₀)).steps = (Path.refl (a γ₀)).steps :=
    _root_.congrArg (fun t : Tm Γ (IdTy a a) => Path.steps (t γ₀)) h
  exact List.cons_ne_nil _ _ h'

theorem id_subst {Γ Δ : Ctx} {A : Ty Γ} (a b : Tm Γ A) (σ : Sub Δ Γ) :
    tySub (IdTy a b) σ = IdTy (tmSub a σ) (tmSub b σ) := rfl

/-- Substitution in a term of the identity type. -/
noncomputable def idSubstCongr {Γ Δ : Ctx} {A : Ty Γ} (a b : Tm Γ A)
    (σ : Sub Δ Γ) (δ : Δ)
    (p : IdTy a b (σ δ)) :
    IdTy (tmSub a σ) (tmSub b σ) δ :=
  Path.congrArg (fun x => x) p

/-- Substitution in a term of the identity type gives the same path up to `RwEq`. -/
noncomputable def idSubstCongr_rw {Γ Δ : Ctx} {A : Ty Γ} (a b : Tm Γ A)
    (σ : Sub Δ Γ) (δ : Δ)
    (p : IdTy a b (σ δ)) :
    RwEq (idSubstCongr a b σ δ p) p :=
  rweq_of_eq (Path.congrArg_id p)

/-! ## J eliminator derived from computational paths -/

/-- The J-eliminator for paths, with a motive on their equalities. -/
noncomputable def jElim {A : Type u} {a : A}
    (C : (b : A) → (a = b) → Type u)
    (c : C a rfl)
    {b : A} (p : Path a b) :
    C b p.toEq := by
  cases p with
  | mk steps proof =>
      cases proof
      simpa using c

theorem jElim_refl {A : Type u} {a : A}
    (C : (b : A) → (a = b) → Type u)
    (c : C a rfl) :
    jElim C c (Path.refl a) = c := rfl

/-- The computation rule of `jElim`, together with a rewrite step on the reflexive path. -/
noncomputable def jElim_refl_via_step {A : Type u} {a : A}
    (C : (b : A) → (a = b) → Type u)
    (c : C a rfl) :
    {_h : RwEq (Path.trans (Path.refl a) (Path.refl a)) (Path.refl a) // jElim C c (Path.refl a) =
    c} := by
  exact ⟨RwEq.step (Step.trans_refl_right (Path.refl a)), rfl⟩

/-! ## Σ-types and Π-types with explicit β/η Steps -/

/-- The sum type of a family. -/
noncomputable def SigmaTy {Γ : Ctx} (A : Ty Γ) (B : Ty (ctxExt Γ A)) : Ty Γ :=
  fun γ => Sigma (fun a : A γ => B ⟨γ, a⟩)

/-- The pair of two terms. -/
noncomputable def sigmaPair {Γ : Ctx} {A : Ty Γ} {B : Ty (ctxExt Γ A)}
    (a : Tm Γ A) (b : Tm Γ (fun γ => B ⟨γ, a γ⟩)) :
    Tm Γ (SigmaTy A B) :=
  fun γ => ⟨a γ, b γ⟩

/-- The first component of a term of a sum type. -/
noncomputable def sigmaFstTm {Γ : Ctx} {A : Ty Γ} {B : Ty (ctxExt Γ A)}
    (t : Tm Γ (SigmaTy A B)) : Tm Γ A :=
  fun γ => (t γ).1

/-- The second component of a term of a sum type. -/
noncomputable def sigmaSndTm {Γ : Ctx} {A : Ty Γ} {B : Ty (ctxExt Γ A)}
    (t : Tm Γ (SigmaTy A B)) :
    Tm Γ (fun γ => B ⟨γ, (sigmaFstTm t) γ⟩) :=
  fun γ => (t γ).2

/-- The product type of a family. -/
noncomputable def PiTy {Γ : Ctx} (A : Ty Γ) (B : Ty (ctxExt Γ A)) : Ty Γ :=
  fun γ => (a : A γ) → B ⟨γ, a⟩

/-- Lambda abstraction. -/
noncomputable def piLam {Γ : Ctx} {A : Ty Γ} {B : Ty (ctxExt Γ A)}
    (body : Tm (ctxExt Γ A) B) : Tm Γ (PiTy A B) :=
  fun γ a => body ⟨γ, a⟩

/-- Application. -/
noncomputable def piApp {Γ : Ctx} {A : Ty Γ} {B : Ty (ctxExt Γ A)}
    (f : Tm Γ (PiTy A B)) (a : Tm Γ A) : Tm Γ (fun γ => B ⟨γ, a γ⟩) :=
  fun γ => f γ (a γ)

/-- The step that reduces the first component of a pair of paths. -/
noncomputable def sigmaFstBetaStep {A : Type u} {B : A → Type u}
    {a₁ a₂ : A} {b₁ : B a₁} {b₂ : B a₂}
    (p : Path a₁ a₂)
    (q : Path (Path.transport (A := A) (D := fun a => B a) p b₁) b₂) :
    RwStep (A := A) (Path.sigmaFst (B := B) (Path.sigmaMk (B := B) p q))
      (Path.stepChain (A := A) p.toEq) :=
  Step.sigma_fst_beta (A := A) (B := B) p q

/-- The step that reduces the second component of a pair of paths. -/
noncomputable def sigmaSndBetaStep {A : Type u} {B : A → Type u}
    {a₁ a₂ : A} {b₁ : B a₁} {b₂ : B a₂}
    (p : Path a₁ a₂)
    (q : Path (Path.transport (A := A) (D := fun a => B a) p b₁) b₂) :
    RwStep (A := B a₂) (Path.sigmaSnd (B := B) (Path.sigmaMk (B := B) p q))
      (Path.stepChain
        (A := B a₂)
        (a := Path.transport (A := A) (D := fun a => B a)
              (Path.sigmaFst (B := B) (Path.sigmaMk (B := B) p q)) b₁)
        (b := b₂)
        q.toEq) :=
  Step.sigma_snd_beta (A₀ := A) (B := B) p q

/-- The step that rebuilds a path in a sum type from its two components. -/
noncomputable def sigmaEtaStep {A : Type u} {B : A → Type u}
    {a₁ a₂ : A} {b₁ : B a₁} {b₂ : B a₂}
    (p : Path (Sigma.mk a₁ b₁) (Sigma.mk a₂ b₂)) :
    RwStep (A := Sigma B) (Path.sigmaMk (B := B) (Path.sigmaFst (B := B) p)
    (Path.sigmaSnd (B := B) p)) p :=
  Step.sigma_eta p

/-- The first component of a pair of paths, up to `RwEq`. -/
noncomputable def sigmaFstBetaRwEq {A : Type u} {B : A → Type u}
    {a₁ a₂ : A} {b₁ : B a₁} {b₂ : B a₂}
    (p : Path a₁ a₂)
    (q : Path (Path.transport (A := A) (D := fun a => B a) p b₁) b₂) :
    RwEq (Path.sigmaFst (B := B) (Path.sigmaMk (B := B) p q))
      (Path.stepChain (A := A) p.toEq) :=
  RwEq.step (sigmaFstBetaStep p q)

/-- The second component of a pair of paths, up to `RwEq`. -/
noncomputable def sigmaSndBetaRwEq {A : Type u} {B : A → Type u}
    {a₁ a₂ : A} {b₁ : B a₁} {b₂ : B a₂}
    (p : Path a₁ a₂)
    (q : Path (Path.transport (A := A) (D := fun a => B a) p b₁) b₂) :
    RwEq (Path.sigmaSnd (B := B) (Path.sigmaMk (B := B) p q))
      (Path.stepChain
        (A := B a₂)
        (a := Path.transport (A := A) (D := fun a => B a)
              (Path.sigmaFst (B := B) (Path.sigmaMk (B := B) p q)) b₁)
        (b := b₂)
        q.toEq) :=
  RwEq.step (sigmaSndBetaStep p q)

/-- A path between dependent pairs is the pair of its components, up to `RwEq`. -/
noncomputable def sigmaEtaRwEq {A : Type u} {B : A → Type u}
    {a₁ a₂ : A} {b₁ : B a₁} {b₂ : B a₂}
    (p : Path (Sigma.mk a₁ b₁) (Sigma.mk a₂ b₂)) :
    RwEq (Path.sigmaMk (B := B) (Path.sigmaFst (B := B) p) (Path.sigmaSnd (B := B) p)) p :=
  RwEq.step (sigmaEtaStep p)

/-- The step that reduces the path from function extensionality, applied at a point. -/
noncomputable def piBetaStep {α β : Type u} {f g : α → β}
    (p : ∀ x : α, Path (f x) (g x)) (a : α) :
    RwStep (A := β) (Path.app (Path.lamCongr p) a) (p a) := by
  simpa [Path.app] using (Step.fun_app_beta (A := β) (α := α) p a)

/-- The step that rebuilds a path of functions from its values. -/
noncomputable def piEtaStep {α β : Type u} {f g : α → β}
    (p : Path f g) :
    RwStep (A := (α → β)) (Path.lamCongr (fun x => Path.app p x)) p :=
  Step.fun_eta (α := α) (β := β) (p := p)

/-- The path from function extensionality, applied at a point, up to `RwEq`. -/
noncomputable def piBetaRwEq {α β : Type u} {f g : α → β}
    (p : ∀ x : α, Path (f x) (g x)) (a : α) :
    RwEq (Path.app (Path.lamCongr p) a) (p a) :=
  RwEq.step (piBetaStep p a)

/-- A path of functions is determined by its values, up to `RwEq`. -/
noncomputable def piEtaRwEq {α β : Type u} {f g : α → β}
    (p : Path f g) :
    RwEq (Path.lamCongr (fun x => Path.app p x)) p :=
  RwEq.step (piEtaStep p)

end ComputationalPaths.CwF
