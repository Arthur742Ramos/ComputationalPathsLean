/-
# Categories with Families from Computational Paths

Deep CwF semantics where contexts are types, substitutions are functions,
types-in-context are dependent families, and terms are sections. Identity
types are interpreted by `Path`, with elimination and type formers witnessed
through explicit `Step`/`RwEq` proofs.

`CategoryWithFamilies` is Dybjer's definition (*Internal type theory*, 1996), and `typeFamilies`
shows that types and dependent families satisfy it.  Initiality of a CwF built from syntax is not
treated in this file.
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
namespace ComputationalPaths.CwF

open ComputationalPaths
open ComputationalPaths.Path

/-- Alias for the rewrite step relation to disambiguate from Core.Step. -/
private abbrev RwStep := @ComputationalPaths.Path.Step

universe u

/-! ## Core CwF data from computational paths -/

abbrev Ctx := Type u
abbrev Sub (Δ Γ : Ctx) := Δ → Γ
abbrev Ty (Γ : Ctx) := Γ → Type u
abbrev Tm (Γ : Ctx) (A : Ty Γ) := (γ : Γ) → A γ

@[simp] noncomputable def subId (Γ : Ctx) : Sub Γ Γ := fun γ => γ

@[simp] noncomputable def subComp {Γ Δ Θ : Ctx} (σ : Sub Δ Γ) (τ : Sub Θ Δ) : Sub Θ Γ :=
  fun θ => σ (τ θ)

@[simp] noncomputable def tySub {Γ Δ : Ctx} (A : Ty Γ) (σ : Sub Δ Γ) : Ty Δ :=
  fun δ => A (σ δ)

@[simp] noncomputable def tmSub {Γ Δ : Ctx} {A : Ty Γ} (t : Tm Γ A) (σ : Sub Δ Γ) :
    Tm Δ (tySub A σ) :=
  fun δ => t (σ δ)

noncomputable def ctxExt (Γ : Ctx) (A : Ty Γ) : Ctx := Sigma A

noncomputable def projSub {Γ : Ctx} (A : Ty Γ) : Sub (ctxExt Γ A) Γ := Sigma.fst

noncomputable def varTm {Γ : Ctx} (A : Ty Γ) : Tm (ctxExt Γ A) (tySub A (projSub A)) := Sigma.snd

noncomputable def extSub {Γ Δ : Ctx} {A : Ty Γ} (σ : Sub Δ Γ) (t : Tm Δ (tySub A σ)) :
    Sub Δ (ctxExt Γ A) :=
  fun δ => ⟨σ δ, t δ⟩

/-! ## The definition of a category with families -/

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

/-! ## Identity type former from computational paths -/

noncomputable def IdTy {Γ : Ctx} {A : Ty Γ} (a b : Tm Γ A) : Ty Γ :=
  fun γ => Path (a γ) (b γ)

noncomputable def idRefl {Γ : Ctx} {A : Ty Γ} (a : Tm Γ A) : Tm Γ (IdTy a a) :=
  fun γ => Path.refl (a γ)

theorem id_subst {Γ Δ : Ctx} {A : Ty Γ} (a b : Tm Γ A) (σ : Sub Δ Γ) :
    tySub (IdTy a b) σ = IdTy (tmSub a σ) (tmSub b σ) := rfl

noncomputable def idSubstCongr {Γ Δ : Ctx} {A : Ty Γ} (a b : Tm Γ A)
    (σ : Sub Δ Γ) (δ : Δ)
    (p : IdTy a b (σ δ)) :
    IdTy (tmSub a σ) (tmSub b σ) δ :=
  Path.congrArg (fun x => x) p

noncomputable def idSubstCongr_rw {Γ Δ : Ctx} {A : Ty Γ} (a b : Tm Γ A)
    (σ : Sub Δ Γ) (δ : Δ)
    (p : IdTy a b (σ δ)) :
    RwEq (idSubstCongr a b σ δ p) p :=
  rweq_of_eq (Path.congrArg_id p)

/-! ## J eliminator derived from computational paths -/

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

noncomputable def jElim_refl_via_step {A : Type u} {a : A}
    (C : (b : A) → (a = b) → Type u)
    (c : C a rfl) :
    {_h : RwEq (Path.trans (Path.refl a) (Path.refl a)) (Path.refl a) // jElim C c (Path.refl a) = c} := by
  exact ⟨RwEq.step (Step.trans_refl_right (Path.refl a)), rfl⟩

/-! ## Σ-types and Π-types with explicit β/η Steps -/

noncomputable def SigmaTy {Γ : Ctx} (A : Ty Γ) (B : Ty (ctxExt Γ A)) : Ty Γ :=
  fun γ => Sigma (fun a : A γ => B ⟨γ, a⟩)

noncomputable def sigmaPair {Γ : Ctx} {A : Ty Γ} {B : Ty (ctxExt Γ A)}
    (a : Tm Γ A) (b : Tm Γ (fun γ => B ⟨γ, a γ⟩)) :
    Tm Γ (SigmaTy A B) :=
  fun γ => ⟨a γ, b γ⟩

noncomputable def sigmaFstTm {Γ : Ctx} {A : Ty Γ} {B : Ty (ctxExt Γ A)}
    (t : Tm Γ (SigmaTy A B)) : Tm Γ A :=
  fun γ => (t γ).1

noncomputable def sigmaSndTm {Γ : Ctx} {A : Ty Γ} {B : Ty (ctxExt Γ A)}
    (t : Tm Γ (SigmaTy A B)) :
    Tm Γ (fun γ => B ⟨γ, (sigmaFstTm t) γ⟩) :=
  fun γ => (t γ).2

noncomputable def PiTy {Γ : Ctx} (A : Ty Γ) (B : Ty (ctxExt Γ A)) : Ty Γ :=
  fun γ => (a : A γ) → B ⟨γ, a⟩

noncomputable def piLam {Γ : Ctx} {A : Ty Γ} {B : Ty (ctxExt Γ A)}
    (body : Tm (ctxExt Γ A) B) : Tm Γ (PiTy A B) :=
  fun γ a => body ⟨γ, a⟩

noncomputable def piApp {Γ : Ctx} {A : Ty Γ} {B : Ty (ctxExt Γ A)}
    (f : Tm Γ (PiTy A B)) (a : Tm Γ A) : Tm Γ (fun γ => B ⟨γ, a γ⟩) :=
  fun γ => f γ (a γ)

noncomputable def sigmaFstBetaStep {A : Type u} {B : A → Type u}
    {a₁ a₂ : A} {b₁ : B a₁} {b₂ : B a₂}
    (p : Path a₁ a₂)
    (q : Path (Path.transport (A := A) (D := fun a => B a) p b₁) b₂) :
    RwStep (A := A) (Path.sigmaFst (B := B) (Path.sigmaMk (B := B) p q))
      (Path.stepChain (A := A) p.toEq) :=
  Step.sigma_fst_beta (A := A) (B := B) p q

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

noncomputable def sigmaEtaStep {A : Type u} {B : A → Type u}
    {a₁ a₂ : A} {b₁ : B a₁} {b₂ : B a₂}
    (p : Path (Sigma.mk a₁ b₁) (Sigma.mk a₂ b₂)) :
    RwStep (A := Sigma B) (Path.sigmaMk (B := B) (Path.sigmaFst (B := B) p) (Path.sigmaSnd (B := B) p)) p :=
  Step.sigma_eta p

noncomputable def sigmaFstBetaRwEq {A : Type u} {B : A → Type u}
    {a₁ a₂ : A} {b₁ : B a₁} {b₂ : B a₂}
    (p : Path a₁ a₂)
    (q : Path (Path.transport (A := A) (D := fun a => B a) p b₁) b₂) :
    RwEq (Path.sigmaFst (B := B) (Path.sigmaMk (B := B) p q))
      (Path.stepChain (A := A) p.toEq) :=
  RwEq.step (sigmaFstBetaStep p q)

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

noncomputable def sigmaEtaRwEq {A : Type u} {B : A → Type u}
    {a₁ a₂ : A} {b₁ : B a₁} {b₂ : B a₂}
    (p : Path (Sigma.mk a₁ b₁) (Sigma.mk a₂ b₂)) :
    RwEq (Path.sigmaMk (B := B) (Path.sigmaFst (B := B) p) (Path.sigmaSnd (B := B) p)) p :=
  RwEq.step (sigmaEtaStep p)

noncomputable def piBetaStep {α β : Type u} {f g : α → β}
    (p : ∀ x : α, Path (f x) (g x)) (a : α) :
    RwStep (A := β) (Path.app (Path.lamCongr p) a) (p a) := by
  simpa [Path.app] using (Step.fun_app_beta (A := β) (α := α) p a)

noncomputable def piEtaStep {α β : Type u} {f g : α → β}
    (p : Path f g) :
    RwStep (A := (α → β)) (Path.lamCongr (fun x => Path.app p x)) p :=
  Step.fun_eta (α := α) (β := β) (p := p)

noncomputable def piBetaRwEq {α β : Type u} {f g : α → β}
    (p : ∀ x : α, Path (f x) (g x)) (a : α) :
    RwEq (Path.app (Path.lamCongr p) a) (p a) :=
  RwEq.step (piBetaStep p a)

noncomputable def piEtaRwEq {α β : Type u} {f g : α → β}
    (p : Path f g) :
    RwEq (Path.lamCongr (fun x => Path.app p x)) p :=
  RwEq.step (piEtaStep p)

/-! ## Triples of identity maps -/

/-- Three maps, on substitutions, on types and on terms, that are each the identity.  In spite of
the name this is not a morphism between two categories with families: there is no second one and no
syntax. -/
structure CwFMorToSyntactic.{u_1, u_2, u_3, u_4, u_5, u_6} where
  onSub : (Γ : Ctx.{u_1}) → (Δ : Ctx.{u_2}) → Sub Δ Γ → Sub Δ Γ
  onTy : (Γ : Ctx.{u_3}) → Ty.{u_4, _} Γ → Ty Γ
  onTm : (Γ : Ctx.{u_5}) → (A : Ty.{u_6, _} Γ) → Tm Γ A → Tm Γ A
  sub_id : ∀ (Γ Δ : Ctx) (σ : Sub Δ Γ), onSub Γ Δ σ = σ
  ty_id : ∀ (Γ : Ctx) (A : Ty Γ), onTy Γ A = A
  tm_id : ∀ (Γ : Ctx) (A : Ty Γ) (t : Tm Γ A), onTm Γ A t = t

/-- The three identity maps. -/
noncomputable def toSyntactic : CwFMorToSyntactic where
  onSub := fun _ _ σ => σ
  onTy := fun _ A => A
  onTm := fun _ _ t => t
  sub_id := fun _ _ _σ => rfl
  ty_id := fun _ _A => rfl
  tm_id := fun _ _ _t => rfl

noncomputable def toSyntactic_id_preserves_paths {Γ : Ctx} {A : Ty Γ}
    (a b : Tm Γ A) (γ : Γ) (p : IdTy a b γ) :
    RwEq (Path.congrArg (fun x => x) p) p :=
  rweq_of_eq (Path.congrArg_id p)

noncomputable def toSyntactic_unit_step {Γ : Ctx} {A : Ty Γ} (t : Tm Γ A) :
    RwEq (Path.trans (Path.refl t) (Path.refl t)) (Path.refl t) :=
  RwEq.step (Step.trans_refl_right (Path.refl t))

/-- `CwFMorToSyntactic` has exactly one element, since its fields say that the three maps are
identities.  This is not initiality of a category with families. -/
theorem cwfMorToSyntactic_unique (F : CwFMorToSyntactic) :
    F = toSyntactic := by
  cases F with
  | mk onSub onTy onTm sub_id ty_id tm_id =>
      have hSub : onSub = (fun (Γ Δ : Ctx) (σ : Sub Δ Γ) => σ) := by
        funext Γ Δ σ
        exact sub_id Γ Δ σ
      have hTy : onTy = (fun (Γ : Ctx) (A : Ty Γ) => A) := by
        funext Γ A
        exact ty_id Γ A
      have hTm : onTm = (fun (Γ : Ctx) (A : Ty Γ) (t : Tm Γ A) => t) := by
        funext Γ A t
        exact tm_id Γ A t
      cases hSub
      cases hTy
      cases hTm
      rfl

/-- The older name of `cwfMorToSyntactic_unique`.  It says only that three maps that are identities
are the identities.  No initiality of a category with families is stated or proved here. -/
theorem computational_paths_cwf_initial (F : CwFMorToSyntactic) :
    F = toSyntactic :=
  cwfMorToSyntactic_unique F

end ComputationalPaths.CwF
