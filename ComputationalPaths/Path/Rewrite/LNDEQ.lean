/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.Step
import ComputationalPaths.Path.Rewrite.Rw
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# LNDEQ rewrite tags

Enumerates the rewrite mnemonics from Definition 3.21 (plus the two `tt` completions)
and packages their associated `Step`/`Rw` witnesses.
-/

namespace ComputationalPaths
namespace Path
namespace Rewrite
namespace LNDEQ

universe u

/-- Enumerates the paper's rule names. -/
inductive Rule where
  | sr
  | ss
  | tr
  | tsr
  | rrr
  | lrr
  | slr
  | srr
  | slss
  | slsss
  | srsr
  | srrrr
  | mx2l1
  | mx2l2
  | mx2r1
  | mx2r2
  | mx3l
  | mx3r
  | mxlam
  | mxsigmaFst
  | mxsigmaSnd
  | mxetaProd
  | mxcase
  | mxetaFun
  | mxetaSigma
  | stss
  | ssbl
  | ssbr
  | sx
  | sxss
  | smss
  | smfst
  | smsnd
  | smcase
  | smsigma
  | tsbll
  | tsbrl
  | tsblr
  | tsbrr
  | tt
  | ttsv
  | tstu
  -- Rules 40-47 from Chapter 5
  | tf      -- Rule 40: τ(μ(r),μ(s)) = μ(τ(r,s)) - definitional
  | cf      -- Rule 41: μ_g(μ_f(p)) = μ_{g∘f}(p) - definitional
  | ci      -- Rule 42: μ_{Id}(p) = p - definitional
  | hp      -- Rule 43: τ(H(x), μ_g(p)) = τ(μ_f(p), H(y)) - homotopy naturality
  | mxc     -- Rule 44: μ_f(ε_∧(p,q)) = ε_∧(μ_g(p), μ_h(q)) - product map congruence
  | mxp     -- Rule 45: μ_f(ρ_x) = ρ_{f(x)} - definitional
  | nxp     -- Rule 46: ν(ρ) = ρ_{f(x)} - definitional
  | xxp     -- Rule 47: ξ(ρ) = ρ - definitional
  deriving DecidableEq, Repr

/-- A tagged `Step` witness along with its source/target paths. -/
structure Instantiation where
  {A : Type u}
  {a b : A}
  (rule : Rule)
  (p q : Path a b)
  (step : Step (A := A) p q)

attribute [simp] Instantiation.step

namespace Instantiation

variable {i : Instantiation}

/-- Recover the underlying `Step`. -/
@[simp] noncomputable def toStep : Step (A := _) i.p i.q :=
  i.step

/-- Promote the instantiation to a single-step `Rw`. -/
@[simp] theorem toRw : Rw (A := _) i.p i.q :=
  rw_of_step i.step

/-- Promote the instantiation to the symmetric closure. -/
noncomputable def toRwEq : RwEq (A := _) i.p i.q :=
  rweq_of_step i.step

/-! ### Soundness/completeness package for instantiated LNDEQ rules -/

@[simp] theorem step_sound (i : Instantiation) :
    i.p.toEq = i.q.toEq :=
  step_toEq i.step

@[simp] theorem rw_sound (i : Instantiation) :
    i.p.toEq = i.q.toEq :=
  rw_toEq i.toRw

@[simp] theorem rweq_sound (i : Instantiation) :
    i.p.toEq = i.q.toEq :=
  rweq_toEq i.toRwEq

@[simp] theorem complete_to_rw (i : Instantiation) :
    Rw (A := _) i.p i.q :=
  i.toRw

/-- The two sides of an instantiated rule are rewrite equivalent. -/
noncomputable def complete_to_rweq (i : Instantiation) :
    RwEq (A := _) i.p i.q :=
  i.toRwEq

@[simp] theorem normalize_eq (i : Instantiation) :
    normalize i.p = normalize i.q :=
  normalize_of_rweq (p := i.p) (q := i.q) i.toRwEq

@[simp] theorem source_isNormal (i : Instantiation) :
    IsNormal (normalize i.p) :=
  normalize_isNormal i.p

@[simp] theorem target_isNormal (i : Instantiation) :
    IsNormal (normalize i.q) :=
  normalize_isNormal i.q

@[simp] theorem sound_complete_rw_bundle (i : Instantiation) :
    i.p.toEq = i.q.toEq ∧ Rw (A := _) i.p i.q :=
  ⟨i.rw_sound, i.toRw⟩

/-- The two sides of an instantiated rule are equal as proofs, and rewrite equivalent. -/
noncomputable def sound_complete_rweq_bundle (i : Instantiation) :
    PProd (i.p.toEq = i.q.toEq) (RwEq (A := _) i.p i.q) :=
  ⟨i.rweq_sound, i.toRwEq⟩

@[simp] theorem normalize_idem_source (i : Instantiation) :
    normalize (normalize i.p) = normalize i.p :=
  normalize_idem i.p

@[simp] theorem normalize_idem_target (i : Instantiation) :
    normalize (normalize i.q) = normalize i.q :=
  normalize_idem i.q

@[simp] theorem normalized_pair_isNormal (i : Instantiation) :
    IsNormal (normalize i.p) ∧ IsNormal (normalize i.q) :=
  ⟨i.source_isNormal, i.target_isNormal⟩

@[simp] theorem rw_sound_symm (i : Instantiation) :
    i.q.toEq = i.p.toEq :=
  i.rw_sound.symm

@[simp] theorem rweq_sound_symm (i : Instantiation) :
    i.q.toEq = i.p.toEq :=
  i.rweq_sound.symm

@[simp] theorem normalize_source_toEq (i : Instantiation) :
    (normalize i.p).toEq = i.p.toEq :=
  normalize_toEq i.p

@[simp] theorem normalize_target_toEq (i : Instantiation) :
    (normalize i.q).toEq = i.q.toEq :=
  normalize_toEq i.q

@[simp] theorem normalize_toEq_agree (i : Instantiation) :
    (normalize i.p).toEq = (normalize i.q).toEq := by
  simp

@[simp] theorem complete_sound_rw_pair (i : Instantiation) :
    Rw (A := _) i.p i.q ∧ i.p.toEq = i.q.toEq :=
  ⟨i.toRw, i.rw_sound⟩

/-- The pair of `sound_complete_rweq_bundle` in the other order. -/
noncomputable def complete_sound_rweq_pair (i : Instantiation) :
    PProd (RwEq (A := _) i.p i.q) (i.p.toEq = i.q.toEq) :=
  ⟨i.toRwEq, i.rweq_sound⟩

/-- The normalizations of the two sides of an instantiation are normal and equal.
Normality holds for `normalize p` with any path `p`, by the definition of `normalize`, and
says nothing about termination of rewriting. -/
@[simp] theorem normal_bundle (i : Instantiation) :
    IsNormal (normalize i.p) ∧ IsNormal (normalize i.q) ∧ normalize i.p = normalize i.q :=
  ⟨i.source_isNormal, i.target_isNormal, i.normalize_eq⟩

end Instantiation

/- Smart constructors producing tagged steps for the primitive rules. -/
namespace Builder

section

variable {A : Type u}

/-- Rule `sr`: `symm (refl a)` rewrites to `refl a`. -/
@[simp] noncomputable def instSr (a : A) : Instantiation :=
  { rule := Rule.sr
    , p := Path.symm (Path.refl a)
    , q := Path.refl a
    , step := Step.symm_refl (A := A) a }

/-- Rule `ss`: `symm (symm p)` rewrites to `p`. -/
@[simp] noncomputable def instSs {a b : A} (p : Path a b) : Instantiation :=
  { rule := Rule.ss
    , p := Path.symm (Path.symm p)
    , q := p
    , step := Step.symm_symm (A := A) (p := p) }

/-- Rule `tr`: `trans p (symm p)` rewrites to `refl x`. -/
@[simp] noncomputable def instTr {x y : A} (p : Path x y) : Instantiation :=
  { rule := Rule.tr
    , p := Path.trans p (Path.symm p)
    , q := Path.refl x
    , step := Step.trans_symm (A := A) (p := p) }

/-- Rule `tsr`: `trans (symm p) p` rewrites to `refl y`. -/
@[simp] noncomputable def instTsr {x y : A} (p : Path x y) : Instantiation :=
  { rule := Rule.tsr
    , p := Path.trans (Path.symm p) p
    , q := Path.refl y
    , step := Step.symm_trans (A := A) (p := p) }

/-- Rule `rrr`: `trans p (refl y)` rewrites to `p`. -/
@[simp] noncomputable def instRrr {x y : A} (p : Path x y) : Instantiation :=
  { rule := Rule.rrr
    , p := Path.trans p (Path.refl y)
    , q := p
    , step := Step.trans_refl_right (A := A) (p := p) }

/-- Rule `lrr`: `trans (refl x) p` rewrites to `p`. -/
@[simp] noncomputable def instLrr {x y : A} (p : Path x y) : Instantiation :=
  { rule := Rule.lrr
    , p := Path.trans (Path.refl x) p
    , q := p
    , step := Step.trans_refl_left (A := A) (p := p) }

end

section

/-- Rule `slr`: left substitution into a reflexive path is the image of `p` under the context. -/
@[simp] noncomputable def instSlr (C : Context A B) {a₁ a₂ : A} (p : Path a₁ a₂) : Instantiation :=
  { rule := Rule.slr
    , p := Context.substLeft (A := A) (B := B) C (Path.refl (C.fill a₁)) p
    , q := Context.map (A := A) (B := B) C p
    , step := Step.context_subst_left_refl_left (A := A) (B := B) (C := C) (p := p) }

/-- Rule `srr`: right substitution into a reflexive path is the image of `p` under the context. -/
@[simp] noncomputable def instSrr (C : Context A B) {a₁ a₂ : A} (p : Path a₁ a₂) : Instantiation :=
  { rule := Rule.srr
    , p := Context.substRight (A := A) (B := B) C p (Path.refl (C.fill a₂))
    , q := Context.map (A := A) (B := B) C p
    , step := Step.context_subst_right_refl_right (A := A) (B := B) (C := C) (p := p) }

/-- Rule `slss`: an inner left substitution of a reflexive path can be dropped. -/
@[simp] noncomputable def instSlss (C : Context A B) {x : B} {a₁ a₂ : A}
    (r : Path x (C.fill a₁)) (p : Path a₁ a₂) : Instantiation :=
  { rule := Rule.slss
    , p := Context.substLeft (A := A) (B := B) C
        (Context.substLeft (A := A) (B := B) C r (Path.refl a₁)) p
    , q := Context.substLeft (A := A) (B := B) C r p
    , step := Step.context_subst_left_idempotent (A := A) (B := B)
        (C := C) (r := r) (p := p) }

/-- Rule `slsss`: rule `slss` under `symm`. -/
@[simp] noncomputable def instSlsss (C : Context A B) {x : B} {a₁ a₂ : A}
    (r : Path x (C.fill a₁)) (p : Path a₁ a₂) : Instantiation :=
  { rule := Rule.slsss
    , p := Path.symm
        (Context.substLeft (A := A) (B := B) C
          (Context.substLeft (A := A) (B := B) C r (Path.refl a₁)) p)
    , q := Path.symm (Context.substLeft (A := A) (B := B) C r p)
    , step :=
        Step.symm_congr
          (Step.context_subst_left_idempotent (A := A) (B := B)
            (C := C) (r := r) (p := p)) }

/-- Rule `srsr`: an inner right substitution of a reflexive path can be dropped. -/
@[simp] noncomputable def instSrsr (C : Context A B) {a₁ a₂ : A} {y : B}
    (p : Path a₁ a₂) (t : Path (C.fill a₂) y) : Instantiation :=
  { rule := Rule.srsr
    , p := Context.substRight (A := A) (B := B) C p
        (Context.substRight (A := A) (B := B) C (Path.refl a₂) t)
    , q := Context.substRight (A := A) (B := B) C p t
    , step := Step.context_subst_right_cancel_inner (A := A)
        (B := B) (C := C) (p := p) (t := t) }

/-- Rule `srrrr`: an outer right substitution of a reflexive path can be dropped. -/
@[simp] noncomputable def instSrrrr (C : Context A B) {a₁ a₂ : A} {y : B}
    (p : Path a₁ a₂) (t : Path (C.fill a₂) y) : Instantiation :=
  { rule := Rule.srrrr
    , p := Context.substRight (A := A) (B := B) C (Path.refl a₁)
        (Context.substRight (A := A) (B := B) C p t)
    , q := Context.substRight (A := A) (B := B) C p t
    , step := Step.context_subst_right_cancel_outer (A := A)
        (B := B) (C := C) (p := p) (t := t) }

/-- Rule `tsbll`: `trans r (map C p)` rewrites to the left substitution of `p` after `r`. -/
@[simp] noncomputable def instTsbll (C : Context A B) {x : B} {a₁ a₂ : A}
    (r : Path x (C.fill a₁)) (p : Path a₁ a₂) : Instantiation :=
  { rule := Rule.tsbll
    , p := Path.trans r (Context.map (A := A) (B := B) C p)
    , q := Context.substLeft (A := A) (B := B) C r p
    , step := Step.context_subst_left_beta (A := A) (B := B)
        (C := C) (r := r) (p := p) }

/-- Rule `tsbrl`: `trans (map C p) t` rewrites to the right substitution of `p` before `t`. -/
@[simp] noncomputable def instTsbrl (C : Context A B) {a₁ a₂ : A} {y : B}
    (p : Path a₁ a₂) (t : Path (C.fill a₂) y) : Instantiation :=
  { rule := Rule.tsbrl
    , p := Path.trans (Context.map (A := A) (B := B) C p) t
    , q := Context.substRight (A := A) (B := B) C p t
    , step := Step.context_subst_right_beta (A := A) (B := B)
        (C := C) (p := p) (t := t) }

/-- Rule `tsblr`: a left substitution followed by `t` rewrites to `r` followed by a right
substitution. -/
@[simp] noncomputable def instTsblr (C : Context A B) {x : B} {a₁ a₂ : A} {y : B}
    (r : Path x (C.fill a₁)) (p : Path a₁ a₂) (t : Path (C.fill a₂) y) : Instantiation :=
  { rule := Rule.tsblr
    , p := Path.trans (Context.substLeft (A := A) (B := B) C r p) t
    , q := Path.trans r (Context.substRight (A := A) (B := B) C p t)
    , step := Step.context_subst_left_assoc (A := A) (B := B)
        (C := C) (r := r) (p := p) (t := t) }

/-- Rule `tsbrr`: composition after a right substitution moves inside it. -/
@[simp] noncomputable def instTsbrr (C : Context A B) {a₁ a₂ : A} {y z : B}
    (p : Path a₁ a₂) (t : Path (C.fill a₂) y) (u : Path y z) : Instantiation :=
  { rule := Rule.tsbrr
    , p := Path.trans (Context.substRight (A := A) (B := B) C p t) u
    , q := Context.substRight (A := A) (B := B) C p (Path.trans t u)
    , step := Step.context_subst_right_assoc (A := A) (B := B)
        (C := C) (p := p) (t := t) (u := u) }

end

section

variable {A : Type u} {B : Type u}

/-- Rule `mx2l1`: the first projection of a path of pairs rewrites to its first component. -/
@[simp] noncomputable def instMx2l1 {a₁ a₂ : A} {b₁ b₂ : B}
  (p : Path a₁ a₂) (q : Path b₁ b₂) : Instantiation :=
  { rule := Rule.mx2l1
    , p := Path.congrArg Prod.fst
        (Path.map2 (A := A) (B := B) (C := Prod A B) Prod.mk p q)
    , q := p
    , step := Step.prod_fst_beta (A := A) (B := B) (p := p) (q := q) }

/-- Rule `mx2l2`. In this encoding it is the same instance as `mx2l1`. -/
@[simp] noncomputable def instMx2l2 {a₁ a₂ : A} {b₁ b₂ : B}
    (p : Path a₁ a₂) (q : Path b₁ b₂) : Instantiation :=
  { rule := Rule.mx2l2
    , p := Path.congrArg Prod.fst
        (Path.map2 (A := A) (B := B) (C := Prod A B) Prod.mk p q)
    , q := p
    , step := Step.prod_fst_beta (A := A) (B := B) (p := p) (q := q) }

/-- Rule `mx2r1`: the second projection of a path of pairs rewrites to its second component. -/
@[simp] noncomputable def instMx2r1 {a₁ a₂ : A} {b₁ b₂ : B}
    (p : Path a₁ a₂) (q : Path b₁ b₂) : Instantiation :=
  { rule := Rule.mx2r1
    , p := Path.congrArg Prod.snd
        (Path.map2 (A := A) (B := B) (C := Prod A B) Prod.mk p q)
    , q := q
    , step := Step.prod_snd_beta (A := B) (B := A)
        (p := p) (q := q) }

/-- Rule `mx2r2`: rule `mx2r1` with a reflexive first component. -/
@[simp] noncomputable def instMx2r2 {a : A} {b₁ b₂ : B}
    (q : Path b₁ b₂) : Instantiation :=
  { rule := Rule.mx2r2
    , p := Path.congrArg Prod.snd
        (Path.map2 (A := A) (B := B) (C := Prod A B) Prod.mk
          (Path.refl a) q)
    , q := q
    , step := Step.prod_snd_beta (A := B) (B := A)
        (p := Path.refl a) (q := q) }

/-- Rule `mxetaProd`: the pair of the two projections of `p` rewrites to `p`. -/
@[simp] noncomputable def instMxetaProd {α β : Type u}
    {a₁ a₂ : α} {b₁ b₂ : β}
    (p : Path (A := Prod α β) (a₁, b₁) (a₂, b₂)) : Instantiation :=
  { rule := Rule.mxetaProd
    , p := Path.prodMk (Path.fst p) (Path.snd p)
    , q := p
    , step := Step.prod_eta (α := α) (β := β) (p := p) }

end

section

variable {A : Type u} {α β : Type u}

/-- Rule `mx3l`: case analysis on the image of `p` under `Sum.inl` rewrites to the left branch. -/
@[simp] noncomputable def instMx3l {a₁ a₂ : α} (f : α → A) (g : β → A)
    (p : Path a₁ a₂) : Instantiation :=
  let h : Sum α β → A := fun
    | Sum.inl a => f a
    | Sum.inr b => g b
  let hEq : Sum.rec f g = h := by
    funext x
    cases x <;> rfl
  { rule := Rule.mx3l
    , p := Path.congrArg h (Path.congrArg Sum.inl p)
    , q := Path.congrArg f p
    , step := by
        simpa [h, hEq] using
          (Step.sum_rec_inl_beta (A := A) (α := α) (β := β)
            (f := f) (g := g) (p := p)) }

/-- Rule `mx3r`: case analysis on the image of `p` under `Sum.inr` rewrites to the right branch. -/
@[simp] noncomputable def instMx3r {b₁ b₂ : β} (f : α → A) (g : β → A)
    (p : Path b₁ b₂) : Instantiation :=
  let h : Sum α β → A := fun
    | Sum.inl a => f a
    | Sum.inr b => g b
  let hEq : Sum.rec f g = h := by
    funext x
    cases x <;> rfl
  { rule := Rule.mx3r
    , p := Path.congrArg h (Path.congrArg Sum.inr p)
    , q := Path.congrArg g p
    , step := by
        simpa [h, hEq] using
          (Step.sum_rec_inr_beta (A := A) (α := α) (β := β)
            (f := f) (g := g) (p := p)) }

/-- Rule `mxcase`: a rewrite step may be made under case analysis on a sum. -/
@[simp] noncomputable def instMxcase {a₁ a₂ : Sum α β}
    (f : α → A) (g : β → A)
    {p q : Path a₁ a₂} (h : Step (A := Sum α β) p q) : Instantiation :=
  let C : Context (Sum α β) A := ⟨Sum.rec f g⟩
  { rule := Rule.mxcase
    , p := Context.map (A := Sum α β) (B := A) C p
    , q := Context.map (A := Sum α β) (B := A) C q
    , step := Step.context_congr (A := Sum α β) (B := A)
        (C := C) (p := p) (q := q) h }

/-- Rule `sx`: `symm` moves inside the image under `Sum.inl`. -/
@[simp] noncomputable def instSx {a₁ a₂ : α}
    (p : Path a₁ a₂) : Instantiation :=
  let C : Context α (Sum α β) := ⟨fun a => Sum.inl a⟩
  { rule := Rule.sx
    , p := Path.symm (Context.map (A := α) (B := Sum α β) C p)
    , q := Context.map (A := α) (B := Sum α β) C (Path.symm p)
    , step := Step.context_map_symm (A := α) (B := Sum α β)
        (C := C) (p := p) }

/-- Rule `sxss`: `symm` of a pair of paths rewrites to the pair of the inverses. -/
@[simp] noncomputable def instSxss {a₁ a₂ : α} {b₁ b₂ : β}
    (p : Path a₁ a₂) (q : Path b₁ b₂) : Instantiation :=
  { rule := Rule.sxss
    , p := Path.symm (Path.prodMk (p := p) (q := q))
    , q := Path.prodMk (Path.symm p) (Path.symm q)
    , step := Step.prod_mk_symm (A := α) (B := β) (p := p) (q := q) }

/-- Rule `smcase`: `symm` moves inside case analysis on a sum. -/
@[simp] noncomputable def instSmcase {a₁ a₂ : Sum α β}
    (f : α → A) (g : β → A)
    (p : Path a₁ a₂) : Instantiation :=
  let C : Context (Sum α β) A := ⟨Sum.rec f g⟩
  { rule := Rule.smcase
    , p := Path.symm (Context.map (A := Sum α β) (B := A) C p)
    , q := Context.map (A := Sum α β) (B := A) C (Path.symm p)
    , step := Step.context_map_symm (A := Sum α β) (B := A)
        (C := C) (p := p) }

/-- Rule `mxlam`: evaluating a pointwise path of functions at `a` rewrites to the path at `a`. -/
@[simp] noncomputable def instMxlam {f g : α → A} (p : ∀ x : α, Path (f x) (g x)) (a : α) :
    Instantiation :=
  { rule := Rule.mxlam
    , p := Path.congrArg (fun h : α → A => h a)
        (Path.lamCongr (f := f) (g := g) p)
    , q := p a
    , step := Step.fun_app_beta (A := A) (α := α) (f := f) (g := g)
        (p := p) (a := a) }

/-- Rule `smss`: `symm` of a pointwise path of functions rewrites to the pointwise inverse. -/
@[simp] noncomputable def instSmss {f g : α → A}
    (p : ∀ x : α, Path (f x) (g x)) : Instantiation :=
  { rule := Rule.smss
    , p := Path.symm (Path.lamCongr (f := f) (g := g) p)
    , q := Path.lamCongr (f := g) (g := f) (fun x => Path.symm (p x))
    , step := Step.lam_congr_symm (α := α) (β := A)
        (f := f) (g := g) (p := p) }

/-- Rule `mxetaFun`: the pointwise path of the evaluations of `p` rewrites to `p`. -/
@[simp] noncomputable def instMxetaFun {α β : Type u}
    {f g : α → β} (p : Path f g) : Instantiation :=
  { rule := Rule.mxetaFun
    , p := Path.lamCongr (fun x => Path.app p x)
    , q := p
    , step := Step.fun_eta (α := α) (β := β) (p := p) }

end

section

variable {A : Type u} {B : A → Type u}

/-- Rule `mxsigmaFst`: the first projection of a path of dependent pairs rewrites to the one-step
path of its first component. -/
@[simp] noncomputable def instMxsigmaFst {a₁ a₂ : A} {b₁ : B a₁} {b₂ : B a₂}
    (p : Path a₁ a₂)
    (q : Path (Path.transport (A := A) (D := fun a => B a) p b₁) b₂) : Instantiation :=
  { rule := Rule.mxsigmaFst
    , p := Path.congrArg Sigma.fst (Path.sigmaMk (B := B) p q)
    , q := Path.stepChain (A := A) p.toEq
    , step := Step.sigma_fst_beta (A := A) (B := B)
        (p := p) (q := q) }

/-- Rule `mxsigmaSnd`: the second projection of a path of dependent pairs rewrites to a one-step
path. -/
@[simp] noncomputable def instMxsigmaSnd {a₁ a₂ : A} {b₁ : B a₁} {b₂ : B a₂}
    (p : Path a₁ a₂)
    (q : Path (Path.transport (A := A) (D := fun a => B a) p b₁) b₂) : Instantiation :=
  { rule := Rule.mxsigmaSnd
    , p := Path.sigmaSnd (B := B) (Path.sigmaMk (B := B) p q)
    , q := Path.stepChain (A := B a₂)
        (a := Path.transport (A := A) (D := fun a => B a)
                (Path.sigmaFst (B := B) (Path.sigmaMk (B := B) p q)) b₁)
        (b := b₂) q.toEq
    , step := Step.sigma_snd_beta (A₀ := A) (B := B)
        (p := p) (q := q) }

/-- Rule `mxetaSigma`: the dependent pair of the two projections of `p` rewrites to `p`. -/
@[simp] noncomputable def instMxetaSigma {a₁ a₂ : A} {b₁ : B a₁} {b₂ : B a₂}
    (p : Path (A := Sigma B) ⟨a₁, b₁⟩ ⟨a₂, b₂⟩) : Instantiation :=
  { rule := Rule.mxetaSigma
    , p := Path.sigmaMk (Path.sigmaFst p) (Path.sigmaSnd p)
    , q := p
    , step := Step.sigma_eta (A := A) (B := B) (p := p) }

/-- Rule `smsigma`: `symm` moves inside the image under a dependent context. -/
@[simp] noncomputable def instSmsigma (C : DepContext A B)
    {a₁ a₂ : A} (p : Path a₁ a₂) : Instantiation :=
  { rule := Rule.smsigma
    , p := Path.symm (DepContext.map (A := A) (B := B) C p)
    , q := DepContext.symmMap (A := A) (B := B) C p
    , step := Step.depContext_map_symm (A := A) (B := B)
        (C := C) (p := p) }

end

section

variable {A : Type u} {B : Type u}

/-- Rule `smfst`: `symm` moves inside the first projection. -/
@[simp] noncomputable def instSmfst {a₁ a₂ : Prod A B}
    (p : Path a₁ a₂) : Instantiation :=
  let C : Context (Prod A B) A := ⟨Prod.fst⟩
  { rule := Rule.smfst
    , p := Path.symm (Context.map (A := Prod A B) (B := A) C p)
    , q := Context.map (A := Prod A B) (B := A) C (Path.symm p)
    , step := Step.context_map_symm (A := Prod A B) (B := A)
        (C := C) (p := p) }

/-- Rule `smsnd`: `symm` moves inside the second projection. -/
@[simp] noncomputable def instSmsnd {a₁ a₂ : Prod A B}
    (p : Path a₁ a₂) : Instantiation :=
  let C : Context (Prod A B) B := ⟨Prod.snd⟩
  { rule := Rule.smsnd
    , p := Path.symm (Context.map (A := Prod A B) (B := B) C p)
    , q := Context.map (A := Prod A B) (B := B) C (Path.symm p)
    , step := Step.context_map_symm (A := Prod A B) (B := B)
        (C := C) (p := p) }

end

section

variable {A : Type u}

/-- Rule `stss`: `symm (trans p q)` rewrites to `trans (symm q) (symm p)`. -/
@[simp] noncomputable def instStss {a b c : A} (p : Path a b) (q : Path b c) : Instantiation :=
  { rule := Rule.stss
    , p := Path.symm (Path.trans p q)
    , q := Path.trans (Path.symm q) (Path.symm p)
    , step := Step.symm_trans_congr (A := A) (p := p) (q := q) }

/-- Rule `ssbl`: rule `tsbll` under `symm`. -/
@[simp] noncomputable def instSsbl (C : Context A B) {x : B} {a₁ a₂ : A}
    (r : Path x (C.fill a₁)) (p : Path a₁ a₂) : Instantiation :=
  { rule := Rule.ssbl
    , p := Path.symm (Path.trans r (Context.map (A := A) (B := B) C p))
    , q := Path.symm (Context.substLeft (A := A) (B := B) C r p)
    , step :=
        Step.symm_congr
          (Step.context_subst_left_beta (A := A) (B := B)
            (C := C) (r := r) (p := p)) }

/-- Rule `ssbr`: rule `tsbrl` under `symm`. -/
@[simp] noncomputable def instSsbr (C : Context A B) {a₁ a₂ : A} {y : B}
    (p : Path a₁ a₂) (t : Path (C.fill a₂) y) : Instantiation :=
  { rule := Rule.ssbr
    , p := Path.symm (Path.trans (Context.map (A := A) (B := B) C p) t)
    , q := Path.symm (Context.substRight (A := A) (B := B) C p t)
    , step :=
        Step.symm_congr
          (Step.context_subst_right_beta (A := A) (B := B)
            (C := C) (p := p) (t := t)) }

/-- Rule `tt`: `trans (trans p q) r` rewrites to `trans p (trans q r)`. -/
@[simp] noncomputable def instTt {a b c d : A} (p : Path a b) (q : Path b c) (r : Path c d) :
    Instantiation :=
  { rule := Rule.tt
    , p := Path.trans (Path.trans p q) r
    , q := Path.trans p (Path.trans q r)
    , step := Step.trans_assoc (A := A) (p := p) (q := q) (r := r) }

/-- Rule `ttsv`: the image of `p` followed by the image of its inverse is collected into one image.
-/
@[simp] noncomputable def instTtsv (C : Context A B) {a₁ a₂ : A} {y : B}
    (p : Path a₁ a₂) (v : Path (C.fill a₁) y) : Instantiation :=
  { rule := Rule.ttsv
    , p := Path.trans
        (Context.map (A := A) (B := B) C p)
        (Path.trans
          (Context.map (A := A) (B := B) C (Path.symm p)) v)
    , q := Path.trans
        (Context.map (A := A) (B := B) C
          (Path.trans p (Path.symm p)))
        v
    , step := Step.context_tt_cancel_left (A := A) (B := B)
        (C := C) (p := p) (v := v) }

/-- Rule `tstu`: the same as `ttsv`, with a path before the two images instead of after them. -/
@[simp] noncomputable def instTstu (C : Context A B) {a₁ a₂ : A} {x : B}
    (p : Path a₁ a₂) (v : Path x (C.fill a₁)) : Instantiation :=
  { rule := Rule.tstu
    , p := Path.trans
        (Path.trans v (Context.map (A := A) (B := B) C p))
        (Context.map (A := A) (B := B) C (Path.symm p))
    , q := Path.trans v
        (Context.map (A := A) (B := B) C
          (Path.trans p (Path.symm p)))
    , step := Step.context_tt_cancel_right (A := A) (B := B)
        (C := C) (p := p) (v := v) }

/-- Rule 44 (mxc): μ_f(ε_∧(p,q)) ▷ ε_∧(μ_g(p), μ_h(q))
    Product map congruence: congrArg of (g, h) on prodMk equals prodMk of congrArgs -/
@[simp] noncomputable def instMxc {A B A' B' : Type u}
    {a₁ a₂ : A} {b₁ b₂ : B}
    (g : A → A') (h : B → B')
    (p : Path a₁ a₂) (q : Path b₁ b₂) : Instantiation :=
  { rule := Rule.mxc
    , p := Path.congrArg (fun x : Prod A B => (g x.fst, h x.snd))
        (Path.prodMk p q)
    , q := Path.prodMk (Path.congrArg g p) (Path.congrArg h q)
    , step := Step.prod_map_congrArg (A := A) (B := B) (A' := A') (B' := B')
        (g := g) (h := h) (p := p) (q := q) }

end

/-!
## Definitional Rules (40-42, 45-47)

The following rules are satisfied definitionally in Lean and don't need Step witnesses:

- Rule 40 (tf): `congrArg f (trans p q) = trans (congrArg f p) (congrArg f q)` - by `congrArg_trans`
- Rule 41 (cf): `congrArg g (congrArg f p) = congrArg (g ∘ f) p` - by `congrArg_comp`
- Rule 42 (ci): `congrArg id p = p` - by `congrArg_id`
- Rule 43 (hp): Homotopy naturality - proven as `homotopy_naturality_toEq` in HoTT.lean
- Rule 45 (mxp): `congrArg f (refl a) = refl (f a)` - by rfl
- Rule 46 (nxp): `app (refl f) a = refl (f a)` - by rfl
- Rule 47 (xxp): `lamCongr (fun x => refl (f x)) = refl f` - by rfl

These can be witnessed via `rfl`:
-/

example {A B : Type u} (f : A → B) {a b c : A} (p : Path a b) (q : Path b c) :
    Path.congrArg f (Path.trans p q) = Path.trans (Path.congrArg f p) (Path.congrArg f q) :=
  Path.congrArg_trans f p q

example {A B C : Type u} (f : B → C) (g : A → B) {a b : A} (p : Path a b) :
    Path.congrArg (fun x => f (g x)) p = Path.congrArg f (Path.congrArg g p) :=
  Path.congrArg_comp f g p

example {A : Type u} {a b : A} (p : Path a b) :
    Path.congrArg (fun x => x) p = p :=
  Path.congrArg_id p

example {A B : Type u} (f : A → B) (a : A) :
    Path.congrArg f (Path.refl a) = Path.refl (f a) := rfl

example {A B : Type u} (f : A → B) (a : A) :
    Path.app (Path.refl f) a = Path.refl (f a) := rfl

example {A B : Type u} (f : A → B) :
    Path.lamCongr (fun x => Path.refl (f x)) = Path.refl f := rfl

end Builder

/-! ## Local peak closure lemmas (bridge to confluence proofs) -/

/-- The two targets of a one-step peak are rewrite equivalent. -/
@[simp] noncomputable def peak_rweq_of_steps {A : Type u} {a b : A}
    {p q r : Path a b}
    (hq : Step (A := A) p q) (hr : Step (A := A) p r) :
    RwEq (A := A) q r :=
  rweq_trans (rweq_symm (rweq_of_step hq)) (rweq_of_step hr)

@[simp] theorem peak_toEq_of_steps {A : Type u} {a b : A}
    {p q r : Path a b}
    (hq : Step (A := A) p q) (hr : Step (A := A) p r) :
    q.toEq = r.toEq :=
  (step_toEq hq).symm.trans (step_toEq hr)

@[simp] theorem peak_normalize_eq_of_steps {A : Type u} {a b : A}
    {p q r : Path a b}
    (hq : Step (A := A) p q) (hr : Step (A := A) p r) :
    normalize q = normalize r :=
  normalize_of_rweq (peak_rweq_of_steps hq hr)

@[simp] theorem peak_normal_targets {A : Type u} {a b : A}
    {p q r : Path a b}
    (hq : Step (A := A) p q) (hr : Step (A := A) p r) :
    IsNormal (normalize q) ∧ IsNormal (normalize r) := by
  have hnorm : normalize r = normalize q :=
    (peak_normalize_eq_of_steps hq hr).symm
  refine ⟨normalize_isNormal q, ?_⟩
  simp

/-- The overlap of rules `tt` and `rrr`, closed through its peak. -/
noncomputable def critical_pair_tt_rrr_via_peak {A : Type u} {a b c : A}
    (p : Path a b) (q : Path b c) :
    RwEq
      (Builder.instTt (A := A) (p := p) (q := q) (r := Path.refl c)).q
      (Builder.instRrr (A := A) (p := Path.trans p q)).q :=
  peak_rweq_of_steps
    (hq := (Builder.instTt (A := A) (p := p) (q := q)
      (r := Path.refl c)).step)
    (hr := (Builder.instRrr (A := A) (p := Path.trans p q)).step)

/-- The overlap of rules `tt` and `lrr`, closed through its peak. -/
noncomputable def critical_pair_tt_lrr_via_peak {A : Type u} {a b c : A}
    (q : Path a b) (r : Path b c) :
    RwEq
      (Builder.instTt (A := A) (p := Path.refl a) (q := q) (r := r)).q
      (Builder.instLrr (A := A) (p := Path.trans q r)).q :=
  peak_rweq_of_steps
    (hq := (Builder.instTt (A := A) (p := Path.refl a)
      (q := q) (r := r)).step)
    (hr := (Builder.instLrr (A := A) (p := Path.trans q r)).step)

/-- The overlap of rules `tt` and `rrr`, closed by one step. -/
noncomputable def critical_pair_tt_rrr_rweq {A : Type u} {a b c : A}
    (p : Path a b) (q : Path b c) :
    RwEq
      (Builder.instTt (A := A) (p := p) (q := q) (r := Path.refl c)).q
      (Builder.instRrr (A := A) (p := Path.trans p q)).q := by
  change RwEq (Path.trans p (Path.trans q (Path.refl c))) (Path.trans p q)
  exact rweq_of_step
    (Step.trans_congr_right (p := p) (Step.trans_refl_right (p := q)))

/-- The overlap of rules `tt` and `lrr`, closed by one step. -/
noncomputable def critical_pair_tt_lrr_rweq {A : Type u} {a b c : A}
    (q : Path a b) (r : Path b c) :
    RwEq
      (Builder.instTt (A := A) (p := Path.refl a) (q := q) (r := r)).q
      (Builder.instLrr (A := A) (p := Path.trans q r)).q := by
  change RwEq (Path.trans (Path.refl a) (Path.trans q r)) (Path.trans q r)
  exact rweq_of_step (Step.trans_refl_left (p := Path.trans q r))

@[simp] theorem critical_pair_tt_rrr_toEq {A : Type u} {a b c : A}
    (p : Path a b) (q : Path b c) :
    (Builder.instTt (A := A) (p := p) (q := q) (r := Path.refl c)).q.toEq =
      (Builder.instRrr (A := A) (p := Path.trans p q)).q.toEq :=
  rweq_toEq (critical_pair_tt_rrr_via_peak (A := A) (p := p) (q := q))

@[simp] theorem critical_pair_tt_lrr_toEq {A : Type u} {a b c : A}
    (q : Path a b) (r : Path b c) :
    (Builder.instTt (A := A) (p := Path.refl a) (q := q) (r := r)).q.toEq =
      (Builder.instLrr (A := A) (p := Path.trans q r)).q.toEq :=
  rweq_toEq (critical_pair_tt_lrr_via_peak (A := A) (q := q) (r := r))

@[simp] theorem critical_pair_tt_rrr_normalize {A : Type u} {a b c : A}
    (p : Path a b) (q : Path b c) :
    normalize (Builder.instTt (A := A) (p := p) (q := q) (r := Path.refl c)).q =
      normalize (Builder.instRrr (A := A) (p := Path.trans p q)).q :=
  normalize_of_rweq (critical_pair_tt_rrr_via_peak (A := A) (p := p) (q := q))

@[simp] theorem critical_pair_tt_lrr_normalize {A : Type u} {a b c : A}
    (q : Path a b) (r : Path b c) :
    normalize (Builder.instTt (A := A) (p := Path.refl a) (q := q) (r := r)).q =
      normalize (Builder.instLrr (A := A) (p := Path.trans q r)).q :=
  normalize_of_rweq (critical_pair_tt_lrr_via_peak (A := A) (q := q) (r := r))

/-- Critical-pair join witness in the existential shape consumed by local confluence proofs. -/
theorem critical_pair_tt_rrr_join_exists {A : Type u} {a b c : A}
    (p : Path a b) (q : Path b c) :
    ∃ s,
      Rw (Builder.instTt (A := A) (p := p) (q := q) (r := Path.refl c)).q s ∧
      Rw (Builder.instRrr (A := A) (p := Path.trans p q)).q s := by
  refine ⟨Path.trans p q, ?_, ?_⟩
  · change Rw (Path.trans p (Path.trans q (Path.refl c))) (Path.trans p q)
    exact Rw.tail (Rw.refl _)
      (Step.trans_congr_right (p := p) (Step.trans_refl_right (p := q)))
  · exact Rw.refl _

/-- Companion existential join witness for the left-unit critical pair. -/
theorem critical_pair_tt_lrr_join_exists {A : Type u} {a b c : A}
    (q : Path a b) (r : Path b c) :
    ∃ s,
      Rw (Builder.instTt (A := A) (p := Path.refl a) (q := q) (r := r)).q s ∧
      Rw (Builder.instLrr (A := A) (p := Path.trans q r)).q s := by
  refine ⟨Path.trans q r, ?_, ?_⟩
  · change Rw (Path.trans (Path.refl a) (Path.trans q r)) (Path.trans q r)
    exact rw_of_step (Step.trans_refl_left (p := Path.trans q r))
  · exact Rw.refl _

/-- Critical pair `tt/rrr` with explicit join plus the shared `toEq` invariant. -/
theorem critical_pair_tt_rrr_join_toEq {A : Type u} {a b c : A}
    (p : Path a b) (q : Path b c) :
    ∃ s,
      Rw (Builder.instTt (A := A) (p := p) (q := q) (r := Path.refl c)).q s ∧
      Rw (Builder.instRrr (A := A) (p := Path.trans p q)).q s ∧
      (Builder.instTt (A := A) (p := p) (q := q) (r := Path.refl c)).q.toEq =
        (Builder.instRrr (A := A) (p := Path.trans p q)).q.toEq := by
  rcases critical_pair_tt_rrr_join_exists (A := A) (p := p) (q := q) with ⟨s, hs₁, hs₂⟩
  exact ⟨s, hs₁, hs₂, critical_pair_tt_rrr_toEq (A := A) (p := p) (q := q)⟩

/-- Critical pair `tt/lrr` with explicit join plus the shared `toEq` invariant. -/
theorem critical_pair_tt_lrr_join_toEq {A : Type u} {a b c : A}
    (q : Path a b) (r : Path b c) :
    ∃ s,
      Rw (Builder.instTt (A := A) (p := Path.refl a) (q := q) (r := r)).q s ∧
      Rw (Builder.instLrr (A := A) (p := Path.trans q r)).q s ∧
      (Builder.instTt (A := A) (p := Path.refl a) (q := q) (r := r)).q.toEq =
        (Builder.instLrr (A := A) (p := Path.trans q r)).q.toEq := by
  rcases critical_pair_tt_lrr_join_exists (A := A) (q := q) (r := r) with ⟨s, hs₁, hs₂⟩
  exact ⟨s, hs₁, hs₂, critical_pair_tt_lrr_toEq (A := A) (q := q) (r := r)⟩

@[simp] theorem critical_pair_tt_rrr_normal_targets {A : Type u} {a b c : A}
    (p : Path a b) (q : Path b c) :
    IsNormal (normalize (Builder.instTt (A := A) (p := p) (q := q) (r := Path.refl c)).q) ∧
      IsNormal (normalize (Builder.instRrr (A := A) (p := Path.trans p q)).q) := by
  exact ⟨normalize_isNormal _, normalize_isNormal _⟩

@[simp] theorem critical_pair_tt_lrr_normal_targets {A : Type u} {a b c : A}
    (q : Path a b) (r : Path b c) :
    IsNormal (normalize (Builder.instTt (A := A) (p := Path.refl a) (q := q) (r := r)).q) ∧
      IsNormal (normalize (Builder.instLrr (A := A) (p := Path.trans q r)).q) := by
  exact ⟨normalize_isNormal _, normalize_isNormal _⟩

-- The proof needs definitions unfolded while types are matched, which this setting allows.
set_option backward.isDefEq.respectTransparency false in
/-- The two reducts of the `tt/rrr` overlap are related by `RwEq`, have the same equality
proof, and have equal normalizations, which are normal.  The last part holds for
`normalize` of any path; it is not termination of rewriting. -/
theorem critical_pair_tt_rrr_sound_complete_normal {A : Type u} {a b c : A}
    (p : Path a b) (q : Path b c) :
    RwEqProp
      (Builder.instTt (A := A) (p := p) (q := q) (r := Path.refl c)).q
      (Builder.instRrr (A := A) (p := Path.trans p q)).q ∧
      (Builder.instTt (A := A) (p := p) (q := q) (r := Path.refl c)).q.toEq =
        (Builder.instRrr (A := A) (p := Path.trans p q)).q.toEq ∧
      normalize (Builder.instTt (A := A) (p := p) (q := q) (r := Path.refl c)).q =
        normalize (Builder.instRrr (A := A) (p := Path.trans p q)).q ∧
      IsNormal (normalize (Builder.instTt (A := A) (p := p) (q := q) (r := Path.refl c)).q) ∧
      IsNormal (normalize (Builder.instRrr (A := A) (p := Path.trans p q)).q) := by
  refine ⟨critical_pair_tt_rrr_via_peak (A := A) (p := p) (q := q), ?_, ?_, ?_, ?_⟩
  · exact critical_pair_tt_rrr_toEq (A := A) (p := p) (q := q)
  · exact critical_pair_tt_rrr_normalize (A := A) (p := p) (q := q)
  · exact normalize_isNormal _
  · exact normalize_isNormal _

-- The proof needs definitions unfolded while types are matched, which this setting allows.
set_option backward.isDefEq.respectTransparency false in
/-- The two reducts of the `tt/lrr` overlap are related by `RwEq`, have the same equality
proof, and have equal normalizations, which are normal.  The last part holds for
`normalize` of any path; it is not termination of rewriting. -/
theorem critical_pair_tt_lrr_sound_complete_normal {A : Type u} {a b c : A}
    (q : Path a b) (r : Path b c) :
    RwEqProp
      (Builder.instTt (A := A) (p := Path.refl a) (q := q) (r := r)).q
      (Builder.instLrr (A := A) (p := Path.trans q r)).q ∧
      (Builder.instTt (A := A) (p := Path.refl a) (q := q) (r := r)).q.toEq =
        (Builder.instLrr (A := A) (p := Path.trans q r)).q.toEq ∧
      normalize (Builder.instTt (A := A) (p := Path.refl a) (q := q) (r := r)).q =
        normalize (Builder.instLrr (A := A) (p := Path.trans q r)).q ∧
      IsNormal (normalize (Builder.instTt (A := A) (p := Path.refl a) (q := q) (r := r)).q) ∧
      IsNormal (normalize (Builder.instLrr (A := A) (p := Path.trans q r)).q) := by
  refine ⟨critical_pair_tt_lrr_via_peak (A := A) (q := q) (r := r), ?_, ?_, ?_, ?_⟩
  · exact critical_pair_tt_lrr_toEq (A := A) (q := q) (r := r)
  · exact critical_pair_tt_lrr_normalize (A := A) (q := q) (r := r)
  · exact normalize_isNormal _
  · exact normalize_isNormal _

/-- Bridge theorem in the shape used by `ConfluenceProof.local_confluence_tt_rrr`. -/
theorem confluence_bridge_tt_rrr_join_exists {A : Type u} {a b c : A}
    (p : Path a b) (q : Path b c) :
    ∃ s, Rw (Path.trans p (Path.trans q (Path.refl c))) s ∧ Rw (Path.trans p q) s := by
  simpa [Builder.instTt, Builder.instRrr] using
    (critical_pair_tt_rrr_join_exists (A := A) (p := p) (q := q))

/-- Bridge theorem in the shape used by `ConfluenceProof.local_confluence_tt_lrr`. -/
theorem confluence_bridge_tt_lrr_join_exists {A : Type u} {a b c : A}
    (q : Path a b) (r : Path b c) :
    ∃ s, Rw (Path.trans (Path.refl a) (Path.trans q r)) s ∧ Rw (Path.trans q r) s := by
  simpa [Builder.instTt, Builder.instLrr] using
    (critical_pair_tt_lrr_join_exists (A := A) (q := q) (r := r))

/-- Soundness bridge for the `tt/rrr` critical pair in direct path form. -/
@[simp] theorem confluence_bridge_tt_rrr_toEq {A : Type u} {a b c : A}
    (p : Path a b) (q : Path b c) :
    (Path.trans p (Path.trans q (Path.refl c))).toEq = (Path.trans p q).toEq := by
  simp

/-- Soundness bridge for the `tt/lrr` critical pair in direct path form. -/
@[simp] theorem confluence_bridge_tt_lrr_toEq {A : Type u} {a b c : A}
    (q : Path a b) (r : Path b c) :
    (Path.trans (Path.refl a) (Path.trans q r)).toEq = (Path.trans q r).toEq := by
  simp

/-! ## Joins, soundness and normalization for the confluence bridges -/

/-- Completeness extraction from the `tt/rrr` join witness. -/
noncomputable def critical_pair_tt_rrr_join_rweq {A : Type u} {a b c : A}
    (p : Path a b) (q : Path b c) :
    RwEq
      (Builder.instTt (A := A) (p := p) (q := q) (r := Path.refl c)).q
      (Builder.instRrr (A := A) (p := Path.trans p q)).q :=
  critical_pair_tt_rrr_via_peak (A := A) (p := p) (q := q)

/-- Completeness extraction from the `tt/lrr` join witness. -/
noncomputable def critical_pair_tt_lrr_join_rweq {A : Type u} {a b c : A}
    (q : Path a b) (r : Path b c) :
    RwEq
      (Builder.instTt (A := A) (p := Path.refl a) (q := q) (r := r)).q
      (Builder.instLrr (A := A) (p := Path.trans q r)).q :=
  critical_pair_tt_lrr_via_peak (A := A) (q := q) (r := r)

/-- Soundness recovered from the `tt/rrr` join witness. -/
@[simp] theorem critical_pair_tt_rrr_join_soundness {A : Type u} {a b c : A}
    (p : Path a b) (q : Path b c) :
    (Builder.instTt (A := A) (p := p) (q := q) (r := Path.refl c)).q.toEq =
      (Builder.instRrr (A := A) (p := Path.trans p q)).q.toEq :=
  rweq_toEq (critical_pair_tt_rrr_join_rweq (A := A) (p := p) (q := q))

/-- Soundness recovered from the `tt/lrr` join witness. -/
@[simp] theorem critical_pair_tt_lrr_join_soundness {A : Type u} {a b c : A}
    (q : Path a b) (r : Path b c) :
    (Builder.instTt (A := A) (p := Path.refl a) (q := q) (r := r)).q.toEq =
      (Builder.instLrr (A := A) (p := Path.trans q r)).q.toEq :=
  rweq_toEq (critical_pair_tt_lrr_join_rweq (A := A) (q := q) (r := r))

/-- The two reducts of the `tt/rrr` overlap have a common reduct.  That its normalization is
normal holds for any path and is not termination of rewriting. -/
theorem critical_pair_tt_rrr_join_normalize_isNormal {A : Type u} {a b c : A}
    (p : Path a b) (q : Path b c) :
    ∃ s,
      Rw (Builder.instTt (A := A) (p := p) (q := q) (r := Path.refl c)).q s ∧
      Rw (Builder.instRrr (A := A) (p := Path.trans p q)).q s ∧
      IsNormal (normalize s) := by
  rcases critical_pair_tt_rrr_join_exists (A := A) (p := p) (q := q) with ⟨s, hs₁, hs₂⟩
  exact ⟨s, hs₁, hs₂, normalize_isNormal s⟩

/-- The two reducts of the `tt/lrr` overlap have a common reduct.  That its normalization is
normal holds for any path and is not termination of rewriting. -/
theorem critical_pair_tt_lrr_join_normalize_isNormal {A : Type u} {a b c : A}
    (q : Path a b) (r : Path b c) :
    ∃ s,
      Rw (Builder.instTt (A := A) (p := Path.refl a) (q := q) (r := r)).q s ∧
      Rw (Builder.instLrr (A := A) (p := Path.trans q r)).q s ∧
      IsNormal (normalize s) := by
  rcases critical_pair_tt_lrr_join_exists (A := A) (q := q) (r := r) with ⟨s, hs₁, hs₂⟩
  exact ⟨s, hs₁, hs₂, normalize_isNormal s⟩

/-- Direct bridge package in the shape consumed by the main confluence development (`tt/rrr`). -/
noncomputable def confluence_bridge_tt_rrr_sound_complete {A : Type u} {a b c : A}
    (p : Path a b) (q : Path b c) :
    PProd
      (∃ s, Rw (Path.trans p (Path.trans q (Path.refl c))) s ∧ Rw (Path.trans p q) s)
      (PProd
        (RwEq (Path.trans p (Path.trans q (Path.refl c))) (Path.trans p q))
        ((Path.trans p (Path.trans q (Path.refl c))).toEq = (Path.trans p q).toEq)) := by
  refine ⟨confluence_bridge_tt_rrr_join_exists (A := A) (p := p) (q := q), ⟨?_, ?_⟩⟩
  · simpa [Builder.instTt, Builder.instRrr] using
      (critical_pair_tt_rrr_join_rweq (A := A) (p := p) (q := q))
  · exact confluence_bridge_tt_rrr_toEq (A := A) (p := p) (q := q)

/-- Direct bridge package in the shape consumed by the main confluence development (`tt/lrr`). -/
noncomputable def confluence_bridge_tt_lrr_sound_complete {A : Type u} {a b c : A}
    (q : Path a b) (r : Path b c) :
    PProd
      (∃ s, Rw (Path.trans (Path.refl a) (Path.trans q r)) s ∧ Rw (Path.trans q r) s)
      (PProd
        (RwEq (Path.trans (Path.refl a) (Path.trans q r)) (Path.trans q r))
        ((Path.trans (Path.refl a) (Path.trans q r)).toEq = (Path.trans q r).toEq)) := by
  refine ⟨confluence_bridge_tt_lrr_join_exists (A := A) (q := q) (r := r), ⟨?_, ?_⟩⟩
  · simpa [Builder.instTt, Builder.instLrr] using
      (critical_pair_tt_lrr_join_rweq (A := A) (q := q) (r := r))
  · exact confluence_bridge_tt_lrr_toEq (A := A) (q := q) (r := r)

/-- The two reducts have the same normalization, in direct path form (`tt/rrr`). -/
@[simp] theorem confluence_bridge_tt_rrr_normalize {A : Type u} {a b c : A}
    (p : Path a b) (q : Path b c) :
    normalize (Path.trans p (Path.trans q (Path.refl c))) = normalize (Path.trans p q) := by
  simp

/-- The two reducts have the same normalization, in direct path form (`tt/lrr`). -/
@[simp] theorem confluence_bridge_tt_lrr_normalize {A : Type u} {a b c : A}
    (q : Path a b) (r : Path b c) :
    normalize (Path.trans (Path.refl a) (Path.trans q r)) = normalize (Path.trans q r) := by
  simp

/-- Normality payload in direct path form (`tt/rrr`). -/
@[simp] theorem confluence_bridge_tt_rrr_normal_targets {A : Type u} {a b c : A}
    (p : Path a b) (q : Path b c) :
    IsNormal (normalize (Path.trans p (Path.trans q (Path.refl c)))) ∧
      IsNormal (normalize (Path.trans p q)) := by
  simp

/-- Normality payload in direct path form (`tt/lrr`). -/
@[simp] theorem confluence_bridge_tt_lrr_normal_targets {A : Type u} {a b c : A}
    (q : Path a b) (r : Path b c) :
    IsNormal (normalize (Path.trans (Path.refl a) (Path.trans q r))) ∧
      IsNormal (normalize (Path.trans q r)) := by
  simp

end LNDEQ
end Rewrite
end Path
end ComputationalPaths
