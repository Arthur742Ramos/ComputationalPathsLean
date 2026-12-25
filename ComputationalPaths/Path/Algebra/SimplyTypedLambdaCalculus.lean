/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic

/-!
# The simply typed lambda calculus

This module defines the simply typed lambda calculus with base, arrow, product and
unit types: de Bruijn terms, renaming, substitution, typing and reduction.

* `HasType.rename`, `HasType.subst`: typing is stable under renaming and substitution.
* `infer`, `infer_eq_some_iff`: type inference, which finds exactly the types given by the
  typing rules; so a term has at most one type (`HasType.unique`) and typing is decidable.
* `HasType.inferPath`, `HasType.uniquePath`: the same facts as paths, from the computed type
  to the given one and between two types of one term.
* `preservation`: a reduction step keeps the type.
* `red1_parred`: a reduction step is a parallel reduction.

Confluence, progress and normalization are not proved.
-/

namespace ComputationalPaths
namespace Path
namespace TypeTheorySyntaxDeep

open ComputationalPaths.Path

/-! ## Simple Types -/

/-- Simple types: base type, arrow, product, unit. -/
inductive Ty : Type where
  | base : Ty
  | arrow : Ty → Ty → Ty
  | prod : Ty → Ty → Ty
  | unit : Ty
  deriving DecidableEq, Repr

/-! ## Contexts -/

/-- Typing contexts, as lists of types. -/
abbrev Ctx := List Ty

/-! ## de Bruijn–indexed terms -/

/-- Terms with `n` free variables, in de Bruijn form. -/
inductive Tm : Nat → Type where
  | var   : Fin n → Tm n
  | app   : Tm n → Tm n → Tm n
  | lam   : Ty → Tm (n + 1) → Tm n
  | pair  : Tm n → Tm n → Tm n
  | fst   : Tm n → Tm n
  | snd   : Tm n → Tm n
  | unit  : Tm n
  deriving DecidableEq, Repr

/-! ## Renaming and Substitution -/

/-- Extend a renaming under a binder. -/
noncomputable def liftRen (f : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.cases ⟨0, Nat.zero_lt_succ m⟩ (fun i => (f i).succ)

/-- Rename the free variables of a term. -/
noncomputable def rename (f : Fin n → Fin m) : Tm n → Tm m
  | .var i     => .var (f i)
  | .app s t   => .app (rename f s) (rename f t)
  | .lam ty b  => .lam ty (rename (liftRen f) b)
  | .pair s t  => .pair (rename f s) (rename f t)
  | .fst t     => .fst (rename f t)
  | .snd t     => .snd (rename f t)
  | .unit      => .unit

/-- Weakening by a new innermost variable.  The new variable has index 0, as in `liftRen`
and `exts`, so every free variable moves up by one. -/
noncomputable def shift : Tm n → Tm (n + 1) := rename Fin.succ

/-- Extend a substitution under a binder. -/
noncomputable def exts (sigma : Fin n → Tm m) : Fin (n + 1) → Tm (m + 1) :=
  Fin.cases (.var ⟨0, Nat.zero_lt_succ m⟩) (fun i => shift (sigma i))

/-- Substitute terms for the free variables of a term. -/
noncomputable def substTm (sigma : Fin n → Tm m) : Tm n → Tm m
  | .var i     => sigma i
  | .app s t   => .app (substTm sigma s) (substTm sigma t)
  | .lam ty b  => .lam ty (substTm (exts sigma) b)
  | .pair s t  => .pair (substTm sigma s) (substTm sigma t)
  | .fst t     => .fst (substTm sigma t)
  | .snd t     => .snd (substTm sigma t)
  | .unit      => .unit

/-- Substitute one term for the last free variable. -/
noncomputable def subst1 (s : Tm n) : Tm (n + 1) → Tm n :=
  substTm (Fin.cases s .var)

/-! ## Typing -/

/-- The typing rules. -/
inductive HasType : (Gam : Ctx) → Tm Gam.length → Ty → Prop where
  | var   : (h : Gam.get i = A) → HasType Gam (.var i) A
  | app   : HasType Gam s (Ty.arrow A B) → HasType Gam t A →
            HasType Gam (.app s t) B
  | lam   : HasType (A :: Gam) b B → HasType Gam (.lam A b) (Ty.arrow A B)
  | pair  : HasType Gam s A → HasType Gam t B →
            HasType Gam (.pair s t) (Ty.prod A B)
  | fst   : HasType Gam p (Ty.prod A B) → HasType Gam (.fst p) A
  | snd   : HasType Gam p (Ty.prod A B) → HasType Gam (.snd p) B
  | unit  : HasType Gam .unit .unit

/-- Typing is stable under renamings that respect the types of the variables. -/
theorem HasType.rename {Gam : Ctx} {t : Tm Gam.length} {A : Ty} (h : HasType Gam t A) :
    ∀ {Del : Ctx} (rho : Fin Gam.length → Fin Del.length),
      (∀ i, Del.get (rho i) = Gam.get i) →
      HasType Del (TypeTheorySyntaxDeep.rename rho t) A := by
  induction h with
  | var h => exact fun rho hr => .var ((hr _).trans h)
  | app _ _ ih₁ ih₂ => exact fun rho hr => .app (ih₁ rho hr) (ih₂ rho hr)
  | @lam A Gam b B _ ih =>
    exact fun {Del} rho hr => .lam (ih (Del := A :: Del) (liftRen rho) (Fin.cases rfl hr))
  | pair _ _ ih₁ ih₂ => exact fun rho hr => .pair (ih₁ rho hr) (ih₂ rho hr)
  | fst _ ih => exact fun rho hr => .fst (ih rho hr)
  | snd _ ih => exact fun rho hr => .snd (ih rho hr)
  | unit => exact fun _ _ => .unit

/-- Weakening keeps the type. -/
theorem HasType.shift {Gam : Ctx} {t : Tm Gam.length} {A : Ty} (h : HasType Gam t A)
    (B : Ty) : HasType (B :: Gam) (TypeTheorySyntaxDeep.shift t) A :=
  h.rename (Del := B :: Gam) Fin.succ (fun _ => rfl)

/-- Typing is stable under substitutions by terms of the right types. -/
theorem HasType.subst {Gam : Ctx} {t : Tm Gam.length} {A : Ty} (h : HasType Gam t A) :
    ∀ {Del : Ctx} (sigma : Fin Gam.length → Tm Del.length),
      (∀ i, HasType Del (sigma i) (Gam.get i)) → HasType Del (substTm sigma t) A := by
  induction h with
  | var h => exact fun sigma hs => h ▸ hs _
  | app _ _ ih₁ ih₂ => exact fun sigma hs => .app (ih₁ sigma hs) (ih₂ sigma hs)
  | @lam A Gam b B _ ih =>
    exact fun {Del} sigma hs => .lam (ih (Del := A :: Del) (exts sigma)
      (Fin.cases (.var rfl) (fun i => (hs i).shift A)))
  | pair _ _ ih₁ ih₂ => exact fun sigma hs => .pair (ih₁ sigma hs) (ih₂ sigma hs)
  | fst _ ih => exact fun sigma hs => .fst (ih sigma hs)
  | snd _ ih => exact fun sigma hs => .snd (ih sigma hs)
  | unit => exact fun _ _ => .unit

/-- Substituting a term of type `A` for the innermost variable keeps the type. -/
theorem HasType.subst1 {Gam : Ctx} {A B : Ty} {b : Tm (Gam.length + 1)} {s : Tm Gam.length}
    (hb : HasType (A :: Gam) b B) (hs : HasType Gam s A) :
    HasType Gam (TypeTheorySyntaxDeep.subst1 s b) B :=
  hb.subst _ (Fin.cases hs (fun _ => .var rfl))

/-! ## Type inference -/

/-- The type of a term, if it has one, where `g` gives the types of the variables. -/
def inferWith : Tm n → (Fin n → Ty) → Option Ty
  | .var i, g => some (g i)
  | .app s t, g =>
    match inferWith s g, inferWith t g with
    | some (.arrow A B), some C => if A = C then some B else none
    | _, _ => none
  | .lam A b, g => (inferWith b (Fin.cases A g)).map (.arrow A)
  | .pair s t, g =>
    match inferWith s g, inferWith t g with
    | some A, some B => some (.prod A B)
    | _, _ => none
  | .fst p, g =>
    match inferWith p g with
    | some (.prod A _) => some A
    | _ => none
  | .snd p, g =>
    match inferWith p g with
    | some (.prod _ B) => some B
    | _ => none
  | .unit, _ => some .unit

/-- The type of a term in a context, if it has one. -/
def infer (Gam : Ctx) (t : Tm Gam.length) : Option Ty := inferWith t Gam.get

theorem get_cons (A : Ty) (Gam : Ctx) :
    (A :: Gam).get = (Fin.cases A Gam.get : Fin (Gam.length + 1) → Ty) :=
  funext (Fin.cases rfl fun _ => rfl)

/-- Inference finds the type of every typed term. -/
theorem HasType.infer_eq {Gam : Ctx} {t : Tm Gam.length} {A : Ty} (h : HasType Gam t A) :
    infer Gam t = some A := by
  induction h with
  | var h => exact _root_.congrArg some h
  | lam _ ih =>
    rw [infer, get_cons] at ih
    simp only [infer, inferWith]
    exact _root_.congrArg (Option.map _) ih
  | _ => simp_all [infer, inferWith]

/-- `HasType.of_infer` for a term whose number of variables is only propositionally the length of
the context, which is the form in which the induction goes through. -/
private theorem hasType_of_infer_aux {n : Nat} (t : Tm n) :
    ∀ (Gam : Ctx) (e : n = Gam.length) (A : Ty),
      infer Gam (e ▸ t) = some A → HasType Gam (e ▸ t) A := by
  induction t with
  | var i =>
    intro Gam e A h; subst e
    simp only [infer, inferWith, Option.some.injEq] at h
    exact .var h
  | unit =>
    intro Gam e A h; subst e
    simp only [infer, inferWith, Option.some.injEq] at h
    exact h ▸ .unit
  | lam B b ih =>
    intro Gam e A h; subst e
    simp only [infer, inferWith, Option.map_eq_some_iff] at h
    obtain ⟨C, hC, rfl⟩ := h
    exact .lam (ih (B :: Gam) rfl C (by rw [infer, get_cons]; exact hC))
  | app s t ihs iht =>
    intro Gam e A h; subst e
    simp only [infer, inferWith] at h
    split at h
    · rename_i hs ht
      split at h
      · rename_i hAC
        subst hAC; cases h
        exact .app (ihs Gam rfl _ hs) (iht Gam rfl _ ht)
      · cases h
    · cases h
  | pair s t ihs iht =>
    intro Gam e A h; subst e
    simp only [infer, inferWith] at h
    split at h
    · rename_i hs ht
      cases h
      exact .pair (ihs Gam rfl _ hs) (iht Gam rfl _ ht)
    · cases h
  | fst p ih =>
    intro Gam e A h; subst e
    simp only [infer, inferWith] at h
    split at h
    · rename_i hp
      cases h
      exact .fst (ih Gam rfl _ hp)
    · cases h
  | snd p ih =>
    intro Gam e A h; subst e
    simp only [infer, inferWith] at h
    split at h
    · rename_i hp
      cases h
      exact .snd (ih Gam rfl _ hp)
    · cases h

/-- An inferred type is a type of the term. -/
theorem HasType.of_infer {Gam : Ctx} {t : Tm Gam.length} {A : Ty}
    (h : infer Gam t = some A) : HasType Gam t A :=
  hasType_of_infer_aux t Gam rfl A h

/-- Type inference agrees with the typing rules. -/
theorem infer_eq_some_iff {Gam : Ctx} {t : Tm Gam.length} {A : Ty} :
    infer Gam t = some A ↔ HasType Gam t A :=
  ⟨.of_infer, fun h => h.infer_eq⟩

/-- Inference fails exactly on the terms without a type. -/
theorem infer_eq_none_iff {Gam : Ctx} {t : Tm Gam.length} :
    infer Gam t = none ↔ ∀ A, ¬ HasType Gam t A := by
  simp only [Option.eq_none_iff_forall_ne_some, ne_eq, infer_eq_some_iff]

/-- A term has at most one type. -/
theorem HasType.unique {Gam : Ctx} {t : Tm Gam.length} {A B : Ty}
    (hA : HasType Gam t A) (hB : HasType Gam t B) : A = B :=
  Option.some.inj (hA.infer_eq.symm.trans hB.infer_eq)

/-- Inference computes the type of a typed term, as a path. -/
noncomputable def HasType.inferPath {Gam : Ctx} {t : Tm Gam.length} {A : Ty}
    (h : HasType Gam t A) : Path (infer Gam t) (some A) :=
  Path.stepChain h.infer_eq

/-- The path between two types of the same term. -/
noncomputable def HasType.uniquePath {Gam : Ctx} {t : Tm Gam.length} {A B : Ty}
    (hA : HasType Gam t A) (hB : HasType Gam t B) : Path A B :=
  Path.stepChain (hA.unique hB)

/-- Typing is decidable. -/
instance HasType.decidable (Gam : Ctx) (t : Tm Gam.length) (A : Ty) :
    Decidable (HasType Gam t A) :=
  decidable_of_iff _ infer_eq_some_iff

/-- The type of the swap of a pair. -/
theorem infer_swap (A B : Ty) :
    infer [] (.lam (.prod A B) (.pair (.snd (.var 0)) (.fst (.var 0)))) =
      some (.arrow (.prod A B) (.prod B A)) := rfl

/-- Self-application `λ. x₀ x₀` has no type, whatever the type of its variable. -/
theorem infer_self_app (A : Ty) : infer [] (.lam A (.app (.var 0) (.var 0))) = none := by
  rw [infer_eq_none_iff]
  intro B h
  cases h with
  | lam h =>
    cases h with
    | app hs ht =>
      have h := _root_.congrArg sizeOf (hs.unique ht)
      simp only [Ty.arrow.sizeOf_spec] at h
      omega

/-! ## Reduction -/

/-- One step of reduction, at the head or inside a term. -/
inductive Red1 : Tm n → Tm n → Prop where
  | beta     : Red1 (.app (.lam ty b) s) (subst1 s b)
  | fstBeta  : Red1 (.fst (.pair s t)) s
  | sndBeta  : Red1 (.snd (.pair s t)) t
  | appL     : Red1 s s' → Red1 (.app s t) (.app s' t)
  | appR     : Red1 t t' → Red1 (.app s t) (.app s t')
  | lamBody  : Red1 b b' → Red1 (.lam ty b) (.lam ty b')
  | pairL    : Red1 s s' → Red1 (.pair s t) (.pair s' t)
  | pairR    : Red1 t t' → Red1 (.pair s t) (.pair s t')
  | fstCong  : Red1 t t' → Red1 (.fst t) (.fst t')
  | sndCong  : Red1 t t' → Red1 (.snd t) (.snd t')

/-- A free variable isn't captured under a binder: `(λ. λ. x₁) x₀` reduces to `λ. x₁`,
where `x₁` is the free variable `x₀` seen from under the binder. -/
theorem beta_no_capture (A B : Ty) :
    Red1 (n := 1) (.app (.lam A (.lam B (.var 1))) (.var 0)) (.lam B (.var 1)) :=
  Red1.beta (ty := A) (b := .lam B (.var 1)) (s := .var 0)

/-- Type preservation: a reduction step keeps the type. -/
theorem preservation : ∀ {Gam : Ctx} {s t : Tm Gam.length} {A : Ty},
    Red1 s t → HasType Gam s A → HasType Gam t A
  | _, _, _, _, .beta, .app (.lam hb) hs => hb.subst1 hs
  | _, _, _, _, .fstBeta, .fst (.pair hs _) => hs
  | _, _, _, _, .sndBeta, .snd (.pair _ ht) => ht
  | _, _, _, _, .appL r, .app hs ht => .app (preservation r hs) ht
  | _, _, _, _, .appR r, .app hs ht => .app hs (preservation r ht)
  | Gam, _, _, _, .lamBody (ty := ty) r, .lam hb =>
      .lam (preservation (Gam := ty :: Gam) r hb)
  | _, _, _, _, .pairL r, .pair hs ht => .pair (preservation r hs) ht
  | _, _, _, _, .pairR r, .pair hs ht => .pair hs (preservation r ht)
  | _, _, _, _, .fstCong r, .fst h => .fst (preservation r h)
  | _, _, _, _, .sndCong r, .snd h => .snd (preservation r h)

/-- A reduction step keeps the inferred type.  The converse fails: a term without a type can reduce
to one with a type, see `infer_not_reflected`. -/
theorem infer_of_red1 {Gam : Ctx} {s t : Tm Gam.length} {A : Ty} (r : Red1 s t)
    (h : infer Gam s = some A) : infer Gam t = some A :=
  (preservation r (.of_infer h)).infer_eq

/-- `fst (unit, unit unit)` has no type, and it reduces to `unit`. -/
theorem infer_not_reflected : ∃ s t : Tm ([] : Ctx).length,
    Red1 s t ∧ infer [] s = none ∧ infer [] t = some .unit :=
  ⟨.fst (.pair .unit (.app .unit .unit)), .unit, .fstBeta, rfl, rfl⟩

/-- Parallel reduction. -/
inductive ParRed : Tm n → Tm n → Prop where
  | var    : ParRed (.var i) (.var i)
  | app    : ParRed s s' → ParRed t t' → ParRed (.app s t) (.app s' t')
  | lam    : ParRed b b' → ParRed (.lam ty b) (.lam ty b')
  | beta   : ParRed b b' → ParRed s s' →
             ParRed (.app (.lam ty b) s) (subst1 s' b')
  | pair   : ParRed s s' → ParRed t t' → ParRed (.pair s t) (.pair s' t')
  | fst    : ParRed t t' → ParRed (.fst t) (.fst t')
  | snd    : ParRed t t' → ParRed (.snd t) (.snd t')
  | fstBeta : ParRed s s' → ParRed t t' → ParRed (.fst (.pair s t)) s'
  | sndBeta : ParRed s s' → ParRed t t' → ParRed (.snd (.pair s t)) t'
  | unit   : ParRed .unit .unit

/-- Normal form predicate. -/
noncomputable def IsNormal (t : Tm n) : Prop := ∀ t', ¬ Red1 t t'

/-- Parallel reduction is reflexive. -/
theorem parred_refl : (t : Tm n) → ParRed t t
  | .var _     => .var
  | .app s t   => .app (parred_refl s) (parred_refl t)
  | .lam _ b   => .lam (parred_refl b)
  | .pair s t  => .pair (parred_refl s) (parred_refl t)
  | .fst t     => .fst (parred_refl t)
  | .snd t     => .snd (parred_refl t)
  | .unit      => .unit

/-- One-step reduction implies parallel reduction. -/
theorem red1_parred (h : Red1 s t) : ParRed s t := by
  induction h with
  | beta => exact ParRed.beta (parred_refl _) (parred_refl _)
  | fstBeta => exact ParRed.fstBeta (parred_refl _) (parred_refl _)
  | sndBeta => exact ParRed.sndBeta (parred_refl _) (parred_refl _)
  | appL _ ih => exact ParRed.app ih (parred_refl _)
  | appR _ ih => exact ParRed.app (parred_refl _) ih
  | lamBody _ ih => exact ParRed.lam ih
  | pairL _ ih => exact ParRed.pair ih (parred_refl _)
  | pairR _ ih => exact ParRed.pair (parred_refl _) ih
  | fstCong _ ih => exact ParRed.fst ih
  | sndCong _ ih => exact ParRed.snd ih

/-- Variables are normal. -/
theorem var_normal (i : Fin n) : IsNormal (Tm.var i) := by
  intro t' h; cases h

/-- Unit is normal. -/
theorem unit_normal : IsNormal (Tm.unit : Tm n) := by
  intro t' h; cases h

end TypeTheorySyntaxDeep
end Path
end ComputationalPaths
