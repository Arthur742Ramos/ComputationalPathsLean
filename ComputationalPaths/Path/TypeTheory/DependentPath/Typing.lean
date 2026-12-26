/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.ValueRuleTerms

/-!
# Dependent types over a presented groupoid: typing

There are three judgements: `Γ` is a context, `A` is a type in `Γ`, and `a` is a
term of type `A` in `Γ`.  None of them is an equality.  `Derivable R` is generated
by the usual rules for dependent pairs and identity types, except that every
computation rule gives a term of identity type.

Path induction is the rule `Derivable.J`.  The motive `C` is a type of the
calculus that may depend on the end `y` and on the path `q` to it.

`Derivable.ren` and `Derivable.subst` prove that typing is stable under
renaming and substitution.
-/

namespace ComputationalPaths.DependentPath

open TypedPath

universe u

variable {G : Graph.{u}} {S : Families.{u} G}

/-- Contexts, most recent variable first.  Each type lives in the rest of the
list. -/
abbrev Ctx (S : Families.{u} G) := List (Ty S)

/-- `Lookup Γ i A`: the variable `i` has type `A` in `Γ`. -/
inductive Lookup : Ctx S → Nat → Ty S → Prop where
  | zero {Γ : Ctx S} {A : Ty S} : Lookup (A :: Γ) 0 A.wk
  | succ {Γ : Ctx S} {A B : Ty S} {i : Nat} : Lookup Γ i A → Lookup (B :: Γ) (i + 1) A.wk

/-- The context of a motive for path induction from `a`: an end `y` and a path
from `a` to `y`. -/
abbrev pathCtx (Γ : Ctx S) (A : Ty S) (a : Tm S) : Ctx S := .id A.wk a.wk (.var 0) :: A :: Γ

/-- The three judgements. -/
inductive Judgement (S : Families.{u} G) where
  /-- `Γ` is a context. -/
  | ctx (Γ : Ctx S)
  /-- `A` is a type in `Γ`. -/
  | ty (Γ : Ctx S) (A : Ty S)
  /-- `a` is a term of type `A` in `Γ`. -/
  | tm (Γ : Ctx S) (a : Tm S) (A : Ty S)

open Judgement

/-- The derivable judgements over the base type presented by `G` and `R`. -/
inductive Derivable (R : Relations G) : Judgement S → Prop where
  -- contexts
  | nil : Derivable R (ctx [])
  | cons {Γ : Ctx S} {A : Ty S} : Derivable R (ctx Γ) → Derivable R (ty Γ A) →
      Derivable R (ctx (A :: Γ))
  -- types
  | base {Γ : Ctx S} : Derivable R (ctx Γ) → Derivable R (ty Γ .base)
  | fam {Γ : Ctx S} {a : Tm S} (F : S.Sym) : Derivable R (tm Γ a .base) →
      Derivable R (ty Γ (.fam F a))
  | sig {Γ : Ctx S} {A B : Ty S} : Derivable R (ty Γ A) → Derivable R (ty (A :: Γ) B) →
      Derivable R (ty Γ (.sig A B))
  | id {Γ : Ctx S} {A : Ty S} {a b : Tm S} : Derivable R (ty Γ A) → Derivable R (tm Γ a A) →
      Derivable R (tm Γ b A) → Derivable R (ty Γ (.id A a b))
  -- variables and constants
  | var {Γ : Ctx S} {i : Nat} {A : Ty S} : Derivable R (ctx Γ) → Lookup Γ i A →
      Derivable R (tm Γ (.var i) A)
  | vertex {Γ : Ctx S} (v : G.Vertex) : Derivable R (ctx Γ) →
      Derivable R (tm Γ (.vertex v) .base)
  | point {Γ : Ctx S} {F : S.Sym} {v : G.Vertex} (x : S.Pt F v) : Derivable R (ctx Γ) →
      Derivable R (tm Γ (.point x) (.fam F (.vertex v)))
  | edge {Γ : Ctx S} {v w : G.Vertex} (e : G.Edge v w) : Derivable R (ctx Γ) →
      Derivable R (tm Γ (.edge e) (.id .base (.vertex v) (.vertex w)))
  | rel {Γ : Ctx S} {v w : G.Vertex} {p q : BasePath G v w} : Derivable R (ctx Γ) → R v w p q →
      Derivable R (tm Γ (.rel p q)
        (.id (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S q)))
  | over {Γ : Ctx S} {F : S.Sym} {v w : G.Vertex} {e : G.Edge v w} {x : S.Pt F v}
      {y : S.Pt F w} : Derivable R (ctx Γ) → S.Over e x y →
      Derivable R (tm Γ (.over e x y)
        (.id (.fam F (.vertex w))
          (Tm.transport (.fam F (.var 0)) (.vertex v) (.vertex w) (.edge e) (.point x))
          (.point y)))
  -- dependent pairs
  | pair {Γ : Ctx S} {A B : Ty S} {a b : Tm S} : Derivable R (ty Γ A) →
      Derivable R (ty (A :: Γ) B) → Derivable R (tm Γ a A) →
      Derivable R (tm Γ b (B.subst (inst a))) → Derivable R (tm Γ (.pair B a b) (.sig A B))
  | fst {Γ : Ctx S} {A B : Ty S} {s : Tm S} : Derivable R (ty Γ A) →
      Derivable R (ty (A :: Γ) B) → Derivable R (tm Γ s (.sig A B)) →
      Derivable R (tm Γ (.fst s) A)
  | snd {Γ : Ctx S} {A B : Ty S} {s : Tm S} : Derivable R (ty Γ A) →
      Derivable R (ty (A :: Γ) B) → Derivable R (tm Γ s (.sig A B)) →
      Derivable R (tm Γ (.snd s) (B.subst (inst (.fst s))))
  -- identity types
  | refl {Γ : Ctx S} {A : Ty S} {a : Tm S} : Derivable R (ty Γ A) → Derivable R (tm Γ a A) →
      Derivable R (tm Γ (.refl a) (.id A a a))
  /-- **Path induction.** -/
  | J {Γ : Ctx S} {A C : Ty S} {a b d p : Tm S} : Derivable R (ty Γ A) →
      Derivable R (tm Γ a A) → Derivable R (tm Γ b A) → Derivable R (tm Γ p (.id A a b)) →
      Derivable R (ty (pathCtx Γ A a) C) → Derivable R (tm Γ d (C.subst (inst₂ a (.refl a)))) →
      Derivable R (tm Γ (.J C a d b p) (C.subst (inst₂ b p)))
  -- computation steps
  | fstBeta {Γ : Ctx S} {A B : Ty S} {a b : Tm S} : Derivable R (ty Γ A) →
      Derivable R (ty (A :: Γ) B) → Derivable R (tm Γ a A) →
      Derivable R (tm Γ b (B.subst (inst a))) →
      Derivable R (tm Γ (.fstBeta B a b) (.id A (.fst (.pair B a b)) a))
  | sndBeta {Γ : Ctx S} {A B : Ty S} {a b : Tm S} : Derivable R (ty Γ A) →
      Derivable R (ty (A :: Γ) B) → Derivable R (tm Γ a A) →
      Derivable R (tm Γ b (B.subst (inst a))) →
      Derivable R (tm Γ (.sndBeta B a b)
        (.id (B.subst (inst a))
          (Tm.transport B (.fst (.pair B a b)) a (.fstBeta B a b) (.snd (.pair B a b))) b))
  | pairEta {Γ : Ctx S} {A B : Ty S} {s : Tm S} : Derivable R (ty Γ A) →
      Derivable R (ty (A :: Γ) B) → Derivable R (tm Γ s (.sig A B)) →
      Derivable R (tm Γ (.pairEta A B s) (.id (.sig A B) (.pair B (.fst s) (.snd s)) s))
  | jBeta {Γ : Ctx S} {A C : Ty S} {a d : Tm S} : Derivable R (ty Γ A) →
      Derivable R (tm Γ a A) → Derivable R (ty (pathCtx Γ A a) C) →
      Derivable R (tm Γ d (C.subst (inst₂ a (.refl a)))) →
      Derivable R (tm Γ (.jBeta C a d)
        (.id (C.subst (inst₂ a (.refl a))) (.J C a d a (.refl a)) d))
  /-- **The simple value rule for extensionality**, for calculi that have it.  Extensionality of the
  trivial family of paths is the trivial path. -/
  | fnExtRefl {Γ : Ctx S} {A B : Ty S} {f : Tm S} : S.Functions → S.ExtRefl →
      Derivable R (ty Γ A) → Derivable R (ty (A :: Γ) B) → Derivable R (tm Γ f (.pi A B)) →
      Derivable R (tm Γ (.fnExt A B f f (Tm.reflFam A B f)) (.id (.pi A B) f f)) →
      Derivable R (tm Γ (.refl f) (.id (.pi A B) f f)) →
      Derivable R (tm Γ (.fnExtRefl A B f)
        (.id (.id (.pi A B) f f) (.fnExt A B f f (Tm.reflFam A B f)) (.refl f)))
  /-- **The triangle rule for pairs**, for calculi that have it.  The pair of the two
  components of `s` computes in the same way by the eta step and by the beta steps.  The rule is
  stated for a term `h` of any type that depends on the two components, but by default it
  applies only if `h` is their pair (`Families.Observes`). -/
  | triangle {Γ : Ctx S} {A B X : Ty S} {h s : Tm S} : S.Triangle → S.Observes A B X h →
      Derivable R (ty Γ A) → Derivable R (ty (A :: Γ) B) → Derivable R (tm Γ s (.sig A B)) →
      Derivable R (ty Γ X) →
      Derivable R (tm (B :: A :: Γ) h X.wk.wk) →
      Derivable R (tm Γ (Tm.obsEta A X B h s) (.id X
        (Tm.at₂ h (.fst (Tm.eta B s)) (.snd (Tm.eta B s))) (Tm.at₂ h (.fst s) (.snd s)))) →
      Derivable R (tm Γ (Tm.obsBeta X B h s) (.id X
        (Tm.at₂ h (.fst (Tm.eta B s)) (.snd (Tm.eta B s))) (Tm.at₂ h (.fst s) (.snd s)))) →
      Derivable R (tm Γ (.triangle A X B h s)
        (.id (.id X (Tm.at₂ h (.fst (Tm.eta B s)) (.snd (Tm.eta B s)))
          (Tm.at₂ h (.fst s) (.snd s))) (Tm.obsEta A X B h s) (Tm.obsBeta X B h s)))
  -- dependent functions, for calculi that have them
  | pi {Γ : Ctx S} {A B : Ty S} : S.Functions → Derivable R (ty Γ A) →
      Derivable R (ty (A :: Γ) B) → Derivable R (ty Γ (.pi A B))
  | lam {Γ : Ctx S} {A B : Ty S} {b : Tm S} : S.Functions → Derivable R (ty Γ A) →
      Derivable R (ty (A :: Γ) B) → Derivable R (tm (A :: Γ) b B) →
      Derivable R (tm Γ (.lam A B b) (.pi A B))
  | app {Γ : Ctx S} {A B : Ty S} {f a : Tm S} : S.Functions → Derivable R (ty Γ A) →
      Derivable R (ty (A :: Γ) B) → Derivable R (tm Γ f (.pi A B)) → Derivable R (tm Γ a A) →
      Derivable R (tm Γ (.app f a) (B.subst (inst a)))
  | lamBeta {Γ : Ctx S} {A B : Ty S} {b a : Tm S} : S.Functions → Derivable R (ty Γ A) →
      Derivable R (ty (A :: Γ) B) → Derivable R (tm (A :: Γ) b B) → Derivable R (tm Γ a A) →
      Derivable R (tm Γ (.lamBeta b a)
        (.id (B.subst (inst a)) (.app (.lam A B b) a) (b.subst (inst a))))
  /-- **Function extensionality.** -/
  | fnExt {Γ : Ctx S} {A B : Ty S} {f f' h : Tm S} : S.Functions → Derivable R (ty Γ A) →
      Derivable R (ty (A :: Γ) B) → Derivable R (tm Γ f (.pi A B)) →
      Derivable R (tm Γ f' (.pi A B)) →
      Derivable R (tm Γ h (.pi A (.id B (.app f.wk (.var 0)) (.app f'.wk (.var 0))))) →
      Derivable R (tm Γ (.fnExt A B f f' h) (.id (.pi A B) f f'))
  /-- **The value rule for extensionality**, for calculi that have it.  The path that `h`
  gives between `f` and `f'` has the value `h a` at `a`. -/
  | fnExtBeta {Γ : Ctx S} {A B : Ty S} {f f' h a : Tm S} : S.Functions → S.ExtBeta →
      Derivable R (ty Γ A) → Derivable R (ty (A :: Γ) B) → Derivable R (tm Γ f (.pi A B)) →
      Derivable R (tm Γ f' (.pi A B)) →
      Derivable R (tm Γ h (.pi A (.id B (.app f.wk (.var 0)) (.app f'.wk (.var 0))))) →
      Derivable R (tm Γ a A) →
      Derivable R (tm Γ (Tm.valueAt B f f' (.fnExt A B f f' h) a)
        (.id (B.subst (inst a)) (.app f a) (.app f' a))) →
      Derivable R (tm Γ (.app h a) (.id (B.subst (inst a)) (.app f a) (.app f' a))) →
      Derivable R (tm Γ (.fnExtBeta A B f f' h a)
        (.id (.id (B.subst (inst a)) (.app f a) (.app f' a))
          (Tm.valueAt B f f' (.fnExt A B f f' h) a) (.app h a)))
  /-- **Extensionality and the values of a path**, for calculi that have this rule and the value
  rule.  The path that extensionality gives for the values of `p` is connected to `p`. -/
  | fnExtEta {Γ : Ctx S} {A B : Ty S} {f f' p : Tm S} : S.Functions → S.ExtBeta → S.ExtEta →
      Derivable R (ty Γ A) → Derivable R (ty (A :: Γ) B) → Derivable R (tm Γ f (.pi A B)) →
      Derivable R (tm Γ f' (.pi A B)) → Derivable R (tm Γ p (.id (.pi A B) f f')) →
      Derivable R (tm (A :: Γ) (Tm.valueVar B f f' p)
        (.id B (.app f.wk (.var 0)) (.app f'.wk (.var 0)))) →
      Derivable R (tm Γ (.fnExtEta A B f f' p)
        (.id (.id (.pi A B) f f') (.fnExt A B f f' (Tm.values A B f f' p)) p))
  /-- **The triangle rule for extensionality**, for calculi that have it.  The value at `a` of the
  step `fnExtEta` is the step `fnExtBeta` for the values of `p`, followed by the computation of
  these values at `a`. -/
  | fnExtTriangle {Γ : Ctx S} {A B : Ty S} {f f' p a : Tm S} : S.Functions → S.ExtBeta →
      S.ExtEta → S.ExtTriangle →
      Derivable R (ty Γ A) → Derivable R (ty (A :: Γ) B) → Derivable R (tm Γ f (.pi A B)) →
      Derivable R (tm Γ f' (.pi A B)) → Derivable R (tm Γ p (.id (.pi A B) f f')) →
      Derivable R (tm Γ a A) →
      Derivable R (tm Γ (Tm.extEta A B f f' p a)
        (.id (.id (B.subst (inst a)) (.app f a) (.app f' a))
          (Tm.valueAt B f f' (.fnExt A B f f' (Tm.values A B f f' p)) a)
          (Tm.valueAt B f f' p a))) →
      Derivable R (tm Γ (Tm.extEtaBeta A B f f' p a)
        (.id (.id (B.subst (inst a)) (.app f a) (.app f' a))
          (Tm.valueAt B f f' (.fnExt A B f f' (Tm.values A B f f' p)) a)
          (Tm.valueAt B f f' p a))) →
      Derivable R (tm Γ (.fnExtTriangle A B f f' p a)
        (.id (.id (.id (B.subst (inst a)) (.app f a) (.app f' a))
          (Tm.valueAt B f f' (.fnExt A B f f' (Tm.values A B f f' p)) a)
          (Tm.valueAt B f f' p a)) (Tm.extEta A B f f' p a) (Tm.extEtaBeta A B f f' p a)))
  /-- **The law for the two value rules**, for calculi that have it.  For the family of the trivial
  paths, the step `fnExtBeta` is the path that the simple value rule `fnExtRefl` gives. -/
  | fnExtReflTriangle {Γ : Ctx S} {A B : Ty S} {f a : Tm S} : S.Functions → S.ExtBeta →
      S.ExtRefl → S.ExtReflTriangle →
      Derivable R (ty Γ A) → Derivable R (ty (A :: Γ) B) → Derivable R (tm Γ f (.pi A B)) →
      Derivable R (tm Γ a A) →
      Derivable R (tm Γ (.fnExtBeta A B f f (Tm.reflFam A B f) a)
        (Ty.valueRule A B f f (Tm.reflFam A B f) a)) →
      Derivable R (tm Γ (Tm.valueRuleRefl A B f a) (Ty.valueRule A B f f (Tm.reflFam A B f) a)) →
      Derivable R (tm Γ (.fnExtReflTriangle A B f a)
        (.id (Ty.valueRule A B f f (Tm.reflFam A B f) a)
          (.fnExtBeta A B f f (Tm.reflFam A B f) a) (Tm.valueRuleRefl A B f a)))
  -- a universe of sets, for calculi that have it
  | univ {Γ : Ctx S} : S.Universe → Derivable R (ctx Γ) → Derivable R (ty Γ .univ)
  | el {Γ : Ctx S} {a : Tm S} : S.Universe → Derivable R (tm Γ a .univ) →
      Derivable R (ty Γ (.el a))
  | code {Γ : Ctx S} {A : Ty S} : S.Universe → A.HasCode → Derivable R (ty Γ A) →
      Derivable R (tm Γ (.code A) .univ)
  | pack {Γ : Ctx S} {A : Ty S} {a : Tm S} : S.Universe → A.HasCode → Derivable R (ty Γ A) →
      Derivable R (tm Γ a A) → Derivable R (tm Γ (.pack A a) (.el (.code A)))
  | unpack {Γ : Ctx S} {A : Ty S} {x : Tm S} : S.Universe → A.HasCode → Derivable R (ty Γ A) →
      Derivable R (tm Γ x (.el (.code A))) → Derivable R (tm Γ (.unpack A x) A)
  | unpackPack {Γ : Ctx S} {A : Ty S} {a : Tm S} : S.Universe → A.HasCode → Derivable R (ty Γ A) →
      Derivable R (tm Γ a A) →
      Derivable R (tm Γ (.unpackPack A a) (.id A (.unpack A (.pack A a)) a))
  | packUnpack {Γ : Ctx S} {A : Ty S} {x : Tm S} : S.Universe → A.HasCode → Derivable R (ty Γ A) →
      Derivable R (tm Γ x (.el (.code A))) →
      Derivable R (tm Γ (.packUnpack A x) (.id (.el (.code A)) (.pack A (.unpack A x)) x))
  /-- **The triangle rule for the universe**, for calculi that have it.  The step `packUnpack` of
  `x`, below `unpack`, is the step `unpackPack` of `unpack A x`. -/
  | codeTriangle {Γ : Ctx S} {A : Ty S} {x : Tm S} : S.Universe → S.CodeTriangle → A.HasCode →
      Derivable R (ty Γ A) → Derivable R (tm Γ x (.el (.code A))) →
      Derivable R (tm Γ (Tm.unpackEta A x)
        (.id A (.unpack A (.pack A (.unpack A x))) (.unpack A x))) →
      Derivable R (tm Γ (.unpackPack A (.unpack A x))
        (.id A (.unpack A (.pack A (.unpack A x))) (.unpack A x))) →
      Derivable R (tm Γ (.codeTriangle A x)
        (.id (.id A (.unpack A (.pack A (.unpack A x))) (.unpack A x)) (Tm.unpackEta A x)
          (.unpackPack A (.unpack A x))))
  /-- **Univalence**, for calculi that have functions too: a function with an inverse gives a
  path in the universe. -/
  | ua {Γ : Ctx S} {a b f g h h' : Tm S} : S.Universe → S.Functions → Derivable R (tm Γ a .univ) →
      Derivable R (tm Γ b .univ) → Derivable R (tm Γ f (.maps a b)) →
      Derivable R (tm Γ g (.maps b a)) → Derivable R (tm Γ h (.retract a f g)) →
      Derivable R (tm Γ h' (.retract b g f)) →
      Derivable R (tm Γ (.ua a b f g h h') (.id .univ a b))
  | uaBeta {Γ : Ctx S} {a b f g h h' x : Tm S} : S.Universe → S.Functions →
      Derivable R (tm Γ a .univ) → Derivable R (tm Γ b .univ) → Derivable R (tm Γ f (.maps a b)) →
      Derivable R (tm Γ g (.maps b a)) → Derivable R (tm Γ h (.retract a f g)) →
      Derivable R (tm Γ h' (.retract b g f)) → Derivable R (tm Γ x (.el a)) →
      Derivable R (tm Γ (.uaBeta a b f g h h' x)
        (.id (.el b) (Tm.transport (.el (.var 0)) a b (.ua a b f g h h') x) (.app f x)))
  /-- **Types with a code are sets**, for calculi that have this rule: two paths `p` and `q`
  between the same points are connected. -/
  | isSet {Γ : Ctx S} {A : Ty S} {a b p q : Tm S} : S.Sets → A.HasCode → Derivable R (ty Γ A) →
      Derivable R (tm Γ p (.id A a b)) → Derivable R (tm Γ q (.id A a b)) →
      Derivable R (tm Γ (.isSet p q) (.id (.id A a b) p q))
  -- natural numbers, for calculi that have them
  | nat {Γ : Ctx S} : S.Numbers → Derivable R (ctx Γ) → Derivable R (ty Γ .nat)
  | zero {Γ : Ctx S} : S.Numbers → Derivable R (ctx Γ) → Derivable R (tm Γ .zero .nat)
  | succ {Γ : Ctx S} {n : Tm S} : S.Numbers → Derivable R (tm Γ n .nat) →
      Derivable R (tm Γ (.succ n) .nat)
  /-- **Recursion on numbers.** -/
  | natRec {Γ : Ctx S} {C : Ty S} {z s n : Tm S} : S.Numbers → Derivable R (ty (.nat :: Γ) C) →
      Derivable R (tm Γ z (C.subst (inst .zero))) → Derivable R (tm (C :: .nat :: Γ) s C.atSucc) →
      Derivable R (tm Γ n .nat) → Derivable R (tm Γ (.natRec C z s n) (C.subst (inst n)))
  | zeroBeta {Γ : Ctx S} {C : Ty S} {z s : Tm S} : S.Numbers → Derivable R (ty (.nat :: Γ) C) →
      Derivable R (tm Γ z (C.subst (inst .zero))) → Derivable R (tm (C :: .nat :: Γ) s C.atSucc) →
      Derivable R (tm Γ (.zeroBeta C z s) (.id (C.subst (inst .zero)) (.natRec C z s .zero) z))
  | succBeta {Γ : Ctx S} {C : Ty S} {z s n : Tm S} : S.Numbers → Derivable R (ty (.nat :: Γ) C) →
      Derivable R (tm Γ z (C.subst (inst .zero))) → Derivable R (tm (C :: .nat :: Γ) s C.atSucc) →
      Derivable R (tm Γ n .nat) → Derivable R (tm Γ (.succBeta C z s n)
        (.id (C.subst (inst (.succ n))) (.natRec C z s (.succ n))
          (s.subst (inst₂ n (.natRec C z s n)))))
  -- elimination of pairs, for calculi that have it
  /-- **Elimination of pairs.** -/
  | split {Γ : Ctx S} {A B C : Ty S} {c s : Tm S} : S.Split → Derivable R (ty Γ A) →
      Derivable R (ty (A :: Γ) B) → Derivable R (ty (.sig A B :: Γ) C) →
      Derivable R (tm (B :: A :: Γ) c (C.atPair B)) → Derivable R (tm Γ s (.sig A B)) →
      Derivable R (tm Γ (.split A B C c s) (C.subst (inst s)))
  | splitBeta {Γ : Ctx S} {A B C : Ty S} {c a b : Tm S} : S.Split → Derivable R (ty Γ A) →
      Derivable R (ty (A :: Γ) B) → Derivable R (ty (.sig A B :: Γ) C) →
      Derivable R (tm (B :: A :: Γ) c (C.atPair B)) → Derivable R (tm Γ a A) →
      Derivable R (tm Γ b (B.subst (inst a))) →
      Derivable R (tm Γ (.splitBeta A B C c a b) (.id (C.subst (inst (.pair B a b)))
        (.split A B C c (.pair B a b)) (c.subst (inst₂ a b))))

variable {R : Relations G}

/-! ## Stability under renaming and substitution -/

/-- `ρ` sends the variables of `Γ` to variables of `Δ` of the renamed types. -/
def RenOk (Γ Δ : Ctx S) (ρ : Nat → Nat) : Prop :=
  ∀ i A, Lookup Γ i A → Lookup Δ (ρ i) (A.ren ρ)

theorem RenOk.wk (Γ : Ctx S) (A : Ty S) : RenOk Γ (A :: Γ) Nat.succ := fun _ _ h => .succ h

theorem RenOk.lift {Γ Δ : Ctx S} {ρ : Nat → Nat} (h : RenOk Γ Δ ρ) (A : Ty S) :
    RenOk (A :: Γ) (A.ren ρ :: Δ) (liftRen ρ) := by
  have e : ∀ B : Ty S, B.wk.ren (liftRen ρ) = (B.ren ρ).wk := fun B => by
    simp only [Exp.wk, Exp.ren_ren]; rfl
  intro i B l
  cases l with
  | zero => rw [e]; exact .zero
  | succ l => rw [e]; exact .succ (h _ _ l)

namespace Derivable

/-- What renaming says about each judgement. -/
def RenStable (R : Relations G) : Judgement S → Prop
  | ctx _ => True
  | ty Γ A => ∀ Δ ρ, Derivable R (ctx Δ) → RenOk Γ Δ ρ → Derivable R (ty Δ (A.ren ρ))
  | tm Γ a A => ∀ Δ ρ, Derivable R (ctx Δ) → RenOk Γ Δ ρ →
      Derivable R (tm Δ (a.ren ρ) (A.ren ρ))

theorem inst_ren {k : Kind} (B : Exp S k) (a : Tm S) (ρ : Nat → Nat) :
    (B.subst (inst a)).ren ρ = (B.ren (liftRen ρ)).subst (inst (a.ren ρ)) := by
  rw [Exp.ren_subst, Exp.subst_ren]
  exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)

theorem inst₂_ren {k : Kind} (C : Exp S k) (b p : Tm S) (ρ : Nat → Nat) :
    (C.subst (inst₂ b p)).ren ρ =
      (C.ren (liftRen (liftRen ρ))).subst (inst₂ (b.ren ρ) (p.ren ρ)) := by
  rw [Exp.ren_subst, Exp.subst_ren]
  exact Exp.subst_congr _ (by rintro (_ | _ | i) <;> rfl)

theorem wk_ren {k : Kind} (t : Exp S k) (ρ : Nat → Nat) :
    t.wk.ren (liftRen ρ) = (t.ren ρ).wk := by
  simp only [Exp.wk, Exp.ren_ren]; rfl

theorem transport_ren (B : Ty S) (a b p x : Tm S) (ρ : Nat → Nat) :
    (Tm.transport B a b p x).ren ρ =
      Tm.transport (B.ren (liftRen ρ)) (a.ren ρ) (b.ren ρ) (p.ren ρ) (x.ren ρ) := by
  simp only [Tm.transport, Exp.ren, wk_ren]

/-- The context of a motive is well formed after renaming. -/
theorem pathCtx_ren {Γ Δ : Ctx S} {A : Ty S} {a : Tm S} {ρ : Nat → Nat}
    (hA : RenStable R (ty Γ A)) (ha : RenStable R (tm Γ a A)) (hΔ : Derivable R (ctx Δ))
    (h : RenOk Γ Δ ρ) : Derivable R (ctx (pathCtx Δ (A.ren ρ) (a.ren ρ))) ∧
      RenOk (pathCtx Γ A a) (pathCtx Δ (A.ren ρ) (a.ren ρ)) (liftRen (liftRen ρ)) := by
  have hΔ' := hΔ.cons (hA _ _ hΔ h)
  have h' : RenOk Γ (A.ren ρ :: Δ) (fun i => ρ i + 1) := fun i B l => by
    have := Lookup.succ (B := A.ren ρ) (h i B l)
    rwa [Exp.wk, Exp.ren_ren] at this
  have e : ∀ {k} (t : Exp S k), t.ren (fun i => ρ i + 1) = (t.ren ρ).wk := fun t => by
    rw [Exp.wk, Exp.ren_ren]
  refine ⟨hΔ'.cons (.id ?_ ?_ (.var hΔ' .zero)), ?_⟩
  · rw [← e]; exact hA _ _ hΔ' h'
  · rw [← e, ← e]; exact ha _ _ hΔ' h'
  · have := (h.lift A).lift (.id A.wk a.wk (.var 0))
    simpa only [Exp.ren, wk_ren, liftRen_zero] using this

theorem renStable {j : Judgement S} (h : Derivable R j) : RenStable R j := by
  induction h with
  | nil => trivial
  | cons => trivial
  | base _ => exact fun Δ ρ hΔ _ => .base hΔ
  | fam F _ ih => exact fun Δ ρ hΔ hρ => .fam F (ih Δ ρ hΔ hρ)
  | sig _ _ ih ih' =>
      exact fun Δ ρ hΔ hρ =>
        .sig (ih Δ ρ hΔ hρ) (ih' _ _ (hΔ.cons (ih Δ ρ hΔ hρ)) (hρ.lift _))
  | id _ _ _ ih ih' ih'' =>
      exact fun Δ ρ hΔ hρ => .id (ih Δ ρ hΔ hρ) (ih' Δ ρ hΔ hρ) (ih'' Δ ρ hΔ hρ)
  | var _ l => exact fun Δ ρ hΔ hρ => .var hΔ (hρ _ _ l)
  | vertex v _ => exact fun Δ ρ hΔ _ => .vertex v hΔ
  | point x _ => exact fun Δ ρ hΔ _ => .point x hΔ
  | edge e _ => exact fun Δ ρ hΔ _ => .edge e hΔ
  | rel _ r =>
      intro Δ ρ hΔ _
      simp only [Exp.ren, quote_ren]
      exact .rel hΔ r
  | over _ o =>
      intro Δ ρ hΔ _
      simp only [Exp.ren, transport_ren]
      exact .over hΔ o
  | pair _ _ _ _ iA iB ia ib =>
      intro Δ ρ hΔ hρ
      have := ib Δ ρ hΔ hρ
      rw [inst_ren] at this
      exact .pair (iA Δ ρ hΔ hρ) (iB _ _ (hΔ.cons (iA Δ ρ hΔ hρ)) (hρ.lift _)) (ia Δ ρ hΔ hρ) this
  | fst _ _ _ iA iB is =>
      exact fun Δ ρ hΔ hρ =>
        .fst (iA Δ ρ hΔ hρ) (iB _ _ (hΔ.cons (iA Δ ρ hΔ hρ)) (hρ.lift _)) (is Δ ρ hΔ hρ)
  | snd _ _ _ iA iB is =>
      intro Δ ρ hΔ hρ
      rw [inst_ren]
      exact .snd (iA Δ ρ hΔ hρ) (iB _ _ (hΔ.cons (iA Δ ρ hΔ hρ)) (hρ.lift _)) (is Δ ρ hΔ hρ)
  | refl _ _ ih ih' => exact fun Δ ρ hΔ hρ => .refl (ih Δ ρ hΔ hρ) (ih' Δ ρ hΔ hρ)
  | J _ _ _ _ _ _ iA ia ib ip iC id =>
      intro Δ ρ hΔ hρ
      have hc := pathCtx_ren iA ia hΔ hρ
      have hd := id Δ ρ hΔ hρ
      rw [inst₂_ren] at hd ⊢
      exact .J (iA Δ ρ hΔ hρ) (ia Δ ρ hΔ hρ) (ib Δ ρ hΔ hρ) (ip Δ ρ hΔ hρ) (iC _ _ hc.1 hc.2) hd
  | fstBeta _ _ _ _ iA iB ia ib =>
      intro Δ ρ hΔ hρ
      have := ib Δ ρ hΔ hρ
      rw [inst_ren] at this
      exact .fstBeta (iA Δ ρ hΔ hρ) (iB _ _ (hΔ.cons (iA Δ ρ hΔ hρ)) (hρ.lift _))
        (ia Δ ρ hΔ hρ) this
  | sndBeta _ _ _ _ iA iB ia ib =>
      intro Δ ρ hΔ hρ
      have := ib Δ ρ hΔ hρ
      simp only [Exp.ren, transport_ren]
      rw [inst_ren] at this ⊢
      exact .sndBeta (iA Δ ρ hΔ hρ) (iB _ _ (hΔ.cons (iA Δ ρ hΔ hρ)) (hρ.lift _))
        (ia Δ ρ hΔ hρ) this
  | pairEta _ _ _ iA iB is =>
      exact fun Δ ρ hΔ hρ =>
        .pairEta (iA Δ ρ hΔ hρ) (iB _ _ (hΔ.cons (iA Δ ρ hΔ hρ)) (hρ.lift _)) (is Δ ρ hΔ hρ)
  | jBeta _ _ _ _ iA ia iC id =>
      intro Δ ρ hΔ hρ
      have hc := pathCtx_ren iA ia hΔ hρ
      have hd := id Δ ρ hΔ hρ
      simp only [Exp.ren]
      rw [inst₂_ren] at hd ⊢
      exact .jBeta (iA Δ ρ hΔ hρ) (ia Δ ρ hΔ hρ) (iC _ _ hc.1 hc.2) hd
  | fnExtRefl t t' _ _ _ _ _ iA iB ih iv iv' =>
      intro Δ ρ hΔ hρ
      have hv := iv Δ ρ hΔ hρ
      simp only [Exp.ren, Tm.reflFam_ren] at hv ⊢
      exact .fnExtRefl t t' (iA Δ ρ hΔ hρ) (iB _ _ (hΔ.cons (iA Δ ρ hΔ hρ)) (hρ.lift _))
        (ih Δ ρ hΔ hρ) hv (iv' Δ ρ hΔ hρ)
  | triangle t o _ _ _ _ _ _ _ iA iB is iX ih iE iE' =>
      intro Δ ρ hΔ hρ
      have hc := hΔ.cons (iA Δ ρ hΔ hρ)
      have hB := iB _ _ hc (hρ.lift _)
      have hc' := hc.cons hB
      have hh := ih _ _ hc' ((hρ.lift _).lift _)
      have hE := iE Δ ρ hΔ hρ
      have hE' := iE' Δ ρ hΔ hρ
      simp only [Exp.ren, Tm.obsEta_ren, Tm.obsBeta_ren, Tm.at₂_ren, wk_ren] at hh hE hE' ⊢
      exact .triangle t (o.ren ρ) (iA Δ ρ hΔ hρ) hB (is Δ ρ hΔ hρ) (iX Δ ρ hΔ hρ) hh hE hE'
  | pi t _ _ iA iB =>
      exact fun Δ ρ hΔ hρ =>
        .pi t (iA Δ ρ hΔ hρ) (iB _ _ (hΔ.cons (iA Δ ρ hΔ hρ)) (hρ.lift _))
  | lam t _ _ _ iA iB ib =>
      intro Δ ρ hΔ hρ
      have hc := hΔ.cons (iA Δ ρ hΔ hρ)
      exact .lam t (iA Δ ρ hΔ hρ) (iB _ _ hc (hρ.lift _)) (ib _ _ hc (hρ.lift _))
  | app t _ _ _ _ iA iB ih ia =>
      intro Δ ρ hΔ hρ
      rw [inst_ren]
      exact .app t (iA Δ ρ hΔ hρ) (iB _ _ (hΔ.cons (iA Δ ρ hΔ hρ)) (hρ.lift _)) (ih Δ ρ hΔ hρ)
        (ia Δ ρ hΔ hρ)
  | lamBeta t _ _ _ _ iA iB ib ia =>
      intro Δ ρ hΔ hρ
      have hc := hΔ.cons (iA Δ ρ hΔ hρ)
      simp only [Exp.ren, inst_ren]
      exact .lamBeta t (iA Δ ρ hΔ hρ) (iB _ _ hc (hρ.lift _)) (ib _ _ hc (hρ.lift _))
        (ia Δ ρ hΔ hρ)
  | fnExt t _ _ _ _ _ iA iB ih ih' ip =>
      intro Δ ρ hΔ hρ
      have hp := ip Δ ρ hΔ hρ
      simp only [Exp.ren, wk_ren, liftRen_zero] at hp
      exact .fnExt t (iA Δ ρ hΔ hρ) (iB _ _ (hΔ.cons (iA Δ ρ hΔ hρ)) (hρ.lift _))
        (ih Δ ρ hΔ hρ) (ih' Δ ρ hΔ hρ) hp
  | fnExtBeta t t' _ _ _ _ _ _ _ _ iA iB ih ih' ip ia iv iv' =>
      intro Δ ρ hΔ hρ
      have hp := ip Δ ρ hΔ hρ
      have hv := iv Δ ρ hΔ hρ
      have hv' := iv' Δ ρ hΔ hρ
      simp only [Exp.ren, wk_ren, liftRen_zero, Tm.valueAt_ren, inst_ren] at hp hv hv' ⊢
      exact .fnExtBeta t t' (iA Δ ρ hΔ hρ) (iB _ _ (hΔ.cons (iA Δ ρ hΔ hρ)) (hρ.lift _))
        (ih Δ ρ hΔ hρ) (ih' Δ ρ hΔ hρ) hp (ia Δ ρ hΔ hρ) hv hv'
  | fnExtEta t t' u _ _ _ _ _ _ iA iB ih ih' ip iv =>
      intro Δ ρ hΔ hρ
      have hc := hΔ.cons (iA Δ ρ hΔ hρ)
      have hv := iv _ _ hc (hρ.lift _)
      simp only [Exp.ren, Tm.valueVar_ren, wk_ren, liftRen_zero] at hv
      simp only [Exp.ren, Tm.values_ren]
      exact .fnExtEta t t' u (iA Δ ρ hΔ hρ) (iB _ _ hc (hρ.lift _))
        (ih Δ ρ hΔ hρ) (ih' Δ ρ hΔ hρ) (ip Δ ρ hΔ hρ) hv
  | fnExtTriangle t t' u u' _ _ _ _ _ _ _ _ iA iB ih ih' ip ia iv iv' =>
      intro Δ ρ hΔ hρ
      have hv := iv Δ ρ hΔ hρ
      have hv' := iv' Δ ρ hΔ hρ
      simp only [Exp.ren, Tm.values_ren, Tm.valueAt_ren, Tm.extEta_ren, Tm.extEtaBeta_ren,
        inst_ren] at hv hv' ⊢
      exact .fnExtTriangle t t' u u' (iA Δ ρ hΔ hρ)
        (iB _ _ (hΔ.cons (iA Δ ρ hΔ hρ)) (hρ.lift _)) (ih Δ ρ hΔ hρ) (ih' Δ ρ hΔ hρ)
        (ip Δ ρ hΔ hρ) (ia Δ ρ hΔ hρ) hv hv'
  | fnExtReflTriangle t t' u u' _ _ _ _ _ _ iA iB ih ia iv iv' =>
      intro Δ ρ hΔ hρ
      have hv := iv Δ ρ hΔ hρ
      have hv' := iv' Δ ρ hΔ hρ
      rw [Ty.valueRule_ren] at hv hv'
      rw [Tm.valueRuleRefl_ren] at hv'
      rw [Exp.ren, Ty.valueRule_ren, Tm.valueRuleRefl_ren]
      simp only [Exp.ren, Tm.reflFam_ren] at hv hv' ⊢
      exact .fnExtReflTriangle t t' u u' (iA Δ ρ hΔ hρ)
        (iB _ _ (hΔ.cons (iA Δ ρ hΔ hρ)) (hρ.lift _)) (ih Δ ρ hΔ hρ) (ia Δ ρ hΔ hρ) hv hv'
  | univ t _ => exact fun Δ ρ hΔ _ => .univ t hΔ
  | el t _ ih => exact fun Δ ρ hΔ hρ => .el t (ih Δ ρ hΔ hρ)
  | code t s _ ih => exact fun Δ ρ hΔ hρ => .code t (s.ren ρ) (ih Δ ρ hΔ hρ)
  | pack t s _ _ iA ia => exact fun Δ ρ hΔ hρ => .pack t (s.ren ρ) (iA Δ ρ hΔ hρ) (ia Δ ρ hΔ hρ)
  | unpack t s _ _ iA ia =>
      exact fun Δ ρ hΔ hρ => .unpack t (s.ren ρ) (iA Δ ρ hΔ hρ) (ia Δ ρ hΔ hρ)
  | unpackPack t s _ _ iA ia =>
      exact fun Δ ρ hΔ hρ => .unpackPack t (s.ren ρ) (iA Δ ρ hΔ hρ) (ia Δ ρ hΔ hρ)
  | packUnpack t s _ _ iA ia =>
      exact fun Δ ρ hΔ hρ => .packUnpack t (s.ren ρ) (iA Δ ρ hΔ hρ) (ia Δ ρ hΔ hρ)
  | codeTriangle t t' s _ _ _ _ iA ix iv iv' =>
      intro Δ ρ hΔ hρ
      have hv := iv Δ ρ hΔ hρ
      have hv' := iv' Δ ρ hΔ hρ
      simp only [Exp.ren, Tm.unpackEta_ren] at hv hv' ⊢
      exact .codeTriangle t t' (s.ren ρ) (iA Δ ρ hΔ hρ) (ix Δ ρ hΔ hρ) hv hv'
  | ua t t' _ _ _ _ _ _ ia ib ih ig ip iq =>
      intro Δ ρ hΔ hρ
      have hf := ih Δ ρ hΔ hρ
      have hg := ig Δ ρ hΔ hρ
      have hp := ip Δ ρ hΔ hρ
      have hq := iq Δ ρ hΔ hρ
      simp only [Exp.ren, wk_ren, liftRen_zero] at hf hg hp hq
      exact .ua t t' (ia Δ ρ hΔ hρ) (ib Δ ρ hΔ hρ) hf hg hp hq
  | uaBeta t t' _ _ _ _ _ _ _ ia ib ih ig ip iq ix =>
      intro Δ ρ hΔ hρ
      have hf := ih Δ ρ hΔ hρ
      have hg := ig Δ ρ hΔ hρ
      have hp := ip Δ ρ hΔ hρ
      have hq := iq Δ ρ hΔ hρ
      simp only [Exp.ren, wk_ren, liftRen_zero, transport_ren] at hf hg hp hq ⊢
      exact .uaBeta t t' (ia Δ ρ hΔ hρ) (ib Δ ρ hΔ hρ) hf hg hp hq (ix Δ ρ hΔ hρ)
  | isSet t s _ _ _ iA ip iq =>
      exact fun Δ ρ hΔ hρ => .isSet t (s.ren ρ) (iA Δ ρ hΔ hρ) (ip Δ ρ hΔ hρ) (iq Δ ρ hΔ hρ)
  | nat t _ => exact fun Δ ρ hΔ _ => .nat t hΔ
  | zero t _ => exact fun Δ ρ hΔ _ => .zero t hΔ
  | succ t _ ih => exact fun Δ ρ hΔ hρ => .succ t (ih Δ ρ hΔ hρ)
  | natRec t _ _ _ _ iC iz is i =>
      intro Δ ρ hΔ hρ
      have hc := hΔ.cons (.nat t hΔ)
      have hC := iC _ _ hc (hρ.lift _)
      have hz := iz Δ ρ hΔ hρ
      have hs := is _ _ (hc.cons hC) ((hρ.lift _).lift _)
      rw [inst_ren] at hz ⊢
      rw [Ty.atSucc_ren] at hs
      exact .natRec t hC hz hs (i Δ ρ hΔ hρ)
  | zeroBeta t _ _ _ iC iz is =>
      intro Δ ρ hΔ hρ
      have hc := hΔ.cons (.nat t hΔ)
      have hC := iC _ _ hc (hρ.lift _)
      have hz := iz Δ ρ hΔ hρ
      have hs := is _ _ (hc.cons hC) ((hρ.lift _).lift _)
      simp only [Exp.ren, inst_ren] at hz ⊢
      rw [Ty.atSucc_ren] at hs
      exact .zeroBeta t hC hz hs
  | succBeta t _ _ _ _ iC iz is i =>
      intro Δ ρ hΔ hρ
      have hc := hΔ.cons (.nat t hΔ)
      have hC := iC _ _ hc (hρ.lift _)
      have hz := iz Δ ρ hΔ hρ
      have hs := is _ _ (hc.cons hC) ((hρ.lift _).lift _)
      simp only [Exp.ren, inst_ren, inst₂_ren] at hz ⊢
      rw [Ty.atSucc_ren] at hs
      exact .succBeta t hC hz hs (i Δ ρ hΔ hρ)
  | split t _ _ _ _ _ iA iB iC ih is =>
      intro Δ ρ hΔ hρ
      have hc := hΔ.cons (iA Δ ρ hΔ hρ)
      have hB := iB _ _ hc (hρ.lift _)
      have hC := iC _ _ (hΔ.cons (.sig (iA Δ ρ hΔ hρ) hB)) (hρ.lift _)
      have hh := ih _ _ (hc.cons hB) ((hρ.lift _).lift _)
      rw [Exp.atPair_ren] at hh
      rw [inst_ren]
      exact .split t (iA Δ ρ hΔ hρ) hB hC hh (is Δ ρ hΔ hρ)
  | splitBeta t _ _ _ _ _ _ iA iB iC ih ia ib =>
      intro Δ ρ hΔ hρ
      have hc := hΔ.cons (iA Δ ρ hΔ hρ)
      have hB := iB _ _ hc (hρ.lift _)
      have hC := iC _ _ (hΔ.cons (.sig (iA Δ ρ hΔ hρ) hB)) (hρ.lift _)
      have hh := ih _ _ (hc.cons hB) ((hρ.lift _).lift _)
      have hb := ib Δ ρ hΔ hρ
      rw [Exp.atPair_ren] at hh
      simp only [Exp.ren, inst_ren, inst₂_ren] at hb ⊢
      exact .splitBeta t (iA Δ ρ hΔ hρ) hB hC hh (ia Δ ρ hΔ hρ) hb

/-- Weakening of types. -/
theorem wk_ty {Γ : Ctx S} {A B : Ty S} (h : Derivable R (ty Γ A))
    (hB : Derivable R (ctx (B :: Γ))) :
    Derivable R (ty (B :: Γ) A.wk) :=
  h.renStable _ _ hB (.wk Γ B)

/-- Weakening of terms. -/
theorem wk_tm {Γ : Ctx S} {A B : Ty S} {a : Tm S} (h : Derivable R (tm Γ a A))
    (hB : Derivable R (ctx (B :: Γ))) : Derivable R (tm (B :: Γ) a.wk A.wk) :=
  h.renStable _ _ hB (.wk Γ B)

/-- The context of a motive is well formed. -/
theorem pathCtx {Γ : Ctx S} {A : Ty S} {a : Tm S} (hΓ : Derivable R (ctx Γ))
    (hA : Derivable R (ty Γ A)) (ha : Derivable R (tm Γ a A)) :
    Derivable R (ctx (pathCtx Γ A a)) :=
  let h := hΓ.cons hA
  h.cons (.id (hA.wk_ty h) (ha.wk_tm h) (.var h .zero))

end Derivable

/-- `σ` sends the variables of `Γ` to terms of the substituted types in `Δ`. -/
def SubOk (R : Relations G) (Γ Δ : Ctx S) (σ : Nat → Tm S) : Prop :=
  ∀ i A, Lookup Γ i A → Derivable R (tm Δ (σ i) (A.subst σ))

theorem SubOk.lift {Γ Δ : Ctx S} {σ : Nat → Tm S} (h : SubOk R Γ Δ σ) {A : Ty S}
    (hA : Derivable R (ctx (A.subst σ :: Δ))) : SubOk R (A :: Γ) (A.subst σ :: Δ) (lift σ) := by
  intro i B l
  cases l with
  | zero => rw [wk_subst_lift]; exact .var hA .zero
  | succ l => rw [wk_subst_lift]; exact (h _ _ l).wk_tm hA

namespace Derivable

/-- What substitution says about each judgement. -/
def SubStable (R : Relations G) : Judgement S → Prop
  | ctx _ => True
  | ty Γ A => ∀ Δ σ, Derivable R (ctx Δ) → SubOk R Γ Δ σ → Derivable R (ty Δ (A.subst σ))
  | tm Γ a A => ∀ Δ σ, Derivable R (ctx Δ) → SubOk R Γ Δ σ →
      Derivable R (tm Δ (a.subst σ) (A.subst σ))

theorem inst_subst {k : Kind} (B : Exp S k) (a : Tm S) (σ : Nat → Tm S) :
    (B.subst (inst a)).subst σ = (B.subst (lift σ)).subst (inst (a.subst σ)) := by
  rw [Exp.subst_subst, Exp.subst_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | i)
  · rfl
  · exact (Exp.wk_inst (σ i) _).symm

theorem inst₂_subst (C : Ty S) (b p : Tm S) (σ : Nat → Tm S) :
    (C.subst (inst₂ b p)).subst σ =
      (C.subst (lift (lift σ))).subst (inst₂ (b.subst σ) (p.subst σ)) := by
  rw [Exp.subst_subst, Exp.subst_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | _ | i)
  · rfl
  · rfl
  · exact (Exp.wk_wk_inst₂ (σ i) _ _).symm

theorem transport_subst (B : Ty S) (a b p x : Tm S) (σ : Nat → Tm S) :
    (Tm.transport B a b p x).subst σ =
      Tm.transport (B.subst (lift σ)) (a.subst σ) (b.subst σ) (p.subst σ) (x.subst σ) :=
  Tm.transport_subst B a b p x σ

theorem subStable {j : Judgement S} (h : Derivable R j) : SubStable R j := by
  have key : ∀ {Γ Δ : Ctx S} {A : Ty S} {a : Tm S} {σ : Nat → Tm S}, SubStable R (ty Γ A) →
      SubStable R (tm Γ a A) → Derivable R (ctx Δ) → SubOk R Γ Δ σ →
      Derivable R (ctx (DependentPath.pathCtx Δ (A.subst σ) (a.subst σ))) ∧
        SubOk R (DependentPath.pathCtx Γ A a) (DependentPath.pathCtx Δ (A.subst σ) (a.subst σ))
          (lift (lift σ)) := by
    intro Γ Δ A a σ hA ha hΔ hσ
    have hc := pathCtx hΔ (hA Δ σ hΔ hσ) (ha Δ σ hΔ hσ)
    refine ⟨hc, ?_⟩
    have := (hσ.lift (hΔ.cons (hA Δ σ hΔ hσ))).lift (A := .id A.wk a.wk (.var 0))
    simp only [Exp.subst, wk_subst_lift, lift_zero] at this
    exact this hc
  induction h with
  | nil => trivial
  | cons => trivial
  | base _ => exact fun Δ σ hΔ _ => .base hΔ
  | fam F _ ih => exact fun Δ σ hΔ hσ => .fam F (ih Δ σ hΔ hσ)
  | sig _ _ ih ih' =>
      intro Δ σ hΔ hσ
      have hc := hΔ.cons (ih Δ σ hΔ hσ)
      exact .sig (ih Δ σ hΔ hσ) (ih' _ _ hc (hσ.lift hc))
  | id _ _ _ ih ih' ih'' =>
      exact fun Δ σ hΔ hσ => .id (ih Δ σ hΔ hσ) (ih' Δ σ hΔ hσ) (ih'' Δ σ hΔ hσ)
  | var _ l => exact fun Δ σ _ hσ => hσ _ _ l
  | vertex v _ => exact fun Δ σ hΔ _ => .vertex v hΔ
  | point x _ => exact fun Δ σ hΔ _ => .point x hΔ
  | edge e _ => exact fun Δ σ hΔ _ => .edge e hΔ
  | rel _ r =>
      intro Δ σ hΔ _
      simp only [Exp.subst, quote_subst]
      exact .rel hΔ r
  | over _ o =>
      intro Δ σ hΔ _
      simp only [Exp.subst, transport_subst]
      exact .over hΔ o
  | pair _ _ _ _ iA iB ia ib =>
      intro Δ σ hΔ hσ
      have hc := hΔ.cons (iA Δ σ hΔ hσ)
      have := ib Δ σ hΔ hσ
      rw [inst_subst] at this
      exact .pair (iA Δ σ hΔ hσ) (iB _ _ hc (hσ.lift hc)) (ia Δ σ hΔ hσ) this
  | fst _ _ _ iA iB is =>
      intro Δ σ hΔ hσ
      have hc := hΔ.cons (iA Δ σ hΔ hσ)
      exact .fst (iA Δ σ hΔ hσ) (iB _ _ hc (hσ.lift hc)) (is Δ σ hΔ hσ)
  | snd _ _ _ iA iB is =>
      intro Δ σ hΔ hσ
      have hc := hΔ.cons (iA Δ σ hΔ hσ)
      rw [inst_subst]
      exact .snd (iA Δ σ hΔ hσ) (iB _ _ hc (hσ.lift hc)) (is Δ σ hΔ hσ)
  | refl _ _ ih ih' => exact fun Δ σ hΔ hσ => .refl (ih Δ σ hΔ hσ) (ih' Δ σ hΔ hσ)
  | J _ _ _ _ _ _ iA ia ib ip iC id =>
      intro Δ σ hΔ hσ
      have hc := key iA ia hΔ hσ
      have hd := id Δ σ hΔ hσ
      rw [inst₂_subst] at hd ⊢
      exact .J (iA Δ σ hΔ hσ) (ia Δ σ hΔ hσ) (ib Δ σ hΔ hσ) (ip Δ σ hΔ hσ) (iC _ _ hc.1 hc.2) hd
  | fstBeta _ _ _ _ iA iB ia ib =>
      intro Δ σ hΔ hσ
      have hc := hΔ.cons (iA Δ σ hΔ hσ)
      have := ib Δ σ hΔ hσ
      rw [inst_subst] at this
      exact .fstBeta (iA Δ σ hΔ hσ) (iB _ _ hc (hσ.lift hc)) (ia Δ σ hΔ hσ) this
  | sndBeta _ _ _ _ iA iB ia ib =>
      intro Δ σ hΔ hσ
      have hc := hΔ.cons (iA Δ σ hΔ hσ)
      have := ib Δ σ hΔ hσ
      simp only [Exp.subst, transport_subst]
      rw [inst_subst] at this ⊢
      exact .sndBeta (iA Δ σ hΔ hσ) (iB _ _ hc (hσ.lift hc)) (ia Δ σ hΔ hσ) this
  | pairEta _ _ _ iA iB is =>
      intro Δ σ hΔ hσ
      have hc := hΔ.cons (iA Δ σ hΔ hσ)
      exact .pairEta (iA Δ σ hΔ hσ) (iB _ _ hc (hσ.lift hc)) (is Δ σ hΔ hσ)
  | jBeta _ _ _ _ iA ia iC id =>
      intro Δ σ hΔ hσ
      have hc := key iA ia hΔ hσ
      have hd := id Δ σ hΔ hσ
      simp only [Exp.subst]
      rw [inst₂_subst] at hd ⊢
      exact .jBeta (iA Δ σ hΔ hσ) (ia Δ σ hΔ hσ) (iC _ _ hc.1 hc.2) hd
  | fnExtRefl t t' _ _ _ _ _ iA iB ih iv iv' =>
      intro Δ σ hΔ hσ
      have hc := hΔ.cons (iA Δ σ hΔ hσ)
      have hv := iv Δ σ hΔ hσ
      simp only [Exp.subst, Tm.reflFam_subst] at hv ⊢
      exact .fnExtRefl t t' (iA Δ σ hΔ hσ) (iB _ _ hc (hσ.lift hc)) (ih Δ σ hΔ hσ) hv
        (iv' Δ σ hΔ hσ)
  | triangle t o _ _ _ _ _ _ _ iA iB is iX ih iE iE' =>
      intro Δ σ hΔ hσ
      have hc := hΔ.cons (iA Δ σ hΔ hσ)
      have hB := iB _ _ hc (hσ.lift hc)
      have hc' := hc.cons hB
      have hh := ih _ _ hc' ((hσ.lift hc).lift hc')
      have hE := iE Δ σ hΔ hσ
      have hE' := iE' Δ σ hΔ hσ
      simp only [Exp.subst, Tm.obsEta_subst, Tm.obsBeta_subst, Tm.at₂, Tm.subst_inst₂,
        wk_subst_lift] at hh hE hE' ⊢
      exact .triangle t (o.subst σ) (iA Δ σ hΔ hσ) hB (is Δ σ hΔ hσ) (iX Δ σ hΔ hσ) hh hE hE'
  | pi t _ _ iA iB =>
      intro Δ σ hΔ hσ
      have hc := hΔ.cons (iA Δ σ hΔ hσ)
      exact .pi t (iA Δ σ hΔ hσ) (iB _ _ hc (hσ.lift hc))
  | lam t _ _ _ iA iB ib =>
      intro Δ σ hΔ hσ
      have hc := hΔ.cons (iA Δ σ hΔ hσ)
      exact .lam t (iA Δ σ hΔ hσ) (iB _ _ hc (hσ.lift hc)) (ib _ _ hc (hσ.lift hc))
  | app t _ _ _ _ iA iB ih ia =>
      intro Δ σ hΔ hσ
      have hc := hΔ.cons (iA Δ σ hΔ hσ)
      rw [inst_subst]
      exact .app t (iA Δ σ hΔ hσ) (iB _ _ hc (hσ.lift hc)) (ih Δ σ hΔ hσ) (ia Δ σ hΔ hσ)
  | lamBeta t _ _ _ _ iA iB ib ia =>
      intro Δ σ hΔ hσ
      have hc := hΔ.cons (iA Δ σ hΔ hσ)
      simp only [Exp.subst, inst_subst]
      exact .lamBeta t (iA Δ σ hΔ hσ) (iB _ _ hc (hσ.lift hc)) (ib _ _ hc (hσ.lift hc))
        (ia Δ σ hΔ hσ)
  | fnExt t _ _ _ _ _ iA iB ih ih' ip =>
      intro Δ σ hΔ hσ
      have hc := hΔ.cons (iA Δ σ hΔ hσ)
      have hp := ip Δ σ hΔ hσ
      simp only [Exp.subst, wk_subst_lift, lift_zero] at hp
      exact .fnExt t (iA Δ σ hΔ hσ) (iB _ _ hc (hσ.lift hc)) (ih Δ σ hΔ hσ) (ih' Δ σ hΔ hσ) hp
  | fnExtBeta t t' _ _ _ _ _ _ _ _ iA iB ih ih' ip ia iv iv' =>
      intro Δ σ hΔ hσ
      have hc := hΔ.cons (iA Δ σ hΔ hσ)
      have hp := ip Δ σ hΔ hσ
      have hv := iv Δ σ hΔ hσ
      have hv' := iv' Δ σ hΔ hσ
      simp only [Exp.subst, wk_subst_lift, lift_zero, Tm.valueAt_subst, inst_subst] at hp hv hv' ⊢
      exact .fnExtBeta t t' (iA Δ σ hΔ hσ) (iB _ _ hc (hσ.lift hc)) (ih Δ σ hΔ hσ)
        (ih' Δ σ hΔ hσ) hp (ia Δ σ hΔ hσ) hv hv'
  | fnExtEta t t' u _ _ _ _ _ _ iA iB ih ih' ip iv =>
      intro Δ σ hΔ hσ
      have hc := hΔ.cons (iA Δ σ hΔ hσ)
      have hv := iv _ _ hc (hσ.lift hc)
      simp only [Exp.subst, Tm.valueVar_subst, wk_subst_lift, lift_zero] at hv
      simp only [Exp.subst, Tm.values_subst]
      exact .fnExtEta t t' u (iA Δ σ hΔ hσ) (iB _ _ hc (hσ.lift hc)) (ih Δ σ hΔ hσ)
        (ih' Δ σ hΔ hσ) (ip Δ σ hΔ hσ) hv
  | fnExtTriangle t t' u u' _ _ _ _ _ _ _ _ iA iB ih ih' ip ia iv iv' =>
      intro Δ σ hΔ hσ
      have hc := hΔ.cons (iA Δ σ hΔ hσ)
      have hv := iv Δ σ hΔ hσ
      have hv' := iv' Δ σ hΔ hσ
      simp only [Exp.subst, Tm.values_subst, Tm.valueAt_subst, Tm.extEta_subst,
        Tm.extEtaBeta_subst, inst_subst] at hv hv' ⊢
      exact .fnExtTriangle t t' u u' (iA Δ σ hΔ hσ) (iB _ _ hc (hσ.lift hc)) (ih Δ σ hΔ hσ)
        (ih' Δ σ hΔ hσ) (ip Δ σ hΔ hσ) (ia Δ σ hΔ hσ) hv hv'
  | fnExtReflTriangle t t' u u' _ _ _ _ _ _ iA iB ih ia iv iv' =>
      intro Δ σ hΔ hσ
      have hc := hΔ.cons (iA Δ σ hΔ hσ)
      have hv := iv Δ σ hΔ hσ
      have hv' := iv' Δ σ hΔ hσ
      rw [Ty.valueRule_subst] at hv hv'
      rw [Tm.valueRuleRefl_subst] at hv'
      rw [Exp.subst, Ty.valueRule_subst, Tm.valueRuleRefl_subst]
      simp only [Exp.subst, Tm.reflFam_subst] at hv hv' ⊢
      exact .fnExtReflTriangle t t' u u' (iA Δ σ hΔ hσ) (iB _ _ hc (hσ.lift hc)) (ih Δ σ hΔ hσ)
        (ia Δ σ hΔ hσ) hv hv'
  | univ t _ => exact fun Δ σ hΔ _ => .univ t hΔ
  | el t _ ih => exact fun Δ σ hΔ hσ => .el t (ih Δ σ hΔ hσ)
  | code t s _ ih => exact fun Δ σ hΔ hσ => .code t (s.subst σ) (ih Δ σ hΔ hσ)
  | pack t s _ _ iA ia => exact fun Δ σ hΔ hσ => .pack t (s.subst σ) (iA Δ σ hΔ hσ) (ia Δ σ hΔ hσ)
  | unpack t s _ _ iA ia =>
      exact fun Δ σ hΔ hσ => .unpack t (s.subst σ) (iA Δ σ hΔ hσ) (ia Δ σ hΔ hσ)
  | unpackPack t s _ _ iA ia =>
      exact fun Δ σ hΔ hσ => .unpackPack t (s.subst σ) (iA Δ σ hΔ hσ) (ia Δ σ hΔ hσ)
  | packUnpack t s _ _ iA ia =>
      exact fun Δ σ hΔ hσ => .packUnpack t (s.subst σ) (iA Δ σ hΔ hσ) (ia Δ σ hΔ hσ)
  | codeTriangle t t' s _ _ _ _ iA ix iv iv' =>
      intro Δ σ hΔ hσ
      have hv := iv Δ σ hΔ hσ
      have hv' := iv' Δ σ hΔ hσ
      simp only [Exp.subst, Tm.unpackEta_subst] at hv hv' ⊢
      exact .codeTriangle t t' (s.subst σ) (iA Δ σ hΔ hσ) (ix Δ σ hΔ hσ) hv hv'
  | ua t t' _ _ _ _ _ _ ia ib ih ig ip iq =>
      intro Δ σ hΔ hσ
      have hf := ih Δ σ hΔ hσ
      have hg := ig Δ σ hΔ hσ
      have hp := ip Δ σ hΔ hσ
      have hq := iq Δ σ hΔ hσ
      simp only [Exp.subst, wk_subst_lift, lift_zero] at hf hg hp hq
      exact .ua t t' (ia Δ σ hΔ hσ) (ib Δ σ hΔ hσ) hf hg hp hq
  | uaBeta t t' _ _ _ _ _ _ _ ia ib ih ig ip iq ix =>
      intro Δ σ hΔ hσ
      have hf := ih Δ σ hΔ hσ
      have hg := ig Δ σ hΔ hσ
      have hp := ip Δ σ hΔ hσ
      have hq := iq Δ σ hΔ hσ
      simp only [Exp.subst, wk_subst_lift, lift_zero, transport_subst] at hf hg hp hq ⊢
      exact .uaBeta t t' (ia Δ σ hΔ hσ) (ib Δ σ hΔ hσ) hf hg hp hq (ix Δ σ hΔ hσ)
  | isSet t s _ _ _ iA ip iq =>
      exact fun Δ σ hΔ hσ => .isSet t (s.subst σ) (iA Δ σ hΔ hσ) (ip Δ σ hΔ hσ) (iq Δ σ hΔ hσ)
  | nat t _ => exact fun Δ σ hΔ _ => .nat t hΔ
  | zero t _ => exact fun Δ σ hΔ _ => .zero t hΔ
  | succ t _ ih => exact fun Δ σ hΔ hσ => .succ t (ih Δ σ hΔ hσ)
  | natRec t _ _ _ _ iC iz is i =>
      intro Δ σ hΔ hσ
      have hc := hΔ.cons (.nat t hΔ)
      have hC := iC _ _ hc (hσ.lift (A := .nat) hc)
      have hz := iz Δ σ hΔ hσ
      have hs := is _ _ (hc.cons hC) ((hσ.lift (A := .nat) hc).lift (hc.cons hC))
      rw [inst_subst] at hz ⊢
      rw [Ty.atSucc_subst] at hs
      exact .natRec t hC hz hs (i Δ σ hΔ hσ)
  | zeroBeta t _ _ _ iC iz is =>
      intro Δ σ hΔ hσ
      have hc := hΔ.cons (.nat t hΔ)
      have hC := iC _ _ hc (hσ.lift (A := .nat) hc)
      have hz := iz Δ σ hΔ hσ
      have hs := is _ _ (hc.cons hC) ((hσ.lift (A := .nat) hc).lift (hc.cons hC))
      simp only [Exp.subst, inst_subst] at hz ⊢
      rw [Ty.atSucc_subst] at hs
      exact .zeroBeta t hC hz hs
  | succBeta t _ _ _ _ iC iz is i =>
      intro Δ σ hΔ hσ
      have hc := hΔ.cons (.nat t hΔ)
      have hC := iC _ _ hc (hσ.lift (A := .nat) hc)
      have hz := iz Δ σ hΔ hσ
      have hs := is _ _ (hc.cons hC) ((hσ.lift (A := .nat) hc).lift (hc.cons hC))
      simp only [Exp.subst, inst_subst, Tm.subst_inst₂] at hz ⊢
      rw [Ty.atSucc_subst] at hs
      exact .succBeta t hC hz hs (i Δ σ hΔ hσ)
  | split t _ _ _ _ _ iA iB iC ih is =>
      intro Δ σ hΔ hσ
      have hc := hΔ.cons (iA Δ σ hΔ hσ)
      have hB := iB _ _ hc (hσ.lift hc)
      have hC := iC _ _ (hΔ.cons (.sig (iA Δ σ hΔ hσ) hB))
        (hσ.lift (A := .sig _ _) (hΔ.cons (.sig (iA Δ σ hΔ hσ) hB)))
      have hh := ih _ _ (hc.cons hB) ((hσ.lift hc).lift (hc.cons hB))
      rw [Exp.atPair_subst] at hh
      rw [inst_subst]
      exact .split t (iA Δ σ hΔ hσ) hB hC hh (is Δ σ hΔ hσ)
  | splitBeta t _ _ _ _ _ _ iA iB iC ih ia ib =>
      intro Δ σ hΔ hσ
      have hc := hΔ.cons (iA Δ σ hΔ hσ)
      have hB := iB _ _ hc (hσ.lift hc)
      have hC := iC _ _ (hΔ.cons (.sig (iA Δ σ hΔ hσ) hB))
        (hσ.lift (A := .sig _ _) (hΔ.cons (.sig (iA Δ σ hΔ hσ) hB)))
      have hh := ih _ _ (hc.cons hB) ((hσ.lift hc).lift (hc.cons hB))
      have hb := ib Δ σ hΔ hσ
      rw [Exp.atPair_subst] at hh
      simp only [Exp.subst, inst_subst, Tm.subst_inst₂] at hb ⊢
      exact .splitBeta t (iA Δ σ hΔ hσ) hB hC hh (ia Δ σ hΔ hσ) hb

end Derivable

end ComputationalPaths.DependentPath
