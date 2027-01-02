/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.ExpansionPath
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseLoops
import ComputationalPaths.Path.TypeTheory.DependentPath.ValueRulePath

/-!
# Dependent types over a presented groupoid: type checking

`Exp.infer r t Γ` computes the type of a raw term `t` in a context `Γ`, or tests whether a raw type
is well formed.  `Exp.infer_iff_tm` and `Exp.infer_iff_ty` say that it finds exactly the derivable
judgements.  So typing is decidable, as soon as equality of raw expressions, the relations and the
options of the calculus are (`Families.Decided`).

This is simple here, because the calculus has no silent computation.  A term has at most one type
(`Derivable.unique`), and two types agree only if they are the same expression.  So the test needs
no normal forms.  The rules that have a typing of a longer term among their premises
(`Derivable.fnExtBeta`, `Derivable.triangle` and others) follow from the shorter premises.

Nothing here uses choice.
-/

-- Lean 4.37's sparse matcher depends on choice through core bitwise arithmetic.
-- Use ordinary constructor splitting to retain constructive axiom dependencies.
set_option backward.match.sparseCases false

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}}

/-- It is decidable whether the calculus has each optional rule, and which points its edges
carry to which. -/
class Families.Decided (S : Families.{u} G) where
  /-- It is decidable which points an edge carries to which. -/
  over : ∀ {F : S.Sym} {v w : G.Vertex} (e : G.Edge v w) (x : S.Pt F v) (y : S.Pt F w),
    Decidable (S.Over e x y)
  /-- The option `Families.Triangle` is decidable. -/
  triangle : Decidable S.Triangle
  /-- The option `Families.TriangleAll` is decidable. -/
  triangleAll : Decidable S.TriangleAll
  /-- The option `Families.Functions` is decidable. -/
  functions : Decidable S.Functions
  /-- The option `Families.ExtBeta` is decidable. -/
  extBeta : Decidable S.ExtBeta
  /-- The option `Families.Universe` is decidable. -/
  univ : Decidable S.Universe
  /-- The option `Families.CodeTriangle` is decidable. -/
  codeTriangle : Decidable S.CodeTriangle
  /-- The option `Families.Sets` is decidable. -/
  sets : Decidable S.Sets
  /-- The option `Families.Numbers` is decidable. -/
  numbers : Decidable S.Numbers
  /-- The option `Families.ExtRefl` is decidable. -/
  extRefl : Decidable S.ExtRefl
  /-- The option `Families.ExtEta` is decidable. -/
  extEta : Decidable S.ExtEta
  /-- The option `Families.ExtTriangle` is decidable. -/
  extTriangle : Decidable S.ExtTriangle
  /-- The option `Families.ExtReflTriangle` is decidable. -/
  extReflTriangle : Decidable S.ExtReflTriangle
  /-- The option `Families.Split` is decidable. -/
  split : Decidable S.Split

attribute [instance_reducible, instance] Families.Decided.over Families.Decided.triangle
  Families.Decided.triangleAll Families.Decided.functions Families.Decided.extBeta
  Families.Decided.univ Families.Decided.codeTriangle Families.Decided.sets
  Families.Decided.numbers Families.Decided.extRefl Families.Decided.extEta
  Families.Decided.extTriangle Families.Decided.extReflTriangle Families.Decided.split

variable {S : Families.{u} G}

/-! ## Parts of the test -/

/-- The value rule with only the premises that matter. -/
private theorem fnExtBeta_ok {R : Relations G} {Γ : Ctx S} {A B : Ty S} {f f' h a : Tm S}
    (hE : S.ExtBeta) (hΓ : Derivable R (ctx Γ)) (hf : Derivable R (tm Γ f (.pi A B)))
    (hf' : Derivable R (tm Γ f' (.pi A B)))
    (hh : Derivable R (tm Γ h (.pi A (Ty.valuePath B f f')))) (ha : Derivable R (tm Γ a A)) :
    Derivable R (tm Γ (.fnExtBeta A B f f' h a)
      (.id (.id (B.subst (inst a)) (.app f a) (.app f' a))
        (Tm.valueAt B f f' (.fnExt A B f f' h) a) (.app h a))) := by
  obtain ⟨hF, hA, hB⟩ := hf.regular.2.pi_inv
  obtain ⟨_, _, hI⟩ := hh.regular.2.pi_inv
  have := Derivable.app hF hA hI hh ha
  simp only [Exp.subst, Exp.wk_inst, cons_zero] at this
  exact .fnExtBeta hF hE hA hB hf hf' hh ha
    (.valueAt hF hΓ hA hB hf hf' ha (.fnExt hF hA hB hf hf' hh)) this

/-- Whether a type is small is decidable. -/
instance Exp.decidableIsSmall : {k : Kind} → (A : Exp S k) → Decidable A.IsSmall
  | _, .sig A B => @instDecidableAnd _ _ (decidableIsSmall A) (decidableIsSmall B)
  | _, .pi A B => @instDecidableAnd _ _ (decidableIsSmall A) (decidableIsSmall B)
  | _, .id A _ _ => decidableIsSmall A
  | _, .base | _, .fam _ _ | _, .el _ | _, .nat => isTrue trivial
  | .ty, .univ => isFalse fun h => h
  | .tm, t => isFalse (by cases t <;> exact fun h => h)

/-- Whether a type has a code is decidable. -/
instance Exp.decidableHasCode : {k : Kind} → (A : Exp S k) → Decidable A.HasCode
  | _, .sig A B => @instDecidableAnd _ _ (decidableHasCode A) (decidableHasCode B)
  | _, .pi A B => @instDecidableAnd _ _ (decidableIsSmall A) (decidableHasCode B)
  | _, .id A _ _ => decidableIsSmall A
  | _, .fam _ _ | _, .el _ | _, .nat => isTrue trivial
  | .ty, .univ | .ty, .base => isFalse fun h => h
  | .tm, t => isFalse (by cases t <;> exact fun h => h)

/-- The type of a variable. -/
def Ctx.type? : Ctx S → Nat → Option (Ty S)
  | [], _ => none
  | A :: _, 0 => some A.wk
  | _ :: Γ, i + 1 => (Ctx.type? Γ i).map Exp.wk

theorem Ctx.type?_iff : ∀ {Γ : Ctx S} {i : Nat} {A : Ty S}, Γ.type? i = some A ↔ Lookup Γ i A
  | [], _, _ => ⟨nofun, nofun⟩
  | _ :: _, 0, _ => ⟨fun h => by cases h; exact .zero, fun h => by cases h; rfl⟩
  | _ :: Γ, i + 1, _ => by
      constructor
      · intro h
        cases e : Ctx.type? Γ i with
        | none => rw [Ctx.type?, e] at h; cases h
        | some B => rw [Ctx.type?, e] at h; cases h; exact .succ (type?_iff.1 e)
      · intro h
        cases h with | succ h => rw [Ctx.type?, type?_iff.2 h]; rfl

variable [∀ k, DecidableEq (Exp S k)]

variable [S.Decided]

instance (A B X : Ty S) (h : Tm S) : Decidable (S.Observes A B X h) :=
  inferInstanceAs (Decidable (S.TriangleAll ∨ X = .sig A B ∧ h = Tm.pairVars B))

namespace Exp

variable (r : ∀ v w : G.Vertex, BasePath G v w → BasePath G v w → Bool)

/-- The type of a raw term in the context `Γ`, which should be well formed.  For a raw type the
answer is `some .base` if it is well formed, and `none` otherwise.  `r` is a test for the relations
between base paths. -/
def infer : {k : Kind} → Exp S k → Ctx S → Option (Ty S)
  | _, .base, _ => some .base
  | _, .fam _ a, Γ => if infer a Γ = some .base then some .base else none
  | _, .sig A B, Γ =>
      if infer A Γ = some .base ∧ infer B (A :: Γ) = some .base then some .base else none
  | _, .id A a b, Γ =>
      if infer A Γ = some .base ∧ infer a Γ = some A ∧ infer b Γ = some A then some .base else none
  | _, .pi A B, Γ =>
      if S.Functions ∧ infer A Γ = some .base ∧ infer B (A :: Γ) = some .base then some .base
      else none
  | _, .univ, _ => if S.Universe then some .base else none
  | _, .el a, Γ => if S.Universe ∧ infer a Γ = some .univ then some .base else none
  | _, .nat, _ => if S.Numbers then some .base else none
  | _, .var i, Γ => Γ.type? i
  | _, .vertex _, _ => some .base
  | _, .point (F := F) (v := v) _, _ => some (.fam F (.vertex v))
  | _, .edge (v := v) (w := w) _, _ => some (.id .base (.vertex v) (.vertex w))
  | _, .rel (v := v) (w := w) p q, _ => if r v w p q then
      some (.id (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S q)) else none
  | _, .over (F := F) (v := v) (w := w) e x y, _ => if S.Over e x y then
      some (.id (.fam F (.vertex w))
        (Tm.transport (.fam F (.var 0)) (.vertex v) (.vertex w) (.edge e) (.point x))
        (.point y)) else none
  | _, .refl a, Γ => (infer a Γ).bind fun A => some (.id A a a)
  | _, .pair B a b, Γ => (infer a Γ).bind fun A =>
      if infer B (A :: Γ) = some .base ∧ infer b Γ = some (B.subst (inst a)) then some (.sig A B)
      else none
  | _, .fst s, Γ => (infer s Γ).bind fun
      | .sig A _ => some A
      | _ => none
  | _, .snd s, Γ => (infer s Γ).bind fun
      | .sig _ B => some (B.subst (inst (.fst s)))
      | _ => none
  | _, .J C a d b p, Γ => (infer p Γ).bind fun
      | .id A a' b' =>
          if (a' = a ∧ b' = b) ∧ infer C (pathCtx Γ A a) = some .base ∧
            infer d Γ = some (C.subst (inst₂ a (.refl a))) then some (C.subst (inst₂ b p)) else none
      | _ => none
  | _, .fstBeta B a b, Γ => (infer a Γ).bind fun A =>
      if infer B (A :: Γ) = some .base ∧ infer b Γ = some (B.subst (inst a)) then
        some (.id A (.fst (.pair B a b)) a) else none
  | _, .sndBeta B a b, Γ => (infer a Γ).bind fun A =>
      if infer B (A :: Γ) = some .base ∧ infer b Γ = some (B.subst (inst a)) then
        some (.id (B.subst (inst a))
          (Tm.transport B (.fst (.pair B a b)) a (.fstBeta B a b) (.snd (.pair B a b))) b) else none
  | _, .pairEta A B s, Γ => if infer s Γ = some (.sig A B) then
      some (.id (.sig A B) (.pair B (.fst s) (.snd s)) s) else none
  | _, .jBeta C a d, Γ => (infer a Γ).bind fun A =>
      if infer C (pathCtx Γ A a) = some .base ∧ infer d Γ = some (C.subst (inst₂ a (.refl a))) then
        some (.id (C.subst (inst₂ a (.refl a))) (.J C a d a (.refl a)) d) else none
  | _, .fnExtRefl A B f, Γ => if S.ExtRefl ∧ infer f Γ = some (.pi A B) then
      some (.id (.id (.pi A B) f f) (.fnExt A B f f (Tm.reflFam A B f)) (.refl f)) else none
  | _, .triangle A X B h s, Γ =>
      if (S.Triangle ∧ S.Observes A B X h) ∧ infer s Γ = some (.sig A B) ∧
        infer X Γ = some .base ∧ infer h (B :: A :: Γ) = some X.wk.wk then
        some (.id (.id X (Tm.at₂ h (.fst (Tm.eta B s)) (.snd (Tm.eta B s)))
          (Tm.at₂ h (.fst s) (.snd s))) (Tm.obsEta A X B h s) (Tm.obsBeta X B h s)) else none
  | _, .lam A B b, Γ =>
      if S.Functions ∧ infer A Γ = some .base ∧ infer b (A :: Γ) = some B then some (.pi A B)
      else none
  | _, .app f a, Γ => (infer f Γ).bind fun
      | .pi A B => if infer a Γ = some A then some (B.subst (inst a)) else none
      | _ => none
  | _, .lamBeta b a, Γ => (infer a Γ).bind fun A => (infer b (A :: Γ)).bind fun B =>
      if S.Functions then some (.id (B.subst (inst a)) (.app (.lam A B b) a) (b.subst (inst a)))
      else none
  | _, .fnExt A B f f' h, Γ =>
      if infer f Γ = some (.pi A B) ∧ infer f' Γ = some (.pi A B) ∧
        infer h Γ = some (.pi A (Ty.valuePath B f f')) then some (.id (.pi A B) f f') else none
  | _, .fnExtBeta A B f f' h a, Γ =>
      if S.ExtBeta ∧ infer f Γ = some (.pi A B) ∧ infer f' Γ = some (.pi A B) ∧
        infer h Γ = some (.pi A (Ty.valuePath B f f')) ∧ infer a Γ = some A then
        some (.id (.id (B.subst (inst a)) (.app f a) (.app f' a))
          (Tm.valueAt B f f' (.fnExt A B f f' h) a) (.app h a)) else none
  | _, .fnExtEta A B f f' p, Γ =>
      if (S.ExtBeta ∧ S.ExtEta) ∧ infer p Γ = some (.id (.pi A B) f f') then
        some (.id (.id (.pi A B) f f') (.fnExt A B f f' (Tm.values A B f f' p)) p) else none
  | _, .fnExtTriangle A B f f' p a, Γ =>
      if (S.ExtBeta ∧ S.ExtEta ∧ S.ExtTriangle) ∧ infer p Γ = some (.id (.pi A B) f f') ∧
        infer a Γ = some A then
        some (.id (.id (.id (B.subst (inst a)) (.app f a) (.app f' a))
          (Tm.valueAt B f f' (.fnExt A B f f' (Tm.values A B f f' p)) a)
          (Tm.valueAt B f f' p a)) (Tm.extEta A B f f' p a) (Tm.extEtaBeta A B f f' p a)) else none
  | _, .fnExtReflTriangle A B f a, Γ =>
      if (S.ExtBeta ∧ S.ExtRefl ∧ S.ExtReflTriangle) ∧ infer f Γ = some (.pi A B) ∧
        infer a Γ = some A then
        some (.id (Ty.valueRule A B f f (Tm.reflFam A B f) a)
          (.fnExtBeta A B f f (Tm.reflFam A B f) a) (Tm.valueRuleRefl A B f a)) else none
  | _, .code A, Γ => if (S.Universe ∧ A.HasCode) ∧ infer A Γ = some .base then some .univ else none
  | _, .pack A a, Γ =>
      if (S.Universe ∧ A.HasCode) ∧ infer a Γ = some A then some (.el (.code A)) else none
  | _, .unpack A x, Γ =>
      if (S.Universe ∧ A.HasCode) ∧ infer A Γ = some .base ∧ infer x Γ = some (.el (.code A)) then
        some A else none
  | _, .unpackPack A a, Γ => if (S.Universe ∧ A.HasCode) ∧ infer a Γ = some A then
      some (.id A (.unpack A (.pack A a)) a) else none
  | _, .packUnpack A x, Γ =>
      if (S.Universe ∧ A.HasCode) ∧ infer A Γ = some .base ∧ infer x Γ = some (.el (.code A)) then
        some (.id (.el (.code A)) (.pack A (.unpack A x)) x) else none
  | _, .codeTriangle A x, Γ =>
      if (S.Universe ∧ S.CodeTriangle ∧ A.HasCode) ∧ infer A Γ = some .base ∧
        infer x Γ = some (.el (.code A)) then
        some (.id (.id A (.unpack A (.pack A (.unpack A x))) (.unpack A x)) (Tm.unpackEta A x)
          (.unpackPack A (.unpack A x))) else none
  | _, .ua a b f g h h', Γ =>
      if (S.Universe ∧ S.Functions) ∧ infer a Γ = some .univ ∧ infer b Γ = some .univ ∧
        infer f Γ = some (.maps a b) ∧ infer g Γ = some (.maps b a) ∧
        infer h Γ = some (.retract a f g) ∧ infer h' Γ = some (.retract b g f) then
        some (.id .univ a b) else none
  | _, .uaBeta a b f g h h' x, Γ =>
      if (S.Universe ∧ S.Functions) ∧ infer a Γ = some .univ ∧ infer b Γ = some .univ ∧
        infer f Γ = some (.maps a b) ∧ infer g Γ = some (.maps b a) ∧
        infer h Γ = some (.retract a f g) ∧ infer h' Γ = some (.retract b g f) ∧
        infer x Γ = some (.el a) then
        some (.id (.el b) (Tm.transport (.el (.var 0)) a b (.ua a b f g h h') x) (.app f x))
      else none
  | _, .isSet p q, Γ => (infer p Γ).bind fun
      | .id A a b => if (S.Sets ∧ A.HasCode) ∧ infer q Γ = some (.id A a b) then
          some (.id (.id A a b) p q) else none
      | _ => none
  | _, .zero, _ => if S.Numbers then some .nat else none
  | _, .succ n, Γ => if infer n Γ = some .nat then some .nat else none
  | _, .natRec C z s n, Γ =>
      if S.Numbers ∧ infer C (.nat :: Γ) = some .base ∧ infer z Γ = some (C.subst (inst .zero)) ∧
        infer s (C :: .nat :: Γ) = some (Ty.atSucc C) ∧ infer n Γ = some .nat then
        some (C.subst (inst n)) else none
  | _, .zeroBeta C z s, Γ =>
      if S.Numbers ∧ infer C (.nat :: Γ) = some .base ∧ infer z Γ = some (C.subst (inst .zero)) ∧
        infer s (C :: .nat :: Γ) = some (Ty.atSucc C) then
        some (.id (C.subst (inst .zero)) (.natRec C z s .zero) z) else none
  | _, .succBeta C z s n, Γ =>
      if S.Numbers ∧ infer C (.nat :: Γ) = some .base ∧ infer z Γ = some (C.subst (inst .zero)) ∧
        infer s (C :: .nat :: Γ) = some (Ty.atSucc C) ∧ infer n Γ = some .nat then
        some (.id (C.subst (inst (.succ n))) (.natRec C z s (.succ n))
          (s.subst (inst₂ n (.natRec C z s n)))) else none
  | _, .split A B C c s, Γ =>
      if S.Split ∧ infer s Γ = some (.sig A B) ∧ infer C (.sig A B :: Γ) = some .base ∧
        infer c (B :: A :: Γ) = some (C.atPair B) then some (C.subst (inst s)) else none
  | _, .splitBeta A B C c a b, Γ =>
      if S.Split ∧ infer a Γ = some A ∧ infer B (A :: Γ) = some .base ∧
        infer C (.sig A B :: Γ) = some .base ∧ infer c (B :: A :: Γ) = some (C.atPair B) ∧
        infer b Γ = some (B.subst (inst a)) then
        some (.id (C.subst (inst (.pair B a b))) (.split A B C c (.pair B a b))
          (c.subst (inst₂ a b))) else none

/-! ## The test finds every derivable judgement -/

variable {R : Relations G} {r} (hr : ∀ v w p q, r v w p q = true ↔ R v w p q)

/-- What the test should return for a judgement. -/
private abbrev Found (r : ∀ v w : G.Vertex, BasePath G v w → BasePath G v w → Bool) :
    Judgement S → Prop
  | ctx _ => True
  | ty Γ A => infer r A Γ = some .base
  | tm Γ a A => infer r a Γ = some A

include hr

private theorem found {j : Judgement S} (h : Derivable R j) : Found r j := by
  induction h with
  | nil | cons => trivial
  | var _ l => exact Ctx.type?_iff.2 l
  | rel _ h => exact if_pos ((hr _ _ _ _).2 h)
  | _ => first
    | exact if_pos (by simp only [and_self, *])
    | change Option.bind _ _ = _
      simp only [Option.bind_some, and_self, if_true, *]
    | rfl

omit hr

/-! ## The test is right -/

private theorem of_bind {X Y : Type u} {x : Option X} {f : X → Option Y} {y : Y}
    (h : x.bind f = some y) : ∃ z, x = some z ∧ f z = some y := by
  cases x with
  | none => cases h
  | some z => exact ⟨z, rfl, h⟩

private theorem of_if {X : Type u} {c : Prop} [Decidable c] {x y : X}
    (h : (if c then some x else none) = some y) : c ∧ x = y := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact ⟨hc, Option.some.inj h⟩
  · rw [if_neg hc] at h; cases h

/-- What an answer of the test says about an expression. -/
private def Right (R : Relations G) (Γ : Ctx S) : {k : Kind} → Exp S k → Ty S → Prop
  | .ty, A, _ => Derivable R (ty Γ A)
  | .tm, a, A => Derivable R (tm Γ a A)

include hr in
private theorem right {k : Kind} (t : Exp S k) : ∀ {Γ : Ctx S} {T : Ty S}, Derivable R (ctx Γ) →
    infer r t Γ = some T → Right R Γ t T := by
  induction t with
  | base => exact fun hΓ _ => .base hΓ
  | fam F a ia => exact fun hΓ h => .fam F (ia hΓ (of_if h).1)
  | sig A B iA iB =>
      intro Γ T hΓ h
      obtain ⟨⟨hA, hB⟩, -⟩ := of_if h
      have hA := iA hΓ hA
      exact .sig hA (iB (hΓ.cons hA) hB)
  | id A a b iA ia ib =>
      intro Γ T hΓ h
      obtain ⟨⟨hA, ha, hb⟩, -⟩ := of_if h
      exact .id (iA hΓ hA) (ia hΓ ha) (ib hΓ hb)
  | pi A B iA iB =>
      intro Γ T hΓ h
      obtain ⟨⟨hF, hA, hB⟩, -⟩ := of_if h
      have hA := iA hΓ hA
      exact .pi hF hA (iB (hΓ.cons hA) hB)
  | univ => exact fun hΓ h => .univ (of_if h).1 hΓ
  | el a ia => exact fun hΓ h => .el (of_if h).1.1 (ia hΓ (of_if h).1.2)
  | nat => exact fun hΓ h => .nat (of_if h).1 hΓ
  | var i => exact fun hΓ h => .var hΓ (Ctx.type?_iff.1 h)
  | vertex v => intro Γ T hΓ h; cases h; exact .vertex v hΓ
  | point x => intro Γ T hΓ h; cases h; exact .point x hΓ
  | edge e => intro Γ T hΓ h; cases h; exact .edge e hΓ
  | rel p q => intro Γ T hΓ h; obtain ⟨hR, rfl⟩ := of_if h; exact .rel hΓ ((hr _ _ _ _).1 hR)
  | over e x y => intro Γ T hΓ h; obtain ⟨hO, rfl⟩ := of_if h; exact .over hΓ hO
  | refl a ia =>
      intro Γ T hΓ h
      obtain ⟨A, ha, h⟩ := of_bind h
      cases h
      have ha := ia hΓ ha
      exact .refl ha.regular.2 ha
  | pair B a b iB ia ib =>
      intro Γ T hΓ h
      obtain ⟨A, ha, h⟩ := of_bind h
      obtain ⟨⟨hB, hb⟩, rfl⟩ := of_if h
      have ha := ia hΓ ha
      have hA := ha.regular.2
      exact .pair hA (iB (hΓ.cons hA) hB) ha (ib hΓ hb)
  | fst s is =>
      intro Γ T hΓ h
      obtain ⟨A, hs, h⟩ := of_bind h
      split at h <;> cases h
      have hs := is hΓ hs
      obtain ⟨hA, hB⟩ := hs.regular.2.sig_inv
      exact .fst hA hB hs
  | snd s is =>
      intro Γ T hΓ h
      obtain ⟨A, hs, h⟩ := of_bind h
      split at h <;> cases h
      have hs := is hΓ hs
      obtain ⟨hA, hB⟩ := hs.regular.2.sig_inv
      exact .snd hA hB hs
  | J C a d b p iC ia id ib ip =>
      intro Γ T hΓ h
      obtain ⟨X, hp, h⟩ := of_bind h
      split at h
      · obtain ⟨⟨⟨rfl, rfl⟩, hC, hd⟩, rfl⟩ := of_if h
        have hp := ip hΓ hp
        obtain ⟨hA, ha, hb⟩ := hp.regular.2.id_inv
        exact .J hA ha hb hp (iC (.pathCtx hΓ hA ha) hC) (id hΓ hd)
      · cases h
  | fstBeta B a b iB ia ib =>
      intro Γ T hΓ h
      obtain ⟨A, ha, h⟩ := of_bind h
      obtain ⟨⟨hB, hb⟩, rfl⟩ := of_if h
      have ha := ia hΓ ha
      have hA := ha.regular.2
      exact .fstBeta hA (iB (hΓ.cons hA) hB) ha (ib hΓ hb)
  | sndBeta B a b iB ia ib =>
      intro Γ T hΓ h
      obtain ⟨A, ha, h⟩ := of_bind h
      obtain ⟨⟨hB, hb⟩, rfl⟩ := of_if h
      have ha := ia hΓ ha
      have hA := ha.regular.2
      exact .sndBeta hA (iB (hΓ.cons hA) hB) ha (ib hΓ hb)
  | pairEta A B s _ _ is =>
      intro Γ T hΓ h
      obtain ⟨hs, rfl⟩ := of_if h
      have hs := is hΓ hs
      obtain ⟨hA, hB⟩ := hs.regular.2.sig_inv
      exact .pairEta hA hB hs
  | jBeta C a d iC ia id =>
      intro Γ T hΓ h
      obtain ⟨A, ha, h⟩ := of_bind h
      obtain ⟨⟨hC, hd⟩, rfl⟩ := of_if h
      have ha := ia hΓ ha
      have hA := ha.regular.2
      exact .jBeta hA ha (iC (.pathCtx hΓ hA ha) hC) (id hΓ hd)
  | fnExtRefl A B f _ _ jf =>
      intro Γ T hΓ h
      obtain ⟨⟨hE, hf⟩, rfl⟩ := of_if h
      have hf : World.Has ⟨Γ, hΓ⟩ f (.pi A B) := jf hΓ hf
      obtain ⟨hF, hA, hB⟩ := hf.regular.2.pi_inv
      exact .fnExtRefl hF hE hA hB hf (hf.fnExt₁ hf hf.reflFam) (.refl hf.regular.2 hf)
  | triangle A X B h s _ iX _ jh is =>
      intro Γ T hΓ e
      obtain ⟨⟨⟨hT, o⟩, hs, hX, hh⟩, rfl⟩ := of_if e
      have hs := is hΓ hs
      obtain ⟨hA, hB⟩ := hs.regular.2.sig_inv
      have hX := iX hΓ hX
      have hh := jh ((hΓ.cons hA).cons hB) hh
      exact .triangle hT o hA hB hs hX hh (.obsEta hΓ hA hB hh hX hs) (.obsBeta hΓ hA hB hh hX hs)
  | lam A B b iA _ ib =>
      intro Γ T hΓ h
      obtain ⟨⟨hF, hA, hb⟩, rfl⟩ := of_if h
      have hA := iA hΓ hA
      have hb := ib (hΓ.cons hA) hb
      exact .lam hF hA hb.regular.2 hb
  | app f a jf ia =>
      intro Γ T hΓ h
      obtain ⟨X, hf, h⟩ := of_bind h
      split at h
      · obtain ⟨ha, rfl⟩ := of_if h
        have hf := jf hΓ hf
        obtain ⟨hF, hA, hB⟩ := hf.regular.2.pi_inv
        exact .app hF hA hB hf (ia hΓ ha)
      · cases h
  | lamBeta b a ib ia =>
      intro Γ T hΓ h
      obtain ⟨A, ha, h⟩ := of_bind h
      obtain ⟨B, hb, h⟩ := of_bind h
      obtain ⟨hF, rfl⟩ := of_if h
      have ha := ia hΓ ha
      have hb := ib (hΓ.cons ha.regular.2) hb
      exact .lamBeta hF ha.regular.2 hb.regular.2 hb ha
  | fnExt A B f f' h _ _ jf jf' jh =>
      intro Γ T hΓ e
      obtain ⟨⟨hf, hf', hh⟩, rfl⟩ := of_if e
      have hf := jf hΓ hf
      obtain ⟨hF, hA, hB⟩ := hf.regular.2.pi_inv
      exact .fnExt hF hA hB hf (jf' hΓ hf') (jh hΓ hh)
  | fnExtBeta A B f f' h a _ _ jf jf' jh ia =>
      intro Γ T hΓ e
      obtain ⟨⟨hE, hf, hf', hh, ha⟩, rfl⟩ := of_if e
      exact fnExtBeta_ok hE hΓ (jf hΓ hf) (jf' hΓ hf') (jh hΓ hh) (ia hΓ ha)
  | fnExtEta A B f f' p _ _ _ _ ip =>
      intro Γ T hΓ h
      obtain ⟨⟨⟨hE, hE'⟩, hp⟩, rfl⟩ := of_if h
      have hp : World.Has ⟨Γ, hΓ⟩ p (.id (.pi A B) f f') := ip hΓ hp
      obtain ⟨hP, hf, hf'⟩ := hp.regular.2.id_inv
      obtain ⟨hF, hA, hB⟩ := hP.pi_inv
      exact .fnExtEta hF hE hE' hA hB hf hf' hp hp.valueVar
  | fnExtTriangle A B f f' p a _ _ _ _ ip ia =>
      intro Γ T hΓ h
      obtain ⟨⟨⟨hE, hE', hT⟩, hp, ha⟩, rfl⟩ := of_if h
      have hp : World.Has ⟨Γ, hΓ⟩ p (.id (.pi A B) f f') := ip hΓ hp
      have ha : World.Has ⟨Γ, hΓ⟩ a A := ia hΓ ha
      obtain ⟨hP, hf, hf'⟩ := hp.regular.2.id_inv
      obtain ⟨hF, hA, hB⟩ := hP.pi_inv
      exact .fnExtTriangle hF hE hE' hT hA hB hf hf' hp ha (hp.extEta hE hE' ha)
        (hp.extEtaBeta hE ha)
  | fnExtReflTriangle A B f a _ _ jf ia =>
      intro Γ T hΓ h
      obtain ⟨⟨⟨hE, hE', hT⟩, hf, ha⟩, rfl⟩ := of_if h
      have hf : World.Has ⟨Γ, hΓ⟩ f (.pi A B) := jf hΓ hf
      have ha : World.Has ⟨Γ, hΓ⟩ a A := ia hΓ ha
      obtain ⟨hF, hA, hB⟩ := hf.regular.2.pi_inv
      exact .fnExtReflTriangle hF hE hE' hT hA hB hf ha
        (fnExtBeta_ok hE hΓ hf hf hf.reflFam ha) (hf.valueRuleRefl hE' ha)
  | code A iA =>
      intro Γ T hΓ h
      obtain ⟨⟨⟨hU, hc⟩, hA⟩, rfl⟩ := of_if h
      exact .code hU hc (iA hΓ hA)
  | pack A a _ ia =>
      intro Γ T hΓ h
      obtain ⟨⟨⟨hU, hc⟩, ha⟩, rfl⟩ := of_if h
      have ha := ia hΓ ha
      exact .pack hU hc ha.regular.2 ha
  | unpack A x iA ix =>
      intro Γ T hΓ h
      obtain ⟨⟨⟨hU, hc⟩, hA, hx⟩, rfl⟩ := of_if h
      exact .unpack hU hc (iA hΓ hA) (ix hΓ hx)
  | unpackPack A a _ ia =>
      intro Γ T hΓ h
      obtain ⟨⟨⟨hU, hc⟩, ha⟩, rfl⟩ := of_if h
      have ha := ia hΓ ha
      exact .unpackPack hU hc ha.regular.2 ha
  | packUnpack A x iA ix =>
      intro Γ T hΓ h
      obtain ⟨⟨⟨hU, hc⟩, hA, hx⟩, rfl⟩ := of_if h
      exact .packUnpack hU hc (iA hΓ hA) (ix hΓ hx)
  | codeTriangle A x iA ix =>
      intro Γ T hΓ h
      obtain ⟨⟨⟨hU, hT, hc⟩, hA, hx⟩, rfl⟩ := of_if h
      have hA := iA hΓ hA
      have hx := ix hΓ hx
      exact .codeTriangle hU hT hc hA hx (World.Has.unpackEta (Δ := ⟨Γ, hΓ⟩) hU hc hA hx)
        (.unpackPack hU hc hA (.unpack hU hc hA hx))
  | ua a b f g h h' ia ib jf ig jh jh' =>
      intro Γ T hΓ e
      obtain ⟨⟨⟨hU, hF⟩, ha, hb, hf, hg, hh, hh'⟩, rfl⟩ := of_if e
      exact .ua hU hF (ia hΓ ha) (ib hΓ hb) (jf hΓ hf) (ig hΓ hg) (jh hΓ hh) (jh' hΓ hh')
  | uaBeta a b f g h h' x ia ib jf ig jh jh' ix =>
      intro Γ T hΓ e
      obtain ⟨⟨⟨hU, hF⟩, ha, hb, hf, hg, hh, hh', hx⟩, rfl⟩ := of_if e
      exact .uaBeta hU hF (ia hΓ ha) (ib hΓ hb) (jf hΓ hf) (ig hΓ hg) (jh hΓ hh) (jh' hΓ hh')
        (ix hΓ hx)
  | isSet p q ip iq =>
      intro Γ T hΓ h
      obtain ⟨X, hp, h⟩ := of_bind h
      split at h
      · obtain ⟨⟨⟨hS, hc⟩, hq⟩, rfl⟩ := of_if h
        have hp := ip hΓ hp
        exact .isSet hS hc hp.regular.2.id_inv.1 hp (iq hΓ hq)
      · cases h
  | zero => intro Γ T hΓ h; obtain ⟨hN, rfl⟩ := of_if h; exact .zero hN hΓ
  | succ n jn =>
      intro Γ T hΓ h
      obtain ⟨hn, rfl⟩ := of_if h
      have hn := jn hΓ hn
      exact .succ hn.regular.2.nat_inv hn
  | natRec C z s n iC iz is jn =>
      intro Γ T hΓ h
      obtain ⟨⟨hN, hC, hz, hs, hn⟩, rfl⟩ := of_if h
      have hc := hΓ.cons (.nat hN hΓ)
      have hC := iC hc hC
      exact .natRec hN hC (iz hΓ hz) (is (hc.cons hC) hs) (jn hΓ hn)
  | zeroBeta C z s iC iz is =>
      intro Γ T hΓ h
      obtain ⟨⟨hN, hC, hz, hs⟩, rfl⟩ := of_if h
      have hc := hΓ.cons (.nat hN hΓ)
      have hC := iC hc hC
      exact .zeroBeta hN hC (iz hΓ hz) (is (hc.cons hC) hs)
  | succBeta C z s n iC iz is jn =>
      intro Γ T hΓ h
      obtain ⟨⟨hN, hC, hz, hs, hn⟩, rfl⟩ := of_if h
      have hc := hΓ.cons (.nat hN hΓ)
      have hC := iC hc hC
      exact .succBeta hN hC (iz hΓ hz) (is (hc.cons hC) hs) (jn hΓ hn)
  | split A B C c s _ _ iC ic is =>
      intro Γ T hΓ h
      obtain ⟨⟨hS, hs, hC, hc⟩, rfl⟩ := of_if h
      have hs := is hΓ hs
      obtain ⟨hA, hB⟩ := hs.regular.2.sig_inv
      exact .split hS hA hB (iC (hΓ.cons hs.regular.2) hC) (ic ((hΓ.cons hA).cons hB) hc) hs
  | splitBeta A B C c a b _ iB iC ic ia ib =>
      intro Γ T hΓ h
      obtain ⟨⟨hS, ha, hB, hC, hc, hb⟩, rfl⟩ := of_if h
      have ha := ia hΓ ha
      have hA := ha.regular.2
      have hB := iB (hΓ.cons hA) hB
      exact .splitBeta hS hA hB (iC (hΓ.cons (.sig hA hB)) hC) (ic ((hΓ.cons hA).cons hB) hc) ha
        (ib hΓ hb)

include hr

/-- **The test is exact for terms.**  In a well formed context it finds the type of `a` if there is
one, and otherwise nothing. -/
theorem infer_iff_tm {Γ : Ctx S} {a : Tm S} {A : Ty S} (hΓ : Derivable R (ctx Γ)) :
    infer r a Γ = some A ↔ Derivable R (tm Γ a A) := ⟨right hr a hΓ, found hr⟩

/-- **The test is exact for types**, in a well formed context. -/
theorem infer_iff_ty {Γ : Ctx S} {A : Ty S} (hΓ : Derivable R (ctx Γ)) :
    infer r A Γ = some .base ↔ Derivable R (ty Γ A) := ⟨right hr A hΓ, found hr⟩

end Exp

/-! ## Typing is decidable -/

section Decidable

variable {R : Relations G} [∀ v w p q, Decidable (R v w p q)]

private theorem test_iff (v w : G.Vertex) (p q : BasePath G v w) :
    decide (R v w p q) = true ↔ R v w p q := decide_eq_true_iff

private def decidableCtx : (Γ : Ctx S) → Decidable (Derivable R (ctx Γ))
  | [] => isTrue .nil
  | A :: Γ => match decidableCtx Γ with
    | isFalse h => isFalse fun h' => by cases h' with | cons hΓ _ => exact h hΓ
    | isTrue h => decidable_of_iff _ <|
        (Exp.infer_iff_ty (A := A) test_iff h).trans
          ⟨h.cons, fun h' => by cases h' with | cons _ hA => exact hA⟩

/-- **Typing is decidable**: for each judgement it can be computed whether it is derivable. -/
instance : (j : Judgement S) → Decidable (Derivable R j)
  | ctx Γ => decidableCtx Γ
  | ty Γ A => match decidableCtx (R := R) Γ with
    | isFalse h => isFalse fun h' => h h'.ctx_of_ty
    | isTrue h => decidable_of_iff _ (Exp.infer_iff_ty (A := A) test_iff h)
  | tm Γ a A => match decidableCtx (R := R) Γ with
    | isFalse h => isFalse fun h' => h h'.regular.1
    | isTrue h => decidable_of_iff _ (Exp.infer_iff_tm (a := a) (A := A) test_iff h)

end Decidable

end ComputationalPaths.DependentPath
