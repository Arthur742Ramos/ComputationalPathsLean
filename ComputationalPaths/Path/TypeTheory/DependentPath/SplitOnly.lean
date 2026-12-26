/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.SplitProjectionsTyping

/-!
# The calculus without projections

`SplitOnly.Derivable` gives the judgements of the calculus in which pairs have an elimination rule
with one computation path, and no projections.  Its rules are those of `Derivable`, without the two
projections, their computations, the eta step and the triangle rule, and with `split` and
`splitBeta`.  It uses the terms of the same syntax, but only those without projections
(`Exp.NoProj`).

* `SplitOnly.Derivable.toDerivable`: each judgement holds in the calculus with projections, if that
  has the elimination rule of pairs too.
* `SplitOnly.Derivable.of_noProj`: a judgement of that calculus about a term and a context without
  projections holds without projections.  So the calculus with projections adds no judgements about
  such terms, and all facts about substitution and paths carry over.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {k : Kind}

/-! ## Expressions without projections -/

/-- The expression has no projection, no computation of a projection, no eta step and no path of the
triangle rule. -/
def Exp.NoProj : {k : Kind} → Exp S k → Prop
  | _, fst _ | _, snd _ | _, fstBeta _ _ _ | _, sndBeta _ _ _ | _, pairEta _ _ _
  | _, triangle _ _ _ _ _ => False
  | _, base | _, var _ | _, vertex _ | _, point _ | _, edge _ | _, rel _ _ | _, over _ _ _
  | _, univ | _, nat | _, zero => True
  | _, fam _ a | _, refl a | _, el a | _, code a | _, succ a => a.NoProj
  | _, sig A B | _, pi A B => A.NoProj ∧ B.NoProj
  | _, id A a b | _, pair A a b | _, jBeta A a b | _, fnExtRefl A a b | _, lam A a b =>
      A.NoProj ∧ a.NoProj ∧ b.NoProj
  | _, app a b | _, lamBeta a b | _, pack a b | _, unpack a b | _, unpackPack a b
  | _, packUnpack a b | _, codeTriangle a b | _, isSet a b => a.NoProj ∧ b.NoProj
  | _, J C a d b p | _, fnExt C a d b p | _, fnExtEta C a d b p | _, split C a d b p =>
      C.NoProj ∧ a.NoProj ∧ d.NoProj ∧ b.NoProj ∧ p.NoProj
  | _, fnExtBeta C a d b p q | _, fnExtTriangle C a d b p q | _, ua C a d b p q
  | _, splitBeta C a d b p q =>
      C.NoProj ∧ a.NoProj ∧ d.NoProj ∧ b.NoProj ∧ p.NoProj ∧ q.NoProj
  | _, uaBeta C a d b p q r =>
      C.NoProj ∧ a.NoProj ∧ d.NoProj ∧ b.NoProj ∧ p.NoProj ∧ q.NoProj ∧ r.NoProj
  | _, natRec C z s n | _, succBeta C z s n | _, fnExtReflTriangle C z s n =>
      C.NoProj ∧ z.NoProj ∧ s.NoProj ∧ n.NoProj
  | _, zeroBeta C z s => C.NoProj ∧ z.NoProj ∧ s.NoProj

namespace Exp

@[simp] theorem noProj_ren (t : Exp S k) (ρ : Nat → Nat) : (t.ren ρ).NoProj ↔ t.NoProj := by
  induction t generalizing ρ <;> simp_all [ren, NoProj]

@[simp] theorem noProj_wk (t : Exp S k) : t.wk.NoProj ↔ t.NoProj := t.noProj_ren _

theorem noProj_cons {a : Tm S} {σ : Nat → Tm S} (ha : a.NoProj) (h : ∀ i, (σ i).NoProj) :
    ∀ i, (cons a σ i).NoProj
  | 0 => ha
  | i + 1 => h i

theorem noProj_lift {σ : Nat → Tm S} (h : ∀ i, (σ i).NoProj) : ∀ i, (lift σ i).NoProj :=
  noProj_cons trivial fun i => (noProj_wk _).2 (h i)

theorem NoProj.subst {t : Exp S k} (ht : t.NoProj) {σ : Nat → Tm S} (h : ∀ i, (σ i).NoProj) :
    (t.subst σ).NoProj := by
  induction t generalizing σ with
  | var i => exact h i
  | _ =>
    have h₁ := noProj_lift h
    have h₂ := noProj_lift h₁
    simp_all [Exp.subst, NoProj]

@[simp] theorem NoProj.inst {t : Exp S k} {a : Tm S} (ht : t.NoProj) (ha : a.NoProj) :
    (t.subst (inst a)).NoProj := ht.subst (noProj_cons ha fun _ => trivial)

@[simp] theorem NoProj.inst₂ {t : Exp S k} {a b : Tm S} (ht : t.NoProj) (ha : a.NoProj)
    (hb : b.NoProj) : (t.subst (inst₂ a b)).NoProj :=
  ht.subst (noProj_cons hb (noProj_cons ha fun _ => trivial))

@[simp] theorem NoProj.shift₂ {t : Exp S k} {a : Tm S} (ht : t.NoProj) (ha : a.NoProj) :
    (t.subst (cons a fun i => .var (i + 2))).NoProj := ht.subst (noProj_cons ha fun _ => trivial)

end Exp

section Terms

variable {A B X : Ty S} {a b c f h p q s x : Tm S}

open Exp

@[simp] theorem Tm.noProj_transport (hB : B.NoProj) (ha : a.NoProj) (hb : b.NoProj) (hp : p.NoProj)
    (hx : x.NoProj) : (Tm.transport B a b p x).NoProj := by simp [Tm.transport, NoProj, *]

@[simp] theorem Tm.noProj_symm (hA : A.NoProj) (ha : a.NoProj) (hb : b.NoProj) (hp : p.NoProj) :
    (Tm.symm A a b p).NoProj := by simp [Tm.symm, NoProj, *]

@[simp] theorem Tm.noProj_trans (hA : A.NoProj) (ha : a.NoProj) (hb : b.NoProj) (hc : c.NoProj)
    (hp : p.NoProj) (hq : q.NoProj) : (Tm.trans A a b c p q).NoProj := by
  simp [Tm.trans, NoProj, *]

@[simp] theorem Tm.noProj_map (hX : X.NoProj) (hc : c.NoProj) (ha : a.NoProj) (hb : b.NoProj)
    (hp : p.NoProj) : (Tm.map X c a b p).NoProj := by
  have h : (c.subst (inst₂ a (.refl a))).NoProj := hc.inst₂ ha ha
  simp [Tm.map, NoProj, *]

@[simp] theorem noProj_quote {v w : G.Vertex} (p : BasePath G v w) : (quote S p).NoProj := by
  induction p with
  | edge | refl => trivial
  | symm p ih => exact Tm.noProj_symm trivial trivial trivial ih
  | trans p q ih ih' => exact Tm.noProj_trans trivial trivial trivial trivial ih ih'

@[simp] theorem Tm.noProj_reflFam (hA : A.NoProj) (hB : B.NoProj) (hf : f.NoProj) :
    (Tm.reflFam A B f).NoProj := by simp [Tm.reflFam, NoProj, *]

@[simp] theorem Tm.noProj_valueAt (hB : B.NoProj) (hf : f.NoProj) (hh : h.NoProj) (hp : p.NoProj)
    (ha : a.NoProj) : (Tm.valueAt B f h p a).NoProj :=
  Tm.noProj_map (hB.inst ha) ⟨trivial, by simpa using ha⟩ hf hh hp

theorem Tm.noProj_fnExtBeta_refl (hA : A.NoProj) (hB : B.NoProj) (hf : f.NoProj) (ha : a.NoProj) :
    (Exp.fnExtBeta A B f f (Tm.reflFam A B f) a).NoProj :=
  ⟨hA, hB, hf, hf, Tm.noProj_reflFam hA hB hf, ha⟩

theorem Tm.noProj_valueRuleRefl (hA : A.NoProj) (hB : B.NoProj) (hf : f.NoProj) (ha : a.NoProj) :
    (Tm.valueRuleRefl A B f a).NoProj := by
  have hr := Tm.noProj_reflFam hA hB hf
  have hv : ∀ {q : Tm S}, q.NoProj → (Tm.valueAt B f f q a).NoProj := fun hq =>
    Tm.noProj_valueAt hB hf hf hq ha
  have hP : (Ty.pathsAt B f f a).NoProj := ⟨hB.inst ha, ⟨hf, ha⟩, hf, ha⟩
  have hE : (Exp.fnExt A B f f (Tm.reflFam A B f)).NoProj := ⟨hA, hB, hf, hf, hr⟩
  refine Tm.noProj_trans hP (hv hE) (hv hf) ⟨hr, ha⟩ ?_ (Tm.noProj_trans hP (hv hf) ⟨hf, ha⟩
    ⟨hr, ha⟩ ⟨⟨?_, ?_, trivial, ?_⟩, hf, hf, ha⟩ (Tm.noProj_symm hP ⟨hr, ha⟩ ⟨hf, ha⟩
      ⟨⟨?_, trivial⟩, ha⟩))
  · exact Tm.noProj_map hP (Tm.noProj_valueAt (by simpa using hB) (by simpa using hf)
      (by simpa using hf) trivial (by simpa using ha)) hE hf ⟨hA, hB, hf⟩
  · simpa using hB.inst ha
  · simpa [NoProj] using And.intro hf ha
  · simpa using ha
  · simpa using hf

theorem Tm.noProj_values (hA : A.NoProj) (hB : B.NoProj) (hf : f.NoProj) (hh : h.NoProj)
    (hp : p.NoProj) : (Tm.values A B f h p).NoProj := by
  have h₁ : (Tm.valueVar B f h p).NoProj := Tm.noProj_valueAt (by simpa using hB)
    (by simpa using hf) (by simpa using hh) (by simpa using hp) trivial
  exact ⟨hA, ⟨hB, ⟨by simpa using hf, trivial⟩, by simpa using hh, trivial⟩, h₁⟩

theorem Tm.noProj_extEta (hA : A.NoProj) (hB : B.NoProj) (hf : f.NoProj) (hh : h.NoProj)
    (hp : p.NoProj) (ha : a.NoProj) : (Tm.extEta A B f h p a).NoProj :=
  Tm.noProj_map ⟨hB.inst ha, ⟨hf, ha⟩, hh, ha⟩ (Tm.noProj_valueAt (by simpa using hB)
    (by simpa using hf) (by simpa using hh) trivial (by simpa using ha))
    ⟨hA, hB, hf, hh, Tm.noProj_values hA hB hf hh hp⟩ hp ⟨hA, hB, hf, hh, hp⟩

theorem Tm.noProj_extEtaBeta (hA : A.NoProj) (hB : B.NoProj) (hf : f.NoProj) (hh : h.NoProj)
    (hp : p.NoProj) (ha : a.NoProj) : (Tm.extEtaBeta A B f h p a).NoProj :=
  have hv := Tm.noProj_values hA hB hf hh hp
  Tm.noProj_trans ⟨hB.inst ha, ⟨hf, ha⟩, hh, ha⟩
    (Tm.noProj_valueAt hB hf hh ⟨hA, hB, hf, hh, hv⟩ ha)
    ⟨hv, ha⟩ (Tm.noProj_valueAt hB hf hh hp ha) ⟨hA, hB, hf, hh, hv, ha⟩ ⟨hv.2.2, ha⟩

@[simp] theorem Tm.noProj_unpackEta (hA : A.NoProj) (hx : x.NoProj) :
    (Tm.unpackEta A x).NoProj :=
  Tm.noProj_map hA ⟨by simpa using hA, trivial⟩ ⟨hA, hA, hx⟩ hx ⟨hA, hx⟩

@[simp] theorem Ty.noProj_atSucc (hA : A.NoProj) : A.atSucc.NoProj :=
  hA.shift₂ trivial

@[simp] theorem Exp.noProj_atPair {t : Exp S k} (ht : t.NoProj) (hB : B.NoProj) :
    (t.atPair B).NoProj := ht.shift₂ ⟨by simpa using hB, trivial, trivial⟩

end Terms

/-! ### Expressions with one part -/

theorem Exp.noProj_fam {F : S.Sym} {a : Tm S} (h : a.NoProj) : (Exp.fam F a).NoProj := h
theorem Exp.noProj_refl {a : Tm S} (h : a.NoProj) : (Exp.refl a).NoProj := h
theorem Exp.noProj_el {a : Tm S} (h : a.NoProj) : (Exp.el a).NoProj := h
theorem Exp.noProj_code {A : Ty S} (h : A.NoProj) : (Exp.code A).NoProj := h
theorem Exp.noProj_succ {a : Tm S} (h : a.NoProj) : (Exp.succ a).NoProj := h

/-- Show that a term built from terms without projections has none, using the given lemmas for
the defined terms in it. -/
scoped syntax "no_proj" " [" term,* "]" : tactic
scoped macro_rules
  | `(tactic| no_proj [$ts,*]) => `(tactic| repeat' first
      | with_reducible assumption
      | exact fun i => trivial
      | rw [Exp.noProj_wk]
      | rw [Exp.noProj_ren]
      $[| with_reducible refine $ts:term]*
      | with_reducible refine Exp.noProj_fam ?_
      | with_reducible refine Exp.noProj_refl ?_
      | with_reducible refine Exp.noProj_el ?_
      | with_reducible refine Exp.noProj_code ?_
      | with_reducible refine Exp.noProj_succ ?_
      | with_reducible refine Tm.noProj_trans ?_ ?_ ?_ ?_ ?_ ?_
      | with_reducible refine Tm.noProj_symm ?_ ?_ ?_ ?_
      | with_reducible refine Tm.noProj_map ?_ ?_ ?_ ?_ ?_
      | with_reducible refine Tm.noProj_transport ?_ ?_ ?_ ?_ ?_
      | with_reducible refine Exp.NoProj.subst ?_ ?_
      | with_reducible refine Exp.noProj_lift ?_
      | with_reducible refine Exp.noProj_cons ?_ ?_
      | exact trivial
      | refine And.intro ?_ ?_)

/-- All types of the context are without projections. -/
def Ctx.NoProj (Γ : Ctx S) : Prop := ∀ A ∈ Γ, A.NoProj

@[simp] theorem Ctx.noProj_cons {Γ : Ctx S} {A : Ty S} :
    Ctx.NoProj (A :: Γ) ↔ A.NoProj ∧ Ctx.NoProj Γ := List.forall_mem_cons

theorem Lookup.noProj {Γ : Ctx S} {i : Nat} {A : Ty S} (l : Lookup Γ i A) (h : Ctx.NoProj Γ) :
    A.NoProj := by
  induction l with
  | zero => simp_all
  | succ _ ih => simp_all

namespace SplitOnly

/-- The derivable judgements over the base type presented by `G` and `R`, with the elimination rule
of pairs in place of the projections. -/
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
  -- identity types
  | refl {Γ : Ctx S} {A : Ty S} {a : Tm S} : Derivable R (ty Γ A) → Derivable R (tm Γ a A) →
      Derivable R (tm Γ (.refl a) (.id A a a))
  /-- **Path induction.** -/
  | J {Γ : Ctx S} {A C : Ty S} {a b d p : Tm S} : Derivable R (ty Γ A) →
      Derivable R (tm Γ a A) → Derivable R (tm Γ b A) → Derivable R (tm Γ p (.id A a b)) →
      Derivable R (ty (pathCtx Γ A a) C) → Derivable R (tm Γ d (C.subst (inst₂ a (.refl a)))) →
      Derivable R (tm Γ (.J C a d b p) (C.subst (inst₂ b p)))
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
  -- elimination of pairs
  /-- **Elimination of pairs.** -/
  | split {Γ : Ctx S} {A B C : Ty S} {c s : Tm S} : Derivable R (ty Γ A) →
      Derivable R (ty (A :: Γ) B) → Derivable R (ty (.sig A B :: Γ) C) →
      Derivable R (tm (B :: A :: Γ) c (C.atPair B)) → Derivable R (tm Γ s (.sig A B)) →
      Derivable R (tm Γ (.split A B C c s) (C.subst (inst s)))
  | splitBeta {Γ : Ctx S} {A B C : Ty S} {c a b : Tm S} : Derivable R (ty Γ A) →
      Derivable R (ty (A :: Γ) B) → Derivable R (ty (.sig A B :: Γ) C) →
      Derivable R (tm (B :: A :: Γ) c (C.atPair B)) → Derivable R (tm Γ a A) →
      Derivable R (tm Γ b (B.subst (inst a))) →
      Derivable R (tm Γ (.splitBeta A B C c a b) (.id (C.subst (inst (.pair B a b)))
        (.split A B C c (.pair B a b)) (c.subst (inst₂ a b))))

variable {R : Relations G}

/-- **The calculus with projections has all judgements of the one without**, if it has the
elimination rule of pairs too. -/
theorem Derivable.toDerivable (hP : S.Split) {j : Judgement S} (h : Derivable R j) :
    DependentPath.Derivable R j := by
  induction h with
  | nil => exact .nil
  | cons _ _ h0 h1 => exact .cons h0 h1
  | base _ h0 => exact .base h0
  | fam x0 _ h0 => exact .fam x0 h0
  | sig _ _ h0 h1 => exact .sig h0 h1
  | id _ _ _ h0 h1 h2 => exact .id h0 h1 h2
  | var _ t1 h0 => exact .var h0 t1
  | vertex x0 _ h0 => exact .vertex x0 h0
  | point x0 _ h0 => exact .point x0 h0
  | edge x0 _ h0 => exact .edge x0 h0
  | rel _ t1 h0 => exact .rel h0 t1
  | over _ t1 h0 => exact .over h0 t1
  | pair _ _ _ _ h0 h1 h2 h3 => exact .pair h0 h1 h2 h3
  | refl _ _ h0 h1 => exact .refl h0 h1
  | J _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => exact .J h0 h1 h2 h3 h4 h5
  | jBeta _ _ _ _ h0 h1 h2 h3 => exact .jBeta h0 h1 h2 h3
  | fnExtRefl t0 t1 _ _ _ _ _ h2 h3 h4 h5 h6 => exact .fnExtRefl t0 t1 h2 h3 h4 h5 h6
  | pi t0 _ _ h1 h2 => exact .pi t0 h1 h2
  | lam t0 _ _ _ h1 h2 h3 => exact .lam t0 h1 h2 h3
  | app t0 _ _ _ _ h1 h2 h3 h4 => exact .app t0 h1 h2 h3 h4
  | lamBeta t0 _ _ _ _ h1 h2 h3 h4 => exact .lamBeta t0 h1 h2 h3 h4
  | fnExt t0 _ _ _ _ _ h1 h2 h3 h4 h5 => exact .fnExt t0 h1 h2 h3 h4 h5
  | fnExtBeta t0 t1 _ _ _ _ _ _ _ _ h2 h3 h4 h5 h6 h7 h8 h9 =>
      exact .fnExtBeta t0 t1 h2 h3 h4 h5 h6 h7 h8 h9
  | fnExtEta t0 t1 t2 _ _ _ _ _ _ h3 h4 h5 h6 h7 h8 =>
      exact .fnExtEta t0 t1 t2 h3 h4 h5 h6 h7 h8
  | fnExtTriangle t0 t1 t2 t3 _ _ _ _ _ _ _ _ h4 h5 h6 h7 h8 h9 h10 h11 =>
      exact .fnExtTriangle t0 t1 t2 t3 h4 h5 h6 h7 h8 h9 h10 h11
  | fnExtReflTriangle t0 t1 t2 t3 _ _ _ _ _ _ h4 h5 h6 h7 h8 h9 =>
      exact .fnExtReflTriangle t0 t1 t2 t3 h4 h5 h6 h7 h8 h9
  | univ t0 _ h1 => exact .univ t0 h1
  | el t0 _ h1 => exact .el t0 h1
  | code t0 t1 _ h2 => exact .code t0 t1 h2
  | pack t0 t1 _ _ h2 h3 => exact .pack t0 t1 h2 h3
  | unpack t0 t1 _ _ h2 h3 => exact .unpack t0 t1 h2 h3
  | unpackPack t0 t1 _ _ h2 h3 => exact .unpackPack t0 t1 h2 h3
  | packUnpack t0 t1 _ _ h2 h3 => exact .packUnpack t0 t1 h2 h3
  | codeTriangle t0 t1 t2 _ _ _ _ h3 h4 h5 h6 => exact .codeTriangle t0 t1 t2 h3 h4 h5 h6
  | ua t0 t1 _ _ _ _ _ _ h2 h3 h4 h5 h6 h7 => exact .ua t0 t1 h2 h3 h4 h5 h6 h7
  | uaBeta t0 t1 _ _ _ _ _ _ _ h2 h3 h4 h5 h6 h7 h8 => exact .uaBeta t0 t1 h2 h3 h4 h5 h6 h7 h8
  | isSet t0 t1 _ _ _ h2 h3 h4 => exact .isSet t0 t1 h2 h3 h4
  | nat t0 _ h1 => exact .nat t0 h1
  | zero t0 _ h1 => exact .zero t0 h1
  | succ t0 _ h1 => exact .succ t0 h1
  | natRec t0 _ _ _ _ h1 h2 h3 h4 => exact .natRec t0 h1 h2 h3 h4
  | zeroBeta t0 _ _ _ h1 h2 h3 => exact .zeroBeta t0 h1 h2 h3
  | succBeta t0 _ _ _ _ h1 h2 h3 h4 => exact .succBeta t0 h1 h2 h3 h4
  | split _ _ _ _ _ h0 h1 h2 h3 h4 => exact .split hP h0 h1 h2 h3 h4
  | splitBeta _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 => exact .splitBeta hP h0 h1 h2 h3 h4 h5

/-! ## Judgements about terms without projections -/

/-- What the calculus without projections says about each judgement of the one with projections. -/
def Keeps (R : Relations G) : Judgement S → Prop
  | ctx Γ => Ctx.NoProj Γ → Derivable R (ctx Γ)
  | ty Γ A => Ctx.NoProj Γ → A.NoProj → Derivable R (ty Γ A)
  | tm Γ a A => Ctx.NoProj Γ → a.NoProj → A.NoProj ∧ Derivable R (tm Γ a A)

theorem noProj_pathCtx {Γ : Ctx S} {A : Ty S} {a : Tm S} (h : Ctx.NoProj Γ) (hA : A.NoProj)
    (ha : a.NoProj) : Ctx.NoProj (pathCtx Γ A a) := by
  simp [Exp.NoProj, *]

theorem keeps {j : Judgement S} (h : DependentPath.Derivable R j) : Keeps R j := by
  have cc : ∀ {Γ : Ctx S} {A : Ty S}, Ctx.NoProj Γ → A.NoProj → Ctx.NoProj (A :: Γ) :=
    fun h hA => Ctx.noProj_cons.2 ⟨hA, h⟩
  induction h with
  | nil => exact fun _ => .nil
  | cons _ _ iΓ iA =>
    exact fun h =>
      let ⟨hA, h⟩ := Ctx.noProj_cons.1 h;
      .cons (iΓ h) (iA h hA)
  | base _ i => exact fun h _ => .base (i h)
  | fam F _ i => exact fun h ha => .fam F (i h ha).2
  | sig _ _ iA iB => exact fun h hA => .sig (iA h hA.1) (iB (cc h hA.1) hA.2)
  | id _ _ _ iA ia ib => exact fun h hA => .id (iA h hA.1) (ia h hA.2.1).2 (ib h hA.2.2).2
  | var _ l i => exact fun h _ => ⟨l.noProj h, .var (i h) l⟩
  | vertex v _ i => exact fun h _ => ⟨trivial, .vertex v (i h)⟩
  | point x _ i => exact fun h _ => ⟨trivial, .point x (i h)⟩
  | edge e _ i => exact fun h _ => ⟨⟨trivial, trivial, trivial⟩, .edge e (i h)⟩
  | rel _ r i =>
    exact fun h _ => ⟨⟨⟨trivial, trivial, trivial⟩, noProj_quote _, noProj_quote _⟩,
      .rel (i h) r⟩
  | over _ o i =>
    exact fun h _ => ⟨⟨trivial, Tm.noProj_transport trivial trivial trivial trivial
      trivial, trivial⟩, .over (i h) o⟩
  | pair _ _ _ _ iA iB ia ib =>
    exact fun h ht =>
      let ⟨hB, ha, hb⟩ := ht;
      let ⟨hA, da⟩ := ia h ha;
      ⟨⟨hA, hB⟩, .pair (iA h hA) (iB (cc h hA) hB) da (ib h hb).2⟩
  | refl _ _ iA ia =>
    exact fun h ha =>
      let ⟨hA, da⟩ := ia h ha;
      ⟨⟨hA, ha, ha⟩, .refl (iA h hA) da⟩
  | J _ _ _ _ _ _ iA ia ib ip iC id =>
    exact fun h ht =>
      let ⟨hC, ha, hd, hb, hp⟩ := ht;
      let ⟨hA, da⟩ := ia h ha;
      ⟨hC.inst₂ hb hp, .J (iA h hA) da (ib h hb).2 (ip h hp).2 (iC (noProj_pathCtx h hA ha) hC)
        (id h hd).2⟩
  | jBeta _ _ _ _ iA ia iC id =>
    exact fun h ht =>
      let ⟨hC, ha, hd⟩ := ht;
      let ⟨hA, da⟩ := ia h ha;
      ⟨⟨hC.inst₂ ha ha, ⟨hC, ha, hd, ha, ha⟩, hd⟩, .jBeta (iA h hA) da
        (iC (noProj_pathCtx h hA ha) hC) (id h hd).2⟩
  | fnExtRefl t t' _ _ _ _ _ iA iB ih iv iv' =>
    exact fun h ht =>
      let ⟨hA, hB, hf⟩ := ht;
      have hr := Tm.noProj_reflFam hA hB hf;
      ⟨⟨⟨⟨hA, hB⟩, hf, hf⟩, ⟨hA, hB, hf, hf, hr⟩, hf⟩, .fnExtRefl t t' (iA h hA) (iB (cc h hA) hB)
        (ih h hf).2 (iv h ⟨hA, hB, hf, hf, hr⟩).2 (iv' h hf).2⟩
  | pi t _ _ iA iB => exact fun h hA => .pi t (iA h hA.1) (iB (cc h hA.1) hA.2)
  | lam t _ _ _ iA iB ib =>
    exact fun h ht =>
      let ⟨hA, hB, hb⟩ := ht;
      ⟨⟨hA, hB⟩, .lam t (iA h hA) (iB (cc h hA) hB) (ib (cc h hA) hb).2⟩
  | app t _ _ _ _ iA iB ih ia =>
    exact fun h ht =>
      let ⟨hf, ha⟩ := ht;
      let ⟨⟨hA, hB⟩, df⟩ := ih h hf;
      ⟨hB.inst ha, .app t (iA h hA) (iB (cc h hA) hB) df (ia h ha).2⟩
  | lamBeta t _ _ _ _ iA iB ib ia =>
    exact fun h ht =>
      let ⟨hb, ha⟩ := ht;
      let ⟨hA, da⟩ := ia h ha;
      let ⟨hB, db⟩ := ib (cc h hA) hb;
      ⟨⟨hB.inst ha, ⟨⟨hA, hB, hb⟩, ha⟩, hb.inst ha⟩, .lamBeta t (iA h hA) (iB (cc h hA) hB) db da⟩
  | fnExt t _ _ _ _ _ iA iB ih ih' ip =>
    exact fun h ht =>
      let ⟨hA, hB, hf, hf', hp⟩ := ht;
      ⟨⟨⟨hA, hB⟩, hf, hf'⟩, .fnExt t (iA h hA) (iB (cc h hA) hB) (ih h hf).2 (ih' h hf').2
        (ip h hp).2⟩
  | fnExtBeta t t' _ _ _ _ _ _ _ _ iA iB ih ih' ip ia iv iv' =>
    exact fun h ht =>
      let ⟨hA, hB, hf, hf', hp, ha⟩ := ht;
      ⟨⟨⟨hB.inst ha, ⟨hf, ha⟩, hf', ha⟩, Tm.noProj_valueAt hB hf hf' ⟨hA, hB, hf, hf', hp⟩ ha, hp,
        ha⟩, .fnExtBeta t t' (iA h hA) (iB (cc h hA) hB) (ih h hf).2 (ih' h hf').2 (ip h hp).2
        (ia h ha).2 (iv h (Tm.noProj_valueAt hB hf hf' ⟨hA, hB, hf, hf', hp⟩ ha)).2
        (iv' h ⟨hp, ha⟩).2⟩
  | fnExtEta t t' u _ _ _ _ _ _ iA iB ih ih' ip iv =>
    exact fun h ht =>
      let ⟨hA, hB, hf, hf', hp⟩ := ht;
      have hv := Tm.noProj_values hA hB hf hf' hp;
      ⟨⟨⟨⟨hA, hB⟩, hf, hf'⟩, ⟨hA, hB, hf, hf', hv⟩, hp⟩, .fnExtEta t t' u (iA h hA)
        (iB (cc h hA) hB) (ih h hf).2 (ih' h hf').2 (ip h hp).2 (iv (cc h hA) hv.2.2).2⟩
  | fnExtTriangle t t' u u' _ _ _ _ _ _ _ _ iA iB ih ih' ip ia iv iv' =>
    exact fun h ht =>
      let ⟨hA, hB, hf, hf', hp, ha⟩ := ht;
      have h₁ := Tm.noProj_extEta hA hB hf hf' hp ha;
      have h₂ := Tm.noProj_extEtaBeta hA hB hf hf' hp ha;
      ⟨⟨(iv h h₁).1, h₁, h₂⟩, .fnExtTriangle t t' u u' (iA h hA) (iB (cc h hA) hB) (ih h hf).2
        (ih' h hf').2 (ip h hp).2 (ia h ha).2 (iv h h₁).2 (iv' h h₂).2⟩
  | fnExtReflTriangle t t' u u' _ _ _ _ _ _ iA iB ih ia iv iv' =>
    exact fun h ht =>
      let ⟨hA, hB, hf, ha⟩ := ht;
      have h₁ := Tm.noProj_fnExtBeta_refl hA hB hf ha;
      have h₂ := Tm.noProj_valueRuleRefl hA hB hf ha;
      ⟨⟨(iv h h₁).1, h₁, h₂⟩, .fnExtReflTriangle t t' u u' (iA h hA) (iB (cc h hA) hB) (ih h hf).2
        (ia h ha).2 (iv h h₁).2 (iv' h h₂).2⟩
  | univ t _ i => exact fun h _ => .univ t (i h)
  | el t _ i => exact fun h ha => .el t (i h ha).2
  | code t c _ i => exact fun h hA => ⟨trivial, .code t c (i h hA)⟩
  | pack t c _ _ iA ia => exact fun h ht => ⟨ht.1, .pack t c (iA h ht.1) (ia h ht.2).2⟩
  | unpack t c _ _ iA ia => exact fun h ht => ⟨ht.1, .unpack t c (iA h ht.1) (ia h ht.2).2⟩
  | unpackPack t c _ _ iA ia =>
    exact fun h ht =>
      ⟨⟨ht.1, ⟨ht.1, ht⟩, ht.2⟩, .unpackPack t c (iA h ht.1) (ia h ht.2).2⟩
  | packUnpack t c _ _ iA ia =>
    exact fun h ht =>
      ⟨⟨ht.1, ⟨ht.1, ht⟩, ht.2⟩, .packUnpack t c (iA h ht.1) (ia h ht.2).2⟩
  | codeTriangle t t' c _ _ _ _ iA ix iE iE' =>
    exact fun h ht =>
      have hE := Tm.noProj_unpackEta ht.1 ht.2;
      ⟨⟨⟨ht.1, ⟨ht.1, ht.1, ht⟩, ht⟩, hE, ht.1, ht⟩, .codeTriangle t t' c (iA h ht.1) (ix h ht.2).2
        (iE h hE).2 (iE' h ⟨ht.1, ht⟩).2⟩
  | ua t t' _ _ _ _ _ _ ia ib ih ig ip ip' =>
    exact fun h ht =>
      let ⟨ha, hb, hf, hg, hp, hp'⟩ := ht;
      ⟨⟨trivial, ha, hb⟩, .ua t t' (ia h ha).2 (ib h hb).2 (ih h hf).2 (ig h hg).2 (ip h hp).2
        (ip' h hp').2⟩
  | uaBeta t t' _ _ _ _ _ _ _ ia ib ih ig ip ip' ix =>
    exact fun h ht =>
      let ⟨ha, hb, hf, hg, hp, hp', hx⟩ := ht;
      ⟨⟨hb, Tm.noProj_transport (B := .el (.var 0)) trivial ha hb (p := .ua _ _ _ _ _ _)
        ⟨ha, hb, hf, hg, hp, hp'⟩ hx, hf, hx⟩, .uaBeta t t' (ia h ha).2 (ib h hb).2 (ih h hf).2
        (ig h hg).2 (ip h hp).2 (ip' h hp').2 (ix h hx).2⟩
  | isSet t c _ _ _ iA ip iq =>
    exact fun h ht =>
      let ⟨hI, dp⟩ := ip h ht.1;
      ⟨⟨hI, ht⟩, .isSet t c (iA h hI.1) dp (iq h ht.2).2⟩
  | nat t _ i => exact fun h _ => .nat t (i h)
  | zero t _ i => exact fun h _ => ⟨trivial, .zero t (i h)⟩
  | succ t _ i => exact fun h ha => ⟨trivial, .succ t (i h ha).2⟩
  | natRec t _ _ _ _ iC iz is n =>
    exact fun h ht =>
      let ⟨hC, hz, hs, hn⟩ := ht;
      have h' := cc h (A := .nat) trivial;
      ⟨hC.inst hn, .natRec t (iC h' hC) (iz h hz).2 (is (cc h' hC) hs).2 (n h hn).2⟩
  | zeroBeta t _ _ _ iC iz is =>
    exact fun h ht =>
      let ⟨hC, hz, hs⟩ := ht;
      have h' := cc h (A := .nat) trivial;
      ⟨⟨hC.inst trivial, ⟨hC, hz, hs, trivial⟩, hz⟩, .zeroBeta t (iC h' hC) (iz h hz).2
        (is (cc h' hC) hs).2⟩
  | succBeta t _ _ _ _ iC iz is n =>
    exact fun h ht =>
      let ⟨hC, hz, hs, hn⟩ := ht;
      have h' := cc h (A := .nat) trivial;
      ⟨⟨hC.inst hn, ⟨hC, hz, hs, hn⟩, hs.inst₂ hn ⟨hC, hz, hs, hn⟩⟩, .succBeta t (iC h' hC)
        (iz h hz).2 (is (cc h' hC) hs).2 (n h hn).2⟩
  | split _ _ _ _ _ _ iA iB iC ic is =>
    exact fun h ht =>
      let ⟨hA, hB, hC, hc, hs⟩ := ht;
      ⟨hC.inst hs, .split (iA h hA) (iB (cc h hA) hB) (iC (cc h (A := .sig _ _) ⟨hA, hB⟩) hC)
        (ic (cc (cc h hA) hB) hc).2 (is h hs).2⟩
  | splitBeta _ _ _ _ _ _ _ iA iB iC ic ia ib =>
    exact fun h ht =>
      let ⟨hA, hB, hC, hc, ha, hb⟩ := ht;
      ⟨⟨hC.inst ⟨hB, ha, hb⟩, ⟨hA, hB, hC, hc, hB, ha, hb⟩, hc.inst₂ ha hb⟩, .splitBeta (iA h hA)
        (iB (cc h hA) hB) (iC (cc h (A := .sig _ _) ⟨hA, hB⟩) hC) (ic (cc (cc h hA) hB) hc).2
        (ia h ha).2 (ib h hb).2⟩
  | fst | snd | fstBeta | sndBeta | pairEta | triangle => exact fun _ h => h.elim

/-- **Projections add no judgements about terms without them.**  The type of such a term has no
projections either. -/
theorem Derivable.of_noProj {Γ : Ctx S} {a : Tm S} {A : Ty S} (hΓ : Ctx.NoProj Γ) (ha : a.NoProj)
    (h : DependentPath.Derivable R (tm Γ a A)) : A.NoProj ∧ Derivable R (tm Γ a A) :=
  keeps h hΓ ha

end SplitOnly

end ComputationalPaths.DependentPath
