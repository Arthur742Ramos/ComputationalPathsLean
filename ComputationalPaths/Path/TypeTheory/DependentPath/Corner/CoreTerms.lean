/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.SoundRules
import ComputationalPaths.Path.TypeTheory.DependentPath.DerivationsApart

/-!
# Terms without the steps that can be twisted

`Exp.Core c`: the expression is built from the base, pairs and paths by path induction and the
beta steps, and it uses relations only if `c` holds.

* `Tm.core_obsBeta`: the side of the triangle rule for pairs that is computed by beta steps is of
  this kind.
* `core_lawTerm`: so are the terms of the groupoid laws, which use no relations.
* `core_derivTerm`: and the terms of derivations.
-/

namespace ComputationalPaths.DependentPath

open TypedPath TwoComplex
universe u w

variable {G : Graph.{u}} {S : Families.{u} G} {c₀ : Prop}

/-- The expression is built from pairs and paths in the base, by path induction and the beta steps
only.  It may use relations if `c` holds. -/
def Exp.Core (c : Prop) : {k : Kind} → Exp S k → Prop
  | _, .base => True
  | _, .sig A B => A.Core c ∧ B.Core c
  | _, .id A a b => A.Core c ∧ a.Core c ∧ b.Core c
  | _, .var _ => True
  | _, .vertex _ => True
  | _, .edge _ => True
  | _, .refl a => a.Core c
  | _, .pair B a b => B.Core c ∧ a.Core c ∧ b.Core c
  | _, .fst s => s.Core c
  | _, .snd s => s.Core c
  | _, .J C a d b p => C.Core c ∧ a.Core c ∧ d.Core c ∧ b.Core c ∧ p.Core c
  | _, .fstBeta B a b => B.Core c ∧ a.Core c ∧ b.Core c
  | _, .sndBeta B a b => B.Core c ∧ a.Core c ∧ b.Core c
  | _, .jBeta C a d => C.Core c ∧ a.Core c ∧ d.Core c
  | _, .rel _ _ => c
  | _, _ => False

namespace Exp

@[simp] theorem core_ren {k : Kind} (t : Exp S k) (r : Nat → Nat) :
    (t.ren r).Core c₀ ↔ t.Core c₀ := by
  induction t generalizing r <;> simp_all [Core, ren]

theorem core_lift {θ : Nat → Tm S} (h : ∀ i, (θ i).Core c₀) : ∀ i, (lift θ i).Core c₀ := by
  rintro (_ | i)
  · trivial
  · exact (core_ren _ _).2 (h i)

theorem Core.subst {k : Kind} {t : Exp S k} (h : t.Core c₀) : ∀ {θ : Nat → Tm S},
    (∀ i, (θ i).Core c₀) → (t.subst θ).Core c₀ := by
  induction t with
  | base | var | vertex | edge => intros; first | trivial | (rename_i h; exact h _)
  | refl _ i => exact fun hθ => i h hθ
  | fst _ i => exact fun hθ => i h hθ
  | snd _ i => exact fun hθ => i h hθ
  | sig _ _ i j => exact fun hθ => ⟨i h.1 hθ, j h.2 (core_lift hθ)⟩
  | id _ _ _ i j k => exact fun hθ => ⟨i h.1 hθ, j h.2.1 hθ, k h.2.2 hθ⟩
  | pair _ _ _ i j k => exact fun hθ => ⟨i h.1 (core_lift hθ), j h.2.1 hθ, k h.2.2 hθ⟩
  | fstBeta _ _ _ i j k => exact fun hθ => ⟨i h.1 (core_lift hθ), j h.2.1 hθ, k h.2.2 hθ⟩
  | sndBeta _ _ _ i j k => exact fun hθ => ⟨i h.1 (core_lift hθ), j h.2.1 hθ, k h.2.2 hθ⟩
  | jBeta _ _ _ i j k =>
    exact fun hθ => ⟨i h.1 (core_lift (core_lift hθ)), j h.2.1 hθ, k h.2.2 hθ⟩
  | J _ _ _ _ _ i j k l m => exact fun hθ => ⟨i h.1 (core_lift (core_lift hθ)), j h.2.1 hθ,
      k h.2.2.1 hθ, l h.2.2.2.1 hθ, m h.2.2.2.2 hθ⟩
  | rel => exact fun _ => h
  | _ => exact h.elim

@[simp] theorem core_wk {k : Kind} (t : Exp S k) : t.wk.Core c₀ ↔ t.Core c₀ := core_ren _ _

theorem Core.inst₂ {k : Kind} {t : Exp S k} {b p : Tm S} (h : t.Core c₀) (hb : b.Core c₀)
    (hp : p.Core c₀) : (t.subst (inst₂ b p)).Core c₀ := h.subst (by
  rintro (_ | _ | i)
  · exact hp
  · exact hb
  · trivial)

end Exp

section

variable {A Y B : Ty S} {a b c d p q r p' q' s u h : Tm S}

theorem Tm.core_symm (hA : A.Core c₀) (ha : a.Core c₀) (hb : b.Core c₀) (hp : p.Core c₀) :
    (Tm.symm A a b p).Core c₀ := by simp_all [Tm.symm, Exp.Core]

theorem Tm.core_trans (hA : A.Core c₀) (ha : a.Core c₀) (hb : b.Core c₀) (hc : c.Core c₀)
    (hp : p.Core c₀) (hq : q.Core c₀) : (Tm.trans A a b c p q).Core c₀ := by
  simp_all [Tm.trans, Exp.Core]

theorem Tm.core_map (hY : Y.Core c₀) (hu : u.Core c₀) (ha : a.Core c₀) (hb : b.Core c₀)
    (hp : p.Core c₀) : (Tm.map Y u a b p).Core c₀ := by
  have := hu.inst₂ ha (p := .refl a) ha
  simp_all [Tm.map, Exp.Core]

theorem Tm.core_transport (hB : B.Core c₀) (ha : a.Core c₀) (hb : b.Core c₀) (hp : p.Core c₀)
    (hq : q.Core c₀) : (Tm.transport B a b p q).Core c₀ := ⟨by simpa, ha, hq, hb, hp⟩

/-- The computation by the beta steps is built from pairs, paths and beta steps. -/
theorem Tm.core_obsBeta (hY : Y.Core c₀) (hB : B.Core c₀) (hh : h.Core c₀) (hs : s.Core c₀) :
    (Tm.obsBeta Y B h s).Core c₀ := by
  have hη : (Tm.eta B s).Core c₀ := ⟨hB, hs, hs⟩
  have h₁ : ∀ {a : Tm S}, a.Core c₀ → (Tm.onSnd h a).Core c₀ := fun {a} ha => hh.subst (by
    rintro (_ | _ | i)
    · trivial
    · exact (Exp.core_wk _).2 ((Exp.core_wk _).2 ha)
    · trivial)
  have h₂ : ∀ {a z : Tm S}, a.Core c₀ → z.Core c₀ → (Tm.onFst B h a z).Core c₀ :=
    fun {a z} ha hz => hh.subst (by
      rintro (_ | _ | i)
      · exact core_transport (by simpa) (by simpa) trivial trivial (by simpa)
      · trivial
      · trivial)
  have h₃ : ∀ {a z : Tm S}, a.Core c₀ → z.Core c₀ → (Tm.at₂ h a z).Core c₀ :=
    fun ha hz => hh.inst₂ ha hz
  have t₁ := core_transport hB hη hη (p := .refl (.fst (Tm.eta B s))) (q := .snd (Tm.eta B s)) hη hη
  have t₂ := core_transport (a := .fst (Tm.eta B s)) (b := .fst s) hB hη hs
    (p := .fstBeta B (.fst s) (.snd s)) (q := .snd (Tm.eta B s)) ⟨hB, hs, hs⟩ hη
  refine core_trans hY (h₃ hη hη) (h₃ hη t₁) (h₃ hs hs) (core_symm hY (h₃ hη t₁) (h₃ hη hη)
    (core_map hY (h₁ hη) t₁ hη ⟨by simpa, hη, hη⟩)) (core_trans hY (h₃ hη t₁) (h₃ hs t₂) (h₃ hs hs)
      (core_map hY (h₂ hη hη) hη hs ⟨hB, hs, hs⟩) (core_map hY (h₁ hs) t₂ hs ⟨hB, hs, hs⟩))

theorem Tm.core_pairVars (hB : B.Core c₀) : (Tm.pairVars B).Core c₀ := ⟨by simpa, trivial, trivial⟩

theorem Tm.core_ap (hY : Y.Core c₀) (hu : u.Core c₀) (ha : a.Core c₀) (hb : b.Core c₀)
    (hp : p.Core c₀) : (Tm.ap Y u a b p).Core c₀ := core_map hY (by simpa using hu) ha hb hp

theorem Tm.core_compL (hA : A.Core c₀) (ha : a.Core c₀) (hb : b.Core c₀) (hc : c.Core c₀)
    (hp : p.Core c₀) (hq : q.Core c₀) (hq' : q'.Core c₀) (hs : s.Core c₀) :
    (Tm.compL A a b c p q q' s).Core c₀ := core_ap ⟨hA, ha, hc⟩
      (core_trans (by simpa) (by simpa) (by simpa) (by simpa) (by simpa) trivial) hq hq' hs

theorem Tm.core_compR (hA : A.Core c₀) (ha : a.Core c₀) (hb : b.Core c₀) (hc : c.Core c₀)
    (hq : q.Core c₀) (hp : p.Core c₀) (hp' : p'.Core c₀) (hs : s.Core c₀) :
    (Tm.compR A a b c q p p' s).Core c₀ := core_ap ⟨hA, ha, hc⟩
      (core_trans (by simpa) (by simpa) (by simpa) (by simpa) trivial (by simpa)) hp hp' hs

theorem Tm.core_compI (hA : A.Core c₀) (ha : a.Core c₀) (hb : b.Core c₀) (hp : p.Core c₀)
    (hp' : p'.Core c₀) (hs : s.Core c₀) : (Tm.compI A a b p p' s).Core c₀ :=
  core_ap ⟨hA, hb, ha⟩ (core_symm (by simpa) (by simpa) (by simpa) trivial) hp hp' hs

theorem Tm.core_runit (hA : A.Core c₀) (ha : a.Core c₀) (hb : b.Core c₀) (hp : p.Core c₀) :
    (Tm.runit A a b p).Core c₀ := by simp_all [Tm.runit, Exp.Core]

theorem Tm.core_srefl (hA : A.Core c₀) (ha : a.Core c₀) : (Tm.srefl A a).Core c₀ := by
  simp_all [Tm.srefl, Exp.Core]

end

theorem core_quote {a b : G.Vertex} (p : BasePath G a b) : (quote S p).Core c₀ := by
  induction p with
  | edge e => trivial
  | refl a => trivial
  | symm p ih => exact Tm.core_symm trivial trivial trivial ih
  | trans p q ih ih' => exact Tm.core_trans trivial trivial trivial trivial ih ih'

section

variable {A Y B : Ty S} {a b c d p q r p' q' s u h : Tm S}

theorem Tm.core_lunit (hA : A.Core c₀) (ha : a.Core c₀) (hb : b.Core c₀) (hp : p.Core c₀) :
    (Tm.lunit A a b p).Core c₀ := by
  refine ⟨⟨⟨by simpa, by simpa, trivial⟩, core_trans ?_ ?_ ?_ trivial ?_ trivial, trivial⟩, ha,
    core_runit hA ha ha ha, hb, hp⟩ <;> simpa [Exp.Core]

theorem Tm.core_assoc (hA : A.Core c₀) (ha : a.Core c₀) (hb : b.Core c₀) (hc : c.Core c₀)
    (hd : d.Core c₀) (hp : p.Core c₀) (hq : q.Core c₀) (hr : r.Core c₀) :
    (Tm.assoc A a b c d p q r).Core c₀ := by
  refine ⟨⟨⟨by simpa, by simpa, trivial⟩, core_trans (by simpa) (by simpa) (by simpa) trivial
    (core_trans ?_ ?_ ?_ ?_ ?_ ?_) trivial, core_trans (by simpa) (by simpa) (by simpa) trivial
      (by simpa) (core_trans ?_ ?_ ?_ trivial ?_ trivial)⟩, hc, ?_, hd, hr⟩ <;> try simpa
  have k := core_trans (a := a) (b := b) (c := c) hA ha hb hc hp hq
  have k' := core_trans (a := b) (b := c) (c := c) hA hb hc hc hq (q := .refl c) hc
  have e : (Exp.id A a c).Core c₀ := ⟨hA, ha, hc⟩
  have m := core_trans (a := a) (b := b) (c := c) hA ha hb hc hp k'
  exact core_trans e (core_trans hA ha hc hc k hc) k m (core_runit hA ha hc k)
    (core_symm e m k (core_compL hA ha hb hc hp k' hq (core_runit hA hb hc hq)))

theorem Tm.core_rinv (hA : A.Core c₀) (ha : a.Core c₀) (hb : b.Core c₀) (hp : p.Core c₀) :
    (Tm.rinv A a b p).Core c₀ := by
  refine ⟨⟨⟨by simpa, by simpa, by simpa⟩, core_trans (by simpa) (by simpa) trivial (by simpa)
    trivial (core_symm (by simpa) (by simpa) trivial trivial),
      (Exp.core_wk _).2 ((Exp.core_wk _).2 ha)⟩, ha, ?_, hb, hp⟩
  have k := core_symm (a := a) (b := a) hA ha ha (p := .refl a) ha
  have e : (Exp.id A a a).Core c₀ := ⟨hA, ha, ha⟩
  exact core_trans e (core_trans hA ha ha ha ha k) (core_trans hA ha ha ha ha ha) ha
    (core_compL hA ha ha ha ha k ha (core_srefl hA ha)) (core_runit hA ha ha ha)

theorem Tm.core_linv (hA : A.Core c₀) (ha : a.Core c₀) (hb : b.Core c₀) (hp : p.Core c₀) :
    (Tm.linv A a b p).Core c₀ := by
  refine ⟨⟨⟨by simpa, trivial, trivial⟩, core_trans (by simpa) trivial (by simpa) trivial
    (core_symm (by simpa) (by simpa) trivial trivial) trivial, trivial⟩, ha, ?_, hb, hp⟩
  have k := core_symm (a := a) (b := a) hA ha ha (p := .refl a) ha
  exact core_trans ⟨hA, ha, ha⟩ (core_trans hA ha ha ha k ha) k ha
    (core_runit hA ha ha k) (core_srefl hA ha)

end

/-- The terms of the groupoid laws use no step that can be twisted, and no relations. -/
theorem core_lawTerm {a b : G.Vertex} {p q : BasePath G a b} (s : Law p q) :
    (lawTerm S s).Core c₀ := by
  have k : ∀ a b, (Coef.pathTy S a b).Core c₀ := fun a b => ⟨trivial, trivial, trivial⟩
  have t : (.base : Ty S).Core c₀ := trivial
  have v : ∀ a, (.vertex a : Tm S).Core c₀ := fun _ => trivial
  have hq : ∀ {a b} (p : BasePath G a b), (quote S p).Core c₀ := core_quote
  induction s with
  | rfl p => exact hq p
  | sym _ ih => exact Tm.core_symm (k _ _) (hq _) (hq _) ih
  | tr _ _ ih ih' => exact Tm.core_trans (k _ _) (hq _) (hq _) (hq _) ih ih'
  | symm_congr _ ih => exact Tm.core_compI t (v _) (v _) (hq _) (hq _) ih
  | trans_congr _ _ ih ih' =>
      exact Tm.core_trans (k _ _) (hq (.trans _ _)) (hq (.trans _ _)) (hq (.trans _ _))
        (Tm.core_compR t (v _) (v _) (v _) (hq _) (hq _) (hq _) ih)
        (Tm.core_compL t (v _) (v _) (v _) (hq _) (hq _) (hq _) ih')
  | assoc p q r => exact Tm.core_assoc t (v _) (v _) (v _) (v _) (hq p) (hq q) (hq r)
  | refl_trans p => exact Tm.core_lunit t (v _) (v _) (hq p)
  | trans_refl p => exact Tm.core_runit t (v _) (v _) (hq p)
  | trans_symm p => exact Tm.core_rinv t (v _) (v _) (hq p)
  | symm_trans p => exact Tm.core_linv t (v _) (v _) (hq p)

/-- The terms of derivations use no step that can be twisted. -/
theorem core_derivTerm {Z : TwoComplex.{u}} {S : Families.{u} Z.graph} {a b : Z.graph.Vertex}
    {p q : BasePath Z.graph a b} (d : Deriv Z p q) : (derivTerm S d).Core True := by
  have k : ∀ a b, (Coef.pathTy S a b).Core True := fun a b => ⟨trivial, trivial, trivial⟩
  have hq : ∀ {a b} (p : BasePath Z.graph a b), (quote S p).Core True := core_quote
  induction d with
  | law s => exact core_lawTerm _
  | cell c => trivial
  | symm d ih => exact Tm.core_symm (k _ _) (hq _) (hq _) ih
  | trans d d' ih ih' => exact Tm.core_trans (k _ _) (hq _) (hq _) (hq _) ih ih'
  | hcomp d d' ih ih' =>
      exact Tm.core_trans (k _ _) (hq (.trans _ _)) (hq (.trans _ _)) (hq (.trans _ _))
        (Tm.core_map (k _ _) (Tm.core_trans trivial trivial trivial trivial trivial (hq _))
          (hq _) (hq _) ih)
        (Tm.core_map (k _ _) (Tm.core_trans trivial trivial trivial trivial (hq _) trivial)
          (hq _) (hq _) ih')
  | inv d ih =>
      exact Tm.core_map (k _ _) (Tm.core_symm trivial trivial trivial trivial) (hq _) (hq _) ih

end ComputationalPaths.DependentPath
