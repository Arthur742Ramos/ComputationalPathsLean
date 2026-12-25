/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.DerivationsApart
import ComputationalPaths.Path.TypeTheory.DependentPath.PlotSound

/-!
# Expressions without extensionality and without the eta step of pairs

* `Exp.Plain`: the expression uses neither `fnExt` nor `pairEta`.
* `plain_lawTerm`, `plain_derivTerm`: the terms of the groupoid laws and of derivations are plain.
* `Plot.eval_twisted`: so their values do not depend on the twists.
-/

namespace ComputationalPaths.DependentPath

open unitInterval TypedPath TwoComplex

universe u w

variable {G : Graph.{u}} {S : Families.{u} G}

/-- The expression uses neither extensionality nor the eta step of pairs. -/
def Exp.Plain : {k : Kind} → Exp S k → Prop
  | _, .sig A B => A.Plain ∧ B.Plain
  | _, .id A a b => A.Plain ∧ a.Plain ∧ b.Plain
  | _, .pi A B => A.Plain ∧ B.Plain
  | _, .refl a => a.Plain
  | _, .pair _ a b => a.Plain ∧ b.Plain
  | _, .fst s => s.Plain
  | _, .snd s => s.Plain
  | _, .J C _ d _ p => C.Plain ∧ d.Plain ∧ p.Plain
  | _, .fstBeta _ a _ => a.Plain
  | _, .sndBeta B a b => B.Plain ∧ a.Plain ∧ b.Plain
  | _, .pairEta _ _ _ => False
  | _, .jBeta C a d => C.Plain ∧ a.Plain ∧ d.Plain
  | _, .triangle _ Y B h s => Y.Plain ∧ B.Plain ∧ h.Plain ∧ s.Plain
  | _, .lam A B b => A.Plain ∧ B.Plain ∧ b.Plain
  | _, .app f a => f.Plain ∧ a.Plain
  | _, .lamBeta b a => b.Plain ∧ a.Plain
  | _, .fnExt _ _ _ _ _ => False
  | _, .fnExtBeta _ B _ _ h a => B.Plain ∧ h.Plain ∧ a.Plain
  | _, _ => True

namespace Exp

@[simp] theorem plain_ren {k : Kind} (t : Exp S k) (r : Nat → Nat) :
    (t.ren r).Plain ↔ t.Plain := by
  induction t generalizing r <;> simp_all [Plain, ren]

theorem Plain.subst {k : Kind} {t : Exp S k} (h : t.Plain) {θ : Nat → Tm S}
    (hθ : ∀ i, (θ i).Plain) : (t.subst θ).Plain := by
  have hl : ∀ {θ : Nat → Tm S}, (∀ i, (θ i).Plain) → ∀ i, (lift θ i).Plain := by
    rintro θ h (_ | i)
    · trivial
    · exact (plain_ren _ _).2 (h i)
  induction t generalizing θ with
  | J _ _ _ _ _ iC _ id _ ip => exact ⟨iC h.1 (hl (hl hθ)), id h.2.1 hθ, ip h.2.2 hθ⟩
  | jBeta _ _ _ iC ia id => exact ⟨iC h.1 (hl (hl hθ)), ia h.2.1 hθ, id h.2.2 hθ⟩
  | triangle _ _ _ _ _ _ iY iB ih is =>
      exact ⟨iY h.1 hθ, iB h.2.1 (hl hθ), ih h.2.2.1 (hl (hl hθ)), is h.2.2.2 hθ⟩
  | _ => simp_all [Plain, Exp.subst]

@[simp] theorem plain_wk {k : Kind} (t : Exp S k) : t.wk.Plain ↔ t.Plain := plain_ren _ _

theorem Plain.inst₂ {k : Kind} {t : Exp S k} {b p : Tm S} (h : t.Plain) (hb : b.Plain)
    (hp : p.Plain) : (t.subst (inst₂ b p)).Plain := h.subst (by
  rintro (_ | _ | i)
  · exact hp
  · exact hb
  · trivial)

end Exp

section

variable {A Y : Ty S} {a b c d p q r p' q' s u : Tm S}

theorem Tm.plain_symm (hA : A.Plain) (ha : a.Plain) (hp : p.Plain) :
    (Tm.symm A a b p).Plain := by simp_all [Tm.symm, Exp.Plain]

theorem Tm.plain_trans (hA : A.Plain) (ha : a.Plain) (hp : p.Plain) (hq : q.Plain) :
    (Tm.trans A a b c p q).Plain := by simp_all [Tm.trans, Exp.Plain]

theorem Tm.plain_map (hY : Y.Plain) (hu : u.Plain) (ha : a.Plain) (hp : p.Plain) :
    (Tm.map Y u a b p).Plain := by
  have := hu.inst₂ ha (p := .refl a) ha
  simp_all [Tm.map, Exp.Plain]

theorem Tm.plain_ap (hY : Y.Plain) (hu : u.Plain) (ha : a.Plain) (hp : p.Plain) :
    (Tm.ap Y u a b p).Plain := plain_map hY (by simpa using hu) ha hp

theorem Tm.plain_compL (hA : A.Plain) (ha : a.Plain) (hc : c.Plain) (hp : p.Plain) (hq : q.Plain)
    (hs : s.Plain) : (Tm.compL A a b c p q q' s).Plain :=
  plain_ap ⟨hA, ha, hc⟩ (plain_trans (by simpa) (by simpa) (by simpa) trivial) hq hs

theorem Tm.plain_compR (hA : A.Plain) (ha : a.Plain) (hc : c.Plain) (hq : q.Plain) (hp : p.Plain)
    (hs : s.Plain) : (Tm.compR A a b c q p p' s).Plain :=
  plain_ap ⟨hA, ha, hc⟩ (plain_trans (by simpa) (by simpa) trivial (by simpa)) hp hs

theorem Tm.plain_compI (hA : A.Plain) (ha : a.Plain) (hb : b.Plain) (hp : p.Plain)
    (hs : s.Plain) : (Tm.compI A a b p p' s).Plain :=
  plain_ap ⟨hA, hb, ha⟩ (plain_symm (by simpa) (by simpa) trivial) hp hs

theorem Tm.plain_runit (hA : A.Plain) (ha : a.Plain) (hb : b.Plain) (hp : p.Plain) :
    (Tm.runit A a b p).Plain := by simp_all [Tm.runit, Exp.Plain]

theorem Tm.plain_srefl (hA : A.Plain) (ha : a.Plain) : (Tm.srefl A a).Plain := by
  simp_all [Tm.srefl, Exp.Plain]

theorem Tm.plain_lunit (hA : A.Plain) (ha : a.Plain) (hp : p.Plain) :
    (Tm.lunit A a b p).Plain := by
  refine ⟨⟨⟨by simpa, by simpa, trivial⟩, plain_trans ?_ ?_ ?_ trivial, trivial⟩,
    plain_runit hA ha ha ha, hp⟩ <;> simpa [Exp.Plain]

theorem Tm.plain_assoc (hA : A.Plain) (ha : a.Plain) (hb : b.Plain) (hc : c.Plain) (hp : p.Plain)
    (hq : q.Plain) (hr : r.Plain) : (Tm.assoc A a b c d p q r).Plain := by
  refine ⟨⟨⟨by simpa, by simpa, trivial⟩, plain_trans (by simpa) (by simpa)
    (plain_trans ?_ ?_ ?_ ?_) trivial, plain_trans (by simpa) (by simpa) (by simpa)
      (plain_trans ?_ ?_ ?_ trivial)⟩, ?_, hr⟩ <;> try simpa
  have k := plain_trans (b := b) (c := c) hA ha hp hq
  have k' := plain_trans (b := c) (c := c) hA hb hq (q := .refl c) hc
  exact plain_trans ⟨hA, ha, hc⟩ (plain_trans hA ha k hc) (plain_runit hA ha hc k)
    (plain_symm ⟨hA, ha, hc⟩ (plain_trans hA ha hp k')
      (plain_compL hA ha hc hp k' (plain_runit hA hb hc hq)))

theorem Tm.plain_rinv (hA : A.Plain) (ha : a.Plain) (hp : p.Plain) :
    (Tm.rinv A a b p).Plain := by
  refine ⟨⟨⟨by simpa, by simpa, by simpa⟩, plain_trans (by simpa) (by simpa) trivial
    (plain_symm (by simpa) (by simpa) trivial), (Exp.plain_wk _).2 ((Exp.plain_wk _).2 ha)⟩, ?_, hp⟩
  have k := plain_symm (b := a) hA ha (p := .refl a) ha
  exact plain_trans ⟨hA, ha, ha⟩ (plain_trans hA ha ha k)
    (plain_compL hA ha ha ha k (plain_srefl hA ha)) (plain_runit hA ha ha ha)

theorem Tm.plain_linv (hA : A.Plain) (ha : a.Plain) (hp : p.Plain) :
    (Tm.linv A a b p).Plain := by
  refine ⟨⟨⟨by simpa, trivial, trivial⟩, plain_trans (by simpa) trivial
    (plain_symm (by simpa) (by simpa) trivial) trivial, trivial⟩, ?_, hp⟩
  have k := plain_symm (b := a) hA ha (p := .refl a) ha
  exact plain_trans ⟨hA, ha, ha⟩ (plain_trans hA ha k ha)
    (plain_runit hA ha ha k) (plain_srefl hA ha)

end

theorem plain_quote {a b : G.Vertex} (p : BasePath G a b) : (quote S p).Plain := by
  induction p with
  | edge e => trivial
  | refl a => trivial
  | symm p ih => exact Tm.plain_symm trivial trivial ih
  | trans p q ih ih' => exact Tm.plain_trans trivial trivial ih ih'

/-- The terms of the groupoid laws use neither extensionality nor the eta step. -/
theorem plain_lawTerm {a b : G.Vertex} {p q : BasePath G a b} (s : Law p q) :
    (lawTerm S s).Plain := by
  have k : ∀ a b, (Coef.pathTy S a b).Plain := fun a b => ⟨trivial, trivial, trivial⟩
  have t : (.base : Ty S).Plain := trivial
  have v : ∀ a, (.vertex a : Tm S).Plain := fun _ => trivial
  have hq : ∀ {a b} (p : BasePath G a b), (quote S p).Plain := plain_quote
  induction s with
  | rfl p => exact hq p
  | sym _ ih => exact Tm.plain_symm (k _ _) (hq _) ih
  | tr _ _ ih ih' => exact Tm.plain_trans (k _ _) (hq _) ih ih'
  | symm_congr _ ih => exact Tm.plain_compI t (v _) (v _) (hq _) ih
  | trans_congr _ _ ih ih' =>
      exact Tm.plain_trans (k _ _) (hq (.trans _ _)) (Tm.plain_compR t (v _) (v _) (hq _) (hq _) ih)
        (Tm.plain_compL t (v _) (v _) (hq _) (hq _) ih')
  | assoc p q r => exact Tm.plain_assoc t (v _) (v _) (v _) (hq p) (hq q) (hq r)
  | refl_trans p => exact Tm.plain_lunit t (v _) (hq p)
  | trans_refl p => exact Tm.plain_runit t (v _) (v _) (hq p)
  | trans_symm p => exact Tm.plain_rinv t (v _) (hq p)
  | symm_trans p => exact Tm.plain_linv t (v _) (hq p)

/-- The terms of derivations use neither extensionality nor the eta step. -/
theorem plain_derivTerm {Z : TwoComplex.{u}} {S : Families.{u} Z.graph} {a b : Z.graph.Vertex}
    {p q : BasePath Z.graph a b} (d : Deriv Z p q) : (derivTerm S d).Plain := by
  have k : ∀ a b, (Coef.pathTy S a b).Plain := fun a b => ⟨trivial, trivial, trivial⟩
  have hq : ∀ {a b} (p : BasePath Z.graph a b), (quote S p).Plain := plain_quote
  induction d with
  | law s => exact plain_lawTerm _
  | cell c => trivial
  | symm d ih => exact Tm.plain_symm (k _ _) (hq _) ih
  | trans d d' ih ih' => exact Tm.plain_trans (k _ _) (hq _) ih ih'
  | hcomp d d' ih ih' =>
      exact Tm.plain_trans (k _ _) (hq (.trans _ _))
        (Tm.plain_map (k _ _) (Tm.plain_trans trivial trivial trivial (hq _)) (hq _) ih)
        (Tm.plain_map (k _ _) (Tm.plain_trans trivial trivial (hq _) trivial) (hq _) ih')
  | inv d ih => exact Tm.plain_map (k _ _) (Tm.plain_symm trivial trivial trivial) (hq _) ih

namespace Plot

variable {X : Type w} [Inhabited X]

/-- Other twists of the same interpretation. -/
def Interp.twisted (M : Interp G X) (tP tF : I → I → X → X) : Interp G X :=
  { M with twP := tP, twF := tF }

/-- Twists do not change plain expressions. -/
theorem eval_twisted (M : Interp G X) (tP tF : I → I → X → X) {k : Kind} {t : Exp S k}
    (h : t.Plain) : eval (M.twisted tP tF) t = eval M t := by
  induction t <;> simp_all [Exp.Plain, eval] <;> rfl

end Plot

end ComputationalPaths.DependentPath
