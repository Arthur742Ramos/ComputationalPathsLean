/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.DerivationsApart
import ComputationalPaths.Path.TypeTheory.DependentPath.PlotSound

/-!
# Expressions without extensionality and without the eta step of pairs

* `Exp.Plain c`: the expression uses neither `fnExt` nor `pairEta`, and it uses relations only if
  `c` holds.
* `plain_lawTerm`, `plain_derivTerm`: the terms of derivations are plain, and the terms of the
  groupoid laws do not use relations either.
* `Plot.eval_changed`: so their values do not depend on the twists, or on the relations.
-/

namespace ComputationalPaths.DependentPath

open unitInterval TypedPath TwoComplex

universe u w

variable {G : Graph.{u}} {S : Families.{u} G} {c₀ : Prop}

/-- The expression uses neither extensionality nor the eta step of pairs.  It may use relations if
`c` holds. -/
def Exp.Plain (c : Prop) : {k : Kind} → Exp S k → Prop
  | _, .sig A B => A.Plain c ∧ B.Plain c
  | _, .id A a b => A.Plain c ∧ a.Plain c ∧ b.Plain c
  | _, .pi A B => A.Plain c ∧ B.Plain c
  | _, .refl a => a.Plain c
  | _, .pair _ a b => a.Plain c ∧ b.Plain c
  | _, .fst s => s.Plain c
  | _, .snd s => s.Plain c
  | _, .J C _ d _ p => C.Plain c ∧ d.Plain c ∧ p.Plain c
  | _, .fstBeta _ a _ => a.Plain c
  | _, .sndBeta B a b => B.Plain c ∧ a.Plain c ∧ b.Plain c
  | _, .pairEta _ _ _ => False
  | _, .jBeta C a d => C.Plain c ∧ a.Plain c ∧ d.Plain c
  | _, .fnExtRefl _ _ f => f.Plain c
  | _, .triangle _ Y B h s => Y.Plain c ∧ B.Plain c ∧ h.Plain c ∧ s.Plain c
  | _, .lam A B b => A.Plain c ∧ B.Plain c ∧ b.Plain c
  | _, .app f a => f.Plain c ∧ a.Plain c
  | _, .lamBeta b a => b.Plain c ∧ a.Plain c
  | _, .fnExt _ _ _ _ _ => False
  | _, .fnExtBeta _ B _ _ h a => B.Plain c ∧ h.Plain c ∧ a.Plain c
  | _, .rel _ _ => c
  | _, .split A B C c' s => A.Plain c ∧ B.Plain c ∧ C.Plain c ∧ c'.Plain c ∧ s.Plain c
  | _, .splitBeta A B C c' a b =>
      A.Plain c ∧ B.Plain c ∧ C.Plain c ∧ c'.Plain c ∧ a.Plain c ∧ b.Plain c
  | _, _ => True

namespace Exp

@[simp] theorem plain_ren {k : Kind} (t : Exp S k) (r : Nat → Nat) :
    (t.ren r).Plain c₀ ↔ t.Plain c₀ := by
  induction t generalizing r <;> simp_all [Plain, ren]

theorem Plain.subst {k : Kind} {t : Exp S k} (h : t.Plain c₀) {θ : Nat → Tm S}
    (hθ : ∀ i, (θ i).Plain c₀) : (t.subst θ).Plain c₀ := by
  have hl : ∀ {θ : Nat → Tm S}, (∀ i, (θ i).Plain c₀) → ∀ i, (lift θ i).Plain c₀ := by
    rintro θ h (_ | i)
    · trivial
    · exact (plain_ren _ _).2 (h i)
  induction t generalizing θ with
  | J _ _ _ _ _ iC _ id _ ip => exact ⟨iC h.1 (hl (hl hθ)), id h.2.1 hθ, ip h.2.2 hθ⟩
  | jBeta _ _ _ iC ia id => exact ⟨iC h.1 (hl (hl hθ)), ia h.2.1 hθ, id h.2.2 hθ⟩
  | triangle _ _ _ _ _ _ iY iB ih is =>
      exact ⟨iY h.1 hθ, iB h.2.1 (hl hθ), ih h.2.2.1 (hl (hl hθ)), is h.2.2.2 hθ⟩
  | split _ _ _ _ _ iA iB iC ic is =>
      exact ⟨iA h.1 hθ, iB h.2.1 (hl hθ), iC h.2.2.1 (hl hθ), ic h.2.2.2.1 (hl (hl hθ)),
        is h.2.2.2.2 hθ⟩
  | splitBeta _ _ _ _ _ _ iA iB iC ic ia ib =>
      exact ⟨iA h.1 hθ, iB h.2.1 (hl hθ), iC h.2.2.1 (hl hθ), ic h.2.2.2.1 (hl (hl hθ)),
        ia h.2.2.2.2.1 hθ, ib h.2.2.2.2.2 hθ⟩
  | _ => simp_all [Plain, Exp.subst]

@[simp] theorem plain_wk {k : Kind} (t : Exp S k) : t.wk.Plain c₀ ↔ t.Plain c₀ := plain_ren _ _

theorem Plain.inst₂ {k : Kind} {t : Exp S k} {b p : Tm S} (h : t.Plain c₀) (hb : b.Plain c₀)
    (hp : p.Plain c₀) : (t.subst (inst₂ b p)).Plain c₀ := h.subst (by
  rintro (_ | _ | i)
  · exact hp
  · exact hb
  · trivial)

end Exp

section

variable {A Y : Ty S} {a b c d p q r p' q' s u : Tm S}

theorem Tm.plain_symm (hA : A.Plain c₀) (ha : a.Plain c₀) (hp : p.Plain c₀) :
    (Tm.symm A a b p).Plain c₀ := by simp_all [Tm.symm, Exp.Plain]

theorem Tm.plain_trans (hA : A.Plain c₀) (ha : a.Plain c₀) (hp : p.Plain c₀) (hq : q.Plain c₀) :
    (Tm.trans A a b c p q).Plain c₀ := by simp_all [Tm.trans, Exp.Plain]

theorem Tm.plain_map (hY : Y.Plain c₀) (hu : u.Plain c₀) (ha : a.Plain c₀) (hp : p.Plain c₀) :
    (Tm.map Y u a b p).Plain c₀ := by
  have := hu.inst₂ ha (p := .refl a) ha
  simp_all [Tm.map, Exp.Plain]

theorem Tm.plain_ap (hY : Y.Plain c₀) (hu : u.Plain c₀) (ha : a.Plain c₀) (hp : p.Plain c₀) :
    (Tm.ap Y u a b p).Plain c₀ := plain_map hY (by simpa using hu) ha hp

theorem Tm.plain_compL (hA : A.Plain c₀) (ha : a.Plain c₀) (hc : c.Plain c₀) (hp : p.Plain c₀)
    (hq : q.Plain c₀) (hs : s.Plain c₀) : (Tm.compL A a b c p q q' s).Plain c₀ :=
  plain_ap ⟨hA, ha, hc⟩ (plain_trans (by simpa) (by simpa) (by simpa) trivial) hq hs

theorem Tm.plain_compR (hA : A.Plain c₀) (ha : a.Plain c₀) (hc : c.Plain c₀) (hq : q.Plain c₀)
    (hp : p.Plain c₀) (hs : s.Plain c₀) : (Tm.compR A a b c q p p' s).Plain c₀ :=
  plain_ap ⟨hA, ha, hc⟩ (plain_trans (by simpa) (by simpa) trivial (by simpa)) hp hs

theorem Tm.plain_compI (hA : A.Plain c₀) (ha : a.Plain c₀) (hb : b.Plain c₀) (hp : p.Plain c₀)
    (hs : s.Plain c₀) : (Tm.compI A a b p p' s).Plain c₀ :=
  plain_ap ⟨hA, hb, ha⟩ (plain_symm (by simpa) (by simpa) trivial) hp hs

theorem Tm.plain_runit (hA : A.Plain c₀) (ha : a.Plain c₀) (hb : b.Plain c₀) (hp : p.Plain c₀) :
    (Tm.runit A a b p).Plain c₀ := by simp_all [Tm.runit, Exp.Plain]

theorem Tm.plain_srefl (hA : A.Plain c₀) (ha : a.Plain c₀) : (Tm.srefl A a).Plain c₀ := by
  simp_all [Tm.srefl, Exp.Plain]

theorem Tm.plain_lunit (hA : A.Plain c₀) (ha : a.Plain c₀) (hp : p.Plain c₀) :
    (Tm.lunit A a b p).Plain c₀ := by
  refine ⟨⟨⟨by simpa, by simpa, trivial⟩, plain_trans ?_ ?_ ?_ trivial, trivial⟩,
    plain_runit hA ha ha ha, hp⟩ <;> simpa [Exp.Plain]

theorem Tm.plain_assoc (hA : A.Plain c₀) (ha : a.Plain c₀) (hb : b.Plain c₀) (hc : c.Plain c₀)
    (hp : p.Plain c₀) (hq : q.Plain c₀) (hr : r.Plain c₀) :
    (Tm.assoc A a b c d p q r).Plain c₀ := by
  refine ⟨⟨⟨by simpa, by simpa, trivial⟩, plain_trans (by simpa) (by simpa)
    (plain_trans ?_ ?_ ?_ ?_) trivial, plain_trans (by simpa) (by simpa) (by simpa)
      (plain_trans ?_ ?_ ?_ trivial)⟩, ?_, hr⟩ <;> try simpa
  have k := plain_trans (b := b) (c := c) hA ha hp hq
  have k' := plain_trans (b := c) (c := c) hA hb hq (q := .refl c) hc
  exact plain_trans ⟨hA, ha, hc⟩ (plain_trans hA ha k hc) (plain_runit hA ha hc k)
    (plain_symm ⟨hA, ha, hc⟩ (plain_trans hA ha hp k')
      (plain_compL hA ha hc hp k' (plain_runit hA hb hc hq)))

theorem Tm.plain_rinv (hA : A.Plain c₀) (ha : a.Plain c₀) (hp : p.Plain c₀) :
    (Tm.rinv A a b p).Plain c₀ := by
  refine ⟨⟨⟨by simpa, by simpa, by simpa⟩, plain_trans (by simpa) (by simpa) trivial
    (plain_symm (by simpa) (by simpa) trivial), (Exp.plain_wk _).2 ((Exp.plain_wk _).2 ha)⟩, ?_, hp⟩
  have k := plain_symm (b := a) hA ha (p := .refl a) ha
  exact plain_trans ⟨hA, ha, ha⟩ (plain_trans hA ha ha k)
    (plain_compL hA ha ha ha k (plain_srefl hA ha)) (plain_runit hA ha ha ha)

theorem Tm.plain_linv (hA : A.Plain c₀) (ha : a.Plain c₀) (hp : p.Plain c₀) :
    (Tm.linv A a b p).Plain c₀ := by
  refine ⟨⟨⟨by simpa, trivial, trivial⟩, plain_trans (by simpa) trivial
    (plain_symm (by simpa) (by simpa) trivial) trivial, trivial⟩, ?_, hp⟩
  have k := plain_symm (b := a) hA ha (p := .refl a) ha
  exact plain_trans ⟨hA, ha, ha⟩ (plain_trans hA ha k ha)
    (plain_runit hA ha ha k) (plain_srefl hA ha)

end

theorem plain_quote {a b : G.Vertex} (p : BasePath G a b) : (quote S p).Plain c₀ := by
  induction p with
  | edge e => trivial
  | refl a => trivial
  | symm p ih => exact Tm.plain_symm trivial trivial ih
  | trans p q ih ih' => exact Tm.plain_trans trivial trivial ih ih'

/-- The terms of the groupoid laws use neither extensionality nor the eta step, and no relations. -/
theorem plain_lawTerm {a b : G.Vertex} {p q : BasePath G a b} (s : Law p q) :
    (lawTerm S s).Plain c₀ := by
  have k : ∀ a b, (Coef.pathTy S a b).Plain c₀ := fun a b => ⟨trivial, trivial, trivial⟩
  have t : (.base : Ty S).Plain c₀ := trivial
  have v : ∀ a, (.vertex a : Tm S).Plain c₀ := fun _ => trivial
  have hq : ∀ {a b} (p : BasePath G a b), (quote S p).Plain c₀ := plain_quote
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
    {p q : BasePath Z.graph a b} (d : Deriv Z p q) : (derivTerm S d).Plain True := by
  have k : ∀ a b, (Coef.pathTy S a b).Plain True := fun a b => ⟨trivial, trivial, trivial⟩
  have hq : ∀ {a b} (p : BasePath Z.graph a b), (quote S p).Plain True := plain_quote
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

/-- The same interpretation with other relations and twists. -/
def Interp.changed (M : Interp G X)
    (rel : ∀ {v w : G.Vertex}, BasePath G v w → BasePath G v w → I → I → X)
    (tP tF : I → I → X → X) : Interp G X :=
  { M with rel := rel, twP := tP, twF := tF }

/-- Plain expressions do not see the twists.  If they use no relations, then they do not see these
either. -/
theorem eval_changed (M : Interp G X)
    {rel : ∀ {v w : G.Vertex}, BasePath G v w → BasePath G v w → I → I → X}
    (tP tF : I → I → X → X) (hr : c₀ → ∀ {v w} (p q : BasePath G v w), rel p q = M.rel p q)
    {k : Kind} {t : Exp S k} (h : t.Plain c₀) : eval (M.changed rel tP tF) t = eval M t := by
  induction t with
  | rel p q =>
      have := hr h p q
      simp only [eval, Interp.changed, this]
  | _ => simp_all [Exp.Plain, eval] <;> rfl

end Plot

end ComputationalPaths.DependentPath
