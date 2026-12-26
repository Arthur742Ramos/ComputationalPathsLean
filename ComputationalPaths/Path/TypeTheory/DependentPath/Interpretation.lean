/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Laws

/-!
# Replacing constants by terms

An interpretation of one calculus in another gives a term for each vertex, edge, point of a family
and relation.  Together with a substitution it turns every expression of the first calculus into
one of the second: `Exp.tr` replaces the constants and the variables at once.  Substitution is the
case where the constants stay (`Exp.tr_id`).

`InterpretationTyping.lean` proves that this keeps every derivable judgement.  `OpenTerms.lean`
uses it to turn the variables of a context into generators and back.

* `Interp`: an interpretation, with its operations `ren` and `comp`.
* `Exp.tr`, `Exp.tr_tr`: the translation, and the translation of a translation.
* `Interp.path`: the term of a base path when its vertices and edges are replaced by terms.
-/

namespace ComputationalPaths.DependentPath

open TypedPath

universe u

variable {G G' G'' : Graph.{u}} {S : Families.{u} G} {S' : Families.{u} G'} {S'' : Families.{u} G''}
  {k : Kind}

/-- A term of the calculus with families `S'` for each constant of the calculus with families `S`.
The family symbols are renamed. -/
structure Interp (S : Families.{u} G) (S' : Families.{u} G') where
  /-- The family symbol for a family symbol. -/
  sym : S.Sym → S'.Sym
  /-- The term for a vertex. -/
  vertex : G.Vertex → Tm S'
  /-- The term for a point of a family. -/
  point : {F : S.Sym} → {v : G.Vertex} → S.Pt F v → Tm S'
  /-- The term for an edge. -/
  edge : {v w : G.Vertex} → G.Edge v w → Tm S'
  /-- The term for the path that a relation provides. -/
  rel : {v w : G.Vertex} → BasePath G v w → BasePath G v w → Tm S'
  /-- The term for the dependent path that an edge provides between two points. -/
  over : {F : S.Sym} → {v w : G.Vertex} → G.Edge v w → S.Pt F v → S.Pt F w → Tm S'

namespace Interp

/-- Apply a function to all terms of an interpretation. -/
def mapTm (I : Interp S S') (f : Tm S' → Tm S') : Interp S S' where
  sym := I.sym
  vertex v := f (I.vertex v)
  point x := f (I.point x)
  edge e := f (I.edge e)
  rel p q := f (I.rel p q)
  over e x y := f (I.over e x y)

/-- Rename the variables of an interpretation. -/
abbrev ren (I : Interp S S') (ρ : Nat → Nat) : Interp S S' := I.mapTm (Exp.ren · ρ)

/-- Weaken an interpretation by one variable. -/
abbrev wk (I : Interp S S') : Interp S S' := I.ren Nat.succ

/-- The interpretation of the constants by themselves. -/
def self (S : Families.{u} G) : Interp S S where
  sym := id
  vertex := .vertex
  point := .point
  edge := .edge
  rel := .rel
  over := .over

theorem mapTm_congr (I : Interp S S') {f g : Tm S' → Tm S'} (h : ∀ t, f t = g t) :
    I.mapTm f = I.mapTm g := by rw [funext h]

theorem ren_wk (I : Interp S S') (ρ : Nat → Nat) : I.wk.ren (liftRen ρ) = (I.ren ρ).wk := by
  simp only [mapTm, Exp.ren_ren]; rfl

end Interp

/-! ## The translation -/

namespace Exp

/-- Replace the constants by the terms of an interpretation and the variables by those of a
substitution. -/
def tr : {k : Kind} → Exp S k → Interp S S' → (Nat → Tm S') → Exp S' k
  | _, base, _, _ => base
  | _, fam F a, I, σ => fam (I.sym F) (a.tr I σ)
  | _, sig A B, I, σ => sig (A.tr I σ) (B.tr I.wk (lift σ))
  | _, id A a b, I, σ => id (A.tr I σ) (a.tr I σ) (b.tr I σ)
  | _, var i, _, σ => σ i
  | _, vertex v, I, _ => I.vertex v
  | _, point x, I, _ => I.point x
  | _, edge e, I, _ => I.edge e
  | _, rel p q, I, _ => I.rel p q
  | _, over e x y, I, _ => I.over e x y
  | _, refl a, I, σ => refl (a.tr I σ)
  | _, pair B a b, I, σ => pair (B.tr I.wk (lift σ)) (a.tr I σ) (b.tr I σ)
  | _, fst s, I, σ => fst (s.tr I σ)
  | _, snd s, I, σ => snd (s.tr I σ)
  | _, J C a d b p, I, σ =>
      J (C.tr I.wk.wk (lift (lift σ))) (a.tr I σ) (d.tr I σ) (b.tr I σ) (p.tr I σ)
  | _, fstBeta B a b, I, σ => fstBeta (B.tr I.wk (lift σ)) (a.tr I σ) (b.tr I σ)
  | _, sndBeta B a b, I, σ => sndBeta (B.tr I.wk (lift σ)) (a.tr I σ) (b.tr I σ)
  | _, pairEta A B s, I, σ => pairEta (A.tr I σ) (B.tr I.wk (lift σ)) (s.tr I σ)
  | _, jBeta C a d, I, σ => jBeta (C.tr I.wk.wk (lift (lift σ))) (a.tr I σ) (d.tr I σ)
  | _, fnExtRefl A B f, I, σ => fnExtRefl (A.tr I σ) (B.tr I.wk (lift σ)) (f.tr I σ)
  | _, triangle A X B h s, I, σ =>
      triangle (A.tr I σ) (X.tr I σ) (B.tr I.wk (lift σ)) (h.tr I.wk.wk (lift (lift σ))) (s.tr I σ)
  | _, pi A B, I, σ => pi (A.tr I σ) (B.tr I.wk (lift σ))
  | _, lam A B b, I, σ => lam (A.tr I σ) (B.tr I.wk (lift σ)) (b.tr I.wk (lift σ))
  | _, app f a, I, σ => app (f.tr I σ) (a.tr I σ)
  | _, lamBeta b a, I, σ => lamBeta (b.tr I.wk (lift σ)) (a.tr I σ)
  | _, fnExt A B f f' h, I, σ =>
      fnExt (A.tr I σ) (B.tr I.wk (lift σ)) (f.tr I σ) (f'.tr I σ) (h.tr I σ)
  | _, fnExtBeta A B f f' h a, I, σ =>
      fnExtBeta (A.tr I σ) (B.tr I.wk (lift σ)) (f.tr I σ) (f'.tr I σ) (h.tr I σ) (a.tr I σ)
  | _, fnExtEta A B f f' p, I, σ =>
      fnExtEta (A.tr I σ) (B.tr I.wk (lift σ)) (f.tr I σ) (f'.tr I σ) (p.tr I σ)
  | _, fnExtTriangle A B f f' p a, I, σ =>
      fnExtTriangle (A.tr I σ) (B.tr I.wk (lift σ)) (f.tr I σ) (f'.tr I σ) (p.tr I σ) (a.tr I σ)
  | _, fnExtReflTriangle A B f a, I, σ =>
      fnExtReflTriangle (A.tr I σ) (B.tr I.wk (lift σ)) (f.tr I σ) (a.tr I σ)
  | _, univ, _, _ => univ
  | _, el a, I, σ => el (a.tr I σ)
  | _, code A, I, σ => code (A.tr I σ)
  | _, pack A a, I, σ => pack (A.tr I σ) (a.tr I σ)
  | _, unpack A x, I, σ => unpack (A.tr I σ) (x.tr I σ)
  | _, unpackPack A a, I, σ => unpackPack (A.tr I σ) (a.tr I σ)
  | _, packUnpack A x, I, σ => packUnpack (A.tr I σ) (x.tr I σ)
  | _, codeTriangle A x, I, σ => codeTriangle (A.tr I σ) (x.tr I σ)
  | _, ua a b f g h h', I, σ =>
      ua (a.tr I σ) (b.tr I σ) (f.tr I σ) (g.tr I σ) (h.tr I σ) (h'.tr I σ)
  | _, uaBeta a b f g h h' x, I, σ =>
      uaBeta (a.tr I σ) (b.tr I σ) (f.tr I σ) (g.tr I σ) (h.tr I σ) (h'.tr I σ) (x.tr I σ)
  | _, isSet p q, I, σ => isSet (p.tr I σ) (q.tr I σ)
  | _, nat, _, _ => nat
  | _, zero, _, _ => zero
  | _, succ n, I, σ => succ (n.tr I σ)
  | _, natRec C z s n, I, σ =>
      natRec (C.tr I.wk (lift σ)) (z.tr I σ) (s.tr I.wk.wk (lift (lift σ))) (n.tr I σ)
  | _, zeroBeta C z s, I, σ => zeroBeta (C.tr I.wk (lift σ)) (z.tr I σ) (s.tr I.wk.wk (lift
      (lift σ)))
  | _, succBeta C z s n, I, σ =>
      succBeta (C.tr I.wk (lift σ)) (z.tr I σ) (s.tr I.wk.wk (lift (lift σ))) (n.tr I σ)
  | _, split A B C c s, I, σ => split (A.tr I σ) (B.tr I.wk (lift σ)) (C.tr I.wk (lift σ))
      (c.tr I.wk.wk (lift (lift σ))) (s.tr I σ)
  | _, splitBeta A B C c a b, I, σ => splitBeta (A.tr I σ) (B.tr I.wk (lift σ))
      (C.tr I.wk (lift σ)) (c.tr I.wk.wk (lift (lift σ))) (a.tr I σ) (b.tr I σ)

theorem tr_ren (t : Exp S k) : ∀ (ρ : Nat → Nat) (I : Interp S S') (σ : Nat → Tm S'),
    (t.ren ρ).tr I σ = t.tr I fun i => σ (ρ i) := by
  induction t <;> intro ρ I σ <;> simp_all only [ren, tr, lift_ren]

theorem ren_tr (t : Exp S k) : ∀ (I : Interp S S') (σ : Nat → Tm S') (ρ : Nat → Nat),
    (t.tr I σ).ren ρ = t.tr (I.ren ρ) fun i => (σ i).ren ρ := by
  induction t <;> intro I σ ρ <;> simp_all only [ren, tr, ren_lift, Interp.ren_wk] <;> rfl

/-- Translation is compatible with weakening. -/
theorem wk_tr_lift (t : Exp S k) (I : Interp S S') (σ : Nat → Tm S') :
    t.wk.tr I.wk (lift σ) = (t.tr I σ).wk := by
  rw [wk, tr_ren, wk, ren_tr]; rfl

end Exp

/-- One interpretation after another.  The variables of the first are replaced by a
substitution. -/
def Interp.comp (I : Interp S S') (I' : Interp S' S'') (σ : Nat → Tm S'') : Interp S S'' where
  sym F := I'.sym (I.sym F)
  vertex v := (I.vertex v).tr I' σ
  point x := (I.point x).tr I' σ
  edge e := (I.edge e).tr I' σ
  rel p q := (I.rel p q).tr I' σ
  over e x y := (I.over e x y).tr I' σ

theorem Interp.comp_wk (I : Interp S S') (I' : Interp S' S'') (σ : Nat → Tm S'') :
    I.wk.comp I'.wk (lift σ) = (I.comp I' σ).wk := by
  have h : ∀ t : Tm S', t.wk.tr I'.wk (lift σ) = (t.tr I' σ).wk := fun t => t.wk_tr_lift _ _
  have hs : I'.wk.sym = I'.sym := rfl
  generalize I'.wk = J at h hs ⊢
  simp only [Interp.comp, Interp.mapTm, hs, h]

theorem Interp.lift_tr (τ : Nat → Tm S') (I' : Interp S' S'') (σ : Nat → Tm S'') :
    (fun i => (lift τ i).tr I'.wk (lift σ)) = lift fun i => (τ i).tr I' σ := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact Exp.wk_tr_lift _ _ _

namespace Exp

/-- The translation of a translation. -/
theorem tr_tr (t : Exp S k) : ∀ (I : Interp S S') (τ : Nat → Tm S') (I' : Interp S' S'')
    (σ : Nat → Tm S''), (t.tr I τ).tr I' σ = t.tr (I.comp I' σ) fun i => (τ i).tr I' σ := by
  induction t <;> intro I τ I' σ <;>
    simp_all only [tr, Interp.comp_wk, Interp.lift_tr] <;> rfl

/-- Substitution is the translation that keeps the constants. -/
theorem tr_self (t : Exp S k) : ∀ σ : Nat → Tm S, t.tr (.self S) σ = t.subst σ := by
  have h : (Interp.self S).wk = .self S := rfl
  induction t <;> intro σ <;> simp_all only [tr, subst] <;> rfl

/-- The translation that keeps constants and variables changes nothing. -/
theorem tr_self_var (t : Exp S k) : t.tr (.self S) .var = t := (t.tr_self _).trans t.subst_var

theorem tr_subst (t : Exp S k) (τ : Nat → Tm S) (I : Interp S S') (σ : Nat → Tm S') :
    (t.subst τ).tr I σ = t.tr I fun i => (τ i).tr I σ := by
  rw [← tr_self, tr_tr]; rfl

/-- Substitute after a translation. -/
theorem subst_tr (t : Exp S k) (I : Interp S S') (σ τ : Nat → Tm S') :
    (t.tr I σ).subst τ = t.tr (I.mapTm (Exp.subst · τ)) fun i => (σ i).subst τ := by
  rw [← tr_self, tr_tr]; simp only [Interp.comp, tr_self]; rfl

/-- Substituting for variables that the interpretation does not use. -/
theorem wk_wk_tr_subst (t : Exp S k) (I : Interp S S') (σ τ : Nat → Tm S')
    (h : ∀ i, τ (i + 2) = .var (i + 2)) :
    (t.tr I.wk.wk σ).subst τ = t.tr I.wk.wk fun i => (σ i).subst τ := by
  have e : ∀ s : Tm S', s.wk.wk.subst τ = s.wk.wk := fun s => by
    simp only [wk, ren_ren, subst_ren]
    rw [ren_eq_subst]
    exact subst_congr _ h
  rw [subst_tr]
  exact congrArg (t.tr · _) (I.mapTm_congr e)

theorem HasCode.tr {k : Kind} {A : Exp S k} (h : A.HasCode) (I : Interp S S') (σ : Nat → Tm S') :
    (A.tr I σ).HasCode := by
  have hs : ∀ {k : Kind} {A : Exp S k}, A.IsSmall → ∀ (I : Interp S S') (σ : Nat → Tm S'),
      (A.tr I σ).IsSmall := by
    intro k A
    induction A with
    | sig _ _ iA iB => exact fun h I σ => ⟨iA h.1 I σ, iB h.2 _ _⟩
    | pi _ _ iA iB => exact fun h I σ => ⟨iA h.1 I σ, iB h.2 _ _⟩
    | id _ _ _ iA => exact fun h I σ => iA h I σ
    | base | fam | el | nat => exact fun _ _ _ => trivial
    | _ => exact fun h => h.elim
  induction A generalizing I σ with
  | sig _ _ iA iB => exact ⟨iA h.1 I σ, iB h.2 _ _⟩
  | pi _ _ iA iB => exact ⟨hs h.1 I σ, iB h.2 _ _⟩
  | id _ _ _ => exact hs (A := _) h I σ
  | fam | el | nat => exact trivial
  | _ => exact h.elim

end Exp

/-! ## The translation of the defined path operations -/

namespace Tm

variable (I : Interp S S') (σ : Nat → Tm S')

theorem tr_inst (t : Exp S k) (a : Tm S) :
    (t.subst (inst a)).tr I σ = (t.tr I.wk (lift σ)).subst (inst (a.tr I σ)) := by
  have e : I.wk.mapTm (Exp.subst · (inst (a.tr I σ))) = I :=
    I.mapTm_congr (g := id) fun s => s.wk_inst _
  rw [Exp.tr_subst, Exp.subst_tr, e]
  refine congrArg (t.tr I) (funext ?_)
  rintro (_ | i)
  · rfl
  · exact (Exp.wk_inst (σ i) _).symm

theorem tr_inst₂ (t : Exp S k) (b p : Tm S) :
    (t.subst (inst₂ b p)).tr I σ =
      (t.tr I.wk.wk (lift (lift σ))).subst (inst₂ (b.tr I σ) (p.tr I σ)) := by
  have e : I.wk.wk.mapTm (Exp.subst · (inst₂ (b.tr I σ) (p.tr I σ))) = I :=
    I.mapTm_congr (g := id) fun s => s.wk_wk_inst₂ _ _
  rw [Exp.tr_subst, Exp.subst_tr, e]
  refine congrArg (t.tr I) (funext ?_)
  rintro (_ | _ | i)
  · rfl
  · rfl
  · exact (Exp.wk_wk_inst₂ (σ i) _ _).symm

theorem symm_tr (A : Ty S) (a b p : Tm S) :
    (symm A a b p).tr I σ = symm (A.tr I σ) (a.tr I σ) (b.tr I σ) (p.tr I σ) := by
  simp only [symm, Exp.tr, Exp.wk_tr_lift, lift_succ, lift_zero]; rfl

theorem trans_tr (A : Ty S) (a b c p q : Tm S) :
    (trans A a b c p q).tr I σ =
      trans (A.tr I σ) (a.tr I σ) (b.tr I σ) (c.tr I σ) (p.tr I σ) (q.tr I σ) := by
  simp only [trans, Exp.tr, Exp.wk_tr_lift, lift_succ, lift_zero]; rfl

theorem transport_tr (B : Ty S) (a b p x : Tm S) :
    (transport B a b p x).tr I σ =
      transport (B.tr I.wk (lift σ)) (a.tr I σ) (b.tr I σ) (p.tr I σ) (x.tr I σ) := by
  simp only [transport, Exp.tr, Exp.wk_tr_lift]

theorem map_tr (X : Ty S) (u a b p : Tm S) :
    (map X u a b p).tr I σ =
      map (X.tr I σ) (u.tr I.wk.wk (lift (lift σ))) (a.tr I σ) (b.tr I σ) (p.tr I σ) := by
  simp only [map, Exp.tr, Exp.wk_tr_lift, tr_inst₂]

private theorem tr_ext₂ {σ τ : Nat → Tm S'} {I : Interp S S'} (h : Tm S) (h₀ : σ 0 = τ 0)
    (h₁ : σ 1 = τ 1) (h₂ : ∀ i, σ (i + 2) = τ (i + 2)) : h.tr I σ = h.tr I τ :=
  congrArg (h.tr I) (funext fun
    | 0 => h₀
    | 1 => h₁
    | i + 2 => h₂ i)

private theorem wk_wk_keep (t : Tm S') {τ : Nat → Tm S'} (h : ∀ i, τ (i + 2) = .var (i + 2)) :
    t.wk.wk = t.wk.wk.subst τ := by
  simp only [Exp.wk, Exp.ren_ren, Exp.subst_ren]
  rw [Exp.ren_eq_subst]
  exact Exp.subst_congr _ fun i => (h i).symm

theorem onSnd_tr (h a : Tm S) : (onSnd h a).tr I.wk.wk (lift (lift σ)) =
    onSnd (h.tr I.wk.wk (lift (lift σ))) (a.tr I σ) := by
  simp only [onSnd, Exp.tr_subst]
  refine Eq.trans ?_ (Exp.wk_wk_tr_subst h I _ _ (by intro i; rfl)).symm
  refine tr_ext₂ h rfl ?_ fun i => ?_
  · simp only [cons_succ, cons_zero, Exp.wk_tr_lift, lift_succ, lift_zero]; rfl
  · exact wk_wk_keep _ fun _ => rfl

theorem wkUnder_tr (B : Ty S) : (B.ren (liftRen Nat.succ)).tr I.wk.wk (lift (lift σ)) =
    (B.tr I.wk (lift σ)).ren (liftRen Nat.succ) := by
  rw [Exp.tr_ren, Exp.ren_tr, Interp.ren_wk]
  refine congrArg (B.tr I.wk.wk) (funext ?_)
  rintro (_ | i)
  · rfl
  · simp only [liftRen_succ, lift_succ, Exp.wk, Exp.ren_ren]

theorem onFst_tr (B : Ty S) (h a z : Tm S) : (onFst B h a z).tr I.wk.wk (lift (lift σ)) =
    onFst (B.tr I.wk (lift σ)) (h.tr I.wk.wk (lift (lift σ))) (a.tr I σ) (z.tr I σ) := by
  simp only [onFst, Exp.tr_subst h]
  refine Eq.trans ?_ (Exp.wk_wk_tr_subst h I _ _ (by intro i; rfl)).symm
  refine tr_ext₂ h ?_ rfl fun i => ?_
  · simp only [cons_zero, transport_tr, Exp.wk_tr_lift, wkUnder_tr]; rfl
  · exact wk_wk_keep _ fun _ => rfl

theorem pairVars_tr (B : Ty S) :
    (pairVars B).tr I.wk.wk (lift (lift σ)) = pairVars (B.tr I.wk (lift σ)) := by
  simp only [pairVars, Exp.tr, wkUnder_tr]; rfl

theorem onPair_tr (h : Tm S) :
    (onPair h).tr I.wk.wk (lift (lift σ)) = onPair (h.tr I.wk.wk (lift (lift σ))) := by
  simp only [onPair, Exp.tr_subst]
  refine Eq.trans ?_ (Exp.wk_wk_tr_subst h I _ _ (by intro i; rfl)).symm
  refine tr_ext₂ h rfl rfl fun i => ?_
  exact wk_wk_keep _ fun _ => rfl

theorem map₂_tr (X B : Ty S) (h a a' p z z' q : Tm S) :
    (map₂ X B h a a' p z z' q).tr I σ = map₂ (X.tr I σ) (B.tr I.wk (lift σ))
      (h.tr I.wk.wk (lift (lift σ))) (a.tr I σ) (a'.tr I σ) (p.tr I σ) (z.tr I σ) (z'.tr I σ)
      (q.tr I σ) := by
  simp only [map₂, at₂, trans_tr, symm_tr, map_tr, onSnd_tr, onFst_tr, tr_inst₂,
    transport_tr, Exp.tr, Exp.wk_tr_lift]

theorem obsEta_tr (A X B : Ty S) (h s : Tm S) : (obsEta A X B h s).tr I σ =
    obsEta (A.tr I σ) (X.tr I σ) (B.tr I.wk (lift σ)) (h.tr I.wk.wk (lift (lift σ)))
      (s.tr I σ) := by
  simp only [obsEta, map_tr, onPair_tr, Exp.tr]

theorem obsBeta_tr (X B : Ty S) (h s : Tm S) : (obsBeta X B h s).tr I σ =
    obsBeta (X.tr I σ) (B.tr I.wk (lift σ)) (h.tr I.wk.wk (lift (lift σ))) (s.tr I σ) := by
  simp only [obsBeta, map₂_tr, Exp.tr]

theorem valueAt_tr (B : Ty S) (f f' p a : Tm S) : (valueAt B f f' p a).tr I σ =
    valueAt (B.tr I.wk (lift σ)) (f.tr I σ) (f'.tr I σ) (p.tr I σ) (a.tr I σ) := by
  simp only [valueAt, map_tr, tr_inst, Exp.tr, Exp.wk_tr_lift]; rfl

theorem reflFam_tr (A B : Ty S) (f : Tm S) :
    (reflFam A B f).tr I σ = reflFam (A.tr I σ) (B.tr I.wk (lift σ)) (f.tr I σ) := by
  simp only [reflFam, Exp.tr, Exp.wk_tr_lift]; rfl

theorem valueVar_tr (B : Ty S) (f g p : Tm S) : (valueVar B f g p).tr I.wk (lift σ) =
    valueVar (B.tr I.wk (lift σ)) (f.tr I σ) (g.tr I σ) (p.tr I σ) := by
  simp only [valueAt_tr, Exp.wk_tr_lift, wkUnder_tr]; rfl

theorem values_tr (A B : Ty S) (f g p : Tm S) : (values A B f g p).tr I σ =
    values (A.tr I σ) (B.tr I.wk (lift σ)) (f.tr I σ) (g.tr I σ) (p.tr I σ) := by
  rw [values, Exp.tr, valueVar_tr]
  simp only [Exp.tr, Exp.wk_tr_lift, lift_zero]; rfl

theorem extEta_tr (A B : Ty S) (f f' p a : Tm S) : (extEta A B f f' p a).tr I σ =
    extEta (A.tr I σ) (B.tr I.wk (lift σ)) (f.tr I σ) (f'.tr I σ) (p.tr I σ) (a.tr I σ) := by
  simp only [extEta, map_tr, tr_inst, Exp.tr, valueAt_tr, values_tr, Exp.wk_tr_lift, wkUnder_tr]
  rfl

theorem extEtaBeta_tr (A B : Ty S) (f f' p a : Tm S) : (extEtaBeta A B f f' p a).tr I σ =
    extEtaBeta (A.tr I σ) (B.tr I.wk (lift σ)) (f.tr I σ) (f'.tr I σ) (p.tr I σ) (a.tr I σ) := by
  simp only [extEtaBeta, trans_tr, tr_inst, Exp.tr, valueAt_tr, values_tr, Exp.wk_tr_lift,
    wkUnder_tr]
  rfl

theorem valueRuleRefl_tr (A B : Ty S) (f a : Tm S) : (valueRuleRefl A B f a).tr I σ =
    valueRuleRefl (A.tr I σ) (B.tr I.wk (lift σ)) (f.tr I σ) (a.tr I σ) := by
  simp only [valueCenter, valueAlong, valueRefl, Ty.pathsAt, trans_tr, symm_tr, map_tr, tr_inst,
    Exp.tr, valueAt_tr, reflFam_tr, Exp.wk_tr_lift, wkUnder_tr]
  rfl

theorem _root_.ComputationalPaths.DependentPath.Ty.valueRule_tr (A B : Ty S) (f g k a : Tm S) :
    (Ty.valueRule A B f g k a).tr I σ = Ty.valueRule (A.tr I σ) (B.tr I.wk (lift σ)) (f.tr I σ)
      (g.tr I σ) (k.tr I σ) (a.tr I σ) := by
  simp only [Ty.valueRule, Ty.pathsAt, tr_inst, Exp.tr, valueAt_tr]

theorem unpackEta_tr (A : Ty S) (x : Tm S) :
    (unpackEta A x).tr I σ = unpackEta (A.tr I σ) (x.tr I σ) := by
  simp only [unpackEta, map_tr, Exp.tr, Exp.wk_tr_lift]; rfl

end Tm

theorem Ty.atSucc_tr (C : Ty S) (I : Interp S S') (σ : Nat → Tm S') :
    (Ty.atSucc C).tr I.wk.wk (lift (lift σ)) = Ty.atSucc (C.tr I.wk (lift σ)) := by
  have e : I.wk.mapTm (Exp.subst · (cons (.succ (.var 1)) fun i => .var (i + 2))) = I.wk.wk :=
    I.mapTm_congr (f := fun s => s.wk.subst _) (g := fun s => s.wk.wk) fun s => by
      simp only [Exp.wk, Exp.subst_ren, Exp.ren_ren]; exact (Exp.ren_eq_subst _ _).symm
  simp only [Ty.atSucc]
  rw [Exp.tr_subst, Exp.subst_tr, e]
  refine congrArg (C.tr I.wk.wk) (funext ?_)
  rintro (_ | i)
  · rfl
  · simp only [cons_succ, lift_succ, Exp.wk, Exp.ren_ren, Exp.subst_ren, Exp.tr]
    exact Exp.ren_eq_subst _ _

theorem Exp.atPair_tr (C : Ty S) (B : Ty S) (I : Interp S S') (σ : Nat → Tm S') :
    (C.atPair B).tr I.wk.wk (lift (lift σ)) =
      (C.tr I.wk (lift σ)).atPair (B.tr I.wk (lift σ)) := by
  have e : I.wk.mapTm (Exp.subst · (cons (Tm.pairVars (B.tr I.wk (lift σ)))
      fun i => .var (i + 2))) = I.wk.wk :=
    I.mapTm_congr (f := fun s => s.wk.subst _) (g := fun s => s.wk.wk) fun s => by
      simp only [Exp.wk, Exp.subst_ren, Exp.ren_ren]; exact (Exp.ren_eq_subst _ _).symm
  simp only [Exp.atPair]
  rw [Exp.tr_subst, Exp.subst_tr, e]
  refine congrArg (C.tr I.wk.wk) (funext ?_)
  rintro (_ | i)
  · exact Tm.pairVars_tr _ _ _
  · simp only [cons_succ, lift_succ, Exp.wk, Exp.ren_ren, Exp.subst_ren, Exp.tr]
    exact Exp.ren_eq_subst _ _

/-! ## Base paths -/

/-- The term of a base path, with the terms of an interpretation for its vertices and edges. -/
def Interp.path (I : Interp S S') : {v w : G.Vertex} → BasePath G v w → Tm S'
  | _, _, .edge e => I.edge e
  | _, _, .refl v => .refl (I.vertex v)
  | _, _, .symm (v := v) (w := w) p => Tm.symm .base (I.vertex v) (I.vertex w) (I.path p)
  | _, _, .trans (v := v) (w := w) (x := x) p q =>
      Tm.trans .base (I.vertex v) (I.vertex w) (I.vertex x) (I.path p) (I.path q)

theorem quote_tr (I : Interp S S') (σ : Nat → Tm S') {v w : G.Vertex} (p : BasePath G v w) :
    (quote S p).tr I σ = I.path p := by
  induction p with
  | edge e => rfl
  | refl v => rfl
  | symm p ih => simp only [quote, Interp.path, Tm.symm_tr, Exp.tr, ih]
  | trans p q ih ih' => simp only [quote, Interp.path, Tm.trans_tr, Exp.tr, ih, ih']

theorem Interp.path_ren (I : Interp S S') (ρ : Nat → Nat) {v w : G.Vertex} (p : BasePath G v w) :
    (I.path p).ren ρ = (I.ren ρ).path p := by
  rw [← quote_tr I .var, Exp.ren_tr, quote_tr]

end ComputationalPaths.DependentPath
