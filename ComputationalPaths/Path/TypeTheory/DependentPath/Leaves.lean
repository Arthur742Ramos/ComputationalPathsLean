/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Triangle

/-!
# Regularity, and the base components of a term

* `Derivable.regular`: the type of a derivable term is a derivable type.
* `Shape`: which components of a type are of base type.  A path `π` through the
  pairs of a type, a list of left and right turns, leads to a component `app π u` of
  every term `u` of that type.
* `Same`: the relation "there is a path between these two closed paths of the base",
  with the groupoid laws.  All premises of these laws are typed paths, because
  regularity gives the rest.
* `Connected.map_const`, `Connected.map_end` and `Connected.map_square`: applying a
  constant term, applying the end itself, and naturality.
-/

-- Lean 4.37's sparse matcher depends on choice through core bitwise arithmetic.
-- Use ordinary constructor splitting to retain constructive axiom dependencies.
set_option backward.match.sparseCases false

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-! ## Regularity -/

namespace Derivable

/-- The parts of a judgement are derivable. -/
private def Regular (R : Relations G) : Judgement S → Prop
  | ctx Γ => ∀ i A, Lookup Γ i A → Derivable R (ty Γ A)
  | ty Γ _ => Derivable R (ctx Γ)
  | tm Γ _ A => Derivable R (ctx Γ) ∧ Derivable R (ty Γ A)

private theorem regular_aux {j : Judgement S} (h : Derivable R j) : Regular R j := by
  induction h with
  | nil => exact fun _ _ l => nomatch l
  | cons hΓ hA ih _ =>
      intro i B l
      cases l with
      | zero => exact hA.wk_ty (hΓ.cons hA)
      | succ l => exact (ih _ _ l).wk_ty (hΓ.cons hA)
  | base h _ => exact h
  | fam _ _ ih => exact ih.1
  | sig _ _ ih _ => exact ih
  | id _ _ _ ih _ _ => exact ih
  | var h l ih => exact ⟨h, ih _ _ l⟩
  | vertex v h _ => exact ⟨h, .base h⟩
  | point x h _ => exact ⟨h, .fam _ (.vertex _ h)⟩
  | edge e h _ => exact ⟨h, .id (.base h) (.vertex _ h) (.vertex _ h)⟩
  | rel h _ _ =>
      exact ⟨h, .id (.id (.base h) (.vertex _ h) (.vertex _ h)) (.quote h _) (.quote h _)⟩
  | @over Γ F v w e x y h _ _ =>
      have hb := Derivable.base (R := R) (S := S) h
      exact ⟨h, .id (.fam _ (.vertex _ h))
        (.transport h hb (B := .fam F (.var 0)) (.fam F (.var (h.cons hb) .zero)) (.vertex _ h)
          (.vertex _ h) (.edge e h) (.point x h)) (.point y h)⟩
  | pair hA hB _ _ ih _ _ _ => exact ⟨ih, .sig hA hB⟩
  | fst hA _ _ ih _ _ => exact ⟨ih, hA⟩
  | snd hA hB hs ih _ _ => exact ⟨ih, .inst_ty ih hB (.fst hA hB hs)⟩
  | refl hA ha ih _ => exact ⟨ih, .id hA ha ha⟩
  | @J Γ A C a b d p hA ha hb hp hC _ ih _ _ _ _ _ =>
      refine ⟨ih, hC.subStable Γ (inst₂ b p) ih (((SubOk.id ih).cons (A := A)
        (by rwa [A.subst_var])).cons (A := .id A.wk a.wk (.var 0)) ?_)⟩
      simpa [Exp.subst, wk_subst_cons, Exp.subst_var] using hp
  | fstBeta hA hB ha hb ih _ _ _ => exact ⟨ih, .id hA (.fst hA hB (.pair hA hB ha hb)) ha⟩
  | sndBeta hA hB ha hb ih _ _ _ =>
      have hs := Derivable.pair hA hB ha hb
      exact ⟨ih, .id (.inst_ty ih hB ha) (.transport ih hA hB (.fst hA hB hs) ha
        (.fstBeta hA hB ha hb) (.snd hA hB hs)) hb⟩
  | pairEta hA hB hs ih _ _ =>
      exact ⟨ih, .id (.sig hA hB) (.pair hA hB (.fst hA hB hs) (.snd hA hB hs)) hs⟩
  | jBeta hA ha hC hd ih _ _ ihd => exact ⟨ih, .id ihd.2 (.J hA ha ha (.refl hA ha) hC hd) hd⟩
  | fnExtRefl _ _ _ _ _ hv hv' _ _ _ iv _ => exact ⟨iv.1, .id iv.2 hv hv'⟩
  | triangle _ _ _ _ _ _ _ hE hE' _ _ _ _ _ iE _ => exact ⟨iE.1, .id iE.2 hE hE'⟩
  | pi _ _ _ ih _ => exact ih
  | lam hF hA hB _ ih _ _ => exact ⟨ih, .pi hF hA hB⟩
  | app _ _ hB _ ha ih _ _ _ => exact ⟨ih, .inst_ty ih hB ha⟩
  | lamBeta hF hA hB hb ha ih _ _ _ =>
      exact ⟨ih, .id (.inst_ty ih hB ha) (.app hF hA hB (.lam hF hA hB hb) ha) (.inst_tm ih hb ha)⟩
  | fnExt hF hA hB hf hf' _ ih _ _ _ _ => exact ⟨ih, .id (.pi hF hA hB) hf hf'⟩
  | fnExtBeta _ _ _ _ _ _ _ _ hv hv' _ _ _ _ _ _ iv _ => exact ⟨iv.1, .id iv.2 hv hv'⟩
  | fnExtEta hF hE _ hA hB hf hf' hp hv ih _ _ _ _ _ =>
      exact ⟨ih, .id (.id (.pi hF hA hB) hf hf')
        (.fnExt hF hA hB hf hf' (.lam hF hA (.id hB (.app_var hF ih hA hB hf)
          (.app_var hF ih hA hB hf')) hv)) hp⟩
  | fnExtTriangle _ _ _ _ _ _ _ _ _ _ hv hv' _ _ _ _ _ _ iv _ =>
      exact ⟨iv.1, .id iv.2 hv hv'⟩
  | fnExtReflTriangle _ _ _ _ _ _ _ _ hv hv' _ _ _ _ iv _ => exact ⟨iv.1, .id iv.2 hv hv'⟩
  | univ _ h _ => exact h
  | el _ _ ih => exact ih.1
  | code hU _ _ ih => exact ⟨ih, .univ hU ih⟩
  | pack hU s hA _ ih _ => exact ⟨ih, .el hU (.code hU s hA)⟩
  | unpack _ _ hA _ ih _ => exact ⟨ih, hA⟩
  | unpackPack hU s hA ha ih _ => exact ⟨ih, .id hA (.unpack hU s hA (.pack hU s hA ha)) ha⟩
  | packUnpack hU s hA hx ih ix => exact ⟨ih, .id ix.2 (.pack hU s hA (.unpack hU s hA hx)) hx⟩
  | codeTriangle _ _ _ _ _ hv hv' _ _ iv _ => exact ⟨iv.1, .id iv.2 hv hv'⟩
  | ua hU _ ha hb _ _ _ _ ih _ _ _ _ _ => exact ⟨ih.1, .id (.univ hU ih.1) ha hb⟩
  | uaBeta hU hF ha hb hf hg hh hh' hx ih _ _ _ _ _ _ =>
      have hA := Derivable.el hU ha
      have h₀ := ih.1.cons (.univ hU ih.1)
      have t := Derivable.transport ih.1 (.univ hU ih.1) (.el hU (.var h₀ .zero)) ha hb
        (.ua hU hF ha hb hf hg hh hh') hx
      have v := Derivable.app hF hA (.el hU (hb.wk_tm (ih.1.cons hA))) hf hx
      simp only [Exp.subst, Exp.wk_inst] at v
      exact ⟨ih.1, .id (.el hU hb) t v⟩
  | isSet _ _ _ hp hq ih ip _ => exact ⟨ih, .id ip.2 hp hq⟩
  | nat _ h _ => exact h
  | zero hN h _ => exact ⟨h, .nat hN h⟩
  | succ _ _ ih => exact ih
  | natRec _ hC _ _ hn _ _ _ ih => exact ⟨ih.1, .inst_ty ih.1 hC hn⟩
  | zeroBeta hN hC hz hs _ iz _ =>
      exact ⟨iz.1, .id iz.2 (.natRec hN hC hz hs (.zero hN iz.1)) hz⟩
  | succBeta hN hC hz hs hn _ iz _ _ =>
      refine ⟨iz.1, .id (.inst_ty iz.1 hC (.succ hN hn)) (.natRec hN hC hz hs (.succ hN hn)) ?_⟩
      have hr := Derivable.natRec hN hC hz hs hn
      have := hs.subStable _ (inst₂ _ _) iz.1 (((SubOk.id iz.1).cons (A := .nat) hn).cons hr)
      rwa [Ty.atSucc_inst₂] at this
  | split _ _ _ hC _ hs _ _ _ _ is => exact ⟨is.1, .inst_ty is.1 hC hs⟩
  | @splitBeta Γ A B C c a b hS hA hB hC hc ha hb ih _ _ _ _ _ =>
      have hp := Derivable.pair hA hB ha hb
      refine ⟨ih, .id (.inst_ty ih hC hp) (.split hS hA hB hC hc hp) ?_⟩
      have := hc.subStable _ (inst₂ a b) ih (((SubOk.id ih).cons (A := A)
        (by rwa [A.subst_var])).cons hb)
      rwa [Exp.atPair_inst₂] at this

/-- **Regularity.**  The type of a derivable term is derivable, and so is its
context. -/
theorem regular {Γ : Ctx S} {A : Ty S} {a : Tm S} (h : Derivable R (tm Γ a A)) :
    Derivable R (ctx Γ) ∧ Derivable R (ty Γ A) := h.regular_aux

theorem ctx_of_ty {Γ : Ctx S} {A : Ty S} (h : Derivable R (ty Γ A)) : Derivable R (ctx Γ) :=
  h.regular_aux

theorem sig_inv {Γ : Ctx S} {A B : Ty S} (h : Derivable R (ty Γ (.sig A B))) :
    Derivable R (ty Γ A) ∧ Derivable R (ty (A :: Γ) B) := by
  cases h with | sig h h' => exact ⟨h, h'⟩

theorem nat_inv {Γ : Ctx S} (h : Derivable R (ty Γ .nat)) : S.Numbers := by
  cases h with | nat hN _ => exact hN

theorem id_inv {Γ : Ctx S} {A : Ty S} {a b : Tm S} (h : Derivable R (ty Γ (.id A a b))) :
    Derivable R (ty Γ A) ∧ Derivable R (tm Γ a A) ∧ Derivable R (tm Γ b A) := by
  cases h with | id h h' h'' => exact ⟨h, h', h''⟩

end Derivable

/-! ## Components of base type -/

/-- The shape of a type: a component of base type, a pair, or anything else. -/
inductive Shape where
  /-- The base type. -/
  | leaf
  /-- A pair type. -/
  | node (l r : Shape)
  /-- A family or an identity type. -/
  | none

/-- The shape of a type. -/
def shape : {k : Kind} → Exp S k → Shape
  | _, .base => .leaf
  | _, .sig A B => .node (shape A) (shape B)
  | _, _ => .none

@[simp] theorem shape_subst {k : Kind} (t : Exp S k) : ∀ σ : Nat → Tm S,
    shape (t.subst σ) = shape t := by
  induction t <;> intro σ <;> simp_all only [Exp.subst, shape]

@[simp] theorem shape_ren {k : Kind} (t : Exp S k) (ρ : Nat → Nat) :
    shape (t.ren ρ) = shape t := by
  rw [Exp.ren_eq_subst, shape_subst]

/-- The path `π` leads to a component of base type. -/
def Shape.At : Shape → List Bool → Prop
  | leaf, [] => True
  | node l _, false :: π => l.At π
  | node _ r, true :: π => r.At π
  | _, _ => False

/-- The component of a term at the end of a path. -/
def app : List Bool → Tm S → Tm S
  | [], u => u
  | false :: π, u => app π (.fst u)
  | true :: π, u => app π (.snd u)

@[simp] theorem app_subst (π : List Bool) : ∀ (u : Tm S) (σ : Nat → Tm S),
    (app π u).subst σ = app π (u.subst σ) := by
  induction π with
  | nil => intros; rfl
  | cons b π ih => cases b <;> exact fun u σ => ih _ _

@[simp] theorem app_ren (π : List Bool) (u : Tm S) (ρ : Nat → Nat) :
    (app π u).ren ρ = app π (u.ren ρ) := by
  rw [Exp.ren_eq_subst, Exp.ren_eq_subst, app_subst]

theorem Derivable.leaf {Γ : Ctx S} (π : List Bool) : ∀ {A : Ty S} {u : Tm S},
    Derivable R (tm Γ u A) → (shape A).At π → Derivable R (tm Γ (DependentPath.app π u) .base) := by
  induction π with
  | nil =>
      intro A u hu h
      cases A with
      | base => exact hu
      | _ => exact h.elim
  | cons b π ih =>
      intro A u hu h
      cases A with
      | sig A B =>
          obtain ⟨hA, hB⟩ := hu.regular.2.sig_inv
          cases b with
          | false => exact ih (.fst hA hB hu) h
          | true => exact ih (.snd hA hB hu) (by rw [shape_subst]; exact h)
      | base => cases b <;> exact h.elim
      | _ => cases b <;> exact h.elim

/-! ## Closed paths of the base -/

/-- `p` is a closed path of the base from `a` to `b`. -/
abbrev IsPath (R : Relations G) (a b p : Tm S) : Prop := Derivable R (tm [] p (.id .base a b))

/-- The closed paths `p` and `q` from `a` to `b` in the base are connected. -/
abbrev Same (R : Relations G) (a b p q : Tm S) : Prop := Connected R [] (.id .base a b) p q

/-- Composition in the base. -/
abbrev Tm.tr (a b c p q : Tm S) : Tm S := Tm.trans .base a b c p q

/-- Inversion in the base. -/
abbrev Tm.sy (a b p : Tm S) : Tm S := Tm.symm .base a b p

section Paths

variable {a b c d p p' q q' r : Tm S}

private theorem hB : Derivable R (S := S) (ty [] .base) := .base .nil

theorem IsPath.left (h : IsPath R a b p) : Derivable R (tm [] a .base) := h.regular.2.id_inv.2.1

theorem IsPath.right (h : IsPath R a b p) : Derivable R (tm [] b .base) := h.regular.2.id_inv.2.2

theorem IsPath.refl (h : Derivable R (tm [] a .base)) : IsPath R a a (.refl a) :=
  Derivable.refl hB h

theorem IsPath.tr (h : IsPath R a b p) (h' : IsPath R b c q) : IsPath R a c (Tm.tr a b c p q) :=
  .trans .nil hB h.left h.right h'.right h h'

theorem IsPath.sy (h : IsPath R a b p) : IsPath R b a (Tm.sy a b p) :=
  .symm .nil hB h.left h.right h

theorem IsPath.quote {v w : G.Vertex} (r : BasePath G v w) :
    IsPath R (S := S) (.vertex v) (.vertex w) (quote S r) := Derivable.quote .nil r

namespace Same

theorem isPath (h : Same R a b p q) : IsPath R a b p ∧ IsPath R a b q := by
  obtain ⟨t, h⟩ := h
  exact h.regular.2.id_inv.2

theorem rfl (h : IsPath R a b p) : Same R a b p p := Connected.rfl h.regular.2 h

theorem sym (h : Same R a b p q) : Same R a b q p :=
  Connected.sym .nil h.isPath.1.regular.2 h.isPath.1 h.isPath.2 h

theorem trans (h : Same R a b p q) (h' : Same R a b q r) : Same R a b p r :=
  Connected.tr .nil h.isPath.1.regular.2 h.isPath.1 h.isPath.2 h'.isPath.2 h h'

theorem tr (h : Same R a b p p') (h' : Same R b c q q') :
    Same R a c (Tm.tr a b c p q) (Tm.tr a b c p' q') :=
  .trans_congr .nil hB h.isPath.1.left h.isPath.1.right h'.isPath.1.right h.isPath.1 h.isPath.2
    h'.isPath.1 h'.isPath.2 h h'

theorem sy (h : Same R a b p p') : Same R b a (Tm.sy a b p) (Tm.sy a b p') :=
  .symm_congr .nil hB h.isPath.1.left h.isPath.1.right h.isPath.1 h.isPath.2 h

theorem tr_left (h : Same R a b p p') (h' : IsPath R b c q) :
    Same R a c (Tm.tr a b c p q) (Tm.tr a b c p' q) := h.tr (.rfl h')

theorem tr_right (h : IsPath R a b p) (h' : Same R b c q q') :
    Same R a c (Tm.tr a b c p q) (Tm.tr a b c p q') := tr (.rfl h) h'

theorem assoc (h : IsPath R a b p) (h' : IsPath R b c q) (h'' : IsPath R c d r) :
    Same R a d (Tm.tr a c d (Tm.tr a b c p q) r) (Tm.tr a b d p (Tm.tr b c d q r)) :=
  Connected.assoc .nil hB h.left h.right h'.right h''.right h h' h''

theorem refl_tr (h : IsPath R a b p) : Same R a b (Tm.tr a a b (.refl a) p) p :=
  .refl_trans .nil hB h.left h.right h

theorem tr_refl (h : IsPath R a b p) : Same R a b (Tm.tr a b b p (.refl b)) p :=
  .trans_refl .nil hB h.left h.right h

/-- `p⁻¹ ⬝ (p ⬝ q) = q`. -/
theorem sy_tr_cancel (h : IsPath R a b p) (h' : IsPath R b c q) :
    Same R b c (Tm.tr b a c (Tm.sy a b p) (Tm.tr a b c p q)) q :=
  (assoc h.sy h h').sym.trans
    ((tr_left (.symm_trans .nil hB h.left h.right h) h').trans (refl_tr h'))

/-- `p ⬝ (p⁻¹ ⬝ q) = q`. -/
theorem tr_sy_cancel (h : IsPath R a b p) (h' : IsPath R a c q) :
    Same R a c (Tm.tr a b c p (Tm.tr b a c (Tm.sy a b p) q)) q :=
  (assoc h h.sy h').sym.trans
    ((tr_left (.trans_symm .nil hB h.left h.right h) h').trans (refl_tr h'))

theorem cancel_left (h : IsPath R a b p) (h₁ : IsPath R b c q) (h₂ : IsPath R b c q')
    (e : Same R a c (Tm.tr a b c p q) (Tm.tr a b c p q')) : Same R b c q q' :=
  (sy_tr_cancel h h₁).sym.trans ((tr_right h.sy e).trans (sy_tr_cancel h h₂))

/-- Two paths of which one is a base path. -/
theorem sy_tr (h : IsPath R a b p) : Same R b b (Tm.tr b a b (Tm.sy a b p) p) (.refl b) :=
  .symm_trans .nil hB h.left h.right h

end Same

end Paths

/-! ## Applied terms in the context of a motive -/

section Square

variable {A X : Ty S} {a b p u x y k t : Tm S}

/-- A term with an end and a path, weakened to the context of a motive under
these two variables. -/
abbrev Exp.wkOver {k : Kind} (u : Exp S k) : Exp S k :=
  (u.ren (liftRen (liftRen Nat.succ))).ren (liftRen (liftRen Nat.succ))

theorem wkOver_lift_inst₂ {k : Kind} (u : Exp S k) (b p : Tm S) :
    u.wkOver.subst (lift (lift (inst₂ b p))) = u := by
  rw [Exp.wkOver, Exp.ren_ren, Exp.subst_ren]
  exact (Exp.subst_congr _ (by rintro (_ | _ | i) <;> rfl)).trans u.subst_var

theorem wkOver_end {k : Kind} (u : Exp S k) : u.wkOver.subst (inst₂ (.var 1) (.var 0)) = u := by
  rw [Exp.wkOver, Exp.ren_ren, Exp.subst_ren]
  exact (Exp.subst_congr _ (by rintro (_ | _ | i) <;> rfl)).trans u.subst_var

theorem wkOver_inst₂ {k : Kind} (u : Exp S k) (b p : Tm S) :
    u.wkOver.subst (inst₂ b.wk.wk p.wk.wk) = (u.subst (inst₂ b p)).wk.wk := by
  have e := fun (u : Exp S k) (b p : Tm S) => (Derivable.inst₂_ren u b p Nat.succ).symm
  exact (e _ _ _).trans (congrArg Exp.wk (e u b p))

theorem wk₂_wkOver {k : Kind} (u : Exp S k) : u.wk.wk.wkOver = u.wk.wk.wk.wk := by
  simp only [Exp.wkOver, Exp.wk, Exp.ren_ren]
  rw [Exp.ren_eq_subst, Exp.ren_eq_subst]
  exact Exp.subst_congr _ fun i => rfl

/-- The path that `u` gives, along the path variable. -/
theorem Derivable.mapOver {Γ : Ctx S} {X : Ty S} (hΓ : Derivable R (ctx Γ))
    (hA : Derivable R (ty Γ A)) (ha : Derivable R (tm Γ a A)) (hX : Derivable R (ty Γ X))
    (hu : Derivable R (tm (DependentPath.pathCtx Γ A a) u X.wk.wk)) :
    Derivable R (tm (DependentPath.pathCtx Γ A a)
      (Tm.map X.wk.wk u.wkOver a.wk.wk (.var 1) (.var 0))
      (.id X.wk.wk (u.subst (inst₂ a (.refl a))).wk.wk u)) := by
  have hc := Derivable.pathCtx hΓ hA ha
  have h₁ := pathCtx_ren hA.renStable ha.renStable (hΓ.cons hA) (RenOk.wk Γ A)
  have h₂ := pathCtx_ren (hA.wk_ty (.cons hΓ hA)).renStable (ha.wk_tm (.cons hΓ hA)).renStable
    hc (RenOk.wk _ _)
  have hu' := (hu.renStable _ _ h₁.1 h₁.2).renStable _ _ h₂.1 h₂.2
  rw [show (X.wk.wk.ren _).ren _ = X.wk.wk.wkOver from rfl, wk₂_wkOver] at hu'
  have := Derivable.map (X := X.wk.wk) hc (.wk₂_ty hΓ hA ha hA) (.wk₂_ty hΓ hA ha hX)
    (.wk₂_tm hΓ hA ha ha) (.endVar hΓ hA ha) (.pathVar hΓ hA ha) hu'
  rw [wkOver_end] at this
  rwa [show (Exp.refl a.wk.wk) = (Exp.refl a).wk.wk from rfl, wkOver_inst₂] at this

theorem mapOver_inst₂ (X : Ty S) (u a b p : Tm S) :
    (Tm.map X.wk.wk u.wkOver a.wk.wk (.var 1) (.var 0)).subst (inst₂ b p) =
      Tm.map X u a b p := by
  rw [Tm.map_subst, wkOver_lift_inst₂, Exp.wk_wk_inst₂, Exp.wk_wk_inst₂]; rfl

variable (hA : Derivable R (ty [] A)) (ha : Derivable R (tm [] a A))
include hA ha

/-- `Derivable.mapOver` for the base type, in the empty context. -/
theorem Derivable.mapVar (hu : Derivable R (tm (DependentPath.pathCtx [] A a) u .base)) :
    Derivable R (tm (DependentPath.pathCtx [] A a)
      (Tm.map .base u.wkOver a.wk.wk (.var 1) (.var 0))
      (.id .base (u.subst (inst₂ a (.refl a))).wk.wk u)) :=
  .mapOver (X := .base) .nil hA ha (.base .nil) hu

omit hA ha in
theorem mapVar_inst₂ (u a b p : Tm S) :
    (Tm.map .base u.wkOver a.wk.wk (.var 1) (.var 0)).subst (inst₂ b p) =
      Tm.map .base u a b p := mapOver_inst₂ .base u a b p

variable (hb : Derivable R (tm [] b A)) (hp : Derivable R (tm [] p (.id A a b)))
include hb hp

/-- A term that does not use the path gives the identity path. -/
theorem Same.map_const (ht : Derivable R (tm [] t .base)) :
    Same R t t (Tm.map .base t.wk.wk a b p) (.refl t) := by
  have hc := Derivable.pathCtx .nil hA ha
  have ht' := Derivable.wk₂_tm .nil hA ha ht
  have h₀ := Connected.map_refl .nil hA (.base .nil) ha ht'
  have := Connected.ind hA ha hb hp (.id (.base hc) ht' ht') (s := Tm.map .base t.wk.wk.wkOver
    a.wk.wk (.var 1) (.var 0)) (t := .refl t.wk.wk)
    (by simpa using Derivable.mapVar hA ha ht') (.refl (.base hc) ht')
    (by rw [mapVar_inst₂]; simpa [Exp.subst] using h₀)
  rw [mapVar_inst₂] at this
  simpa [Exp.subst] using this

/-- **Naturality.**  Paths `k` from `x` to `y` that depend on an end and a path to it
commute with the paths that `x` and `y` give. -/
theorem Same.map_square (hk : Derivable R (tm (pathCtx [] A a) k (.id .base x y))) :
    Same R (x.subst (inst₂ a (.refl a))) (y.subst (inst₂ b p))
      (Tm.tr (x.subst (inst₂ a (.refl a))) (x.subst (inst₂ b p)) (y.subst (inst₂ b p))
        (Tm.map .base x a b p) (k.subst (inst₂ b p)))
      (Tm.tr (x.subst (inst₂ a (.refl a))) (y.subst (inst₂ a (.refl a))) (y.subst (inst₂ b p))
        (k.subst (inst₂ a (.refl a))) (Tm.map .base y a b p)) := by
  have hc := Derivable.pathCtx .nil hA ha
  have hB := Derivable.base (R := R) (S := S) hc
  obtain ⟨_, hx, hy⟩ := hk.regular.2.id_inv
  have hx₀ := Derivable.at_refl (X := .base) .nil hA ha hx
  have hy₀ := Derivable.at_refl (X := .base) .nil hA ha hy
  have hk₀ : IsPath R (x.subst (inst₂ a (.refl a))) (y.subst (inst₂ a (.refl a)))
      (k.subst (inst₂ a (.refl a))) := by
    refine hk.subStable [] (inst₂ a (.refl a)) .nil (((SubOk.id .nil).cons (A := A)
      (by rwa [A.subst_var])).cons (A := .id A.wk a.wk (.var 0)) ?_)
    simpa [Exp.subst, wk_subst_cons, Exp.subst_var] using Derivable.refl hA ha
  have wk : ∀ {t : Tm S} {B : Ty S}, Derivable R (tm [] t B) → _ := fun ht =>
    Derivable.wk₂_tm .nil hA ha ht
  have := Connected.ind hA ha hb hp (.id hB (wk hx₀) hy)
    (.trans hc hB (wk hx₀) hx hy (.mapVar hA ha hx) hk)
    (.trans hc hB (wk hx₀) (wk hy₀) hy (wk hk₀) (.mapVar hA ha hy)) (by
      simp only [Tm.trans_subst, mapVar_inst₂, Exp.wk_wk_inst₂, Exp.subst]
      exact ((Same.tr_left (.map_refl .nil hA (.base .nil) ha hx) hk₀).trans
        (.refl_tr hk₀)).trans ((Same.tr_right hk₀ (.map_refl .nil hA (.base .nil) ha hy)).trans
        (.tr_refl hk₀)).sym)
  simpa only [Tm.trans_subst, mapVar_inst₂, Exp.wk_wk_inst₂, Exp.subst] using this

end Square

/-- The end itself gives back the path. -/
theorem Same.map_end {a b p : Tm S} (ha : Derivable R (tm [] a .base))
    (hb : Derivable R (tm [] b .base))
    (hp : IsPath R a b p) : Same R a b (Tm.map .base (.var 1) a b p) p := by
  have hA : Derivable R (S := S) (ty [] .base) := .base .nil
  have hv := Derivable.endVar .nil hA ha
  have := Connected.ind hA ha hb hp (.id (.base (.pathCtx .nil hA ha)) (.wk₂_tm .nil hA ha ha) hv)
    (Derivable.mapVar hA ha hv) (.pathVar .nil hA ha) (by
      rw [mapVar_inst₂]
      simpa [Exp.subst] using Connected.map_refl .nil hA (.base .nil) ha hv)
  rw [mapVar_inst₂] at this
  simpa [Exp.subst] using this

/-! ## Path induction along the path variable -/

/-- Path induction with an open end and path. -/
def jOver (C : Ty S) (a d : Tm S) : Tm S := .J C.wkOver a.wk.wk d.wk.wk (.var 1) (.var 0)

theorem jOver_inst₂ (C : Ty S) (a d b p : Tm S) :
    (jOver C a d).subst (inst₂ b p) = .J C a d b p := by
  simp only [jOver, Exp.subst, wkOver_lift_inst₂, Exp.wk_wk_inst₂]; rfl

theorem wkOver_subst {k : Kind} (u : Exp S k) (σ : Nat → Tm S) :
    u.wkOver.subst (lift (lift (lift (lift σ)))) = (u.subst (lift (lift σ))).wkOver := by
  rw [Exp.wkOver, Exp.wkOver, Exp.ren_ren, Exp.ren_ren, Exp.subst_ren, Exp.ren_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | _ | i)
  · rfl
  · rfl
  · simp only [liftRen_succ, lift_succ, Exp.wk, Exp.ren_ren]

theorem jOver_subst (C : Ty S) (a d : Tm S) (σ : Nat → Tm S) :
    (jOver C a d).subst (lift (lift σ)) =
      jOver (C.subst (lift (lift σ))) (a.subst σ) (d.subst σ) := by
  simp only [jOver, Exp.subst, wkOver_subst, wk_subst_lift]; rfl

theorem Derivable.jOver {Γ : Ctx S} {A C : Ty S} {a d : Tm S} (ha : Derivable R (tm Γ a A))
    (hC : Derivable R (ty (DependentPath.pathCtx Γ A a) C))
    (hd : Derivable R (tm Γ d (C.subst (inst₂ a (.refl a))))) :
    Derivable R (tm (DependentPath.pathCtx Γ A a) (jOver C a d) C) := by
  obtain ⟨hΓ, hA⟩ := ha.regular
  have hc := Derivable.pathCtx hΓ hA ha
  have h₁ := pathCtx_ren hA.renStable ha.renStable (hΓ.cons hA) (RenOk.wk Γ A)
  have h₂ := pathCtx_ren (hA.wk_ty (.cons hΓ hA)).renStable (ha.wk_tm (.cons hΓ hA)).renStable
    hc (RenOk.wk _ _)
  have hC' := (hC.renStable _ _ h₁.1 h₁.2).renStable _ _ h₂.1 h₂.2
  have := Derivable.J (.wk₂_ty hΓ hA ha hA) (.wk₂_tm hΓ hA ha ha) (.endVar hΓ hA ha)
    (.pathVar hΓ hA ha) hC' (d := d.wk.wk) (by
      rw [show (Exp.refl a.wk.wk) = (Exp.refl a).wk.wk from rfl, wkOver_inst₂]
      exact .wk₂_tm hΓ hA ha hd)
  rwa [wkOver_end] at this

end ComputationalPaths.DependentPath
