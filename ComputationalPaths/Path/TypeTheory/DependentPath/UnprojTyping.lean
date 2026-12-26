/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Unproj

/-!
# Replacing the projections keeps every judgement

`unprojs`: take a calculus with the elimination rule of pairs and without a triangle of its own for
every term.  The translation of `Unproj.lean` sends each judgement of it to a judgement of the
calculus without projections, and the type that it finds for a term is the translation of the type
of the term.  The triangle rule of the first calculus becomes a path that the second one has.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {k : Kind} {R : Relations G}

/-- The types of the variables of a context. -/
def ctxTys : Ctx S → Nat → Ty S
  | [] => fun _ => .base
  | A :: Γ => extTys A (ctxTys Γ)

/-- Replace the projections in a context. -/
def Ctx.unproj : Ctx S → Ctx S
  | [] => []
  | A :: Γ => A.unproj (ctxTys (Ctx.unproj Γ)) :: Ctx.unproj Γ

/-- The types of the variables after the translation of a context. -/
abbrev Ctx.tys (Γ : Ctx S) : Nat → Ty S := ctxTys (Ctx.unproj Γ)

/-- What the translation says about each judgement. -/
def Unprojs (R : Relations G) : Judgement S → Prop
  | ctx Γ => Derivable R (ctx (Ctx.unproj Γ))
  | ty Γ A => Derivable R (ty (Ctx.unproj Γ) (A.unproj (Ctx.tys Γ)))
  | tm Γ a A => a.unprojTy (Ctx.tys Γ) = A.unproj (Ctx.tys Γ) ∧
      Derivable R (tm (Ctx.unproj Γ) (a.unproj (Ctx.tys Γ)) (A.unproj (Ctx.tys Γ)))

theorem Lookup.unproj {Γ : Ctx S} {i : Nat} {A : Ty S} (l : Lookup Γ i A) :
    Ctx.tys Γ i = A.unproj (Ctx.tys Γ) ∧ Lookup (Ctx.unproj Γ) i (A.unproj (Ctx.tys Γ)) := by
  induction l with
  | zero => exact ⟨(Exp.unproj_wk _ _ _).symm, (Exp.unproj_wk _ _ _).symm ▸ .zero⟩
  | succ l ih =>
      exact ⟨(congrArg Exp.wk ih.1).trans (Exp.unproj_wk _ _ _).symm,
        (Exp.unproj_wk _ _ _).symm ▸ .succ ih.2⟩

theorem Ctx.unproj_path (Γ : Ctx S) (A : Ty S) (a : Tm S) : Ctx.unproj (pathCtx Γ A a) =
    pathCtx (Ctx.unproj Γ) (A.unproj (Ctx.tys Γ)) (a.unproj (Ctx.tys Γ)) := by
  change Exp.unproj (.id A.wk a.wk (.var 0)) (extTys _ _) :: _ = _
  simp only [Exp.unproj, Exp.unprojAux]
  rw [show ∀ t : Tm S, (t.wk.unprojAux (extTys (A.unproj (Ctx.tys Γ)) (Ctx.tys Γ))).1 =
      (t.unproj (Ctx.tys Γ)).wk from fun t => t.unproj_wk _ _,
    show (A.wk.unprojAux (extTys (A.unproj (Ctx.tys Γ)) (Ctx.tys Γ))).1 =
      (A.unproj (Ctx.tys Γ)).wk from A.unproj_wk _ _]
  rfl

open Exp in
theorem unprojs (hP : S.Split) (hT : ¬ S.TriangleAll) {j : Judgement S} (h : Derivable R j) :
    Unprojs R j := by
  induction h with
  | nil => exact .nil
  | cons _ _ iΓ iA => exact .cons iΓ iA
  | base _ i => exact .base i
  | fam F _ i => exact .fam F i.2
  | sig _ _ iA iB => exact .sig iA iB
  | id _ _ _ iA ia ib => exact .id iA ia.2 ib.2
  | var _ l i => exact ⟨l.unproj.1, .var i l.unproj.2⟩
  | vertex v _ i => exact ⟨rfl, .vertex v i⟩
  | point x _ i => exact ⟨rfl, .point x i⟩
  | edge e _ i => exact ⟨rfl, .edge e i⟩
  | rel _ r i =>
      have e : ∀ {v w : G.Vertex} (p : BasePath G v w) (E : Nat → Ty S),
        ((quote S p).unprojAux E).1 = quote S p := fun p => (noProj_quote p).unproj_eq
      simp only [Unprojs, unprojTy, unproj, unprojAux, e]
      exact ⟨trivial, .rel i r⟩
  | @over _ F v w e x _ _ o i =>
      have n : (Tm.transport (.fam F (.var 0)) (.vertex v) (.vertex w) (.edge e)
        (.point x) : Tm S).NoProj := Tm.noProj_transport trivial trivial trivial trivial trivial
      have e := n.unproj_eq
      simp only [Unprojs, unprojTy, unproj, unprojAux] at e ⊢
      simp only [e]
      exact ⟨trivial, .over i o⟩
  | pair _ _ _ _ iA iB ia ib =>
      obtain ⟨ea, da⟩ := ia
      obtain ⟨-, db⟩ := ib
      rw [unproj_inst _ _ _ ea] at db
      simp only [Unprojs, unprojTy, unproj, unprojAux] at ea ⊢
      rw [ea]
      exact ⟨rfl, .pair iA iB da db⟩
  | fst _ _ _ iA iB is =>
      obtain ⟨e, ds⟩ := is
      simp only [Unprojs, unprojTy, unproj, unprojAux] at e ⊢
      rw [e]
      exact ⟨rfl, .splitFst hP iA iB ds⟩
  | @snd Γ A B s _ _ _ iA iB is =>
      obtain ⟨e, ds⟩ := is
      have ds' := Derivable.splitFst hP iA iB ds
      have e' : (Exp.fst s).unprojTy (Ctx.tys Γ) = A.unproj (Ctx.tys Γ) := by
        simp only [unprojTy, unproj, unprojAux] at e ⊢
        rw [e]; rfl
      have e'' : (Exp.fst s).unproj (Ctx.tys Γ) = Tm.splitFst (A.unproj (Ctx.tys Γ))
          (B.unproj (extTys (A.unproj (Ctx.tys Γ)) (Ctx.tys Γ))) (s.unproj (Ctx.tys Γ)) := by
        simp only [unprojTy, unproj, unprojAux] at e ⊢
        rw [e]; rfl
      simp only [Unprojs]
      rw [unproj_inst _ _ _ e', e'']
      simp only [unprojTy, unproj, unprojAux] at e ⊢
      rw [e]
      exact ⟨rfl, .splitSnd hP iA iB ds⟩
  | refl _ _ iA ia =>
      obtain ⟨e, da⟩ := ia
      simp only [Unprojs, unprojTy, unproj, unprojAux] at e ⊢
      rw [e]
      exact ⟨rfl, .refl iA da⟩
  | J _ _ _ _ _ _ iA ia ib ip iC id =>
      obtain ⟨e, da⟩ := ia
      obtain ⟨eb, db⟩ := ib
      obtain ⟨ep, dp⟩ := ip
      obtain ⟨-, dd⟩ := id
      simp only [Unprojs] at iC ⊢
      rw [Ctx.tys, Ctx.unproj_path] at iC
      rw [unproj_end _ _ _ _ e (unprojTy_refl e)] at dd
      rw [unproj_end _ _ _ _ eb ep]
      simp only [unprojTy, unproj, unprojAux] at e dd ⊢
      rw [e]
      exact ⟨rfl, .J iA da db dp iC dd⟩
  | jBeta _ _ _ _ iA ia iC id =>
      obtain ⟨e, da⟩ := ia
      obtain ⟨-, dd⟩ := id
      simp only [Unprojs] at iC
      rw [Ctx.tys, Ctx.unproj_path] at iC
      have e₂ := fun C : Ty S => unproj_end C _ _ _ e (unprojTy_refl e)
      rw [e₂] at dd
      simp only [Unprojs, unprojTy, unproj, unprojAux] at e e₂ dd ⊢
      simp only [e₂, e]
      exact ⟨trivial, .jBeta iA da iC dd⟩
  | fstBeta _ _ _ _ iA iB ia ib =>
      obtain ⟨e, da⟩ := ia
      obtain ⟨-, db⟩ := ib
      rw [unproj_inst _ _ _ e] at db
      simp only [Unprojs, unprojTy, unproj, unprojAux] at e ⊢
      simp only [e, domTy, codTy]
      exact ⟨trivial, .splitFstBeta hP iA iB da db⟩
  | @sndBeta Γ A B a b _ _ _ _ iA iB ia ib =>
      obtain ⟨e, da⟩ := ia
      obtain ⟨-, db⟩ := ib
      rw [unproj_inst _ _ _ e] at db
      have e₂ := unproj_inst B _ _ e
      have et := Tm.unproj_transport (A := A.unproj (Ctx.tys Γ)) (E := Ctx.tys Γ)
        (a := .fst (.pair B a b)) (b := a) (p := .fstBeta B a b) (x := .snd (.pair B a b)) B
        (by simp only [unprojTy, unproj, unprojAux, domTy] at e ⊢; exact e)
      simp only [Unprojs, unprojTy, unproj, unprojAux] at e e₂ et ⊢
      simp only [e₂, et, e, domTy, codTy]
      exact ⟨trivial, .splitSndBeta hP iA iB da db⟩
  | pairEta _ _ _ iA iB is =>
      obtain ⟨e, ds⟩ := is
      simp only [Unprojs, unprojTy, unproj, unprojAux] at e ⊢
      simp only [e, domTy, codTy]
      exact ⟨trivial, .splitPairEta hP iA iB ds⟩
  | fnExtRefl t t' _ _ _ _ _ iA iB ih iv iv' =>
      obtain ⟨-, df⟩ := ih
      obtain ⟨-, dv⟩ := iv
      obtain ⟨-, dv'⟩ := iv'
      simp only [Unprojs, unprojTy, unproj, unprojAux] at dv dv' ⊢
      have := Tm.unproj_reflFam (S := S)
      simp only [unproj] at this
      simp only [this] at dv ⊢
      exact ⟨trivial, .fnExtRefl t t' iA iB df dv dv'⟩
  | @triangle Γ A B X h s _ o _ _ _ _ _ _ _ iA iB is _ _ _ _ =>
      obtain ⟨rfl, rfl⟩ := o.resolve_left hT
      obtain ⟨e, ds⟩ := is
      have et := Tm.unproj_triangleTy A B e
      refine ⟨et.symm, ?_⟩
      rw [et]
      simp only [unproj, unprojAux]
      exact .splitTriangle hP iA iB ds
  | pi t _ _ iA iB => exact .pi t iA iB
  | lam t _ _ _ iA iB ib => exact ⟨rfl, .lam t iA iB ib.2⟩
  | app t _ _ _ _ iA iB ih ia =>
      obtain ⟨e, df⟩ := ih
      obtain ⟨ea, da⟩ := ia
      simp only [Unprojs]
      rw [unproj_inst _ _ _ ea]
      simp only [unprojTy, unproj, unprojAux] at e ⊢
      rw [e]
      exact ⟨rfl, .app t iA iB df da⟩
  | lamBeta t _ _ _ _ iA iB ib ia =>
      obtain ⟨eb, db⟩ := ib
      obtain ⟨ea, da⟩ := ia
      have e₂ := fun {k} (C : Exp S k) => unproj_inst C _ _ ea
      change _ = _ ∧ _
      simp only [unprojTy, Ctx.tys, Ctx.unproj, ctxTys] at eb
      simp only [unprojTy, unproj, unprojAux] at ea eb e₂ ⊢
      simp only [e₂, ea, eb]
      exact ⟨trivial, .lamBeta t iA iB db da⟩
  | fnExt t _ _ _ _ _ iA iB ih ih' ip =>
      obtain ⟨-, dh⟩ := ip
      have := Exp.unproj_wk (S := S) (k := .tm)
      simp only [unproj, unprojAux] at dh this
      simp only [this] at dh
      exact ⟨rfl, .fnExt t iA iB ih.2 ih'.2 dh⟩
  | @fnExtBeta Γ A B f f' h a t t' _ _ _ _ _ _ _ _ iA iB ih ih' ip ia iv iv' =>
      obtain ⟨e, df⟩ := ih
      obtain ⟨-, dh⟩ := ip
      obtain ⟨ea, da⟩ := ia
      obtain ⟨-, dv⟩ := iv
      obtain ⟨-, dv'⟩ := iv'
      have hw := Exp.unproj_wk (S := S) (k := .tm)
      have e₂ := unproj_inst B _ _ ea
      have ev := Tm.unproj_valueAt (g := f') (p := .fnExt A B f f' h) B e ea
      simp only [Unprojs, unprojTy, unproj, unprojAux] at dh hw e₂ ev dv dv' ⊢
      simp only [hw] at dh
      simp only [e₂, ev] at dv dv' ⊢
      exact ⟨trivial, .fnExtBeta t t' iA iB df ih'.2 dh da dv dv'⟩
  | @fnExtEta Γ A B f f' p t t' u _ _ _ _ _ _ iA iB ih ih' ip iv =>
      obtain ⟨e, df⟩ := ih
      obtain ⟨-, dp⟩ := ip
      obtain ⟨-, dv⟩ := iv
      have hw := Exp.unproj_wk (S := S) (k := .tm)
      have h₁ := Tm.unproj_values (g := f') (p := p) A B e
      simp only [Ctx.tys, Ctx.unproj, ctxTys] at dv
      rw [Tm.unproj_valueVar B e] at dv
      simp only [Unprojs, unprojTy, unproj, unprojAux] at hw h₁ dv ⊢
      simp only [hw] at dv
      simp only [h₁]
      exact ⟨trivial, .fnExtEta t t' u iA iB df ih'.2 dp dv⟩
  | @fnExtTriangle Γ A B f f' p a t t' u u' _ _ _ _ _ _ _ _ iA iB ih ih' ip ia iv iv' =>
      obtain ⟨e, df⟩ := ih
      obtain ⟨-, dp⟩ := ip
      obtain ⟨ea, da⟩ := ia
      obtain ⟨-, dv⟩ := iv
      obtain ⟨-, dv'⟩ := iv'
      have e₂ := unproj_inst B _ _ ea
      have h₁ := Tm.unproj_values (g := f') (p := p) A B e
      have h₂ := Tm.unproj_extEta (g := f') (p := p) A B e ea
      have h₃ := Tm.unproj_extEtaBeta (g := f') (p := p) A B e ea
      have h₄ := Tm.unproj_valueAt (g := f') (p := p) B e ea
      have h₅ := Tm.unproj_valueAt (g := f') (p := .fnExt A B f f' (Tm.values A B f f' p)) B e ea
      simp only [Unprojs, unprojTy, unproj, unprojAux] at e₂ h₁ h₂ h₃ h₄ h₅ dv dv' ⊢
      simp only [h₁] at h₅
      simp only [e₂, h₂, h₃, h₄, h₅] at dv dv' ⊢
      exact ⟨trivial, .fnExtTriangle t t' u u' iA iB df ih'.2 dp da dv dv'⟩
  | @fnExtReflTriangle Γ A B f a t t' u u' _ _ _ _ _ _ iA iB ih ia iv iv' =>
      obtain ⟨e, df⟩ := ih
      obtain ⟨ea, da⟩ := ia
      obtain ⟨-, dv⟩ := iv
      obtain ⟨-, dv'⟩ := iv'
      have e₂ := unproj_inst B _ _ ea
      have h₁ := Tm.unproj_reflFam A B f Γ.tys
      have h₂ := Tm.unproj_valueRuleRefl A B e ea
      have h₃ := Tm.unproj_valueAt (g := f) (p := .fnExt A B f f (Tm.reflFam A B f)) B e ea
      simp only [Unprojs, Ty.pathsAt, unprojTy, unproj, unprojAux] at e₂ h₁ h₂ h₃ dv dv' ⊢
      simp only [h₁] at h₃
      simp only [e₂, h₁, h₂, h₃] at dv dv' ⊢
      exact ⟨rfl, .fnExtReflTriangle t t' u u' iA iB df da dv dv'⟩
  | univ t _ i => exact .univ t i
  | el t _ i => exact .el t i.2
  | code t c _ i => exact ⟨rfl, .code t (c.unproj _) i⟩
  | pack t c _ _ iA ia => exact ⟨rfl, .pack t (c.unproj _) iA ia.2⟩
  | unpack t c _ _ iA ia => exact ⟨rfl, .unpack t (c.unproj _) iA ia.2⟩
  | unpackPack t c _ _ iA ia => exact ⟨rfl, .unpackPack t (c.unproj _) iA ia.2⟩
  | packUnpack t c _ _ iA ia => exact ⟨rfl, .packUnpack t (c.unproj _) iA ia.2⟩
  | codeTriangle t t' c _ _ _ _ iA ix iE iE' =>
      have := Tm.unproj_unpackEta (S := S)
      simp only [Unprojs, unproj, unprojAux] at this iE ⊢
      simp only [this] at iE ⊢
      exact ⟨rfl, .codeTriangle t t' (c.unproj _) iA ix.2 iE.2 iE'.2⟩
  | ua t t' _ _ _ _ _ _ ia ib ih ig ip ip' =>
      have := Exp.unproj_wk (S := S) (k := .tm)
      simp only [Unprojs, unproj, unprojTy, unprojAux] at this ih ig ip ip' ⊢
      simp only [this] at ih ig ip ip'
      exact ⟨trivial, .ua t t' ia.2 ib.2 ih.2 ig.2 ip.2 ip'.2⟩
  | uaBeta t t' _ _ _ _ _ _ _ ia ib ih ig ip ip' ix =>
      have hw := Exp.unproj_wk (S := S) (k := .tm)
      have et := fun b p x : Tm S => Tm.unproj_transport (b := b) (p := p) (x := x)
        (.el (.var 0)) ia.1
      simp only [Unprojs, unproj, unprojTy, unprojAux] at hw et ih ig ip ip' ⊢
      simp only [hw] at ih ig ip ip'
      simp only [et]
      exact ⟨rfl, .uaBeta t t' ia.2 ib.2 ih.2 ig.2 ip.2 ip'.2 ix.2⟩
  | isSet t c _ _ _ iA ip iq =>
      obtain ⟨e, dp⟩ := ip
      simp only [Unprojs, unproj, unprojTy, unprojAux] at e ⊢
      rw [e]
      exact ⟨rfl, .isSet t (c.unproj _) iA dp iq.2⟩
  | nat t _ i => exact .nat t i
  | zero t _ i => exact ⟨rfl, .zero t i⟩
  | succ t _ i => exact ⟨rfl, .succ t i.2⟩
  | natRec t _ _ _ _ iC iz is n =>
      obtain ⟨en, dn⟩ := n
      obtain ⟨-, dz⟩ := iz
      obtain ⟨-, ds⟩ := is
      rw [unproj_inst _ _ _ (A := .nat) rfl] at dz
      simp only [Ctx.tys, Ctx.unproj, ctxTys] at ds
      rw [show (Exp.nat : Ty S).unproj _ = .nat from rfl, Ty.unproj_atSucc] at ds
      simp only [Unprojs]
      rw [unproj_inst _ _ _ (A := .nat) en]
      exact ⟨rfl, .natRec t iC dz ds dn⟩
  | zeroBeta t _ _ _ iC iz is =>
      obtain ⟨-, dz⟩ := iz
      obtain ⟨-, ds⟩ := is
      have e₀ := fun (C : Ty S) E => unproj_inst C .zero E (A := .nat) rfl
      rw [e₀] at dz
      simp only [Ctx.tys, Ctx.unproj, ctxTys] at ds
      rw [show (Exp.nat : Ty S).unproj _ = .nat from rfl, Ty.unproj_atSucc] at ds
      simp only [Unprojs, unprojTy, unproj, unprojAux] at e₀ ⊢
      simp only [e₀]
      exact ⟨trivial, .zeroBeta t iC dz ds⟩
  | @succBeta Γ C z s n t _ _ _ _ iC iz is n =>
      obtain ⟨en, dn⟩ := n
      obtain ⟨-, dz⟩ := iz
      obtain ⟨-, ds⟩ := is
      rw [unproj_inst _ _ _ (A := .nat) rfl] at dz
      have e₁ := unproj_inst C (.succ n) (Ctx.tys Γ) (A := .nat) rfl
      have e₂ := unproj_inst₂ s n (.natRec C z s n) (Ctx.tys Γ) en rfl
      simp only [Ctx.tys, Ctx.unproj, ctxTys] at ds
      rw [show (Exp.nat : Ty S).unproj _ = .nat from rfl, Ty.unproj_atSucc] at ds
      simp only [Unprojs, unprojTy, unproj, unprojAux] at e₁ e₂ ⊢
      simp only [e₁, e₂]
      exact ⟨trivial, .succBeta t iC dz ds dn⟩
  | split _ _ _ _ _ _ iA iB iC ic is =>
      obtain ⟨-, dc⟩ := ic
      obtain ⟨es, ds⟩ := is
      simp only [Ctx.tys, Ctx.unproj, ctxTys] at dc
      rw [unproj_atPair] at dc
      simp only [Unprojs]
      rw [unproj_inst _ _ _ es]
      exact ⟨rfl, .split hP iA iB iC dc ds⟩
  | @splitBeta Γ A B C c a b _ _ _ _ _ _ _ iA iB iC ic ia ib =>
      obtain ⟨-, dc⟩ := ic
      obtain ⟨ea, da⟩ := ia
      obtain ⟨eb, db⟩ := ib
      rw [unproj_inst _ _ _ ea] at eb db
      simp only [Ctx.tys, Ctx.unproj, ctxTys] at dc
      rw [unproj_atPair] at dc
      have e₁ := unproj_inst C (.pair B a b) (Ctx.tys Γ) (A := (Exp.sig A B).unproj (Ctx.tys Γ)) (by
        simp only [unprojTy, unproj, unprojAux] at ea ⊢
        simp only [ea])
      have e₂ := unproj_inst₂ c a b (Ctx.tys Γ) ea eb
      simp only [Unprojs, unprojTy, unproj, unprojAux] at ea e₁ e₂ ⊢
      simp only [e₁, e₂, ea]
      exact ⟨trivial, .splitBeta hP iA iB iC dc da db⟩

end ComputationalPaths.DependentPath
