/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.ConstantSound
import ComputationalPaths.Path.TypeTheory.DependentPath.FunctionSound
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseRound

/-!
# The rules for codes respect the values

`Values.TySound.univ`, `Values.TySound.el`, `Values.TmSound.code`, `Values.TmSound.pack`,
`Values.TmSound.unpack`, `Values.TmSound.unpackPack`, `Values.TmSound.packUnpack` and
`Values.TmSound.codeTriangle`: the types and terms of the universe, except univalence.  The rule
`packUnpack` respects the values only in calculi with the triangle rule for codes.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

namespace Values

variable {E : EdgeVals S} {Γ : Ctx S} {A : Ty S} {a x : Tm S} {e : Asg c}

theorem TySound.univ (hU : S.Universe) (hΓ : Derivable X.rel (.ctx Γ)) : TySound E Γ .univ :=
  ⟨.univ hU hΓ, fun c e _ => by
    refine ⟨?_, ?_, fun _ ρ => ?_⟩ <;> simp only [code, sem_univ] <;> trivial⟩

/-- The value of a point of the universe. -/
theorem TmAt.uni (h : TmAt E a .univ e) : ∃ C : SetsAt c, val E a e = .uni C ∧
    C.pt.1 = a.subst e.tm := by
  have := h.right
  simp only [code, sem_univ] at this
  exact this

theorem TySound.el (hU : S.Universe) (ha : TmSound E Γ a .univ) : TySound E Γ (.el a) :=
  ⟨.el hU ha.1, fun c e f => by
    obtain ⟨C, eC, hC⟩ := (ha.2 f).uni
    refine ⟨?_, ?_, fun _ ρ => ?_⟩ <;> simp only [code, sem_el]
    · rw [eC]; trivial
    · rw [eC]; exact congrArg Exp.el hC
    · rw [(ha.2 f).val_res, Code.ofVal_res]⟩

section Codes

variable (hU : S.Universe) (hc : A.HasCode) (hA : TySound E Γ A)
include hU hc hA

/-- The code of a type with a code in the universe. -/
theorem TySound.isSet (f : Fits E Γ e) : (code E A e).IsSet where
  good := (hA.2 f).good
  code := by rw [(hA.2 f).ty]; exact hc.subst _
  uni := hU
  ty := by rw [(hA.2 f).ty]; exact hA.1.subStable _ _ c.world.ok f.subOk

theorem TmSound.code : TmSound E Γ (.code A) .univ := by
  refine ⟨.code hU hc hA.1, .mk (TySound.univ hU hA.ctx).2 fun c e f => ?_⟩
  have H := hA.isSet hU hc f
  refine ⟨?_, (code_code E e A).trans (code_univ E e).symm, fun c' ρ => ?_⟩
  · rw [code_univ, val_code]
    exact ⟨H.sys, H.pointVal_eq, congrArg Exp.code (hA.2 f).ty⟩
  · rw [val_code, val_code, (hA.2 f).res, H.pointVal_eq, (H.res ρ).pointVal_eq, Value.res_uni,
      H.sys_res]

theorem TySound.elCode : TySound E Γ (.el (.code A)) := .el hU (.code hU hc hA)

theorem code_elCode (f : Fits E Γ e) :
    Values.code E (.el (.code A)) e = .el (hA.isSet hU hc f).sys := by
  rw [code_el, val_code, (hA.isSet hU hc f).pointVal_eq, Code.ofVal_uni]

theorem TmSound.unpack (hx : TmSound E Γ x (.el (.code A))) : TmSound E Γ (.unpack A x) A := by
  refine ⟨.unpack hU hc hA.1 hx.1, .mk hA.2 fun c e f => ?_⟩
  have H := hA.isSet hU hc f
  have r := (hx.2 f).right
  rw [code_elCode hU hc hA f] at r
  refine ⟨?_, code_unpack E e A x, fun c' ρ => ?_⟩
  · rw [val_unpack, Exp.subst, ← (hA.2 f).ty]
    exact (H.unpackVal_spec r).unpacked
  · rw [val_unpack, val_unpack, (hA.2 f).res, (hx.2 f).val_res, tm_res]
    exact H.unpackVal_res r ρ

variable (ha : TmSound E Γ a A)
include ha

theorem TmSound.pack : TmSound E Γ (.pack A a) (.el (.code A)) := by
  refine ⟨.pack hU hc hA.1 ha.1, .mk (TySound.elCode hU hc hA).2 fun c e f => ?_⟩
  have H := hA.isSet hU hc f
  refine ⟨?_, ?_, fun c' ρ => ?_⟩
  · rw [code_elCode hU hc hA f, val_pack, Exp.subst, ← (hA.2 f).ty]
    exact (H.packVal_spec (ha.2 f).right).right
  · rw [code_elCode hU hc hA f, code_pack, H.pointVal_eq, Code.ofVal_uni]
  · rw [val_pack, val_pack, (hA.2 f).res, (ha.2 f).val_res, tm_res]
    exact H.packVal_res (ha.2 f).right ρ

/-- The value of `unpack A (pack A a)`. -/
theorem val_unpackPack (f : Fits E Γ e) : val E (.unpack A (.pack A a)) e =
    ((Values.code E A e).packVals (a.subst e.tm) (val E a e)).1 := by
  rw [val_unpack, val_pack, Exp.subst, ← (hA.2 f).ty]
  exact ((hA.isSet hU hc f).packVal_spec (ha.2 f).right).unpackVal_eq

/-- The computation rule of `unpack`. -/
theorem TmSound.unpackPack :
    TmSound E Γ (.unpackPack A a) (.id A (.unpack A (.pack A a)) a) := by
  have hp := TmSound.pack hU hc hA ha
  have hu := TmSound.unpack hU hc hA hp
  refine ⟨.unpackPack hU hc hA.1 ha.1, .mk (TySound.id hu ha).2 fun c e f => ?_⟩
  have H := hA.isSet hU hc f
  have r := (ha.2 f).right
  have ec : Values.code E (.id A (.unpack A (.pack A a)) a) e =
      Values.code E (.unpackPack A a) e := by
    rw [code_id, val_unpackPack hU hc hA ha f, Values.code, Values.code, sem_unpackPack]
    dsimp only
    rw [(hA.2 f).ty]; rfl
  refine ⟨?_, ec.symm, fun c' ρ => ?_⟩
  · rw [ec, val, Values.code, sem_unpackPack, Exp.subst, ← (hA.2 f).ty]
    exact IsBack.id_right H.good (H.beta_has r) r (H.packVals_spec r)
  · rw [val, val, sem_unpackPack, sem_unpackPack]
    dsimp only
    rw [(hA.2 f).res, (ha.2 f).val_res, tm_res, H.packVals_res r ρ]; rfl

omit ha in
/-- The computation rule of `pack`. -/
theorem TmSound.packUnpack (hCT : S.CodeTriangle) (hx : TmSound E Γ x (.el (.code A))) :
    TmSound E Γ (.packUnpack A x) (.id (.el (.code A)) (.pack A (.unpack A x)) x) := by
  have hu := TmSound.unpack hU hc hA hx
  have hp := TmSound.pack hU hc hA hu
  refine ⟨.packUnpack hU hc hA.1 hx.1, .mk (TySound.id hp hx).2 fun c e f => ?_⟩
  have H := hA.isSet hU hc f
  have r := (hx.2 f).right
  rw [code_elCode hU hc hA f] at r
  have ec : Values.code E (.id (.el (.code A)) (.pack A (.unpack A x)) x) e =
      Values.code E (.packUnpack A x) e := by
    rw [code_id, val_pack, val_unpack, code_el, val_code, Values.code, Values.code, sem_packUnpack]
    dsimp only
    rw [(hA.2 f).ty]; rfl
  refine ⟨?_, ec.symm, fun c' ρ => ?_⟩
  · rw [ec, val, Values.code, sem_packUnpack, Exp.subst, ← (hA.2 f).ty, H.pointVal_eq,
      Code.ofVal_uni]
    refine H.el_good.const_path ?_ r (H.mv_eta hCT r)
    exact .packUnpack H.uni H.code H.ty (H.unpackVal_spec r).has
  · rw [val, val, sem_packUnpack, sem_packUnpack]
    dsimp only
    rw [(hx.2 f).val_res, Value.res_path, Value.res_res, Value.res_res, Stage.pr_comp]

omit ha in
/-- **The triangle rule for codes.** -/
theorem TmSound.codeTriangle (hCT : S.CodeTriangle) (hx : TmSound E Γ x (.el (.code A)))
    (hη : TmSound E Γ (Tm.unpackEta A x)
      (.id A (.unpack A (.pack A (.unpack A x))) (.unpack A x)))
    (hβ : TmSound E Γ (.unpackPack A (.unpack A x))
      (.id A (.unpack A (.pack A (.unpack A x))) (.unpack A x))) :
    TmSound E Γ (.codeTriangle A x) (.id (.id A (.unpack A (.pack A (.unpack A x)))
      (.unpack A x)) (Tm.unpackEta A x) (.unpackPack A (.unpack A x))) := by
  have hu := TmSound.unpack hU hc hA hx
  refine ⟨.codeTriangle hU hCT hc hA.1 hx.1 hη.1 hβ.1, .mk (TySound.id hη hβ).2 fun c e f => ?_⟩
  have H := hA.isSet hU hc f
  have r₁ := (hη.2 f).right
  have r₂ := (hβ.2 f).right
  rw [code_id] at r₁ r₂
  have ev₂ : ∀ {c : Stage S} {e : Asg c}, Fits E Γ e →
      val E (.unpackPack A (.unpack A x)) e = .path (semRound E A x e).2 := fun {c e} f => by
    rw [val, sem_unpackPack, val_unpack, Exp.subst, ← (hA.2 f).ty]; rfl
  have v₂ := ev₂ f
  have v₁ : val E (Tm.unpackEta A x) e = .path (semRound E A x e).2 := by
    rw [← v₂, H.rigid.id_value H.good r₁, H.rigid.id_value H.good r₂]
  have ec : Values.code E (.id (.id A (.unpack A (.pack A (.unpack A x))) (.unpack A x))
      (Tm.unpackEta A x) (.unpackPack A (.unpack A x))) e =
        Values.code E (.codeTriangle A x) e := by
    rw [code_id, code_id, v₁, v₂, val_unpackPack hU hc hA hu f, val_unpack, Values.code,
      Values.code, sem_codeTriangle, Tm.unpackEta_subst]
    dsimp only
    rw [(hA.2 f).ty]; simp only [semRound, Exp.subst]; rw [(hA.2 f).ty]
  have ev : ∀ {c : Stage S} {e : Asg c}, Fits E Γ e → val E (.codeTriangle A x) e =
      .path ((val E (.unpackPack A (.unpack A x)) e).res c.pr) := fun {c e} f => by
    rw [ev₂ f, val, sem_codeTriangle]
  refine ⟨?_, ec.symm, fun c' ρ => ?_⟩
  · have hT := (hη.2 f).ty
    have q := (hη.2 f).right
    have hq : c.world.Has ((Exp.codeTriangle A x).subst e.tm)
        (.id (Values.code E (.id A (.unpack A (.pack A (.unpack A x))) (.unpack A x)) e).ty
          ((Tm.unpackEta A x).subst e.tm) ((Exp.unpackPack A (.unpack A x)).subst e.tm)) := by
      rw [hT.ty]
      exact (Derivable.codeTriangle hU hCT hc hA.1 hx.1 hη.1 hβ.1).subStable _ _ c.world.ok f.subOk
    have m := hT.good.nice.move_spec hq q
    have r := hT.good.nice.move_right hq q
    conv at r => rw [code_id]
    have em := (H.rigid.id_value H.good r).trans (H.rigid.id_value H.good r₂).symm
    rw [← code_id] at em
    rw [em] at m
    rw [ev f, code_id]
    exact hT.good.const_path hq (hβ.2 f).right m
  · rw [ev (f.at_res ρ), ev f, (hβ.2 f).val_res, Value.res_path, Value.res_res, Value.res_res,
      Stage.pr_comp]

end Codes

end Values

end ComputationalPaths.DependentPath
