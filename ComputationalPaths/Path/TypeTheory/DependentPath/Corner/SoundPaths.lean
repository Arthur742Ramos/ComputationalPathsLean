/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.SoundTerms

/-!
# The values of the path operations

Path induction, inverses, composites, the action of a term on a path and transport have values
(`ev_J`, `ev_symm`, `ev_trans`, `ev_map`, `ev_transport`).
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
open TypedPath
variable {K L M N : St} {G : Graph.{u}} {S : Families.{u} G} {I : Interp.{u, v} G}

section
variable {ρ : Env.{v + 1} K} {W Y : T.{v + 1} K} {c d : Sec W.fm.toPre}
  {p' : Sec (W.path c d).fm.toPre}

theorem Ev.wk₂ {k : Kind} {t : Exp S k} {x : Val K k} (h : Ev I ρ t x) :
    Ev I (extP ρ p') t.wk.wk (Val.sub pr x) := ((h.sub pr).wk _).wk _

/-- Path induction, typed. -/
theorem ev_J {C : Exp S .ty} {a b e p : Tm S} {Z : T (St.dbl K)}
    (hp : EvM I ρ p ⟨_, p'⟩) (hC : EvT I (extP ρ p') C Z) {x : Dv K}
    (he : EvM I ρ e x) (h : x.ty = Z.sub (side false id)) :
    ∃ x' : Sec (Z.sub (side true id)).fm.toPre, EvM I ρ (.J C a e b p) ⟨_, x'⟩ := by
  obtain ⟨y, rfl⟩ := Dv.of_ty h
  exact ⟨_, .J hp hC he⟩

theorem path_right {e e' : Sec Y.fm.toPre} (r : Sec (Y.path e e').fm.toPre) :
    (((Y.sub pr).path (e.sub pr) (line (X := Y.fm) r)).sub (side true id)) = Y.path e e' :=
  congrArg (Y.path e) (line_right (X := Y.fm) r)

/-- The value of a term along a path. -/
theorem ev_map {X : Exp S .ty} {u a b p : Tm S} (hX : EvT I ρ X Y) (ha : EvM I ρ a ⟨W, c⟩)
    (hp : EvM I ρ p ⟨_, p'⟩) {e e' : Sec Y.fm.toPre} (r : Sec (Y.path e e').fm.toPre)
    (hu : EvM I (extP ρ p') u ⟨Y.sub pr, line (X := Y.fm) r⟩) :
    EvM I ρ (Tm.map X u a b p) (str ((Y.sub pr).path (e.sub pr) (line (X := Y.fm) r))
      ((conn r).sub (side false id))) := by
  have h₀ : EvM I ρ (u.subst (inst₂ a (.refl a))) ⟨Y, e⟩ := by
    have h := Ev.sub (k := .tm) hu (side false id)
    rw [extP_left] at h
    exact EvM.cast (Ev.inst₂ (k := .tm) ha (.refl ha) h) (line_dv_left r)
  refine .J hp (.id hX.wk₂ (Ev.wk₂ (k := .tm) h₀) hu) ?_
  exact EvM.cast (.refl h₀) (conn_left r).symm

theorem str_path {e e' : Sec Y.fm.toPre} (r : Sec (Y.path e e').fm.toPre) :
    ∃ q : Sec (Y.path e e').fm.toPre, str ((Y.sub pr).path (e.sub pr) (line (X := Y.fm) r))
      ((conn r).sub (side false id)) = ⟨_, q⟩ := Dv.of_ty (path_right r)

/-- The path from the value of a term along a path. -/
theorem unm_ty {e e' : Sec Y.fm.toPre} (r : Sec (Y.path e e').fm.toPre)
    {q : Sec (Y.path e e').fm.toPre}
    (h : str ((Y.sub pr).path (e.sub pr) (line (X := Y.fm) r))
      ((conn r).sub (side false id)) = ⟨_, q⟩) : (unm r).ty = (Y.path e e').path q r :=
  Dv.path_congr h (conn_right r)

theorem ev_map' {X : Exp S .ty} {u a b p : Tm S} (hX : EvT I ρ X Y) (ha : EvM I ρ a ⟨W, c⟩)
    (hp : EvM I ρ p ⟨_, p'⟩) {x : Dv (St.dbl K)}
    (hu : EvM I (extP ρ p') u x) (h : x.ty = Y.sub pr) {e e' : Sec Y.fm.toPre}
    (h₀ : x.sub (side false id) = ⟨Y, e⟩) (h₁ : x.sub (side true id) = ⟨Y, e'⟩) :
    ∃ q : Sec (Y.path e e').fm.toPre, EvM I ρ (Tm.map X u a b p) ⟨_, q⟩ := by
  obtain ⟨l, rfl⟩ := Dv.of_ty h
  obtain ⟨q, hq⟩ := str_path (ofLine (X := Y.fm) l (Dv.inj h₀) (Dv.inj h₁))
  refine ⟨q, EvM.cast (ev_map hX ha hp (ofLine (X := Y.fm) l (Dv.inj h₀) (Dv.inj h₁)) ?_) hq⟩
  exact EvM.cast hu (congrArg (Dv.mk _) (line_ofLine _ _ _).symm)

theorem ev_symm {A : Exp S .ty} {a b p : Tm S} (hA : EvT I ρ A W) (ha : EvM I ρ a ⟨W, c⟩)
    (hp : EvM I ρ p ⟨_, p'⟩) : ∃ q : Sec (W.path d c).fm.toPre,
    EvM I ρ (Tm.symm A a b p) ⟨_, q⟩ := by
  have e : ((W.sub pr).path (line (X := W.fm) p') (c.sub pr)).sub (side true id) = W.path d c :=
    congrArg (fun s => W.path s c) (line_right (X := W.fm) p')
  have e' : ((W.sub pr).path (line (X := W.fm) p') (c.sub pr)).sub (side false id) = W.path c c :=
    congrArg (fun s => W.path s c) (line_left (X := W.fm) p')
  obtain ⟨x, h⟩ := ev_J (I := I) (S := S) (C := .id A.wk.wk (.var 1) a.wk.wk) (a := a) (b := b)
    hp (.id hA.wk₂ .var (Ev.wk₂ (k := .tm) ha)) (.refl ha) e'.symm
  obtain ⟨q, hq⟩ := Dv.of_ty (x := ⟨_, x⟩) e
  exact ⟨q, EvM.cast h hq⟩

theorem ev_trans {A : Exp S .ty} {a b t p q : Tm S} (hA : EvT I ρ A W) {f : Sec W.fm.toPre}
    (ha : EvM I ρ a ⟨W, f⟩) {q' : Sec (W.path f c).fm.toPre} (hq : EvM I ρ q ⟨_, q'⟩)
    (hp : EvM I ρ p ⟨_, p'⟩) :
    ∃ r : Sec (W.path f d).fm.toPre, EvM I ρ (Tm.trans A a b t q p) ⟨_, r⟩ := by
  have e : ((W.sub pr).path (f.sub pr) (line (X := W.fm) p')).sub (side true id) = W.path f d :=
    congrArg (fun s => W.path f s) (line_right (X := W.fm) p')
  have e' : ((W.sub pr).path (f.sub pr) (line (X := W.fm) p')).sub (side false id) = W.path f c :=
    congrArg (fun s => W.path f s) (line_left (X := W.fm) p')
  obtain ⟨x, h⟩ := ev_J (I := I) (S := S) (C := .id A.wk.wk a.wk.wk (.var 1)) (a := b) (b := t)
    hp (.id hA.wk₂ (Ev.wk₂ (k := .tm) ha) .var) hq e'.symm
  obtain ⟨q, hq⟩ := Dv.of_ty (x := ⟨_, x⟩) e
  exact ⟨q, EvM.cast h hq⟩

theorem ev_transport {B : Exp S .ty} {a b p x : Tm S} {Z : T (St.dbl K)}
    (hp : EvM I ρ p ⟨_, p'⟩) (hB : EvT I (cons ⟨W.sub pr, line (X := W.fm) p'⟩ (ρ.sub pr)) B Z)
    {x' : Sec (Z.sub (side false id)).fm.toPre} (hx : EvM I ρ x ⟨_, x'⟩) :
    EvM I ρ (Tm.transport B a b p x) (str Z x') := .J hp (Ev.wk (k := .ty) _ hB) hx

end

end ComputationalPaths.DependentPath.Corner
