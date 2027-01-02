/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.SplitOnly

/-!
# Replacing the projections by the elimination rule

`Exp.unproj` replaces the two projections, their computations, the eta step and the path of the
triangle rule by the terms of `SplitProjections.lean`.  The projections do not carry the types that
the elimination rule needs, so the types of the variables are given and the type of the result is
found along the way (`Exp.unprojTy`).

This file shows that the translation is compatible with renaming and substitution and that it does
not change a term without projections.  `UnprojTyping.lean` shows that it keeps every judgement.
-/

-- Lean 4.37's sparse matcher depends on choice through core bitwise arithmetic.
-- Use ordinary constructor splitting to retain constructive axiom dependencies.
set_option backward.match.sparseCases false

namespace ComputationalPaths.DependentPath

open TypedPath
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {k : Kind}

/-! ## The translation -/

/-- The types of the variables, with one more variable. -/
def extTys (A : Ty S) (E : Nat → Ty S) : Nat → Ty S
  | 0 => A.wk
  | i + 1 => (E i).wk

/-- The first part of a type of pairs or of functions. -/
def Exp.domTy : Ty S → Ty S
  | sig A _ | pi A _ => A
  | _ => base

/-- The second part of a type of pairs or of functions. -/
def Exp.codTy : Ty S → Ty S
  | sig _ B | pi _ B => B
  | _ => base

/-- The types of an end and a path from `a : A` to it. -/
abbrev pathTys (A : Ty S) (a : Tm S) (E : Nat → Ty S) : Nat → Ty S :=
  extTys (.id A.wk a.wk (.var 0)) (extTys A E)

/-- Replace the projections by the elimination rule, for variables of the types `E`.  The second
part is the type of the result if this is a term. -/
def Exp.unprojAux : {k : Kind} → Exp S k → (Nat → Ty S) → Exp S k × Ty S
  | _, base, _ => (base, base)
  | _, fam F a, E => (fam F (a.unprojAux E).1, base)
  | _, sig A B, E =>
      let A' := (A.unprojAux E).1
      (sig A' (B.unprojAux (extTys A' E)).1, base)
  | _, id A a b, E => (id (A.unprojAux E).1 (a.unprojAux E).1 (b.unprojAux E).1, base)
  | _, var i, E => (var i, E i)
  | _, vertex v, _ => (vertex v, base)
  | _, point (F := F) (v := v) x, _ => (point x, fam F (vertex v))
  | _, edge (v := v) (w := w) e, _ => (edge e, id base (vertex v) (vertex w))
  | _, rel (v := v) (w := w) p q, _ =>
      (rel p q, id (id base (vertex v) (vertex w)) (quote S p) (quote S q))
  | _, over (F := F) (v := v) (w := w) e x y, _ => (over e x y, id (fam F (vertex w))
      (Tm.transport (fam F (var 0)) (vertex v) (vertex w) (edge e) (point x)) (point y))
  | _, refl a, E =>
      let a' := a.unprojAux E
      (refl a'.1, id a'.2 a'.1 a'.1)
  | _, pair B a b, E =>
      let a' := a.unprojAux E
      let B' := (B.unprojAux (extTys a'.2 E)).1
      (pair B' a'.1 (b.unprojAux E).1, sig a'.2 B')
  | _, fst s, E =>
      let s' := s.unprojAux E
      (Tm.splitFst s'.2.domTy s'.2.codTy s'.1, s'.2.domTy)
  | _, snd s, E =>
      let s' := s.unprojAux E
      (Tm.splitSnd s'.2.domTy s'.2.codTy s'.1,
        s'.2.codTy.subst (inst (Tm.splitFst s'.2.domTy s'.2.codTy s'.1)))
  | _, J C a d b p, E =>
      let a' := a.unprojAux E
      let C' := (C.unprojAux (pathTys a'.2 a'.1 E)).1
      let b' := (b.unprojAux E).1
      let p' := (p.unprojAux E).1
      (J C' a'.1 (d.unprojAux E).1 b' p', C'.subst (inst₂ b' p'))
  | _, fstBeta B a b, E =>
      let a' := a.unprojAux E
      let B' := (B.unprojAux (extTys a'.2 E)).1
      let b' := (b.unprojAux E).1
      (Tm.splitFstBeta a'.2 B' a'.1 b',
        id a'.2 (Tm.splitFst a'.2 B' (pair B' a'.1 b')) a'.1)
  | _, sndBeta B a b, E =>
      let a' := a.unprojAux E
      let B' := (B.unprojAux (extTys a'.2 E)).1
      let b' := (b.unprojAux E).1
      let s' := pair B' a'.1 b'
      (Tm.splitSndBeta a'.2 B' a'.1 b', id (B'.subst (inst a'.1))
        (Tm.transport B' (Tm.splitFst a'.2 B' s') a'.1 (Tm.splitFstBeta a'.2 B' a'.1 b')
          (Tm.splitSnd a'.2 B' s')) b')
  | _, pairEta A B s, E =>
      let A' := (A.unprojAux E).1
      let B' := (B.unprojAux (extTys A' E)).1
      let s' := (s.unprojAux E).1
      (Tm.splitPairEta A' B' s', id (sig A' B') (Tm.splitPair A' B' s') s')
  | _, triangle A _ B _ s, E =>
      let A' := (A.unprojAux E).1
      let B' := (B.unprojAux (extTys A' E)).1
      let s' := (s.unprojAux E).1
      (Tm.splitTriangle A' B' s',
        id (id (sig A' B') (Tm.splitPair A' B' (Tm.splitPair A' B' s')) (Tm.splitPair A' B' s'))
          (Tm.ap (sig A' B') (Tm.splitPair A'.wk B'.wkUnder (var 0)) (Tm.splitPair A' B' s') s'
            (Tm.splitPairEta A' B' s'))
          (Tm.splitPairBeta A' B' (Tm.splitFst A' B' s') (Tm.splitSnd A' B' s')))
  | _, jBeta C a d, E =>
      let a' := a.unprojAux E
      let C' := (C.unprojAux (pathTys a'.2 a'.1 E)).1
      let d' := (d.unprojAux E).1
      (jBeta C' a'.1 d', id (C'.subst (inst₂ a'.1 (refl a'.1))) (J C' a'.1 d' a'.1 (refl a'.1)) d')
  | _, fnExtRefl A B f, E =>
      let A' := (A.unprojAux E).1
      let B' := (B.unprojAux (extTys A' E)).1
      let f' := (f.unprojAux E).1
      (fnExtRefl A' B' f',
        id (id (pi A' B') f' f') (fnExt A' B' f' f' (Tm.reflFam A' B' f')) (refl f'))
  | _, pi A B, E =>
      let A' := (A.unprojAux E).1
      (pi A' (B.unprojAux (extTys A' E)).1, base)
  | _, lam A B b, E =>
      let A' := (A.unprojAux E).1
      let B' := (B.unprojAux (extTys A' E)).1
      (lam A' B' (b.unprojAux (extTys A' E)).1, pi A' B')
  | _, app f a, E =>
      let f' := f.unprojAux E
      let a' := (a.unprojAux E).1
      (app f'.1 a', f'.2.codTy.subst (inst a'))
  | _, lamBeta b a, E =>
      let a' := a.unprojAux E
      let b' := b.unprojAux (extTys a'.2 E)
      (lamBeta b'.1 a'.1,
        id (b'.2.subst (inst a'.1)) (app (lam a'.2 b'.2 b'.1) a'.1) (b'.1.subst (inst a'.1)))
  | _, fnExt A B f f' h, E =>
      let A' := (A.unprojAux E).1
      let B' := (B.unprojAux (extTys A' E)).1
      let g := (f.unprojAux E).1
      let g' := (f'.unprojAux E).1
      (fnExt A' B' g g' (h.unprojAux E).1, id (pi A' B') g g')
  | _, fnExtBeta A B f f' h a, E =>
      let A' := (A.unprojAux E).1
      let B' := (B.unprojAux (extTys A' E)).1
      let g := (f.unprojAux E).1
      let g' := (f'.unprojAux E).1
      let h' := (h.unprojAux E).1
      let a' := (a.unprojAux E).1
      (fnExtBeta A' B' g g' h' a', id (id (B'.subst (inst a')) (app g a') (app g' a'))
        (Tm.valueAt B' g g' (fnExt A' B' g g' h') a') (app h' a'))
  | _, fnExtEta A B f f' p, E =>
      let A' := (A.unprojAux E).1
      let B' := (B.unprojAux (extTys A' E)).1
      let g := (f.unprojAux E).1
      let g' := (f'.unprojAux E).1
      let p' := (p.unprojAux E).1
      (fnExtEta A' B' g g' p',
        id (id (pi A' B') g g') (fnExt A' B' g g' (Tm.values A' B' g g' p')) p')
  | _, fnExtTriangle A B f f' p a, E =>
      let A' := (A.unprojAux E).1
      let B' := (B.unprojAux (extTys A' E)).1
      let g := (f.unprojAux E).1
      let g' := (f'.unprojAux E).1
      let p' := (p.unprojAux E).1
      let a' := (a.unprojAux E).1
      (fnExtTriangle A' B' g g' p' a',
        id (id (id (B'.subst (inst a')) (app g a') (app g' a'))
            (Tm.valueAt B' g g' (fnExt A' B' g g' (Tm.values A' B' g g' p')) a')
            (Tm.valueAt B' g g' p' a'))
          (Tm.extEta A' B' g g' p' a') (Tm.extEtaBeta A' B' g g' p' a'))
  | _, fnExtReflTriangle A B f a, E =>
      let A' := (A.unprojAux E).1
      let B' := (B.unprojAux (extTys A' E)).1
      let g := (f.unprojAux E).1
      let a' := (a.unprojAux E).1
      (fnExtReflTriangle A' B' g a', id (Ty.valueRule A' B' g g (Tm.reflFam A' B' g) a')
        (fnExtBeta A' B' g g (Tm.reflFam A' B' g) a') (Tm.valueRuleRefl A' B' g a'))
  | _, univ, _ => (univ, base)
  | _, el a, E => (el (a.unprojAux E).1, base)
  | _, code A, E => (code (A.unprojAux E).1, univ)
  | _, pack A a, E =>
      let A' := (A.unprojAux E).1
      (pack A' (a.unprojAux E).1, el (code A'))
  | _, unpack A x, E =>
      let A' := (A.unprojAux E).1
      (unpack A' (x.unprojAux E).1, A')
  | _, unpackPack A a, E =>
      let A' := (A.unprojAux E).1
      let a' := (a.unprojAux E).1
      (unpackPack A' a', id A' (unpack A' (pack A' a')) a')
  | _, packUnpack A x, E =>
      let A' := (A.unprojAux E).1
      let x' := (x.unprojAux E).1
      (packUnpack A' x', id (el (code A')) (pack A' (unpack A' x')) x')
  | _, codeTriangle A x, E =>
      let A' := (A.unprojAux E).1
      let x' := (x.unprojAux E).1
      (codeTriangle A' x', id (id A' (unpack A' (pack A' (unpack A' x'))) (unpack A' x'))
        (Tm.unpackEta A' x') (unpackPack A' (unpack A' x')))
  | _, ua a b f g h h', E =>
      let a' := (a.unprojAux E).1
      let b' := (b.unprojAux E).1
      (ua a' b' (f.unprojAux E).1 (g.unprojAux E).1 (h.unprojAux E).1 (h'.unprojAux E).1,
        id univ a' b')
  | _, uaBeta a b f g h h' x, E =>
      let a' := (a.unprojAux E).1
      let b' := (b.unprojAux E).1
      let f' := (f.unprojAux E).1
      let g' := (g.unprojAux E).1
      let k := (h.unprojAux E).1
      let k' := (h'.unprojAux E).1
      let x' := (x.unprojAux E).1
      (uaBeta a' b' f' g' k k' x', id (el b')
        (Tm.transport (el (var 0)) a' b' (ua a' b' f' g' k k') x') (app f' x'))
  | _, isSet p q, E =>
      let p' := p.unprojAux E
      let q' := (q.unprojAux E).1
      (isSet p'.1 q', id p'.2 p'.1 q')
  | _, nat, _ => (nat, base)
  | _, zero, _ => (zero, nat)
  | _, succ n, E => (succ (n.unprojAux E).1, nat)
  | _, natRec C z s n, E =>
      let C' := (C.unprojAux (extTys nat E)).1
      let n' := (n.unprojAux E).1
      (natRec C' (z.unprojAux E).1 (s.unprojAux (extTys C' (extTys nat E))).1 n',
        C'.subst (inst n'))
  | _, zeroBeta C z s, E =>
      let C' := (C.unprojAux (extTys nat E)).1
      let z' := (z.unprojAux E).1
      let s' := (s.unprojAux (extTys C' (extTys nat E))).1
      (zeroBeta C' z' s', id (C'.subst (inst zero)) (natRec C' z' s' zero) z')
  | _, succBeta C z s n, E =>
      let C' := (C.unprojAux (extTys nat E)).1
      let z' := (z.unprojAux E).1
      let s' := (s.unprojAux (extTys C' (extTys nat E))).1
      let n' := (n.unprojAux E).1
      (succBeta C' z' s' n', id (C'.subst (inst (succ n'))) (natRec C' z' s' (succ n'))
        (s'.subst (inst₂ n' (natRec C' z' s' n'))))
  | _, split A B C c s, E =>
      let A' := (A.unprojAux E).1
      let B' := (B.unprojAux (extTys A' E)).1
      let C' := (C.unprojAux (extTys (sig A' B') E)).1
      let s' := (s.unprojAux E).1
      (split A' B' C' (c.unprojAux (extTys B' (extTys A' E))).1 s', C'.subst (inst s'))
  | _, splitBeta A B C c a b, E =>
      let A' := (A.unprojAux E).1
      let B' := (B.unprojAux (extTys A' E)).1
      let C' := (C.unprojAux (extTys (sig A' B') E)).1
      let c' := (c.unprojAux (extTys B' (extTys A' E))).1
      let a' := (a.unprojAux E).1
      let b' := (b.unprojAux E).1
      (splitBeta A' B' C' c' a' b', id (C'.subst (inst (pair B' a' b')))
        (split A' B' C' c' (pair B' a' b')) (c'.subst (inst₂ a' b')))

/-- Replace the projections by the elimination rule, for variables of the types `E`. -/
abbrev Exp.unproj (t : Exp S k) (E : Nat → Ty S) : Exp S k := (t.unprojAux E).1

/-- The type of `t.unproj E`. -/
abbrev Exp.unprojTy (t : Tm S) (E : Nat → Ty S) : Ty S := (t.unprojAux E).2

/-! ## Terms without projections -/

/-- The translation does not change a term without projections. -/
theorem Exp.NoProj.unproj_eq {t : Exp S k} (h : t.NoProj) (E : Nat → Ty S) : t.unproj E = t := by
  induction t generalizing E <;> simp_all [NoProj, unproj, unprojAux]

/-! ## The defined terms after renaming -/

theorem Exp.domTy_ren (T : Ty S) (ρ : Nat → Nat) : (T.ren ρ).domTy = T.domTy.ren ρ := by
  cases T <;> rfl

theorem Exp.codTy_ren (T : Ty S) (ρ : Nat → Nat) : (T.ren ρ).codTy = T.codTy.ren (liftRen ρ) := by
  cases T <;> rfl

theorem Exp.domTy_subst (T : Ty S) (σ : Nat → Tm S) : (T.subst σ).domTy = T.domTy.subst σ := by
  cases T <;> rfl

theorem Exp.codTy_subst (T : Ty S) (σ : Nat → Tm S) :
    (T.subst σ).codTy = T.codTy.subst (lift σ) := by
  cases T <;> rfl

namespace Tm

variable (A B X : Ty S) (a b k u v q s : Tm S) (ρ : Nat → Nat)

theorem splitFst_ren : (splitFst A B s).ren ρ =
    splitFst (A.ren ρ) (B.ren (liftRen ρ)) (s.ren ρ) := by
  simp only [Exp.ren_eq_subst, ← Exp.lift_var_comp, splitFst_subst]

theorem splitSnd_ren : (splitSnd A B s).ren ρ =
    splitSnd (A.ren ρ) (B.ren (liftRen ρ)) (s.ren ρ) := by
  simp only [Exp.ren_eq_subst, ← Exp.lift_var_comp, splitSnd_subst]

theorem splitFstBeta_ren : (splitFstBeta A B a b).ren ρ =
    splitFstBeta (A.ren ρ) (B.ren (liftRen ρ)) (a.ren ρ) (b.ren ρ) := by
  simp only [Exp.ren_eq_subst, ← Exp.lift_var_comp, splitFstBeta_subst]

theorem splitSndBeta_ren : (splitSndBeta A B a b).ren ρ =
    splitSndBeta (A.ren ρ) (B.ren (liftRen ρ)) (a.ren ρ) (b.ren ρ) := by
  simp only [Exp.ren_eq_subst, ← Exp.lift_var_comp, splitSndBeta_subst]

theorem splitPairBeta_ren : (splitPairBeta A B a b).ren ρ =
    splitPairBeta (A.ren ρ) (B.ren (liftRen ρ)) (a.ren ρ) (b.ren ρ) := by
  simp only [Exp.ren_eq_subst, ← Exp.lift_var_comp, splitPairBeta_subst]

theorem splitPairEta_ren : (splitPairEta A B s).ren ρ =
    splitPairEta (A.ren ρ) (B.ren (liftRen ρ)) (s.ren ρ) := by
  simp only [Exp.ren_eq_subst, ← Exp.lift_var_comp, splitPairEta_subst]

theorem splitTriangle_ren : (splitTriangle A B s).ren ρ =
    splitTriangle (A.ren ρ) (B.ren (liftRen ρ)) (s.ren ρ) := by
  simp only [Exp.ren_eq_subst, ← Exp.lift_var_comp, splitTriangle_subst]

theorem ap_ren : (ap X k u v q).ren ρ =
    ap (X.ren ρ) (k.ren (liftRen ρ)) (u.ren ρ) (v.ren ρ) (q.ren ρ) := by
  simp only [Exp.ren_eq_subst, ← Exp.lift_var_comp, ap_subst]

theorem wkUnder_ren : B.wkUnder.ren (liftRen (liftRen ρ)) = (B.ren (liftRen ρ)).wkUnder := by
  simp only [Exp.ren_eq_subst _ (liftRen ρ), Exp.ren_eq_subst _ (liftRen (liftRen ρ)),
    ← Exp.lift_var_comp, wkUnder_subst]

end Tm

/-! ## Renaming -/

section Ren

variable {E E' : Nat → Ty S} {ρ : Nat → Nat}

theorem extTys_ren (h : ∀ i, E' (ρ i) = (E i).ren ρ) (A : Ty S) :
    ∀ i, extTys (A.ren ρ) E' (liftRen ρ i) = (extTys A E i).ren (liftRen ρ)
  | 0 => (Derivable.wk_ren A ρ).symm
  | i + 1 => by
    change (E' (ρ i)).wk = (E i).wk.ren (liftRen ρ)
    rw [h, Derivable.wk_ren]

theorem extTys_ren_sig (h : ∀ i, E' (ρ i) = (E i).ren ρ) (A B : Ty S) :
    ∀ i, extTys (.sig (A.ren ρ) (B.ren (liftRen ρ))) E' (liftRen ρ i) =
      (extTys (.sig A B) E i).ren (liftRen ρ) := extTys_ren h (.sig A B)

theorem extTys_ren_nat (h : ∀ i, E' (ρ i) = (E i).ren ρ) :
    ∀ i, extTys .nat E' (liftRen ρ i) = (extTys .nat E i).ren (liftRen ρ) := extTys_ren h .nat

theorem pathTys_ren (h : ∀ i, E' (ρ i) = (E i).ren ρ) (A : Ty S) (a : Tm S) :
    ∀ i, pathTys (A.ren ρ) (a.ren ρ) E' (liftRen (liftRen ρ) i) =
      (pathTys A a E i).ren (liftRen (liftRen ρ)) := by
  have := extTys_ren (extTys_ren h A) (.id A.wk a.wk (.var 0))
  simp only [Exp.ren, Derivable.wk_ren, liftRen_zero] at this
  exact this

/-- The translation is compatible with renaming. -/
theorem Exp.unprojAux_ren (t : Exp S k) (h : ∀ i, E' (ρ i) = (E i).ren ρ) :
    (t.ren ρ).unprojAux E' = ((t.unproj E).ren ρ, (t.unprojAux E).2.ren ρ) := by
  induction t generalizing ρ E E' with
  | base | vertex | point | edge | univ | nat | zero => rfl
  | rel p q => simp only [ren, unproj, unprojAux, quote_ren]
  | over e x y => simp only [ren, unproj, unprojAux, Derivable.transport_ren, liftRen_zero]
  | var i => simp only [ren, unproj, unprojAux, h]
  | fam _ _ i₁ | refl _ i₁ | el _ i₁ | code _ i₁ | succ _ i₁ =>
      simp only [ren, unproj, unprojAux, i₁ h]
  | fst _ i₁ | snd _ i₁ =>
      simp only [ren, unproj, unprojAux, i₁ h, domTy_ren, codTy_ren, Tm.splitFst_ren,
        Tm.splitSnd_ren, Derivable.inst_ren]
  | app _ _ i₁ i₂ | pack _ _ i₁ i₂ | unpack _ _ i₁ i₂ | unpackPack _ _ i₁ i₂
  | packUnpack _ _ i₁ i₂ | codeTriangle _ _ i₁ i₂ | isSet _ _ i₁ i₂ =>
      simp only [ren, unproj, unprojAux, i₁ h, i₂ h, codTy_ren, Derivable.inst_ren,
        Tm.unpackEta_ren]
  | sig _ _ i₁ i₂ | pi _ _ i₁ i₂ =>
      simp only [ren, unproj, unprojAux, i₁ h, i₂ (extTys_ren h _)]
  | lamBeta _ _ i₁ i₂ =>
      simp only [ren, unproj, unprojAux, i₂ h, i₁ (extTys_ren h _), Derivable.inst_ren]
  | id _ _ _ i₁ i₂ i₃ => simp only [ren, unproj, unprojAux, i₁ h, i₂ h, i₃ h]
  | pair _ _ _ i₁ i₂ i₃ | fstBeta _ _ _ i₁ i₂ i₃ | sndBeta _ _ _ i₁ i₂ i₃ =>
      simp only [ren, unproj, unprojAux, i₁ (extTys_ren h _), i₂ h, i₃ h, Tm.splitFstBeta_ren,
        Tm.splitSndBeta_ren, Tm.splitFst_ren, Tm.splitSnd_ren, Derivable.inst_ren,
        Derivable.transport_ren]
  | pairEta _ _ _ i₁ i₂ i₃ | fnExtRefl _ _ _ i₁ i₂ i₃ =>
      simp only [ren, unproj, unprojAux, i₁ h, i₂ (extTys_ren h _), i₃ h, Tm.splitPairEta_ren,
        Tm.splitFst_ren, Tm.splitSnd_ren, Tm.reflFam_ren]
  | lam _ _ _ i₁ i₂ i₃ =>
      simp only [ren, unproj, unprojAux, i₁ h, i₂ (extTys_ren h _), i₃ (extTys_ren h _)]
  | jBeta _ _ _ i₁ i₂ i₃ =>
      simp only [ren, unproj, unprojAux, i₁ (pathTys_ren h _ _), i₂ h, i₃ h, Derivable.inst₂_ren]
  | J _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ =>
      simp only [ren, unproj, unprojAux, i₁ (pathTys_ren h _ _), i₂ h, i₃ h, i₄ h, i₅ h,
        Derivable.inst₂_ren]
  | triangle _ _ _ _ _ i₁ _ i₃ _ i₅ =>
      simp only [ren, unproj, unprojAux, i₁ h, i₃ (extTys_ren h _), i₅ h, Tm.splitTriangle_ren,
        Tm.splitPairEta_ren, Tm.splitPairBeta_ren, Tm.splitFst_ren, Tm.splitSnd_ren, Tm.ap_ren,
        Tm.wkUnder_ren, Derivable.wk_ren, liftRen_zero]
  | fnExt _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ | fnExtEta _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ =>
      simp only [ren, unproj, unprojAux, i₁ h, i₂ (extTys_ren h _), i₃ h, i₄ h, i₅ h, Tm.values_ren]
  | fnExtBeta _ _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ i₆ | fnExtTriangle _ _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ i₆ =>
      simp only [ren, unproj, unprojAux, i₁ h, i₂ (extTys_ren h _), i₃ h, i₄ h, i₅ h, i₆ h,
        Derivable.inst_ren, Tm.valueAt_ren, Tm.values_ren, Tm.extEta_ren, Tm.extEtaBeta_ren]
  | fnExtReflTriangle _ _ _ _ i₁ i₂ i₃ i₄ =>
      simp only [ren, unproj, unprojAux, i₁ h, i₂ (extTys_ren h _), i₃ h, i₄ h, Ty.pathsAt,
        Derivable.inst_ren, Tm.valueAt_ren, Tm.valueRuleRefl_ren, Tm.reflFam_ren]
      rfl
  | ua _ _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ i₆ =>
      simp only [ren, unproj, unprojAux, i₁ h, i₂ h, i₃ h, i₄ h, i₅ h, i₆ h]
  | uaBeta _ _ _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ i₆ i₇ =>
      simp only [ren, unproj, unprojAux, i₁ h, i₂ h, i₃ h, i₄ h, i₅ h, i₆ h, i₇ h,
        Derivable.transport_ren, liftRen_zero]
  | natRec _ _ _ _ i₁ i₂ i₃ i₄ | succBeta _ _ _ _ i₁ i₂ i₃ i₄ =>
      simp only [ren, unproj, unprojAux, i₁ (extTys_ren_nat h), i₂ h,
        i₃ (extTys_ren (extTys_ren_nat h) _), i₄ h, Derivable.inst_ren, Derivable.inst₂_ren]
  | zeroBeta _ _ _ i₁ i₂ i₃ =>
      simp only [ren, unproj, unprojAux, i₁ (extTys_ren_nat h), i₂ h,
        i₃ (extTys_ren (extTys_ren_nat h) _), Derivable.inst_ren]
  | split _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ =>
      simp only [ren, unproj, unprojAux, i₁ h, i₂ (extTys_ren h _), i₃ (extTys_ren_sig h _ _),
        i₄ (extTys_ren (extTys_ren h _) _), i₅ h, Derivable.inst_ren]
  | splitBeta _ _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ i₆ =>
      simp only [ren, unproj, unprojAux, i₁ h, i₂ (extTys_ren h _), i₃ (extTys_ren_sig h _ _),
        i₄ (extTys_ren (extTys_ren h _) _), i₅ h, i₆ h, Derivable.inst_ren, Derivable.inst₂_ren]

end Ren

/-! ## Substitution -/

section Subst

variable {E E' : Nat → Ty S} {σ τ : Nat → Tm S}

/-- The translation sends `σ` to `τ`, and the types `E` of the variables fit. -/
def Sends (E E' : Nat → Ty S) (σ τ : Nat → Tm S) : Prop :=
  ∀ i, (σ i).unprojAux E' = (τ i, (E i).subst τ)

theorem Sends.lift (h : Sends E E' σ τ) (A : Ty S) :
    Sends (extTys A E) (extTys (A.subst τ) E') (lift σ) (lift τ)
  | 0 => congrArg (Prod.mk _) (wk_subst_lift A τ).symm
  | i + 1 => by
    change (σ i).wk.unprojAux _ = ((τ i).wk, (E i).wk.subst (DependentPath.lift τ))
    rw [Exp.wk, Exp.unprojAux_ren (E := E') _ fun _ => rfl, Exp.unproj, h i, wk_subst_lift]

theorem Sends.lift_sig (h : Sends E E' σ τ) (A B : Ty S) :
    Sends (extTys (.sig A B) E) (extTys (.sig (A.subst τ) (B.subst (DependentPath.lift τ))) E')
      (DependentPath.lift σ) (DependentPath.lift τ) := h.lift (.sig A B)

theorem Sends.lift_nat (h : Sends E E' σ τ) :
    Sends (extTys .nat E) (extTys .nat E') (DependentPath.lift σ) (DependentPath.lift τ) :=
  h.lift .nat

theorem Sends.path (h : Sends E E' σ τ) (A : Ty S) (a : Tm S) :
    Sends (pathTys A a E) (pathTys (A.subst τ) (a.subst τ) E')
      (DependentPath.lift (DependentPath.lift σ)) (DependentPath.lift (DependentPath.lift τ)) := by
  have := (h.lift A).lift (.id A.wk a.wk (.var 0))
  simp only [Exp.subst, wk_subst_lift, lift_zero] at this
  exact this

/-- The translation is compatible with substitution. -/
theorem Exp.unprojAux_subst (t : Exp S k) (h : Sends E E' σ τ) :
    (t.subst σ).unprojAux E' = ((t.unproj E).subst τ, (t.unprojAux E).2.subst τ) := by
  induction t generalizing σ τ E E' with
  | base | vertex | point | edge | univ | nat | zero => rfl
  | rel p q => simp only [subst, unproj, unprojAux, quote_subst]
  | over e x y => simp only [subst, unproj, unprojAux, Tm.transport_subst, lift_zero]
  | var i => exact h i
  | fam _ _ i₁ | refl _ i₁ | el _ i₁ | code _ i₁ | succ _ i₁ =>
      simp only [subst, unproj, unprojAux, i₁ h]
  | fst _ i₁ | snd _ i₁ =>
      simp only [subst, unproj, unprojAux, i₁ h, domTy_subst, codTy_subst, Tm.splitFst_subst,
        Tm.splitSnd_subst, Derivable.inst_subst]
  | app _ _ i₁ i₂ | pack _ _ i₁ i₂ | unpack _ _ i₁ i₂ | unpackPack _ _ i₁ i₂
  | packUnpack _ _ i₁ i₂ | codeTriangle _ _ i₁ i₂ | isSet _ _ i₁ i₂ =>
      simp only [subst, unproj, unprojAux, i₁ h, i₂ h, codTy_subst, Derivable.inst_subst,
        Tm.unpackEta_subst]
  | sig _ _ i₁ i₂ | pi _ _ i₁ i₂ =>
      simp only [subst, unproj, unprojAux, i₁ h, i₂ (h.lift _)]
  | lamBeta _ _ i₁ i₂ =>
      simp only [subst, unproj, unprojAux, i₂ h, i₁ (h.lift _), Derivable.inst_subst]
  | id _ _ _ i₁ i₂ i₃ => simp only [subst, unproj, unprojAux, i₁ h, i₂ h, i₃ h]
  | pair _ _ _ i₁ i₂ i₃ | fstBeta _ _ _ i₁ i₂ i₃ | sndBeta _ _ _ i₁ i₂ i₃ =>
      simp only [subst, unproj, unprojAux, i₁ (h.lift _), i₂ h, i₃ h, Tm.splitFstBeta_subst,
        Tm.splitSndBeta_subst, Tm.splitFst_subst, Tm.splitSnd_subst, Derivable.inst_subst,
        Tm.transport_subst]
  | pairEta _ _ _ i₁ i₂ i₃ | fnExtRefl _ _ _ i₁ i₂ i₃ =>
      simp only [subst, unproj, unprojAux, i₁ h, i₂ (h.lift _), i₃ h, Tm.splitPairEta_subst,
        Tm.splitFst_subst, Tm.splitSnd_subst, Tm.reflFam_subst]
  | lam _ _ _ i₁ i₂ i₃ =>
      simp only [subst, unproj, unprojAux, i₁ h, i₂ (h.lift _), i₃ (h.lift _)]
  | jBeta _ _ _ i₁ i₂ i₃ =>
      simp only [subst, unproj, unprojAux, i₁ (h.path _ _), i₂ h, i₃ h, Tm.subst_inst₂]
  | J _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ =>
      simp only [subst, unproj, unprojAux, i₁ (h.path _ _), i₂ h, i₃ h, i₄ h, i₅ h,
        Tm.subst_inst₂]
  | triangle _ _ _ _ _ i₁ _ i₃ _ i₅ =>
      simp only [subst, unproj, unprojAux, i₁ h, i₃ (h.lift _), i₅ h, Tm.splitTriangle_subst,
        Tm.splitPairEta_subst, Tm.splitPairBeta_subst, Tm.splitFst_subst, Tm.splitSnd_subst,
        Tm.ap_subst,
        Tm.wkUnder_subst, wk_subst_lift, lift_zero]
  | fnExt _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ | fnExtEta _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ =>
      simp only [subst, unproj, unprojAux, i₁ h, i₂ (h.lift _), i₃ h, i₄ h, i₅ h, Tm.values_subst]
  | fnExtBeta _ _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ i₆ | fnExtTriangle _ _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ i₆ =>
      simp only [subst, unproj, unprojAux, i₁ h, i₂ (h.lift _), i₃ h, i₄ h, i₅ h, i₆ h,
        Derivable.inst_subst, Tm.valueAt_subst, Tm.values_subst, Tm.extEta_subst,
        Tm.extEtaBeta_subst]
  | fnExtReflTriangle _ _ _ _ i₁ i₂ i₃ i₄ =>
      simp only [subst, unproj, unprojAux, i₁ h, i₂ (h.lift _), i₃ h, i₄ h, Ty.pathsAt,
        Derivable.inst_subst, Tm.valueAt_subst, Tm.valueRuleRefl_subst, Tm.reflFam_subst]
      rfl
  | ua _ _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ i₆ =>
      simp only [subst, unproj, unprojAux, i₁ h, i₂ h, i₃ h, i₄ h, i₅ h, i₆ h]
  | uaBeta _ _ _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ i₆ i₇ =>
      simp only [subst, unproj, unprojAux, i₁ h, i₂ h, i₃ h, i₄ h, i₅ h, i₆ h, i₇ h,
        Tm.transport_subst, lift_zero]
  | natRec _ _ _ _ i₁ i₂ i₃ i₄ | succBeta _ _ _ _ i₁ i₂ i₃ i₄ =>
      simp only [subst, unproj, unprojAux, i₁ h.lift_nat, i₂ h,
        i₃ (h.lift_nat.lift _), i₄ h, Derivable.inst_subst, Tm.subst_inst₂]
  | zeroBeta _ _ _ i₁ i₂ i₃ =>
      simp only [subst, unproj, unprojAux, i₁ h.lift_nat, i₂ h,
        i₃ (h.lift_nat.lift _), Derivable.inst_subst]
  | split _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ =>
      simp only [subst, unproj, unprojAux, i₁ h, i₂ (h.lift _), i₃ (h.lift_sig _ _),
        i₄ ((h.lift _).lift _), i₅ h, Derivable.inst_subst]
  | splitBeta _ _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ i₆ =>
      simp only [subst, unproj, unprojAux, i₁ h, i₂ (h.lift _), i₃ (h.lift_sig _ _),
        i₄ ((h.lift _).lift _), i₅ h, i₆ h, Derivable.inst_subst, Tm.subst_inst₂]

end Subst

/-! ## The defined terms after the translation -/

section Terms

open Exp

variable {A A' A₂ B : Ty S} {a a₂ b f g h p s x z : Tm S} {E E' : Nat → Ty S}

theorem Exp.unproj_wk (t : Exp S k) (A : Ty S) (E : Nat → Ty S) :
    t.wk.unproj (extTys A E) = (t.unproj E).wk :=
  congrArg Prod.fst (t.unprojAux_ren (E := E) (E' := extTys A E) (ρ := Nat.succ) fun _ => rfl)

theorem Exp.unprojAux_wk₂ (t : Exp S k) (T T' : Ty S) (E : Nat → Ty S) :
    t.wk.wk.unprojAux (extTys T (extTys T' E)) =
      ((t.unproj E).wk.wk, (t.unprojAux E).2.wk.wk) := by
  rw [Exp.wk, t.wk.unprojAux_ren (E := extTys T' E) (ρ := Nat.succ) fun _ => rfl, unproj, Exp.wk,
    t.unprojAux_ren (E := E) (ρ := Nat.succ) fun _ => rfl]

theorem Exp.unproj_wkUnder (B : Ty S) (X A : Ty S) (E : Nat → Ty S) :
    B.wkUnder.unproj (extTys A.wk (extTys X E)) = (B.unproj (extTys A E)).wkUnder :=
  congrArg Prod.fst (B.unprojAux_ren (E := extTys A E) (E' := extTys A.wk (extTys X E))
    (ρ := liftRen Nat.succ) (extTys_ren (E := E) (fun _ => rfl) A))

theorem Sends.inst (a : Tm S) (E : Nat → Ty S) :
    Sends (extTys (a.unprojTy E) E) E (inst a) (inst (a.unproj E))
  | 0 => by
    change a.unprojAux E = (a.unproj E, (a.unprojTy E).wk.subst (DependentPath.inst (a.unproj E)))
    rw [wk_inst]
  | i + 1 => by
    change (Exp.var i, E i) = (.var i, (E i).wk.subst (DependentPath.inst (a.unproj E)))
    rw [wk_inst]

theorem Sends.inst₂ (hp : p.unprojTy E = A.subst (DependentPath.inst (b.unproj E))) :
    Sends (extTys A (extTys (b.unprojTy E) E)) E (inst₂ b p) (inst₂ (b.unproj E) (p.unproj E))
  | 0 => by
    change p.unprojAux E = (p.unproj E, A.wk.subst (DependentPath.inst₂ (b.unproj E) (p.unproj E)))
    rw [wk_inst₂, ← hp]
  | 1 => by
    change b.unprojAux E =
      (b.unproj E, (b.unprojTy E).wk.wk.subst (DependentPath.inst₂ (b.unproj E) (p.unproj E)))
    rw [wk_wk_inst₂]
  | i + 2 => by
    change (Exp.var i, E i) =
      (.var i, (E i).wk.wk.subst (DependentPath.inst₂ (b.unproj E) (p.unproj E)))
    rw [wk_wk_inst₂]

theorem Exp.unproj_inst (t : Exp S k) (a : Tm S) (E : Nat → Ty S) (ha : a.unprojTy E = A) :
    (t.subst (inst a)).unproj E = (t.unproj (extTys A E)).subst (inst (a.unproj E)) := by
  subst ha; exact congrArg Prod.fst (t.unprojAux_subst (Sends.inst a E))

theorem Exp.unproj_inst₂ (t : Exp S k) (b p : Tm S) (E : Nat → Ty S) (hb : b.unprojTy E = B)
    (hp : p.unprojTy E = A.subst (DependentPath.inst (b.unproj E))) :
    (t.subst (inst₂ b p)).unproj E =
      (t.unproj (extTys A (extTys B E))).subst (inst₂ (b.unproj E) (p.unproj E)) := by
  subst hb; exact congrArg Prod.fst (t.unprojAux_subst (Sends.inst₂ hp))

/-- At an end and a path. -/
theorem Exp.unproj_end (t : Exp S k) (b p : Tm S) (E : Nat → Ty S) (hb : b.unprojTy E = A)
    (hp : p.unprojTy E = .id A x (b.unproj E)) :
    (t.subst (inst₂ b p)).unproj E =
      (t.unproj (pathTys A x E)).subst (inst₂ (b.unproj E) (p.unproj E)) :=
  Exp.unproj_inst₂ t b p E hb (by simp only [hp, Exp.subst, wk_inst, inst_zero])

theorem Tm.unproj_transport (B : Ty S) (ha : a.unprojTy E = A) :
    (Tm.transport B a b p x).unproj E = Tm.transport (B.unproj (extTys A E)) (a.unproj E)
      (b.unproj E) (p.unproj E) (x.unproj E) := by
  simp only [Tm.transport, unproj, unprojAux]
  rw [show (a.unprojAux E).2 = A from ha]
  exact congrArg (Exp.J · _ _ _ _) (B.unproj_wk _ _)

theorem Exp.unprojTy_refl (ha : a.unprojTy E = A) :
    (Exp.refl a).unprojTy E = .id A (a.unproj E) (a.unproj E) := by
  simp only [unprojTy, unprojAux]; rw [show (a.unprojAux E).2 = A from ha]

theorem Tm.unproj_map (X : Ty S) (u : Tm S) (ha : a.unprojTy E = A) :
    (Tm.map X u a b p).unproj E = Tm.map (X.unproj E) (u.unproj (pathTys A (a.unproj E) E))
      (a.unproj E) (b.unproj E) (p.unproj E) := by
  have h₁ := Exp.unproj_end u a (.refl a) E ha (Exp.unprojTy_refl ha)
  have h₂ : (Exp.refl a).unproj E = .refl (a.unproj E) := by simp only [unproj, unprojAux]
  rw [h₂] at h₁
  simp only [Tm.map, unproj, unprojAux, Exp.unproj_wk]
  rw [show (a.unprojAux E).2 = A from ha]
  simp only [h₁]

theorem Tm.unproj_symm (A : Ty S) (a b p : Tm S) (E : Nat → Ty S) :
    (Tm.symm A a b p).unproj E =
      Tm.symm (A.unproj E) (a.unproj E) (b.unproj E) (p.unproj E) := by
  simp only [Tm.symm, unproj, unprojAux, Exp.unproj_wk]

theorem Tm.unproj_trans (A : Ty S) (a b x p s : Tm S) (E : Nat → Ty S) :
    (Tm.trans A a b x p s).unproj E =
      Tm.trans (A.unproj E) (a.unproj E) (b.unproj E) (x.unproj E) (p.unproj E) (s.unproj E) := by
  simp only [Tm.trans, unproj, unprojAux, Exp.unproj_wk]

theorem Tm.unproj_reflFam (A B : Ty S) (f : Tm S) (E : Nat → Ty S) :
    (Tm.reflFam A B f).unproj E =
      Tm.reflFam (A.unproj E) (B.unproj (extTys (A.unproj E) E)) (f.unproj E) := by
  simp only [Tm.reflFam, unproj, unprojAux, Exp.unproj_wk]

theorem Tm.unproj_valueAt (B : Ty S) (hf : f.unprojTy E = .pi A A₂) (ha : a.unprojTy E = A) :
    (Tm.valueAt B f g p a).unproj E = Tm.valueAt (B.unproj (extTys A E)) (f.unproj E) (g.unproj E)
      (p.unproj E) (a.unproj E) := by
  rw [Tm.valueAt, Tm.unproj_map _ _ hf, Exp.unproj_inst B a E ha]
  simp only [Tm.valueAt, unproj, unprojAux, Exp.unproj_wk]

theorem Tm.unproj_valueVar (B : Ty S) (hf : f.unprojTy E = .pi A A₂) :
    (Tm.valueVar B f g p).unproj (extTys A E) = Tm.valueVar (B.unproj (extTys A E)) (f.unproj E)
      (g.unproj E) (p.unproj E) := by
  have h₁ : f.wk.unprojTy (extTys A E) = (Exp.pi A A₂).wk := by
    rw [← hf]; exact congrArg Prod.snd (f.unprojAux_ren (E := E) (ρ := Nat.succ) fun _ => rfl)
  rw [Tm.valueVar, Tm.unproj_valueAt _ h₁ rfl, Exp.unproj_wkUnder, Exp.unproj_wk, Exp.unproj_wk,
    Exp.unproj_wk]
  rfl

theorem Tm.unproj_values (A B : Ty S) (hf : f.unprojTy E = .pi (A.unproj E) A₂) :
    (Tm.values A B f g p).unproj E = Tm.values (A.unproj E) (B.unproj (extTys (A.unproj E) E))
      (f.unproj E) (g.unproj E) (p.unproj E) := by
  have h₁ := Tm.unproj_valueVar (g := g) (p := p) B hf
  simp only [unproj] at h₁
  simp only [Tm.values, unproj, unprojAux, Exp.unproj_wk, h₁]

theorem Tm.unproj_extEta (A B : Ty S) (hf : f.unprojTy E = .pi (A.unproj E) A₂)
    (ha : a.unprojTy E = A.unproj E) :
    (Tm.extEta A B f g p a).unproj E = Tm.extEta (A.unproj E) (B.unproj (extTys (A.unproj E) E))
      (f.unproj E) (g.unproj E) (p.unproj E) (a.unproj E) := by
  have h₁ := Tm.unproj_values (g := g) (p := p) A B hf
  have h₃ := Exp.unproj_inst B a E ha
  have hv := fun (T T' : Ty S) => Tm.unproj_valueAt (E := extTys T (extTys T' E))
    (f := f.wk.wk) (g := g.wk.wk) (p := .var 1) (a := a.wk.wk) (A := (A.unproj E).wk.wk)
    (A₂ := A₂.wkUnder.wkUnder) B.wkUnder.wkUnder (by
      rw [unprojTy, Exp.unprojAux_wk₂, show (f.unprojAux E).2 = _ from hf]; rfl) (by
      rw [unprojTy, Exp.unprojAux_wk₂, show (a.unprojAux E).2 = _ from ha])
  simp only [Exp.unproj_wkUnder, Exp.unproj_wk] at hv
  rw [Tm.extEta, Tm.unproj_map _ _ rfl, hv]
  simp only [unproj] at h₁ h₃
  simp only [Tm.extEta, unproj, unprojAux, h₁, h₃]

theorem Tm.unproj_extEtaBeta (A B : Ty S) (hf : f.unprojTy E = .pi (A.unproj E) A₂)
    (ha : a.unprojTy E = A.unproj E) :
    (Tm.extEtaBeta A B f g p a).unproj E = Tm.extEtaBeta (A.unproj E)
      (B.unproj (extTys (A.unproj E) E)) (f.unproj E) (g.unproj E) (p.unproj E) (a.unproj E) := by
  have h₁ := Tm.unproj_values (g := g) (p := p) A B hf
  have h₂ := Tm.unproj_valueVar (g := g) (p := p) B hf
  have h₃ := Exp.unproj_inst B a E ha
  have h₄ := Tm.unproj_valueAt (g := g) (p := p) B hf ha
  have h₅ := Tm.unproj_valueAt (g := g) (p := .fnExt A B f g (Tm.values A B f g p)) B hf ha
  rw [Tm.extEtaBeta, Tm.unproj_trans, h₄, h₅]
  simp only [unproj] at h₁ h₂ h₃
  simp only [Tm.extEtaBeta, unproj, unprojAux, h₁, h₂, h₃, show (a.unprojAux E).2 = _ from ha]

theorem Tm.unproj_valueRuleRefl (A B : Ty S) (hf : f.unprojTy E = .pi (A.unproj E) A₂)
    (ha : a.unprojTy E = A.unproj E) :
    (Tm.valueRuleRefl A B f a).unproj E = Tm.valueRuleRefl (A.unproj E)
      (B.unproj (extTys (A.unproj E) E)) (f.unproj E) (a.unproj E) := by
  have h₁ := Tm.unproj_reflFam A B f E
  have h₃ := Exp.unproj_inst B a E ha
  have h₄ := Tm.unproj_valueAt (g := f) (p := .refl f) B hf ha
  have h₅ := Tm.unproj_valueAt (g := f) (p := .fnExt A B f f (Tm.reflFam A B f)) B hf ha
  have hv := fun (T T' : Ty S) => Tm.unproj_valueAt (E := extTys T (extTys T' E))
    (f := f.wk.wk) (g := f.wk.wk) (p := .var 1) (a := a.wk.wk) (A := (A.unproj E).wk.wk)
    (A₂ := A₂.wkUnder.wkUnder) B.wkUnder.wkUnder (by
      rw [unprojTy, Exp.unprojAux_wk₂, show (f.unprojAux E).2 = _ from hf]; rfl) (by
      rw [unprojTy, Exp.unprojAux_wk₂, show (a.unprojAux E).2 = _ from ha])
  simp only [Exp.unproj_wkUnder, Exp.unproj_wk] at hv
  rw [Tm.valueRuleRefl, Tm.valueCenter, Tm.unproj_trans, Tm.valueAlong, Tm.unproj_map _ _ rfl, hv,
    Tm.valueRefl, Tm.unproj_trans, Tm.unproj_symm, h₄, h₅]
  simp only [unproj] at h₁ h₃
  simp only [Tm.valueRuleRefl, Tm.valueCenter, Tm.valueAlong, Tm.valueRefl, Ty.pathsAt, unproj,
    unprojAux, h₁, h₃, Exp.unproj_wk]

theorem Tm.unproj_unpackEta (A : Ty S) (x : Tm S) (E : Nat → Ty S) :
    (Tm.unpackEta A x).unproj E = Tm.unpackEta (A.unproj E) (x.unproj E) := by
  rw [Tm.unpackEta, Tm.unproj_map _ _ rfl]
  simp only [Tm.unpackEta, unproj, unprojAux, Exp.unproj_wk]

theorem Ty.unproj_atSucc (C : Ty S) (E : Nat → Ty S) (X : Ty S) :
    C.atSucc.unproj (extTys X (extTys .nat E)) = Ty.atSucc (C.unproj (extTys .nat E)) := by
  refine congrArg Prod.fst (C.unprojAux_subst (E := extTys .nat E) (E' := extTys X (extTys .nat E))
    (τ := cons (.succ (.var 1)) fun i => .var (i + 2)) ?_)
  rintro (_ | i)
  · rfl
  · change (Exp.var (i + 2), (E i).wk.wk) = (.var (i + 2), (E i).wk.subst _)
    rw [wk_subst_cons, subst_shift₂]

theorem Tm.unproj_pairVars (B A : Ty S) (E : Nat → Ty S) :
    (Tm.pairVars B).unproj (extTys (B.unproj (extTys A E)) (extTys A E)) =
      Tm.pairVars (B.unproj (extTys A E)) := by
  simp only [Tm.pairVars, unproj, unprojAux]
  change Exp.pair (B.wkUnder.wkUnder.unproj (extTys A.wk.wk (extTys _ (extTys A E)))) _ _ = _
  rw [Exp.unproj_wkUnder, Exp.unproj_wkUnder]

theorem Exp.unproj_atPair (t : Exp S k) (B A : Ty S) (E : Nat → Ty S) :
    (t.atPair B).unproj (extTys (B.unproj (extTys A E)) (extTys A E)) =
      (t.unproj (extTys (.sig A (B.unproj (extTys A E))) E)).atPair (B.unproj (extTys A E)) := by
  refine congrArg Prod.fst (t.unprojAux_subst
    (τ := cons (Tm.pairVars (B.unproj (extTys A E))) fun i => .var (i + 2)) ?_)
  rintro (_ | i)
  · refine Prod.ext (Tm.unproj_pairVars B A E) ?_
    change Exp.sig A.wk.wk (B.wkUnder.wkUnder.unproj (extTys A.wk.wk (extTys _ (extTys A E)))) =
      (Exp.sig A (B.unproj (extTys A E))).wk.subst _
    rw [Exp.unproj_wkUnder, Exp.unproj_wkUnder, wk_subst_cons, subst_shift₂]; rfl
  · change (Exp.var (i + 2), (E i).wk.wk) = (.var (i + 2), (E i).wk.subst _)
    rw [wk_subst_cons, subst_shift₂]

/-- The translation keeps the form of a type. -/
theorem Exp.HasCode.unproj {A : Exp S k} (h : A.HasCode) (E : Nat → Ty S) :
    (A.unproj E).HasCode := by
  have hs : ∀ {k : Kind} {A : Exp S k}, A.IsSmall → ∀ E : Nat → Ty S, (A.unproj E).IsSmall := by
    intro k A
    induction A with
    | sig _ _ iA iB | pi _ _ iA iB => exact fun h E => ⟨iA h.1 _, iB h.2 _⟩
    | id _ _ _ iA => exact fun h E => iA h _
    | base | fam | el | nat => exact fun _ _ => trivial
    | _ => exact fun h => h.elim
  induction A generalizing E with
  | sig _ _ iA iB => exact ⟨iA h.1 _, iB h.2 _⟩
  | pi _ _ iA iB => exact ⟨hs h.1 _, iB h.2 _⟩
  | id _ _ _ => exact hs (A := _) h _
  | fam | el | nat => exact trivial
  | _ => exact h.elim

/-! ### The computation of a term at a pair -/

section Pair

variable (X B : Ty S) (h : Tm S) {a a' p z z' q : Tm S}

theorem Exp.unprojTy_transport (B : Ty S) (ha : a.unprojTy E = A) :
    (Tm.transport B a b p x).unprojTy E = (B.unproj (extTys A E)).subst (inst (b.unproj E)) := by
  simp only [Tm.transport, unprojTy, unprojAux]
  rw [show (a.unprojAux E).2 = A from ha,
    show (B.wk.unprojAux (pathTys A (a.unprojAux E).1 E)).1 = (B.unproj (extTys A E)).wk from
      B.unproj_wk _ _, wk_inst₂]

theorem Tm.unproj_onSnd (ha : a.unprojTy E = A) (z : Tm S) :
    (Tm.onSnd h a).unproj (pathTys ((B.unproj (extTys A E)).subst (inst (a.unproj E))) z E) =
      Tm.onSnd (h.unproj (extTys (B.unproj (extTys A E)) (extTys A E))) (a.unproj E) := by
  refine congrArg Prod.fst (h.unprojAux_subst
    (τ := cons (.var 1) (cons (a.unproj E).wk.wk fun i => .var (i + 2))) ?_)
  rintro (_ | _ | i)
  · refine Prod.ext rfl ?_
    change ((B.unproj (extTys A E)).subst (inst (a.unproj E))).wk.wk =
      (B.unproj (extTys A E)).wk.subst _
    rw [wk_subst_cons, ← subst_shift₂, subst_subst]
    refine subst_congr _ ?_
    rintro (_ | i)
    · exact subst_shift₂ _
    · rfl
  · change a.wk.wk.unprojAux _ = ((a.unproj E).wk.wk, A.wk.wk.subst _)
    rw [unprojAux_wk₂, wk_subst_cons, wk_subst_cons, subst_shift₂]
    exact Prod.ext rfl (congrArg (fun T : Ty S => T.wk.wk) ha)
  · change (Exp.var (i + 2), (E i).wk.wk) = (.var (i + 2), (E i).wk.wk.subst _)
    rw [wk_subst_cons, wk_subst_cons, subst_shift₂]

theorem Tm.unproj_onFst (ha : a.unprojTy E = A) (z : Tm S) :
    (Tm.onFst B h a z).unproj (pathTys A (a.unproj E) E) =
      Tm.onFst (B.unproj (extTys A E)) (h.unproj (extTys (B.unproj (extTys A E)) (extTys A E)))
        (a.unproj E) (z.unproj E) := by
  have ta : a.wk.wk.unprojTy (pathTys A (a.unproj E) E) = A.wk.wk := by
    rw [unprojTy, unprojAux_wk₂, show (a.unprojAux E).2 = A from ha]
  have eB : B.wkUnder.wkUnder.unproj (extTys A.wk.wk (pathTys A (a.unproj E) E)) =
      (B.unproj (extTys A E)).wkUnder.wkUnder := by rw [unproj_wkUnder, unproj_wkUnder]
  have e₁ := Tm.unproj_transport (b := .var 1) (p := .var 0) (x := z.wk.wk) B.wkUnder.wkUnder ta
  have e₂ := Exp.unprojTy_transport (b := .var 1) (p := .var 0) (x := z.wk.wk) B.wkUnder.wkUnder ta
  have hw := fun t : Tm S => congrArg Prod.fst (t.unprojAux_wk₂ (.id A.wk (a.unproj E).wk (.var 0))
    A E)
  rw [eB] at e₁ e₂
  rw [show a.wk.wk.unproj _ = _ from hw a, show z.wk.wk.unproj _ = _ from hw z] at e₁
  refine congrArg Prod.fst (h.unprojAux_subst
    (τ := cons (Tm.transport (B.unproj (extTys A E)).wkUnder.wkUnder (a.unproj E).wk.wk (.var 1)
      (.var 0) (z.unproj E).wk.wk) (cons (.var 1) fun i => .var (i + 2))) ?_)
  rintro (_ | _ | i)
  · refine Prod.ext e₁ (e₂.trans ?_)
    change (B.unproj (extTys A E)).wkUnder.wkUnder.subst (inst (.var 1)) =
      (B.unproj (extTys A E)).wk.subst _
    rw [wkUnder_end, wk_subst_cons, subst_cons_shift₂, wkUnder_end]
  · change (Exp.var 1, A.wk.wk) = (.var 1, A.wk.wk.subst _)
    rw [wk_subst_cons, wk_subst_cons, subst_shift₂]
  · change (Exp.var (i + 2), (E i).wk.wk) = (.var (i + 2), (E i).wk.wk.subst _)
    rw [wk_subst_cons, wk_subst_cons, subst_shift₂]

theorem Tm.unproj_map₂ (ha : a.unprojTy E = A) (ha' : a'.unprojTy E = A)
    (hz : z.unprojTy E = (B.unproj (extTys A E)).subst (inst (a.unproj E)))
    (hz' : z'.unprojTy E = (B.unproj (extTys A E)).subst (inst (a'.unproj E))) :
    (Tm.map₂ X B h a a' p z z' q).unproj E = Tm.map₂ (X.unproj E) (B.unproj (extTys A E))
      (h.unproj (extTys (B.unproj (extTys A E)) (extTys A E))) (a.unproj E) (a'.unproj E)
      (p.unproj E) (z.unproj E) (z'.unproj E) (q.unproj E) := by
  have t₀ := Exp.unprojTy_transport (b := a) (p := .refl a) (x := z) B ha
  have t₁ := Exp.unprojTy_transport (b := a') (p := p) (x := z) B ha
  have r₀ := Tm.unproj_transport (b := a) (p := .refl a) (x := z) B ha
  have r₁ := Tm.unproj_transport (b := a') (p := p) (x := z) B ha
  have er : (Exp.refl a).unproj E = .refl (a.unproj E) := by simp only [unproj, unprojAux]
  have eB : (B.wk.unproj (pathTys A (a.unproj E) E)) = (B.unproj (extTys A E)).wk :=
    B.unproj_wk _ _
  have ej : (Exp.jBeta B.wk a z).unproj E = .jBeta (B.unproj (extTys A E)).wk (a.unproj E)
      (z.unproj E) := by
    simp only [unproj, unprojAux] at eB ⊢
    rw [show (a.unprojAux E).2 = A from ha, eB]
  rw [Tm.map₂, Tm.unproj_trans, Tm.unproj_symm, Tm.unproj_trans, Tm.unproj_map _ _ t₀,
    Tm.unproj_map _ _ ha, Tm.unproj_map _ _ t₁, Exp.unproj_inst₂ h a z E ha hz,
    Exp.unproj_inst₂ h _ _ E ha t₀, Exp.unproj_inst₂ h _ _ E ha' t₁,
    Exp.unproj_inst₂ h _ _ E ha' hz',
    Tm.unproj_onSnd _ _ ha, Tm.unproj_onSnd _ _ ha', Tm.unproj_onFst _ _ ha, r₀, r₁, ej, er]
  rfl

end Pair

/-! ### The projections and the triangle -/

section Projections

variable (hs : s.unprojTy E = .sig A B)
include hs

theorem Exp.unprojAux_fst : (Exp.fst s).unprojAux E = (Tm.splitFst A B (s.unproj E), A) := by
  simp only [unprojAux]; rw [show (s.unprojAux E).2 = .sig A B from hs]; rfl

theorem Exp.unprojAux_snd : (Exp.snd s).unprojAux E =
    (Tm.splitSnd A B (s.unproj E), B.subst (inst (Tm.splitFst A B (s.unproj E)))) := by
  simp only [unprojAux]; rw [show (s.unprojAux E).2 = .sig A B from hs]; rfl

end Projections

theorem Tm.unprojAux_eta (B : Ty S) (hs : s.unprojTy E = .sig A (B.unproj (extTys A E))) :
    (Tm.eta B s).unprojAux E = (Tm.splitPair A (B.unproj (extTys A E)) (s.unproj E),
      .sig A (B.unproj (extTys A E))) := by
  simp only [unprojAux]; rw [show (s.unprojAux E).2 = _ from hs]; rfl

theorem Tm.unproj_fstBeta (B : Ty S) (ha : a.unprojTy E = A) :
    (Exp.fstBeta B a b).unproj E =
      Tm.splitFstBeta A (B.unproj (extTys A E)) (a.unproj E) (b.unproj E) := by
  simp only [unproj, unprojAux]; rw [show (a.unprojAux E).2 = _ from ha]

theorem Tm.unproj_sndBeta (B : Ty S) (ha : a.unprojTy E = A) :
    (Exp.sndBeta B a b).unproj E =
      Tm.splitSndBeta A (B.unproj (extTys A E)) (a.unproj E) (b.unproj E) := by
  simp only [unproj, unprojAux]; rw [show (a.unprojAux E).2 = _ from ha]

/-- **The type of the triangle rule**, after the translation. -/
theorem Tm.unproj_triangleTy (A B : Ty S)
    (hs : s.unprojTy E = .sig (A.unproj E) (B.unproj (extTys (A.unproj E) E))) :
    (Exp.id (.id (.sig A B) (Tm.at₂ (Tm.pairVars B) (.fst (Tm.eta B s)) (.snd (Tm.eta B s)))
        (Tm.at₂ (Tm.pairVars B) (.fst s) (.snd s))) (Tm.obsEta A (.sig A B) B (Tm.pairVars B) s)
      (Tm.obsBeta (.sig A B) B (Tm.pairVars B) s)).unproj E =
    ((Exp.triangle A (.sig A B) B (Tm.pairVars B) s).unprojAux E).2 := by
  have hw := Tm.unprojAux_eta B hs
  have hw₁ : (Tm.eta B s).unprojTy E = _ := congrArg Prod.snd hw
  have hw₂ : (Tm.eta B s).unproj E = _ := congrArg Prod.fst hw
  have hww := Tm.unprojAux_eta B hw₁
  have e₁ := Exp.unprojAux_fst hs
  have e₂ := Exp.unprojAux_snd hs
  have f₁ := Exp.unprojAux_fst hw₁
  have f₂ := Exp.unprojAux_snd hw₁
  have t₁ : (Exp.fst (Tm.eta B s)).unprojTy E = A.unproj E := congrArg Prod.snd f₁
  have t₂ : (Exp.fst s).unprojTy E = A.unproj E := congrArg Prod.snd e₁
  have t₃ : (Exp.snd (Tm.eta B s)).unprojTy E = (B.unproj (extTys (A.unproj E) E)).subst
      (inst ((Exp.fst (Tm.eta B s)).unproj E)) := by
    rw [show (Exp.fst (Tm.eta B s)).unproj E = _ from congrArg Prod.fst f₁]
    exact congrArg Prod.snd f₂
  have t₄ : (Exp.snd s).unprojTy E = (B.unproj (extTys (A.unproj E) E)).subst
      (inst ((Exp.fst s).unproj E)) := by
    rw [show (Exp.fst s).unproj E = _ from congrArg Prod.fst e₁]
    exact congrArg Prod.snd e₂
  have hβ := Tm.unproj_map₂ (q := .sndBeta B (.fst s) (.snd s)) (p := .fstBeta B (.fst s) (.snd s))
    (.sig A B) B (Tm.pairVars B) t₁ t₂ t₃ t₄
  have hη := Tm.unproj_map (b := s) (p := .pairEta A B s) (.sig A B)
    (Tm.eta B.wkUnder (.var 0)).wk hw₁
  rw [Tm.unproj_pairVars] at hβ
  rw [at₂_pairVars_eq, at₂_pairVars_eq, obsEta_pairVars, Tm.ap, Tm.obsBeta]
  have b₁ := Tm.unproj_fstBeta (b := .snd s) B t₂
  have b₂ := Tm.unproj_sndBeta (b := .snd s) B t₂
  have hk : (Tm.eta B.wkUnder (.var 0)).wk.unproj
      (pathTys (.sig (A.unproj E) (B.unproj (extTys (A.unproj E) E))) ((Tm.eta B s).unproj E) E) =
      (Tm.splitPair (A.unproj E).wk (B.unproj (extTys (A.unproj E) E)).wkUnder (.var 0)).wk := by
    have hB := B.unproj_wkUnder (.sig (A.unproj E) (B.unproj (extTys (A.unproj E) E)))
      (A.unproj E) E
    rw [Exp.unproj_wk, unproj, Tm.unprojAux_eta (A := (A.unproj E).wk) _ (by rw [hB]; rfl), hB]; rfl
  have b₃ : (Exp.pairEta A B s).unproj E = Tm.splitPairEta (A.unproj E)
      (B.unproj (extTys (A.unproj E) E)) (s.unproj E) := by simp only [unproj, unprojAux]
  rw [hk, hw₂, b₃] at hη
  rw [b₁, b₂, show (Exp.fst (Tm.eta B s)).unproj E = _ from congrArg Prod.fst f₁,
    show (Exp.snd (Tm.eta B s)).unproj E = _ from congrArg Prod.fst f₂,
    show (Exp.fst s).unproj E = _ from congrArg Prod.fst e₁,
    show (Exp.snd s).unproj E = _ from congrArg Prod.fst e₂, hw₂] at hβ
  have k₁ : (Tm.eta B (Tm.eta B s)).unproj E = _ := congrArg Prod.fst hww
  rw [hw₂] at k₁
  change Exp.id (.id (.sig _ _) ((Tm.eta B (Tm.eta B s)).unproj E) ((Tm.eta B s).unproj E))
    (Exp.unproj (Tm.map _ _ _ _ _) E) (Exp.unproj (Tm.map₂ _ _ _ _ _ _ _ _ _) E) = _
  rw [k₁, hw₂, hη, hβ]
  simp only [unprojAux]
  rfl

end Terms

end ComputationalPaths.DependentPath
