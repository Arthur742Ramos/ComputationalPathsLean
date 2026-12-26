/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.TermValue

/-!
# The equations for the universe

The equations of the recursion `Values.sem` for the terms of the universe.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement
open DependentPath (cons inst inst₂)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c : Stage S}

namespace Values

variable (E : EdgeVals S) (e : Asg c)

theorem sem_univ : sem E .univ e = (.star, .univ) := by rw [sem]

theorem sem_el (a : Tm S) : sem E (.el a) e = (.star, .ofVal (val E a e)) := by rw [sem]

theorem sem_code (A : Ty S) : sem E (.code A) e = ((code E A e).pointVal, .univ) := by rw [sem]

theorem sem_pack (A : Ty S) (a : Tm S) : sem E (.pack A a) e =
    ((code E A e).packVal (a.subst e.tm) (val E a e), .ofVal (code E A e).pointVal) := by rw [sem]

theorem sem_unpack (A : Ty S) (x : Tm S) : sem E (.unpack A x) e =
    ((code E A e).unpackVal (x.subst e.tm) (val E x e), code E A e) := by rw [sem]

theorem sem_unpackPack (A : Ty S) (a : Tm S) : sem E (.unpackPack A a) e =
    (.path ((code E A e).packVals (a.subst e.tm) (val E a e)).2,
      .id (code E A e) (.unpack (code E A e).ty (.pack (code E A e).ty (a.subst e.tm)))
        (a.subst e.tm) ((code E A e).packVals (a.subst e.tm) (val E a e)).1 (val E a e)) := by
  rw [sem]

theorem sem_packUnpack (A : Ty S) (x : Tm S) : sem E (.packUnpack A x) e =
    (.path ((val E x e).res c.pr), .id (.ofVal (code E A e).pointVal)
      (.pack (code E A e).ty (.unpack (code E A e).ty (x.subst e.tm))) (x.subst e.tm)
      ((code E A e).packVal (.unpack (code E A e).ty (x.subst e.tm))
        ((code E A e).unpackVal (x.subst e.tm) (val E x e))) (val E x e)) := by
  rw [sem]

/-- The values for `unpackPack A (unpack A x)`. -/
noncomputable def semRound (A : Ty S) (x : Tm S) (e : Asg c) : Value c × Value c.sq :=
  (code E A e).packVals (.unpack (code E A e).ty (x.subst e.tm))
    ((code E A e).unpackVal (x.subst e.tm) (val E x e))

theorem sem_codeTriangle (A : Ty S) (x : Tm S) : sem E (.codeTriangle A x) e =
    (.path ((Value.path (semRound E A x e).2).res c.pr),
      .id (.id (code E A e) (.unpack (code E A e).ty (.pack (code E A e).ty
          (.unpack (code E A e).ty (x.subst e.tm)))) (.unpack (code E A e).ty (x.subst e.tm))
          (semRound E A x e).1 ((code E A e).unpackVal (x.subst e.tm) (val E x e)))
        (Tm.unpackEta (code E A e).ty (x.subst e.tm))
        (.unpackPack (code E A e).ty (.unpack (code E A e).ty (x.subst e.tm)))
        (.path (semRound E A x e).2) (.path (semRound E A x e).2)) := by
  rw [sem]; rfl

theorem sem_ua (a b f g h h' : Tm S) : sem E (.ua a b f g h h') e =
    (.the fun v => ∃ z, v = .path z ∧ IsUa (a.subst e.tm) (b.subst e.tm) (f.subst e.tm)
        (g.subst e.tm) (h.subst e.tm) (h'.subst e.tm) (val E a e) (val E b e) (val E f e) z,
      .id .univ (a.subst e.tm) (b.subst e.tm) (val E a e) (val E b e)) := by
  rw [sem]

/-- The values for `uaBeta a b f g h h' x`. -/
noncomputable def semUa (a b f g h h' x : Tm S) (e : Asg c) : Value c × Value c.sq :=
  uaVals (a.subst e.tm) (b.subst e.tm) (f.subst e.tm) (g.subst e.tm) (h.subst e.tm)
    (h'.subst e.tm) (x.subst e.tm) (val E b e) ((val E f e).ap (x.subst e.tm) (val E x e))

theorem sem_uaBeta (a b f g h h' x : Tm S) : sem E (.uaBeta a b f g h h' x) e =
    (.path (((val E f e).ap (x.subst e.tm) (val E x e)).res c.pr),
      .id (.ofVal (val E b e)) (Tm.uaMove (a.subst e.tm) (b.subst e.tm) (f.subst e.tm)
          (g.subst e.tm) (h.subst e.tm) (h'.subst e.tm) (x.subst e.tm))
        (.app (f.subst e.tm) (x.subst e.tm)) (semUa E a b f g h h' x e).1
        ((val E f e).ap (x.subst e.tm) (val E x e))) := by
  rw [sem]; rfl

theorem val_code (A : Ty S) : val E (.code A) e = (code E A e).pointVal :=
  congrArg Prod.fst (sem_code E e A)

theorem code_code (A : Ty S) : code E (.code A) e = .univ := congrArg Prod.snd (sem_code E e A)

theorem code_univ : code E .univ e = .univ := congrArg Prod.snd (sem_univ E e)

theorem code_el (a : Tm S) : code E (.el a) e = .ofVal (val E a e) :=
  congrArg Prod.snd (sem_el E e a)

theorem val_pack (A : Ty S) (a : Tm S) : val E (.pack A a) e =
    (code E A e).packVal (a.subst e.tm) (val E a e) := congrArg Prod.fst (sem_pack E e A a)

theorem code_pack (A : Ty S) (a : Tm S) : code E (.pack A a) e =
    .ofVal (code E A e).pointVal := congrArg Prod.snd (sem_pack E e A a)

theorem val_unpack (A : Ty S) (x : Tm S) : val E (.unpack A x) e =
    (code E A e).unpackVal (x.subst e.tm) (val E x e) := congrArg Prod.fst (sem_unpack E e A x)

theorem code_unpack (A : Ty S) (x : Tm S) : code E (.unpack A x) e = code E A e := by
  rw [code, sem_unpack]

theorem code_id (A : Ty S) (a b : Tm S) : code E (.id A a b) e =
    .id (code E A e) (a.subst e.tm) (b.subst e.tm) (val E a e) (val E b e) :=
  congrArg Prod.snd (sem_id E e A a b)

theorem tm_res {c' : Stage S} (ρ : Stage.Map c' c) {k : Kind} (t : Exp S k) :
    t.subst (e.res ρ).tm = (t.subst e.tm).subst ρ.sub := (Exp.subst_subst _ _ _).symm

end Values

end ComputationalPaths.DependentPath
