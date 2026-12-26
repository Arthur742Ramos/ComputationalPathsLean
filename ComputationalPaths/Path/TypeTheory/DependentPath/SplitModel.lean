/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.TermModel

/-!
# The groupoid model: elimination of a pair

In the model a pair is equal to the pair of its projections, so a case `c` for pairs has the value
`c` at the two projections of `s` (`SemTm.split`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {M : Model S} {C : SemCtx M}

/-- The case `c` at the two projections of `s`. -/
def SemTm.split (c s : SemTm M) : SemTm M := c.pull (cons (.snd s) (cons (.fst s) (.var M)))

/-- A family over a pair type, at the pair of the last two variables. -/
def SemTy.atPair (T : SemTy M) : SemTy M :=
  T.pull (cons (.pair (.var M 1) (.var M 0)) fun i => .var M (i + 2))

/-- Filling in two terms after a change of the environment. -/
theorem SemTm.pull_cons₂ {c a b : SemTm M} (σ : SemSub M) :
    (c.pull σ.up.up).pull (cons (b.pull σ) (cons (a.pull σ) (.var M))) =
      (c.pull (cons b (cons a (.var M)))).pull σ := by
  have e : ∀ g, σ.up.up.hom (SemSub.hom (cons (b.pull σ) (cons (a.pull σ) (.var M))) g) =
      SemSub.hom (cons b (cons a (.var M))) (σ.hom g) := by
    intro g
    refine EHom.ext (Env.ext ?_ ?_) (Env.ext ?_ ?_) ?_ <;> funext i <;>
      rcases i with _ | _ | i <;> rfl
  refine SemTm.ext ?_ ?_
  · funext γ; exact congrArg (fun k => c.obj k.src) (e γ.one)
  · funext g; exact congrArg c.arr (e g)

theorem SemTm.split_pull {c s : SemTm M} (σ : SemSub M) :
    SemTm.split (c.pull σ.up.up) (s.pull σ) = (SemTm.split c s).pull σ :=
  SemTm.pull_cons₂ (a := .fst s) (b := .snd s) σ

variable (hC : GoodCtx C)
include hC

/-- A family at the pair of two terms. -/
theorem atPair_pull {T : SemTy M} {a b t : SemTm M}
    (h : GoodTm C (T.atPair.pull (cons b (cons a (.var M)))) t) :
    GoodTm C (T.pull (cons (.pair a b) (.var M))) t := by
  have e : ∀ {g}, C.Hom g → SemSub.hom (cons (.pair (.var M 1) (.var M 0)) fun i => .var M (i + 2))
      (SemSub.hom (cons b (cons a (.var M))) g) = SemSub.hom (cons (.pair a b) (.var M)) g := by
    intro g _
    refine EHom.ext (Env.ext ?_ ?_) (Env.ext ?_ ?_) ?_ <;> funext i <;> cases i <;> rfl
  have e' : ∀ {γ}, C.Ob γ → SemSub.ob (cons (.pair (.var M 1) (.var M 0)) fun i => .var M (i + 2))
      (SemSub.ob (cons b (cons a (.var M))) γ) = SemSub.ob (cons (.pair a b) (.var M)) γ :=
    fun hγ => congrArg EHom.src (e (hC.one hγ))
  refine ⟨fun hγ => ?_, fun hg => ?_, h.one, fun hg hh f => ?_⟩
  · have := h.ob hγ
    change T.Ob (SemSub.ob _ (SemSub.ob _ _)) _ at this
    rw [e' hγ] at this; exact this
  · have := h.hom hg
    change T.Hom (SemSub.hom _ (SemSub.hom _ _)) _ at this
    rw [e hg] at this; exact this
  · have := h.mul hg hh f
    change _ = T.mulAr (SemSub.hom _ (SemSub.hom _ _)) (SemSub.hom _ (SemSub.hom _ _)) _ _ at this
    rw [e hg, e hh] at this; exact this

/-- A family at two terms with the same values. -/
theorem GoodTm.pull_congr {A T : SemTy M} {a a' t : SemTm M} (ha : GoodTm C A a)
    (ha' : GoodTm C A a') (e : ∀ {g}, C.Hom g → a'.hom g = a.hom g)
    (h : GoodTm C (T.pull (cons a' (.var M))) t) : GoodTm C (T.pull (cons a (.var M))) t := by
  have k : ∀ {g}, C.Hom g →
      SemSub.hom (cons a' (.var M)) g = SemSub.hom (cons a (.var M)) g := fun hg => by
    rw [SemSub.cons_hom hC ha' hg, SemSub.cons_hom hC ha hg, e hg]
  have k' : ∀ {γ}, C.Ob γ →
      SemSub.ob (cons a' (.var M)) γ = SemSub.ob (cons a (.var M)) γ :=
    fun hγ => congrArg EHom.src (k (hC.one hγ))
  refine ⟨fun hγ => ?_, fun hg => ?_, h.one, fun hg hh f => ?_⟩
  · have := h.ob hγ
    change T.Ob (SemSub.ob _ _) _ at this
    rw [k' hγ] at this; exact this
  · have := h.hom hg
    change T.Hom (SemSub.hom _ _) _ at this
    rw [k hg] at this; exact this
  · have := h.mul hg hh f
    change _ = T.mulAr (SemSub.hom _ _) (SemSub.hom _ _) _ _ at this
    rw [k hg, k hh] at this; exact this

omit hC in
/-- A term of a pair type is the pair of its projections. -/
theorem GoodTm.pair_fst_snd {A B : SemTy M} {s : SemTm M}
    (hs : GoodTm C (.sig A B) s) {g : EHom M} (hg : C.Hom g) :
    (SemTm.pair (.fst s) (.snd s)).hom g = s.hom g := by
  have h := (hs.hom hg).1
  exact Arrow.ext (Pt.pair_eta h.src) (Pt.pair_eta h.tgt) (Ar.pair_eta h.ar)

/-- **Elimination of a pair** in the model. -/
theorem GoodTm.split {A B T : SemTy M} {c s : SemTm M} (hA : GoodTy C A) (hB : GoodTy (C.ext A) B)
    (hc : GoodTm ((C.ext A).ext B) T.atPair c) (hs : GoodTm C (.sig A B) s) :
    GoodTm C (T.pull (cons s (.var M))) (.split c s) :=
  .pull_congr hC hs (.pair hC hA hB hs.fst (.snd hC hs)) (GoodTm.pair_fst_snd hs)
    (atPair_pull hC (hc.pull (.cons (T := B) hC (.inst hC hs.fst) (.snd hC hs))))

/-- The case at a pair of two terms. -/
theorem GoodTm.split_pair {A B T : SemTy M} {c a b : SemTm M}
    (hc : GoodTm ((C.ext A).ext B) T.atPair c) (ha : GoodTm C A a)
    (hb : GoodTm C (B.pull (cons a (.var M))) b) :
    GoodTm C (T.pull (cons (.pair a b) (.var M))) (c.pull (cons b (cons a (.var M)))) :=
  atPair_pull hC (hc.pull (.cons (T := B) hC (.inst hC ha) hb))

end ComputationalPaths.DependentPath
