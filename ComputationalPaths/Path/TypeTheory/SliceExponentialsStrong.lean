/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.ExponentialLoopAt
import ComputationalPaths.Path.TypeTheory.MissingPi

/-!
# Ordinary function spaces over all objects are strong

An ordinary homotopy exponential need not be strong, even if every two objects of the path category
have one (`AllExponentials.lean`).  It is strong if every two fibrations into the same object `I`
have an ordinary homotopy exponential in the slice over `I`, for all `I` (`HasSliceExponentials`).
Pi-types of families that are not constant are not needed.

* `IsSliceExponential.isStrongSliceExponential`: then all these exponentials are strong.
* `hasSliceExponentials_iff_strong`: so all ordinary ones exist exactly if all strong ones do.
* `IsExponential.isStrongExponential_of_slices`: the case of two objects.
* `not_hasSliceExponentials_torsionGroupoid`: so the path category of the small torsion groupoids,
  where every two objects have an ordinary homotopy exponential, lacks one in some slice.
  `not_isSliceExponential_pathsFrom` names it: over the group `loops` of the roots of unity, the
  paths from the point and the constant family `loops` have none.

The proof has the three steps of `OrdinaryPiStrong.lean`.  Only the first one uses other Pi-types,
and `ExponentialLoopAt.lean` replaces it.

`HasPi C` implies `HasSliceExponentials C` (`HasPi.hasSliceExponentials`).  We don't know whether
the converse holds.
-/

namespace ComputationalPaths.PathCategories

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [PathCategory C]

section Constant

variable {J A X Y : C} {g : A ⟶ J} [IsFib g] {f : X ⟶ A} [IsFib f] {t : Y ⟶ J} [IsFib t] {k : X ⟶ Y}

/-- The loop of `ExpOver.exists_conj_loop`, for a Pi-type of a constant family. -/
theorem PiOver.exists_conj_loop_of_constant (hC : HasSliceExponentials C)
    (S : PiOver (𝟙 J) g g (𝟙 A) f) (sq : IsPullback g (𝟙 A) (𝟙 J) g) (sq' : IsPullback k f t g)
    (a : J ⟶ S.E) (l : (g ≫ a) ≫ S.e ≫ 𝟙 J = 𝟙 A ≫ g) :
    ∃ d : Cell f (S.app (g ≫ a) (𝟙 A) l) (S.app (g ≫ a) (𝟙 A) l),
      ∀ h : Cell f (S.app (g ≫ a) (𝟙 A) l) (S.app (g ≫ a) (𝟙 A) l),
        ∃ R : Cell S.e (g ≫ a) (g ≫ a), S.appCell sq R (𝟙 A) l l = d.symm ◇ h ◇ d := by
  let P := S.expOver sq (j' := 𝟙 J) (by rwa [Category.comp_id])
  have ek : S.app (g ≫ a) (𝟙 A) l ≫ k = P.app (g ≫ a) (𝟙 A) l := Category.assoc _ _ _
  have ok : IsOver f t k := Cell.isOver_of_isPullback sq'
  obtain ⟨d, hd⟩ := P.exists_conj_loop hC a l rfl
  refine ⟨Cell.pull sq' rfl ek ek d, fun h => ?_⟩
  obtain ⟨R, hR⟩ := hd (h.push ok ek ek)
  refine ⟨R, Cell.push_injective sq' ek ek ?_⟩
  rw [Cell.push_trans _ _ _ _ ek, Cell.push_trans _ _ _ _ ek, Cell.push_symm, Cell.push_pull, ← hR]
  exact Cell.push_push (S.isOver_ev sq) ok _ _ _ _ _ P.isOver_ev

end Constant

section Family

variable {E J I X Y : C} {e : E ⟶ J} [IsFib e] {g : I ⟶ J} [IsFib g] {f : X ⟶ I} [IsFib f]
  {t : Y ⟶ J} [IsFib t] {k : X ⟶ Y}

/-- The base change of a constant family is a constant family. -/
theorem isPullback_constant (sq : IsPullback k f t g) {T : C} (d : T ⟶ J) : IsPullback
    (Fp.lift (Fp.fst (Fp.snd d g) f ≫ Fp.fst d g) (Fp.snd _ _ ≫ k)
      (by rw [Category.assoc, Fp.w, Category.assoc, sq.w, Fp.w_assoc]) : _ ⟶ Fp d t)
    (Fp.fst (Fp.snd d g) f) (Fp.fst d t) (Fp.fst d g) := by
  have w : ∀ (s : PullbackCone (Fp.fst d t) (Fp.fst d g)),
      (s.fst ≫ Fp.snd d t) ≫ t = (s.snd ≫ Fp.snd d g) ≫ g := fun s => by
    rw [Category.assoc, ← Fp.w, Category.assoc, ← Fp.w, reassoc_of% s.condition]
  refine ⟨⟨Fp.lift_fst _ _ _⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => Fp.lift s.snd (sq.lift _ _ (w s)) (sq.lift_snd _ _ _).symm)
    (fun s => ?_) (fun s => Fp.lift_fst _ _ _) fun s m h h' => ?_⟩⟩
  · exact Fp.ext (by simp [s.condition]) (by simp)
  · refine Fp.ext (by simp [h']) (sq.hom_ext ?_ ?_)
    · rw [Fp.lift_snd, sq.lift_fst, ← h]; simp
    · rw [Fp.lift_snd, sq.lift_snd, Category.assoc, ← Fp.w, reassoc_of% h']

/-- **Homotopy Pi-types of constant families are strong**, if every two fibrations into the same
object have an ordinary homotopy exponential over it. -/
theorem IsPi.isStrongPi_of_constant (hC : HasSliceExponentials C) {ε : Fp e g ⟶ X}
    (hε : IsPi e g f ε) (sq : IsPullback k f t g) : IsStrongPi e g f ε :=
  hε.isStrongPi_of_loops fun d sq' b hb l h =>
    PiOver.exists_loop_of_conj hC _ sq' b hb l
      (PiOver.exists_conj_loop_of_constant hC _ sq' (isPullback_constant sq d) b l) h

end Family

/-! ## The result -/

variable {E X Y I : C} {e : E ⟶ I} [IsFib e] {x : X ⟶ I} [IsFib x] {y : Y ⟶ I} [IsFib y]

/-- The strong property, for all test maps and not only for fibrations. -/
theorem IsSliceExponential.isStrongPi (hC : HasSliceExponentials C) {ε : Fp e x ⟶ Y}
    (hε : IsSliceExponential e x y ε) : IsStrongPi e x (Fp.fst x y) (pairEvaluation ε hε.over) :=
  hε.isPi.isStrongPi_of_constant hC (Fp.isPullback x y).flip

/-- **If every two fibrations into the same object have an ordinary homotopy exponential over it,
then all these exponentials are strong.** -/
theorem IsSliceExponential.isStrongSliceExponential (hC : HasSliceExponentials C) {ε : Fp e x ⟶ Y}
    (hε : IsSliceExponential e x y ε) : IsStrongSliceExponential e x y ε := by
  refine ⟨hε.over, hε.exists_lam, fun {T} d _ a a' l l' c => ?_⟩
  obtain ⟨k, hk⟩ := (hε.isStrongPi hC).full d a a' l l' (Cell.pull (Fp.isPullback x y).flip
    ((valueAt_pairEvaluation_fst ε hε.over d a l).trans
      (valueAt_pairEvaluation_fst ε hε.over d a' l').symm)
    (valueAt_pairEvaluation ε hε.over d a l) (valueAt_pairEvaluation ε hε.over d a' l') c)
  refine ⟨k, ?_⟩
  have := congrArg (fun c => c.push (Cell.isOver_of_isPullback (Fp.isPullback x y).flip)
    (valueAt_pairEvaluation ε hε.over d a l) (valueAt_pairEvaluation ε hε.over d a' l')) hk
  simp only [Cell.push_pull] at this
  rw [← this]
  exact (push_valueCell_pairEvaluation ε hε.over l l' k).symm

/-- **All ordinary homotopy exponentials over all objects exist exactly if all strong ones do.** -/
theorem hasSliceExponentials_iff_strong : HasSliceExponentials C ↔
    ∀ {X Y I : C} (x : X ⟶ I) (y : Y ⟶ I) [IsFib x] [IsFib y],
      ∃ (E : C) (e : E ⟶ I) (_ : IsFib e) (ε : Fp e x ⟶ Y), IsStrongSliceExponential e x y ε :=
  ⟨fun hC _ _ _ x y _ _ => by
    obtain ⟨E, e, he, ε, h⟩ := hC x y; exact ⟨E, e, he, ε, h.isStrongSliceExponential hC⟩,
  fun h _ _ _ x y _ _ => by
    obtain ⟨E, e, he, ε, h⟩ := h x y; exact ⟨E, e, he, ε, h.isSliceExponential⟩⟩

/-- Under the same assumption, the ordinary homotopy exponentials of two objects are strong. -/
theorem IsExponential.isStrongExponential_of_slices {E X Y : C} (hC : HasSliceExponentials C)
    {ε : E ⊗ X ⟶ Y} (hε : IsExponential ε) : IsStrongExponential ε :=
  hε.isStrongExponential_of_isStrongPi (hε.isPi.isStrongPi_of_constant hC (isPullback_snd X Y))

/-! ## The torsion groupoids -/

/-- The path category of the small torsion groupoids has an ordinary homotopy exponential for every
two objects (`evaluate_isExponential`), but not for every two fibrations into the same object. -/
theorem not_hasSliceExponentials_torsionGroupoid : ¬ HasSliceExponentials TorsionGroupoid :=
  fun h => not_isStrongExponential _
    ((evaluate_isExponential numbers loops).isStrongExponential_of_slices h)

open MissingPi TorsionGroupoid in
/-- **A missing exponential**: in the slice over `loops`, the paths from the point and the constant
family `loops` have no ordinary homotopy exponential. -/
theorem not_isSliceExponential_pathsFrom {E : TorsionGroupoid} {e : E ⟶ loops} [IsFib e]
    {ε : Fp e (pathsEnd loops star) ⟶ loops ⊗ loops} :
    ¬ IsSliceExponential e (pathsEnd loops star) (fst loops loops) ε := fun h =>
  not_isPi_pathsFrom (h.isPi.of_iso (f' := fst (pathsFrom loops star) loops)
    (φ := lift (Fp.fst _ _) (Fp.snd _ _ ≫ snd loops loops))
    (ψ := Fp.lift (fst _ _) (lift (fst _ _ ≫ pathsEnd loops star) (snd _ _)) (by simp))
    (lift_fst _ _) (by ext <;> simp)
    (Fp.ext (by simp) (by ext <;> simp [Fp.w])))

end ComputationalPaths.PathCategories
