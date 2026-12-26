/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.PathCategory
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Lifting in path categories

The basic homotopy theory of a path category (`PathCategory.lean`; den Besten, arXiv:2010.14313,
Definition 2.1), as far as the Pi-types of `HomotopyPi.lean` need it.  These facts are known: they
hold in Brown's categories of fibrant objects in which every object is cofibrant.

* `IsFib` and `IsWeq` say that a map is a fibration or a weak equivalence, as classes.
* `Fp a p` is a chosen pullback of the fibration `p` along `a` (a fibre product).
* `exists_factorization`: every map is a weak equivalence followed by a fibration.
* `exists_lift`: a square from a weak equivalence to a fibration has a filler, if the upper triangle
  is only asked for up to a homotopy over the base; `exists_extension` is another form.
* `Pa p` is a chosen space of paths in the fibres of a fibration `p`, and `Ho p x x'` says that the
  maps `x` and `x'` are homotopic over the base of `p`.
* `exists_path_of_weq`: a homotopy over the base may be given after a weak equivalence.  This is
  path induction.
-/

namespace ComputationalPaths.PathCategories

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [PathCategory C]

/-! ## Fibrations and weak equivalences -/

/-- `p` is a fibration. -/
class IsFib {X Y : C} (p : X ⟶ Y) : Prop where
  out : PathCategory.Fib p

/-- `w` is a weak equivalence. -/
class IsWeq {X Y : C} (w : X ⟶ Y) : Prop where
  out : PathCategory.Weq w

instance {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [IsFib f] [IsFib g] : IsFib (f ≫ g) :=
  ⟨PathCategory.fib_comp f g IsFib.out IsFib.out⟩

instance isFib_of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] : IsFib f :=
  ⟨(PathCategory.iso f inferInstance).1⟩

theorem isWeq_of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] : IsWeq f :=
  ⟨(PathCategory.iso f inferInstance).2⟩

instance {X : C} : IsWeq (𝟙 X) := isWeq_of_isIso _

instance {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [IsWeq f] [IsWeq g] : IsWeq (f ≫ g) := by
  have := (PathCategory.two_of_six f (𝟙 Y) g (by rw [Category.comp_id]; exact IsWeq.out)
    (by rw [Category.id_comp]; exact IsWeq.out)).2.2.2
  rw [Category.id_comp] at this
  exact ⟨this⟩

theorem isWeq_of_comp_right {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [hg : IsWeq g]
    (h : IsWeq (f ≫ g)) : IsWeq f :=
  ⟨(PathCategory.two_of_six f g (𝟙 Z) h.out (by rw [Category.comp_id]; exact hg.out)).1⟩

theorem isWeq_of_comp_left {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [hf : IsWeq f]
    (h : IsWeq (f ≫ g)) : IsWeq g :=
  ⟨(PathCategory.two_of_six (𝟙 X) f g (by rw [Category.id_comp]; exact hf.out) h.out).2.2.1⟩

/-- A section of a weak equivalence is a weak equivalence. -/
theorem isWeq_of_section {X Y : C} {f : X ⟶ Y} {g : Y ⟶ X} [IsWeq g] (h : f ≫ g = 𝟙 X) :
    IsWeq f := isWeq_of_comp_right f g (h ▸ inferInstance)

instance (X : C) : IsFib (toUnit X) := ⟨PathCategory.fib_terminal X⟩

/-! ## Pullbacks -/

section Pullback

variable {X Y Z : C} (a : X ⟶ Z) (p : Y ⟶ Z) [IsFib p]

/-- The pullback of a fibration `p` along `a`. -/
noncomputable def Fp : C := (PathCategory.exists_pullback a p IsFib.out).choose

/-- The first projection. -/
noncomputable def Fp.fst : Fp a p ⟶ X :=
  (PathCategory.exists_pullback a p IsFib.out).choose_spec.choose

/-- The second projection. -/
noncomputable def Fp.snd : Fp a p ⟶ Y :=
  (PathCategory.exists_pullback a p IsFib.out).choose_spec.choose_spec.choose

theorem Fp.isPullback : IsPullback (Fp.fst a p) (Fp.snd a p) a p :=
  (PathCategory.exists_pullback a p IsFib.out).choose_spec.choose_spec.choose_spec

@[reassoc] theorem Fp.w : Fp.fst a p ≫ a = Fp.snd a p ≫ p := (Fp.isPullback a p).w

instance : IsFib (Fp.fst a p) := ⟨PathCategory.fib_pullback (Fp.isPullback a p) IsFib.out⟩

instance [IsWeq p] : IsWeq (Fp.fst a p) :=
  ⟨PathCategory.acyclic_pullback (Fp.isPullback a p) IsFib.out IsWeq.out⟩

instance [IsFib a] : IsFib (Fp.snd a p) :=
  ⟨PathCategory.fib_pullback (Fp.isPullback a p).flip IsFib.out⟩

instance [IsFib a] [IsWeq a] : IsWeq (Fp.snd a p) :=
  ⟨PathCategory.acyclic_pullback (Fp.isPullback a p).flip IsFib.out IsWeq.out⟩

variable {a p}

/-- The map into the pullback. -/
noncomputable def Fp.lift {W : C} (f : W ⟶ X) (g : W ⟶ Y) (h : f ≫ a = g ≫ p) : W ⟶ Fp a p :=
  (Fp.isPullback a p).lift f g h

@[reassoc (attr := simp)] theorem Fp.lift_fst {W : C} (f : W ⟶ X) (g : W ⟶ Y)
    (h : f ≫ a = g ≫ p) : Fp.lift f g h ≫ Fp.fst a p = f := (Fp.isPullback a p).lift_fst _ _ _

@[reassoc (attr := simp)] theorem Fp.lift_snd {W : C} (f : W ⟶ X) (g : W ⟶ Y)
    (h : f ≫ a = g ≫ p) : Fp.lift f g h ≫ Fp.snd a p = g := (Fp.isPullback a p).lift_snd _ _ _

theorem Fp.ext {W : C} {f g : W ⟶ Fp a p} (h : f ≫ Fp.fst a p = g ≫ Fp.fst a p)
    (h' : f ≫ Fp.snd a p = g ≫ Fp.snd a p) : f = g := (Fp.isPullback a p).hom_ext h h'

end Pullback

/-! ## Factorization and lifting -/

instance (X Y : C) : IsFib (fst X Y) := by
  have h : IsPullback (fst X Y) (snd X Y) (toUnit X) (toUnit Y) :=
    ⟨⟨toUnit_unique _ _⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s => CartesianMonoidalCategory.lift s.fst s.snd)
      (fun s => lift_fst _ _) (fun s => lift_snd _ _)
      fun s m h h' => CartesianMonoidalCategory.hom_ext _ _ (by simp [h]) (by simp [h'])⟩⟩
  exact ⟨PathCategory.fib_pullback h IsFib.out⟩

instance (X Y : C) : IsFib (snd X Y) := by
  have h : IsPullback (snd X Y) (fst X Y) (toUnit Y) (toUnit X) :=
    ⟨⟨toUnit_unique _ _⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s => CartesianMonoidalCategory.lift s.snd s.fst)
      (fun s => lift_snd _ _) (fun s => lift_fst _ _)
      fun s m h h' => CartesianMonoidalCategory.hom_ext _ _ (by simp [h']) (by simp [h])⟩⟩
  exact ⟨PathCategory.fib_pullback h IsFib.out⟩

/-- Every map is a section of an acyclic fibration, followed by a fibration. -/
theorem exists_factorization_section {X Y : C} (f : X ⟶ Y) :
    ∃ (Q : C) (w : X ⟶ Q) (r : Q ⟶ X) (q : Q ⟶ Y), IsFib r ∧ IsWeq r ∧ IsFib q ∧ w ≫ r = 𝟙 X ∧
      w ≫ q = f := by
  obtain ⟨P⟩ := PathCategory.exists_path Y
  have : IsFib (lift P.s P.t) := ⟨P.fib⟩
  have : IsWeq P.r := ⟨P.weq⟩
  have : IsFib P.s := by rw [← lift_fst P.s P.t]; infer_instance
  have : IsWeq P.s := isWeq_of_comp_left P.r P.s (P.r_s ▸ inferInstance)
  let w : X ⟶ Fp f P.s := Fp.lift (𝟙 X) (f ≫ P.r) (by simp [P.r_s])
  have e : IsPullback (lift (Fp.fst f P.s) (Fp.snd f P.s ≫ P.t)) (Fp.snd f P.s) (f ▷ Y)
      (lift P.s P.t) := by
    refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s => Fp.lift (s.fst ≫ fst _ _) s.snd ?_) (fun s => ?_) (fun s => ?_)
      fun s m h h' => ?_⟩⟩
    · ext <;> simp [Fp.w]
    · have := congrArg (· ≫ fst _ _) s.condition
      simpa using this
    · have := congrArg (· ≫ snd _ _) s.condition
      ext
      · simp
      · simpa using this.symm
    · simp
    · refine Fp.ext ?_ (by simpa using h')
      simp [← h]
  have : IsFib (lift (Fp.fst f P.s) (Fp.snd f P.s ≫ P.t)) :=
    ⟨PathCategory.fib_pullback e P.fib⟩
  refine ⟨_, w, Fp.fst f P.s, Fp.snd f P.s ≫ P.t, inferInstance, inferInstance, ?_,
    Fp.lift_fst _ _ _, ?_⟩
  · rw [← lift_snd (Fp.fst f P.s) (Fp.snd f P.s ≫ P.t)]; infer_instance
  · simp [w, P.r_t]

/-- Every map is a weak equivalence followed by a fibration. -/
theorem exists_factorization {X Y : C} (f : X ⟶ Y) :
    ∃ (Q : C) (w : X ⟶ Q) (q : Q ⟶ Y), IsWeq w ∧ IsFib q ∧ w ≫ q = f := by
  obtain ⟨Q, w, r, q, -, hr, hq, h, e⟩ := exists_factorization_section f
  exact ⟨Q, w, q, isWeq_of_section h, hq, e⟩

/-- A partial section of a fibration, given over a weak equivalence, shows that there is a
section. -/
theorem exists_section' {A B Y : C} (w : A ⟶ B) [IsWeq w] (p : Y ⟶ B) [IsFib p] (a : A ⟶ Y)
    (h : a ≫ p = w) : ∃ (Q : C) (w' : A ⟶ Q) (q : Q ⟶ Y) (σ : B ⟶ Q), IsWeq (q ≫ p) ∧
      IsFib q ∧ w' ≫ q = a ∧ σ ≫ q ≫ p = 𝟙 B := by
  obtain ⟨Q, w', q, hw, hq, e⟩ := exists_factorization a
  have : IsWeq (q ≫ p) := isWeq_of_comp_left w' (q ≫ p) (by
    rw [← Category.assoc, e, h]; infer_instance)
  obtain ⟨σ, hσ⟩ := PathCategory.exists_section (q ≫ p) IsFib.out IsWeq.out
  exact ⟨Q, w', q, σ, this, hq, e, hσ⟩

/-- **Lifting along a weak equivalence**: a partial lift gives a lift. -/
theorem exists_lift {A B Y Z : C} (w : A ⟶ B) [IsWeq w] (p : Y ⟶ Z) [IsFib p] (b : B ⟶ Z)
    (a : A ⟶ Y) (h : a ≫ p = w ≫ b) : ∃ y : B ⟶ Y, y ≫ p = b := by
  obtain ⟨Q, w', q, σ, -, -, -, e⟩ := exists_section' w (Fp.fst b p)
    (Fp.lift w a h.symm) (by simp)
  refine ⟨σ ≫ q ≫ Fp.snd b p, ?_⟩
  rw [Category.assoc, Category.assoc, ← Fp.w, ← Category.assoc, ← Category.assoc,
    Category.assoc σ, e, Category.id_comp]

/-! ## Paths over a base -/

section Paths

variable {Y Z : C} (p : Y ⟶ Z) [IsFib p]

theorem exists_pathOver : ∃ (P : C) (r : Y ⟶ P) (m : P ⟶ Fp p p), IsWeq r ∧ IsFib m ∧
    r ≫ m = Fp.lift (𝟙 Y) (𝟙 Y) rfl := exists_factorization _

/-- The paths in `Y` over `Z`. -/
noncomputable def Pa : C := (exists_pathOver p).choose

/-- The trivial path. -/
noncomputable def Pa.r : Y ⟶ Pa p := (exists_pathOver p).choose_spec.choose

/-- The two ends of a path. -/
noncomputable def Pa.m : Pa p ⟶ Fp p p := (exists_pathOver p).choose_spec.choose_spec.choose

instance : IsWeq (Pa.r p) := (exists_pathOver p).choose_spec.choose_spec.choose_spec.1

instance : IsFib (Pa.m p) := (exists_pathOver p).choose_spec.choose_spec.choose_spec.2.1

theorem Pa.r_m : Pa.r p ≫ Pa.m p = Fp.lift (𝟙 Y) (𝟙 Y) rfl :=
  (exists_pathOver p).choose_spec.choose_spec.choose_spec.2.2

/-- The start of a path. -/
noncomputable def Pa.s : Pa p ⟶ Y := Pa.m p ≫ Fp.fst p p

/-- The end of a path. -/
noncomputable def Pa.t : Pa p ⟶ Y := Pa.m p ≫ Fp.snd p p

@[reassoc (attr := simp)] theorem Pa.m_fst : Pa.m p ≫ Fp.fst p p = Pa.s p := rfl

@[reassoc (attr := simp)] theorem Pa.m_snd : Pa.m p ≫ Fp.snd p p = Pa.t p := rfl

@[reassoc (attr := simp)] theorem Pa.r_s : Pa.r p ≫ Pa.s p = 𝟙 Y := by
  rw [Pa.s, ← Category.assoc, Pa.r_m, Fp.lift_fst]

@[reassoc (attr := simp)] theorem Pa.r_t : Pa.r p ≫ Pa.t p = 𝟙 Y := by
  rw [Pa.t, ← Category.assoc, Pa.r_m, Fp.lift_snd]

@[reassoc] theorem Pa.s_p : Pa.s p ≫ p = Pa.t p ≫ p := by
  rw [Pa.s, Pa.t, Category.assoc, Category.assoc, Fp.w]

instance : IsFib (Pa.s p) := by rw [Pa.s]; infer_instance
instance : IsFib (Pa.t p) := by rw [Pa.t]; infer_instance
instance : IsWeq (Pa.s p) := isWeq_of_comp_left (Pa.r p) _ (by rw [Pa.r_s]; infer_instance)
instance : IsWeq (Pa.t p) := isWeq_of_comp_left (Pa.r p) _ (by rw [Pa.r_t]; infer_instance)

/-- A map into the pairs that is a given pair. -/
theorem Pa.comp_m {W : C} {H : W ⟶ Pa p} {x x' : W ⟶ Y} (h : x ≫ p = x' ≫ p) :
    H ≫ Pa.m p = Fp.lift x x' h ↔ H ≫ Pa.s p = x ∧ H ≫ Pa.t p = x' := by
  constructor
  · intro e
    rw [Pa.s, Pa.t, ← Category.assoc, ← Category.assoc, e, Fp.lift_fst, Fp.lift_snd]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact Fp.ext (by simp) (by simp)

/-- `x` and `x'` are homotopic over `Z`. -/
def Ho {W : C} (x x' : W ⟶ Y) : Prop := ∃ H : W ⟶ Pa p, H ≫ Pa.s p = x ∧ H ≫ Pa.t p = x'

end Paths

section Homotopy

variable {W Y Z : C} {p : Y ⟶ Z} [IsFib p]

theorem Ho.over {x x' : W ⟶ Y} : Ho p x x' → x ≫ p = x' ≫ p := by
  rintro ⟨H, rfl, rfl⟩; rw [Category.assoc, Category.assoc, Pa.s_p]

/-- **A path given over a weak equivalence gives a path.** -/
theorem exists_path_of_weq {A B : C} (w : A ⟶ B) [IsWeq w] {x x' : B ⟶ Y} (h : x ≫ p = x' ≫ p)
    (a : Ho p (w ≫ x) (w ≫ x')) : Ho p x x' := by
  obtain ⟨H, hs, ht⟩ := a
  obtain ⟨K, hK⟩ := exists_lift w (Pa.m p) (Fp.lift x x' h) H
    (((Pa.comp_m p (by rw [Category.assoc, h, Category.assoc])).2 ⟨hs, ht⟩).trans
      (Fp.ext (by simp) (by simp)))
  exact ⟨K, (Pa.comp_m p h).1 hK⟩

theorem Ho.rfl (x : W ⟶ Y) : Ho p x x := ⟨x ≫ Pa.r p, by simp, by simp⟩

theorem Ho.pre {V : C} (τ : V ⟶ W) {x x' : W ⟶ Y} : Ho p x x' → Ho p (τ ≫ x) (τ ≫ x') := by
  rintro ⟨H, rfl, rfl⟩; exact ⟨τ ≫ H, by simp, by simp⟩

theorem Ho.symm {x x' : W ⟶ Y} : Ho p x x' → Ho p x' x := by
  rintro ⟨H, rfl, rfl⟩
  exact (exists_path_of_weq (Pa.r p) (Pa.s_p p).symm (by simpa using Ho.rfl _)).pre H

theorem Ho.trans {x x' x'' : W ⟶ Y} : Ho p x x' → Ho p x' x'' → Ho p x x'' := by
  rintro ⟨H, rfl, rfl⟩ ⟨K, e, rfl⟩
  let w : Y ⟶ Fp (Pa.t p) (Pa.s p) := Fp.lift (Pa.r p) (Pa.r p) (by simp)
  have : IsWeq w := isWeq_of_section (g := Fp.fst _ _ ≫ Pa.s p) (by simp [w])
  have := exists_path_of_weq (p := p) w (x := Fp.fst (Pa.t p) (Pa.s p) ≫ Pa.s p)
    (x' := Fp.snd (Pa.t p) (Pa.s p) ≫ Pa.t p)
    (by rw [Category.assoc, Pa.s_p, ← Category.assoc, Fp.w, Category.assoc, Category.assoc,
      Pa.s_p]) (by simpa [w] using Ho.rfl _)
  simpa using this.pre (Fp.lift H K e.symm)

/-- A map of fibrations keeps homotopies. -/
theorem Ho.post {Y' Z' : C} {p' : Y' ⟶ Z'} [IsFib p'] (k : Y ⟶ Y') (k₀ : Z ⟶ Z')
    (h : k ≫ p' = p ≫ k₀) {x x' : W ⟶ Y} : Ho p x x' → Ho p' (x ≫ k) (x' ≫ k) := by
  rintro ⟨H, rfl, rfl⟩
  have := exists_path_of_weq (p := p') (Pa.r p) (x := Pa.s p ≫ k) (x' := Pa.t p ≫ k)
    (by rw [Category.assoc, Category.assoc, h, Pa.s_p_assoc]) (by simpa using Ho.rfl _)
  simpa using this.pre H

/-- Two maps into an acyclic fibration are homotopic. -/
theorem ho_of_acyclic [IsWeq p] {x x' : W ⟶ Y} (h : x ≫ p = x' ≫ p) : Ho p x x' := by
  have : IsWeq (Pa.m p) := by
    have : IsWeq (Fp.lift (𝟙 Y) (𝟙 Y) rfl : Y ⟶ Fp p p) := isWeq_of_section (Fp.lift_fst _ _ _)
    refine isWeq_of_comp_left (Pa.r p) _ ?_
    rw [Pa.r_m]; exact this
  obtain ⟨σ, hσ⟩ := PathCategory.exists_section (Pa.m p) IsFib.out IsWeq.out
  refine ⟨Fp.lift x x' h ≫ σ, (Pa.comp_m p h).1 ?_⟩
  rw [Category.assoc, hσ, Category.comp_id]

/-- **Lifting along a weak equivalence**: a partial lift extends to a lift, up to a homotopy. -/
theorem exists_extension {A B : C} (w : A ⟶ B) [IsWeq w] (b : B ⟶ Z) (a : A ⟶ Y)
    (h : a ≫ p = w ≫ b) : ∃ y : B ⟶ Y, y ≫ p = b ∧ Ho p (w ≫ y) a := by
  obtain ⟨Q, w', q, σ, hw, hq, e, hσ⟩ := exists_section' w (Fp.fst b p)
    (Fp.lift w a h.symm) (by simp)
  refine ⟨σ ≫ q ≫ Fp.snd b p, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, ← Fp.w, ← Category.assoc, ← Category.assoc,
      Category.assoc σ, hσ, Category.id_comp]
  · have k : Ho (q ≫ Fp.fst b p) (w ≫ σ) w' := ho_of_acyclic (by
      rw [Category.assoc, hσ, Category.comp_id, ← Category.assoc, e, Fp.lift_fst])
    have := k.post (p' := p) (q ≫ Fp.snd b p) b (by simp [Fp.w])
    rwa [← Category.assoc w', e, Fp.lift_snd, Category.assoc] at this

end Homotopy

end ComputationalPaths.PathCategories
