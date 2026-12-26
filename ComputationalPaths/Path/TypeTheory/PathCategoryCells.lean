/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.PathCategoryLifting

/-!
# Homotopies up to homotopy in a path category

For a fibration `p : Y ⟶ Z` and maps `x x' : W ⟶ Y`, a *cell* `Cell p x x'` is a homotopy from `x`
to `x'` over `Z`, up to homotopy over the end points.  In the notation of den Besten,
arXiv:2010.14313, the cells are the arrows of the groupoid `(C/Z)(W, Y)`.

A cell is a class of maps from `W` to the space of paths `Pa p`.  So restriction along a map `V ⟶ W`
is composition, and it is strictly functorial (`Cell.res`).  The operations take equations for the
end points as arguments, so that no cell has to be moved along an equation.

* `Cell.trans` (written `◇`), `Cell.refl` and `Cell.symm` make the cells a groupoid.
* `Cell.push` is the action of a map between fibrations.  It is a functor, and `Cell.naturality`
  says that a cell between two maps is natural.
* `Cell.ext_weq` and `Cell.exists_weq` are path induction for cells: a cell is determined by its
  restriction along a weak equivalence, and every cell after the weak equivalence is a restriction.
* `Cell.pull`: for a pullback of a fibration, the cells of the pullback are the cells of the
  fibration between points with the same image.
* `Cell.exists_lift_path`: transport of a point along a cell of the base.
-/

namespace ComputationalPaths.PathCategories

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [PathCategory C]

/-! ## Path induction -/

section Based

variable {Y Z W : C} {p : Y ⟶ Z} [IsFib p]

/-- The trivial path at `x`, as a point of the space of paths that start at `x`. -/
noncomputable def based (p : Y ⟶ Z) [IsFib p] (x : W ⟶ Y) : W ⟶ Fp x (Pa.s p) :=
  Fp.lift (𝟙 W) (x ≫ Pa.r p) (by simp)

@[reassoc (attr := simp)] theorem based_fst (x : W ⟶ Y) : based p x ≫ Fp.fst x (Pa.s p) = 𝟙 W :=
  Fp.lift_fst _ _ _

@[reassoc (attr := simp)] theorem based_snd (x : W ⟶ Y) :
    based p x ≫ Fp.snd x (Pa.s p) = x ≫ Pa.r p := Fp.lift_snd _ _ _

instance (x : W ⟶ Y) : IsWeq (based p x) := isWeq_of_section (based_fst x)

end Based

/-! ## Cells -/

section Cells

variable {Y Z : C} (p : Y ⟶ Z) [IsFib p]

/-- Two paths over `Z` with the same ends are homotopic over the ends. -/
theorem ho_equivalence (W : C) : Equivalence (Ho (W := W) (Pa.m p)) :=
  ⟨Ho.rfl, Ho.symm, Ho.trans⟩

/-- The homotopies between `x` and `x'`, before we identify them. -/
def PreCell {W : C} (x x' : W ⟶ Y) : Type v :=
  { H : W ⟶ Pa p // H ≫ Pa.s p = x ∧ H ≫ Pa.t p = x' }

/-- Homotopy over the end points. -/
instance preCellSetoid {W : C} (x x' : W ⟶ Y) : Setoid (PreCell p x x') :=
  ⟨fun H K => Ho (Pa.m p) H.1 K.1, fun _ => Ho.rfl _, Ho.symm, Ho.trans⟩

/-- The homotopies over `Z` between `x` and `x'`, up to homotopy over the end points. -/
def Cell {W : C} (x x' : W ⟶ Y) : Type v := Quotient (preCellSetoid p x x')

end Cells

namespace Cell

variable {V W Y Z : C} {p : Y ⟶ Z} [IsFib p]

/-- The class of a homotopy. -/
noncomputable def mk (H : W ⟶ Pa p) {x x' : W ⟶ Y} (h : H ≫ Pa.s p = x) (h' : H ≫ Pa.t p = x') :
    Cell p x x' := Quotient.mk _ ⟨H, h, h'⟩

theorem mk_surjective {x x' : W ⟶ Y} (c : Cell p x x') : ∃ H h h', c = mk H h h' := by
  obtain ⟨⟨H, h, h'⟩, rfl⟩ := Quotient.exists_rep c; exact ⟨H, h, h', rfl⟩

theorem mk_eq {x x' : W ⟶ Y} {H K : W ⟶ Pa p} {h h' k k'} :
    (mk H h h' : Cell p x x') = mk K k k' ↔ Ho (Pa.m p) H K :=
  ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩

theorem mk_congr {x x' : W ⟶ Y} {H K : W ⟶ Pa p} (e : H = K) (h : H ≫ Pa.s p = x)
    (h' : H ≫ Pa.t p = x') : mk H h h' = mk K (e ▸ h) (e ▸ h') := by subst e; rfl

theorem ho {x x' : W ⟶ Y} (c : Cell p x x') : Ho p x x' := by
  obtain ⟨H, h, h', -⟩ := c.mk_surjective; exact ⟨H, h, h'⟩

theorem over {x x' : W ⟶ Y} (c : Cell p x x') : x ≫ p = x' ≫ p := c.ho.over

theorem _root_.ComputationalPaths.PathCategories.Ho.cell {x x' : W ⟶ Y} (h : Ho p x x') :
    Nonempty (Cell p x x') := by
  obtain ⟨H, h, h'⟩ := h; exact ⟨mk H h h'⟩

/-- The trivial cell. -/
noncomputable def refl (p : Y ⟶ Z) [IsFib p] (x : W ⟶ Y) : Cell p x x :=
  mk (x ≫ Pa.r p) (by simp) (by simp)

/-! ### Restriction -/

/-- The restriction of a cell along a map. -/
noncomputable def res (σ : V ⟶ W) {x x' : W ⟶ Y} (c : Cell p x x') {y y' : V ⟶ Y} (h : σ ≫ x = y)
    (h' : σ ≫ x' = y') : Cell p y y' :=
  Quotient.map (sa := preCellSetoid p x x') (sb := preCellSetoid p y y')
    (fun H => ⟨σ ≫ H.1, by simp [H.2, h], by simp [H.2, h']⟩) (fun _ _ k => Ho.pre σ k) c

theorem res_mk (σ : V ⟶ W) {x x' : W ⟶ Y} (H : W ⟶ Pa p) (h : H ≫ Pa.s p = x)
    (h' : H ≫ Pa.t p = x') {y y' : V ⟶ Y} (k : σ ≫ x = y) (k' : σ ≫ x' = y') :
    (mk H h h').res σ k k' = mk (σ ≫ H) (by simp [h, k]) (by simp [h', k']) := rfl

theorem res_refl (σ : V ⟶ W) {x : W ⟶ Y} {y : V ⟶ Y} (h h' : σ ≫ x = y) :
    (refl p x).res σ h h' = refl p y := by
  subst h; simp only [refl, res_mk, Category.assoc]

theorem res_res {U : C} (τ : U ⟶ V) (σ : V ⟶ W) {x x' : W ⟶ Y} (c : Cell p x x') {y y' : V ⟶ Y}
    (h : σ ≫ x = y) (h' : σ ≫ x' = y') {z z' : U ⟶ Y} (k : τ ≫ y = z) (k' : τ ≫ y' = z') :
    (c.res σ h h').res τ k k' =
      c.res (τ ≫ σ) (by rw [Category.assoc, h, k]) (by rw [Category.assoc, h', k']) := by
  obtain ⟨H, rfl, rfl, rfl⟩ := c.mk_surjective
  simp only [res_mk, Category.assoc]

theorem res_congr {σ σ' : V ⟶ W} (e : σ = σ') {x x' : W ⟶ Y} (c : Cell p x x') {y y' : V ⟶ Y}
    (h : σ ≫ x = y) (h' : σ ≫ x' = y') : c.res σ h h' = c.res σ' (e ▸ h) (e ▸ h') := by
  subst e; rfl

@[simp] theorem res_id {x x' : W ⟶ Y} (c : Cell p x x') (h h') : c.res (𝟙 W) h h' = c := by
  obtain ⟨H, rfl, rfl, rfl⟩ := c.mk_surjective
  simp only [res_mk, Category.id_comp]

/-- The path from the start to the end of a path. -/
noncomputable def gen (p : Y ⟶ Z) [IsFib p] : Cell p (Pa.s p) (Pa.t p) :=
  mk (𝟙 _) (by simp) (by simp)

theorem mk_eq_res {x x' : W ⟶ Y} (H : W ⟶ Pa p) (h : H ≫ Pa.s p = x) (h' : H ≫ Pa.t p = x') :
    mk H h h' = (gen p).res H h h' := by
  simp only [gen, res_mk, Category.comp_id]

theorem exists_res {x x' : W ⟶ Y} (c : Cell p x x') : ∃ H h h', c = (gen p).res H h h' := by
  obtain ⟨H, h, h', rfl⟩ := c.mk_surjective; exact ⟨H, h, h', mk_eq_res H h h'⟩

/-- The generic path, restricted to the trivial paths, is trivial. -/
theorem gen_r (x : W ⟶ Y) {y : W ⟶ Y} (h : (x ≫ Pa.r p) ≫ Pa.s p = y)
    (h' : (x ≫ Pa.r p) ≫ Pa.t p = y) : (gen p).res (x ≫ Pa.r p) h h' = refl p y := by
  obtain rfl : x = y := by simpa using h
  simp only [gen, refl, res_mk, Category.comp_id]

/-- **Cells that agree along a weak equivalence are equal.** -/
theorem ext_weq (w : V ⟶ W) [IsWeq w] {x x' : W ⟶ Y} {c d : Cell p x x'}
    (h : c.res w rfl rfl = d.res w rfl rfl) : c = d := by
  obtain ⟨H, rfl, rfl, rfl⟩ := c.mk_surjective
  obtain ⟨K, k, k', rfl⟩ := d.mk_surjective
  simp only [res_mk] at h
  refine mk_eq.2 (exists_path_of_weq w ?_ (mk_eq.1 h))
  exact Fp.ext (by simpa using k.symm) (by simpa using k'.symm)

theorem ext_weq' (w : V ⟶ W) [IsWeq w] {x x' : W ⟶ Y} {c d : Cell p x x'} {y y' : V ⟶ Y}
    (h : w ≫ x = y) (h' : w ≫ x' = y') (e : c.res w h h' = d.res w h h') : c = d := by
  subst h h'; exact ext_weq w e

/-- **A cell given along a weak equivalence comes from a cell.** -/
theorem exists_weq (w : V ⟶ W) [IsWeq w] {x x' : W ⟶ Y} (e : x ≫ p = x' ≫ p) {y y' : V ⟶ Y}
    (h : w ≫ x = y) (h' : w ≫ x' = y') (c : Cell p y y') : ∃ d : Cell p x x', d.res w h h' = c := by
  subst h; subst h'
  obtain ⟨H, h, h', rfl⟩ := c.mk_surjective
  obtain ⟨K, hK, k⟩ := exists_extension (p := Pa.m p) w (Fp.lift x x' e) H
    (((Pa.comp_m p (by rw [Category.assoc, e, Category.assoc])).2 ⟨h, h'⟩).trans
      (Fp.ext (by simp) (by simp)))
  exact ⟨mk K ((Pa.comp_m p e).1 hK).1 ((Pa.comp_m p e).1 hK).2, by
    simp only [res_mk]; exact mk_eq.2 k⟩

/-! ### Composition -/

/-- The composite of two paths. -/
theorem exists_mul (p : Y ⟶ Z) [IsFib p] : ∃ μ : Fp (Pa.t p) (Pa.s p) ⟶ Pa p,
    (μ ≫ Pa.s p = Fp.fst _ _ ≫ Pa.s p ∧ μ ≫ Pa.t p = Fp.snd _ _ ≫ Pa.t p) ∧
      Ho (Pa.m p) (based p (Pa.t p) ≫ μ) (𝟙 _) := by
  have e : (Fp.fst (Pa.t p) (Pa.s p) ≫ Pa.s p) ≫ p = (Fp.snd (Pa.t p) (Pa.s p) ≫ Pa.t p) ≫ p := by
    rw [Category.assoc, Pa.s_p, ← Category.assoc, Fp.w, Category.assoc, Category.assoc, Pa.s_p]
  obtain ⟨μ, h, k⟩ := exists_extension (p := Pa.m p) (based p (Pa.t p)) (Fp.lift _ _ e) (𝟙 _)
    (Fp.ext (by simp) (by simp))
  exact ⟨μ, (Pa.comp_m p e).1 h, k⟩

/-- The chosen composite of two paths. -/
noncomputable def mul (p : Y ⟶ Z) [IsFib p] : Fp (Pa.t p) (Pa.s p) ⟶ Pa p := (exists_mul p).choose

@[reassoc (attr := simp)] theorem mul_s : mul p ≫ Pa.s p = Fp.fst _ _ ≫ Pa.s p :=
  (exists_mul p).choose_spec.1.1

@[reassoc (attr := simp)] theorem mul_t : mul p ≫ Pa.t p = Fp.snd _ _ ≫ Pa.t p :=
  (exists_mul p).choose_spec.1.2

theorem based_mul : Ho (Pa.m p) (based p (Pa.t p) ≫ mul p) (𝟙 _) := (exists_mul p).choose_spec.2

/-- Paths with the same ends are over the same point of the pairs of ends. -/
theorem m_eq {H K : W ⟶ Pa p} (h : H ≫ Pa.s p = K ≫ Pa.s p) (h' : H ≫ Pa.t p = K ≫ Pa.t p) :
    H ≫ Pa.m p = K ≫ Pa.m p := Fp.ext (by simpa using h) (by simpa using h')

theorem mul_congr_left {H H' K : W ⟶ Pa p} (h : Ho (Pa.m p) H H') (e : H ≫ Pa.t p = K ≫ Pa.s p)
    (e' : H' ≫ Pa.t p = K ≫ Pa.s p) :
    Ho (Pa.m p) (Fp.lift H K e ≫ mul p) (Fp.lift H' K e' ≫ mul p) := by
  obtain ⟨G, rfl, rfl⟩ := h
  have q := congrArg (· ≫ Fp.snd p p) (Pa.s_p (Pa.m p))
  have q' := congrArg (· ≫ Fp.fst p p) (Pa.s_p (Pa.m p))
  simp only [Category.assoc, Pa.m_fst, Pa.m_snd] at q q'
  let Θ := Fp (Fp.fst (Pa.t p) (Pa.s p)) (Pa.s (Pa.m p))
  let one : Θ ⟶ Pa p := Fp.lift (Fp.snd _ _ ≫ Pa.s (Pa.m p)) (Fp.fst _ _ ≫ Fp.snd _ _)
    (by rw [← Fp.w, Category.assoc, Category.assoc, Fp.w]) ≫ mul p
  let two : Θ ⟶ Pa p := Fp.lift (Fp.snd _ _ ≫ Pa.t (Pa.m p)) (Fp.fst _ _ ≫ Fp.snd _ _)
    (by rw [Category.assoc, ← q, ← Category.assoc, ← Fp.w, Category.assoc, Category.assoc, Fp.w])
      ≫ mul p
  have := exists_path_of_weq (p := Pa.m p) (based (Pa.m p) (Fp.fst (Pa.t p) (Pa.s p)))
    (x := one) (x' := two) (m_eq (by simp [one, two, q']) (by simp [one, two]))
    (by
      have : based (Pa.m p) (Fp.fst (Pa.t p) (Pa.s p)) ≫ one =
          based (Pa.m p) (Fp.fst (Pa.t p) (Pa.s p)) ≫ two := by
        simp only [one, two, ← Category.assoc]
        exact congrArg (· ≫ mul p) (Fp.ext (by simp) (by simp))
      rw [this]; exact Ho.rfl _)
  have := this.pre (Fp.lift (Fp.lift (G ≫ Pa.s (Pa.m p)) K e) G (by simp))
  convert this using 1
  · simp only [one, ← Category.assoc]
    exact congrArg (· ≫ mul p) (Fp.ext (by simp) (by simp))
  · simp only [two, ← Category.assoc]
    exact congrArg (· ≫ mul p) (Fp.ext (by simp) (by simp))

theorem mul_congr_right {H K K' : W ⟶ Pa p} (h : Ho (Pa.m p) K K') (e : H ≫ Pa.t p = K ≫ Pa.s p)
    (e' : H ≫ Pa.t p = K' ≫ Pa.s p) :
    Ho (Pa.m p) (Fp.lift H K e ≫ mul p) (Fp.lift H K' e' ≫ mul p) := by
  obtain ⟨G, rfl, rfl⟩ := h
  have q := congrArg (· ≫ Fp.snd p p) (Pa.s_p (Pa.m p))
  have q' := congrArg (· ≫ Fp.fst p p) (Pa.s_p (Pa.m p))
  simp only [Category.assoc, Pa.m_fst, Pa.m_snd] at q q'
  let Θ := Fp (Fp.snd (Pa.t p) (Pa.s p)) (Pa.s (Pa.m p))
  let one : Θ ⟶ Pa p := Fp.lift (Fp.fst _ _ ≫ Fp.fst _ _) (Fp.snd _ _ ≫ Pa.s (Pa.m p))
    (by rw [← Fp.w, Category.assoc, Category.assoc, Fp.w]) ≫ mul p
  let two : Θ ⟶ Pa p := Fp.lift (Fp.fst _ _ ≫ Fp.fst _ _) (Fp.snd _ _ ≫ Pa.t (Pa.m p))
    (by
      rw [Category.assoc (Fp.snd _ _), ← q', ← Category.assoc (Fp.snd _ _), ← Fp.w,
        Category.assoc, Category.assoc, Fp.w]) ≫ mul p
  have := exists_path_of_weq (p := Pa.m p) (based (Pa.m p) (Fp.snd (Pa.t p) (Pa.s p)))
    (x := one) (x' := two) (m_eq (by simp [one, two]) (by simp [one, two, q]))
    (by
      have : based (Pa.m p) (Fp.snd (Pa.t p) (Pa.s p)) ≫ one =
          based (Pa.m p) (Fp.snd (Pa.t p) (Pa.s p)) ≫ two := by
        simp only [one, two, ← Category.assoc]
        exact congrArg (· ≫ mul p) (Fp.ext (by simp) (by simp))
      rw [this]; exact Ho.rfl _)
  have := this.pre (Fp.lift (Fp.lift H (G ≫ Pa.s (Pa.m p)) e) G (by simp))
  convert this using 1
  · simp only [one, ← Category.assoc]
    exact congrArg (· ≫ mul p) (Fp.ext (by simp) (by simp))
  · simp only [two, ← Category.assoc]
    exact congrArg (· ≫ mul p) (Fp.ext (by simp) (by simp))

/-- The composite of two cells. -/
noncomputable def trans {x x' x'' : W ⟶ Y} (c : Cell p x x') (d : Cell p x' x'') : Cell p x x'' :=
  Quotient.map₂ (sa := preCellSetoid p x x') (sb := preCellSetoid p x' x'')
    (sc := preCellSetoid p x x'')
    (fun H K => ⟨Fp.lift H.1 K.1 (H.2.2.trans K.2.1.symm) ≫ mul p, by simp [H.2], by simp [K.2]⟩)
    (fun _ H' h K _ k => (mul_congr_left h _ (H'.2.2.trans K.2.1.symm)).trans
      (mul_congr_right k _ _)) c d

@[inherit_doc] infixr:80 " ◇ " => Cell.trans

theorem mk_trans_mk {x x' x'' : W ⟶ Y} {H K : W ⟶ Pa p} (h : H ≫ Pa.s p = x)
    (h' : H ≫ Pa.t p = x') (k : K ≫ Pa.s p = x') (k' : K ≫ Pa.t p = x'') :
    mk H h h' ◇ mk K k k' = mk (Fp.lift H K (h'.trans k.symm) ≫ mul p) (by simp [h])
      (by simp [k']) := rfl

theorem res_trans (σ : V ⟶ W) {x x' x'' : W ⟶ Y} (c : Cell p x x') (d : Cell p x' x'')
    {y y' y'' : V ⟶ Y} (h : σ ≫ x = y) (h' : σ ≫ x' = y') (h'' : σ ≫ x'' = y'') :
    (c ◇ d).res σ h h'' = c.res σ h h' ◇ d.res σ h' h'' := by
  obtain ⟨H, rfl, rfl, rfl⟩ := c.mk_surjective
  obtain ⟨K, k, rfl, rfl⟩ := d.mk_surjective
  subst h h' h''
  have : Fp.lift (σ ≫ H) (σ ≫ K) (by simp [k]) ≫ mul p = σ ≫ Fp.lift H K k.symm ≫ mul p := by
    have := congrArg (· ≫ mul p) (Fp.ext (a := Pa.t p) (p := Pa.s p)
      (f := Fp.lift (σ ≫ H) (σ ≫ K) (by simp [k]))
      (g := σ ≫ Fp.lift H K k.symm) (by simp) (by simp))
    simpa only [Category.assoc] using this
  simp only [res_mk, mk_trans_mk, this]

@[simp] theorem trans_refl {x x' : W ⟶ Y} (c : Cell p x x') : c ◇ refl p x' = c := by
  obtain ⟨H, rfl, rfl, rfl⟩ := c.mk_surjective
  have := (based_mul (p := p)).pre H
  rw [Category.comp_id, ← Category.assoc] at this
  have e : H ≫ based p (Pa.t p) = Fp.lift H ((H ≫ Pa.t p) ≫ Pa.r p) (by simp) :=
    Fp.ext (by simp) (by simp)
  rw [e] at this
  simp only [refl, mk_trans_mk]
  exact mk_eq.2 this

@[simp] theorem refl_trans {x x' : W ⟶ Y} (c : Cell p x x') : refl p x ◇ c = c := by
  obtain ⟨H, rfl, rfl, rfl⟩ := c.exists_res
  have : refl p (Pa.s p) ◇ gen p = gen p := by
    refine ext_weq' (Pa.r p) (Pa.r_s p) (Pa.r_t p) ?_
    have := gen_r (p := p) (𝟙 Y) (y := 𝟙 Y) (by simp) (by simp)
    simp only [Category.id_comp] at this
    rw [res_trans _ _ _ _ (Pa.r_s p), res_refl, this, trans_refl]
  rw [← res_refl H rfl rfl, ← res_trans, this]

theorem trans_assoc {x x' x'' x''' : W ⟶ Y} (c : Cell p x x') (d : Cell p x' x'')
    (e : Cell p x'' x''') : (c ◇ d) ◇ e = c ◇ d ◇ e := by
  obtain ⟨K, k, rfl, rfl⟩ := e.exists_res
  let σ : W ⟶ Fp x'' (Pa.s p) := Fp.lift (𝟙 W) K (by simp [k])
  let π := Fp.fst x'' (Pa.s p)
  let g : Cell p (π ≫ x'') (Fp.snd x'' (Pa.s p) ≫ Pa.t p) :=
    (gen p).res (Fp.snd x'' (Pa.s p)) (Fp.w _ _).symm rfl
  have h : based p x'' ≫ π ≫ x = x := by simp [π]
  have h' : based p x'' ≫ π ≫ x' = x' := by simp [π]
  have h'' : based p x'' ≫ π ≫ x'' = x'' := by simp [π]
  have h''' : based p x'' ≫ Fp.snd x'' (Pa.s p) ≫ Pa.t p = x'' := by simp
  have key : (c.res π rfl rfl ◇ d.res π rfl rfl) ◇ g = c.res π rfl rfl ◇ d.res π rfl rfl ◇ g := by
    refine ext_weq' (based p x'') h h''' ?_
    have e : g.res (based p x'') h'' h''' = refl p _ := by
      rw [res_res, ← gen_r x'' (by simp) (by simp)]
      congr 1; simp
    rw [res_trans _ _ _ _ h'', res_trans _ _ _ _ h', res_trans _ _ _ _ h', res_trans _ _ _ _ h'',
      e, trans_refl, trans_refl]
  have h : σ ≫ π ≫ x = x := by simp [π, σ]
  have h' : σ ≫ π ≫ x' = x' := by simp [π, σ]
  have h'' : σ ≫ π ≫ x'' = x'' := by simp [π, σ]
  have h''' : σ ≫ Fp.snd x'' (Pa.s p) ≫ Pa.t p = K ≫ Pa.t p := by simp [σ]
  have := congrArg (fun c => c.res σ h h''') key
  rw [res_trans _ _ _ _ h'', res_trans _ _ _ _ h', res_trans _ _ _ _ h', res_trans _ _ _ _ h'',
    res_res, res_res, res_res] at this
  simpa [σ, π] using this

/-! ### Inverses -/

theorem gen_r' : (gen p).res (Pa.r p) (Pa.r_s p) (Pa.r_t p) = refl p (𝟙 Y) := by
  simp only [gen, refl, res_mk, Category.comp_id, Category.id_comp]

/-- The inverse of a path. -/
theorem exists_inv (p : Y ⟶ Z) [IsFib p] : ∃ ν : Pa p ⟶ Pa p,
    (ν ≫ Pa.s p = Pa.t p ∧ ν ≫ Pa.t p = Pa.s p) ∧ Ho (Pa.m p) (Pa.r p ≫ ν) (Pa.r p) := by
  obtain ⟨ν, h, k⟩ := exists_extension (p := Pa.m p) (Pa.r p) (Fp.lift _ _ (Pa.s_p p).symm) (Pa.r p)
    (Fp.ext (by simp [Pa.r_m]) (by simp [Pa.r_m]))
  exact ⟨ν, (Pa.comp_m p _).1 h, k⟩

/-- The chosen inverse of a path. -/
noncomputable def inv (p : Y ⟶ Z) [IsFib p] : Pa p ⟶ Pa p := (exists_inv p).choose

@[reassoc (attr := simp)] theorem inv_s : inv p ≫ Pa.s p = Pa.t p :=
  (exists_inv p).choose_spec.1.1

@[reassoc (attr := simp)] theorem inv_t : inv p ≫ Pa.t p = Pa.s p :=
  (exists_inv p).choose_spec.1.2

theorem r_inv : Ho (Pa.m p) (Pa.r p ≫ inv p) (Pa.r p) := (exists_inv p).choose_spec.2

/-- The inverse of a cell. -/
noncomputable def symm {x x' : W ⟶ Y} (c : Cell p x x') : Cell p x' x :=
  Quotient.map (sa := preCellSetoid p x x') (sb := preCellSetoid p x' x)
    (fun H => ⟨H.1 ≫ inv p, by simp [H.2], by simp [H.2]⟩)
    (fun _ _ h => Ho.post (inv p) (Fp.lift (Fp.snd p p) (Fp.fst p p) (Fp.w p p).symm)
      (Fp.ext (by simp) (by simp)) h) c

theorem symm_mk {x x' : W ⟶ Y} (H : W ⟶ Pa p) (h : H ≫ Pa.s p = x) (h' : H ≫ Pa.t p = x') :
    (mk H h h').symm = mk (H ≫ inv p) (by simp [h']) (by simp [h]) := rfl

theorem res_symm (σ : V ⟶ W) {x x' : W ⟶ Y} (c : Cell p x x') {y y' : V ⟶ Y} (h : σ ≫ x = y)
    (h' : σ ≫ x' = y') : c.symm.res σ h' h = (c.res σ h h').symm := by
  obtain ⟨H, rfl, rfl, rfl⟩ := c.mk_surjective
  simp only [symm_mk, res_mk, Category.assoc]

@[simp] theorem symm_refl (x : W ⟶ Y) : (refl p x).symm = refl p x := by
  simp only [refl, symm_mk, Category.assoc]
  exact mk_eq.2 (r_inv.pre x)

@[simp] theorem trans_symm {x x' : W ⟶ Y} (c : Cell p x x') : c ◇ c.symm = refl p x := by
  obtain ⟨H, rfl, rfl, rfl⟩ := c.exists_res
  have : gen p ◇ (gen p).symm = refl p _ := by
    refine ext_weq' (Pa.r p) (Pa.r_s p) (Pa.r_s p) ?_
    rw [res_trans _ _ _ _ (Pa.r_t p), res_symm, gen_r', res_refl, symm_refl, trans_refl]
  rw [← res_symm, ← res_trans, this, res_refl]

@[simp] theorem symm_trans {x x' : W ⟶ Y} (c : Cell p x x') : c.symm ◇ c = refl p x' := by
  obtain ⟨H, rfl, rfl, rfl⟩ := c.exists_res
  have : (gen p).symm ◇ gen p = refl p _ := by
    refine ext_weq' (Pa.r p) (Pa.r_t p) (Pa.r_t p) ?_
    rw [res_trans _ _ _ _ (Pa.r_s p), res_symm, gen_r', res_refl, symm_refl, trans_refl]
  rw [← res_symm, ← res_trans, this, res_refl]

@[simp] theorem trans_symm_cancel {x x' x'' : W ⟶ Y} (c : Cell p x x') (d : Cell p x x'') :
    c ◇ c.symm ◇ d = d := by rw [← trans_assoc, trans_symm, refl_trans]

@[simp] theorem symm_trans_cancel {x x' x'' : W ⟶ Y} (c : Cell p x x') (d : Cell p x' x'') :
    c.symm ◇ c ◇ d = d := by rw [← trans_assoc, symm_trans, refl_trans]

theorem trans_left_cancel {x x' x'' : W ⟶ Y} (c : Cell p x x') {d d' : Cell p x' x''}
    (h : c ◇ d = c ◇ d') : d = d' := by
  rw [← symm_trans_cancel c d, h, symm_trans_cancel]

theorem eq_symm_of_trans {x x' : W ⟶ Y} {c : Cell p x x'} {d : Cell p x' x}
    (h : c ◇ d = refl p x) : d = c.symm := by
  apply trans_left_cancel c; rw [h, trans_symm]

@[simp] theorem symm_symm {x x' : W ⟶ Y} (c : Cell p x x') : c.symm.symm = c :=
  (eq_symm_of_trans (symm_trans c)).symm

@[simp] theorem symm_trans_rev {x x' x'' : W ⟶ Y} (c : Cell p x x') (d : Cell p x' x'') :
    (c ◇ d).symm = d.symm ◇ c.symm := by
  refine (eq_symm_of_trans ?_).symm
  rw [trans_assoc, trans_symm_cancel, trans_symm]

/-! ### The action of maps -/

/-- `k` is over some map of the bases. -/
def _root_.ComputationalPaths.PathCategories.IsOver {Y Z Y' Z' : C} (p : Y ⟶ Z) (q : Y' ⟶ Z')
    (k : Y ⟶ Y') : Prop := ∃ k₀, k ≫ q = p ≫ k₀

section Push

variable {Y' Z' : C} {q : Y' ⟶ Z'} [IsFib q] {k : Y ⟶ Y'}

/-- The action of a map on paths. -/
theorem exists_ap (hk : IsOver p q k) : ∃ κ : Pa p ⟶ Pa q,
    (κ ≫ Pa.s q = Pa.s p ≫ k ∧ κ ≫ Pa.t q = Pa.t p ≫ k) ∧
      Ho (Pa.m q) (Pa.r p ≫ κ) (k ≫ Pa.r q) := by
  obtain ⟨k₀, hk⟩ := hk
  have e : (Pa.s p ≫ k) ≫ q = (Pa.t p ≫ k) ≫ q := by
    rw [Category.assoc, Category.assoc, hk, Pa.s_p_assoc]
  obtain ⟨κ, h, h'⟩ := exists_extension (p := Pa.m q) (Pa.r p) (Fp.lift _ _ e) (k ≫ Pa.r q)
    (Fp.ext (by simp [Pa.r_m]) (by simp [Pa.r_m]))
  exact ⟨κ, (Pa.comp_m q e).1 h, h'⟩

/-- The chosen action of a map on paths. -/
noncomputable def ap (hk : IsOver p q k) : Pa p ⟶ Pa q := (exists_ap hk).choose

@[reassoc (attr := simp)] theorem ap_s (hk : IsOver p q k) : ap hk ≫ Pa.s q = Pa.s p ≫ k :=
  (exists_ap hk).choose_spec.1.1

@[reassoc (attr := simp)] theorem ap_t (hk : IsOver p q k) : ap hk ≫ Pa.t q = Pa.t p ≫ k :=
  (exists_ap hk).choose_spec.1.2

theorem r_ap (hk : IsOver p q k) : Ho (Pa.m q) (Pa.r p ≫ ap hk) (k ≫ Pa.r q) :=
  (exists_ap hk).choose_spec.2

/-- The action of a map on cells. -/
noncomputable def push (hk : IsOver p q k) {x x' : W ⟶ Y} (c : Cell p x x') {y y' : W ⟶ Y'}
    (h : x ≫ k = y) (h' : x' ≫ k = y') : Cell q y y' :=
  Quotient.map (sa := preCellSetoid p x x') (sb := preCellSetoid q y y')
    (fun H => ⟨H.1 ≫ ap hk, by simp [← h, ← H.2.1], by simp [← h', ← H.2.2]⟩)
    (fun _ _ e => by
      obtain ⟨k₀, hk'⟩ := id hk
      exact Ho.post (ap hk) (Fp.lift (Fp.fst p p ≫ k) (Fp.snd p p ≫ k)
        (by rw [Category.assoc, Category.assoc, hk', Fp.w_assoc]))
        (Fp.ext (by simp) (by simp)) e) c

theorem push_mk (hk : IsOver p q k) {x x' : W ⟶ Y} (H : W ⟶ Pa p) (h : H ≫ Pa.s p = x)
    (h' : H ≫ Pa.t p = x') {y y' : W ⟶ Y'} (e : x ≫ k = y) (e' : x' ≫ k = y') :
    (mk H h h').push hk e e' = mk (H ≫ ap hk) (by simp [← e, ← h]) (by simp [← e', ← h']) := rfl

theorem res_push (hk : IsOver p q k) (σ : V ⟶ W) {x x' : W ⟶ Y} (c : Cell p x x') {y y' : W ⟶ Y'}
    {h : x ≫ k = y} {h' : x' ≫ k = y'} {z z' : V ⟶ Y'} {e : σ ≫ y = z} {e' : σ ≫ y' = z'}
    {w w' : V ⟶ Y} (l : σ ≫ x = w) (l' : σ ≫ x' = w') :
    (c.push hk h h').res σ e e' = (c.res σ l l').push hk
      (by rw [← l, Category.assoc, h, e]) (by rw [← l', Category.assoc, h', e']) := by
  subst l l'
  obtain ⟨H, rfl, rfl, rfl⟩ := c.mk_surjective
  simp only [push_mk, res_mk, Category.assoc]

theorem push_gen (hk : IsOver p q k) (H : W ⟶ Pa p) {x x' : W ⟶ Y} (h : H ≫ Pa.s p = x)
    (h' : H ≫ Pa.t p = x') {y y' : W ⟶ Y'} (e : x ≫ k = y) (e' : x' ≫ k = y') :
    ((gen p).res H h h').push hk e e' = ((gen p).push hk rfl rfl).res H
      (by rw [← Category.assoc, h, e]) (by rw [← Category.assoc, h', e']) := by
  rw [res_push hk H (gen p) h h']

@[simp] theorem push_refl (hk : IsOver p q k) (x : W ⟶ Y) {y : W ⟶ Y'} (h h' : x ≫ k = y) :
    (refl p x).push hk h h' = refl q y := by
  subst h; simp only [refl, push_mk, Category.assoc]; exact mk_eq.2 ((r_ap hk).pre x)

theorem push_congr {k' : Y ⟶ Y'} (e : k = k') (hk : IsOver p q k) {x x' : W ⟶ Y} (c : Cell p x x')
    {y y' : W ⟶ Y'} (h : x ≫ k = y) (h' : x' ≫ k = y') :
    c.push hk h h' = c.push (e ▸ hk) (e ▸ h) (e ▸ h') := by subst e; rfl

theorem push_trans (hk : IsOver p q k) {x x' x'' : W ⟶ Y} (c : Cell p x x') (d : Cell p x' x'')
    {y y' y'' : W ⟶ Y'} (h : x ≫ k = y) (h' : x' ≫ k = y') (h'' : x'' ≫ k = y'') :
    (c ◇ d).push hk h h'' = c.push hk h h' ◇ d.push hk h' h'' := by
  subst h h' h''
  obtain ⟨H, rfl, rfl, rfl⟩ := c.exists_res
  obtain ⟨K, e, rfl, rfl⟩ := d.exists_res
  let g : Cell p (Fp.fst (Pa.t p) (Pa.s p) ≫ Pa.s p) (Fp.fst (Pa.t p) (Pa.s p) ≫ Pa.t p) :=
    (gen p).res (Fp.fst (Pa.t p) (Pa.s p)) rfl rfl
  let g' : Cell p (Fp.fst (Pa.t p) (Pa.s p) ≫ Pa.t p) (Fp.snd (Pa.t p) (Pa.s p) ≫ Pa.t p) :=
    (gen p).res (Fp.snd (Pa.t p) (Pa.s p)) (Fp.w _ _).symm rfl
  have h₁ : based p (Pa.t p) ≫ Fp.fst (Pa.t p) (Pa.s p) ≫ Pa.s p = Pa.s p := by simp
  have h₂ : based p (Pa.t p) ≫ Fp.fst (Pa.t p) (Pa.s p) ≫ Pa.t p = Pa.t p := by simp
  have h₃ : based p (Pa.t p) ≫ Fp.snd (Pa.t p) (Pa.s p) ≫ Pa.t p = Pa.t p := by simp
  have e₂ : g'.res (based p (Pa.t p)) h₂ h₃ = refl p _ := by
    rw [res_res, ← gen_r (Pa.t p) (by simp) (by simp)]; congr 1; simp
  have key : (g ◇ g').push hk rfl rfl = g.push hk rfl rfl ◇ g'.push hk rfl rfl := by
    refine ext_weq' (based p (Pa.t p)) (y := Pa.s p ≫ k) (y' := Pa.t p ≫ k) (by simp) (by simp) ?_
    rw [res_trans _ _ _ _ (y' := Pa.t p ≫ k) (by simp),
      res_push hk _ (g ◇ g') h₁ h₃, res_push hk _ g h₁ h₂, res_push hk _ g' h₂ h₃,
      res_trans _ _ _ _ h₂, e₂, trans_refl, push_refl, trans_refl]
  let σ : W ⟶ Fp (Pa.t p) (Pa.s p) := Fp.lift H K e.symm
  have := congrArg (fun c => c.res σ (y := (H ≫ Pa.s p) ≫ k) (y' := (K ≫ Pa.t p) ≫ k)
    (by simp [σ]) (by simp [σ])) key
  rw [res_trans _ _ _ _ (y' := (H ≫ Pa.t p) ≫ k) (by simp [σ])] at this
  have l₁ : σ ≫ Fp.fst (Pa.t p) (Pa.s p) ≫ Pa.s p = H ≫ Pa.s p := by simp [σ]
  have l₂ : σ ≫ Fp.fst (Pa.t p) (Pa.s p) ≫ Pa.t p = H ≫ Pa.t p := by simp [σ]
  have l₃ : σ ≫ Fp.snd (Pa.t p) (Pa.s p) ≫ Pa.t p = K ≫ Pa.t p := by simp [σ]
  rw [res_push hk σ (g ◇ g') l₁ l₃, res_push hk σ g l₁ l₂, res_push hk σ g' l₂ l₃,
    res_trans _ _ _ _ l₂, res_res, res_res] at this
  simpa [σ] using this

theorem push_symm (hk : IsOver p q k) {x x' : W ⟶ Y} (c : Cell p x x') {y y' : W ⟶ Y'}
    (h : x ≫ k = y) (h' : x' ≫ k = y') : c.symm.push hk h' h = (c.push hk h h').symm := by
  refine eq_symm_of_trans ?_
  rw [← push_trans, trans_symm, push_refl]

/-- **Naturality**: a cell between two maps commutes with their actions on a cell. -/
theorem naturality {k' : Y ⟶ Y'} (hk : IsOver p q k) (hk' : IsOver p q k') (e : Cell q k k')
    {x x' : W ⟶ Y} (c : Cell p x x') {y y' z z' : W ⟶ Y'} (h : x ≫ k = y) (h' : x' ≫ k = y')
    (l : x ≫ k' = z) (l' : x' ≫ k' = z') :
    c.push hk h h' ◇ e.res x' h' l' = e.res x h l ◇ c.push hk' l l' := by
  subst h h' l l'
  obtain ⟨H, rfl, rfl, rfl⟩ := c.exists_res
  have key : (gen p).push hk rfl rfl ◇ e.res (Pa.t p) rfl rfl =
      e.res (Pa.s p) rfl rfl ◇ (gen p).push hk' rfl rfl := by
    refine ext_weq' (Pa.r p) (y := k) (y' := k') (by simp) (by simp) ?_
    rw [res_trans _ _ _ _ (y' := k) (by simp), res_trans _ _ _ _ (y' := k') (by simp),
      res_push hk _ _ (Pa.r_s p) (Pa.r_t p),
      res_push hk' _ _ (Pa.r_s p) (Pa.r_t p), gen_r', push_refl, push_refl,
      refl_trans, trans_refl, res_res, res_res]
    congr 1; simp
  have := congrArg (fun c => c.res H (y := (H ≫ Pa.s p) ≫ k) (y' := (H ≫ Pa.t p) ≫ k')
    (by simp) (by simp)) key
  rw [res_trans _ _ _ _ (y' := (H ≫ Pa.t p) ≫ k) (by simp),
    res_trans _ _ _ _ (y' := (H ≫ Pa.s p) ≫ k') (by simp), res_res, res_res] at this
  rw [push_gen, push_gen]
  exact this

/-- A map that only depends on the base point sends each cell to the trivial cell. -/
theorem push_const (hk : IsOver p q k) {k₀ : Z ⟶ Y'} (e : k = p ≫ k₀) {x x' : W ⟶ Y}
    (c : Cell p x x') {y : W ⟶ Y'} (h : x ≫ k = y) (h' : x' ≫ k = y) :
    c.push hk h h' = refl q y := by
  subst h
  obtain ⟨H, rfl, rfl, rfl⟩ := c.exists_res
  have l : Pa.t p ≫ k = Pa.s p ≫ k := by rw [e, Pa.s_p_assoc]
  have key : (gen p).push hk rfl l = refl q _ := by
    refine ext_weq' (Pa.r p) (y := k) (y' := k) (by simp) (by simp) ?_
    rw [res_push hk _ _ (Pa.r_s p) (Pa.r_t p), gen_r', push_refl, res_refl]
  have := congrArg (fun c => c.res H (y := (H ≫ Pa.s p) ≫ k) (y' := (H ≫ Pa.s p) ≫ k)
    (by simp) (by simp)) key
  simp only [res_refl] at this
  rw [res_push hk H _ rfl rfl] at this
  exact this

@[simp] theorem push_id (hk : IsOver p p (𝟙 Y)) {x x' : W ⟶ Y} (c : Cell p x x') (h h') :
    c.push hk h h' = c := by
  obtain ⟨H, rfl, rfl, rfl⟩ := c.exists_res
  have key : (gen p).push hk (by simp) (by simp) = gen p := by
    refine ext_weq' (Pa.r p) (Pa.r_s p) (Pa.r_t p) ?_
    rw [res_push hk _ _ (Pa.r_s p) (Pa.r_t p), gen_r', push_refl]
  have := congrArg (fun c => c.res H rfl rfl) key
  rw [res_push hk H _ rfl rfl] at this
  exact this

end Push

theorem push_push {Y' Z' Y'' Z'' : C} {q : Y' ⟶ Z'} [IsFib q] {l : Y'' ⟶ Z''} [IsFib l]
    {k : Y ⟶ Y'} {k' : Y' ⟶ Y''} (hk : IsOver p q k) (hk' : IsOver q l k') {x x' : W ⟶ Y}
    (c : Cell p x x') {y y' : W ⟶ Y'} (h : x ≫ k = y) (h' : x' ≫ k = y') {z z' : W ⟶ Y''}
    (e : y ≫ k' = z) (e' : y' ≫ k' = z') (hkk : IsOver p l (k ≫ k')) :
    (c.push hk h h').push hk' e e' = c.push hkk (by rw [← Category.assoc, h, e])
      (by rw [← Category.assoc, h', e']) := by
  subst h h' e e'
  obtain ⟨H, rfl, rfl, rfl⟩ := c.exists_res
  have key : ((gen p).push hk rfl rfl).push hk' (by simp) (by simp) =
      (gen p).push hkk rfl rfl := by
    refine ext_weq' (Pa.r p) (y := k ≫ k') (y' := k ≫ k') (by simp) (by simp) ?_
    rw [res_push hk' _ _ (w := k) (w' := k) (by simp) (by simp),
      res_push hk _ _ (Pa.r_s p) (Pa.r_t p),
      res_push hkk _ _ (Pa.r_s p) (Pa.r_t p), gen_r', push_refl, push_refl,
      push_refl]
  have := congrArg (fun c => c.res H (y := ((H ≫ Pa.s p) ≫ k) ≫ k')
    (y' := ((H ≫ Pa.t p) ≫ k) ≫ k')
    (by simp) (by simp)) key
  rw [res_push hk' H _ (w := (H ≫ Pa.s p) ≫ k) (w' := (H ≫ Pa.t p) ≫ k) (by simp) (by simp),
    res_push hk H _ rfl rfl, res_push hkk H _ rfl rfl] at this
  exact this

/-! ### Cells in a pullback -/

section Pullback

variable {Y' I : C} {a : Y' ⟶ Y} {i : Y' ⟶ I} [IsFib i] {π : I ⟶ Z}

omit [CartesianMonoidalCategory C] [PathCategory C] [IsFib p] [IsFib i] in
theorem isOver_of_isPullback (sq : IsPullback a i p π) : IsOver i p a := ⟨π, sq.w⟩

/-- **A cell of `Y` between the images of two points of a pullback comes from a cell.** -/
theorem exists_pull (sq : IsPullback a i p π) {y y' : W ⟶ Y'} (hi : y ≫ i = y' ≫ i) {z z' : W ⟶ Y}
    (h : y ≫ a = z) (h' : y' ≫ a = z') (c : Cell p z z') :
    ∃ d : Cell i y y', d.push (isOver_of_isPullback sq) h h' = c := by
  subst h
  obtain ⟨H, l, rfl, rfl⟩ := c.exists_res
  let Θ := Fp (y ≫ a) (Pa.s p)
  let b : W ⟶ Θ := based p (y ≫ a)
  let one : Θ ⟶ Y' := Fp.fst _ _ ≫ y
  let two : Θ ⟶ Y' := sq.lift (Fp.snd _ _ ≫ Pa.t p) (Fp.fst _ _ ≫ y ≫ i)
    (by rw [Category.assoc, ← Pa.s_p, ← Category.assoc, ← Fp.w]; simp [sq.w])
  have h₁ : b ≫ one = y := by simp [b, one]
  have h₂ : b ≫ two = y := sq.hom_ext (by simp [b, two]) (by simp [b, two])
  obtain ⟨G, hG⟩ := exists_weq (p := i) b (x := one) (x' := two) (by simp [one, two]) h₁ h₂
    (refl i y)
  have key : G.push (isOver_of_isPullback sq) (y := Fp.fst _ _ ≫ y ≫ a) (by simp [one]) rfl =
      (gen p).res (Fp.snd (y ≫ a) (Pa.s p)) (Fp.w _ _).symm (by simp [two]) := by
    refine ext_weq' b (y := y ≫ a) (y' := y ≫ a) (by simp [b]) (by rw [← Category.assoc, h₂]) ?_
    rw [res_push _ _ _ h₁ h₂, hG, push_refl, res_res, ← gen_r (y ≫ a) (by simp) (by simp)]
    congr 1; simp [b]
  let σ : W ⟶ Θ := Fp.lift (𝟙 W) H (by simp [l])
  have l₁ : σ ≫ one = y := by simp [σ, one]
  have l₂ : σ ≫ two = y' := sq.hom_ext (by simp [σ, two, h']) (by simp [σ, two, hi])
  refine ⟨G.res σ l₁ l₂, ?_⟩
  have := congrArg (fun c => c.res σ (y := y ≫ a) (y' := H ≫ Pa.t p) (by simp [σ])
    (by simp [σ, two])) key
  rw [res_push _ _ _ l₁ l₂, res_res] at this
  simpa [σ] using this

/-- **The action of a pullback projection on cells is injective.** -/
theorem push_injective (sq : IsPullback a i p π) {y y' : W ⟶ Y'} {z z' : W ⟶ Y}
    (h : y ≫ a = z) (h' : y' ≫ a = z') {c d : Cell i y y'}
    (e : c.push (isOver_of_isPullback sq) h h' = d.push (isOver_of_isPullback sq) h h') :
    c = d := by
  subst h h'
  set hk := isOver_of_isPullback sq
  let κ : Fp i i ⟶ Fp p p := Fp.lift (Fp.fst i i ≫ a) (Fp.snd i i ≫ a)
    (by simp only [Category.assoc, sq.w, Fp.w_assoc])
  let U := Fp κ (Pa.m p)
  let one : U ⟶ Y' := Fp.fst _ _ ≫ Fp.fst i i
  let two : U ⟶ Y' := Fp.fst _ _ ≫ Fp.snd i i
  have ends₁ : Fp.snd κ (Pa.m p) ≫ Pa.s p = one ≫ a := by
    rw [← Pa.m_fst, ← Category.assoc, ← Fp.w]; simp [κ, one]
  have ends₂ : Fp.snd κ (Pa.m p) ≫ Pa.t p = two ≫ a := by
    rw [← Pa.m_snd, ← Category.assoc, ← Fp.w]; simp [κ, two]
  let G₀ : Cell p (one ≫ a) (two ≫ a) := (gen p).res (Fp.snd κ (Pa.m p)) ends₁ ends₂
  obtain ⟨G, hG⟩ := exists_pull sq (y := one) (y' := two) (by simp [one, two, Fp.w]) rfl rfl G₀
  -- the trivial path at a point, as a point of `U`
  let τ : Y' ⟶ U := Fp.lift (Fp.lift (𝟙 _) (𝟙 _) rfl) (a ≫ Pa.r p)
    (by rw [Category.assoc, Pa.r_m]; exact Fp.ext (by simp [κ]) (by simp [κ]))
  have t₁ : τ ≫ one = 𝟙 _ := by simp [τ, one]
  have t₂ : τ ≫ two = 𝟙 _ := by simp [τ, two]
  let G' : Cell i one two := ((G.res τ t₁ t₂).res one (by simp) (by simp)).symm ◇ G
  have hτ : (G.res τ t₁ t₂).push hk (by simp) (by simp) = refl p a := by
    have := congrArg (fun c => c.res τ (y := a) (y' := a) (by rw [← Category.assoc, t₁]; simp)
      (by rw [← Category.assoc, t₂]; simp)) hG
    rw [res_push _ _ _ t₁ t₂, res_res] at this
    rw [this, ← gen_r (p := p) a (y := a) (by simp) (by simp)]; congr 1; simp [τ]
  have hG' : G'.push hk rfl rfl = G₀ := by
    rw [push_trans _ _ _ _ (y' := one ≫ a) rfl, hG, push_symm,
      ← res_push hk one _ (h := by simp) (h' := by simp) (e := rfl) (e' := rfl), hτ, res_refl,
      symm_refl, refl_trans]
  have hG'τ : G'.res τ t₁ t₂ = refl i (𝟙 _) := by
    rw [res_trans _ _ _ _ t₁, res_symm, res_res]
    have : (G.res τ t₁ t₂).res (τ ≫ one) (by simp [t₁]) (by simp [t₁]) = G.res τ t₁ t₂ := by
      simp [t₁]
    rw [this, symm_trans]
  -- the value of `G'` only depends on the class of the path
  obtain ⟨K, k, k', eK⟩ := G'.mk_surjective
  have hK : K ≫ Pa.m i = Fp.fst κ (Pa.m p) ≫ 𝟙 _ :=
    Fp.ext (by simpa [one] using k) (by simpa [two] using k')
  have congr' : ∀ {V : C} {σ σ' : V ⟶ U} {z z' : V ⟶ Y'} (l : σ ≫ one = z) (l' : σ ≫ two = z')
      (m : σ' ≫ one = z) (m' : σ' ≫ two = z'),
      Ho (Pa.m p) (σ ≫ Fp.snd κ (Pa.m p)) (σ' ≫ Fp.snd κ (Pa.m p)) →
        G'.res σ l l' = G'.res σ' m m' := by
    intro V σ σ' z z' l l' m m' h
    obtain ⟨c⟩ := h.cell
    obtain ⟨d, -⟩ := exists_pull (Fp.isPullback κ (Pa.m p)).flip (y := σ) (y' := σ')
      (Fp.ext (by simpa [one] using l.trans m.symm) (by simpa [two] using l'.trans m'.symm))
      rfl rfl c
    rw [eK]
    simp only [res_mk]
    exact mk_eq.2 (d.ho.post K (𝟙 _) hK)
  let ρ : Pa i ⟶ U := Fp.lift (Pa.m i) (ap hk) (Fp.ext (by simp [κ]) (by simp [κ]))
  have r₁ : ρ ≫ one = Pa.s i := by simp [ρ, one]
  have r₂ : ρ ≫ two = Pa.t i := by simp [ρ, two]
  have key : G'.res ρ r₁ r₂ = gen i := by
    refine ext_weq' (Pa.r i) (Pa.r_s i) (Pa.r_t i) ?_
    rw [gen_r', ← hG'τ, res_res]
    exact congr' _ _ _ _ (by simpa [ρ, τ] using r_ap hk)
  obtain ⟨H, rfl, rfl, rfl⟩ := c.exists_res
  obtain ⟨H', h, h', rfl⟩ := d.exists_res
  rw [← key, res_res, res_res]
  refine congr' _ _ _ _ ?_
  rw [← mk_eq_res, ← mk_eq_res] at e
  simp only [push_mk] at e
  simpa [ρ] using mk_eq.1 e

/-- The cell of a pullback between two points over the same point of `I`. -/
noncomputable def pull (sq : IsPullback a i p π) {y y' : W ⟶ Y'} (hi : y ≫ i = y' ≫ i)
    {z z' : W ⟶ Y} (h : y ≫ a = z) (h' : y' ≫ a = z') (c : Cell p z z') : Cell i y y' :=
  (exists_pull sq hi h h' c).choose

theorem push_pull (sq : IsPullback a i p π) {y y' : W ⟶ Y'} (hi : y ≫ i = y' ≫ i) {z z' : W ⟶ Y}
    (h : y ≫ a = z) (h' : y' ≫ a = z') (c : Cell p z z') :
    (pull sq hi h h' c).push (isOver_of_isPullback sq) h h' = c :=
  (exists_pull sq hi h h' c).choose_spec

theorem eq_pull (sq : IsPullback a i p π) {y y' : W ⟶ Y'} (hi : y ≫ i = y' ≫ i) {z z' : W ⟶ Y}
    (h : y ≫ a = z) (h' : y' ≫ a = z') {c : Cell p z z'} {d : Cell i y y'}
    (e : d.push (isOver_of_isPullback sq) h h' = c) : d = pull sq hi h h' c :=
  push_injective sq h h' (e.trans (push_pull sq hi h h' c).symm)

end Pullback

/-! ### Cells and composites of fibrations -/

section Tower

variable {X : C} {q : X ⟶ Y} [IsFib q]

omit [CartesianMonoidalCategory C] [PathCategory C] in
theorem isOver_weaken (q : X ⟶ Y) (p : Y ⟶ Z) : IsOver q (q ≫ p) (𝟙 X) := ⟨p, by simp⟩

omit [CartesianMonoidalCategory C] [PathCategory C] in
theorem isOver_base (q : X ⟶ Y) (p : Y ⟶ Z) : IsOver (q ≫ p) p q := ⟨𝟙 _, by simp⟩

/-- A cell over `Y` is a cell over `Z`. -/
noncomputable def weaken (p : Y ⟶ Z) [IsFib p] {x x' : W ⟶ X} (c : Cell q x x') :
    Cell (q ≫ p) x x' := c.push (isOver_weaken q p) (Category.comp_id _) (Category.comp_id _)

theorem res_weaken (σ : V ⟶ W) {x x' : W ⟶ X} (c : Cell q x x') {y y' : V ⟶ X} (h : σ ≫ x = y)
    (h' : σ ≫ x' = y') : (c.weaken p).res σ h h' = (c.res σ h h').weaken p := res_push _ _ _ _ _

theorem push_weaken {x x' : W ⟶ X} (c : Cell q x x') {y : W ⟶ Y} (h : x ≫ q = y)
    (h' : x' ≫ q = y) : (c.weaken p).push (isOver_base q p) h h' = refl p y := by
  have hh : IsOver q p (𝟙 X ≫ q) := ⟨p, by simp⟩
  rw [weaken, push_push _ _ _ _ _ _ _ hh]
  exact push_const hh (k₀ := 𝟙 _) (by simp) _ _ _

/-- **Lifting paths**: a path of `Y` that starts at the image of a point of `X` lifts. -/
theorem exists_lift_path (q : X ⟶ Y) [IsFib q] (x : W ⟶ X) {y y' : W ⟶ Y} (h : x ≫ q = y)
    (c : Cell p y y') : ∃ (x' : W ⟶ X) (h' : x' ≫ q = y') (d : Cell (q ≫ p) x x'),
      d.push (isOver_base q p) h h' = c := by
  subst h
  obtain ⟨H, l, rfl, rfl⟩ := c.exists_res
  let Θ := Fp (x ≫ q) (Pa.s p)
  let b : W ⟶ Θ := based p (x ≫ q)
  obtain ⟨T, hT, e⟩ := exists_extension (p := q) b (Fp.snd _ _ ≫ Pa.t p) x (by simp [b])
  obtain ⟨e⟩ := e.cell
  obtain ⟨D, hD⟩ := exists_weq (p := q ≫ p) b (x := Fp.fst _ _ ≫ x) (x' := T)
    (by
      rw [← Category.assoc T, hT, Category.assoc (Fp.snd _ _), ← Pa.s_p,
        ← Category.assoc (Fp.snd _ _), ← Fp.w]
      simp) (y := x) (by simp [b]) rfl (e.symm.weaken p)
  have key : D.push (isOver_base q p) (y := Fp.fst _ _ ≫ x ≫ q) (by simp) hT =
      (gen p).res (Fp.snd (x ≫ q) (Pa.s p)) (Fp.w _ _).symm rfl := by
    refine ext_weq' b (y := x ≫ q) (y' := x ≫ q) (by simp [b]) (by simp [b]) ?_
    rw [res_push _ _ _ (w := x) (w' := b ≫ T) (by simp [b]) rfl, hD, push_weaken, res_res,
      ← gen_r (p := p) (x ≫ q) (y := x ≫ q) (by simp) (by simp)]
    congr 1; simp [b]
  let σ : W ⟶ Θ := Fp.lift (𝟙 W) H (by simp [l])
  refine ⟨σ ≫ T, by simp [hT, σ], D.res σ (by simp [σ]) rfl, ?_⟩
  have := congrArg (fun c => c.res σ (y := x ≫ q) (y' := H ≫ Pa.t p) (by simp [σ])
    (by simp [σ])) key
  rw [res_push _ _ _ (w := x) (w' := σ ≫ T) (by simp [σ]) rfl, res_res] at this
  simpa [σ] using this

end Tower

end Cell

end ComputationalPaths.PathCategories
