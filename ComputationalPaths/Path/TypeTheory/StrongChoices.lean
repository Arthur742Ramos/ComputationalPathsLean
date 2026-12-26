/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.PiExponentials

/-!
# Strong homotopy exponentials and Pi-types do not depend on the path objects

Den Besten, arXiv:2010.14313, defines strong homotopy exponentials and Pi-types with the groupoids
of homotopies, up to homotopy over the end points.  To write such a homotopy as a map one chooses
path objects, and a map between them for the action of the evaluation (`PathMap`, `PiPathMap`).
`IsStrongExponential` asks for some choice for which evaluation is full, and `IsStrongPi` uses the
path objects chosen in `PathCategoryLifting.lean`.  This file proves that neither matters.

* `isStrongExponential_iff` and `isStrongPi_iff`: for any path objects and any map between them for
  the action of the evaluation, the evaluation is a strong homotopy exponential (Pi-type) iff it is
  a weak one and is full for this choice.
* `PathMap.nonempty` and `PiPathMap.nonempty`: such a map exists for any path objects.

The proof compares any path object `P` with the chosen one: the cells between two maps are the
restrictions of one cell, the line of `P` (`FibPathObject.exists_line`), and two maps into `P` give
the same cell iff they are homotopic over the end points (`FibPathObject.ho_ends_iff`).
-/

namespace ComputationalPaths.PathCategories

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [PathCategory C]

/-! ## Any path object -/

/-- `FibHomotopic` allows any path object, and `Ho` uses the chosen one. -/
theorem fibHomotopic_iff_ho {X Y I : C} {p : Y ⟶ I} [IsFib p] {f g : X ⟶ Y} :
    FibHomotopic p f g ↔ Ho p f g := by
  refine ⟨?_, Ho.fibHomotopic⟩
  rintro ⟨P, H, rfl, rfl⟩
  have : IsWeq P.r := ⟨P.weq⟩
  exact (exists_path_of_weq P.r P.over (by rw [P.r_s, P.r_t]; exact Ho.rfl _)).pre H

/-- Homotopic maps over `Z` are homotopic over `Z'`, if the second map factors over the first. -/
theorem Ho.changeBase {W Y Z Z' : C} {p : Y ⟶ Z} {p' : Y ⟶ Z'} [IsFib p] [IsFib p'] (k : Z ⟶ Z')
    (h : p' = p ≫ k) {x x' : W ⟶ Y} (e : Ho p x x') : Ho p' x x' := by
  have := e.post (p' := p') (𝟙 Y) k (by rw [Category.id_comp, h])
  rwa [Category.comp_id, Category.comp_id] at this

namespace FibPathObject

variable {Y I W : C} {p : Y ⟶ I} [IsFib p] (P : FibPathObject p)

instance : IsWeq P.r := ⟨P.weq⟩

/-- The two end points of a path. -/
noncomputable def ends : P.obj ⟶ Fp p p := Fp.lift P.s P.t P.over

instance : IsFib P.ends := ⟨P.fib _ _ (Fp.isPullback p p)⟩

instance : IsFib P.s := by
  have : P.s = P.ends ≫ Fp.fst p p := (Fp.lift_fst _ _ _).symm
  rw [this]; infer_instance

instance : IsWeq P.s := isWeq_of_comp_left P.r _ (by rw [P.r_s]; infer_instance)

theorem exists_line : ∃ c : Cell p P.s P.t, c.res P.r P.r_s P.r_t = Cell.refl p (𝟙 Y) :=
  Cell.exists_weq P.r P.over P.r_s P.r_t _

/-- **The line of a path object**: the cell from the start to the end of a path. -/
noncomputable def line : Cell p P.s P.t := P.exists_line.choose

theorem line_r : P.line.res P.r P.r_s P.r_t = Cell.refl p (𝟙 Y) := P.exists_line.choose_spec

theorem line_comp_r (x : W ⟶ Y) {y : W ⟶ Y} (h : (x ≫ P.r) ≫ P.s = y) (h' : (x ≫ P.r) ≫ P.t = y) :
    P.line.res (x ≫ P.r) h h' = Cell.refl p y := by
  obtain rfl : x = y := by simpa [P.r_s] using h
  rw [← Cell.res_res x P.r P.line P.r_s P.r_t (Category.comp_id _) (Category.comp_id _), line_r,
    Cell.res_refl]

theorem res_eq_of_ho {H K : W ⟶ P.obj} (e : Ho P.ends H K) {x x' : W ⟶ Y} (h : H ≫ P.s = x)
    (h' : H ≫ P.t = x') (k : K ≫ P.s = x) (k' : K ≫ P.t = x') :
    P.line.res H h h' = P.line.res K k k' := by
  obtain ⟨φ, hs, ht, l⟩ := P.line.mk_surjective
  rw [l, Cell.res_mk, Cell.res_mk]
  exact Cell.mk_eq.2 (e.post φ (𝟙 _) (Fp.ext (by simp [ends, hs]) (by simp [ends, ht])))

/-- The chosen path object maps to `P`. -/
theorem exists_fromChosen : ∃ ψ : Pa p ⟶ P.obj, ψ ≫ P.ends = Pa.m p ∧ Ho P.ends (Pa.r p ≫ ψ) P.r :=
  exists_extension (Pa.r p) (Pa.m p) P.r (by
    rw [Pa.r_m]; exact Fp.ext (by simp [ends, P.r_s]) (by simp [ends, P.r_t]))

theorem fromChosen_ends {ψ : Pa p ⟶ P.obj} (h : ψ ≫ P.ends = Pa.m p) :
    ψ ≫ P.s = Pa.s p ∧ ψ ≫ P.t = Pa.t p := by
  constructor
  · simpa [ends] using congrArg (· ≫ Fp.fst p p) h
  · simpa [ends] using congrArg (· ≫ Fp.snd p p) h

/-- **Every cell is given by a map into the path object**, with exactly its end points. -/
theorem exists_map {x x' : W ⟶ Y} (c : Cell p x x') :
    ∃ (K : W ⟶ P.obj) (h : K ≫ P.s = x) (h' : K ≫ P.t = x'), P.line.res K h h' = c := by
  obtain ⟨ψ, hψ, k⟩ := P.exists_fromChosen
  obtain ⟨hs, ht⟩ := P.fromChosen_ends hψ
  have key : P.line.res ψ hs ht = Cell.gen p := by
    refine Cell.ext_weq' (Pa.r p) (Pa.r_s p) (Pa.r_t p) ?_
    rw [Cell.res_res, Cell.gen_r', ← P.line_r]
    exact P.res_eq_of_ho k _ _ _ _
  obtain ⟨H, rfl, rfl, rfl⟩ := c.exists_res
  exact ⟨H ≫ ψ, by rw [Category.assoc, hs], by rw [Category.assoc, ht], by
    rw [← key, Cell.res_res]⟩

/-- **Two maps into the path object give the same cell iff they are homotopic over the end
points.** -/
theorem ho_ends_iff {H K : W ⟶ P.obj} {x x' : W ⟶ Y} (h : H ≫ P.s = x)
    (h' : H ≫ P.t = x') (k : K ≫ P.s = x) (k' : K ≫ P.t = x') :
    Ho P.ends H K ↔ P.line.res H h h' = P.line.res K k k' := by
  refine ⟨fun e => P.res_eq_of_ho e _ _ _ _, fun e => ?_⟩
  obtain ⟨ψ, hψ, kψ⟩ := P.exists_fromChosen
  obtain ⟨φ, hs, ht, l⟩ := P.line.mk_surjective
  have hφ : φ ≫ Pa.m p = P.ends := Fp.ext (by simp [ends, hs]) (by simp [ends, ht])
  have back : Ho P.ends (φ ≫ ψ) (𝟙 _) := by
    refine exists_path_of_weq P.r (by rw [Category.assoc, hψ, hφ, Category.id_comp]) ?_
    have e₁ : Ho (Pa.m p) (P.r ≫ φ) (Pa.r p) := by
      have := P.line_r
      rw [l, Cell.res_mk, Cell.refl] at this
      simpa using Cell.mk_eq.1 this
    rw [Category.comp_id, ← Category.assoc]
    exact (e₁.post ψ (𝟙 _) (by rw [hψ, Category.comp_id])).trans kψ
  rw [l, Cell.res_mk, Cell.res_mk] at e
  have e₁ := (Cell.mk_eq.1 e).post (p' := P.ends) ψ (𝟙 _) (by rw [hψ, Category.comp_id])
  have b₁ := back.pre H
  have b₂ := back.pre K
  rw [Category.comp_id, ← Category.assoc] at b₁ b₂
  exact b₁.symm.trans (e₁.trans b₂)

end FibPathObject

/-! ## Exponentials -/

namespace PathObjectFor

/-- A path object of `Y`, as a path object over the terminal object. -/
def toFibPathObject {Y : C} (P : PathObject Y) : FibPathObject (toUnit Y) where
  obj := P.obj
  r := P.r
  s := P.s
  t := P.t
  r_s := P.r_s
  r_t := P.r_t
  over := toUnit_unique _ _
  weq := P.weq
  fib {Q} a b sq := by
    have : IsFib (lift P.s P.t) := ⟨P.fib⟩
    let i : Y ⊗ Y ⟶ Q := sq.lift (fst _ _) (snd _ _) (toUnit_unique _ _)
    have : IsIso i := ⟨lift a b, by ext <;> simp [i], sq.hom_ext (by simp [i]) (by simp [i])⟩
    have e : sq.lift P.s P.t (toUnit_unique _ _) = lift P.s P.t ≫ i :=
      sq.hom_ext (by simp [i]) (by simp [i])
    rw [e]
    exact IsFib.out

instance {Y : C} (P : PathObject Y) : IsFib (lift P.s P.t) := ⟨P.fib⟩

/-- The cell from the start to the end of a path. -/
noncomputable def line {Y : C} (P : PathObject Y) : Cell (toUnit Y) P.s P.t :=
  P.toFibPathObject.line

theorem line_comp_r {W Y : C} (P : PathObject Y) (x : W ⟶ Y) {y : W ⟶ Y}
    (h : (x ≫ P.r) ≫ P.s = y) (h' : (x ≫ P.r) ≫ P.t = y) :
    P.line.res (x ≫ P.r) h h' = Cell.refl _ y := P.toFibPathObject.line_comp_r x h h'

theorem exists_map {W Y : C} (P : PathObject Y) {x x' : W ⟶ Y} (c : Cell (toUnit Y) x x') :
    ∃ (K : W ⟶ P.obj) (h : K ≫ P.s = x) (h' : K ≫ P.t = x'), P.line.res K h h' = c :=
  P.toFibPathObject.exists_map c

theorem fibHomotopic_iff {W Y : C} (P : PathObject Y) {H K : W ⟶ P.obj} {x x' : W ⟶ Y}
    (h : H ≫ P.s = x) (h' : H ≫ P.t = x') (k : K ≫ P.s = x) (k' : K ≫ P.t = x') :
    FibHomotopic (lift P.s P.t) H K ↔ P.line.res H h h' = P.line.res K k k' := by
  refine fibHomotopic_iff_ho.trans (Iff.trans ?_ (P.toFibPathObject.ho_ends_iff h h' k k'))
  let q : P.obj ⟶ Fp (toUnit Y) (toUnit Y) := P.toFibPathObject.ends
  have : IsFib q := inferInstanceAs (IsFib P.toFibPathObject.ends)
  have q₁ : q ≫ Fp.fst _ _ = P.s := Fp.lift_fst _ _ _
  have q₂ : q ≫ Fp.snd _ _ = P.t := Fp.lift_snd _ _ _
  exact ⟨Ho.changeBase (p' := q) (Fp.lift (fst _ _) (snd _ _) (toUnit_unique _ _))
    (Fp.ext (by simp [q₁]) (by simp [q₂])),
    Ho.changeBase (p := q) (lift (Fp.fst _ _) (Fp.snd _ _)) (by ext <;> simp [q₁, q₂])⟩

end PathObjectFor

section Exponential

variable {E X Y : C} {ε : E ⊗ X ⟶ Y} {P : PathObject E} {Q : PathObject X} {O : PathObject Y}

theorem isWeq_tensor_r (P : PathObject E) (Q : PathObject X) : IsWeq (P.r ⊗ₘ Q.r) := by
  have i₁ : IsFib P.s := inferInstanceAs (IsFib P.toFibPathObject.s)
  have i₂ : IsWeq P.s := inferInstanceAs (IsWeq P.toFibPathObject.s)
  have i₃ : IsFib Q.s := inferInstanceAs (IsFib Q.toFibPathObject.s)
  have i₄ : IsWeq Q.s := inferInstanceAs (IsWeq Q.toFibPathObject.s)
  have : IsWeq (P.s ⊗ₘ Q.s) := by rw [tensorHom_def]; infer_instance
  exact isWeq_of_section (g := P.s ⊗ₘ Q.s) (by simp [P.r_s, Q.r_s])

theorem isWeq_r_whiskerRight (P : PathObject E) (X : C) : IsWeq (P.r ▷ X) := by
  have i₁ : IsFib P.s := inferInstanceAs (IsFib P.toFibPathObject.s)
  have i₂ : IsWeq P.s := inferInstanceAs (IsWeq P.toFibPathObject.s)
  exact isWeq_of_section (g := P.s ▷ X) (by simp [← comp_whiskerRight, P.r_s])

/-- **The action of a map on paths exists for any path objects.** -/
theorem PathMap.nonempty (ε : E ⊗ X ⟶ Y) (P : PathObject E) (Q : PathObject X)
    (O : PathObject Y) : Nonempty (PathMap ε P Q O) := by
  have := isWeq_tensor_r P Q
  obtain ⟨M, hM, hr⟩ := exists_extension (p := lift O.s O.t) (P.r ⊗ₘ Q.r)
    (lift ((P.s ⊗ₘ Q.s) ≫ ε) ((P.t ⊗ₘ Q.t) ≫ ε)) (ε ≫ O.r)
    (by ext <;> simp [O.r_s, O.r_t, P.r_s, P.r_t, Q.r_s, Q.r_t])
  refine ⟨M, ?_, ?_, hr.fibHomotopic⟩
  · simpa using congrArg (· ≫ fst _ _) hM
  · simpa using congrArg (· ≫ snd _ _) hM

/-- Evaluation is full for this choice of path objects and of the action on paths: each homotopy
between the evaluations of two maps is the evaluation of a homotopy between them, up to a homotopy
over the end points. -/
def PathMap.IsFull (M : PathMap ε P Q O) : Prop :=
  ∀ (T : C) (f g : T ⟶ E) (H : T ⊗ X ⟶ O.obj),
    H ≫ O.s = (f ▷ X) ≫ ε → H ≫ O.t = (g ▷ X) ≫ ε →
      ∃ K : T ⟶ P.obj, K ≫ P.s = f ∧ K ≫ P.t = g ∧
        FibHomotopic (lift O.s O.t) ((K ⊗ₘ Q.r) ≫ M.map) H

theorem isStrongExponential_iff_exists : IsStrongExponential ε ↔ IsWeakExponential ε ∧
    ∃ (P : PathObject E) (Q : PathObject X) (O : PathObject Y) (M : PathMap ε P Q O), M.IsFull :=
  Iff.rfl

variable (M : PathMap ε P Q O)
include M

theorem PathMap.comp_s {T : C} {f : T ⟶ E} {K : T ⟶ P.obj} (h : K ≫ P.s = f) :
    ((K ⊗ₘ Q.r) ≫ M.map) ≫ O.s = (f ▷ X) ≫ ε := by
  rw [Category.assoc, M.map_s, ← Category.assoc]; congr 1; ext <;> simp [h, Q.r_s]

theorem PathMap.comp_t {T : C} {f : T ⟶ E} {K : T ⟶ P.obj} (h : K ≫ P.t = f) :
    ((K ⊗ₘ Q.r) ≫ M.map) ≫ O.t = (f ▷ X) ≫ ε := by
  rw [Category.assoc, M.map_t, ← Category.assoc]; congr 1; ext <;> simp [h, Q.r_t]

/-- The action on paths gives the action on cells. -/
theorem PathMap.line_map {T : C} {f g : T ⟶ E} {K : T ⟶ P.obj} (h : K ≫ P.s = f)
    (h' : K ≫ P.t = g) :
    O.line.res ((K ⊗ₘ Q.r) ≫ M.map) (M.comp_s h) (M.comp_t h') =
      actCell ε ((P.line.res K h h').res (fst T X) rfl rfl) (snd T X)
        (by congr 1; ext <;> simp) (by congr 1; ext <;> simp) := by
  have key : O.line.res ((𝟙 _ ⊗ₘ Q.r) ≫ M.map) (M.comp_s (Category.id_comp _))
      (M.comp_t (Category.id_comp _)) =
        actCell ε (P.line.res (fst P.obj X) rfl rfl) (snd P.obj X)
          (by congr 1; ext <;> simp)
          (by congr 1; ext <;> simp) := by
    have := isWeq_r_whiskerRight P X
    refine Cell.ext_weq' (y := ε) (y' := ε) (P.r ▷ X)
      (by rw [← Category.assoc, ← comp_whiskerRight, P.r_s]; simp)
      (by rw [← Category.assoc, ← comp_whiskerRight, P.r_t]; simp) ?_
    rw [res_actCell ε _ _ _ _ _ _ _ (b := fst E X) (b' := fst E X)
      (by simp [P.r_s])
      (by simp [P.r_t])
      (i' := snd E X) (by simp), Cell.res_res, Cell.res_res,
      Cell.res_congr (whiskerRight_fst _ _), P.line_comp_r, actCell_refl]
    refine Eq.trans ?_ (O.line_comp_r ε (by simp [O.r_s]) (by simp [O.r_t]))
    refine (O.fibHomotopic_iff _ _ _ _).1 ?_
    convert M.map_r using 1
    rw [← Category.assoc, tensorHom_def, tensorHom_def]
    simp
  have e₃ := congrArg (fun c => c.res (K ▷ X) (y := (f ▷ X) ≫ ε) (y' := (g ▷ X) ≫ ε)
    (by rw [← Category.assoc]; congr 1; ext <;> simp [h])
    (by rw [← Category.assoc]; congr 1; ext <;> simp [h'])) key
  rw [res_actCell ε _ _ _ _ _ _ _ (b := fst T X ≫ f) (b' := fst T X ≫ g) (by simp [h])
    (by simp [h']) (i' := snd T X) (by simp), Cell.res_res, Cell.res_res,
    Cell.res_congr (whiskerRight_fst _ _)] at e₃
  rw [Cell.res_res, ← e₃]
  refine Cell.res_congr ?_ _ _ _
  rw [← Category.assoc, tensorHom_def, tensorHom_def]
  simp

/-- **Whether a homotopy exponential is strong does not depend on the path objects**, nor on the
action of the evaluation on paths. -/
theorem isStrongExponential_iff : IsStrongExponential ε ↔ IsWeakExponential ε ∧ M.IsFull := by
  have key : ∀ {P : PathObject E} {Q : PathObject X} {O : PathObject Y} (M : PathMap ε P Q O),
      M.IsFull ↔ ∀ (T : C) (f g : T ⟶ E) (c : Cell (toUnit Y) ((f ▷ X) ≫ ε) ((g ▷ X) ≫ ε)),
        ∃ k : Cell (toUnit E) f g, actCell ε (k.res (fst T X) rfl rfl) (snd T X)
          (by congr 1; ext <;> simp) (by congr 1; ext <;> simp) = c := by
    intro P Q O M
    constructor
    · intro h T f g c
      obtain ⟨H, hs, ht, rfl⟩ := O.exists_map c
      obtain ⟨K, k, k', e⟩ := h T f g H hs ht
      exact ⟨P.line.res K k k', (M.line_map k k').symm.trans
        ((O.fibHomotopic_iff _ _ _ _).1 e)⟩
    · intro h T f g H hs ht
      obtain ⟨k, e⟩ := h T f g (O.line.res H hs ht)
      obtain ⟨K, k, k', rfl⟩ := P.exists_map k
      exact ⟨K, k, k', (O.fibHomotopic_iff (M.comp_s k) (M.comp_t k') hs ht).2
        ((M.line_map k k').trans e)⟩
  rw [isStrongExponential_iff_exists, key M]
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨P, Q, O, M, (key M).2 h⟩⟩
  rintro ⟨P', Q', O', M', h⟩
  exact (key M').1 h

end Exponential

/-! ## Pi-types -/

section Pi

variable {E J I X : C} {e : E ⟶ J} [IsFib e] {g : I ⟶ J} [IsFib g] {f : X ⟶ I} [IsFib f]

/-- The action of an evaluation `ε` of a Pi-type on the paths of `E` over `J`, with values in the
paths of `X` over `I`. -/
structure PiPathMap (ε : Fp e g ⟶ X) (P : FibPathObject e) (O : FibPathObject f) where
  /-- The map on paths. -/
  map : Fp (P.s ≫ e) g ⟶ O.obj
  map_s : map ≫ O.s = valueAt ε (P.s ≫ e) P.s rfl
  map_t : map ≫ O.t = valueAt ε (P.s ≫ e) P.t P.over.symm
  map_r : FibHomotopic O.ends (Fp.lift (Fp.fst e g ≫ P.r) (Fp.snd e g)
    (by rw [Category.assoc, reassoc_of% P.r_s, Fp.w]) ≫ map) (ε ≫ O.r)

variable {ε : Fp e g ⟶ X} {P : FibPathObject e} {O : FibPathObject f}

theorem valueCell_refl (hε : ε ≫ f = Fp.snd e g) {T : C} {d : T ⟶ J} {a : T ⟶ E}
    (h h' : a ≫ e = d) : valueCell ε hε h h' (Cell.refl e a) = Cell.refl f _ := by
  rw [valueCell, Cell.res_refl, ← Cell.eq_pull (d := Cell.refl _ _) _ _ _ _
    (Cell.push_refl _ _ _ _)]
  exact Cell.push_refl _ _ _ _

theorem res_valueCell (hε : ε ≫ f = Fp.snd e g) {S T : C} (σ : S ⟶ T) {d : T ⟶ J} {δ : S ⟶ J}
    (hσ : σ ≫ d = δ) {a a' : T ⟶ E} (h : a ≫ e = d) (h' : a' ≫ e = d) (c : Cell e a a')
    {b b' : S ⟶ E} (l : σ ≫ a = b) (l' : σ ≫ a' = b') (m : b ≫ e = δ) (m' : b' ≫ e = δ) (n n') :
    (valueCell ε hε h h' c).res (Fp.lift (Fp.fst δ g ≫ σ) (Fp.snd δ g)
      (by rw [Category.assoc, hσ, Fp.w])) n n' = valueCell ε hε m m' (c.res σ l l') := by
  subst l l' hσ
  let τ : Fp (σ ≫ d) g ⟶ Fp d g := Fp.lift (Fp.fst _ g ≫ σ) (Fp.snd _ g)
    (by rw [Category.assoc, Fp.w])
  have w : ∀ (b : T ⟶ E) (q : b ≫ e = d), τ ≫ Fp.lift (Fp.fst d g ≫ b) (Fp.snd d g)
      (by rw [Category.assoc, q, Fp.w]) = Fp.lift (Fp.fst (σ ≫ d) g ≫ σ ≫ b) (Fp.snd _ g)
        (by simp only [Category.assoc, q, ← Fp.w]) := fun b q =>
    Fp.ext (by simp [τ]) (by simp [τ])
  have o : τ ≫ Fp.fst d g = Fp.fst _ g ≫ σ := Fp.lift_fst _ _ _
  refine (Cell.res_push _ _ _ (w a h) (w a' h')).trans ?_
  rw [Cell.res_pull _ _ _ _ _ _ _ _ (u := Fp.fst _ g ≫ σ ≫ a) (u' := Fp.fst _ g ≫ σ ≫ a')
      (by rw [reassoc_of% o]) (by rw [reassoc_of% o]), Cell.res_res, Cell.res_congr o,
    valueCell, Cell.res_res]

/-- The trivial paths give a weak equivalence to the pairs of a path and a point of `I`. -/
theorem PiPathMap.isWeq_r (P : FibPathObject e) (g : I ⟶ J) [IsFib g] :
    IsWeq (Fp.lift (Fp.fst e g ≫ P.r) (Fp.snd e g)
      (by rw [Category.assoc, reassoc_of% P.r_s, Fp.w]) : Fp e g ⟶ Fp (P.s ≫ e) g) := by
  have : IsWeq (Fp.base P.s e g) :=
    ⟨PathCategory.acyclic_pullback (Fp.isPullback_base P.s e g).flip IsFib.out IsWeq.out⟩
  exact isWeq_of_section (g := Fp.base P.s e g) (Fp.ext (by simp [P.r_s]) (by simp))

/-- **The action of the evaluation on paths exists for any path objects.** -/
theorem PiPathMap.nonempty (hε : ε ≫ f = Fp.snd e g) (P : FibPathObject e) (O : FibPathObject f) :
    Nonempty (PiPathMap ε P O) := by
  have := PiPathMap.isWeq_r P g
  have v : ∀ a h, valueAt ε (P.s ≫ e) a h ≫ f = Fp.snd _ _ := fun a h => by
    rw [valueAt, Category.assoc, hε, Fp.lift_snd]
  have w : (Fp.fst e g ≫ P.r) ≫ P.s ≫ e = Fp.snd e g ≫ g := by
    rw [Category.assoc, reassoc_of% P.r_s, Fp.w]
  obtain ⟨M, hM, hr⟩ := exists_extension (p := O.ends) (Fp.lift (Fp.fst e g ≫ P.r) (Fp.snd e g) w)
    (Fp.lift (valueAt ε (P.s ≫ e) P.s rfl) (valueAt ε (P.s ≫ e) P.t P.over.symm)
      ((v _ _).trans (v _ _).symm)) (ε ≫ O.r) (Fp.ext
      (by
        simp only [FibPathObject.ends, valueAt, Category.assoc, Fp.lift_fst, O.r_s]
        rw [← Category.assoc (Fp.lift _ _ _)]
        exact (Category.comp_id ε).trans ((Category.id_comp ε).symm.trans
          (congrArg (· ≫ ε) (Fp.ext (by simp [P.r_s]) (by simp)))))
      (by
        simp only [FibPathObject.ends, valueAt, Category.assoc, Fp.lift_snd, O.r_t]
        rw [← Category.assoc (Fp.lift _ _ _)]
        exact (Category.comp_id ε).trans ((Category.id_comp ε).symm.trans
          (congrArg (· ≫ ε) (Fp.ext (by simp [P.r_t]) (by simp))))))
  refine ⟨M, ?_, ?_, hr.fibHomotopic⟩
  · simpa [FibPathObject.ends] using congrArg (· ≫ Fp.fst _ _) hM
  · simpa [FibPathObject.ends] using congrArg (· ≫ Fp.snd _ _) hM

/-- The value of a map into the paths of `E`. -/
noncomputable def PiPathMap.value (M : PiPathMap ε P O) {T : C} {d : T ⟶ J} {a : T ⟶ E}
    (h : a ≫ e = d) (K : T ⟶ P.obj) (k : K ≫ P.s = a) : Fp d g ⟶ O.obj :=
  Fp.lift (Fp.fst d g ≫ K) (Fp.snd d g) (by rw [Category.assoc, reassoc_of% k, h, Fp.w]) ≫ M.map

/-- Evaluation is full for this choice of path objects and of the action on paths: each homotopy
over `I` between the values of two maps is the value of a homotopy over `J` between them, up to a
homotopy over the end points. -/
def PiPathMap.IsFull (M : PiPathMap ε P O) : Prop :=
  ∀ (T : C) (d : T ⟶ J) (a a' : T ⟶ E) (h : a ≫ e = d) (h' : a' ≫ e = d) (H : Fp d g ⟶ O.obj),
    H ≫ O.s = valueAt ε d a h → H ≫ O.t = valueAt ε d a' h' →
      ∃ (K : T ⟶ P.obj) (k : K ≫ P.s = a), K ≫ P.t = a' ∧ FibHomotopic O.ends (M.value h K k) H

variable (M : PiPathMap ε P O)

omit [IsFib e] in
theorem PiPathMap.value_s {T : C} {d : T ⟶ J} {a : T ⟶ E} (h : a ≫ e = d) (K : T ⟶ P.obj)
    (k : K ≫ P.s = a) : M.value h K k ≫ O.s = valueAt ε d a h := by
  rw [value, Category.assoc, M.map_s, valueAt, valueAt, ← Category.assoc]
  congr 1; exact Fp.ext (by simp [k]) (by simp)

omit [IsFib e] in
theorem PiPathMap.value_t {T : C} {d : T ⟶ J} {a a' : T ⟶ E} (h : a ≫ e = d) (h' : a' ≫ e = d)
    (K : T ⟶ P.obj) (k : K ≫ P.s = a) (k' : K ≫ P.t = a') :
    M.value h K k ≫ O.t = valueAt ε d a' h' := by
  rw [value, Category.assoc, M.map_t, valueAt, valueAt, ← Category.assoc]
  congr 1; exact Fp.ext (by simp [k']) (by simp)

/-- The action on paths gives the action on cells. -/
theorem PiPathMap.line_value (hε : ε ≫ f = Fp.snd e g) {T : C} {d : T ⟶ J} {a a' : T ⟶ E}
    (h : a ≫ e = d) (h' : a' ≫ e = d) (K : T ⟶ P.obj) (k : K ≫ P.s = a) (k' : K ≫ P.t = a') :
    O.line.res (M.value h K k) (M.value_s h K k) (M.value_t h h' K k k') =
      valueCell ε hε h h' (P.line.res K k k') := by
  have key : O.line.res M.map M.map_s M.map_t = valueCell ε hε rfl P.over.symm P.line := by
    have := PiPathMap.isWeq_r P g
    have v : valueAt ε e (𝟙 E) (Category.id_comp e) = ε := by
      refine (congrArg (· ≫ ε) (?_ : _ = 𝟙 _)).trans (Category.id_comp ε)
      exact Fp.ext (by simp) (by simp)
    have w : ∀ (b : P.obj ⟶ E) (q : b ≫ e = P.s ≫ e) (_ : P.r ≫ b = 𝟙 E),
        Fp.lift (Fp.fst e g ≫ P.r) (Fp.snd e g) (by rw [Category.assoc, reassoc_of% P.r_s, Fp.w]) ≫
          valueAt ε (P.s ≫ e) b q = valueAt ε e (𝟙 E) (Category.id_comp e) := fun b q r => by
      rw [valueAt, valueAt, ← Category.assoc]
      congr 1; exact Fp.ext (by simp [r]) (by simp)
    refine Cell.ext_weq' _ (w P.s rfl P.r_s) (w P.t P.over.symm P.r_t) ?_
    rw [res_valueCell hε P.r (by rw [reassoc_of% P.r_s]) _ _ _ P.r_s P.r_t
      (Category.id_comp e) (Category.id_comp e), P.line_r, valueCell_refl, Cell.res_res]
    refine Eq.trans ?_ (O.line_comp_r ε (by rw [Category.assoc, O.r_s, v, Category.comp_id])
      (by rw [Category.assoc, O.r_t, v, Category.comp_id]))
    exact O.res_eq_of_ho (fibHomotopic_iff_ho.1 M.map_r) _ _ _ _
  have q : K ≫ P.s ≫ e = d := by rw [reassoc_of% k, h]
  rw [← res_valueCell hε K q rfl P.over.symm P.line k k' h h'
    (by rw [← M.map_s, ← Category.assoc]; exact M.value_s h K k)
    (by rw [← M.map_t, ← Category.assoc]; exact M.value_t h h' K k k'), ← key, Cell.res_res]
  rfl

/-- **Whether a homotopy Pi-type is strong does not depend on the path objects**, nor on the action
of the evaluation on paths. -/
theorem isStrongPi_iff : IsStrongPi e g f ε ↔ IsWeakPi e g f ε ∧ M.IsFull := by
  constructor
  · refine fun hε => ⟨hε.toIsWeakPi, fun T d a a' h h' H hs ht => ?_⟩
    obtain ⟨k, l⟩ := hε.full d a a' h h' (O.line.res H hs ht)
    obtain ⟨K, k, k', rfl⟩ := P.exists_map k
    exact ⟨K, k, k', fibHomotopic_iff_ho.2 ((O.ho_ends_iff (M.value_s h K k)
      (M.value_t h h' K k k') hs ht).2 ((M.line_value hε.over h h' K k k').trans l))⟩
  · refine fun ⟨hε, hM⟩ => ⟨hε, fun {T} d a a' h h' c => ?_⟩
    obtain ⟨H, hs, ht, rfl⟩ := O.exists_map c
    obtain ⟨K, k, k', l⟩ := hM T d a a' h h' H hs ht
    exact ⟨P.line.res K k k', (M.line_value hε.over h h' K k k').symm.trans
      ((O.ho_ends_iff _ _ _ _).1 (fibHomotopic_iff_ho.1 l))⟩

end Pi

end ComputationalPaths.PathCategories
