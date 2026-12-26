/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.HomotopyPi

/-!
# Tagged families

This file prepares the first step of `OrdinaryPiStrong.lean`.  Let `f : B ⟶ A` and `g : A ⟶ J` be
fibrations and `b : A ⟶ B` a section of `f`, that is, a dependent function.

* `Near f b` is the space of points `z` of `A` with a path in the fibre from a point `u` to `b z`.
* `Tagged g f b` is a family over the points `(u, y)`, where `u` is a point of `B` over `z` and `y`
  is another point of `A` in the same fibre.  An element is a point `v` of `B` over `y`, together
  with an identification of `v` with the transport of `u` along `p`, for each path `p` from `z` to
  `y`.  So at `y = z` the point `v` is identified with `u` (`Tagged.tag`).
* `Tagged.sec`: over `Near f b`, the section `b` has such identifications.
* `HasPi.tagged`: a tagged family exists.  The identifications are a Pi-type over the paths of `A`.
-/

namespace ComputationalPaths.PathCategories

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [PathCategory C]

section Local

variable {J A B : C} {g : A ⟶ J} [IsFib g] {f : B ⟶ A} [IsFib f] {b : A ⟶ B}

instance {T T₀ J₀ I₀ : C} (τ : T ⟶ T₀) [IsFib τ] [IsWeq τ] (δ : T₀ ⟶ J₀) (g₀ : I₀ ⟶ J₀) [IsFib g₀] :
    IsWeq (Fp.base τ δ g₀) :=
  ⟨PathCategory.acyclic_pullback (Fp.isPullback_base τ δ g₀).flip IsFib.out IsWeq.out⟩

section NearPoints

variable {Z : C} {f : B ⟶ Z} [IsFib f] {b : A ⟶ B}

variable (f b) in
/-- The points `(z, u, l)` where `l` is a path from `u` to `b z`. -/
noncomputable abbrev Near : C := Fp b (Pa.t f)

namespace Near

variable (f b) in
/-- The point `z`. -/
noncomputable abbrev pt : Near f b ⟶ A := Fp.fst _ _

variable (f b) in
/-- The point `u`. -/
noncomputable def src : Near f b ⟶ B := Fp.snd _ _ ≫ Pa.s f

variable (f b) in
theorem src_def : Fp.snd b (Pa.t f) ≫ Pa.s f = src f b := rfl

theorem src_base : src f b ≫ f = pt f b ≫ b ≫ f := by
  rw [src, Category.assoc, Pa.s_p, ← Category.assoc, ← Fp.w, Category.assoc]

variable (f b) in
/-- The path `l`. -/
noncomputable def path : Cell f (src f b) (pt f b ≫ b) :=
  (Cell.gen f).res (Fp.snd _ _) (src_def f b) (Fp.w _ _).symm

/-- Every cell that ends at `b` is the path of a section. -/
theorem exists_section_path {x : A ⟶ B} (c : Cell f x b) : ∃ (s : A ⟶ Near f b)
    (h : s ≫ pt f b = 𝟙 A) (h' : s ≫ src f b = x),
      (path f b).res s h' (by rw [← Category.assoc, h, Category.id_comp]) = c := by
  obtain ⟨H, l, l', rfl⟩ := c.exists_res
  refine ⟨Fp.lift (𝟙 A) H (by rw [l', Category.id_comp]), by simp, by simp [src, l], ?_⟩
  rw [path, Cell.res_res]; congr 1; simp

end Near

end NearPoints

theorem Near.src_f (hb : b ≫ f = 𝟙 A) : src f b ≫ f = pt f b := by
  rw [src_base, hb, Category.comp_id]

/-! ### Families of paths -/

section PathFamily

variable {D W V : C} {ω : D ⟶ Fp f f}

/-- A point of the family of paths between two maps is a cell. -/
noncomputable def pathCell (y : W ⟶ Fp ω (Pa.m f)) {u v : W ⟶ B}
    (hu : y ≫ Fp.fst _ _ ≫ ω ≫ Fp.fst _ _ = u) (hv : y ≫ Fp.fst _ _ ≫ ω ≫ Fp.snd _ _ = v) :
    Cell f u v :=
  (Cell.gen f).res (y ≫ Fp.snd _ _)
    (by rw [← hu, ← Pa.m_fst, Category.assoc, ← Fp.w_assoc])
    (by rw [← hv, ← Pa.m_snd, Category.assoc, ← Fp.w_assoc])

theorem res_pathCell (σ : V ⟶ W) (y : W ⟶ Fp ω (Pa.m f)) {u v : W ⟶ B} (hu hv) {u' v' : V ⟶ B}
    (h : σ ≫ u = u') (h' : σ ≫ v = v') : (pathCell y hu hv).res σ h h' =
      pathCell (σ ≫ y) (by rw [Category.assoc, hu, h]) (by rw [Category.assoc, hv, h']) := by
  rw [pathCell, Cell.res_res, pathCell]; congr 1; simp

theorem pathCell_congr {y y' : W ⟶ Fp ω (Pa.m f)} (h : Ho (Fp.fst ω (Pa.m f)) y y') {u v : W ⟶ B}
    (hu hv hu' hv') : pathCell y (u := u) (v := v) hu hv = pathCell y' hu' hv' := by
  have := h.post (p' := Pa.m f) (Fp.snd _ _) ω (Fp.w _ _).symm
  rw [pathCell, pathCell, ← Cell.mk_eq_res, ← Cell.mk_eq_res]
  exact Cell.mk_eq.2 this

theorem ho_of_pathCell {y y' : W ⟶ Fp ω (Pa.m f)} (h : y ≫ Fp.fst _ _ = y' ≫ Fp.fst _ _)
    {u v : W ⟶ B} {hu hv hu' hv'}
    (e : pathCell y (u := u) (v := v) hu hv = pathCell y' hu' hv') :
    Ho (Fp.fst ω (Pa.m f)) y y' := by
  rw [pathCell, pathCell, ← Cell.mk_eq_res, ← Cell.mk_eq_res] at e
  obtain ⟨c⟩ := (Cell.mk_eq.1 e).cell
  exact (Cell.exists_pull (Fp.isPullback ω (Pa.m f)).flip h rfl rfl c).choose.ho

theorem exists_pathCell (δ : W ⟶ D) {u v : W ⟶ B} (hu : δ ≫ ω ≫ Fp.fst _ _ = u)
    (hv : δ ≫ ω ≫ Fp.snd _ _ = v) (c : Cell f u v) : ∃ (y : W ⟶ Fp ω (Pa.m f))
      (h : y ≫ Fp.fst _ _ = δ), pathCell y (by rw [reassoc_of% h, hu]) (by rw [reassoc_of% h, hv]) =
        c := by
  obtain ⟨H, l, l', rfl⟩ := c.exists_res
  refine ⟨Fp.lift δ H (Fp.ext (by simp [hu, l]) (by simp [hv, l'])), by simp, ?_⟩
  rw [pathCell]; congr 1; simp

end PathFamily

/-! ### Transport -/

variable (g f) in
/-- Transport of points of `B` along paths of `A`. -/
structure Transport where
  /-- The point at the end of the path. -/
  map : Fp f (Pa.s g) ⟶ B
  over : map ≫ f = Fp.snd _ _ ≫ Pa.t g
  /-- Transport along the trivial path. -/
  triv : Cell f (𝟙 B) (based g f ≫ map)

variable (g f) in
theorem exists_transport : Nonempty (Transport g f) := by
  obtain ⟨tr, htr, h⟩ := exists_extension (p := f) (based g f) (Fp.snd f (Pa.s g) ≫ Pa.t g) (𝟙 B)
    (by simp)
  obtain ⟨c⟩ := h.symm.cell
  exact ⟨⟨tr, htr, c⟩⟩

variable (g f) in
/-- The points `(z, y)` of a point `(u, y)`. -/
noncomputable def both : Fp (f ≫ g) g ⟶ Fp g g :=
  Fp.lift (Fp.fst _ _ ≫ f) (Fp.snd _ _) (by simp [Fp.w])

variable (g f) in
/-- The space of points `(u, y, v)`. -/
noncomputable abbrev Triple : C := Fp (Fp.snd (f ≫ g) g) f

variable (g f) in
/-- The point `(u, y)`. -/
noncomputable abbrev Triple.pair : Triple g f ⟶ Fp (f ≫ g) g := Fp.fst _ _

variable (g f) in
/-- The space of points `(u, y, v)` with a path from the image of `u` to `y`. -/
noncomputable abbrev TriplePath : C := Fp (Triple.pair g f ≫ both g f) (Pa.m g)

theorem triplePath_s : Fp.snd (Triple.pair g f ≫ both g f) (Pa.m g) ≫ Pa.s g =
    Fp.fst _ _ ≫ Triple.pair g f ≫ Fp.fst _ _ ≫ f := by
  rw [← Pa.m_fst, ← Category.assoc, ← Fp.w]; simp [both]

theorem triplePath_t : Fp.snd (Triple.pair g f ≫ both g f) (Pa.m g) ≫ Pa.t g =
    Fp.fst _ _ ≫ Triple.pair g f ≫ Fp.snd _ _ := by
  rw [← Pa.m_snd, ← Category.assoc, ← Fp.w]; simp [both]

namespace Transport

variable (T : Transport g f)

/-- The points `p_* u` and `v`. -/
noncomputable def ends : TriplePath g f ⟶ Fp f f := Fp.lift
  (Fp.lift (Fp.fst _ _ ≫ Triple.pair g f ≫ Fp.fst _ _) (Fp.snd _ _)
    (by rw [triplePath_s]; simp) ≫ T.map)
  (Fp.fst _ _ ≫ Fp.snd _ _) (by
    rw [Category.assoc, T.over, Fp.lift_snd_assoc, triplePath_t, Category.assoc, ← Fp.w])

@[reassoc] theorem ends_fst : T.ends ≫ Fp.fst _ _ =
    Fp.lift (Fp.fst _ _ ≫ Triple.pair g f ≫ Fp.fst _ _) (Fp.snd _ _)
      (by rw [triplePath_s]; simp) ≫ T.map := Fp.lift_fst _ _ _

@[reassoc] theorem ends_snd : T.ends ≫ Fp.snd _ _ = Fp.fst _ _ ≫ Fp.snd _ _ := Fp.lift_snd _ _ _

variable {W V : C}

/-- The family of paths from `p_* u` to `v`, for the paths `p`. -/
abbrev Family := PiOver (Triple.pair g f ≫ both g f) (Pa.m g) (Fp.fst _ _) (Fp.snd _ _)
  (Fp.fst T.ends (Pa.m f))

variable {T} (S : T.Family)

theorem app_fst (ν : W ⟶ S.E) (p : W ⟶ Pa g) (h) :
    S.app ν p h ≫ Fp.fst _ _ = Fp.lift (ν ≫ S.e) p (by rw [Category.assoc, h]) :=
  Fp.ext (by simpa using S.app₁ ν p h) (by simpa using S.app₂ ν p h)

theorem over_s {ν : W ⟶ S.E} {p : W ⟶ Pa g}
    (h : ν ≫ S.e ≫ Triple.pair g f ≫ both g f = p ≫ Pa.m g) {u : W ⟶ B}
    (hu : ν ≫ S.e ≫ Triple.pair g f ≫ Fp.fst _ _ = u) : u ≫ f = p ≫ Pa.s g := by
  rw [← hu, ← Pa.m_fst, ← reassoc_of% h]; simp [both]

/-- The value at the path `p` of an element of the Pi-type, as a cell. -/
noncomputable def at' (ν : W ⟶ S.E) (p : W ⟶ Pa g)
    (h : ν ≫ S.e ≫ Triple.pair g f ≫ both g f = p ≫ Pa.m g) {u v : W ⟶ B}
    (hu : ν ≫ S.e ≫ Triple.pair g f ≫ Fp.fst _ _ = u) (hv : ν ≫ S.e ≫ Fp.snd _ _ = v) :
    Cell f (Fp.lift u p (over_s S h hu) ≫ T.map) v :=
  pathCell (S.app ν p h) (by
      rw [← Category.assoc, app_fst, ends_fst, ← Category.assoc]
      congr 1; exact Fp.ext (by simpa using hu) (by simp))
    (by rw [← Category.assoc, app_fst, ends_snd]; simpa using hv)

theorem res_at (σ : V ⟶ W) (ν : W ⟶ S.E) (p : W ⟶ Pa g) (h) {u v : W ⟶ B} (hu hv)
    {u' v' : V ⟶ B} {ν' : V ⟶ S.E} {p' : V ⟶ Pa g} (hν : σ ≫ ν = ν') (hp : σ ≫ p = p')
    (h₁ : σ ≫ u = u') (h₂ : σ ≫ v = v') (l : u' ≫ f = p' ≫ Pa.s g)
    (k : σ ≫ Fp.lift u p (over_s S h hu) ≫ T.map = Fp.lift u' p' l ≫ T.map) (k₁) :
    (at' S ν p h (u := u) (v := v) hu hv).res σ k h₂ =
      at' S ν' p' (by rw [← hν, ← hp, Category.assoc, h, Category.assoc]) (u := u') k₁
        (by rw [← hν, Category.assoc, hv, h₂]) := by
  subst hν hp h₁ h₂
  rw [at', res_pathCell, at']
  congr 1
  exact S.comp_app _ _ _ _

/-- **The value is natural** for cells that only fix the points `u` and `y`. -/
theorem at_natural {ν ν' : W ⟶ S.E} (c : Cell (S.e ≫ Triple.pair g f) ν ν') (p : W ⟶ Pa g)
    (h h') {u v v' : W ⟶ B} (hu hu') (hv : ν ≫ S.e ≫ Fp.snd _ _ = v)
    (hv' : ν' ≫ S.e ≫ Fp.snd _ _ = v') (hk : IsOver (S.e ≫ Triple.pair g f) f (S.e ≫ Fp.snd _ _)) :
    at' S ν p h (u := u) hu hv ◇ c.push hk hv hv' = at' S ν' p h' (u := u) hu' hv' := by
  let q := S.e ≫ Triple.pair g f
  let K := Fp (q ≫ both g f) (Pa.m g)
  have hK : Fp.fst (q ≫ both g f) (Pa.m g) ≫ S.e ≫ Triple.pair g f ≫ both g f =
      Fp.snd _ _ ≫ Pa.m g := by rw [← Fp.w]; simp [q]
  let E := at' S (Fp.fst (q ≫ both g f) (Pa.m g)) (Fp.snd _ _) hK rfl rfl
  let y : W ⟶ K := Fp.lift ν p (by simpa [q] using h)
  let y' : W ⟶ K := Fp.lift ν' p (by simpa [q] using h')
  have hy : y ≫ Fp.snd (q ≫ both g f) (Pa.m g) = y' ≫ Fp.snd (q ≫ both g f) (Pa.m g) :=
    (Fp.lift_snd _ _ _).trans (Fp.lift_snd _ _ _).symm
  let k₀ : Fp (both g f) (Pa.m g) ⟶ B := Fp.lift (Fp.fst _ _ ≫ Fp.fst _ _) (Fp.snd _ _)
    (by rw [← Pa.m_fst, ← Category.assoc (Fp.snd _ _), ← Fp.w]; simp [both]) ≫ T.map
  let k : K ⟶ B := Fp.lift (Fp.fst _ _ ≫ S.e ≫ Triple.pair g f ≫ Fp.fst _ _) (Fp.snd _ _)
    (over_s S hK rfl) ≫ T.map
  have ek : k = Fp.base q (both g f) (Pa.m g) ≫ k₀ := by
    simp only [k, k₀, ← Category.assoc]; congr 1
    exact Fp.ext (by simp [q]) (by simp)
  have hk₁ : IsOver (Fp.base q (both g f) (Pa.m g)) f k := ⟨k₀ ≫ f,
    (congrArg (· ≫ f) ek).trans (Category.assoc _ _ _)⟩
  have hk₂ : IsOver (Fp.base q (both g f) (Pa.m g)) f (Fp.fst _ _ ≫ S.e ≫ Fp.snd _ _) := by
    obtain ⟨m, hm⟩ := hk
    exact ⟨Fp.fst _ _ ≫ m, by
      simp only [Category.assoc] at hm ⊢; rw [hm]; simp [q]⟩
  have l : y ≫ k = Fp.lift u p (over_s S h hu) ≫ T.map := by
    simp only [k, ← Category.assoc]; congr 1
    exact Fp.ext (by simpa [y] using hu) (by simp [y])
  have l' : y' ≫ k = Fp.lift u p (over_s S h hu) ≫ T.map := by
    simp only [k, ← Category.assoc]; congr 1
    exact Fp.ext (by simpa [y'] using hu') (by simp [y'])
  have := Cell.naturality hk₁ hk₂ E (c.pair (both g f) (Pa.m g) (y := y) (y' := y')
    (Fp.lift_fst _ _ _) (Fp.lift_fst _ _ _) hy) l l'
    (z := v) (z' := v') (by simpa [y] using hv) (by simpa [y'] using hv')
  rw [Cell.push_const hk₁ ek, Cell.refl_trans, res_at S y _ _ hK rfl rfl (Fp.lift_fst _ _ _)
    (Fp.lift_snd _ _ _) (by simpa [y] using hu) (by simpa [y] using hv) _ _ (by simpa using hu),
    res_at S y' _ _ hK rfl rfl (Fp.lift_fst _ _ _)
    (Fp.lift_snd _ _ _) (by simpa [y'] using hu') (by simpa [y'] using hv') _ _
    (by simpa using hu')] at this
  have e := Cell.push_push (Cell.isOver_fst (τ := q) (δ := both g f) (g₀ := Pa.m g)) hk
    (c.pair (both g f) (Pa.m g) (y := y) (y' := y') (Fp.lift_fst _ _ _) (Fp.lift_fst _ _ _) hy)
    (Fp.lift_fst _ _ _) (Fp.lift_fst _ _ _) hv hv' hk₂
  rw [Cell.push_pair] at e
  rw [this, e]

/-- The cell from `u` to its transport along the trivial path. -/
noncomputable def triv' (T : Transport g f) (u : W ⟶ B) :
    Cell f u (Fp.lift u (u ≫ f ≫ Pa.r g) (by simp) ≫ T.map) :=
  T.triv.res u (Category.comp_id _) (by
    rw [← Category.assoc]; congr 1; exact Fp.ext (by simp) (by simp))

theorem res_triv (T : Transport g f) (σ : V ⟶ W) (u : W ⟶ B) {u' : V ⟶ B} (h : σ ≫ u = u') (h') :
    (T.triv' u).res σ h h' = T.triv' u' := by
  subst h; rw [triv', Cell.res_res, triv']

theorem refl_cond {ν : W ⟶ S.E} {u : W ⟶ B} (hu : ν ≫ S.e ≫ Triple.pair g f ≫ Fp.fst _ _ = u)
    (h : ν ≫ S.e ≫ Triple.pair g f ≫ Fp.snd _ _ = u ≫ f) :
    ν ≫ S.e ≫ Triple.pair g f ≫ both g f = (u ≫ f ≫ Pa.r g) ≫ Pa.m g := by
  refine Fp.ext ?_ ?_
  · simp [both, ← hu]
  · simpa [both] using h

/-- The identification of `v` with `u`. -/
noncomputable def tag (ν : W ⟶ S.E) {u v : W ⟶ B}
    (hu : ν ≫ S.e ≫ Triple.pair g f ≫ Fp.fst _ _ = u) (hv : ν ≫ S.e ≫ Fp.snd _ _ = v)
    (h : ν ≫ S.e ≫ Triple.pair g f ≫ Fp.snd _ _ = u ≫ f) : Cell f u v :=
  T.triv' u ◇ at' S ν (u ≫ f ≫ Pa.r g) (refl_cond S hu h) hu hv

end Transport

variable (g f b) in
/-- A family over the points `(u, y)` with `u` in `B` and `y` in `A`, whose elements are points `v`
of `B` over `y` that are identified with `u` where `y` is the image of `u`. -/
structure Tagged where
  /-- The family. -/
  N : C
  /-- The projection. -/
  q : N ⟶ Fp (f ≫ g) g
  fib : IsFib q
  /-- The point `v`. -/
  val : N ⟶ B
  val_f : val ≫ f = q ≫ Fp.snd _ _
  /-- The identification of `v` with `u`. -/
  tag {W : C} (ν : W ⟶ N) {u v : W ⟶ B} (hu : ν ≫ q ≫ Fp.fst _ _ = u) (hv : ν ≫ val = v)
    (h : ν ≫ q ≫ Fp.snd _ _ = u ≫ f) : Cell f u v
  tag_natural {W : C} {ν ν' : W ⟶ N} (c : Cell q ν ν') (hk : IsOver q f val)
    {u v v' : W ⟶ B}
    (hu : ν ≫ q ≫ Fp.fst _ _ = u) (hu' : ν' ≫ q ≫ Fp.fst _ _ = u) (hv : ν ≫ val = v)
    (hv' : ν' ≫ val = v') (h : ν ≫ q ≫ Fp.snd _ _ = u ≫ f) (h' : ν' ≫ q ≫ Fp.snd _ _ = u ≫ f) :
    tag ν hu hv h ◇ c.push hk hv hv' = tag ν' hu' hv' h'
  /-- The section `b`, tagged by a path from `u` to `b z`. -/
  sec : Fp (Near.pt f b ≫ g) g ⟶ N
  sec_fst : sec ≫ q ≫ Fp.fst _ _ = Fp.fst _ _ ≫ Near.src f b
  sec_snd : sec ≫ q ≫ Fp.snd _ _ = Fp.snd _ _
  sec_val : sec ≫ val = Fp.snd _ _ ≫ b
  tag_sec {s : A ⟶ Near f b} {u : A ⟶ B} (h : s ≫ Near.pt f b = 𝟙 A) (h' : s ≫ Near.src f b = u)
    (l l₁ l₃) (l₂ : (Fp.lift s (𝟙 A) l ≫ sec) ≫ val = b) (l₄ : s ≫ Near.pt f b ≫ b = b) :
    tag (Fp.lift s (𝟙 A) l ≫ sec) l₁ l₂ l₃ = (Near.path f b).res s h' l₄
  rigid {s s' : A ⟶ Near f b} (h : s ≫ Near.pt f b = 𝟙 A) (h' : s' ≫ Near.pt f b = 𝟙 A)
    (hu : s ≫ Near.src f b = s' ≫ Near.src f b) (l l') :
    Ho q (Fp.lift (Fp.fst g g ≫ s) (Fp.snd g g) l ≫ sec)
      (Fp.lift (Fp.fst g g ≫ s') (Fp.snd g g) l' ≫ sec)

attribute [instance] Tagged.fib

/-- **Tagged families exist**, by one homotopy Pi-type along the paths of `A`. -/
theorem HasPi.tagged (hC : HasPi C) (hb : b ≫ f = 𝟙 A) : Nonempty (Tagged g f b) := by
  obtain ⟨T⟩ := exists_transport g f
  have sq := Fp.isPullback (Triple.pair g f ≫ both g f) (Pa.m g)
  obtain ⟨S⟩ := hC.piOver sq (Fp.fst T.ends (Pa.m f))
  have val_f : (S.e ≫ Fp.snd _ _) ≫ f = (S.e ≫ Triple.pair g f) ≫ Fp.snd _ _ := by
    simp [Fp.w]
  -- the section, as a family over the paths from `z` to `y`
  let δ : Fp (Near.pt f b ≫ g) g ⟶ Fp g g := Fp.base (Near.pt f b) g g
  let d : Fp (Near.pt f b ≫ g) g ⟶ Triple g f := Fp.lift
    (Fp.lift (Fp.fst _ _ ≫ Near.src f b) (Fp.snd _ _)
      (by rw [Category.assoc, ← Category.assoc _ f, Near.src_f hb, Fp.w]))
    (Fp.snd _ _ ≫ b) (by simp [hb])
  have hδ : d ≫ Triple.pair g f ≫ both g f = δ :=
    Fp.ext (by simp [d, δ, both, Near.src_f hb]) (by simp [d, δ, both])
  let w : Near f b ⟶ Fp δ (Pa.m g) := Fp.lift (Fp.lift (𝟙 _) (Near.pt f b) (by simp))
    (Near.pt f b ≫ Pa.r g) (Fp.ext (by simp [δ]) (by simp [δ]))
  have : IsWeq w := by
    refine isWeq_of_comp_right w (Fp.snd δ (Pa.m g)) ?_
    rw [Fp.lift_snd]; infer_instance
  let dd : Fp δ (Pa.m g) ⟶ TriplePath g f := Fp.lift (Fp.fst _ _ ≫ d) (Fp.snd _ _)
    (by rw [Category.assoc, hδ, Fp.w])
  have w₁ : w ≫ dd ≫ T.ends ≫ Fp.fst _ _ =
      Fp.lift (Near.src f b) (Near.src f b ≫ f ≫ Pa.r g) (by simp) ≫ T.map := by
    rw [T.ends_fst]; simp only [← Category.assoc]; congr 1
    exact Fp.ext (by simp [w, dd, d]) (by simp [w, dd, d, ← Near.src_f hb])
  have w₂ : w ≫ dd ≫ T.ends ≫ Fp.snd _ _ = Near.pt f b ≫ b := by
    rw [T.ends_snd]; simp [w, dd, d]
  obtain ⟨X, hX⟩ := Cell.exists_weq (p := f) w (x := dd ≫ T.ends ≫ Fp.fst _ _)
    (x' := dd ≫ T.ends ≫ Fp.snd _ _) (by simp [Fp.w]) w₁ w₂
    ((T.triv' (Near.src f b)).symm ◇ Near.path f b)
  obtain ⟨x, hx, hxX⟩ := exists_pathCell dd rfl rfl X
  obtain ⟨sec, hsec, ⟨β⟩⟩ := S.exists_app d hδ x (by rw [reassoc_of% hx]; simp [dd])
    (by rw [reassoc_of% hx]; simp [dd])
  -- the value of the section
  have value : ∀ {W : C} (t : W ⟶ Fp (Near.pt f b ≫ g) g) (p : W ⟶ Pa g) (h : t ≫ δ = p ≫ Pa.m g)
      {u v : W ⟶ B} (c hu hv k₁) (k₂ : Fp.lift t p h ≫ dd ≫ T.ends ≫ Fp.snd _ _ = v),
      Transport.at' S (t ≫ sec) p c (u := u) (v := v) hu hv = X.res (Fp.lift t p h) k₁ k₂ := by
    intro W t p h u v c hu hv k₁ k₂
    have e : ∀ hu hv, pathCell (S.app (Fp.fst δ (Pa.m g) ≫ sec) (Fp.snd _ _)
        (by rw [Category.assoc, reassoc_of% hsec, hδ, Fp.w])) hu hv = X := fun hu hv => by
      rw [← hxX]; exact pathCell_congr β.ho _ _ _ _
    rw [← e (by rw [← Category.assoc, Transport.app_fst]; congr 1
                exact Fp.ext (by simp [dd, hsec]) (by simp [dd]))
      (by rw [← Category.assoc, Transport.app_fst]; congr 1
          exact Fp.ext (by simp [dd, hsec]) (by simp [dd])), res_pathCell, Transport.at']
    congr 1
    rw [S.comp_app]
    exact S.app_congr (by simp) (by simp) _
  have sec_fst : sec ≫ (S.e ≫ Triple.pair g f) ≫ Fp.fst _ _ = Fp.fst _ _ ≫ Near.src f b := by
    simp only [Category.assoc]; rw [reassoc_of% hsec]; simp [d]
  have sec_snd : sec ≫ (S.e ≫ Triple.pair g f) ≫ Fp.snd _ _ = Fp.snd _ _ := by
    simp only [Category.assoc]; rw [reassoc_of% hsec]; simp [d]
  have sec_val : sec ≫ S.e ≫ Fp.snd _ _ = Fp.snd _ _ ≫ b := by
    rw [reassoc_of% hsec]; simp [d]
  -- the value of the section where `y` is the image of `u`
  have value_diag : ∀ (s : A ⟶ Near f b) (h : s ≫ Near.pt f b = 𝟙 A) {u : A ⟶ B}
      (hu : s ≫ Near.src f b = u) (l) {η : A ⟶ S.E} (hη : η = Fp.lift s (𝟙 A) l ≫ sec) (c hu')
      (hv' : η ≫ S.e ≫ Fp.snd _ _ = b) (k : s ≫ Near.pt f b ≫ b = b),
      Transport.at' S η (u ≫ f ≫ Pa.r g) c (u := u) hu' hv' =
        (T.triv' u).symm ◇ (Near.path f b).res s hu k := by
    intro s h u hu l η hη c hu' hv' k
    subst hη
    have uf : u ≫ f = 𝟙 A := by rw [← hu, Category.assoc, Near.src_f hb, h]
    have e : Fp.lift (Fp.lift s (𝟙 A) l) (u ≫ f ≫ Pa.r g) (Fp.ext (by simp [δ, h, reassoc_of% uf])
        (by simp [δ, reassoc_of% uf])) = s ≫ w :=
      Fp.ext (Fp.ext (by simp [w]) (by simp [w, h])) (by simp [w, reassoc_of% uf, reassoc_of% h])
    have k₁ : (s ≫ w) ≫ dd ≫ T.ends ≫ Fp.fst _ _ =
        Fp.lift u (u ≫ f ≫ Pa.r g) (by simp) ≫ T.map := by
      rw [Category.assoc, w₁, ← Category.assoc]; congr 1
      exact Fp.ext (by simp [hu]) (by simp [reassoc_of% hu])
    have k₂ : (s ≫ w) ≫ dd ≫ T.ends ≫ Fp.snd _ _ = b := by rw [Category.assoc, w₂, k]
    rw [value _ _ (Fp.ext (by simp [δ, h, reassoc_of% uf]) (by simp [δ, reassoc_of% uf])) _ _ _
      (by rw [e]; exact k₁) (by rw [e]; exact k₂)]
    have : X.res (s ≫ w) k₁ k₂ = (X.res w w₁ w₂).res s (by rw [← w₁, ← Category.assoc, k₁]) k := by
      rw [Cell.res_res]
    rw [hX, Cell.res_trans _ _ _ _ hu, Cell.res_symm, Transport.res_triv T s _ hu] at this
    rw [← this]; congr 1
  refine ⟨{
    N := S.E, q := S.e ≫ Triple.pair g f, fib := inferInstance, val := S.e ≫ Fp.snd _ _
    val_f := val_f
    tag := fun {W} ν {u v} hu hv h => Transport.tag S ν (by simpa using hu) hv (by simpa using h)
    tag_natural := ?_
    sec := sec, sec_fst := sec_fst, sec_snd := sec_snd, sec_val := sec_val
    tag_sec := ?_, rigid := ?_ }⟩
  · intro W ν ν' c hk u v v' hu hu' hv hv' h h'
    rw [Transport.tag, Transport.tag, Cell.trans_assoc]
    exact congrArg (Cell.trans _) (Transport.at_natural S c _ _ _ _ _ hv hv' hk)
  · intro s u h h' l l₁ l₃ l₂ l₄
    rw [Transport.tag, value_diag s h h' _ rfl _ _ _ l₄, Cell.trans_symm_cancel]
  · intro s s' h h' hu l l'
    let u := s ≫ Near.src f b
    have uf : u ≫ f = 𝟙 A := by simp only [u]; rw [Category.assoc, Near.src_f hb, h]
    have k : s ≫ Near.pt f b ≫ b = b := by rw [reassoc_of% h]
    have k' : s' ≫ Near.pt f b ≫ b = b := by rw [reassoc_of% h']
    let hh : Cell f b b := ((Near.path f b).res s rfl k).symm ◇ (Near.path f b).res s' hu.symm k'
    let ν : Fp g g ⟶ S.E := Fp.lift (Fp.fst g g ≫ s) (Fp.snd g g) l ≫ sec
    let ν' : Fp g g ⟶ S.E := Fp.lift (Fp.fst g g ≫ s') (Fp.snd g g) l' ≫ sec
    let y₀ : Fp g g ⟶ Triple g f := Fp.lift (Fp.fst g g ≫ s) (Fp.snd g g) l ≫ d
    have hν : ν ≫ S.e = y₀ := by simp only [ν, y₀, Category.assoc, hsec]
    have hν' : ν' ≫ S.e = y₀ := by
      simp only [ν', y₀, Category.assoc, hsec]
      exact Fp.ext (Fp.ext (by simp [d, hu]) (by simp [d])) (by simp [d])
    have y₂ : y₀ ≫ Fp.snd _ _ = Fp.snd g g ≫ b := by simp [y₀, d]
    -- move along the cell between the two paths
    obtain ⟨c, hc⟩ := Cell.exists_pull (Fp.isPullback (Fp.snd (f ≫ g) g) f).flip (y := y₀)
      (y' := y₀) rfl y₂ y₂ (hh.res (Fp.snd g g) rfl rfl)
    obtain ⟨ν'', hν'', D, hD⟩ := Cell.exists_lift_path S.e ν hν c
    have hk : IsOver (S.e ≫ Triple.pair g f) f (S.e ≫ Fp.snd _ _) := ⟨Fp.snd _ _, val_f⟩
    have v₁ : ν ≫ S.e ≫ Fp.snd _ _ = Fp.snd g g ≫ b := by rw [reassoc_of% hν, y₂]
    have v₂ : ν'' ≫ S.e ≫ Fp.snd _ _ = Fp.snd g g ≫ b := by rw [reassoc_of% hν'', y₂]
    have v₃ : ν' ≫ S.e ≫ Fp.snd _ _ = Fp.snd g g ≫ b := by rw [reassoc_of% hν', y₂]
    have hD' : D.push hk v₁ v₂ = hh.res (Fp.snd g g) rfl rfl := by
      rw [← hc, ← hD, Cell.push_push]
    have hyδ : y₀ ≫ Triple.pair g f ≫ both g f = 𝟙 _ := by
      simp only [y₀, Category.assoc, hδ]
      exact Fp.ext (by simp [δ, h]) (by simp [δ])
    have key : Ho S.e ν'' ν' := by
      have hd : ∀ {η : Fp g g ⟶ S.E}, η ≫ S.e = y₀ →
          η ≫ S.e ≫ Triple.pair g f ≫ both g f = 𝟙 _ := by
        intro η hη; rw [reassoc_of% hη, hyδ]
      have hq : ∀ {η : Fp g g ⟶ S.E}, η ≫ S.e = y₀ →
          η ≫ S.e ≫ Triple.pair g f ≫ Fp.fst _ _ = Fp.fst g g ≫ u := by
        intro η hη; rw [reassoc_of% hη]; simp [y₀, d, u]
      -- the points `(z, z)` with the trivial path
      let diag : A ⟶ Fp g g := Fp.lift (𝟙 A) (𝟙 A) rfl
      let w' : A ⟶ Fp (𝟙 (Fp g g)) (Pa.m g) := Fp.lift diag (u ≫ f ≫ Pa.r g)
        (by rw [Category.comp_id, reassoc_of% uf, Pa.r_m])
      have : IsWeq w' := by
        have : IsWeq (𝟙 (Fp g g)) := inferInstance
        refine isWeq_of_comp_right w' (Fp.snd (𝟙 (Fp g g)) (Pa.m g)) ?_
        rw [Fp.lift_snd, reassoc_of% uf]; infer_instance
      have c₀ : ∀ {η : Fp g g ⟶ S.E} (hη : η ≫ S.e = y₀), (Fp.fst (𝟙 _) (Pa.m g) ≫ η) ≫ S.e ≫
          Triple.pair g f ≫ both g f = Fp.snd (𝟙 _) (Pa.m g) ≫ Pa.m g := by
        intro η hη; rw [Category.assoc, hd hη, Fp.w]
      have hv₀ : ∀ {η : Fp g g ⟶ S.E}, η ≫ S.e = y₀ →
          (Fp.fst (𝟙 _) (Pa.m g) ≫ η) ≫ S.e ≫ Fp.snd _ _ = Fp.fst _ _ ≫ Fp.snd g g ≫ b := by
        intro η hη; rw [Category.assoc, reassoc_of% hη, y₂]
      have l₂ : w' ≫ Fp.fst _ _ ≫ Fp.snd g g ≫ b = b := by simp [w', diag]
      have hu₀ : (Fp.fst (𝟙 _) (Pa.m g) ≫ Fp.fst g g ≫ u) ≫ f = Fp.snd (𝟙 _) (Pa.m g) ≫ Pa.s g := by
        rw [← Pa.m_fst, ← Category.assoc (Fp.snd _ _), ← Fp.w]; simp [uf]
      have l₁ : w' ≫ Fp.lift (Fp.fst _ _ ≫ Fp.fst g g ≫ u) (Fp.snd _ _) hu₀ ≫ T.map =
          Fp.lift u (u ≫ f ≫ Pa.r g) (by simp) ≫ T.map := by
        rw [← Category.assoc]; congr 1; exact Fp.ext (by simp [w', diag]) (by simp [w'])
      have e₁ : diag ≫ ν = Fp.lift s (𝟙 A) (by rw [reassoc_of% h, Category.id_comp]) ≫ sec := by
        simp only [ν, ← Category.assoc]; congr 1; exact Fp.ext (by simp [diag]) (by simp [diag])
      have e₂ : diag ≫ ν' = Fp.lift s' (𝟙 A) (by rw [reassoc_of% h', Category.id_comp]) ≫ sec := by
        simp only [ν', ← Category.assoc]; congr 1; exact Fp.ext (by simp [diag]) (by simp [diag])
      have cond : ∀ {η : Fp g g ⟶ S.E}, η ≫ S.e = y₀ → (diag ≫ η) ≫ S.e ≫ Triple.pair g f ≫
          both g f = (u ≫ f ≫ Pa.r g) ≫ Pa.m g := by
        intro η hη
        rw [Category.assoc, hd hη, Category.comp_id, reassoc_of% uf, Pa.r_m]
      have condu : ∀ {η : Fp g g ⟶ S.E}, η ≫ S.e = y₀ → (diag ≫ η) ≫ S.e ≫ Triple.pair g f ≫
          Fp.fst _ _ = u := by
        intro η hη; rw [Category.assoc, hq hη]; simp [diag]
      have condv : ∀ {η : Fp g g ⟶ S.E}, η ≫ S.e = y₀ → (diag ≫ η) ≫ S.e ≫ Fp.snd _ _ = b := by
        intro η hη; rw [Category.assoc, reassoc_of% hη, y₂]; simp [diag]
      have at₁ : Transport.at' S (diag ≫ ν) (u ≫ f ≫ Pa.r g) (cond hν) (condu hν) (condv hν) =
          (T.triv' u).symm ◇ (Near.path f b).res s rfl k :=
        value_diag s h rfl _ e₁ _ _ _ k
      have at₂ : Transport.at' S (diag ≫ ν') (u ≫ f ≫ Pa.r g) (cond hν') (condu hν') (condv hν') =
          (T.triv' u).symm ◇ (Near.path f b).res s' hu.symm k' :=
        value_diag s' h' hu.symm _ e₂ _ _ _ k'
      have at₃ := Transport.at_natural S (D.res diag rfl rfl) (u ≫ f ≫ Pa.r g) (cond hν) (cond hν'')
        (condu hν) (condu hν'') (condv hν) (condv hν'') hk
      have pD : (D.res diag rfl rfl).push hk (condv hν) (condv hν'') = hh := by
        have := congrArg (fun c => c.res diag (y := b) (y' := b) (by simp [diag])
          (by simp [diag])) hD'
        rw [Cell.res_push _ _ _ rfl rfl, Cell.res_res] at this
        simpa [diag] using this
      rw [pD, at₁, Cell.trans_assoc, Cell.trans_symm_cancel, ← at₂] at at₃
      have e : Transport.at' S (Fp.fst _ _ ≫ ν'') (Fp.snd _ _) (c₀ hν'')
          (u := Fp.fst _ _ ≫ Fp.fst g g ≫ u) (by rw [Category.assoc, hq hν'']) (hv₀ hν'') =
          Transport.at' S (Fp.fst _ _ ≫ ν') (Fp.snd _ _) (c₀ hν')
            (by rw [Category.assoc, hq hν']) (hv₀ hν') := by
        refine Cell.ext_weq' w' l₁ l₂ ?_
        rw [Transport.res_at S w' _ _ _ _ _ (ν' := diag ≫ ν'') (by simp [w']) (Fp.lift_snd _ _ _)
            (by simp [w', diag]) l₂ _ l₁ (condu hν''),
          Transport.res_at S w' _ _ _ _ _ (ν' := diag ≫ ν') (by simp [w']) (Fp.lift_snd _ _ _)
            (by simp [w', diag]) l₂ _ l₁ (condu hν'), at₃]
      refine (S.exists_cell (δ := 𝟙 _) (hd hν'') (hν''.trans hν'.symm) ?_).some.ho
      refine (ho_of_pathCell ?_ e).cell.some
      rw [Transport.app_fst, Transport.app_fst]
      exact Fp.ext (by simp [hν'', hν']) (by simp)
    obtain ⟨E⟩ := key.cell
    exact (D ◇ E.weaken _).ho

end Local

end ComputationalPaths.PathCategories
