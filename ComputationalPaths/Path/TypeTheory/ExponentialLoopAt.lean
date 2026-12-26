/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.SliceExponentials
import ComputationalPaths.Path.TypeTheory.PiLoops

/-!
# A loop of functions with a given value at one point

The first step of `SliceExponentialsStrong.lean`.  Let `P` be an ordinary homotopy exponential of
fibrations `g : A ⟶ J` and `t : Y ⟶ J` over `J`, and `a` a point of it with the values `b y`.  For
every loop `h` of `b` there is a family `R` of loops of `a`, one for each `z` in `A`, such that the
value of `R z` at `z` is `h z`, up to conjugation with a cell that does not depend on `h`
(`ExpOver.exists_conj_loop`).  `PiLoopAt.lean` proves the same for dependent functions.  Here only
exponentials over objects are used, no other Pi-types.

* `Tags g t` is the exponential, over the points `(z, u, y, v)`, of the paths `z ⇒ y` and the paths
  `u ⇒ v`.  So an element has a *tag* `u ⇒ v` for each `p : z ⇒ y`.  Every family of paths is a tag
  (`Tags.exists_tag`), and points with the same tags are homotopic (`Tags.exists_cell_of_tag`).
* For each `(z, u)` with a path `l` from `u` to `b z`, consider the function that sends `y` to
  `(y, b y)` with the tag `l · b p` at `p : z ⇒ y`.  The functions for `(b z, refl)` and
  `(b z, h z)` are homotopic, because `h z · b p = b p · h y`.
* The points `(z, u, l)` are contractible over `A`, which gives a second path between these two
  functions.  The two paths together give a loop of `a` (`ExpOver.exists_conj_value`).
* A path between functions into the tagged points may move `y` along a loop `q z`.  By
  `Tags.tag_move`, its value at `y = z` is then `h z · b (q z)`.  The second factor is the value of
  another loop, by `ExpOver.exists_conj_value` for the map `(y, v) ↦ b y`.  It commutes with every
  loop of `b`, so it can be divided out.
-/

namespace ComputationalPaths.PathCategories

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [PathCategory C]

/-! ## Families with tags -/

section Quad

variable {J A Y : C} (g : A ⟶ J) [IsFib g] (t : Y ⟶ J) [IsFib t]

/-- The base point of a pair `(z, u)`. -/
noncomputable abbrev pairBase : Fp g t ⟶ J := Fp.fst g t ≫ g

/-- The points `((z, u), (y, v))`, with `z` and `y` in `A` and `u` and `v` in `Y`. -/
noncomputable abbrev Quad : C := Fp (pairBase g t) (pairBase g t)

namespace Quad

/-- The points `z` and `y`. -/
noncomputable def args : Quad g t ⟶ Fp g g :=
  Fp.lift (Fp.fst _ _ ≫ Fp.fst _ _) (Fp.snd _ _ ≫ Fp.fst _ _)
    (by simpa only [Category.assoc] using Fp.w (pairBase g t) (pairBase g t))

/-- The points `u` and `v`. -/
noncomputable def vals : Quad g t ⟶ Fp t t :=
  Fp.lift (Fp.fst _ _ ≫ Fp.snd _ _) (Fp.snd _ _ ≫ Fp.snd _ _)
    (by simpa only [Category.assoc, Fp.w] using Fp.w (pairBase g t) (pairBase g t))

@[reassoc (attr := simp)] theorem args_fst :
    args g t ≫ Fp.fst _ _ = Fp.fst _ _ ≫ Fp.fst _ _ := Fp.lift_fst _ _ _

@[reassoc (attr := simp)] theorem args_snd :
    args g t ≫ Fp.snd _ _ = Fp.snd _ _ ≫ Fp.fst _ _ := Fp.lift_snd _ _ _

@[reassoc (attr := simp)] theorem vals_fst :
    vals g t ≫ Fp.fst _ _ = Fp.fst _ _ ≫ Fp.snd _ _ := Fp.lift_fst _ _ _

@[reassoc (attr := simp)] theorem vals_snd :
    vals g t ≫ Fp.snd _ _ = Fp.snd _ _ ≫ Fp.snd _ _ := Fp.lift_snd _ _ _

end Quad

/-- The family over the points `((z, u), (y, v))` of the functions from the paths `z ⇒ y` to the
paths `u ⇒ v`. -/
abbrev Tags := ExpOver (Quad.args g t) (Pa.m g) (Quad.vals g t) (Pa.m t)

variable {g t}

namespace Tags

variable (N : Tags g t) {W V : C}

/-- The point `(z, u)`. -/
noncomputable abbrev pt : N.E ⟶ Fp g t := N.e ≫ Fp.fst _ _

/-- The point `y`. -/
noncomputable abbrev arg : N.E ⟶ A := N.e ≫ Fp.snd _ _ ≫ Fp.fst _ _

/-- The point `v`. -/
noncomputable abbrev val : N.E ⟶ Y := N.e ≫ Fp.snd _ _ ≫ Fp.snd _ _

theorem arg_g : N.arg ≫ g = N.pt ≫ pairBase g t := by
  simpa only [Category.assoc] using
    congrArg (N.e ≫ ·) (Fp.w (pairBase g t) (pairBase g t)).symm

theorem val_t : N.val ≫ t = N.pt ≫ pairBase g t := by
  simpa only [Category.assoc, Fp.w] using
    congrArg (N.e ≫ ·) (Fp.w (pairBase g t) (pairBase g t)).symm

theorem isOver_arg : IsOver N.pt g N.arg := ⟨_, N.arg_g⟩

theorem isOver_val : IsOver N.pt t N.val := ⟨_, N.val_t⟩

theorem cond {ν : W ⟶ N.E} {p : W ⟶ Pa g} (h : ν ≫ N.pt ≫ Fp.fst _ _ = p ≫ Pa.s g)
    (h' : ν ≫ N.arg = p ≫ Pa.t g) : ν ≫ N.e ≫ Quad.args g t = p ≫ Pa.m g :=
  Fp.ext (by simpa using h) (by simpa using h')

/-- The tag of a point at the path `p`, as a cell. -/
noncomputable def tag (ν : W ⟶ N.E) (p : W ⟶ Pa g) (h : ν ≫ N.pt ≫ Fp.fst _ _ = p ≫ Pa.s g)
    (h' : ν ≫ N.arg = p ≫ Pa.t g) {u v : W ⟶ Y} (hu : ν ≫ N.pt ≫ Fp.snd _ _ = u)
    (hv : ν ≫ N.val = v) : Cell t u v :=
  Cell.mk (N.app ν p (N.cond h h'))
    (by rw [← Pa.m_fst, ← Category.assoc, N.app_t, ← hu]; simp)
    (by rw [← Pa.m_snd, ← Category.assoc, N.app_t, ← hv]; simp)

theorem res_tag (σ : V ⟶ W) (ν : W ⟶ N.E) (p : W ⟶ Pa g) (h h') {u v : W ⟶ Y} (hu hv)
    {u' v' : V ⟶ Y} {ν' : V ⟶ N.E} {p' : V ⟶ Pa g} (hν : σ ≫ ν = ν') (hp : σ ≫ p = p')
    (l : σ ≫ u = u') (l' : σ ≫ v = v') (k k' ku kv) :
    (N.tag ν p h h' (u := u) (v := v) hu hv).res σ l l' = N.tag ν' p' k k' ku kv := by
  subst hν hp
  rw [tag, Cell.res_mk]
  exact Cell.mk_congr (N.comp_app _ _ _ _) _ _

/-- The tag only depends on the class of the path. -/
theorem tag_congr (ν : W ⟶ N.E) {p p' : W ⟶ Pa g} (c : Ho (Pa.m g) p p') (h h' k k')
    {u v : W ⟶ Y} (hu hv) : N.tag ν p h h' (u := u) (v := v) hu hv = N.tag ν p' k k' hu hv := by
  obtain ⟨c⟩ := c.cell
  refine Cell.mk_eq.2 ?_
  exact (Cell.pull (Fp.isPullback (N.e ≫ Quad.args g t) (Pa.m g)).flip (by simp)
    (Fp.lift_snd _ _ (N.cond h h')) (Fp.lift_snd _ _ (N.cond k k')) c).ho.post N.ev _ N.ev_t

/-- **How a tag changes along a cell** that fixes `(z, u)` and moves `y` and `v`. -/
theorem tag_move {ν ν' : W ⟶ N.E} (ω : Cell N.pt ν ν') {p p' : W ⟶ Pa g} (h h' k k')
    {z y y' : W ⟶ A} (hz : p ≫ Pa.s g = z) (hy : p ≫ Pa.t g = y) (hz' : p' ≫ Pa.s g = z)
    (hy' : p' ≫ Pa.t g = y') (l : ν ≫ N.arg = y) (l' : ν' ≫ N.arg = y')
    (e : Cell.mk p hz hy ◇ ω.push N.isOver_arg l l' = Cell.mk p' hz' hy')
    {u v v' : W ⟶ Y} (hu : ν ≫ N.pt ≫ Fp.snd _ _ = u) (hu' : ν' ≫ N.pt ≫ Fp.snd _ _ = u)
    (hv : ν ≫ N.val = v) (hv' : ν' ≫ N.val = v') :
    N.tag ν p h h' hu hv ◇ ω.push N.isOver_val hv hv' = N.tag ν' p' k k' hu' hv' := by
  let κ := N.e ≫ Quad.args g t
  let Θ := Fp κ (Pa.m g)
  let π : Θ ⟶ N.E := Fp.fst _ _
  let q : Θ ⟶ Pa g := Fp.snd _ _
  have cs : π ≫ N.pt ≫ Fp.fst _ _ = q ≫ Pa.s g := by
    have := congrArg (· ≫ Fp.fst _ _) (Fp.w κ (Pa.m g)); simpa [κ] using this
  have ct : π ≫ N.arg = q ≫ Pa.t g := by
    have := congrArg (· ≫ Fp.snd _ _) (Fp.w κ (Pa.m g)); simpa [κ] using this
  let θ : W ⟶ Θ := Fp.lift ν p (N.cond h h')
  obtain ⟨θ', hθ', Ω, hΩ⟩ := Cell.exists_lift_path π θ (Fp.lift_fst _ _ _) ω
  let p'' := θ' ≫ q
  -- the four corners of `Θ`
  have o₁ : IsOver (π ≫ N.pt) g (π ≫ N.pt ≫ Fp.fst _ _) := ⟨pairBase g t, by simp⟩
  have o₂ : IsOver (π ≫ N.pt) g (π ≫ N.arg) := ⟨pairBase g t, by
    rw [Category.assoc, N.arg_g]; simp⟩
  have o₃ : IsOver (π ≫ N.pt) t (π ≫ N.pt ≫ Fp.snd _ _) := ⟨pairBase g t, by simp [Fp.w]⟩
  have o₄ : IsOver (π ≫ N.pt) t (π ≫ N.val) := ⟨pairBase g t, by
    rw [Category.assoc, N.val_t]; simp⟩
  have w₁ : θ ≫ π ≫ N.pt ≫ Fp.fst _ _ = z := by
    rw [cs, ← hz]; simp [θ, q]
  have w₂ : θ ≫ π ≫ N.arg = y := by rw [ct, ← hy]; simp [θ, q]
  have ww : ν ≫ N.pt = ν' ≫ N.pt := ω.over
  have w₃ : θ' ≫ π ≫ N.pt ≫ Fp.fst _ _ = z := by
    rw [reassoc_of% hθ', ← Category.assoc, ← ww, Category.assoc, h, hz]
  have w₄ : θ' ≫ π ≫ N.arg = y' := by rw [reassoc_of% hθ']; exact l'
  have hs : p'' ≫ Pa.s g = z := by simp only [p'', Category.assoc]; rw [← cs, w₃]
  have ht : p'' ≫ Pa.t g = y' := by simp only [p'', Category.assoc]; rw [← ct, w₄]
  -- naturality of the path
  have n₁ := Cell.naturality o₁ o₂ ((Cell.gen g).res q cs.symm ct.symm) Ω w₁ w₃ w₂ w₄
  rw [Cell.push_const o₁ (k₀ := Fp.fst _ _) (by simp), Cell.refl_trans, Cell.res_res, Cell.res_res,
    ← Cell.push_push (Cell.isOver_base π N.pt) N.isOver_arg Ω (Fp.lift_fst _ _ _) hθ' l l' o₂,
    hΩ] at n₁
  have e₁ : ∀ a b, (Cell.gen g).res (θ ≫ q) a b = Cell.mk p hz hy := fun a b => by
    rw [Cell.mk_eq_res, Cell.res_congr (Fp.lift_snd _ _ _)]
  have e₂ : ∀ a b, (Cell.gen g).res (θ' ≫ q) a b = Cell.mk p'' hs ht := fun a b => by
    rw [Cell.mk_eq_res]
  rw [e₁, e₂, e] at n₁
  -- naturality of the tag
  have v₁ : θ ≫ π ≫ N.pt ≫ Fp.snd _ _ = u := by simpa [θ, π] using hu
  have v₂ : θ ≫ π ≫ N.val = v := by simpa [θ, π] using hv
  have v₃ : θ' ≫ π ≫ N.pt ≫ Fp.snd _ _ = u := by rw [reassoc_of% hθ']; exact hu'
  have v₄ : θ' ≫ π ≫ N.val = v' := by rw [reassoc_of% hθ']; exact hv'
  have n₂ := Cell.naturality o₃ o₄ (N.tag π q cs ct rfl rfl) Ω v₁ v₃ v₂ v₄
  rw [Cell.push_const o₃ (k₀ := Fp.snd _ _) (by simp), Cell.refl_trans,
    N.res_tag θ π q _ _ _ _ (Fp.lift_fst _ _ _) (Fp.lift_snd _ _ _) _ _ h h' hu hv,
    N.res_tag θ' π q _ _ _ _ hθ' rfl _ _ (by rw [← reassoc_of% hθ', w₃, hs])
      (by rw [l', ht]) hu' hv',
    ← Cell.push_push (Cell.isOver_base π N.pt) N.isOver_val Ω (Fp.lift_fst _ _ _) hθ' hv hv' o₄,
    hΩ] at n₂
  rw [← n₂]
  exact N.tag_congr ν' (Cell.mk_eq.1 n₁) _ _ _ _ _ _

/-- **Every family of paths from `u` to `v` is a tag.** -/
theorem exists_tag {T : C} (d : T ⟶ Quad g t)
    (c : Cell t (Fp.fst (d ≫ Quad.args g t) (Pa.m g) ≫ d ≫ Fp.fst _ _ ≫ Fp.snd _ _)
      (Fp.fst (d ≫ Quad.args g t) (Pa.m g) ≫ d ≫ Fp.snd _ _ ≫ Fp.snd _ _)) :
    ∃ (n : T ⟶ N.E) (_ : n ≫ N.e = d), ∀ {W : C} (σ : W ⟶ T) (p : W ⟶ Pa g)
      (k : σ ≫ d ≫ Quad.args g t = p ≫ Pa.m g) {u v : W ⟶ Y} (h h' hu hv l l'),
        N.tag (σ ≫ n) p h h' (u := u) (v := v) hu hv =
          c.res (Fp.lift (p := Pa.m g) σ p k) l l' := by
  obtain ⟨H, hs, ht, rfl⟩ := c.mk_surjective
  obtain ⟨n, hn, ⟨β⟩⟩ := N.exists_app d rfl H (by
    refine Fp.ext ?_ ?_
    · simpa using hs
    · simpa using ht)
  refine ⟨n, hn, fun {W} σ p k {u v} h h' hu hv l l' => ?_⟩
  have := β.ho.pre (Fp.lift (p := Pa.m g) σ p k)
  rw [N.comp_app] at this
  rw [Cell.res_mk, tag]
  refine Cell.mk_eq.2 ?_
  convert this using 1
  exact N.app_congr (by simp) (by simp) _

/-- **Points with the same tags are homotopic.** -/
theorem exists_cell_of_tag {ν ν' : W ⟶ N.E} (l : ν ≫ N.e = ν' ≫ N.e)
    (h : ∀ {V : C} (σ : V ⟶ W) (p : V ⟶ Pa g) {u v : V ⟶ Y} (h₁ h₂ h₃ h₄ k₁ k₂ k₃ k₄),
      N.tag (σ ≫ ν) p h₁ h₂ (u := u) (v := v) h₃ h₄ = N.tag (σ ≫ ν') p k₁ k₂ k₃ k₄) :
    Nonempty (Cell N.e ν ν') := by
  let κ := ν ≫ N.e ≫ Quad.args g t
  have c₁ : Fp.fst κ (Pa.m g) ≫ ν ≫ N.pt ≫ Fp.fst _ _ = Fp.snd _ _ ≫ Pa.s g := by
    have := congrArg (· ≫ Fp.fst _ _) (Fp.w κ (Pa.m g)); simpa [κ] using this
  have c₂ : Fp.fst κ (Pa.m g) ≫ ν ≫ N.arg = Fp.snd _ _ ≫ Pa.t g := by
    have := congrArg (· ≫ Fp.snd _ _) (Fp.w κ (Pa.m g)); simpa [κ] using this
  have e : ∀ {X : C} (k : N.E ⟶ X) (k₀ : Quad g t ⟶ X), k = N.e ≫ k₀ → ν' ≫ k = ν ≫ k := by
    rintro X _ k₀ rfl; rw [← reassoc_of% l]
  have := h (Fp.fst κ (Pa.m g)) (Fp.snd _ _)
    ((Category.assoc _ _ _).trans c₁) ((Category.assoc _ _ _).trans c₂) rfl rfl
    (by rw [Category.assoc, e _ (Fp.fst _ _ ≫ Fp.fst _ _) (by simp), c₁])
    (by rw [Category.assoc, e _ (Fp.snd _ _ ≫ Fp.fst _ _) rfl, c₂])
    (by rw [Category.assoc, Category.assoc, e _ (Fp.fst _ _ ≫ Fp.snd _ _) (by simp),
      Category.assoc])
    (by rw [Category.assoc, Category.assoc, e _ (Fp.snd _ _ ≫ Fp.snd _ _) rfl])
  exact N.exists_cell rfl l (Cell.mk_eq.1 this).cell.some

end Tags

end Quad

/-! ## Two ways between two functions -/

section Loop

variable {J A Y : C} {g : A ⟶ J} [IsFib g] {t : Y ⟶ J} [IsFib t]

/-- Let `m s` be functions from `A` to a family `N`, for the points `s` of a space `S₀` that is
contractible over `A`, and let `φ` be a map from `N` to `Y` such that the composites with `φ` are
all homotopic to the function `a`.  A path `ζ` from `m s₀` to `m s₁` gives a loop of `a`, because
the space `S₀` gives a second path.  The value of the loop is the value of `ζ`, up to conjugation
with a cell that does not depend on `s₁` and `ζ`. -/
theorem ExpOver.exists_conj_value {D N S₀ : C} {δ : D ⟶ J} {n : N ⟶ D} [IsFib n]
    (P : ExpOver (𝟙 J) g (𝟙 J) t) (M : ExpOver δ g (𝟙 D) n) {φ : N ⟶ Y} (hφ : φ ≫ t = n ≫ δ)
    {pt : S₀ ⟶ A} [IsFib pt] [IsWeq pt] {m : S₀ ⟶ M.E} (hm : m ≫ M.e ≫ δ = pt ≫ g)
    {sec : Fp (pt ≫ g) g ⟶ N} (a : J ⟶ P.E) (l : (g ≫ a) ≫ P.e ≫ 𝟙 J = 𝟙 A ≫ g) {b : A ⟶ Y}
    (eb : P.app (g ≫ a) (𝟙 A) l = b) (hsec : sec ≫ φ = Fp.snd _ _ ≫ b)
    (cm : (Fp.fst (pt ≫ g) g ≫ m) ≫ M.e ≫ δ = Fp.snd (pt ≫ g) g ≫ g)
    (β : Cell n (M.app (Fp.fst (pt ≫ g) g ≫ m) (Fp.snd _ _) cm) sec)
    {s₀ : A ⟶ S₀} (h₀ : s₀ ≫ pt = 𝟙 A) (k₀ : s₀ ≫ pt ≫ g = 𝟙 A ≫ g)
    (c₀ : (s₀ ≫ m) ≫ M.e ≫ δ = 𝟙 A ≫ g)
    (x₀ : Fp.lift s₀ (𝟙 A) k₀ ≫ M.app (Fp.fst (pt ≫ g) g ≫ m) (Fp.snd _ _) cm =
      M.app (s₀ ≫ m) (𝟙 A) c₀) (y₀ : (Fp.lift s₀ (𝟙 A) k₀ ≫ sec) ≫ φ = b) :
    ∃ d : Cell t b (P.app (g ≫ a) (𝟙 A) l), ∀ {s₁ : A ⟶ S₀} (_ : s₁ ≫ pt = 𝟙 A)
      (k₁ : s₁ ≫ pt ≫ g = 𝟙 A ≫ g) (c₁ : (s₁ ≫ m) ≫ M.e ≫ δ = 𝟙 A ≫ g)
      (x₁ : Fp.lift s₁ (𝟙 A) k₁ ≫ M.app (Fp.fst (pt ≫ g) g ≫ m) (Fp.snd _ _) cm =
        M.app (s₁ ≫ m) (𝟙 A) c₁) (y₁ : (Fp.lift s₁ (𝟙 A) k₁ ≫ sec) ≫ φ = b)
      (ζ : Cell M.e (s₀ ≫ m) (s₁ ≫ m)), ∃ R : Cell P.e (g ≫ a) (g ≫ a),
        P.appCell R (𝟙 A) l l = d.symm ◇
          ((β.res (Fp.lift s₀ (𝟙 A) k₀) x₀ rfl).symm ◇ M.appCell ζ (𝟙 A) c₀ c₁ ◇
            β.res (Fp.lift s₁ (𝟙 A) k₁) x₁ rfl).push ⟨δ, hφ⟩ y₀ y₁ ◇ d := by
  have oφ : IsOver n t φ := ⟨δ, hφ⟩
  have ht : (M.ev ≫ φ) ≫ t = Fp.fst _ _ ≫ (M.e ≫ δ) ≫ 𝟙 J := by
    rw [Category.assoc, hφ, ← Category.assoc, M.ev_t]; simp
  obtain ⟨k, hk, ⟨κ⟩⟩ := P.exists_app (M.e ≫ δ) (δ := M.e ≫ δ) (Category.comp_id _) (M.ev ≫ φ) ht
  have hmk : (m ≫ k) ≫ P.e = pt ≫ g := by rw [Category.assoc, hk, hm]
  have cθ : (Fp.fst (pt ≫ g) g ≫ m ≫ k) ≫ P.e ≫ 𝟙 J = Fp.snd (pt ≫ g) g ≫ g := by
    rw [Category.comp_id, Category.assoc, hmk, Fp.w]
  let B : Cell t (M.app (Fp.fst (pt ≫ g) g ≫ m) (Fp.snd _ _) cm ≫ φ) (Fp.snd _ _ ≫ b) :=
    β.push oφ rfl hsec
  let κ' : Cell t (P.app (Fp.fst (pt ≫ g) g ≫ m ≫ k) (Fp.snd _ _) cθ)
      (M.app (Fp.fst (pt ≫ g) g ≫ m) (Fp.snd _ _) cm ≫ φ) :=
    κ.res (Fp.lift (Fp.fst (pt ≫ g) g ≫ m) (Fp.snd _ _) cm)
      (by rw [P.comp_app]; exact P.app_congr (by simp) (by simp) _)
      (by rw [← Category.assoc, M.lift_ev])
  let θ : Cell t (P.app (Fp.fst (pt ≫ g) g ≫ m ≫ k) (Fp.snd _ _) cθ) (Fp.snd _ _ ≫ b) := κ' ◇ B
  have cs : ∀ {s : A ⟶ S₀}, s ≫ pt = 𝟙 A → (s ≫ m ≫ k) ≫ P.e ≫ 𝟙 J = 𝟙 A ≫ g := fun h => by
    rw [Category.comp_id, Category.assoc, hmk, reassoc_of% h, Category.id_comp]
  -- the cells `θ` at the points `(s z, z)`
  have eS : ∀ {s : A ⟶ S₀} (h : s ≫ pt = 𝟙 A) (k'), Fp.lift s (𝟙 A) k' ≫
      P.app (Fp.fst (pt ≫ g) g ≫ m ≫ k) (Fp.snd _ _) cθ = P.app (s ≫ m ≫ k) (𝟙 A) (cs h) :=
    fun h k' => by rw [P.comp_app]; exact P.app_congr (by simp) (by simp) _
  have eb' : ∀ {s : A ⟶ S₀} (k'), Fp.lift s (𝟙 A) k' ≫ Fp.snd (pt ≫ g) g ≫ b = b :=
    fun k' => by simp
  have eM : ∀ {s : A ⟶ S₀} {k' c} (_ : Fp.lift s (𝟙 A) k' ≫
      M.app (Fp.fst (pt ≫ g) g ≫ m) (Fp.snd _ _) cm = M.app (s ≫ m) (𝟙 A) c),
      Fp.lift s (𝟙 A) k' ≫ M.app (Fp.fst (pt ≫ g) g ≫ m) (Fp.snd _ _) cm ≫ φ =
        M.app (s ≫ m) (𝟙 A) c ≫ φ := fun x => by rw [← Category.assoc, x]
  -- the composite with `φ` is homotopic to `a`
  have g₀ : (Fp.fst g g ≫ s₀) ≫ pt ≫ g = Fp.snd g g ≫ g := by
    rw [Category.assoc, reassoc_of% h₀, Fp.w]
  obtain ⟨W⟩ : Nonempty (Cell P.e (s₀ ≫ m ≫ k) (g ≫ a)) := by
    have cW : (s₀ ≫ m ≫ k) ≫ P.e ≫ 𝟙 J = g := by rw [cs h₀, Category.id_comp]
    have cW' : (s₀ ≫ m ≫ k) ≫ P.e = (g ≫ a) ≫ P.e := by
      rw [← Category.comp_id P.e, cW, l, Category.id_comp]
    refine P.exists_cell cW cW' (θ.res (Fp.lift (Fp.fst g g ≫ s₀) (Fp.snd g g) g₀) ?_ ?_)
    · rw [P.comp_app]; exact P.app_congr (by simp) (by simp) _
    · have := congrArg (Fp.snd g g ≫ ·) eb
      simp only [P.comp_app] at this
      rw [Fp.lift_snd_assoc, ← this]
      exact P.app_congr (by rw [Fp.w_assoc]) (Category.comp_id _) _
  refine ⟨(θ.res _ (eS h₀ k₀) (eb' k₀)).symm ◇ P.appCell W (𝟙 A) (cs h₀) l,
    fun {s₁} h₁ k₁ c₁ x₁ y₁ ζ => ?_⟩
  obtain ⟨σ⟩ := (ho_of_acyclic (p := pt) (x := s₀) (x' := s₁) (h₀.trans h₁.symm)).cell
  have ok : IsOver M.e P.e k := ⟨_, hk⟩
  have omk : IsOver pt P.e (m ≫ k) := ⟨_, hmk⟩
  let U := P.appCell (ζ.push ok (Category.assoc _ _ _) (Category.assoc _ _ _)) (𝟙 A) (cs h₀)
    (cs h₁)
  let Q := P.appCell (σ.push omk rfl rfl) (𝟙 A) (cs h₀) (cs h₁)
  let Z : Cell t (M.app (s₀ ≫ m) (𝟙 A) c₀ ≫ φ) (M.app (s₁ ≫ m) (𝟙 A) c₁ ≫ φ) :=
    (M.appCell ζ (𝟙 A) c₀ c₁).push oφ rfl rfl
  have n₁ : U ◇ κ'.res _ (eS h₁ k₁) (eM x₁) = κ'.res _ (eS h₀ k₀) (eM x₀) ◇ Z := by
    have hx : IsOver (Fp.base M.e δ g) t (M.ev ≫ φ) := by
      refine ⟨Fp.fst _ _ ≫ δ, ?_⟩
      rw [ht]; simp
    have e : ∀ {s : A ⟶ S₀} (k') (c : (s ≫ m) ≫ M.e ≫ δ = 𝟙 A ≫ g), Fp.lift s (𝟙 A) k' ≫
        Fp.lift (Fp.fst (pt ≫ g) g ≫ m) (Fp.snd _ _) cm = Fp.lift (s ≫ m) (𝟙 A) c :=
      fun k' c => Fp.ext (by simp) (by simp)
    have := P.natural (τ := M.e) (δ := δ) δ (Category.comp_id _) hk ok hx _ κ ζ
      (Category.assoc _ _ _) (Category.assoc _ _ _) c₀ c₁ (cs h₀) (cs h₁)
      (y := M.app (s₀ ≫ m) (𝟙 A) c₀ ≫ φ) (y' := M.app (s₁ ≫ m) (𝟙 A) c₁ ≫ φ)
      (by rw [← Category.assoc, M.lift_ev]) (by rw [← Category.assoc, M.lift_ev])
      (by rw [P.comp_app]; exact P.app_congr (by simp) (by simp) _)
      (by rw [P.comp_app]; exact P.app_congr (by simp) (by simp) _)
    simp only [κ', Cell.res_res]
    rw [Cell.res_congr (e k₁ c₁), Cell.res_congr (e k₀ c₀)]
    refine this.trans (congrArg _ ?_)
    exact (Cell.push_push M.isOver_ev oφ _ _ _ _ _ hx).symm
  have n₂ : Q ◇ θ.res _ (eS h₁ k₁) (eb' k₁) = θ.res _ (eS h₀ k₀) (eb' k₀) := by
    have hb : b ≫ t = g := by rw [← eb, P.app_t, l, Category.id_comp]
    have hx : IsOver (Fp.base pt g g) t (Fp.snd _ _ ≫ b) :=
      ⟨Fp.snd _ _ ≫ g, by rw [Category.assoc, hb]; simp⟩
    have := P.natural (τ := pt) (δ := g) g (Category.comp_id _) hmk omk hx _ θ σ
      rfl rfl k₀ k₁ (cs h₀) (cs h₁) (eb' k₀) (eb' k₁) (eS h₀ k₀) (eS h₁ k₁)
    rw [Cell.push_const hx (k₀ := Fp.snd _ _ ≫ b) (by simp), Cell.trans_refl] at this
    exact this
  have n₃ : ((β.res (Fp.lift s₀ (𝟙 A) k₀) x₀ rfl).symm ◇ M.appCell ζ (𝟙 A) c₀ c₁ ◇
      β.res (Fp.lift s₁ (𝟙 A) k₁) x₁ rfl).push oφ y₀ y₁ =
      (B.res _ (eM x₀) (eb' k₀)).symm ◇ Z ◇ B.res _ (eM x₁) (eb' k₁) := by
    rw [Cell.push_trans _ _ _ _ rfl, Cell.push_trans _ _ _ _ rfl, Cell.push_symm,
      Cell.res_push _ _ _ x₀ rfl, Cell.res_push _ _ _ x₁ rfl]
  have r : ∀ {s : A ⟶ S₀} (h : s ≫ pt = 𝟙 A) {k' c} (x : Fp.lift s (𝟙 A) k' ≫
      M.app (Fp.fst (pt ≫ g) g ≫ m) (Fp.snd _ _) cm = M.app (s ≫ m) (𝟙 A) c),
      θ.res _ (eS h k') (eb' k') = κ'.res _ (eS h k') (eM x) ◇ B.res _ (eM x) (eb' k') :=
    fun h _ _ x => Cell.res_trans _ _ _ _ _ _
  refine ⟨W.symm ◇ (ζ.push ok (Category.assoc _ _ _) (Category.assoc _ _ _) ◇
    (σ.push omk rfl rfl).symm) ◇ W, ?_⟩
  rw [P.appCell_trans _ _ _ _ (cs h₀), P.appCell_trans _ _ _ _ (cs h₀),
    P.appCell_trans _ _ _ _ (cs h₁), P.appCell_symm, P.appCell_symm]
  change _ ◇ (U ◇ Q.symm) ◇ _ = _
  have p₁ : U = κ'.res _ (eS h₀ k₀) (eM x₀) ◇ Z ◇ (κ'.res _ (eS h₁ k₁) (eM x₁)).symm := by
    rw [← Cell.trans_assoc, ← n₁, Cell.trans_assoc, Cell.trans_symm, Cell.trans_refl]
  have p₂ : Q = θ.res _ (eS h₀ k₀) (eb' k₀) ◇ (θ.res _ (eS h₁ k₁) (eb' k₁)).symm := by
    rw [← n₂, Cell.trans_assoc, Cell.trans_symm, Cell.trans_refl]
  rw [p₁, p₂, n₃, r h₀ x₀, r h₁ x₁]
  simp only [Cell.trans_assoc, Cell.symm_trans_rev, Cell.symm_symm, Cell.trans_symm_cancel,
    Cell.symm_trans_cancel]

/-- **A loop with a given value at one point**: for every loop `h` of the value `b` of `a`, there is
a family of loops of `a` whose diagonal is `h`, up to conjugation with a cell that does not depend
on `h`. -/
theorem ExpOver.exists_conj_loop (hC : HasSliceExponentials C) (P : ExpOver (𝟙 J) g (𝟙 J) t)
    (a : J ⟶ P.E) (l : (g ≫ a) ≫ P.e ≫ 𝟙 J = 𝟙 A ≫ g) {b : A ⟶ Y}
    (eb : P.app (g ≫ a) (𝟙 A) l = b) :
    ∃ d : Cell t b (P.app (g ≫ a) (𝟙 A) l), ∀ h : Cell t b b, ∃ R : Cell P.e (g ≫ a) (g ≫ a),
      P.appCell R (𝟙 A) l l = d.symm ◇ h ◇ d := by
  have hb : b ≫ t = g := by rw [← eb, P.app_t, l, Category.id_comp]
  obtain ⟨N⟩ : Nonempty (Tags g t) :=
    hC.expOver (Quad.args g t) (Pa.m g) (Quad.vals g t) (Pa.m t)
  obtain ⟨M⟩ := hC.expOver (pairBase g t) g (𝟙 (Fp g t)) (Tags.pt N)
  let pt := Near.pt t b
  let src := Near.src t b
  have hsrc : src ≫ t = pt ≫ g := by rw [Near.src_base, hb]
  -- the function `y ↦ (y, b y)`, with the tag `l · b p` at the path `p`
  let d₀ : Near t b ⟶ Fp g t := Fp.lift pt src hsrc.symm
  let e₀ : A ⟶ Fp g t := Fp.lift (𝟙 A) b (by rw [Category.id_comp, hb])
  let d : Fp (pt ≫ g) g ⟶ Quad g t := Fp.lift (Fp.fst _ _ ≫ d₀) (Fp.snd _ _ ≫ e₀)
    (by simp only [d₀, e₀, Category.assoc, Fp.lift_fst_assoc, Category.id_comp]; exact Fp.w _ _)
  have d₁ : d ≫ Fp.fst _ _ = Fp.fst _ _ ≫ d₀ := Fp.lift_fst _ _ _
  have d₂ : d ≫ Fp.snd _ _ = Fp.snd _ _ ≫ e₀ := Fp.lift_snd _ _ _
  have cs : Fp.snd (d ≫ Quad.args g t) (Pa.m g) ≫ Pa.s g = Fp.fst _ _ ≫ Fp.fst _ _ ≫ pt := by
    have := congrArg (· ≫ Fp.fst _ _) (Fp.w (d ≫ Quad.args g t) (Pa.m g))
    simpa [reassoc_of% d₁, d₀] using this.symm
  have ct : Fp.snd (d ≫ Quad.args g t) (Pa.m g) ≫ Pa.t g = Fp.fst _ _ ≫ Fp.snd _ _ := by
    have := congrArg (· ≫ Fp.snd _ _) (Fp.w (d ≫ Quad.args g t) (Pa.m g))
    simpa [reassoc_of% d₂, e₀] using this.symm
  have ob : IsOver g t b := ⟨𝟙 J, by rw [hb, Category.comp_id]⟩
  obtain ⟨sec, hsec, tag_sec⟩ := N.exists_tag d
    (((Near.path t b).res (Fp.fst (d ≫ Quad.args g t) (Pa.m g) ≫ Fp.fst _ _)
      (y := Fp.fst (d ≫ Quad.args g t) (Pa.m g) ≫ d ≫ Fp.fst _ _ ≫ Fp.snd _ _)
      (y' := Fp.fst (d ≫ Quad.args g t) (Pa.m g) ≫ Fp.fst _ _ ≫ pt ≫ b)
      (by rw [reassoc_of% d₁]; simp [d₀, src]) (Category.assoc _ _ _)) ◇
    ((Cell.gen g).res (Fp.snd (d ≫ Quad.args g t) (Pa.m g)) cs ct).push ob
      (by simp only [Category.assoc])
      (by rw [reassoc_of% d₂]; simp [e₀]))
  have tag_sec' : ∀ {W : C} {s : W ⟶ Near t b} {z y : W ⟶ A} (hz : s ≫ pt = z)
      (w : s ≫ pt ≫ g = y ≫ g) (p : W ⟶ Pa g) (ps : p ≫ Pa.s g = z) (pt' : p ≫ Pa.t g = y)
      {ν : W ⟶ N.E} (_ : ν = Fp.lift s y w ≫ sec) {u v : W ⟶ Y} (h h' hu hv) (k : s ≫ src = u)
      {x : W ⟶ Y} (k' : s ≫ pt ≫ b = x) (k'' : z ≫ b = x)
      (k''' : y ≫ b = v),
      N.tag ν p h h' (u := u) (v := v) hu hv =
        (Near.path t b).res s k k' ◇ (Cell.mk p ps pt').push ob k'' k''' := by
    intro W s z y hz w p ps pt' ν hν u v h h' hu hv k x k' k'' k'''
    subst hν hz k'' k'''
    have k₀ : Fp.lift s y w ≫ d ≫ Quad.args g t = p ≫ Pa.m g :=
      Fp.ext (by simp [reassoc_of% d₁, d₀, ps]) (by simp [reassoc_of% d₂, e₀, pt'])
    have k₁ : Fp.lift (p := Pa.m g) (Fp.lift s y w) p k₀ ≫
        Fp.fst (d ≫ Quad.args g t) (Pa.m g) ≫ Fp.fst _ _ ≫ pt ≫ b = (s ≫ pt) ≫ b := by simp
    have k₂ : Fp.lift (p := Pa.m g) (Fp.lift s y w) p k₀ ≫
        Fp.fst (d ≫ Quad.args g t) (Pa.m g) ≫ d ≫ Fp.fst _ _ ≫ Fp.snd _ _ = u := by rw [← k, reassoc_of% d₁]; simp [d₀]
    have k₃ : Fp.lift (p := Pa.m g) (Fp.lift s y w) p k₀ ≫
        Fp.fst (d ≫ Quad.args g t) (Pa.m g) ≫ d ≫ Fp.snd _ _ ≫ Fp.snd _ _ = y ≫ b := by rw [reassoc_of% d₂]; simp [e₀]
    rw [tag_sec _ p k₀ h h' hu hv k₂ k₃, Cell.res_trans _ _ _ _ k₁, Cell.res_res,
      Cell.res_push _ _ _ (w := s ≫ pt) (w' := y) (by simp) (by simp), Cell.res_res,
      Cell.mk_eq_res p, Cell.res_congr (σ' := s) (by simp),
      Cell.res_congr (σ' := p) (Fp.lift_snd _ _ _)]
  have sec_pt : sec ≫ N.pt = Fp.fst _ _ ≫ d₀ := by rw [reassoc_of% hsec, d₁]
  have sec_arg : sec ≫ N.arg = Fp.snd _ _ := by rw [reassoc_of% hsec, reassoc_of% d₂]; simp [e₀]
  have sec_val : sec ≫ N.val = Fp.snd _ _ ≫ b := by
    rw [reassoc_of% hsec, reassoc_of% d₂]; simp [e₀]
  have hd₀ : d₀ ≫ pairBase g t = pt ≫ g := by simp [d₀]
  obtain ⟨m, hm, ⟨β⟩⟩ := M.exists_app d₀ hd₀ sec (by rw [sec_pt, Category.comp_id])
  have hmg : m ≫ M.e ≫ pairBase g t = pt ≫ g := by rw [reassoc_of% hm, hd₀]
  have cm : (Fp.fst (pt ≫ g) g ≫ m) ≫ M.e ≫ pairBase g t = Fp.snd (pt ≫ g) g ≫ g := by
    rw [Category.assoc, hmg, Fp.w]
  -- the points `(z, b z, refl)`
  obtain ⟨s₀, h₀, hu₀, p₀⟩ := Near.exists_section_path (Cell.refl t b)
  have k₀ : ∀ {s : A ⟶ Near t b}, s ≫ pt = 𝟙 A → s ≫ pt ≫ g = 𝟙 A ≫ g := fun h => by
    rw [reassoc_of% h, Category.id_comp]
  have c₀ : ∀ {s : A ⟶ Near t b}, s ≫ pt = 𝟙 A → (s ≫ m) ≫ M.e ≫ pairBase g t = 𝟙 A ≫ g :=
    fun h => by rw [Category.assoc, hmg, k₀ h]
  have x₀ : ∀ {s : A ⟶ Near t b} (h : s ≫ pt = 𝟙 A), Fp.lift s (𝟙 A) (k₀ h) ≫
      M.app (Fp.fst (pt ≫ g) g ≫ m) (Fp.snd _ _) cm = M.app (s ≫ m) (𝟙 A) (c₀ h) :=
    fun h => by rw [M.comp_app]; exact M.app_congr (by simp) (by simp) _
  have y₀ : ∀ {s : A ⟶ Near t b} (h : s ≫ pt = 𝟙 A),
      (Fp.lift s (𝟙 A) (k₀ h) ≫ sec) ≫ N.val = b := fun h => by
    rw [Category.assoc, sec_val]; simp
  have z₀ : ∀ {s : A ⟶ Near t b} (h : s ≫ pt = 𝟙 A),
      (Fp.lift s (𝟙 A) (k₀ h) ≫ sec) ≫ N.arg = 𝟙 A := fun h => by
    rw [Category.assoc, sec_arg]; simp
  have z₀' : ∀ {s : A ⟶ Near t b} (h : s ≫ pt = 𝟙 A),
      (Fp.lift s (𝟙 A) (k₀ h) ≫ sec) ≫ N.arg ≫ b = b := fun h => by
    rw [← Category.assoc, z₀ h, Category.id_comp]
  obtain ⟨c, hc⟩ := P.exists_conj_value M (φ := N.val) N.val_t hmg a l eb sec_val cm β h₀
    (k₀ h₀) (c₀ h₀) (x₀ h₀) (y₀ h₀)
  obtain ⟨c', hc'⟩ := P.exists_conj_value M (φ := N.arg ≫ b)
    (by rw [Category.assoc, hb, N.arg_g]) hmg a l eb (by rw [← Category.assoc, sec_arg]) cm β h₀
    (k₀ h₀) (c₀ h₀) (x₀ h₀) (z₀' h₀)
  refine ⟨c, fun h => ?_⟩
  obtain ⟨s₁, h₁, hu₁, p₁⟩ := Near.exists_section_path h
  -- the two functions are homotopic
  have kx : ∀ {s : A ⟶ Near t b}, s ≫ pt = 𝟙 A → (Fp.fst g g ≫ s) ≫ pt ≫ g = Fp.snd g g ≫ g :=
    fun h => by rw [Category.assoc, reassoc_of% h, Fp.w]
  obtain ⟨r⟩ : Nonempty (Cell N.pt (Fp.lift (Fp.fst g g ≫ s₀) (Fp.snd g g) (kx h₀) ≫ sec)
      (Fp.lift (Fp.fst g g ≫ s₁) (Fp.snd g g) (kx h₁) ≫ sec)) := by
    let ν : ∀ {s : A ⟶ Near t b}, s ≫ pt = 𝟙 A → (Fp g g ⟶ N.E) := fun {s} h =>
      Fp.lift (Fp.fst g g ≫ s) (Fp.snd g g) (kx h) ≫ sec
    let κ : Fp g g ⟶ Quad g t := Fp.lift (Fp.fst _ _ ≫ e₀) (Fp.snd _ _ ≫ e₀)
      (by simp only [e₀, Category.assoc, Fp.lift_fst_assoc, Category.id_comp]; exact Fp.w _ _)
    have hν : ∀ {s : A ⟶ Near t b} (h : s ≫ pt = 𝟙 A) (_ : s ≫ src = b), ν h ≫ N.e = κ :=
      fun {s} h hu => by
        have : s ≫ d₀ = e₀ := Fp.ext (by simp [d₀, e₀, h]) (by simp [d₀, e₀, hu])
        simp only [ν, Category.assoc, hsec]
        exact Fp.ext (by simp [d₁, κ, this]) (by simp [d₂, κ])
    -- move `v` along `h y`, with `z`, `u` and `y` fixed
    have e₂ : e₀ ≫ Fp.snd _ _ = b := Fp.lift_snd _ _ _
    obtain ⟨c₁, hc₁⟩ := Cell.exists_pull (Fp.isPullback g t).flip (y := e₀) (y' := e₀) rfl e₂ e₂ h
    obtain ⟨c₂, hc₂⟩ := Cell.exists_pull (Fp.isPullback (pairBase g t) (pairBase g t)).flip
      (y := κ) (y' := κ) rfl (Fp.lift_snd _ _ _) (Fp.lift_snd _ _ _)
      ((c₁.weaken g).res (Fp.snd g g) rfl rfl)
    obtain ⟨ν', hν', D, hD⟩ := Cell.exists_lift_path N.e (ν h₀) (hν h₀ hu₀) c₂
    have a₀ : ∀ {η : Fp g g ⟶ N.E}, η ≫ N.e = κ → η ≫ N.arg = Fp.snd g g := fun h => by
      rw [reassoc_of% h]; simp [κ, e₀]
    have b₀ : ∀ {η : Fp g g ⟶ N.E}, η ≫ N.e = κ → η ≫ N.val = Fp.snd g g ≫ b := fun h => by
      rw [reassoc_of% h]; simp [κ, e₀]
    have a₁ : ∀ {η : Fp g g ⟶ N.E}, η ≫ N.e = κ → η ≫ N.pt ≫ Fp.fst _ _ = Fp.fst g g :=
      fun h => by simp only [Category.assoc]; rw [reassoc_of% h]; simp [κ, e₀]
    have b₁ : ∀ {η : Fp g g ⟶ N.E}, η ≫ N.e = κ → η ≫ N.pt ≫ Fp.snd _ _ = Fp.fst g g ≫ b :=
      fun h => by simp only [Category.assoc]; rw [reassoc_of% h]; simp [κ, e₀]
    have o₂ : IsOver (Fp.fst (pairBase g t) (pairBase g t)) (pairBase g t) (Fp.snd _ _) :=
      Cell.isOver_of_isPullback (Fp.isPullback (pairBase g t) (pairBase g t)).flip
    have o₃ : IsOver N.pt (pairBase g t) (N.e ≫ Fp.snd _ _) :=
      ⟨pairBase g t, by simp only [Category.assoc]; rw [← Fp.w]⟩
    have hD₁ : D.push o₃ (y := Fp.snd g g ≫ e₀) (y' := Fp.snd g g ≫ e₀)
        (by rw [reassoc_of% hν h₀ hu₀]; simp [κ]) (by rw [reassoc_of% hν']; simp [κ]) =
        (c₁.weaken g).res (Fp.snd g g) rfl rfl := by
      rw [← hc₂, ← hD, Cell.push_push]
    have oa : IsOver (pairBase g t) g (Fp.fst g t) := Cell.isOver_base _ _
    have ov : IsOver (pairBase g t) t (Fp.snd g t) := ⟨𝟙 J, by simp [Fp.w]⟩
    have hDa : D.push N.isOver_arg (a₀ (hν h₀ hu₀)) (a₀ hν') = Cell.refl g _ := by
      have := congrArg (fun c => c.push oa (y := Fp.snd g g) (y' := Fp.snd g g) (by simp [e₀])
        (by simp [e₀])) hD₁
      rw [Cell.push_push _ _ _ _ _ _ _ (by simpa using N.isOver_arg),
        ← Cell.res_push oa _ _ (h := Fp.lift_fst _ _ _) (h' := Fp.lift_fst _ _ _)
          (e := Category.comp_id _) (e' := Category.comp_id _), Cell.push_weaken,
        Cell.res_refl] at this
      rw [← this]
      exact Cell.push_congr (Category.assoc _ _ _).symm _ _ _ _
    have hDv : D.push N.isOver_val (b₀ (hν h₀ hu₀)) (b₀ hν') = h.res (Fp.snd g g) rfl rfl := by
      have := congrArg (fun c => c.push ov (y := Fp.snd g g ≫ b) (y' := Fp.snd g g ≫ b)
        (by simp [e₀]) (by simp [e₀])) hD₁
      rw [Cell.push_push _ _ _ _ _ _ _ (by simpa using N.isOver_val),
        ← Cell.res_push ov _ _ (h := e₂) (h' := e₂) (e := rfl) (e' := rfl), Cell.weaken,
        Cell.push_push _ _ _ _ _ _ _
          (by rw [Category.id_comp]; exact Cell.isOver_of_isPullback (Fp.isPullback g t).flip),
        Cell.push_congr (Category.id_comp _), hc₁] at this
      rw [← this]
      exact Cell.push_congr (Category.assoc _ _ _).symm _ _ _ _
    obtain ⟨E⟩ := N.exists_cell_of_tag (hν'.trans (hν h₁ hu₁).symm)
      fun {V} σ p {u v} i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ => by
        let z := σ ≫ Fp.fst g g
        let y := σ ≫ Fp.snd g g
        have ps : p ≫ Pa.s g = z := by
          rw [← i₁, Category.assoc, a₁ hν']
        have pt' : p ≫ Pa.t g = y := by rw [← i₂, Category.assoc, a₀ hν']
        have hz : ∀ {s : A ⟶ Near t b} (_ : s ≫ pt = 𝟙 A), (z ≫ s) ≫ pt = z := fun h => by
          rw [Category.assoc, h, Category.comp_id]
        have zy : z ≫ g = y ≫ g := by simp only [z, y, Category.assoc, Fp.w]
        have hy : ∀ {s : A ⟶ Near t b} (h : s ≫ pt = 𝟙 A), (z ≫ s) ≫ pt ≫ g = y ≫ g := fun h => by
          rw [← Category.assoc, hz h, zy]
        have hσ : ∀ {s : A ⟶ Near t b} (h : s ≫ pt = 𝟙 A),
            σ ≫ ν h = Fp.lift (z ≫ s) y (hy h) ≫ sec := fun h => by
          simp only [ν, ← Category.assoc]; congr 1; exact Fp.ext (by simp [z]) (by simp [y])
        have hν₀ := hν h₀ hu₀
        have l₁ : u = z ≫ b := by rw [← i₃, Category.assoc, b₁ hν', ← Category.assoc]
        have l₂ : v = y ≫ b := by rw [← i₄, Category.assoc, b₀ hν', ← Category.assoc]
        subst l₁ l₂
        have m₁ := N.tag_move (D.res σ rfl rfl) (p := p) (p' := p)
          (by rw [Category.assoc, a₁ hν₀, ps]) (by rw [Category.assoc, a₀ hν₀, pt']) i₁ i₂
          ps pt' ps pt' (by rw [Category.assoc, a₀ hν₀]) (by rw [Category.assoc, a₀ hν'])
          (by
            rw [← Cell.res_push N.isOver_arg σ D (h := a₀ hν₀) (h' := a₀ hν') (e := rfl)
              (e' := rfl), hDa, Cell.res_refl, Cell.trans_refl])
          (u := z ≫ b) (by rw [Category.assoc, b₁ hν₀, ← Category.assoc]) i₃
          (v := y ≫ b) (by rw [Category.assoc, b₀ hν₀, ← Category.assoc]) i₄
        rw [← m₁, tag_sec' (hz h₀) (hy h₀) p ps pt' (hσ h₀) _ _ _ _ (x := z ≫ b)
            (by rw [Category.assoc, hu₀]) (by rw [← Category.assoc, hz h₀]) rfl rfl,
          tag_sec' (hz h₁) (hy h₁) p ps pt' (hσ h₁) _ _ _ _ (x := z ≫ b)
            (by rw [Category.assoc, hu₁]) (by rw [← Category.assoc, hz h₁]) rfl rfl,
          ← Cell.res_push N.isOver_val σ D (h := b₀ hν₀) (h' := b₀ hν')
            (e := (Category.assoc _ _ _).symm) (e' := (Category.assoc _ _ _).symm), hDv,
          Cell.res_res]
        have q₀ : (Near.path t b).res (z ≫ s₀) (y := z ≫ b) (y' := z ≫ b)
            (by rw [Category.assoc, hu₀]) (by rw [← Category.assoc, hz h₀]) = Cell.refl t _ := by
          have := congrArg (fun c => c.res z rfl rfl) p₀
          rwa [Cell.res_res, Cell.res_refl] at this
        have q₁ : (Near.path t b).res (z ≫ s₁) (y := z ≫ b) (y' := z ≫ b)
            (by rw [Category.assoc, hu₁]) (by rw [← Category.assoc, hz h₁]) = h.res z rfl rfl := by
          have := congrArg (fun c => c.res z rfl rfl) p₁
          rwa [Cell.res_res] at this
        rw [q₀, q₁, Cell.refl_trans]
        exact Cell.naturality ob ob h (Cell.mk p ps pt') rfl rfl rfl rfl
    exact ⟨D ◇ E.weaken _⟩
  obtain ⟨ζ⟩ : Nonempty (Cell M.e (s₀ ≫ m) (s₁ ≫ m)) := by
    have eMx : ∀ {s : A ⟶ Near t b} (h : s ≫ pt = 𝟙 A) (c'), Fp.lift (Fp.fst g g ≫ s)
        (Fp.snd g g) (kx h) ≫ M.app (Fp.fst (pt ≫ g) g ≫ m) (Fp.snd _ _) cm =
          M.app (Fp.fst g g ≫ s ≫ m) (Fp.snd g g) c' :=
      fun h _ => by rw [M.comp_app]; exact M.app_congr (by simp) (by simp) _
    refine M.exists_cell (δ := g) (by rw [c₀ h₀, Category.id_comp]) ?_
      (β.res _ (eMx h₀ _) rfl ◇ r ◇ (β.res _ (eMx h₁ _) rfl).symm)
    rw [Category.assoc, Category.assoc, hm]
    exact Fp.ext (by simp only [d₀, Category.assoc, Fp.lift_fst]; exact h₀.trans h₁.symm)
      (by simp only [d₀, Category.assoc, Fp.lift_snd]; exact hu₀.trans hu₁.symm)
  let ω : Cell N.pt (Fp.lift s₀ (𝟙 A) (k₀ h₀) ≫ sec) (Fp.lift s₁ (𝟙 A) (k₀ h₁) ≫ sec) :=
    (β.res _ (x₀ h₀) rfl).symm ◇ M.appCell ζ (𝟙 A) (c₀ h₀) (c₀ h₁) ◇ β.res _ (x₀ h₁) rfl
  let q : Cell g (𝟙 A) (𝟙 A) := ω.push N.isOver_arg (z₀ h₀) (z₀ h₁)
  -- the value of the path in `Y`, at `y = z`
  have key : ω.push N.isOver_val (y₀ h₀) (y₀ h₁) =
      h ◇ q.push ob (Category.id_comp _) (Category.id_comp _) := by
    obtain ⟨p', q₁, q₂, hq⟩ := q.mk_surjective
    have u₀ : ∀ {s : A ⟶ Near t b} (h : s ≫ pt = 𝟙 A) (_ : s ≫ src = b),
        (Fp.lift s (𝟙 A) (k₀ h) ≫ sec) ≫ N.pt ≫ Fp.snd _ _ = b := fun h hu => by
      rw [Category.assoc, ← Category.assoc sec, sec_pt]; simp [d₀, hu]
    have w₀ : ∀ {s : A ⟶ Near t b} (h : s ≫ pt = 𝟙 A),
        (Fp.lift s (𝟙 A) (k₀ h) ≫ sec) ≫ N.pt ≫ Fp.fst _ _ = 𝟙 A := fun h => by
      rw [Category.assoc, ← Category.assoc sec, sec_pt]; simp [d₀, h]
    have hr : Cell.mk (Pa.r g) (Pa.r_s g) (Pa.r_t g) = Cell.refl g (𝟙 A) :=
      Cell.mk_congr (Category.id_comp _).symm _ _
    have := N.tag_move ω (p := Pa.r g) (p' := p') ((w₀ h₀).trans (Pa.r_s g).symm)
      ((z₀ h₀).trans (Pa.r_t g).symm) ((w₀ h₁).trans q₁.symm) ((z₀ h₁).trans q₂.symm)
      (Pa.r_s g) (Pa.r_t g) q₁ q₂ (z₀ h₀) (z₀ h₁)
      (by rw [hr, Cell.refl_trans, ← hq])
      (u₀ h₀ hu₀) (u₀ h₁ hu₁) (y₀ h₀) (y₀ h₁)
    rw [tag_sec' h₀ (k₀ h₀) (Pa.r g) (Pa.r_s g) (Pa.r_t g) rfl _ _ _ _ hu₀
        (by rw [reassoc_of% h₀]) (Category.id_comp _) (Category.id_comp _),
      tag_sec' h₁ (k₀ h₁) p' q₁ q₂ rfl _ _ _ _ hu₁
        (by rw [reassoc_of% h₁]) (Category.id_comp _) (Category.id_comp _), hr] at this
    rw [Cell.push_refl, Cell.trans_refl, p₀, p₁, Cell.refl_trans, ← hq] at this
    exact this
  obtain ⟨R, hR⟩ := hc h₁ (k₀ h₁) (c₀ h₁) (x₀ h₁) (y₀ h₁) ζ
  obtain ⟨R', hR'⟩ := hc' h₁ (k₀ h₁) (c₀ h₁) (x₀ h₁) (z₀' h₁) ζ
  have hR : P.appCell R (𝟙 A) l l =
      c.symm ◇ (h ◇ q.push ob (Category.id_comp _) (Category.id_comp _)) ◇ c := by
    rw [hR, ← key]
  have hR' : P.appCell R' (𝟙 A) l l =
      c'.symm ◇ q.push ob (Category.id_comp _) (Category.id_comp _) ◇ c' := by
    rw [hR', Cell.push_push _ _ _ (z₀ h₀) (z₀ h₁) (Category.id_comp _) (Category.id_comp _)
      ⟨pairBase g t, by rw [Category.assoc, hb, N.arg_g]⟩]
  -- the second factor commutes with the two cells
  have ob' : IsOver g t (P.app (g ≫ a) (𝟙 A) l) := eb ▸ ob
  have comm : ∀ c : Cell t b (P.app (g ≫ a) (𝟙 A) l),
      q.push ob (Category.id_comp _) (Category.id_comp _) ◇ c =
        c ◇ q.push ob' (Category.id_comp _) (Category.id_comp _) := fun c => by
    have := Cell.naturality ob ob' c q (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _)
    simpa only [Cell.res_id] using this
  refine ⟨R ◇ R'.symm, ?_⟩
  rw [P.appCell_trans _ _ _ _ l, P.appCell_symm, hR, hR', comm c', Cell.trans_assoc h, comm c,
    Cell.symm_trans_cancel]
  simp only [Cell.trans_assoc, Cell.trans_symm, Cell.trans_refl]

end Loop

end ComputationalPaths.PathCategories
