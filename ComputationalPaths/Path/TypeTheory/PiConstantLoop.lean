/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.SliceExponentials

/-!
# Loops of a constant function

The second step of `OrdinaryPiStrong.lean`.  Let `R y` be a family of loops of a point `a` of `E`,
for `y` in `A`.  `HasPi.constantLoop` gives a type `Q` of functions, with a value for each `y`, with
constant functions, and with a loop of the constant function at `a` whose value at `y` is `R y`, up
to the comparison of the constant functions with their values.

`Q` consists of the functions on *all* paths of `E` that start at `a`.  The value at `y` is the
value at the path `R y`.  For a point `x` near `a`, the constant function at `x` can be reached in
two ways from the one at `a`: by moving `a` to `x`, and by extensionality with the value `p` at the
path `p`, because the space of these paths is contractible.  Together they give the loop.
-/

namespace ComputationalPaths.PathCategories

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [PathCategory C]

variable {J A E : C} {g : A ⟶ J} [IsFib g] {e : E ⟶ J} [IsFib e] {a : J ⟶ E}

/-- Functions into `E`, evaluated at the points of one family `R` of loops of `a`, together with the
constant functions and a loop of the constant function at `a` whose value is `R`. -/
structure ConstantLoop (g : A ⟶ J) [IsFib g] (e : E ⟶ J) [IsFib e] (a : J ⟶ E)
    (R : Cell e (g ≫ a) (g ≫ a)) where
  /-- The type of functions. -/
  Q : C
  /-- The projection. -/
  q : Q ⟶ J
  fib : IsFib q
  /-- The value at `R y`, for `y` in `A`. -/
  val : Fp (q ≫ 𝟙 J) g ⟶ E
  val_e : val ≫ e = Fp.fst _ _ ≫ q
  /-- The constant functions. -/
  const : E ⟶ Q
  const_q : const ≫ q = e
  /-- The value of a constant function. -/
  beta (h : (Fp.fst (e ≫ 𝟙 J) g ≫ const) ≫ q ≫ 𝟙 J = Fp.snd (e ≫ 𝟙 J) g ≫ g) :
    Cell e (Fp.lift (Fp.fst (e ≫ 𝟙 J) g ≫ const) (Fp.snd (e ≫ 𝟙 J) g) h ≫ val) (Fp.fst _ _)
  /-- The loop. -/
  loop : Cell q (a ≫ const) (a ≫ const)
  /-- Its value. -/
  val_loop (hk : IsOver (Fp.base q (𝟙 J) g) e val) {y : A ⟶ Fp (q ≫ 𝟙 J) g}
    (h₁ : y ≫ Fp.fst _ _ = g ≫ a ≫ const) (h₂ : y ≫ Fp.snd _ _ = 𝟙 A) {z : A ⟶ E}
    (hz : y ≫ val = z) (h) (n : (g ≫ a) ≫ e ≫ 𝟙 J = 𝟙 A ≫ g) (k)
    (l : Fp.lift (g ≫ a) (𝟙 A) n ≫ Fp.fst _ _ = g ≫ a) :
    ((loop.res g rfl rfl).pair (𝟙 J) g h₁ h₁ rfl).push hk hz hz =
      (beta h).res (Fp.lift (g ≫ a) (𝟙 A) n) k l ◇ R ◇
        ((beta h).res (Fp.lift (g ≫ a) (𝟙 A) n) k l).symm

attribute [instance] ConstantLoop.fib

/-- **Every family of loops is the value of a loop of a constant function.**  Exponentials over the
objects are enough for this, because the functions are into the constant family `E`. -/
theorem HasSliceExponentials.constantLoop (hC : HasSliceExponentials C) (ha : a ≫ e = 𝟙 J) (R : Cell e (g ≫ a) (g ≫ a)) :
    Nonempty (ConstantLoop g e a R) := by
  obtain ⟨ρ, ρs, ρt, rfl⟩ := R.exists_res
  -- the paths that start at `a`
  let κ : E ⟶ Fp e e := Fp.lift (e ≫ a) (𝟙 E) (by rw [Category.assoc, ha]; simp)
  let V := Fp κ (Pa.m e)
  let y : V ⟶ E := Fp.fst _ _
  have Vs : Fp.snd κ (Pa.m e) ≫ Pa.s e = y ≫ e ≫ a := by
    rw [← Pa.m_fst, ← Category.assoc, ← Fp.w]; simp [κ, y]
  have Vt : Fp.snd κ (Pa.m e) ≫ Pa.t e = y := by
    rw [← Pa.m_snd, ← Category.assoc, ← Fp.w]; simp [κ, y]
  let pth : Cell e (y ≫ e ≫ a) y := (Cell.gen e).res (Fp.snd κ (Pa.m e)) Vs Vt
  -- the functions from these paths to `E`
  let X := Fp (y ≫ e) e
  let fX : X ⟶ V := Fp.fst _ _
  let out : X ⟶ E := Fp.snd _ _
  have hout : IsOver fX e out := ⟨y ≫ e, (Fp.w _ _).symm⟩
  have sq := Fp.isPullback κ (Pa.m e)
  obtain ⟨S⟩ := hC.piOver sq fX (Fp.isPullback_base y e e).flip
  let T := Fp e e
  let τ : T ⟶ E := Fp.fst _ _
  -- the constant functions
  let x : Fp (τ ≫ κ) (Pa.m e) ⟶ X := Fp.lift (Fp.base τ κ (Pa.m e)) (Fp.fst _ _ ≫ Fp.snd _ _) (by
    simp only [y]
    rw [← Category.assoc, Fp.base_fst, Category.assoc, Category.assoc]
    congr 1; exact Fp.w _ _)
  obtain ⟨c, hc, ⟨β⟩⟩ := S.exists_app τ (δ := τ ≫ κ) rfl x
    (by simp only [x, fX]; rw [Fp.lift_fst_assoc, Fp.base_fst])
    (by simp only [x, fX]; rw [Fp.lift_fst_assoc, Fp.base_snd])
  have hcO : IsOver τ S.e c := ⟨𝟙 _, by rw [hc, Category.comp_id]⟩
  have cU : (Fp.fst (τ ≫ κ) (Pa.m e) ≫ c) ≫ S.e ≫ κ = Fp.snd _ _ ≫ Pa.m e := by
    rw [Category.assoc, reassoc_of% hc, Fp.w]
  have hxo : x ≫ out = Fp.fst _ _ ≫ Fp.snd _ _ := Fp.lift_snd _ _ _
  let βo : Cell e (S.app (Fp.fst (τ ≫ κ) (Pa.m e) ≫ c) (Fp.snd _ _) cU ≫ out)
    (Fp.fst _ _ ≫ Fp.snd _ _) := β.push hout rfl hxo
  -- the comparison at a point `t` of `T` and a path `p`
  have cP : ∀ {W : C} {t : W ⟶ T} {p : W ⟶ Pa e}, t ≫ τ ≫ κ = p ≫ Pa.m e →
      (t ≫ c) ≫ S.e ≫ κ = p ≫ Pa.m e := fun h => by rw [Category.assoc, reassoc_of% hc, h]
  have eP : ∀ {W : C} {t : W ⟶ T} {p : W ⟶ Pa e} (h : t ≫ τ ≫ κ = p ≫ Pa.m e),
      Fp.lift t p h ≫ S.app (Fp.fst (τ ≫ κ) (Pa.m e) ≫ c) (Fp.snd _ _) cU =
        S.app (t ≫ c) p (cP h) :=
    fun h => by rw [S.comp_app]; exact S.app_congr (by simp) (by simp) _
  have eP' : ∀ {W : C} {t : W ⟶ T} {p : W ⟶ Pa e} (h : t ≫ τ ≫ κ = p ≫ Pa.m e),
      Fp.lift t p h ≫ S.app (Fp.fst (τ ≫ κ) (Pa.m e) ≫ c) (Fp.snd _ _) cU ≫ out =
        S.app (t ≫ c) p (cP h) ≫ out := fun h => by rw [← Category.assoc, eP h]
  have eQ : ∀ {W : C} {t : W ⟶ T} {p : W ⟶ Pa e} (h : t ≫ τ ≫ κ = p ≫ Pa.m e),
      Fp.lift t p h ≫ Fp.fst _ _ ≫ Fp.snd _ _ = t ≫ Fp.snd _ _ := fun h => by simp
  let bet : ∀ {W : C} {t : W ⟶ T} {p : W ⟶ Pa e} (h : t ≫ τ ≫ κ = p ≫ Pa.m e) {z : W ⟶ E}
      (_ : t ≫ Fp.snd _ _ = z), Cell e (S.app (t ≫ c) p (cP h) ≫ out) z :=
    fun {W t p} h {z} hz => βo.res _ (eP' h) ((eQ h).trans hz)
  -- the functions at `y` that are constant at `a` and at `y`
  let ta : E ⟶ T := Fp.lift (𝟙 E) (e ≫ a) (by rw [Category.assoc, ha]; simp)
  let ty : E ⟶ T := Fp.lift (𝟙 E) (𝟙 E) rfl
  have ta₁ : ta ≫ τ = 𝟙 E := Fp.lift_fst _ _ _
  have ty₁ : ty ≫ τ = 𝟙 E := Fp.lift_fst _ _ _
  have ta₂ : ta ≫ Fp.snd _ _ = e ≫ a := Fp.lift_snd _ _ _
  have ty₂ : ty ≫ Fp.snd _ _ = 𝟙 E := Fp.lift_snd _ _ _
  have pa : (y ≫ ta) ≫ τ ≫ κ = Fp.snd _ _ ≫ Pa.m e := by
    rw [Category.assoc, reassoc_of% ta₁, ← Fp.w]
  have py : (y ≫ ty) ≫ τ ≫ κ = Fp.snd _ _ ≫ Pa.m e := by
    rw [Category.assoc, reassoc_of% ty₁, ← Fp.w]
  have xf : ∀ {W : C} {t : W ⟶ T} {p : W ⟶ Pa e} (h : t ≫ τ ≫ κ = p ≫ Pa.m e),
      Fp.lift t p h ≫ x ≫ fX = Fp.lift (t ≫ τ) p (by rw [Category.assoc, h]) := fun h => by
    simp only [x, fX, Fp.lift_fst]; exact Fp.ext (by simp) (by simp)
  have xo : ∀ {W : C} {t : W ⟶ T} {p : W ⟶ Pa e} (h : t ≫ τ ≫ κ = p ≫ Pa.m e),
      Fp.lift t p h ≫ x ≫ out = t ≫ Fp.snd _ _ := fun h => by rw [hxo, eQ h]
  obtain ⟨γ, -⟩ := Cell.exists_pull (Fp.isPullback (y ≫ e) e).flip (y := Fp.lift (y ≫ ta) _ pa ≫ x)
    (y' := Fp.lift (y ≫ ty) _ py ≫ x)
    (by
      rw [Category.assoc, Category.assoc, xf, xf]
      exact Fp.ext (by simp [ta₁, ty₁]) (by simp))
    (z := y ≫ e ≫ a) (z' := y) (by rw [Category.assoc, xo, Category.assoc, ta₂])
    (by rw [Category.assoc, xo, Category.assoc, ty₂, Category.comp_id]) pth
  obtain ⟨X₀⟩ := S.exists_cell (a := ta ≫ c) (a' := ty ≫ c) (δ := κ)
    (by rw [Category.assoc, reassoc_of% hc, reassoc_of% ta₁])
    (by rw [Category.assoc, Category.assoc, hc, ta₁, ty₁])
    (β.res _ (by rw [eP pa]; exact S.app_congr (Category.assoc _ _ _) rfl _) rfl ◇ γ ◇
      (β.res _ (by rw [eP py]; exact S.app_congr (Category.assoc _ _ _) rfl _) rfl).symm)
  -- the value of a cell between constant functions, as a cell of `E`
  let vc : ∀ {W : C} {t t' : W ⟶ T} (Y : Cell S.e (t ≫ c) (t' ≫ c)) {p : W ⟶ Pa e}
      (h : t ≫ τ ≫ κ = p ≫ Pa.m e) (h' : t' ≫ τ ≫ κ = p ≫ Pa.m e) {z z' : W ⟶ E}
      (_ : t ≫ Fp.snd _ _ = z) (_ : t' ≫ Fp.snd _ _ = z'), Cell e z z' :=
    fun {W t t'} Y {p} h h' {z z'} hz hz' =>
      (bet h hz).symm ◇ (S.appCell sq Y p (cP h) (cP h')).push hout rfl rfl ◇ bet h' hz'
  have res_vc : ∀ {W W' : C} (σ : W' ⟶ W) {t t' : W ⟶ T} (Y : Cell S.e (t ≫ c) (t' ≫ c))
      {p : W ⟶ Pa e} (h : t ≫ τ ≫ κ = p ≫ Pa.m e) (h' : t' ≫ τ ≫ κ = p ≫ Pa.m e) {z z' : W ⟶ E}
      (hz : t ≫ Fp.snd _ _ = z) (hz' : t' ≫ Fp.snd _ _ = z') {s s' : W' ⟶ T}
      (hs : σ ≫ t = s) (hs' : σ ≫ t' = s') {p' : W' ⟶ Pa e} (hp : σ ≫ p = p') {r r' : W' ⟶ E}
      (l : σ ≫ z = r) (l' : σ ≫ z' = r') (k k') (n n'),
      (vc Y h h' hz hz').res σ l l' = vc (Y.res σ (y := s ≫ c) (y' := s' ≫ c)
        (by rw [← hs, Category.assoc]) (by rw [← hs', Category.assoc])) (p := p') k k' n n' := by
    intro W W' σ t t' Y p h h' z z' hz hz' s s' hs hs' p' hp r r' l l' k k' n n'
    subst hs hs' hp hz hz' l l'
    have a₁ : ∀ {t : W ⟶ T} (h : t ≫ τ ≫ κ = p ≫ Pa.m e) (k : (σ ≫ t) ≫ τ ≫ κ = (σ ≫ p) ≫ Pa.m e),
        σ ≫ S.app (t ≫ c) p (cP h) = S.app ((σ ≫ t) ≫ c) (σ ≫ p) (cP k) := fun h k => by
      rw [S.comp_app]; exact S.app_congr (Category.assoc _ _ _).symm rfl _
    have a₂ : ∀ {t : W ⟶ T} (h : t ≫ τ ≫ κ = p ≫ Pa.m e) (k : (σ ≫ t) ≫ τ ≫ κ = (σ ≫ p) ≫ Pa.m e),
        σ ≫ S.app (t ≫ c) p (cP h) ≫ out = S.app ((σ ≫ t) ≫ c) (σ ≫ p) (cP k) ≫ out := fun h k => by
      rw [← Category.assoc, a₁ h k]
    have a₃ : ∀ {t : W ⟶ T} (h : t ≫ τ ≫ κ = p ≫ Pa.m e) (k : (σ ≫ t) ≫ τ ≫ κ = (σ ≫ p) ≫ Pa.m e)
        (n), (bet h rfl).res σ (a₂ h k) rfl = bet k n := fun h k n => by
      simp only [bet]
      rw [Cell.res_res, Cell.res_congr (σ' := Fp.lift (σ ≫ _) (σ ≫ p) k)
        (Fp.ext (by simp) (by simp))]
    simp only [vc]
    rw [Cell.res_trans _ _ _ _ (a₂ h k), Cell.res_trans _ _ _ _ (a₂ h' k'), Cell.res_symm,
      a₃ h k (Category.assoc _ _ _), a₃ h' k' (Category.assoc _ _ _),
      Cell.res_push _ _ _ (a₁ h k) (a₁ h' k'),
      S.res_appCell sq σ Y p _ _ (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm rfl]
  have vc_trans : ∀ {W : C} {t t' t'' : W ⟶ T} (Y : Cell S.e (t ≫ c) (t' ≫ c))
      (Y' : Cell S.e (t' ≫ c) (t'' ≫ c)) {p : W ⟶ Pa e} (h : t ≫ τ ≫ κ = p ≫ Pa.m e)
      (h' : t' ≫ τ ≫ κ = p ≫ Pa.m e) (h'' : t'' ≫ τ ≫ κ = p ≫ Pa.m e) {z z' z'' : W ⟶ E}
      (hz : t ≫ Fp.snd _ _ = z) (hz' : t' ≫ Fp.snd _ _ = z') (hz'' : t'' ≫ Fp.snd _ _ = z''),
      vc (Y ◇ Y') h h'' hz hz'' = vc Y h h' hz hz' ◇ vc Y' h' h'' hz' hz'' := by
    intro W t t' t'' Y Y' p h h' h'' z z' z'' hz hz' hz''
    simp only [vc]
    rw [S.appCell_trans sq _ _ _ _ (cP h'), Cell.push_trans _ _ _ _ rfl]
    simp only [Cell.trans_assoc, Cell.trans_symm_cancel]
  have vc_symm : ∀ {W : C} {t t' : W ⟶ T} (Y : Cell S.e (t ≫ c) (t' ≫ c)) {p : W ⟶ Pa e}
      (h : t ≫ τ ≫ κ = p ≫ Pa.m e) (h' : t' ≫ τ ≫ κ = p ≫ Pa.m e) {z z' : W ⟶ E}
      (hz : t ≫ Fp.snd _ _ = z) (hz' : t' ≫ Fp.snd _ _ = z'),
      vc Y.symm h' h hz' hz = (vc Y h h' hz hz').symm := by
    intro W t t' Y p h h' z z' hz hz'
    simp only [vc]
    rw [S.appCell_symm, Cell.push_symm]
    simp only [Cell.trans_assoc, Cell.symm_trans_rev, Cell.symm_symm]
  have vc_push : ∀ {W : C} {t t' : W ⟶ T} (σ : Cell τ t t') {p : W ⟶ Pa e}
      (h : t ≫ τ ≫ κ = p ≫ Pa.m e) (h' : t' ≫ τ ≫ κ = p ≫ Pa.m e) (hk : IsOver τ e (Fp.snd _ _))
      {z z' : W ⟶ E} (hz : t ≫ Fp.snd _ _ = z) (hz' : t' ≫ Fp.snd _ _ = z'),
      vc (σ.push hcO rfl rfl) h h' hz hz' = σ.push hk hz hz' := by
    intro W t t' σ p h h' hk z z' hz hz'
    subst hz hz'
    have hx : IsOver (Fp.base τ κ (Pa.m e)) fX x := ⟨𝟙 _, by simp [x, fX]⟩
    have hx' : IsOver (Fp.base τ κ (Pa.m e)) e (x ≫ out) := by
      obtain ⟨m, hm⟩ := hout; obtain ⟨m', hm'⟩ := hx
      exact ⟨m' ≫ m, by rw [Category.assoc, hm, reassoc_of% hm']⟩
    have := S.natural sq (τ := τ) (δ := κ) (𝟙 E) (Category.id_comp _) (by rw [hc, Category.comp_id])
      hcO hx cU β σ rfl rfl h h' (cP h) (cP h') rfl rfl (eP h) (eP h')
    have := congrArg (fun z => z.push hout (y := S.app (t ≫ c) p (cP h) ≫ out)
      (y' := t' ≫ Fp.snd _ _) rfl (by rw [Category.assoc, xo])) this
    rw [Cell.push_trans _ _ _ _ rfl, Cell.push_trans _ _ _ (y' := t ≫ Fp.snd _ _) _
      (by rw [Category.assoc, xo])] at this
    have b₁ : ∀ {t : W ⟶ T} (h : t ≫ τ ≫ κ = p ≫ Pa.m e) (l),
        (β.res (Fp.lift t p h) (eP h) rfl).push hout rfl l = bet h rfl := fun h l => by
      simp only [bet]; rw [Cell.res_push _ _ _ (eP h) rfl]
    have b₂ : ∀ (l l'), ((σ.pair κ (Pa.m e) (Fp.lift_fst t p h) (Fp.lift_fst t' p h')
        (by simp)).push hx rfl rfl).push hout l l' = σ.push hk rfl rfl := fun l l' => by
      have hx₂ : IsOver (Fp.base τ κ (Pa.m e)) e (Fp.fst _ _ ≫ Fp.snd _ _) := hxo ▸ hx'
      rw [Cell.push_push _ _ _ _ _ _ _ hx', Cell.push_congr hxo,
        ← Cell.push_push Cell.isOver_fst hk _ (Fp.lift_fst t p h) (Fp.lift_fst t' p h') rfl rfl hx₂,
        Cell.push_pair]
    rw [b₁, b₁, b₂] at this
    simp only [vc]
    rw [this, Cell.symm_trans_cancel]
  -- the loop at `a` that the cell `X₀` leaves over
  let q₀ : V ⟶ J := y ≫ e
  let χ : Cell e (y ≫ e ≫ a) y := vc (X₀.res y (y := (y ≫ ta) ≫ c) (y' := (y ≫ ty) ≫ c)
    (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm) pa py
    (by rw [Category.assoc, ta₂]) (by rw [Category.assoc, ty₂, Category.comp_id])
  let c₀ : Cell e (y ≫ e ≫ a) (y ≫ e ≫ a) := χ ◇ pth.symm
  let ja : J ⟶ V := Fp.lift a (a ≫ Pa.r e) (by
    rw [Category.assoc, Pa.r_m]
    exact Fp.ext (by simp [κ, reassoc_of% ha]) (by simp [κ]))
  have ja₁ : ja ≫ y = a := Fp.lift_fst _ _ _
  have ja₂ : ja ≫ y ≫ e ≫ a = a := by rw [reassoc_of% ja₁, reassoc_of% ha]
  have : IsWeq ja := by
    let μ : V ⟶ Fp a (Pa.s e) := Fp.lift (y ≫ e) (Fp.snd _ _) (by rw [Vs, Category.assoc])
    have hμ : (Fp.snd a (Pa.s e) ≫ Pa.t e) ≫ e = Fp.fst _ _ := by
      rw [Category.assoc, ← Pa.s_p, ← Category.assoc, ← Fp.w, Category.assoc, ha, Category.comp_id]
    let μ' : Fp a (Pa.s e) ⟶ V := Fp.lift (Fp.snd _ _ ≫ Pa.t e) (Fp.snd _ _) (by
      refine Fp.ext ?_ (by simp [κ])
      rw [Category.assoc, Fp.lift_fst, ← Category.assoc _ e a, hμ, Fp.w, Category.assoc, Pa.m_fst])
    have : IsIso μ := ⟨μ', Fp.ext (by
        rw [Category.assoc, Fp.lift_fst, ← Category.assoc, Fp.lift_snd, Vt, Category.id_comp])
        (by simp [μ, μ']), Fp.ext (by
          rw [Category.assoc, Fp.lift_fst, ← Category.assoc, Fp.lift_fst, hμ, Category.id_comp])
        (by simp [μ, μ'])⟩
    have : IsWeq μ := isWeq_of_isIso μ
    refine isWeq_of_comp_right ja μ ?_
    have : ja ≫ μ = based e a := Fp.ext (by simp [ja, μ, y, ha]) (by simp [ja, μ])
    rw [this]; infer_instance
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : Cell e a a, c₁ = c₀.res ja ja₂ ja₂ := ⟨_, rfl⟩
  have hc₀ : c₀ = c₁.res (y ≫ e) (Category.assoc _ _ _) (Category.assoc _ _ _) := by
    refine Cell.ext_weq' ja ja₂ ja₂ ?_
    rw [Cell.res_res, Cell.res_congr (show ja ≫ y ≫ e = 𝟙 J by rw [reassoc_of% ja₁, ha]), ← hc₁]
    exact (Cell.res_id _ _ _).symm
  -- remove it
  let aa : J ⟶ T := a ≫ κ
  have aa₂ : aa ≫ Fp.snd _ _ = a := by simp [aa, κ]
  have ata : a ≫ ta = aa :=
    Fp.ext (by simp [ta, aa, κ, reassoc_of% ha]) (by simp [ta, aa, κ, reassoc_of% ha])
  have aty : a ≫ ty = aa := Fp.ext (by simp [ty, aa, κ, reassoc_of% ha]) (by simp [ty, aa, κ])
  have h2 : IsOver τ e (Fp.snd _ _) := ⟨e, (Fp.w _ _).symm⟩
  obtain ⟨c₂, hc₂⟩ := Cell.exists_pull (Fp.isPullback e e).flip (y := aa) (y' := aa) rfl aa₂ aa₂ c₁
  let Al : Cell S.e (aa ≫ c) (aa ≫ c) := (c₂.push hcO rfl rfl).symm ◇
    X₀.res a (by rw [← ata, Category.assoc]) (by rw [← aty, Category.assoc])
  have hρ : (g ≫ aa) ≫ τ ≫ κ = ρ ≫ Pa.m e := by
    refine Fp.ext ?_ ?_
    · simp [aa, κ, τ, reassoc_of% ha, ρs]
    · simp [aa, κ, τ, reassoc_of% ha, ρt]
  have gz : (g ≫ aa) ≫ Fp.snd _ _ = g ≫ a := by rw [Category.assoc, aa₂]
  have hAl : vc (Al.res g (y := (g ≫ aa) ≫ c) (y' := (g ≫ aa) ≫ c) (Category.assoc _ _ _).symm
      (Category.assoc _ _ _).symm) hρ hρ gz gz = (Cell.gen e).res ρ ρs ρt := by
    let pt : A ⟶ V := Fp.lift (g ≫ a) ρ (by
      rw [← hρ]; simp only [aa, τ, κ, Category.assoc, Fp.lift_fst_assoc, reassoc_of% ha])
    have pt₁ : pt ≫ y = g ≫ a := Fp.lift_fst _ _ _
    have pt₂ : pt ≫ y ≫ e ≫ a = g ≫ a := by rw [reassoc_of% pt₁, reassoc_of% ha]
    have pt₃ : pt ≫ y ≫ e = g := by rw [reassoc_of% pt₁, ha, Category.comp_id]
    have hχ : χ = c₁.res (y ≫ e) (Category.assoc _ _ _) (Category.assoc _ _ _) ◇ pth := by
      rw [← hc₀]; simp only [c₀]; rw [Cell.trans_assoc, Cell.symm_trans, Cell.trans_refl]
    have hχ' := congrArg (fun z => z.res pt pt₂ pt₁) hχ
    simp only [χ] at hχ'
    rw [res_vc pt _ pa py (by rw [Category.assoc, ta₂])
        (by rw [Category.assoc, ty₂, Category.comp_id]) (s := g ≫ aa) (s' := g ≫ aa)
        (by rw [← Category.assoc, pt₁, Category.assoc, ata])
        (by rw [← Category.assoc, pt₁, Category.assoc, aty]) (Fp.lift_snd _ _ _) _ _ hρ hρ gz gz,
      Cell.res_trans _ _ _ _ pt₂, Cell.res_res, Cell.res_res, Cell.res_res, Cell.res_congr pt₃,
      Cell.res_congr (σ := pt ≫ Fp.snd _ _) (Fp.lift_snd _ _ _)] at hχ'
    simp only [Al]
    rw [Cell.res_trans _ _ _ _ (Category.assoc _ _ _).symm, Cell.res_symm,
      Cell.res_push _ _ _ rfl rfl, vc_trans _ _ hρ hρ hρ gz gz gz, vc_symm _ hρ hρ gz gz,
      vc_push _ hρ hρ h2 gz gz,
      Cell.res_res]
    have e₁ : (c₂.res g rfl rfl).push h2 gz gz = c₁.res g rfl rfl := by
      have := congrArg (fun z => z.res g rfl rfl) hc₂
      rwa [Cell.res_push _ _ _ rfl rfl] at this
    have e₂ : ∀ (l l'), vc (t := g ≫ aa) (t' := g ≫ aa) (X₀.res (g ≫ a) l l') hρ hρ gz gz =
        c₁.res g rfl rfl ◇ (Cell.gen e).res ρ ρs ρt := fun l l' => by
      rw [← hχ', Cell.res_congr pt₁]
    rw [e₁, e₂, Cell.symm_trans_cancel]
  -- the functions at `a`
  let Q := Fp a S.e
  let q : Q ⟶ J := Fp.fst _ _
  have hvq : Fp.snd a S.e ≫ S.e = q ≫ a := (Fp.w _ _).symm
  have cv : (Fp.fst (q ≫ 𝟙 J) g ≫ Fp.snd a S.e) ≫ S.e ≫ κ =
      (Fp.snd (q ≫ 𝟙 J) g ≫ ρ) ≫ Pa.m e := by
    have w : Fp.fst (q ≫ 𝟙 J) g ≫ q = Fp.snd _ _ ≫ g := by rw [← Fp.w]; simp
    rw [Category.assoc, reassoc_of% hvq, reassoc_of% w]
    have := congrArg (Fp.snd (q ≫ 𝟙 J) g ≫ ·) hρ
    simpa [aa, τ, κ, reassoc_of% ha] using this
  let val : Fp (q ≫ 𝟙 J) g ⟶ E := S.app (Fp.fst _ _ ≫ Fp.snd a S.e) (Fp.snd _ _ ≫ ρ) cv ≫ out
  let const : E ⟶ Q := Fp.lift e (κ ≫ c) (by rw [Category.assoc, hc]; simp [κ, τ])
  have const_v : const ≫ Fp.snd a S.e = κ ≫ c := Fp.lift_snd _ _ _
  have hE : (Fp.fst (e ≫ 𝟙 J) g ≫ κ) ≫ τ ≫ κ = (Fp.snd (e ≫ 𝟙 J) g ≫ ρ) ≫ Pa.m e := by
    have w : Fp.fst (e ≫ 𝟙 J) g ≫ e = Fp.snd _ _ ≫ g := by rw [← Fp.w]; simp
    have := congrArg (Fp.snd (e ≫ 𝟙 J) g ≫ ·) hρ
    rw [Category.assoc (Fp.snd _ _), ← hρ]
    simp [aa, τ, κ, reassoc_of% ha, reassoc_of% w]
  have eβ : ∀ h, S.app ((Fp.fst (e ≫ 𝟙 J) g ≫ κ) ≫ c) (Fp.snd _ _ ≫ ρ) (cP hE) ≫ out =
      Fp.lift (Fp.fst (e ≫ 𝟙 J) g ≫ const) (Fp.snd (e ≫ 𝟙 J) g) h ≫ val := fun h => by
    simp only [val]
    rw [← Category.assoc, S.comp_app]
    congr 1
    exact S.app_congr (by simp [const_v]) (by simp) _
  have eκ : (Fp.fst (e ≫ 𝟙 J) g ≫ κ) ≫ Fp.snd _ _ = Fp.fst _ _ := by simp [κ]
  have al : (a ≫ const) ≫ Fp.snd a S.e = aa ≫ c := by
    rw [Category.assoc, const_v, ← Category.assoc]
  obtain ⟨L, hL⟩ := Cell.exists_pull (Fp.isPullback a S.e).flip (y := a ≫ const) (y' := a ≫ const)
    rfl al al Al
  refine ⟨{
    Q := Q, q := q, fib := inferInstance, val := val
    val_e := ?_
    const := const
    const_q := Fp.lift_fst _ _ _
    beta := fun h => (bet hE eκ).res (𝟙 _) ((Category.id_comp _).trans (eβ h)) (Category.id_comp _)
    loop := L
    val_loop := ?_ }⟩
  · have w : out ≫ e = fX ≫ y ≫ e := (Fp.w _ _).symm
    simp only [val]
    rw [Category.assoc, w, S.app₁_assoc]
    simp only [Category.assoc]
    rw [reassoc_of% hvq, ha, Category.comp_id]
  · intro hk y₁ h₁ h₂ z hz h n k l
    have av : ∀ (n) , y₁ ≫ S.app (Fp.fst _ _ ≫ Fp.snd a S.e) (Fp.snd _ _ ≫ ρ) cv =
        S.app ((g ≫ aa) ≫ c) ρ n := fun n => by
      rw [S.comp_app]
      exact S.app_congr (by rw [reassoc_of% h₁, const_v]; simp only [aa, Category.assoc])
        (by rw [reassoc_of% h₂]) _
    obtain rfl : z = S.app ((g ≫ aa) ≫ c) ρ (cP hρ) ≫ out := by
      rw [← hz, ← av (cP hρ), Category.assoc]
    have w₀ : (Fp.fst (𝟙 J) g ≫ a) ≫ κ = (Fp.snd (𝟙 J) g ≫ ρ) ≫ Pa.m e := by
      have w : Fp.fst (𝟙 J) g = Fp.snd _ _ ≫ g := by rw [← Fp.w]; simp
      have := congrArg (Fp.snd (𝟙 J) g ≫ ·) hρ
      rw [w]; simpa [aa, τ, κ, reassoc_of% ha] using this
    have hk₁ : IsOver (Fp.base q (𝟙 J) g) fX
        (S.app (Fp.fst _ _ ≫ Fp.snd a S.e) (Fp.snd _ _ ≫ ρ) cv) := by
      refine ⟨Fp.lift (Fp.fst _ _ ≫ a) (Fp.snd _ _ ≫ ρ) w₀, ?_⟩
      rw [S.app_over sq]
      exact Fp.ext (by rw [sq.lift_fst]; simp [hvq]) (by rw [sq.lift_snd]; simp)
    have hsnd : IsOver q S.e (Fp.snd a S.e) := ⟨a, hvq⟩
    have hv : IsOver (Fp.base q (𝟙 J) g) S.e (Fp.fst _ _ ≫ Fp.snd a S.e) :=
      ⟨Fp.fst _ _ ≫ a, by simp [hvq]⟩
    have e₀ : ∀ n n', ((L.res g rfl rfl).pair (𝟙 J) g h₁ h₁ rfl).push hv n n' =
        Al.res g (y := (g ≫ aa) ≫ c) (y' := (g ≫ aa) ≫ c) (Category.assoc _ _ _).symm
          (Category.assoc _ _ _).symm := fun n n' => by
      refine (Cell.push_push Cell.isOver_fst hsnd _ h₁ h₁
        (by rw [Category.assoc, Category.assoc, const_v]; simp only [aa, Category.assoc])
        (by rw [Category.assoc, Category.assoc, const_v]; simp only [aa, Category.assoc])
        hv).symm.trans
          ?_
      rw [Cell.push_pair, ← hL, Cell.res_push _ _ _ rfl rfl]
    have e₁ := S.push_app sq cv (u := Fp.fst (𝟙 J) g ≫ a) (by simp [hvq])
      (i₀ := Fp.snd (𝟙 J) g ≫ ρ) (by simp) w₀ hv hk₁
      ((L.res g rfl rfl).pair (𝟙 J) g h₁ h₁ rfl) (b := (g ≫ aa) ≫ c) (b' := (g ≫ aa) ≫ c)
      (by rw [reassoc_of% h₁, const_v]; simp only [aa, Category.assoc])
      (by rw [reassoc_of% h₁, const_v]; simp only [aa, Category.assoc]) (m := ρ) (cP hρ) (cP hρ)
      (av _) (av _) (by rw [reassoc_of% h₂])
    rw [e₀] at e₁
    have e₂ := Cell.push_push hk₁ hout ((L.res g rfl rfl).pair (𝟙 J) g h₁ h₁ rfl) (av (cP hρ))
      (av (cP hρ))
      rfl rfl hk
    rw [e₁] at e₂
    have e₃ : ((bet hE eκ).res (𝟙 _) ((Category.id_comp _).trans (eβ h)) (Category.id_comp _)).res
        (Fp.lift (g ≫ a) (𝟙 A) n) k l = bet hρ gz := by
      simp only [bet]
      rw [Cell.res_res, Cell.res_res, Cell.res_congr (σ' := Fp.lift (g ≫ aa) ρ hρ)
        (Fp.ext (by simp [aa]) (by simp))]
    rw [← e₂, e₃, ← hAl]
    simp only [vc, Cell.trans_assoc, Cell.trans_symm_cancel, Cell.trans_symm, Cell.trans_refl]

/-- The same, if all ordinary homotopy Pi-types exist. -/
theorem HasPi.constantLoop (hC : HasPi C) (ha : a ≫ e = 𝟙 J) (R : Cell e (g ≫ a) (g ≫ a)) :
    Nonempty (ConstantLoop g e a R) :=
  HasSliceExponentials.constantLoop hC.hasSliceExponentials ha R

end ComputationalPaths.PathCategories
