/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.TorsionGroupoids

/-!
# Homotopies of torsion groupoids are isomorphisms of functors

In the path category of the small torsion groupoids (`TorsionGroupoids.lean`):

* `homotopic_iff`: two maps are homotopic exactly when they are isomorphic functors;
* `IsStrongExponential.exists_map`: if `ε : E × X ⟶ Y` is a strong homotopy exponential, every
  transformation between the evaluations of `f, g : T ⟶ E` comes from one between `f` and `g`.

The second statement has to hold for every choice of path objects.  The tool is the *line* of a
path object, a transformation from the start to the end of the paths that is trivial at the trivial
paths (`exists_line`).  Homotopies over the end points do not change it (`line_eq`), a map of two
arguments sends lines to lines (`line_map`), and every transformation is the line of a map into the
paths (`line_lift`).
-/

namespace ComputationalPaths.PathCategories

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

/-! ## Lines -/

/-- Two transformations that agree on the image of an essentially surjective functor are equal. -/
theorem natTrans_eq {W P Y : Type*} [Category W] [Category P] [Category Y] (r : W ⥤ P) [r.EssSurj]
    {F G : P ⥤ Y} {a b : F ⟶ G} (h : ∀ w, a.app (r.obj w) = b.app (r.obj w)) : a = b := by
  ext p
  have e := r.objObjPreimageIso p
  rw [← cancel_epi (F.map e.hom), a.naturality, b.naturality, h]

/-- Between the start and the end of paths there is a transformation that is trivial at the trivial
paths.  This is the *line* of the paths. -/
theorem exists_line {X P : Type*} [Groupoid X] [Groupoid P] (r : X ⥤ P) (s t : P ⥤ X)
    (hr : r.IsEquivalence) (hs : r ⋙ s = 𝟭 X) (ht : r ⋙ t = 𝟭 X) :
    ∃ θ : s ⟶ t, ∀ x, θ.app (r.obj x) =
      eqToHom (congrArg (fun K : X ⥤ X => K.obj x) (hs.trans ht.symm)) := by
  obtain ⟨θ, h⟩ := ((Functor.whiskeringLeft X P X).obj r).map_surjective
    (eqToHom (hs.trans ht.symm) : r ⋙ s ⟶ r ⋙ t)
  refine ⟨θ, fun x => ?_⟩
  have := congrArg (fun η : r ⋙ s ⟶ r ⋙ t => η.app x) h
  exact this.trans (eqToHom_app _ _)

/-- The functor into arrows that a transformation gives. -/
def arrowFunctor {K X : Type*} [Category K] [Category X] {F G : K ⥤ X} (ζ : F ⟶ G) :
    K ⥤ Arrow X where
  obj k := Arrow.mk (ζ.app k)
  map f := Arrow.homMk (F.map f) (G.map f) (ζ.naturality f)
  map_id k := Arrow.hom_ext _ _ (F.map_id k) (G.map_id k)
  map_comp f g := Arrow.hom_ext _ _ (F.map_comp f g) (G.map_comp f g)

/-- Take paths `P` in `Y` with a line `θ`, and paths `R` between paths with the same ends.  The two
ends of `R` have the same line. -/
theorem line_eq {P R Y : Type*} [Groupoid P] [Groupoid R] [Groupoid Y] {s t : P ⥤ Y}
    {a b : R ⥤ P} (r : P ⥤ R) (hr : r.IsEquivalence) (ha : r ⋙ a = 𝟭 P) (hb : r ⋙ b = 𝟭 P)
    (hs : a ⋙ s = b ⋙ s) (ht : a ⋙ t = b ⋙ t) (θ : s ⟶ t) (j : R) :
    θ.app (a.obj j) ≍ θ.app (b.obj j) := by
  obtain ⟨η, hη⟩ := exists_line r a b hr ha hb
  have h₁ : Functor.whiskerRight η s = eqToHom hs := natTrans_eq r fun p => by
    rw [Functor.whiskerRight_app, hη, eqToHom_map, eqToHom_app]
  have h₂ : Functor.whiskerRight η t = eqToHom ht := natTrans_eq r fun p => by
    rw [Functor.whiskerRight_app, hη, eqToHom_map, eqToHom_app]
  have h₁' := congrArg (fun ξ : a ⋙ s ⟶ b ⋙ s => ξ.app j) h₁
  have h₂' := congrArg (fun ξ : a ⋙ t ⟶ b ⋙ t => ξ.app j) h₂
  simp only [Functor.whiskerRight_app, eqToHom_app] at h₁' h₂'
  have h := θ.naturality (η.app j)
  rw [h₁', h₂'] at h
  exact ((comp_eqToHom_heq _ _).symm.trans (heq_of_eq h.symm)).trans (eqToHom_comp_heq _ _)

/-- A transformation between composites with an isofibration comes from one before it. -/
theorem IsoFib.exists_lift {K A B : Type*} [Groupoid K] [Groupoid A] [Groupoid B] {p : A ⥤ B}
    (hp : IsoFib p) (H₀ : K ⥤ A) (F : K ⥤ B) (α : H₀ ⋙ p ⟶ F) :
    ∃ (H : K ⥤ A) (e : H ⋙ p = F) (β : H₀ ⟶ H), ∀ k, p.map (β.app k) =
      α.app k ≫ eqToHom (congrArg (fun J : K ⥤ B => J.obj k) e.symm) := by
  choose a f h using fun k => hp (H₀.obj k) (α.app k)
  have h₁ : ∀ k, p.obj (a k) = F.obj k := fun k => congrArg Sigma.fst (h k)
  have key : ∀ {x : B} {y y' : B} (g : x ⟶ y) (g' : x ⟶ y') (e : (⟨y, g⟩ : Σ y, x ⟶ y) = ⟨y', g'⟩),
      g = g' ≫ eqToHom (congrArg Sigma.fst e).symm := by
    rintro x y y' g g' e; cases e; simp
  have h₂ : ∀ k, p.map (f k) = α.app k ≫ eqToHom (h₁ k).symm := fun k => key _ _ (h k)
  let H : K ⥤ A :=
    { obj := a
      map := fun {k l} g => inv (f k) ≫ H₀.map g ≫ f l
      map_id := fun k => by simp
      map_comp := fun g g' => by simp }
  have e : H ⋙ p = F := CategoryTheory.Functor.ext h₁ fun k l g => by
    change p.map (inv (f k) ≫ H₀.map g ≫ f l) = _
    rw [p.map_comp, p.map_comp, Functor.map_inv, IsIso.inv_comp_eq, h₂, h₂]
    have := α.naturality g
    change p.map (H₀.map g) ≫ α.app l = α.app k ≫ F.map g at this
    rw [← Category.assoc, this]; simp
  exact ⟨H, e, { app := f, naturality := fun k l g => by simp [H] }, h₂⟩

/-- The first part of a transport between pairs. -/
theorem eqToHom_fst {A B : Type*} [Category A] [Category B] {x y : A × B} (h : x = y) :
    (eqToHom h).1 = eqToHom (congrArg Prod.fst h) := by subst h; rfl

/-- The second part of a transport between pairs. -/
theorem eqToHom_snd {A B : Type*} [Category A] [Category B] {x y : A × B} (h : x = y) :
    (eqToHom h).2 = eqToHom (congrArg Prod.snd h) := by subst h; rfl

/-- A line at the points of a functor. -/
noncomputable def lineIso {K P X : Type*} [Groupoid K] [Groupoid P] [Groupoid X] (H : K ⥤ P)
    {s t : P ⥤ X} (θ : s ⟶ t) : H ⋙ s ≅ H ⋙ t :=
  NatIso.ofComponents (fun k => asIso (θ.app (H.obj k))) fun f => θ.naturality (H.map f)

/-- Every transformation `ζ` is the line of a functor into the paths, with the same ends. -/
theorem line_lift {K P Y : Type*} [Groupoid K] [Groupoid P] [Groupoid Y] (r : Y ⥤ P) {s t : P ⥤ Y}
    (hs : r ⋙ s = 𝟭 Y) (ht : r ⋙ t = 𝟭 Y) (θ : s ⟶ t)
    (hθ : ∀ y, θ.app (r.obj y) = eqToHom (congrArg (fun K : Y ⥤ Y => K.obj y) (hs.trans ht.symm)))
    (hp : IsoFib (Functor.prod' s t)) {F G : K ⥤ Y} (ζ : F ⟶ G) :
    ∃ H : K ⥤ P, H ⋙ s = F ∧ H ⋙ t = G ∧ ∀ k, θ.app (H.obj k) ≍ ζ.app k := by
  have es : ∀ y, s.obj (r.obj y) = y := fun y => congrArg (fun K : Y ⥤ Y => K.obj y) hs
  have et : ∀ y, t.obj (r.obj y) = y := fun y => congrArg (fun K : Y ⥤ Y => K.obj y) ht
  let α : (F ⋙ r) ⋙ Functor.prod' s t ⟶ Functor.prod' F G :=
    { app := fun k => (eqToHom (es _), eqToHom (et _) ≫ ζ.app k)
      naturality := fun k l f => by
        refine Prod.ext ?_ ?_
        · have := Functor.congr_hom hs (F.map f)
          change s.map (r.map (F.map f)) = _ ≫ F.map f ≫ _ at this
          change s.map (r.map (F.map f)) ≫ eqToHom (es _) = eqToHom (es _) ≫ F.map f
          rw [this]; simp
        · have := Functor.congr_hom ht (F.map f)
          change t.map (r.map (F.map f)) = _ ≫ F.map f ≫ _ at this
          change t.map (r.map (F.map f)) ≫ eqToHom (et _) ≫ ζ.app l =
            (eqToHom (et _) ≫ ζ.app k) ≫ G.map f
          rw [this, Category.assoc (eqToHom _) (ζ.app k), ← ζ.naturality]; simp }
  obtain ⟨H, e, β, hβ⟩ := hp.exists_lift (F ⋙ r) (Functor.prod' F G) α
  refine ⟨H, congrArg (fun J => J ⋙ CategoryTheory.Prod.fst Y Y) e,
    congrArg (fun J => J ⋙ CategoryTheory.Prod.snd Y Y) e, fun k => ?_⟩
  have h₁ : s.map (β.app k) = _ := congrArg Prod.fst (hβ k)
  have h₂ : t.map (β.app k) = _ := congrArg Prod.snd (hβ k)
  have n := θ.naturality (β.app k)
  change s.map (β.app k) ≫ θ.app (H.obj k) = θ.app (r.obj (F.obj k)) ≫ t.map (β.app k) at n
  rw [h₁, h₂, hθ, prod_comp, eqToHom_fst, eqToHom_snd] at n
  simp only [α, eqToHom_trans_assoc, eqToHom_trans, Category.assoc] at n
  exact ((eqToHom_comp_heq _ _).symm.trans (heq_of_eq n)).trans
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))

/-- A functor of two arguments sends transports to an identity. -/
theorem map_heq_id {E X Y : Type*} [Category E] [Category X] [Category Y] (ε : E × X ⥤ Y)
    {e e₁ e₂ : E} {x x₁ x₂ : X} (h₁ : e₁ = e) (h₂ : e₂ = e) (k₁ : x₁ = x) (k₂ : x₂ = x) :
    ε.map (X := (e₁, x₁)) (Y := (e₂, x₂)) (eqToHom (h₁.trans h₂.symm), eqToHom (k₁.trans k₂.symm)) ≍
      𝟙 (ε.obj (e, x)) := by
  subst h₁ h₂ k₁ k₂; exact heq_of_eq (ε.map_id (e₂, x₂))

/-- A transport in the second argument can be left out. -/
theorem map_heq {E X Y : Type*} [Category E] [Category X] [Category Y] (ε : E × X ⥤ Y)
    {e₁ e₂ : E} (u : e₁ ⟶ e₂) {x x₁ x₂ : X} (k₁ : x₁ = x) (k₂ : x₂ = x) :
    ε.map (X := (e₁, x₁)) (Y := (e₂, x₂)) (u, eqToHom (k₁.trans k₂.symm)) ≍
      ε.map (X := (e₁, x)) (Y := (e₂, x)) (u, 𝟙 x) := by
  subst k₁ k₂; exact HEq.rfl

/-- A transport is an identity. -/
theorem eqToHom_heq_id' {X : Type*} [Category X] {x x₁ x₂ : X} (h₁ : x₁ = x) (h₂ : x₂ = x) :
    eqToHom (h₁.trans h₂.symm) ≍ 𝟙 x := by subst h₁ h₂; exact HEq.rfl

/-- A functor of two arguments and its action on paths agree on lines, if they do at the trivial
paths. -/
theorem line_map {E X Y P Q O : Type*} [Groupoid E] [Groupoid X] [Groupoid Y] [Groupoid P]
    [Groupoid Q] [Groupoid O] (ε : E × X ⥤ Y) (M : P × Q ⥤ O) (r : E ⥤ P) (r' : X ⥤ Q)
    (hr : r.IsEquivalence) (hr' : r'.IsEquivalence) {s t : P ⥤ E} {s' t' : Q ⥤ X} {s₀ t₀ : O ⥤ Y}
    (θ : s ⟶ t) (θ' : s' ⟶ t') (θ₀ : s₀ ⟶ t₀) (hs : M ⋙ s₀ = s.prod s' ⋙ ε)
    (ht : M ⋙ t₀ = t.prod t' ⋙ ε) (h : ∀ e x, θ₀.app (M.obj (r.obj e, r'.obj x)) ≍
      ε.map (X := (s.obj (r.obj e), s'.obj (r'.obj x))) (Y := (t.obj (r.obj e), t'.obj (r'.obj x)))
        (θ.app (r.obj e), θ'.app (r'.obj x))) (p : P) (q : Q) :
    θ₀.app (M.obj (p, q)) ≍ ε.map (X := (s.obj p, s'.obj q)) (Y := (t.obj p, t'.obj q))
      (θ.app p, θ'.app q) := by
  have : (r.prod r').EssSurj := ⟨fun w =>
    ⟨(r.objPreimage w.1, r'.objPreimage w.2),
      ⟨(r.objObjPreimageIso w.1).prod (r'.objObjPreimageIso w.2)⟩⟩⟩
  have e : Functor.whiskerLeft M θ₀ =
      eqToHom hs ≫ Functor.whiskerRight (NatTrans.prod θ θ') ε ≫ eqToHom ht.symm :=
    natTrans_eq (r.prod r') fun w => by
      rw [← heq_iff_eq]
      refine (h w.1 w.2).trans ?_
      simp only [NatTrans.comp_app, eqToHom_app]
      exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
  have := congrArg (fun η : M ⋙ s₀ ⟶ M ⋙ t₀ => η.app (p, q)) e
  simp only [NatTrans.comp_app, eqToHom_app] at this
  exact (heq_of_eq this).trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))

/-! ## Homotopies of torsion groupoids -/

variable {X Y E : TorsionGroupoid}

/-- A map of two arguments, as a functor. -/
abbrev toFunctor₂ (ε : E ⊗ X ⟶ Y) : E.of × X.of ⥤ Y.of := ε

/-- Maps of torsion groupoids are homotopic exactly when they are isomorphic functors. -/
theorem homotopic_iff (F G : X ⟶ Y) :
    Homotopic F G ↔ Nonempty (Iso (C := X.of ⥤ Y.of) F G) := by
  constructor
  · rintro ⟨P, H, rfl, rfl⟩
    obtain ⟨θ, -⟩ := exists_line P.r P.s P.t P.weq P.r_s P.r_t
    exact ⟨lineIso H θ⟩
  · rintro ⟨ζ⟩
    exact ⟨TorsionGroupoid.pathObject Y, arrowFunctor ζ.hom, rfl, rfl⟩

/-- Homotopies over the end points have the same line. -/
theorem FibHomotopic.line_heq {P : PathObject Y} {U V : X ⟶ P.obj}
    (h : FibHomotopic (lift P.s P.t) U V)
    (θ : Quiver.Hom (V := P.obj.of ⥤ Y.of) P.s P.t) (x : X.of) :
    θ.app (Functor.obj U x) ≍ θ.app (Functor.obj V x) := by
  obtain ⟨R, J, rfl, rfl⟩ := h
  exact line_eq R.r R.weq R.r_s R.r_t (congrArg (fun k => k ≫ fst Y Y) R.over)
    (congrArg (fun k => k ≫ snd Y Y) R.over) θ _

/-- **Evaluation at a strong homotopy exponential is full**: every transformation between the
evaluations of `f` and `g` comes from a transformation between `f` and `g`. -/
theorem IsStrongExponential.exists_map {ε : E ⊗ X ⟶ Y} (h : IsStrongExponential ε)
    (T : TorsionGroupoid) (f g : T ⟶ E)
    (ζ : Quiver.Hom (V := T.of × X.of ⥤ Y.of) ((f ▷ X) ≫ ε) ((g ▷ X) ≫ ε)) :
    ∃ ξ : Quiver.Hom (V := T.of ⥤ E.of) f g, ∀ (t : T.of) (x : X.of),
      (toFunctor₂ ε).map (X := (Functor.obj f t, x)) (Y := (Functor.obj g t, x)) (ξ.app t, 𝟙 x) =
        ζ.app (t, x) := by
  obtain ⟨-, P, Q, O, M, full⟩ := h
  obtain ⟨θO, hO⟩ := exists_line O.r O.s O.t O.weq O.r_s O.r_t
  obtain ⟨θP, hP⟩ := exists_line P.r P.s P.t P.weq P.r_s P.r_t
  obtain ⟨θQ, hQ⟩ := exists_line Q.r Q.s Q.t Q.weq Q.r_s Q.r_t
  obtain ⟨H, hs, ht, hH⟩ := line_lift O.r O.r_s O.r_t θO hO O.fib ζ
  obtain ⟨K, rfl, rfl, hK⟩ := full T f g H hs ht
  refine ⟨Functor.whiskerLeft (C := T.of) (D := P.obj.of) K θP, fun t x => ?_⟩
  have key := line_map (toFunctor₂ ε) (toFunctor₂ M.map) P.r Q.r P.weq Q.weq θP θQ θO
    M.map_s M.map_t fun e x => (M.map_r.line_heq θO (e, x)).trans (by
      have eP := congrArg (fun J : E.of ⥤ E.of => J.obj e) P.r_s
      have eP' := congrArg (fun J : E.of ⥤ E.of => J.obj e) P.r_t
      have eQ := congrArg (fun J : X.of ⥤ X.of => J.obj x) Q.r_s
      have eQ' := congrArg (fun J : X.of ⥤ X.of => J.obj x) Q.r_t
      have eO := congrArg (fun J : Y.of ⥤ Y.of => J.obj ((toFunctor₂ ε).obj (e, x))) O.r_s
      have eO' := congrArg (fun J : Y.of ⥤ Y.of => J.obj ((toFunctor₂ ε).obj (e, x))) O.r_t
      rw [hP, hQ]
      exact ((heq_of_eq (hO _)).trans (eqToHom_heq_id' eO eO')).trans
        (map_heq_id (toFunctor₂ ε) eP eP' eQ eQ').symm)
  have h₁ := hK.line_heq θO (t, x)
  have h₂ := hH (t, x)
  have h₃ := key (Functor.obj K t) (Functor.obj Q.r x)
  refine eq_of_heq (HEq.trans ?_ (h₃.symm.trans (h₁.trans h₂)))
  rw [hQ]
  exact (map_heq (toFunctor₂ ε) _ (congrArg (fun J : X.of ⥤ X.of => J.obj x) Q.r_s)
    (congrArg (fun J : X.of ⥤ X.of => J.obj x) Q.r_t)).symm

end ComputationalPaths.PathCategories
