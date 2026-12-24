/-
# Kan Extensions in the Path Category

Derived lemmas for Kan extensions of path functors, including identity and
composition constructions and adjunction-style universal properties.  On the pointwise
formulas the inverse of a path acts by the inverse function only if the path has no steps
(`pointwiseLeftKanMap_symm_iff`, `pointwiseRightKanMap_symm_iff`).
-/

import ComputationalPaths.Path.KanExtension
import ComputationalPaths.Path.YonedaLemma
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths
namespace Path

universe u v

/-! ## Path-category functors -/

namespace PathCategoryFunctor

variable {A B C : Type u}

/-- Identity path-category functor. -/
noncomputable def id (A : Type u) : PathCategoryFunctor A A where
  obj := fun a => a
  map := fun {a b} p => p
  map_id := by intro a; rfl
  map_comp := by intro a b c p q; rfl

/-- Composition of path-category functors. -/
noncomputable def comp (F : PathCategoryFunctor A B) (G : PathCategoryFunctor B C) :
    PathCategoryFunctor A C where
  obj := fun a => G.obj (F.obj a)
  map := fun {a b} p => G.map (F.map p)
  map_id := by
    intro a
    simp only [F.map_id]
    exact G.map_id (F.obj a)
  map_comp := by
    intro a b c p q
    simp only [F.map_comp]
    exact G.map_comp (F.map p) (F.map q)

end PathCategoryFunctor

/-! ## Natural transformations -/

namespace PathNatTrans

variable {A : Type u}

/-- Vertical composition of natural transformations. -/
noncomputable def vcomp {F G H : PathFunctor.{u, v} (A := A)}
    (η : PathNatTrans F G) (θ : PathNatTrans G H) :
    PathNatTrans F H where
  app := fun a x => θ.app a (η.app a x)
  naturality := by
    intro a b p x
    calc
      H.map p (θ.app a (η.app a x)) =
          θ.app b (G.map p (η.app a x)) :=
        θ.naturality (p := p) (x := η.app a x)
      _ = θ.app b (η.app b (F.map p x)) := by
        rw [η.naturality (p := p) (x := x)]

/-- Whisker a natural transformation by precomposition. -/
noncomputable def precompose {A B : Type u} (F : PathCategoryFunctor A B)
    {G H : PathFunctor.{u, v} (A := B)} (η : PathNatTrans G H) :
    PathNatTrans (PathFunctor.precompose F G) (PathFunctor.precompose F H) where
  app := fun a x => η.app (F.obj a) x
  naturality := by
    intro a b p x
    exact η.naturality (p := F.map p) (x := x)

end PathNatTrans

/-! ## Precomposition equivalences -/

variable {A B C : Type u}

/-- Repackage natural transformations against precomposition by the identity functor. -/
noncomputable def precomposeIdEquiv (G M : PathFunctor.{u, v} (A := A)) :
    SimpleEquiv (PathNatTrans G M)
      (PathNatTrans G (PathFunctor.precompose (PathCategoryFunctor.id A) M)) where
  toFun := fun η =>
    { app := η.app
      naturality := by intro a b p x; exact η.naturality (p := p) (x := x) }
  invFun := fun η =>
    { app := η.app
      naturality := by intro a b p x; exact η.naturality (p := p) (x := x) }
  left_inv := by intro η; apply PathNatTrans.ext; intro a; rfl
  right_inv := by intro η; apply PathNatTrans.ext; intro a; rfl

/-- Repackage natural transformations with domain precomposed by the identity functor. -/
noncomputable def precomposeIdEquivDom (G M : PathFunctor.{u, v} (A := A)) :
    SimpleEquiv (PathNatTrans M G)
      (PathNatTrans (PathFunctor.precompose (PathCategoryFunctor.id A) M) G) where
  toFun := fun η =>
    { app := η.app
      naturality := by intro a b p x; exact η.naturality (p := p) (x := x) }
  invFun := fun η =>
    { app := η.app
      naturality := by intro a b p x; exact η.naturality (p := p) (x := x) }
  left_inv := by intro η; apply PathNatTrans.ext; intro a; rfl
  right_inv := by intro η; apply PathNatTrans.ext; intro a; rfl

/-! ## Kan extension lemmas -/

section KanLemmas

variable {A B C : Type u}
variable {F : PathCategoryFunctor A B}
variable {H : PathCategoryFunctor B C}
variable {G : PathFunctor.{u, v} (A := A)}

/-- Universal property of a left Kan extension as an adjunction. -/
abbrev leftKanAdjunction (L : LeftKanExtension F G)
    (M : PathFunctor.{u, v} (A := B)) :
    SimpleEquiv (PathNatTrans L.lan M)
      (PathNatTrans G (PathFunctor.precompose F M)) :=
  L.universal M

/-- Universal property of a right Kan extension as an adjunction. -/
abbrev rightKanAdjunction (R : RightKanExtension F G)
    (M : PathFunctor.{u, v} (A := B)) :
    SimpleEquiv (PathNatTrans M R.ran)
      (PathNatTrans (PathFunctor.precompose F M) G) :=
  R.universal M

/-- Abbreviation for the pointwise left Kan extension functor. -/
noncomputable abbrev pointwiseLeftKanExtension (F : PathCategoryFunctor A B)
    (G : PathFunctor.{u, v} (A := A)) :
    PathFunctor (A := B) :=
  pointwiseLeftKan F G

/-- Abbreviation for the pointwise right Kan extension functor. -/
noncomputable abbrev pointwiseRightKanExtension (F : PathCategoryFunctor A B)
    (G : PathFunctor.{u, v} (A := A)) :
    PathFunctor (A := B) :=
  pointwiseRightKan F G

/-- The identity functor admits a left Kan extension given by itself. -/
noncomputable def leftKanExtension_id (G : PathFunctor.{u, v} (A := A)) :
    LeftKanExtension (PathCategoryFunctor.id A) G where
  lan := G
  unit :=
    { app := fun _ x => x
      naturality := by intro a b p x; rfl }
  universal := fun M => precomposeIdEquiv (G := G) (M := M)
  universal_apply := fun _ _ _ _ => Path.refl _

/-- The identity functor admits a right Kan extension given by itself. -/
noncomputable def rightKanExtension_id (G : PathFunctor.{u, v} (A := A)) :
    RightKanExtension (PathCategoryFunctor.id A) G where
  ran := G
  counit :=
    { app := fun _ x => x
      naturality := by intro a b p x; rfl }
  universal := fun M => precomposeIdEquivDom (G := G) (M := M)
  universal_apply := fun _ _ _ _ => Path.refl _

end KanLemmas

/-! ## Basic theorem statements -/

section BasicTheorems

variable {A B C : Type u}

theorem pathCategoryFunctor_id_obj (A : Type u) (a : A) :
    (PathCategoryFunctor.id A).obj a = a := by
  rfl

theorem pathCategoryFunctor_id_map (A : Type u) {a b : A} (p : Path a b) :
    (PathCategoryFunctor.id A).map p = p := by
  rfl

theorem pathCategoryFunctor_comp_obj (F : PathCategoryFunctor A B)
    (G : PathCategoryFunctor B C) (a : A) :
    (PathCategoryFunctor.comp F G).obj a = G.obj (F.obj a) := by
  rfl

theorem pathCategoryFunctor_comp_map (F : PathCategoryFunctor A B)
    (G : PathCategoryFunctor B C) {a b : A} (p : Path a b) :
    (PathCategoryFunctor.comp F G).map p = G.map (F.map p) := by
  rfl

theorem pathNatTrans_vcomp_app {X : Type u}
    {F G H : PathFunctor.{u, v} (A := X)}
    (η : PathNatTrans F G) (θ : PathNatTrans G H) (x : X) (u : F.obj x) :
    (PathNatTrans.vcomp η θ).app x u = θ.app x (η.app x u) := by
  rfl

theorem pathNatTrans_precompose_app {X Y : Type u}
    (F : PathCategoryFunctor X Y)
    {G H : PathFunctor.{u, v} (A := Y)}
    (η : PathNatTrans G H) (x : X) (u : G.obj (F.obj x)) :
    (PathNatTrans.precompose F η).app x u = η.app (F.obj x) u := by
  rfl

theorem precomposeIdEquiv_toFun_app (G M : PathFunctor.{u, v} (A := A))
    (η : PathNatTrans G M) (a : A) (x : G.obj a) :
    ((precomposeIdEquiv (G := G) (M := M)).toFun η).app a x = η.app a x := by
  rfl

theorem precomposeIdEquivDom_toFun_app (G M : PathFunctor.{u, v} (A := A))
    (η : PathNatTrans M G) (a : A) (x : M.obj a) :
    ((precomposeIdEquivDom (G := G) (M := M)).toFun η).app a x = η.app a x := by
  rfl

theorem leftKanAdjunction_eq_universal
    (F : PathCategoryFunctor A B) (G : PathFunctor.{u, v} (A := A))
    (L : LeftKanExtension F G) (M : PathFunctor.{u, v} (A := B)) :
    leftKanAdjunction (F := F) (G := G) L M = L.universal M := by
  rfl

theorem rightKanAdjunction_eq_universal
    (F : PathCategoryFunctor A B) (G : PathFunctor.{u, v} (A := A))
    (R : RightKanExtension F G) (M : PathFunctor.{u, v} (A := B)) :
    rightKanAdjunction (F := F) (G := G) R M = R.universal M := by
  rfl

theorem pointwiseLeftKanExtension_eq (F : PathCategoryFunctor A B)
    (G : PathFunctor.{u, v} (A := A)) :
    pointwiseLeftKanExtension (F := F) (G := G) = pointwiseLeftKan F G := by
  rfl

theorem pointwiseRightKanExtension_eq (F : PathCategoryFunctor A B)
    (G : PathFunctor.{u, v} (A := A)) :
    pointwiseRightKanExtension (F := F) (G := G) = pointwiseRightKan F G := by
  rfl

theorem leftKanExtension_id_lan (G : PathFunctor.{u, v} (A := A)) :
    (leftKanExtension_id (A := A) G).lan = G := by
  rfl

theorem rightKanExtension_id_ran (G : PathFunctor.{u, v} (A := A)) :
    (rightKanExtension_id (A := A) G).ran = G := by
  rfl

end BasicTheorems

/-! ## Uniqueness

Two left Kan extensions of the same functor are isomorphic, by the maps that the
universal property gives. -/

section Uniqueness

variable {A B : Type u} {F : PathCategoryFunctor A B} {G : PathFunctor.{u, v} (A := A)}

/-- The map between two left Kan extensions that respects the units. -/
noncomputable def leftKanComparison (K L : LeftKanExtension F G) : PathNatTrans K.lan L.lan :=
  (K.universal L.lan).invFun L.unit

/-- It respects the units. -/
noncomputable def leftKanComparison_unit (K L : LeftKanExtension F G) (a : A) (x : G.obj a) :
    Path ((leftKanComparison K L).app (F.obj a) (K.unit.app a x)) (L.unit.app a x) :=
  Path.trans (Path.symm (K.universal_apply L.lan (leftKanComparison K L) a x))
    (Path.stepChain <| by
      rw [leftKanComparison, (K.universal L.lan).right_inv])

/-- A map out of a left Kan extension is determined by its composite with the unit. -/
theorem leftKan_hom_ext (K : LeftKanExtension F G) {M : PathFunctor.{u, v} (A := B)}
    {η θ : PathNatTrans K.lan M}
    (h : ∀ a x, η.app (F.obj a) (K.unit.app a x) = θ.app (F.obj a) (K.unit.app a x)) :
    η = θ := by
  have h' : (K.universal M).toFun η = (K.universal M).toFun θ := by
    apply PathNatTrans.ext
    intro a
    funext x
    rw [(K.universal_apply M η a x).toEq, (K.universal_apply M θ a x).toEq, h]
  rw [← (K.universal M).left_inv η, h', (K.universal M).left_inv θ]

/-- The two comparison maps are inverse to each other. -/
theorem leftKanComparison_inverse (K L : LeftKanExtension F G) (b : B) (z : K.lan.obj b) :
    (leftKanComparison L K).app b ((leftKanComparison K L).app b z) = z := by
  let idK : PathNatTrans K.lan K.lan := ⟨fun _ x => x, fun _ _ => rfl⟩
  have h : PathNatTrans.vcomp (leftKanComparison K L) (leftKanComparison L K) = idK := by
    apply leftKan_hom_ext
    intro a x
    show (leftKanComparison L K).app _ ((leftKanComparison K L).app _ _) = K.unit.app a x
    rw [(leftKanComparison_unit K L a x).toEq, (leftKanComparison_unit L K a x).toEq]
  exact congrFun (congrFun (_root_.congrArg PathNatTrans.app h) b) z

end Uniqueness

/-! ## The pointwise formula on raw paths -/

section RawPaths

/-- The constant functor on a point. -/
noncomputable def pointFunctor : PathFunctor.{0, 0} (A := Unit) where
  obj _ := Unit
  map _ x := x
  map_id _ _ := Path.refl _
  map_comp _ _ _ := Path.refl _

/-- Loops of the point act on the natural numbers by adding their length. -/
noncomputable def lengthFunctor : PathFunctor.{0, 0} (A := Unit) where
  obj _ := Nat
  map p n := n + p.steps.length
  map_id _ _ := Path.refl _
  map_comp p q n := Path.stepChain <| by
    simp [Nat.add_assoc]

/-- The pointwise left formula is not a left Kan extension, already along the
identity of a point.  It has transformations to `lengthFunctor`, one for each
number, and the constant functor has none. -/
theorem pointwiseLeftKan_not_extension :
    ¬ ∃ K : LeftKanExtension (PathCategoryFunctor.id Unit) pointFunctor,
      K.lan = pointwiseLeftKan (PathCategoryFunctor.id Unit) pointFunctor := by
  rintro ⟨K, hK⟩
  have η : PathNatTrans K.lan lengthFunctor := by
    rw [hK]
    exact (pointwiseLeftKanEquiv _ _ _).invFun fun _ _ => (0 : Nat)
  have h := ((K.universal lengthFunctor).toFun η).naturality
    (Path.ofEq (rfl : () = ())) ()
  have h' : ∀ n : Nat, n + 1 ≠ n := fun n => Nat.succ_ne_self n
  exact h' _ h

end RawPaths

/-! ## Inverse paths

The pointwise formulas send composites to composites, but an inverse path doesn't act by
the inverse function, because composing with a path and its inverse makes a trace longer. -/

section InversePaths

variable {A B : Type u}
variable (J : PathCategoryFunctor A B)
variable (X : PathFunctor.{u, v} (A := A))

/-- The inverse of a path undoes its action on the pointwise left formula exactly when the
path has no steps. -/
theorem pointwiseLeftKanMap_symm_iff {b c : B} (q : Path b c) (z : pointwiseLeftKanObj J X b) :
    pointwiseLeftKanMap J X (Path.symm q) (pointwiseLeftKanMap J X q z) = z ↔ q.steps = [] := by
  obtain ⟨a, p, x⟩ := z
  constructor
  · intro h
    have h' := _root_.congrArg (fun z : pointwiseLeftKanObj J X b => z.2.1.steps.length) h
    simp [pointwiseLeftKanMap] at h'
    exact h'
  · intro h
    obtain ⟨steps, proof⟩ := q
    subst proof
    simp only at h
    subst h
    simp [pointwiseLeftKanMap]
    rfl

/-- The inverse of a path undoes its action on the pointwise right formula exactly when the
path has no steps.  This needs a value of `X` with two elements `x ≠ y` at a point
`a` that `b` has a path to, and one element `h₀` of the extension; without them the
extension can be too small to see the difference. -/
theorem pointwiseRightKanMap_symm_iff {b c : B} (q : Path b c) (h₀ : pointwiseRightKanObj J X b)
    {a : A} (p : Path b (J.obj a)) {x y : X.obj a} (hxy : x ≠ y) :
    (∀ h : pointwiseRightKanObj J X b,
      pointwiseRightKanMap J X (Path.symm q) (pointwiseRightKanMap J X q h) = h) ↔
      q.steps = [] := by
  classical
  constructor
  · intro H
    -- An element that is `x` on paths as long as `p`, and `y` on the other ones.
    let h : pointwiseRightKanObj J X b := fun a' p' =>
      if e : a' = a then
        if p'.steps.length = p.steps.length then e.symm ▸ x else e.symm ▸ y
      else h₀ a' p'
    have h' : h a (Path.trans q (Path.trans (Path.symm q) p)) = h a p :=
      congrFun (congrFun (H h) a) p
    simp only [h, dif_pos, if_true] at h'
    by_cases hl : (Path.trans q (Path.trans (Path.symm q) p)).steps.length = p.steps.length
    · simp at hl
      exact List.length_eq_zero_iff.mp (by omega)
    · rw [if_neg hl] at h'
      exact absurd h'.symm hxy
  · intro hq h
    obtain ⟨steps, proof⟩ := q
    subst proof
    simp only at hq
    subst hq
    funext a' p'
    show h a' (Path.trans (Path.refl _) (Path.trans (Path.symm (Path.refl _)) p')) = h a' p'
    simp

end InversePaths

/-! ## Summary -/

/-!
We constructed Kan extensions along the identity, adjunction formulas and
pointwise abbreviations for path-category functors.  Left Kan extensions are
unique up to isomorphism, and the pointwise formula on raw paths isn't one.
-/


end Path
end ComputationalPaths
