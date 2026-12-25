/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.OmegaGroupoid.GroupoidProofs
import ComputationalPaths.Path.OmegaGroupoid.PentagonProof
import ComputationalPaths.Path.OmegaGroupoid.EckmannHiltonProof
import ComputationalPaths.Path.OmegaGroupoid.Stabilization
import ComputationalPaths.Path.Rewrite.TypeValuedConfluence
import ComputationalPaths.Path.Rewrite.ReductionStrategies

/-!
# Two-dimensional groupoid data on computational paths

We take:
- 0-cells: terms `a : A`
- 1-cells: computational paths `Path a b`
- 2-cells: Type-valued rewrite equivalences `RwEq p q`
- 3-cells: `RwEq₃`, the 3-cells of the derivation tower

`OmegaWeakGroupoid` records operations on 1-cells and 2-cells, structural 2-cells, and
3-cells between named routes.  It is weaker than a bicategory in which every cell is
invertible: its pentagon and triangle routes are free fields, not built from the
associator and the unitors, and vertical composition has no laws.

`OmegaWeakGroupoid.CoherenceLaws` adds what is missing.  It fixes the routes in terms
of the associator, the unitors and whiskering, and asks for the remaining laws of a
bicategory (Bénabou, *Introduction to bicategories*, 1967) up to 3-cells.
`compPathCoherenceLaws` proves them for computational paths, and
`swappedPentagon_no_coherenceLaws` is a record that `OmegaWeakGroupoid` accepts and
`CoherenceLaws` rejects.

Despite the name nothing here is infinite-dimensional.  The weak ω-groupoid in all
dimensions is `OmegaFoundations.NativeWeakOmega.fullWeakOmegaGroupoid` in
`NativeWeakOmegaGroupoid.lean`.
-/

namespace ComputationalPaths
namespace Path
namespace OmegaGroupoid

open ComputationalPaths
open ComputationalPaths.Path

universe u

noncomputable section

/-- Operations and coherence cells on computational paths, using `RwEq` as 2-cells.

The fields `pentagonRight₂`, `pentagonLeft₂`, `triangleLeft₂` and `triangleRight₂` are
any 2-cells with the right ends; no field relates them to `associator₂`,
`leftUnitor₂` or `rightUnitor₂`.  So `pentagon₃` and `triangle₃` are the pentagon and
triangle laws only when the routes are the expected ones, which is part of
`OmegaWeakGroupoid.CoherenceLaws`.  That record also has the laws of `vcomp₂`,
functoriality of whiskering and naturality, which are absent here. -/
structure OmegaWeakGroupoid (A : Type u) where
  /- 1-cell operations -/
  id₁ : (a : A) → Path a a
  comp₁ : {a b c : A} → Path a b → Path b c → Path a c
  inv₁ : {a b : A} → Path a b → Path b a

  /- 2-cell operations -/
  id₂ : {a b : A} → {p : Path a b} → RwEq p p
  vcomp₂ : {a b : A} → {p q r : Path a b} → RwEq p q → RwEq q r → RwEq p r
  inv₂ : {a b : A} → {p q : Path a b} → RwEq p q → RwEq q p

  /- Whiskering / horizontal composition -/
  whiskerLeft₂ : {a b c : A} → (p : Path a b) → {q q' : Path b c} → RwEq q q' →
      RwEq (comp₁ p q) (comp₁ p q')
  whiskerRight₂ : {a b c : A} → {p p' : Path a b} → RwEq p p' → (q : Path b c) →
      RwEq (comp₁ p q) (comp₁ p' q)
  hcomp₂ : {a b c : A} → {p p' : Path a b} → {q q' : Path b c} → RwEq p p' → RwEq q q' →
      RwEq (comp₁ p q) (comp₁ p' q')

  /- Structural 2-cells witnessing groupoid laws for `comp₁` -/
  associator₂ : {a b c d : A} → (p : Path a b) → (q : Path b c) → (r : Path c d) →
      RwEq (comp₁ (comp₁ p q) r) (comp₁ p (comp₁ q r))
  leftUnitor₂ : {a b : A} → (p : Path a b) → RwEq (comp₁ (id₁ a) p) p
  rightUnitor₂ : {a b : A} → (p : Path a b) → RwEq (comp₁ p (id₁ b)) p
  leftInv₂ : {a b : A} → (p : Path a b) → RwEq (comp₁ (inv₁ p) p) (id₁ b)
  rightInv₂ : {a b : A} → (p : Path a b) → RwEq (comp₁ p (inv₁ p)) (id₁ a)

  /- Stronger cancellation steps (completion rules) -/
  cancelLeft₂ : {a b c : A} → (p : Path a b) → (q : Path a c) →
      RwEq (comp₁ p (comp₁ (inv₁ p) q)) q
  cancelRight₂ : {a b c : A} → (p : Path a b) → (q : Path b c) →
      RwEq (comp₁ (inv₁ p) (comp₁ p q)) q

  /- Pentagon and triangle routes, and 3-cells between them.  The routes are free. -/

  pentagonRight₂ : {a b c d e : A} →
      (p : Path a b) → (q : Path b c) → (r : Path c d) → (s : Path d e) →
      RwEq (comp₁ (comp₁ (comp₁ p q) r) s) (comp₁ p (comp₁ q (comp₁ r s)))

  pentagonLeft₂ : {a b c d e : A} →
      (p : Path a b) → (q : Path b c) → (r : Path c d) → (s : Path d e) →
      RwEq (comp₁ (comp₁ (comp₁ p q) r) s) (comp₁ p (comp₁ q (comp₁ r s)))

  /-- A pair of 2-cells with the ends of the pentagon.  It is not required to be the pair
  of the two routes above. -/
  pentagonPair₂ : {a b c d e : A} →
      (p : Path a b) → (q : Path b c) → (r : Path c d) → (s : Path d e) →
      RwEq (comp₁ (comp₁ (comp₁ p q) r) s) (comp₁ p (comp₁ q (comp₁ r s))) ×
      RwEq (comp₁ (comp₁ (comp₁ p q) r) s) (comp₁ p (comp₁ q (comp₁ r s)))

  /-- A 3-cell between the two chosen routes. -/
  pentagon₃ : {a b c d e : A} →
      (p : Path a b) → (q : Path b c) → (r : Path c d) → (s : Path d e) →
      RwEq₃ (pentagonRight₂ p q r s) (pentagonLeft₂ p q r s)

  triangleLeft₂ : {a b c : A} → (p : Path a b) → (q : Path b c) →
      RwEq (comp₁ (comp₁ p (id₁ b)) q) (comp₁ p q)

  triangleRight₂ : {a b c : A} → (p : Path a b) → (q : Path b c) →
      RwEq (comp₁ (comp₁ p (id₁ b)) q) (comp₁ p q)

  /-- A 3-cell between the two chosen routes. -/
  triangle₃ : {a b c : A} → (p : Path a b) → (q : Path b c) →
      RwEq₃ (triangleLeft₂ p q) (triangleRight₂ p q)

  /- Interchange and Eckmann–Hilton (proof-relevant). -/

  interchange₃ : {a b c : A} →
      {p p' p'' : Path a b} → {q q' q'' : Path b c} →
      (α : RwEq p p') → (β : RwEq p' p'') → (γ : RwEq q q') → (δ : RwEq q' q'') →
      RwEq₃ (hcomp₂ (vcomp₂ α β) (vcomp₂ γ δ))
        (vcomp₂ (hcomp₂ α γ) (hcomp₂ β δ))

  eckmann_hilton₃ : {a : A} →
      (α β : RwEq (id₁ a) (id₁ a)) →
      RwEq₃ (vcomp₂ α β) (vcomp₂ β α)

/-- The canonical `OmegaWeakGroupoid` on computational paths.

Its laws are `compPathCoherenceLaws`.  Instantiated directly from:
- `RwEq`/`Step` (associativity/unit/inverses and cancellation)
- `GroupoidProofs` (pentagon and triangle routes and 3-cells)
- `PentagonProof` (alternate pentagon route presentation)
- `EckmannHiltonProof` (horizontal composition, interchange, Eckmann–Hilton)

We also import `TypeValuedConfluence` and `ReductionStrategies` for downstream convenience.
-/
noncomputable def compPathOmegaWeakGroupoid (A : Type u) : OmegaWeakGroupoid A where
  id₁ := Path.refl
  comp₁ := Path.trans
  inv₁ := Path.symm

  id₂ := fun {_a _b} {p} => RwEq.refl p
  vcomp₂ := RwEq.trans
  inv₂ := RwEq.symm

  whiskerLeft₂ := fun {a b c} (p : Path a b) {q q' : Path b c} (β : RwEq q q') =>
    rweq_trans_congr_right p β
  whiskerRight₂ := fun {a b c} {p p' : Path a b} (α : RwEq p p') (q : Path b c) =>
    rweq_trans_congr_left q α
  hcomp₂ := fun α β => ComputationalPaths.EckmannHilton.hcomp α β

  associator₂ := fun p q r => rweq_tt p q r
  leftUnitor₂ := fun p => rweq_cmpA_refl_left p
  rightUnitor₂ := fun p => rweq_cmpA_refl_right p
  leftInv₂ := fun p => rweq_cmpA_inv_left p
  rightInv₂ := fun p => rweq_cmpA_inv_right p

  cancelLeft₂ := fun p q => RwEq.step (Step.trans_cancel_left p q)
  cancelRight₂ := fun p q => RwEq.step (Step.trans_cancel_right p q)

  pentagonRight₂ := fun p q r s =>
    ComputationalPaths.Path.OmegaGroupoidCompPaths.pentagon_right_route p q r s
  pentagonLeft₂ := fun p q r s =>
    ComputationalPaths.Path.OmegaGroupoidCompPaths.pentagon_left_route p q r s
  pentagonPair₂ := fun p q r s =>
    ComputationalPaths.Path.pentagon_routes p q r s
  pentagon₃ := fun p q r s =>
    ComputationalPaths.Path.OmegaGroupoidCompPaths.pentagon_coherence p q r s

  triangleLeft₂ := fun p q =>
    ComputationalPaths.Path.OmegaGroupoidCompPaths.triangle_left_route p q
  triangleRight₂ := fun p q =>
    ComputationalPaths.Path.OmegaGroupoidCompPaths.triangle_right_route p q
  triangle₃ := fun p q =>
    ComputationalPaths.Path.OmegaGroupoidCompPaths.triangle_coherence p q

  interchange₃ := fun α β γ δ =>
    ComputationalPaths.EckmannHilton.interchange α β γ δ
  eckmann_hilton₃ := fun α β =>
    ComputationalPaths.EckmannHilton.eckmann_hilton α β

/-! ## The laws tied to the associator and the unitors -/

namespace OmegaWeakGroupoid

variable {A : Type u}

/-- The laws that make an `OmegaWeakGroupoid` a bicategory with invertible 2-cells, up
to 3-cells.

The first five fields are equations between 2-cells.  They fix the named routes, so
`pentagon₃` and `triangle₃` become the pentagon and triangle laws for the associator
and the unitors.  They can fail; see `swappedPentagon_no_coherenceLaws`.

The other fields ask for 3-cells: composition and whiskering respect 3-cells, vertical
composition is a groupoid, whiskering is functorial, horizontal composition is built
from whiskering, and the associator and the unitors are natural.  In the derivation tower a 3-cell joins any two parallel
2-cells (`contractibility₃`), so these fields choose cells and cannot fail for this
notion of 3-cell. -/
structure CoherenceLaws (G : OmegaWeakGroupoid A) where
  /-- The short pentagon route is two associators. -/
  pentagonRight_eq : ∀ {a b c d e : A}
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e),
    G.pentagonRight₂ p q r s =
      G.vcomp₂ (G.associator₂ (G.comp₁ p q) r s) (G.associator₂ p q (G.comp₁ r s))
  /-- The long pentagon route is three associators, two of them whiskered. -/
  pentagonLeft_eq : ∀ {a b c d e : A}
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e),
    G.pentagonLeft₂ p q r s =
      G.vcomp₂
        (G.vcomp₂ (G.whiskerRight₂ (G.associator₂ p q r) s)
          (G.associator₂ p (G.comp₁ q r) s))
        (G.whiskerLeft₂ p (G.associator₂ q r s))
  /-- The stored pair is the pair of the two routes. -/
  pentagonPair_eq : ∀ {a b c d e : A}
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e),
    G.pentagonPair₂ p q r s = (G.pentagonRight₂ p q r s, G.pentagonLeft₂ p q r s)
  /-- One triangle route is the associator and then the left unitor, whiskered. -/
  triangleLeft_eq : ∀ {a b c : A} (p : Path a b) (q : Path b c),
    G.triangleLeft₂ p q =
      G.vcomp₂ (G.associator₂ p (G.id₁ b) q) (G.whiskerLeft₂ p (G.leftUnitor₂ q))
  /-- The other triangle route is the right unitor, whiskered. -/
  triangleRight_eq : ∀ {a b c : A} (p : Path a b) (q : Path b c),
    G.triangleRight₂ p q = G.whiskerRight₂ (G.rightUnitor₂ p) q
  /-- Vertical composition respects 3-cells. -/
  vcomp_congr : ∀ {a b : A} {p q r : Path a b} {α α' : RwEq p q} {β β' : RwEq q r},
    RwEq₃ α α' → RwEq₃ β β' → RwEq₃ (G.vcomp₂ α β) (G.vcomp₂ α' β')
  /-- Left whiskering respects 3-cells. -/
  whiskerLeft_congr : ∀ {a b c : A} (p : Path a b) {q q' : Path b c} {β β' : RwEq q q'},
    RwEq₃ β β' → RwEq₃ (G.whiskerLeft₂ p β) (G.whiskerLeft₂ p β')
  /-- Right whiskering respects 3-cells. -/
  whiskerRight_congr : ∀ {a b c : A} {p p' : Path a b} {α α' : RwEq p p'} (q : Path b c),
    RwEq₃ α α' → RwEq₃ (G.whiskerRight₂ α q) (G.whiskerRight₂ α' q)
  /-- Left unit law of vertical composition. -/
  id_vcomp : ∀ {a b : A} {p q : Path a b} (α : RwEq p q),
    RwEq₃ (G.vcomp₂ G.id₂ α) α
  /-- Right unit law of vertical composition. -/
  vcomp_id : ∀ {a b : A} {p q : Path a b} (α : RwEq p q),
    RwEq₃ (G.vcomp₂ α G.id₂) α
  /-- Associativity of vertical composition. -/
  vcomp_assoc : ∀ {a b : A} {p q r s : Path a b}
    (α : RwEq p q) (β : RwEq q r) (γ : RwEq r s),
    RwEq₃ (G.vcomp₂ (G.vcomp₂ α β) γ) (G.vcomp₂ α (G.vcomp₂ β γ))
  /-- Left inverse law of vertical composition. -/
  inv_vcomp : ∀ {a b : A} {p q : Path a b} (α : RwEq p q),
    RwEq₃ (G.vcomp₂ (G.inv₂ α) α) G.id₂
  /-- Right inverse law of vertical composition. -/
  vcomp_inv : ∀ {a b : A} {p q : Path a b} (α : RwEq p q),
    RwEq₃ (G.vcomp₂ α (G.inv₂ α)) G.id₂
  /-- Left whiskering preserves identities. -/
  whiskerLeft_id : ∀ {a b c : A} (p : Path a b) (q : Path b c),
    RwEq₃ (G.whiskerLeft₂ p (G.id₂ (p := q))) G.id₂
  /-- Right whiskering preserves identities. -/
  whiskerRight_id : ∀ {a b c : A} (p : Path a b) (q : Path b c),
    RwEq₃ (G.whiskerRight₂ (G.id₂ (p := p)) q) G.id₂
  /-- Left whiskering preserves vertical composition. -/
  whiskerLeft_vcomp : ∀ {a b c : A} (p : Path a b) {q q' q'' : Path b c}
    (β : RwEq q q') (β' : RwEq q' q''),
    RwEq₃ (G.whiskerLeft₂ p (G.vcomp₂ β β'))
      (G.vcomp₂ (G.whiskerLeft₂ p β) (G.whiskerLeft₂ p β'))
  /-- Right whiskering preserves vertical composition. -/
  whiskerRight_vcomp : ∀ {a b c : A} {p p' p'' : Path a b}
    (α : RwEq p p') (α' : RwEq p' p'') (q : Path b c),
    RwEq₃ (G.whiskerRight₂ (G.vcomp₂ α α') q)
      (G.vcomp₂ (G.whiskerRight₂ α q) (G.whiskerRight₂ α' q))
  /-- Horizontal composition is one whiskering after the other. -/
  hcomp_whisker : ∀ {a b c : A} {p p' : Path a b} {q q' : Path b c}
    (α : RwEq p p') (β : RwEq q q'),
    RwEq₃ (G.hcomp₂ α β) (G.vcomp₂ (G.whiskerRight₂ α q) (G.whiskerLeft₂ p' β))
  /-- The associator is natural in all three 1-cells. -/
  associator_natural : ∀ {a b c d : A} {p p' : Path a b} {q q' : Path b c}
    {r r' : Path c d} (α : RwEq p p') (β : RwEq q q') (γ : RwEq r r'),
    RwEq₃ (G.vcomp₂ (G.hcomp₂ (G.hcomp₂ α β) γ) (G.associator₂ p' q' r'))
      (G.vcomp₂ (G.associator₂ p q r) (G.hcomp₂ α (G.hcomp₂ β γ)))
  /-- The left unitor is natural. -/
  leftUnitor_natural : ∀ {a b : A} {p p' : Path a b} (α : RwEq p p'),
    RwEq₃ (G.vcomp₂ (G.whiskerLeft₂ (G.id₁ a) α) (G.leftUnitor₂ p'))
      (G.vcomp₂ (G.leftUnitor₂ p) α)
  /-- The right unitor is natural. -/
  rightUnitor_natural : ∀ {a b : A} {p p' : Path a b} (α : RwEq p p'),
    RwEq₃ (G.vcomp₂ (G.whiskerRight₂ α (G.id₁ b)) (G.rightUnitor₂ p'))
      (G.vcomp₂ (G.rightUnitor₂ p) α)

/-- With the laws, `pentagon₃` is the pentagon law of the associator. -/
def CoherenceLaws.pentagonLaw {G : OmegaWeakGroupoid A} (L : G.CoherenceLaws)
    {a b c d e : A} (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    RwEq₃
      (G.vcomp₂ (G.associator₂ (G.comp₁ p q) r s) (G.associator₂ p q (G.comp₁ r s)))
      (G.vcomp₂
        (G.vcomp₂ (G.whiskerRight₂ (G.associator₂ p q r) s)
          (G.associator₂ p (G.comp₁ q r) s))
        (G.whiskerLeft₂ p (G.associator₂ q r s))) := by
  rw [← L.pentagonRight_eq, ← L.pentagonLeft_eq]
  exact G.pentagon₃ p q r s

/-- With the laws, `triangle₃` is the triangle law of the associator and the unitors. -/
def CoherenceLaws.triangleLaw {G : OmegaWeakGroupoid A} (L : G.CoherenceLaws)
    {a b c : A} (p : Path a b) (q : Path b c) :
    RwEq₃
      (G.vcomp₂ (G.associator₂ p (G.id₁ b) q) (G.whiskerLeft₂ p (G.leftUnitor₂ q)))
      (G.whiskerRight₂ (G.rightUnitor₂ p) q) := by
  rw [← L.triangleLeft_eq, ← L.triangleRight_eq]
  exact G.triangle₃ p q

end OmegaWeakGroupoid

/-- Horizontal composition of `RwEq`s is right whiskering followed by left whiskering. -/
theorem hcomp_eq_whiskers {A : Type u} {a b c : A} {p p' : Path a b} {q q' : Path b c}
    (α : RwEq p p') (β : RwEq q q') :
    ComputationalPaths.EckmannHilton.hcomp α β =
      RwEq.trans (rweq_trans_congr_left q α) (rweq_trans_congr_right p' β) := by
  have h := cell_tower_functor_hcomp (derivation₂_of_rweq α) (derivation₂_of_rweq β)
  rw [Derivation₂.toRwEq_ofRwEq, Derivation₂.toRwEq_ofRwEq] at h
  exact h

/-- **The laws for computational paths.**  The routes are, definitionally, the ones built
from the associator and the unitors.  The unit, associativity and inverse 3-cells are
the groupoid constructors of `MetaStep₃`, and functoriality of whiskering holds on the
nose.  Composites of 3-cells give `vcomp_congr`.  The two whiskering congruences and the
three naturality cells are `contractibility₃`. -/
def compPathCoherenceLaws (A : Type u) : (compPathOmegaWeakGroupoid A).CoherenceLaws where
  pentagonRight_eq _ _ _ _ := rfl
  pentagonLeft_eq _ _ _ _ := rfl
  pentagonPair_eq _ _ _ _ := rfl
  triangleLeft_eq _ _ := rfl
  triangleRight_eq _ _ := rfl
  vcomp_congr h k := .vcomp (Derivation₃.vcomp_congr_left₃ h) (Derivation₃.vcomp_congr_right₃ k)
  whiskerLeft_congr _ _ _ _ _ _ := contractibility₃ _ _
  whiskerRight_congr _ _ := contractibility₃ _ _
  id_vcomp α := .step (.vcomp_refl_left (derivation₂_of_rweq α))
  vcomp_id α := .step (.vcomp_refl_right (derivation₂_of_rweq α))
  vcomp_assoc α β γ := .step (.vcomp_assoc (derivation₂_of_rweq α)
    (derivation₂_of_rweq β) (derivation₂_of_rweq γ))
  inv_vcomp α := .step (.vcomp_inv_left (derivation₂_of_rweq α))
  vcomp_inv α := .step (.vcomp_inv_right (derivation₂_of_rweq α))
  whiskerLeft_id _ _ := .refl _
  whiskerRight_id _ _ := .refl _
  whiskerLeft_vcomp _ _ _ _ _ _ := .refl _
  whiskerRight_vcomp _ _ _ := .refl _
  hcomp_whisker α β :=
    Eq.mpr (_root_.congrArg (fun γ => RwEq₃ γ _) (hcomp_eq_whiskers α β)) (.refl _)
  associator_natural _ _ _ := contractibility₃ _ _
  leftUnitor_natural _ := contractibility₃ _ _
  rightUnitor_natural _ := contractibility₃ _ _

/-- The record of computational paths with the long pentagon route stored in both
places.  Every field of `OmegaWeakGroupoid` is still satisfied. -/
def swappedPentagon (A : Type u) : OmegaWeakGroupoid A :=
  { compPathOmegaWeakGroupoid A with
    pentagonRight₂ := (compPathOmegaWeakGroupoid A).pentagonLeft₂
    pentagon₃ := fun _ _ _ _ => .refl _ }

/-- **`CoherenceLaws` rejects a record whose routes are not those of its associator**: on
an inhabited type, `swappedPentagon` has none. -/
theorem swappedPentagon_no_coherenceLaws (A : Type u) (a : A) :
    (swappedPentagon A).CoherenceLaws → False := by
  intro L
  have h := L.pentagonRight_eq (Path.refl a) (Path.refl a) (Path.refl a) (Path.refl a)
  have h' := _root_.congrArg (fun α => (derivation₂_of_rweq α).depth) h
  exact absurd h' (by
    change ¬ ((1 + 1 + 1 : Nat) + 1 + 1 = 1 + 1 + 1)
    decide)

/-- The connecting cells of the derivation tower at levels 3, 4 and 5, re-exported under
this name.  They are about that tower, not about the record above. -/
noncomputable def compPathOmegaWeakGroupoid_stabilization (A : Type u) :
    OmegaGroupoid.StabilizationData A :=
  OmegaGroupoid.stabilization_theorem A

/-- The packaged record `StabilizedOmegaGroupoid` of the derivation tower, re-exported
under this name. -/
noncomputable def compPathOmegaWeakGroupoid_omega (A : Type u) :
    OmegaGroupoid.StabilizedOmegaGroupoid A :=
  OmegaGroupoid.compPathStabilizedOmegaGroupoid A

end

end OmegaGroupoid
end Path
end ComputationalPaths
