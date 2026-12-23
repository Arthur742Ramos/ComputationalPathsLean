/-
# Stable Homotopy for Computational Paths

Spectra on pointed types, the iterated suspension-loop adjunction, and a table of the first
stable stems.

Pointed types have no topology here.  The suspension of a pointed type is a point, and so is its
type of propositional loops.  This limits what can be said:

- an Omega-spectrum has one point at each level (`OmegaSpectrum.level_eq_pt`);
- both sides of the iterated adjunction have one element for `n ≥ 1`;
- any two pointed types are equivalent after one suspension (`suspensionEquiv`).

## Key Results

- `Spectrum`, `Prespectrum`, `OmegaSpectrum`
- `iteratedLoopPointed`, `loopPrespectrum`, `pathSpectrum`
- `loopPrespectrum_not_injective`: iterated loop spaces do not form an Omega-spectrum
- `stableAdjunction` (iterated suspension-loop adjunction)
- `SmashDual`: duality of pointed types for the smash product; `threePoint_no_dual`: a type with
  three points has no dual
- `StablePi`: recorded stable stems, with `ℤ` in degree 0 and nothing above degree 9
- `StableStemTorsionCertificate`: the exact order of an element

## References

- Adams, "Stable Homotopy and Generalised Homology", Part III
- HoTT Book, Chapter 8
- Dold and Puppe, "Duality, trace and transfer"
- `StableStems` for the table of stems
-/

import ComputationalPaths.Path.Homotopy.LoopSpaceAdjunction
import ComputationalPaths.Path.Homotopy.FreudenthalSuspension
import ComputationalPaths.Path.Homotopy.LoopSpaceSuspension
import ComputationalPaths.Path.Homotopy.StableStems
import ComputationalPaths.Path.Rewrite.RwEq
import Batteries.Tactic.Alias

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace StableHomotopy

open SuspensionLoop
open LoopSpaceAdjunction
open LoopSpaceSuspension

universe u

/-! ## Spectra -/

/-- A spectrum with suspension structure maps. -/
structure Spectrum.{u_1} where
  /-- The levelwise pointed types. -/
  level : Nat → Pointed.{u_1}
  /-- Structure maps Sigma(level n) -> level (n+1). -/
  structureMap : (n : Nat) → PointedMap (sigmaPointed (level n)) (level (n + 1))

/-- A prespectrum in adjoint form: pointed types with pointed maps from each into the loops of
the next.  Nothing is asked of the maps. -/
structure Prespectrum.{u_1} where
  /-- The levelwise pointed types. -/
  level : Nat → Pointed.{u_1}
  /-- Structure maps level n -> OmegaEq(level (n+1)). -/
  structureMap : (n : Nat) → PointedMap (level n) (omegaEqPointed (level (n + 1)))

/-- An Omega-spectrum: a prespectrum whose structure maps `E n → Ω E (n+1)` are bijections. The
loops are propositional, so each level has one point (`OmegaSpectrum.level_eq_pt`).  For raw
loops see `Homotopy.OmegaSpectrum`. -/
structure OmegaSpectrum.{u_1} extends Prespectrum.{u_1} where
  /-- The structure maps are injective. -/
  structureMap_injective : ∀ n x y,
    (structureMap n).toFun x = (structureMap n).toFun y → x = y
  /-- The structure maps are surjective. -/
  structureMap_surjective : ∀ n (l : (omegaEqPointed (level (n + 1))).carrier),
    ∃ x, (structureMap n).toFun x = l

/-- Every level of an Omega-spectrum is a point, since propositional loops are unique. -/
theorem OmegaSpectrum.level_eq_pt (E : OmegaSpectrum) (n : Nat) (x : (E.level n).carrier) :
    x = (E.level n).pt :=
  E.structureMap_injective n _ _ (Subsingleton.elim _ _)

/-- Constant pointed map to the basepoint. -/
noncomputable def basepointMap (X Y : Pointed) : PointedMap X Y where
  toFun := fun _ => Y.pt
  map_pt := rfl

/-- Pass from maps `E n → Ω E (n+1)` to maps `Σ E n → E (n+1)` by the adjunction. -/
noncomputable def Prespectrum.toSpectrum (E : Prespectrum) : Spectrum where
  level := E.level
  structureMap := fun n =>
    (suspLoopAdjunction (X := E.level n) (Y := E.level (n + 1))).invFun (E.structureMap n)

/-- An Omega-spectrum as a spectrum with suspension structure maps. -/
noncomputable def OmegaSpectrum.toSpectrum (E : OmegaSpectrum) : Spectrum :=
  E.toPrespectrum.toSpectrum

/-- The Omega-spectrum with one point at each level. -/
noncomputable def pointOmegaSpectrum : OmegaSpectrum.{u} where
  level := fun _ => ⟨PUnit, PUnit.unit⟩
  structureMap := fun _ => basepointMap _ _
  structureMap_injective := fun _ _ _ _ => rfl
  structureMap_surjective := fun _ _ => ⟨PUnit.unit, Subsingleton.elim _ _⟩

/-! ## Path-space spectra -/

/-- n-fold iterated loop space as a pointed type. -/
noncomputable def iteratedLoopPointed (n : Nat) (X : Pointed) : Pointed :=
  Nat.recOn n X (fun _ acc => loopPointed acc)

/-- The prespectrum with levels `Ωⁿ X` (raw loops) and constant structure maps.

This is not an Omega-spectrum, for any `X` (`loopPrespectrum_not_injective`).
The levels go in the wrong direction as well: in an Omega-spectrum it is level `n` that is the
loop space of level `n + 1`. -/
noncomputable def loopPrespectrum (X : Pointed) : Prespectrum where
  level := fun n => iteratedLoopPointed n X
  structureMap := fun n =>
    basepointMap (iteratedLoopPointed n X) (omegaEqPointed (iteratedLoopPointed (n + 1) X))

/-- From level 1 on the structure maps of `loopPrespectrum X` are not injective: a raw
loop can have any number of steps. -/
theorem loopPrespectrum_not_injective (X : Pointed) (n : Nat) :
    ¬ ∀ x y : ((loopPrespectrum X).level (n + 1)).carrier,
      ((loopPrespectrum X).structureMap (n + 1)).toFun x =
        ((loopPrespectrum X).structureMap (n + 1)).toFun y → x = y := by
  intro h
  let y := (iteratedLoopPointed n X).pt
  have h1 : Path.refl y = Path.stepChain (rfl : y = y) :=
    h (Path.refl y) (Path.stepChain rfl) rfl
  have h2 : (0 : Nat) = 1 := _root_.congrArg (fun p : Path y y => p.steps.length) h1
  exact absurd h2 (by decide)

/-- The spectrum with levels `Ωⁿ X` and the structure maps adjoint to the constant ones. -/
noncomputable def pathSpectrum (X : Pointed) : Spectrum :=
  (loopPrespectrum X).toSpectrum

/-! ## Iterated suspension-loop adjunction -/

/-- Identity path equivalence. -/
noncomputable def pathSimpleEquivRefl (α : Type u) : PathSimpleEquiv α α :=
  { toFun := id
    invFun := id
    left_inv := fun x => Path.refl x
    right_inv := fun x => Path.refl x }

/-- Composition of path equivalences. -/
noncomputable def pathSimpleEquivComp {α β γ : Type u} (e : PathSimpleEquiv α β)
    (f : PathSimpleEquiv β γ) : PathSimpleEquiv α γ :=
  { toFun := fun x => f.toFun (e.toFun x)
    invFun := fun z => e.invFun (f.invFun z)
    left_inv := fun x =>
      Path.trans
        (Path.congrArg e.invFun (f.left_inv (e.toFun x)))
        (e.left_inv x)
    right_inv := fun z =>
      Path.trans
        (Path.congrArg f.toFun (e.right_inv (f.invFun z)))
        (f.right_inv z) }

/-- n-fold suspension as a pointed type (Sigma^n X). -/
noncomputable def iteratedSigmaPointed : Nat → Pointed → Pointed
  | 0, X => X
  | n + 1, X => sigmaPointed (iteratedSigmaPointed n X)

/-- n-fold propositional loop space as a pointed type (OmegaEq^n X). -/
noncomputable def iteratedOmegaEqPointed : Nat → Pointed → Pointed
  | 0, Y => Y
  | n + 1, Y => iteratedOmegaEqPointed n (omegaEqPointed Y)

/-- Stabilized suspension-loop adjunction by iterated application. -/
noncomputable def stableAdjunction :
    (n : Nat) → (X Y : Pointed) →
      PathSimpleEquiv (PointedMap (iteratedSigmaPointed n X) Y)
        (PointedMap X (iteratedOmegaEqPointed n Y))
  | 0, _, _ => pathSimpleEquivRefl _
  | n + 1, X, Y =>
      pathSimpleEquivComp
        (loopSpaceSuspensionAdjunction (X := iteratedSigmaPointed n X) (Y := Y))
        (stableAdjunction n X (omegaEqPointed Y))

/-- Unfolding equation for the stabilized adjunction. -/
noncomputable def stableAdjunction_succ (n : Nat) (X Y : Pointed) :
    Path
      (stableAdjunction (n + 1) X Y)
      (pathSimpleEquivComp
        (loopSpaceSuspensionAdjunction (X := iteratedSigmaPointed n X) (Y := Y))
        (stableAdjunction n X (omegaEqPointed Y))) :=
  Path.stepChain rfl

/-! ## The adjunction for all n, and equivalence after suspension -/

/-- A bijection `[Σⁿ X, Y] ≅ [X, Ωⁿ Y]` for each `n`, with no naturality asked.  The iterated
adjunction gives one.

This is not a stable equivalence of `X` and `Y`: it exists for all `X` and `Y`, by
`stableAdjunction_iterated`.  For an equivalence after suspension see `SuspensionEquiv`. -/
abbrev IteratedAdjunction (X Y : Pointed) :=
  (n : Nat) → PathSimpleEquiv (PointedMap (iteratedSigmaPointed n X) Y)
    (PointedMap X (iteratedOmegaEqPointed n Y))

/-- The iterated adjunction, for any two pointed types. -/
noncomputable def stableAdjunction_iterated (X Y : Pointed) : IteratedAdjunction X Y :=
  fun n => stableAdjunction n X Y

/-- `X` and `Y` become equivalent after finitely many suspensions.  For finite complexes this is
stable equivalence. -/
structure SuspensionEquiv (X Y : Pointed.{u}) where
  /-- The number of suspensions. -/
  shift : Nat
  /-- The map `Σⁿ X → Σⁿ Y`. -/
  toMap : PointedMap (iteratedSigmaPointed shift X) (iteratedSigmaPointed shift Y)
  /-- The map `Σⁿ Y → Σⁿ X`. -/
  invMap : PointedMap (iteratedSigmaPointed shift Y) (iteratedSigmaPointed shift X)
  /-- They are inverse to each other. -/
  left_inv : ∀ x, Path (invMap.toFun (toMap.toFun x)) x
  /-- They are inverse to each other. -/
  right_inv : ∀ y, Path (toMap.toFun (invMap.toFun y)) y

/-- Without a topology any two pointed types are equivalent after one suspension, because the
suspension of a pointed type is a point. -/
noncomputable def suspensionEquiv (X Y : Pointed.{u}) : SuspensionEquiv X Y where
  shift := 1
  toMap := basepointMap _ _
  invMap := basepointMap _ _
  left_inv := fun x => Path.stepChain
    (Subsingleton.elim (α := (sigmaPointed X).carrier) _ x)
  right_inv := fun y => Path.stepChain
    (Subsingleton.elim (α := (sigmaPointed Y).carrier) _ y)

/-- Without a suspension two points and one point are not equivalent. -/
theorem no_suspensionEquiv_zero :
    ¬ ∃ e : SuspensionEquiv ⟨Bool, false⟩ ⟨Unit, ()⟩, e.shift = 0 := by
  rintro ⟨⟨n, f, g, h, _⟩, rfl⟩
  have h1 : g.toFun (f.toFun true) = true := (h true).toEq
  have h2 : g.toFun (f.toFun false) = false := (h false).toEq
  have h3 : f.toFun true = f.toFun false := rfl
  exact Bool.noConfusion (h2.symm.trans ((_root_.congrArg g.toFun h3).symm.trans h1))

/-! ## The adjunction and the Freudenthal suspension -/

/-- Degree-zero stabilized adjunction is the identity equivalence. -/
noncomputable def stableAdjunction_zero (X Y : Pointed) :
    Path (stableAdjunction 0 X Y) (pathSimpleEquivRefl (PointedMap X Y)) :=
  Path.stepChain rfl

/-- Left inverse law for each stabilized equivalence level. -/
noncomputable def stableAdjunction_left_inverse (n : Nat) (X Y : Pointed)
    (f : PointedMap (iteratedSigmaPointed n X) Y) :
    Path ((stableAdjunction n X Y).invFun ((stableAdjunction n X Y).toFun f)) f :=
  (stableAdjunction n X Y).left_inv f

/-- Right inverse law for each stabilized equivalence level. -/
noncomputable def stableAdjunction_right_inverse (n : Nat) (X Y : Pointed)
    (g : PointedMap X (iteratedOmegaEqPointed n Y)) :
    Path ((stableAdjunction n X Y).toFun ((stableAdjunction n X Y).invFun g)) g :=
  (stableAdjunction n X Y).right_inv g

/-- Certificate for a sampled stabilized suspension-loop adjunction round trip. -/
structure StableAdjunctionCertificate (n : Nat) (X Y : Pointed) where
  /-- Sampled suspended pointed map. -/
  suspendedMap : PointedMap (iteratedSigmaPointed n X) Y
  /-- Its adjunct. -/
  adjunctMap : PointedMap X (iteratedOmegaEqPointed n Y)
  /-- Decoding the adjunct back to a suspended map. -/
  decodedMap : PointedMap (iteratedSigmaPointed n X) Y
  /-- The recorded adjunct is the actual forward adjunction image. -/
  adjunctPath : Path adjunctMap ((stableAdjunction n X Y).toFun suspendedMap)
  /-- The recorded decoding is the actual inverse adjunction image. -/
  decodedPath : Path decodedMap ((stableAdjunction n X Y).invFun adjunctMap)
  /-- Left round-trip witness at the sampled map. -/
  leftRoundTrip : Path decodedMap suspendedMap
  /-- Path-algebra cancellation for the left round-trip witness. -/
  leftCancel :
    RwEq (Path.trans leftRoundTrip (Path.symm leftRoundTrip)) (Path.refl decodedMap)

/-- Build a stabilized adjunction certificate for one pointed map. -/
noncomputable def stableAdjunction_certificate (n : Nat) (X Y : Pointed)
    (f : PointedMap (iteratedSigmaPointed n X) Y) :
    StableAdjunctionCertificate n X Y where
  suspendedMap := f
  adjunctMap := (stableAdjunction n X Y).toFun f
  decodedMap := (stableAdjunction n X Y).invFun ((stableAdjunction n X Y).toFun f)
  adjunctPath := Path.refl _
  decodedPath := Path.refl _
  leftRoundTrip := stableAdjunction_left_inverse n X Y f
  leftCancel := rweq_cmpA_inv_right (stableAdjunction_left_inverse n X Y f)

/-- Freudenthal preview sends the reflexive loop to the reflexive loop at the base loop. -/
noncomputable def freudenthal_preview_basepoint (X : Pointed) :
    Path
      ((FreudenthalSuspension.freudenthalPreview X).toFun (Path.refl X.pt))
      (Path.refl (FreudenthalSuspension.suspBaseLoop (X := X.carrier) X.pt)) :=
  (FreudenthalSuspension.freudenthalPreview X).basepoint

/-- The Freudenthal preview map is definitionally the suspension map. -/
noncomputable def freudenthal_preview_toFun_def (X : Pointed) :
    Path (FreudenthalSuspension.freudenthalPreview X).toFun
      (FreudenthalSuspension.suspensionMap (X := X.carrier) X.pt) :=
  Path.stepChain rfl

/-- Basepoint path witness for the suspension map in Freudenthal preview form. -/
noncomputable def freudenthal_suspensionMap_basepoint (X : Pointed) :
    Path
      (FreudenthalSuspension.suspensionMap (X := X.carrier) X.pt (Path.refl X.pt))
      (Path.refl (FreudenthalSuspension.suspBaseLoop (X := X.carrier) X.pt)) :=
  FreudenthalSuspension.suspensionMap_basepoint (X := X.carrier) X.pt

/-! ## Duality

`SmashDual` is duality in the usual sense, for pointed types and the smash product.  It is
Spanier-Whitehead duality without suspensions; the stable form needs spectra with a smash
product, which are not here.  `AdjunctionPair` below is only an instance of the iterated
adjunction, which exists for all pairs. -/

/-- A dual of `X` for the smash product of pointed types, with the unit `S⁰ = Bool`.

The evaluation `D ∧ X → S⁰` is a function of two variables that sends basepoints to the
basepoint.  The coevaluation `S⁰ → X ∧ D` is given by the point `(coevLeft, coevRight)`.  The last
two fields are the triangle identities. -/
structure SmashDual (X : Pointed.{u}) where
  /-- The dual. -/
  dual : Pointed.{u}
  /-- Evaluation. -/
  ev : dual.carrier → X.carrier → Bool
  /-- Evaluation at the basepoint of the dual. -/
  ev_pt_left : ∀ x, ev dual.pt x = false
  /-- Evaluation at the basepoint of `X`. -/
  ev_pt_right : ∀ d, ev d X.pt = false
  /-- First coordinate of the coevaluation. -/
  coevLeft : X.carrier
  /-- Second coordinate of the coevaluation. -/
  coevRight : dual.carrier
  /-- The composite `X → X ∧ D ∧ X → X` is the identity. -/
  triangle_left : ∀ x, Path (if ev coevRight x then coevLeft else X.pt) x
  /-- The composite `D → D ∧ X ∧ D → D` is the identity. -/
  triangle_right : ∀ d, Path (if ev d coevLeft then coevRight else dual.pt) d

/-- The sphere `S⁰` is its own dual. -/
noncomputable def sphereZeroDual : SmashDual ⟨Bool, false⟩ where
  dual := ⟨Bool, false⟩
  ev := fun d x => d && x
  ev_pt_left := fun _ => rfl
  ev_pt_right := fun d => by cases d <;> rfl
  coevLeft := true
  coevRight := true
  triangle_left := fun x => Path.stepChain (by cases x <;> rfl)
  triangle_right := fun d => Path.stepChain (by cases d <;> rfl)

/-- A pointed type with a dual has at most two points. -/
theorem SmashDual.eq_or_eq {X : Pointed} (D : SmashDual X) (x : X.carrier) :
    x = D.coevLeft ∨ x = X.pt := by
  have h := (D.triangle_left x).toEq
  by_cases hx : D.ev D.coevRight x = true
  · exact Or.inl (h.symm.trans (if_pos hx))
  · exact Or.inr (h.symm.trans (if_neg hx))

/-- So a pointed type with three points has no dual. -/
theorem threePoint_no_dual : ¬ Nonempty (SmashDual ⟨Fin 3, 0⟩) := by
  rintro ⟨D⟩
  have h1 := D.eq_or_eq (1 : Fin 3)
  have h2 := D.eq_or_eq (2 : Fin 3)
  have h3 : ∀ c : Fin 3, ¬ ((1 = c ∨ (1 : Fin 3) = 0) ∧ (2 = c ∨ (2 : Fin 3) = 0)) := by decide
  exact h3 _ ⟨h1, h2⟩

/-- A second pointed type together with the iterated adjunction between the two.

This is not Spanier-Whitehead duality, and it is no condition on the two types: every pair has
it.  See `SmashDual` for duality with evaluation and coevaluation. -/
structure AdjunctionPair.{u_1, u_2} (X : Pointed.{u_1}) where
  second : Pointed.{u_2}
  adjunction : IteratedAdjunction X second

/-- The iterated adjunction between `X` and itself.  It does not make `X` self-dual: see
`threePoint_no_dual`. -/
noncomputable def canonicalAdjunctionPair (X : Pointed) :
    AdjunctionPair X where
  second := X
  adjunction := fun n => stableAdjunction n X X

/-- The second type of the canonical pair is X. -/
noncomputable def canonicalAdjunctionPair_second (X : Pointed) :
    Path (canonicalAdjunctionPair X).second X :=
  Path.stepChain rfl

/-- The canonical pair carries the iterated adjunction. -/
noncomputable def canonicalAdjunctionPair_level (n : Nat) (X : Pointed) :
    Path ((canonicalAdjunctionPair X).adjunction n) (stableAdjunction n X X) :=
  Path.stepChain rfl

/-- Left inverse law for the canonical pair. -/
noncomputable def canonicalAdjunctionPair_left_inverse (n : Nat) (X : Pointed)
    (f : PointedMap (iteratedSigmaPointed n X) X) :
    Path (((canonicalAdjunctionPair X).adjunction n).invFun
      (((canonicalAdjunctionPair X).adjunction n).toFun f)) f :=
  ((canonicalAdjunctionPair X).adjunction n).left_inv f

/-- Right inverse law for the canonical pair. -/
noncomputable def canonicalAdjunctionPair_right_inverse (n : Nat) (X : Pointed)
    (g : PointedMap X (iteratedOmegaEqPointed n X)) :
    Path (((canonicalAdjunctionPair X).adjunction n).toFun
      (((canonicalAdjunctionPair X).adjunction n).invFun g)) g :=
  ((canonicalAdjunctionPair X).adjunction n).right_inv g

/-! ## Stable homotopy groups of spheres (basic stems) -/

/-- The stable homotopy groups of spheres in degrees 0 to 9, recorded from Toda's tables and
not computed.  Above degree 9 nothing is recorded, and the type is empty, which no group is. -/
noncomputable def StablePi : Nat → Type
  | 0 => Int
  | 1 => StableStems.StableStem1
  | 2 => StableStems.StableStem2
  | 3 => StableStems.StableStem3
  | 4 => StableStems.StableStem4
  | 5 => StableStems.StableStem5
  | 6 => StableStems.StableStem6
  | 7 => StableStems.StableStem7
  | 8 => StableStems.StableStem8
  | 9 => StableStems.StableStem9
  | _ => Empty

/-- Exactly the degrees up to 9 are recorded. -/
theorem stablePi_nonempty_iff (n : Nat) : Nonempty (StablePi n) ↔ n ≤ 9 := by
  constructor
  · rintro ⟨x⟩
    by_cases h : n ≤ 9
    · exact h
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
      exact nomatch (show Empty from x)
  · intro h
    match n, h with
    | 0, _ => exact ⟨(0 : Int)⟩
    | 1, _ => exact ⟨StableStems.eta⟩
    | 2, _ => exact ⟨StableStems.etaSquared⟩
    | 3, _ => exact ⟨StableStems.nu⟩
    | 4, _ => exact ⟨()⟩
    | 5, _ => exact ⟨()⟩
    | 6, _ => exact ⟨StableStems.nuSquared⟩
    | 7, _ => exact ⟨StableStems.sigma⟩
    | 8, _ => exact ⟨StableStems.epsilon⟩
    | 9, _ => exact ⟨StableStems.mu⟩

/-- pi_s_1 is Z2. -/
noncomputable def stablePi_one_def : Path (StablePi 1) StableStems.Z2 :=
  Path.stepChain rfl

/-- pi_s_2 is Z2. -/
noncomputable def stablePi_two_def : Path (StablePi 2) StableStems.Z2 :=
  Path.stepChain rfl

/-- pi_s_3 is Z24. -/
noncomputable def stablePi_three_def : Path (StablePi 3) StableStems.Z24 :=
  Path.stepChain rfl

/-- pi_s_4 is trivial. -/
noncomputable def stablePi_four_trivial : ∀ x : StablePi 4, Path x () := fun x =>
  Path.stepChain (StableStems.stableStem4_trivial x)

/-- pi_s_5 is trivial. -/
noncomputable def stablePi_five_trivial : ∀ x : StablePi 5, Path x () := fun x =>
  Path.stepChain (StableStems.stableStem5_trivial x)

/-- pi_s_7 is Z240. -/
noncomputable def stablePi_seven_def : Path (StablePi 7) StableStems.Z240 :=
  Path.stepChain rfl

/-- Two copies of the eta class are zero.  The exact order is in `etaTorsionCertificate`. -/
noncomputable def stablePi_one_two_torsion :
    Path ((2 : Nat) • StableStems.eta) (0 : StableStems.StableStem1) :=
  Path.stepChain StableStems.two_eta_zero

/-- Two copies of the eta-squared class are zero.  The exact order is in
`etaSquaredTorsionCertificate`. -/
noncomputable def stablePi_two_two_torsion :
    Path ((2 : Nat) • StableStems.etaSquared) (0 : StableStems.StableStem2) :=
  Path.stepChain StableStems.two_etaSquared_zero

/-- Twenty-four copies of the nu class are zero.  The exact order is in `nuTorsionCertificate`. -/
noncomputable def stablePi_three_twentyfour_torsion :
    Path ((24 : Nat) • StableStems.nu) (0 : StableStems.StableStem3) :=
  Path.stepChain StableStems.twentyfour_nu_zero

/-- Two hundred and forty copies of the sigma class are zero.  The exact order is in
`sigmaTorsionCertificate`. -/
noncomputable def stablePi_seven_twohundredforty_torsion :
    Path ((240 : Nat) • StableStems.sigma) (0 : StableStems.StableStem7) :=
  Path.stepChain StableStems.twohundredforty_sigma_zero

/-- Add `x` to `z`, `n` times. -/
def iteratedSum {A : Type} (add : A → A → A) (z x : A) : Nat → A
  | 0 => z
  | n + 1 => add (iteratedSum add z x n) x

/-- The order of a named element of a stable stem: `order` is the least positive number of copies
of the element that add up to zero. -/
structure StableStemTorsionCertificate where
  /-- Stable stem index. -/
  stemIndex : Nat
  /-- The order of the element. -/
  order : Nat
  /-- It is positive. -/
  order_pos : 0 < order
  /-- Carrier in which the torsion calculation is checked. -/
  carrier : Type
  /-- Named element of the carrier. -/
  generator : carrier
  /-- Zero element of the carrier. -/
  zeroElement : carrier
  /-- Addition of the carrier. -/
  add : carrier → carrier → carrier
  /-- The multiple of the named element. -/
  multiple : carrier
  /-- It is the sum of `order` copies of the element. -/
  multiplePath : Path multiple (iteratedSum add zeroElement generator order)
  /-- Computational path witnessing the torsion relation. -/
  torsionPath : Path multiple zeroElement
  /-- Fewer copies do not add up to zero. -/
  minimal : ∀ k, 0 < k → k < order → iteratedSum add zeroElement generator k ≠ zeroElement

/-- In `ℤ/n` the sum of `k` copies of 1 is `k` modulo `n`. -/
theorem iteratedSum_fin (n : Nat) (hn : 1 < n) (k : Nat) :
    (iteratedSum (fun a b : Fin n => a + b) ⟨0, by omega⟩ ⟨1, hn⟩ k).val = k % n := by
  induction k with
  | zero => exact (Nat.zero_mod n).symm
  | succ k ih =>
      show ((iteratedSum (fun a b : Fin n => a + b) ⟨0, by omega⟩ ⟨1, hn⟩ k).val + 1) % n = _
      rw [ih, Nat.mod_add_mod]

theorem iteratedSum_fin_ne (n : Nat) (hn : 1 < n) (k : Nat) (h0 : 0 < k) (hk : k < n) :
    iteratedSum (fun a b : Fin n => a + b) ⟨0, by omega⟩ ⟨1, hn⟩ k ≠ ⟨0, by omega⟩ := by
  intro h
  have h1 := iteratedSum_fin n hn k
  rw [h, Nat.mod_eq_of_lt hk] at h1
  exact absurd h1.symm (Nat.ne_of_gt h0)

theorem iteratedSum_fin_self (n : Nat) (hn : 1 < n) :
    iteratedSum (fun a b : Fin n => a + b) ⟨0, by omega⟩ ⟨1, hn⟩ n = ⟨0, by omega⟩ :=
  Fin.ext ((iteratedSum_fin n hn n).trans (Nat.mod_self n))

/-- Being killed by a number is not enough: 48 copies of `ν` add up to zero, and the order of `ν`
is 24, so no certificate for `ν` has order 48. -/
theorem nu_order_not_48 (C : StableStemTorsionCertificate) (hC : C.carrier = Fin 24)
    (hadd : HEq C.add (fun a b : Fin 24 => a + b)) (h0 : HEq C.zeroElement (0 : Fin 24))
    (hg : HEq C.generator (1 : Fin 24)) : C.order ≠ 48 := by
  obtain ⟨_, order, hpos, carrier, g, z, add, m, _, _, hmin⟩ := C
  cases hC
  cases hadd
  cases h0
  cases hg
  rintro (rfl : order = 48)
  exact hmin 24 (by omega) (by omega) (iteratedSum_fin_self 24 (by omega))

/-- Torsion certificate for eta in the first stable stem. -/
noncomputable def etaTorsionCertificate : StableStemTorsionCertificate where
  stemIndex := 1
  order := 2
  order_pos := by decide
  carrier := StablePi 1
  generator := StableStems.eta
  zeroElement := (0 : StableStems.StableStem1)
  add := fun a b : Fin 2 => a + b
  multiple := (2 : Nat) • StableStems.eta
  multiplePath := Path.stepChain
    (Eq.trans (stablePi_one_two_torsion).toEq (iteratedSum_fin_self 2 (by decide)).symm)
  torsionPath := stablePi_one_two_torsion
  minimal := iteratedSum_fin_ne 2 (by decide)

/-- Torsion certificate for eta squared in the second stable stem. -/
noncomputable def etaSquaredTorsionCertificate : StableStemTorsionCertificate where
  stemIndex := 2
  order := 2
  order_pos := by decide
  carrier := StablePi 2
  generator := StableStems.etaSquared
  zeroElement := (0 : StableStems.StableStem2)
  add := fun a b : Fin 2 => a + b
  multiple := (2 : Nat) • StableStems.etaSquared
  multiplePath := Path.stepChain
    (Eq.trans (stablePi_two_two_torsion).toEq (iteratedSum_fin_self 2 (by decide)).symm)
  torsionPath := stablePi_two_two_torsion
  minimal := iteratedSum_fin_ne 2 (by decide)

/-- Torsion certificate for nu in the third stable stem. -/
noncomputable def nuTorsionCertificate : StableStemTorsionCertificate where
  stemIndex := 3
  order := 24
  order_pos := by decide
  carrier := StablePi 3
  generator := StableStems.nu
  zeroElement := (0 : StableStems.StableStem3)
  add := fun a b : Fin 24 => a + b
  multiple := (24 : Nat) • StableStems.nu
  multiplePath := Path.stepChain
    (Eq.trans (stablePi_three_twentyfour_torsion).toEq (iteratedSum_fin_self 24 (by decide)).symm)
  torsionPath := stablePi_three_twentyfour_torsion
  minimal := iteratedSum_fin_ne 24 (by decide)

/-- Torsion certificate for sigma in the seventh stable stem. -/
noncomputable def sigmaTorsionCertificate : StableStemTorsionCertificate where
  stemIndex := 7
  order := 240
  order_pos := by decide
  carrier := StablePi 7
  generator := StableStems.sigma
  zeroElement := (0 : StableStems.StableStem7)
  add := fun a b : Fin 240 => a + b
  multiple := (240 : Nat) • StableStems.sigma
  multiplePath := Path.stepChain
    (Eq.trans (stablePi_seven_twohundredforty_torsion).toEq (iteratedSum_fin_self 240 (by decide)).symm)
  torsionPath := stablePi_seven_twohundredforty_torsion
  minimal := iteratedSum_fin_ne 240 (by decide)

/-- pi_s_8 is generated by a Z2 x Z2 basis. -/
noncomputable def stablePi_eight_generators :
    ∀ x : StablePi 8, Σ a b : StableStems.Z2, Path x (a, b)
  | (a, b) => ⟨a, b, Path.refl (a, b)⟩

/-- Concrete coordinate certificate for an element of the eighth stable stem. -/
structure StablePiEightCertificate where
  /-- The sampled element. -/
  element : StablePi 8
  /-- First Z₂ coordinate. -/
  first : StableStems.Z2
  /-- Second Z₂ coordinate. -/
  second : StableStems.Z2
  /-- Computational path from the element to its recorded coordinates. -/
  coordinatePath : Path element (first, second)

/-- Build the coordinate certificate for `π₈^s`. -/
noncomputable def stablePi_eight_certificate (x : StablePi 8) :
    StablePiEightCertificate :=
  match stablePi_eight_generators x with
  | ⟨a, b, p⟩ =>
      { element := x, first := a, second := b, coordinatePath := p }

/-- pi_s_9 is generated by a Z2 x Z2 x Z2 basis. -/
noncomputable def stablePi_nine_generators :
    ∀ x : StablePi 9, Σ a b c : StableStems.Z2, Path x (a, b, c)
  | (a, b, c) => ⟨a, b, c, Path.refl (a, b, c)⟩

/-- Concrete coordinate certificate for an element of the ninth stable stem. -/
structure StablePiNineCertificate where
  /-- The sampled element. -/
  element : StablePi 9
  /-- First Z₂ coordinate. -/
  first : StableStems.Z2
  /-- Second Z₂ coordinate. -/
  second : StableStems.Z2
  /-- Third Z₂ coordinate. -/
  third : StableStems.Z2
  /-- Computational path from the element to its recorded coordinates. -/
  coordinatePath : Path element (first, second, third)

/-- Build the coordinate certificate for `π₉^s`. -/
noncomputable def stablePi_nine_certificate (x : StablePi 9) :
    StablePiNineCertificate :=
  match stablePi_nine_generators x with
  | ⟨a, b, c, p⟩ =>
      { element := x, first := a, second := b, third := c, coordinatePath := p }

/-! ## Additional theorems -/

theorem basepointMap_toFun_const (X Y : Pointed) (x : X.carrier) :
    (basepointMap X Y).toFun x = Y.pt := by
  rfl

theorem basepointMap_toFun_basepoint (X Y : Pointed) :
    (basepointMap X Y).toFun X.pt = Y.pt := by
  rfl

theorem omegaSpectrum_toSpectrum_level (E : OmegaSpectrum) (n : Nat) :
    (OmegaSpectrum.toSpectrum E).level n = E.level n := by
  rfl

theorem iteratedLoopPointed_zero_eq (X : Pointed) :
    iteratedLoopPointed 0 X = X := by
  rfl

theorem iteratedLoopPointed_succ_eq (n : Nat) (X : Pointed) :
    iteratedLoopPointed (n + 1) X = loopPointed (iteratedLoopPointed n X) := by
  rfl

theorem loopPrespectrum_level_eq (X : Pointed) (n : Nat) :
    (loopPrespectrum X).level n = iteratedLoopPointed n X := by
  rfl

theorem pathSpectrum_eq_toSpectrum (X : Pointed) :
    pathSpectrum X = (loopPrespectrum X).toSpectrum := by
  rfl

theorem pathSimpleEquivComp_toFun_assoc {α β γ δ : Type u}
    (e : PathSimpleEquiv α β) (f : PathSimpleEquiv β γ) (g : PathSimpleEquiv γ δ)
    (x : α) :
    (pathSimpleEquivComp (pathSimpleEquivComp e f) g).toFun x =
      g.toFun (f.toFun (e.toFun x)) := by
  rfl

theorem pathSimpleEquivComp_invFun_assoc {α β γ δ : Type u}
    (e : PathSimpleEquiv α β) (f : PathSimpleEquiv β γ) (g : PathSimpleEquiv γ δ)
    (z : δ) :
    (pathSimpleEquivComp (pathSimpleEquivComp e f) g).invFun z =
      e.invFun (f.invFun (g.invFun z)) := by
  rfl

theorem stableAdjunction_iterated_apply_eq (X Y : Pointed) (n : Nat) :
    stableAdjunction_iterated X Y n = stableAdjunction n X Y := by
  rfl

theorem stableAdjunction_zero_toFun_id (X Y : Pointed) (f : PointedMap X Y) :
    (stableAdjunction 0 X Y).toFun f = f := by
  rfl

theorem canonicalAdjunctionPair_level_eq (n : Nat) (X : Pointed) :
    ((canonicalAdjunctionPair X).adjunction n) = stableAdjunction n X X := by
  rfl

theorem stablePi_one_eq_Z2 :
    StablePi 1 = StableStems.Z2 := by
  rfl

theorem stablePi_two_eq_Z2 :
    StablePi 2 = StableStems.Z2 := by
  rfl

theorem stablePi_three_eq_Z24 :
    StablePi 3 = StableStems.Z24 := by
  rfl

/-- Left round-trip for stable adjunction at level `n`, as a computational path. -/
noncomputable def cp_stableAdjunction_left_path (n : Nat) (X Y : Pointed)
    (f : PointedMap (iteratedSigmaPointed n X) Y) :
    Path ((stableAdjunction n X Y).invFun ((stableAdjunction n X Y).toFun f)) f :=
  stableAdjunction_left_inverse n X Y f

/-- Right round-trip for stable adjunction at level `n`, as a computational path. -/
noncomputable def cp_stableAdjunction_right_path (n : Nat) (X Y : Pointed)
    (g : PointedMap X (iteratedOmegaEqPointed n Y)) :
    Path ((stableAdjunction n X Y).toFun ((stableAdjunction n X Y).invFun g)) g :=
  stableAdjunction_right_inverse n X Y g

/-- The levels of `pathSpectrum` are those of the prespectrum that it comes from. -/
noncomputable def cp_pathSpectrum_level_path (X : Pointed) (n : Nat) :
    Path ((pathSpectrum X).level n) ((loopPrespectrum X).toSpectrum.level n) :=
  Path.stepChain rfl

/-- The reflexive path at an element of a recorded stem. -/
noncomputable def cp_stablePi_refl (n : Nat) (x : StablePi n) : Path x x :=
  Path.refl x

/-! ## Former names

`SuspensionEquiv` is the equivalence after suspension, `SmashDual` is duality and
`OmegaSpectrum` is the notion of an Omega-spectrum. -/

@[deprecated loopPrespectrum (since := "2026-12-23"), reducible]
alias pathOmegaSpectrum := loopPrespectrum
@[deprecated loopPrespectrum_not_injective (since := "2026-12-23")]
alias pathOmegaSpectrum_not_injective := loopPrespectrum_not_injective
@[deprecated loopPrespectrum_level_eq (since := "2026-12-23")]
alias pathOmegaSpectrum_level_eq := loopPrespectrum_level_eq
@[deprecated IteratedAdjunction (since := "2026-12-23"), reducible]
alias StableEquiv := IteratedAdjunction
@[deprecated stableAdjunction_iterated (since := "2026-12-23"), reducible]
alias stableAdjunction_stableEquiv := stableAdjunction_iterated
@[deprecated stableAdjunction_iterated_apply_eq (since := "2026-12-23")]
alias stableAdjunction_stableEquiv_apply_eq := stableAdjunction_iterated_apply_eq
@[deprecated AdjunctionPair (since := "2026-12-23"), reducible]
alias SpanierWhiteheadDuality := AdjunctionPair
@[deprecated canonicalAdjunctionPair (since := "2026-12-23"), reducible]
alias canonicalSpanierWhiteheadDuality := canonicalAdjunctionPair
@[deprecated canonicalAdjunctionPair_second (since := "2026-12-23"), reducible]
alias canonicalSWDuality_dual := canonicalAdjunctionPair_second
@[deprecated canonicalAdjunctionPair_level (since := "2026-12-23"), reducible]
alias canonicalSWDuality_level := canonicalAdjunctionPair_level
@[deprecated canonicalAdjunctionPair_level_eq (since := "2026-12-23")]
alias canonicalSWDuality_level_eq := canonicalAdjunctionPair_level_eq
@[deprecated canonicalAdjunctionPair_left_inverse (since := "2026-12-23"), reducible]
alias canonicalSWDuality_left_inverse := canonicalAdjunctionPair_left_inverse
@[deprecated canonicalAdjunctionPair_right_inverse (since := "2026-12-23"), reducible]
alias canonicalSWDuality_right_inverse := canonicalAdjunctionPair_right_inverse
@[deprecated canonicalAdjunctionPair_left_inverse (since := "2026-12-23"), reducible]
alias cp_canonicalSW_left_path := canonicalAdjunctionPair_left_inverse
@[deprecated canonicalAdjunctionPair_right_inverse (since := "2026-12-23"), reducible]
alias cp_canonicalSW_right_path := canonicalAdjunctionPair_right_inverse

/-! ## Summary -/

-- We defined spectra, prespectra and Omega-spectra of pointed types, iterated the
-- suspension-loop adjunction, defined duality for the smash product of pointed types,
-- and recorded the first stable stems with the orders of their generators.

end StableHomotopy
end Homotopy
end Path
end ComputationalPaths
