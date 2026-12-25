/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.CofiberSequence
import ComputationalPaths.Path.Homotopy.SuspensionLoop
import ComputationalPaths.Path.Homotopy.HigherHomotopy
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Cofibre sequences

Mapping cones, the maps A → B → Cf → ΣA of a cofibre sequence, suspension of maps,
iterated cofibres, and the colimit of a sequence of maps.  Nothing here asks a map to be
a cofibration.

## Key Results

- `cofiberGlue`, `puppe_exact_1`, `puppe_exact_2`, `coexact_first_stage`: the composites of
  two consecutive maps are constant, with value the cone point or the north pole.
  `CofiberSequence.lean` has the two statements that an image is a preimage.  They say that
  the sequence of pointed sets is exact if `A` has a point.  If `A` is empty, Cf → ΣA sends
  the cone point to the south pole, which isn't the north pole, so it isn't a map of pointed
  sets and the statement at Cf is not exactness.
- `suspMap`: the suspension of a map
- `doubleCofiber`: the cofibre of the inclusion B → Cf
- `sequenceColimit`: the set-level colimit of a sequence, with its universal property.
  For discrete spaces it has the components of the mapping telescope as its points.
- `SequenceMap`, `sequenceColimitMap`: maps of sequences and the maps they induce on the
  colimits, which preserve identities and composites

## References

- HoTT Book, Chapter 8
- May, "A Concise Course in Algebraic Topology", Chapter 8
-/

namespace ComputationalPaths.Path
namespace CofibrationPaths

open Homotopy.CofiberSequence SuspensionLoop HigherHomotopy CompPath

universe u

variable {A B C : Type u}

/-! ## Mapping Cone Properties -/

/-- The inclusion map from B into Cofiber f. -/
noncomputable def cofiberIncl (f : A → B) : B → Cofiber f :=
  cofiberInclusion f

/-- The cofiber basepoint. -/
noncomputable def cofiberPt (f : A → B) : Cofiber f :=
  Cofiber.basepoint f

/-- The gluing path in the cofiber: f(a) is identified with the basepoint. -/
noncomputable def cofiberGlue (f : A → B) (a : A) :
    Path (cofiberIncl f (f a)) (cofiberPt f) :=
  Cofiber.glue f a

/-- Inclusion followed by glue gives a null-homotopy of the composite. -/
noncomputable def cofiber_composite_null (f : A → B) (a : A) :
    Path (cofiberIncl f (f a)) (cofiberPt f) :=
  cofiberGlue f a

/-- The composite A → B → Cf is constant at the basepoint.  This is one half of exactness
at B. -/
noncomputable def cofiber_exact_left (f : A → B) :
    ∀ a : A, Path (cofiberIncl f (f a)) (cofiberPt f) :=
  fun a => cofiberGlue f a

/-! ## Suspension Functoriality -/

/-- Suspension of a map: given f : A → B, define Σf : ΣA → ΣB. -/
noncomputable def suspMap (f : A → B) : Suspension A → Suspension B :=
  Quot.lift
    (fun s => match s with
      | Sum.inl _ => Suspension.north (X := B)
      | Sum.inr _ => Suspension.south (X := B))
    (by
      intro x y h
      cases h with
      | glue a =>
        exact Quot.sound
          (PushoutCompPathRel.glue
            (A := PUnit') (B := PUnit') (C := B)
            (f := fun _ => PUnit'.unit)
            (g := fun _ => PUnit'.unit) (f a)))

/-- Suspension sends north to north. -/
theorem suspMap_north (f : A → B) :
    suspMap f (Suspension.north (X := A)) = Suspension.north (X := B) := by
  rfl

/-- Suspension sends south to south. -/
theorem suspMap_south (f : A → B) :
    suspMap f (Suspension.south (X := A)) = Suspension.south (X := B) := by
  rfl

/-! ## Iterated Cofiber -/

/-- The cofiber of the inclusion B → Cf is the double cofiber. -/
noncomputable def doubleCofiber (f : A → B) : Type u :=
  Cofiber (cofiberIncl f)

/-- Double cofiber inclusion. -/
noncomputable def doubleCofiber_incl (f : A → B) : Cofiber f → doubleCofiber f :=
  cofiberInclusion (cofiberIncl f)

/-- Double cofiber basepoint. -/
noncomputable def doubleCofiber_pt (f : A → B) : doubleCofiber f :=
  Cofiber.basepoint (cofiberIncl f)

/-- The glue in the double cofiber identifies images of B. -/
noncomputable def doubleCofiber_glue (f : A → B) (b : B) :
    Path (doubleCofiber_incl f (cofiberIncl f b)) (doubleCofiber_pt f) :=
  Cofiber.glue (cofiberIncl f) b

/-! ## Null composites -/

/-- The composite B → Cf → C(incl) is null.  Coexactness, the statement that a map out of
Cf that is null on B factors through C(incl), isn't proved here. -/
noncomputable def coexact_first_stage (f : A → B) (b : B) :
    Path (doubleCofiber_incl f (cofiberIncl f b)) (doubleCofiber_pt f) :=
  doubleCofiber_glue f b

/-- The connecting map Cf → ΣA sends B to north. -/
noncomputable def connecting_map_on_B (f : A → B) (b : B) :
    Path (cofiberToSuspension f (cofiberIncl f b)) (Suspension.north (X := A)) :=
  Path.refl _

/-! ## Puppe Sequence Data -/

/-- Three maps with the types of the Puppe sequence A → B → Cf → ΣA of `f`.  No condition
relates them to `f`; the maps of the Puppe sequence are `extendedPuppe f`. -/
structure ExtendedPuppe (A B : Type u) (f : A → B) where
  /-- The map from A to B. -/
  mapAB : A → B
  /-- The inclusion B → Cf. -/
  incl : B → Cofiber f
  /-- The connecting map Cf → ΣA. -/
  connecting : Cofiber f → Suspension A

/-- Construct the extended Puppe sequence from f. -/
noncomputable def extendedPuppe (f : A → B) : ExtendedPuppe A B f where
  mapAB := f
  incl := cofiberIncl f
  connecting := cofiberToSuspension f

/-- The first composite in the Puppe sequence is null. -/
noncomputable def puppe_exact_1 (f : A → B) (a : A) :
    Path ((extendedPuppe f).incl ((extendedPuppe f).mapAB a)) (cofiberPt f) :=
  cofiberGlue f a

/-- The second composite in the Puppe sequence is constant at the north pole.  If `A` is
empty, the cone point goes to the south pole instead
(`cofiberToSuspension_basepoint_iff`). -/
noncomputable def puppe_exact_2 (f : A → B) (b : B) :
    Path ((extendedPuppe f).connecting ((extendedPuppe f).incl b))
         (Suspension.north (X := A)) :=
  Path.refl _

/-! ## Sequences of maps and their colimits -/

/-- A sequence of types and maps, from which a mapping telescope is formed.  The record is
the sequence itself; the set-level colimit is `sequenceColimit`. -/
structure MappingTelescope where
  /-- The sequence of spaces. -/
  space : Nat → Type u
  /-- The bonding maps. -/
  bond : (n : Nat) → space n → space (n + 1)

/-- The generating relation of the colimit: `x` in the `n`-th space and its image in the
next one. -/
inductive SequenceColimitRel (T : MappingTelescope.{u}) :
    (Σ n, T.space n) → (Σ n, T.space n) → Prop
  | glue (n : Nat) (x : T.space n) : SequenceColimitRel T ⟨n, x⟩ ⟨n + 1, T.bond n x⟩

/-- The set-level colimit of a sequence: all its points, with `x` and its image under the
bonding map identified. -/
def sequenceColimit (T : MappingTelescope.{u}) : Type u :=
  Quot (SequenceColimitRel T)

/-- The map from the `n`-th space to the colimit. -/
def sequenceColimitIncl (T : MappingTelescope.{u}) (n : Nat) (x : T.space n) :
    sequenceColimit T :=
  Quot.mk _ ⟨n, x⟩

/-- A point and its image under the bonding map agree in the colimit. -/
noncomputable def sequenceColimitGlue (T : MappingTelescope.{u}) (n : Nat) (x : T.space n) :
    Path (sequenceColimitIncl T n x) (sequenceColimitIncl T (n + 1) (T.bond n x)) :=
  Path.ofEq (Quot.sound (SequenceColimitRel.glue n x))

/-- A family of maps that is compatible with the bonding maps factors through the
colimit. -/
def sequenceColimitDesc (T : MappingTelescope.{u}) {X : Type u} (g : ∀ n, T.space n → X)
    (h : ∀ n x, g (n + 1) (T.bond n x) = g n x) : sequenceColimit T → X :=
  Quot.lift (fun p => g p.1 p.2) (by rintro _ _ ⟨n, x⟩; exact (h n x).symm)

/-- The factorization through the colimit is unique. -/
theorem sequenceColimitDesc_unique (T : MappingTelescope.{u}) {X : Type u}
    (g : ∀ n, T.space n → X) (h : ∀ n x, g (n + 1) (T.bond n x) = g n x)
    (k : sequenceColimit T → X) (hk : ∀ n x, k (sequenceColimitIncl T n x) = g n x) :
    k = sequenceColimitDesc T g h := by
  funext y
  induction y using Quot.ind with
  | _ p => exact hk p.1 p.2

/-! ## Maps of sequences -/

/-- A map of sequences: a map in each degree that commutes with the bonding maps. -/
structure SequenceMap (S T : MappingTelescope.{u}) where
  /-- The map in degree `n`. -/
  component : ∀ n, S.space n → T.space n
  /-- The maps commute with the bonding maps. -/
  naturality : ∀ n x, Path (T.bond n (component n x)) (component (n + 1) (S.bond n x))

/-- The identity map of a sequence. -/
noncomputable def SequenceMap.id (S : MappingTelescope.{u}) : SequenceMap S S where
  component _ x := x
  naturality _ _ := Path.refl _

/-- The composite of two maps of sequences, `α` first. -/
noncomputable def SequenceMap.comp {R S T : MappingTelescope.{u}} (α : SequenceMap R S)
    (β : SequenceMap S T) : SequenceMap R T where
  component n x := β.component n (α.component n x)
  naturality n x := Path.trans (β.naturality n (α.component n x))
    (Path.congrArg (β.component (n + 1)) (α.naturality n x))

/-- The map that a map of sequences induces on the colimits. -/
def sequenceColimitMap {S T : MappingTelescope.{u}} (α : SequenceMap S T) :
    sequenceColimit S → sequenceColimit T :=
  sequenceColimitDesc S (fun n x => sequenceColimitIncl T n (α.component n x)) fun n x => by
    rw [← (α.naturality n x).toEq]
    exact (sequenceColimitGlue T n (α.component n x)).toEq.symm

/-- The value of the induced map on a point of the `n`-th space. -/
theorem sequenceColimitMap_incl {S T : MappingTelescope.{u}} (α : SequenceMap S T) (n : Nat)
    (x : S.space n) :
    sequenceColimitMap α (sequenceColimitIncl S n x) =
      sequenceColimitIncl T n (α.component n x) :=
  rfl

/-- The identity map of a sequence induces the identity. -/
theorem sequenceColimitMap_id (S : MappingTelescope.{u}) :
    sequenceColimitMap (SequenceMap.id S) = fun x => x :=
  (sequenceColimitDesc_unique S _ _ (fun x => x) fun _ _ => rfl).symm

/-- The induced map of a composite is the composite of the induced maps. -/
theorem sequenceColimitMap_comp {R S T : MappingTelescope.{u}} (α : SequenceMap R S)
    (β : SequenceMap S T) :
    sequenceColimitMap (α.comp β) = sequenceColimitMap β ∘ sequenceColimitMap α :=
  (sequenceColimitDesc_unique R _ _ (sequenceColimitMap β ∘ sequenceColimitMap α)
    fun _ _ => rfl).symm

/-- The maps that send a point to `0` in each degree are not a map from the constant sequence
of a point to the sequence of natural numbers with bonding map `n ↦ n + 1`. -/
theorem not_sequenceMap_zero :
    ¬ ∃ α : SequenceMap ⟨fun _ => PUnit, fun _ x => x⟩ ⟨fun _ => Nat, fun _ n => n + 1⟩,
      ∀ n x, α.component n x = 0 := by
  rintro ⟨α, h⟩
  have h₁ := (α.naturality 0 PUnit.unit).toEq
  simp [h] at h₁

/-- The n-th cofiber of a sequence: the cofibre of the single map `bond n`. -/
noncomputable def telescopeCofiber (T : MappingTelescope) (n : Nat) : Type u :=
  Cofiber (T.bond n)

/-- Inclusion of the n-th space into its cofiber. -/
noncomputable def telescopeIncl (T : MappingTelescope) (n : Nat) :
    T.space (n + 1) → telescopeCofiber T n :=
  cofiberInclusion (T.bond n)

/-- The basepoint of the n-th cofiber. -/
noncomputable def telescopePt (T : MappingTelescope) (n : Nat) : telescopeCofiber T n :=
  Cofiber.basepoint (T.bond n)

/-- The composite of `bond n` with the inclusion into its cofibre is null.  This concerns
one map of the sequence, not the colimit. -/
noncomputable def telescope_exact (T : MappingTelescope) (n : Nat) (x : T.space n) :
    Path (telescopeIncl T n (T.bond n x)) (telescopePt T n) :=
  Cofiber.glue (T.bond n) x

/-! ## Path-level Properties -/

/-- Suspension north is preserved by identity suspension map. -/
theorem susp_north_preserved :
    suspMap (f := fun (x : A) => x) (Suspension.north (X := A)) = Suspension.north (X := A) := by
  rfl

/-- In the cofibre of the identity, every point of A is joined to the basepoint. -/
noncomputable def cofiber_id_trivial (a : A) :
    Path (cofiberIncl (fun x : A => x) a) (cofiberPt (fun x : A => x)) :=
  cofiberGlue (fun x : A => x) a

/-- `puppe_exact_2` for the identity map. -/
noncomputable def puppe_id_trivial (a : A) :
    Path (cofiberToSuspension (fun x : A => x) (cofiberIncl (fun x : A => x) a))
         (Suspension.north (X := A)) :=
  Path.refl _

/-- Cofibre sequence data: a map, and a path that contracts its image in its cofibre.  The
map can be any map; it isn't asked to be a cofibration. -/
structure CofibrationData (A B : Type u) where
  /-- The map. -/
  map : A → B
  /-- The composite A → B → Cofiber map is null. -/
  exact : ∀ a, Path (cofiberInclusion map (map a)) (Cofiber.basepoint map) :=
    fun a => Cofiber.glue map a

/-- The cofibre of the map of a cofibre sequence. -/
noncomputable def CofibrationData.cofiber {A B : Type u} (D : CofibrationData A B) : Type u :=
  Cofiber D.map

/-- Construct cofibre sequence data from a map. -/
noncomputable def mkCofibrationData (f : A → B) : CofibrationData A B where
  map := f

/-- Any path from the image of `f a` to the basepoint has the same proof field as the glue
path (proof irrelevance of `Eq`). -/
theorem cofiberGlue_Subsingleton.elim (f : A → B) (a : A)
    (p : Path (cofiberIncl f (f a)) (cofiberPt f)) :
    p.proof = (cofiberGlue f a).proof := by
  rfl

/-- Two cofiber glue paths have the same proof component. -/
theorem cofiberGlue_proof_eq (f : A → B) (a : A) :
    (Cofiber.glue f a).toEq = (cofiberGlue f a).toEq := by
  rfl

/-- Cofiber inclusion composed with toEq. -/
theorem cofiber_incl_eq (f : A → B) (a : A) :
    (cofiberGlue f a).toEq = (Cofiber.glue f a).toEq := by
  rfl

/-- Double cofiber glue proof equality. -/
theorem doubleCofiber_proof_eq (f : A → B) (b : B) :
    (doubleCofiber_glue f b).toEq = (Cofiber.glue (cofiberIncl f) b).toEq := by
  rfl

end CofibrationPaths
end ComputationalPaths.Path
