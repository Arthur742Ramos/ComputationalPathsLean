/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.KanComplex
import ComputationalPaths.Path.Homotopy.NerveRealization
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Images of horns and horn fillers under simplicial maps

`PathPreservingSSetMap` is a map of simplicial sets (equations for faces and
degeneracies), and `mapPath` is `congrArg` followed by `refl`.  `mapHornFiller`
sends a filler of a horn to a filler of the image horn, so Kan fillers on the source
fill the horns that come from the source (`fillMappedHorn`,
`fillMappedInnerHorn`).  The target need not be a Kan complex: `exists_kan_source_not_kan_target`
maps the nerve of a group to the 1-simplex, which has a horn without a filler.
-/

namespace ComputationalPaths
namespace Simplicial
namespace PathCoherence

open ComputationalPaths.Path
open Path.Homotopy.KanComplex

universe u

/-- A simplicial map equipped with explicit path action on each degree. -/
structure PathPreservingSSetMap (S T : SSetData.{u}) where
  map : ∀ n, S.obj n → T.obj n
  map_face : ∀ (n : Nat) (i : Fin (n + 2)) (x : S.obj (n + 1)),
    map n (S.face n i x) = T.face n i (map (n + 1) x)
  map_degen : ∀ (n : Nat) (i : Fin (n + 1)) (x : S.obj n),
    map (n + 1) (S.degen n i x) = T.degen n i (map n x)

namespace PathPreservingSSetMap

variable {S T U : SSetData.{u}}

/-- Identity simplicial map with path-preserving structure. -/
noncomputable def id (S : SSetData) : PathPreservingSSetMap S S where
  map := fun _ x => x
  map_face := by
    intro n i x
    rfl
  map_degen := by
    intro n i x
    rfl

/-- Composition of path-preserving simplicial maps. -/
noncomputable def comp (F : PathPreservingSSetMap S T) (G : PathPreservingSSetMap T U) :
    PathPreservingSSetMap S U where
  map := fun n x => G.map n (F.map n x)
  map_face := by
    intro n i x
    calc
      G.map n (F.map n (S.face n i x))
          = G.map n (T.face n i (F.map (n + 1) x)) := by
              exact congrArg (G.map n) (F.map_face n i x)
      _ = U.face n i (G.map (n + 1) (F.map (n + 1) x)) :=
            G.map_face n i (F.map (n + 1) x)
  map_degen := by
    intro n i x
    calc
      G.map (n + 1) (F.map (n + 1) (S.degen n i x))
          = G.map (n + 1) (T.degen n i (F.map n x)) := by
              exact congrArg (G.map (n + 1)) (F.map_degen n i x)
      _ = U.degen n i (G.map n (F.map n x)) :=
            G.map_degen n i (F.map n x)

/-- Action on computational paths with an explicit trailing identity segment. -/
noncomputable def mapPath (F : PathPreservingSSetMap S T) {n : Nat} {x y : S.obj n}
    (p : Path x y) : Path (F.map n x) (F.map n y) :=
  Path.trans (Path.congrArg (F.map n) p) (Path.refl (F.map n y))

/-- `mapPath` reduces to plain `congrArg` in one rewrite step. -/
noncomputable def mapPath_step (F : PathPreservingSSetMap S T) {n : Nat} {x y : S.obj n}
    (p : Path x y) :
    Path.Step (F.mapPath p) (Path.congrArg (F.map n) p) := by
  simpa [mapPath] using Path.Step.trans_refl_right (Path.congrArg (F.map n) p)

/-- `mapPath` reduction witness lifted to rewrite equivalence. -/
noncomputable def mapPath_rweq (F : PathPreservingSSetMap S T) {n : Nat} {x y : S.obj n}
    (p : Path x y) :
    RwEq (F.mapPath p) (Path.congrArg (F.map n) p) :=
  rweq_of_step (F.mapPath_step p)

/-- Path action respects rewrite equivalence. -/
noncomputable def mapPath_respects_rweq (F : PathPreservingSSetMap S T)
    {n : Nat} {x y : S.obj n} {p q : Path x y} :
    RwEq p q → RwEq (F.mapPath p) (F.mapPath q) := by
  intro h
  have hmap :
      RwEq (Path.congrArg (F.map n) p) (Path.congrArg (F.map n) q) :=
    rweq_congrArg_of_rweq (A := S.obj n) (f := F.map n) h
  exact rweq_trans
    (F.mapPath_rweq p)
    (rweq_trans
      hmap
      (rweq_symm (F.mapPath_rweq q)))

/-- The underlying map of simplicial sets. -/
def toSSetMap (F : PathPreservingSSetMap S T) : SSetMap S T where
  map := F.map
  map_face := F.map_face
  map_degen := F.map_degen

/-- Transport horn data along a path-preserving simplicial map. -/
noncomputable def mapHorn (F : PathPreservingSSetMap S T) {n : Nat}
    {k : Fin (n + 2)} (horn : HornData S n k) : HornData T n k :=
  horn.map F.toSSetMap

/-- Transport a horn filler along a path-preserving simplicial map. -/
noncomputable def mapHornFiller (F : PathPreservingSSetMap S T) {n : Nat}
    {k : Fin (n + 2)} (horn : HornData S n k)
    (filler : HornFiller S n k horn) :
    HornFiller T n k (F.mapHorn horn) where
  simplex := F.map (n + 1) filler.simplex
  face_match := by
    intro i hi
    calc
      T.face n i (F.map (n + 1) filler.simplex)
          = F.map n (S.face n i filler.simplex) := by
              simpa using (F.map_face n i filler.simplex).symm
      _ = F.map n (horn.faces i hi) := by
            exact congrArg (F.map n) (filler.face_match i hi)
      _ = (F.mapHorn horn).faces i hi := rfl

/-- Horn filling on mapped horns induced by a Kan filler on the source. -/
noncomputable def fillMappedHorn (F : PathPreservingSSetMap S T)
    (kan : KanFillerProperty S)
    (n : Nat) (k : Fin (n + 2)) (horn : HornData S n k) :
    HornFiller T n k (F.mapHorn horn) :=
  F.mapHornFiller horn (kan.fill n k horn)

/-- Inner-horn filling on mapped horns induced by source inner-Kan fillers. -/
noncomputable def fillMappedInnerHorn (F : PathPreservingSSetMap S T)
    (kan : InnerKanProperty S)
    (n : Nat) (k : Fin (n + 2)) (hk : InnerHorn n k)
    (horn : HornData S n k) :
    HornFiller T n k (F.mapHorn horn) :=
  F.mapHornFiller horn (kan.fill n k hk horn)

/-- Face equations of transported fillers as computational paths. -/
noncomputable def mappedFacePath (F : PathPreservingSSetMap S T)
    (kan : KanFillerProperty S)
    {n : Nat} {k : Fin (n + 2)} (horn : HornData S n k)
    (i : Fin (n + 2)) (hi : i ≠ k) :
    Path (T.face n i (F.fillMappedHorn kan n k horn).simplex)
         ((F.mapHorn horn).faces i hi) :=
  Path.stepChain ((F.fillMappedHorn kan n k horn).face_match i hi)

/-- A direct `Step` witness for normalization of transported face paths. -/
noncomputable def mappedFacePath_step (F : PathPreservingSSetMap S T)
    (kan : KanFillerProperty S)
    {n : Nat} {k : Fin (n + 2)} (horn : HornData S n k)
    (i : Fin (n + 2)) (hi : i ≠ k) :
    Path.Step
      (Path.trans (F.mappedFacePath kan horn i hi)
        (Path.refl ((F.mapHorn horn).faces i hi)))
      (F.mappedFacePath kan horn i hi) :=
  Path.Step.trans_refl_right (F.mappedFacePath kan horn i hi)

/-- Rewrite-equivalence form of `mappedFacePath_step`. -/
noncomputable def mappedFacePath_rweq (F : PathPreservingSSetMap S T)
    (kan : KanFillerProperty S)
    {n : Nat} {k : Fin (n + 2)} (horn : HornData S n k)
    (i : Fin (n + 2)) (hi : i ≠ k) :
    RwEq
      (Path.trans (F.mappedFacePath kan horn i hi)
        (Path.refl ((F.mapHorn horn).faces i hi)))
      (F.mappedFacePath kan horn i hi) :=
  rweq_of_step (F.mappedFacePath_step kan horn i hi)

end PathPreservingSSetMap

/-- Kan fillers on mapped horns induced by a path-preserving simplicial map. -/
structure ImageKanCondition {S T : SSetData.{u}}
    (F : PathPreservingSSetMap S T) where
  fill :
    ∀ (n : Nat) (k : Fin (n + 2)) (horn : HornData S n k),
      HornFiller T n k (F.mapHorn horn)

/-- Inner-Kan fillers on mapped inner horns induced by a path-preserving map. -/
structure ImageInnerKanCondition {S T : SSetData.{u}}
    (F : PathPreservingSSetMap S T) where
  fill :
    ∀ (n : Nat) (k : Fin (n + 2)),
      InnerHorn n k →
      (horn : HornData S n k) →
      HornFiller T n k (F.mapHorn horn)

namespace ImageKanCondition

variable {S T : SSetData.{u}} (F : PathPreservingSSetMap S T)

/-- Any source Kan structure induces mapped-horn Kan fillers. -/
noncomputable def ofKan (kan : KanFillerProperty S) : ImageKanCondition F where
  fill := fun n k horn => F.fillMappedHorn kan n k horn

/-- Mapped-horn Kan fillers restrict to mapped inner-horn fillers. -/
noncomputable def toInner (K : ImageKanCondition F) : ImageInnerKanCondition F where
  fill := by
    intro n k _ horn
    exact K.fill n k horn

end ImageKanCondition

namespace ImageInnerKanCondition

variable {S T : SSetData.{u}} (F : PathPreservingSSetMap S T)

/-- Any source inner-Kan structure induces mapped inner-horn fillers. -/
noncomputable def ofInnerKan (kan : InnerKanProperty S) : ImageInnerKanCondition F where
  fill := fun n k hk horn => F.fillMappedInnerHorn kan n k hk horn

/-- Full source Kan structure induces mapped inner-Kan fillers. -/
noncomputable def ofKan (kan : KanFillerProperty S) : ImageInnerKanCondition F :=
  (ImageKanCondition.ofKan F kan).toInner

end ImageInnerKanCondition

/-! ## The target need not be a Kan complex -/

open Path.Homotopy.NerveRealization

/-- The 1-simplex is not a Kan complex: its edge from `0` to `1` has no inverse. -/
theorem stdSimplex_one_not_kan : ¬ Nonempty (KanFillerProperty (stdSimplex 1)) := by
  rintro ⟨K⟩
  obtain ⟨g, _⟩ := exists_inverse_of_kan (ordinal 1) K (a := (0 : Fin 2)) (b := (1 : Fin 2))
    (PLift.up (by decide : (0 : Fin 2) ≤ 1))
  have h : (1 : Fin 2) ≤ 0 := PLift.down g
  exact absurd h (by decide)

/-- The constant functor from the group with two elements to the vertex `0` of the 1-simplex. -/
def signToVertex : SmallFunctor signGroupoid.toSmallCatData (ordinal 1) where
  obj := fun _ => (0 : Fin 2)
  map := fun _ => PLift.up (Nat.le_refl (0 : Fin 2).val)
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- There is a map from a Kan complex to a simplicial set that is not a Kan complex.  So the
fillers for the images of horns (`ImageKanCondition.ofKan`) don't extend to all horns of the
target. -/
theorem exists_kan_source_not_kan_target :
    ∃ S T : SSetData.{0}, Nonempty (PathPreservingSSetMap S T) ∧
      Nonempty (KanFillerProperty S) ∧ ¬ Nonempty (KanFillerProperty T) :=
  ⟨nerve signGroupoid.toSmallCatData, stdSimplex 1,
    ⟨{ map := signToVertex.nerveMap.map
       map_face := signToVertex.nerveMap.map_face
       map_degen := signToVertex.nerveMap.map_degen }⟩,
    ⟨groupoidKan signGroupoid⟩, stdSimplex_one_not_kan⟩

end PathCoherence
end Simplicial
end ComputationalPaths
