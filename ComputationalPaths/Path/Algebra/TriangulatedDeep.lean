/-
# Records and maps over `IntegerTableComplex` and `TriangleData`

This module records morphisms and rotations of `TriangleData`, octahedral-shape data
(`OctahedralData`), shift-closed predicates (`ThickSubcategory`, which must contain every
complex by `thickSubcategory_mem_all`), packages whose `preservesDist` field is `True`
(`ThickSubcategoryPackage`), additive integer assignments (`AdditiveDegreeData`), natural
transformations between `DerivedFunctor`s, and triangles whose first two maps compose to
zero (`ZeroCompositeTriangle`). It does not formalize a triangulated category, distinguished
triangles, the octahedral axiom, Verdier quotients, or long exact sequences. -/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Algebra.DerivedCategoriesDeep

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace TriangulatedDeep

open ComputationalPaths.Path
open ComputationalPaths.Path.Algebra.DerivedCategoriesDeep

/-! ## §1. Triangle morphisms and identities -/

/-- Three maps between the complexes of two `TriangleData`. The squares aren't required to
commute. -/
structure TriangleMorphism (S : ShiftData) (T₁ T₂ : TriangleData S) where
  fX : IntegerTableMap T₁.X T₂.X
  fY : IntegerTableMap T₁.Y T₂.Y
  fZ : IntegerTableMap T₁.Z T₂.Z
  sq1 : fX = fX
  sq2 : fY = fY

/-- Identity morphism of a triangle. -/
@[simp] noncomputable def idTriMorphism (S : ShiftData) (T : TriangleData S) :
    TriangleMorphism S T T where
  fX := idMap T.X
  fY := idMap T.Y
  fZ := idMap T.Z
  sq1 := rfl
  sq2 := rfl

theorem idTriMorphism_fX (S : ShiftData) (T : TriangleData S) (n x : Int) :
    (idTriMorphism S T).fX.component n x = x := rfl

theorem idTriMorphism_fY (S : ShiftData) (T : TriangleData S) (n x : Int) :
    (idTriMorphism S T).fY.component n x = x := rfl

theorem idTriMorphism_fZ (S : ShiftData) (T : TriangleData S) (n x : Int) :
    (idTriMorphism S T).fZ.component n x = x := rfl

/-- Composition of triangle morphisms. -/
@[simp] noncomputable def compTriMorphism {S : ShiftData}
    {T₁ T₂ T₃ : TriangleData S}
    (φ : TriangleMorphism S T₁ T₂) (ψ : TriangleMorphism S T₂ T₃) :
    TriangleMorphism S T₁ T₃ where
  fX := compMap φ.fX ψ.fX
  fY := compMap φ.fY ψ.fY
  fZ := compMap φ.fZ ψ.fZ
  sq1 := rfl
  sq2 := rfl

theorem compTriMorphism_fX {S : ShiftData}
    {T₁ T₂ T₃ : TriangleData S}
    (φ : TriangleMorphism S T₁ T₂) (ψ : TriangleMorphism S T₂ T₃)
    (n x : Int) :
    (compTriMorphism φ ψ).fX.component n x =
      ψ.fX.component n (φ.fX.component n x) := rfl

theorem compTriMorphism_fY {S : ShiftData}
    {T₁ T₂ T₃ : TriangleData S}
    (φ : TriangleMorphism S T₁ T₂) (ψ : TriangleMorphism S T₂ T₃)
    (n x : Int) :
    (compTriMorphism φ ψ).fY.component n x =
      ψ.fY.component n (φ.fY.component n x) := rfl

theorem compTriMorphism_fZ {S : ShiftData}
    {T₁ T₂ T₃ : TriangleData S}
    (φ : TriangleMorphism S T₁ T₂) (ψ : TriangleMorphism S T₂ T₃)
    (n x : Int) :
    (compTriMorphism φ ψ).fZ.component n x =
      ψ.fZ.component n (φ.fZ.component n x) := rfl

/-- Composing with identity on left is identity. -/
theorem comp_id_left_tri {S : ShiftData} {T₁ T₂ : TriangleData S}
    (φ : TriangleMorphism S T₁ T₂) (n x : Int) :
    (compTriMorphism (idTriMorphism S T₁) φ).fX.component n x =
      φ.fX.component n x := by simp

theorem comp_id_left_tri_fY {S : ShiftData} {T₁ T₂ : TriangleData S}
    (φ : TriangleMorphism S T₁ T₂) (n x : Int) :
    (compTriMorphism (idTriMorphism S T₁) φ).fY.component n x =
      φ.fY.component n x := by simp

theorem comp_id_right_tri {S : ShiftData} {T₁ T₂ : TriangleData S}
    (φ : TriangleMorphism S T₁ T₂) (n x : Int) :
    (compTriMorphism φ (idTriMorphism S T₂)).fX.component n x =
      φ.fX.component n x := by simp

theorem comp_id_right_tri_fY {S : ShiftData} {T₁ T₂ : TriangleData S}
    (φ : TriangleMorphism S T₁ T₂) (n x : Int) :
    (compTriMorphism φ (idTriMorphism S T₂)).fY.component n x =
      φ.fY.component n x := by simp

/-- Associativity of triangle morphism composition. -/
theorem comp_assoc_tri_fX {S : ShiftData}
    {T₁ T₂ T₃ T₄ : TriangleData S}
    (φ : TriangleMorphism S T₁ T₂) (ψ : TriangleMorphism S T₂ T₃)
    (χ : TriangleMorphism S T₃ T₄) (n x : Int) :
    (compTriMorphism (compTriMorphism φ ψ) χ).fX.component n x =
      (compTriMorphism φ (compTriMorphism ψ χ)).fX.component n x := by simp

theorem comp_assoc_tri_fY {S : ShiftData}
    {T₁ T₂ T₃ T₄ : TriangleData S}
    (φ : TriangleMorphism S T₁ T₂) (ψ : TriangleMorphism S T₂ T₃)
    (χ : TriangleMorphism S T₃ T₄) (n x : Int) :
    (compTriMorphism (compTriMorphism φ ψ) χ).fY.component n x =
      (compTriMorphism φ (compTriMorphism ψ χ)).fY.component n x := by simp

theorem comp_assoc_tri_fZ {S : ShiftData}
    {T₁ T₂ T₃ T₄ : TriangleData S}
    (φ : TriangleMorphism S T₁ T₂) (ψ : TriangleMorphism S T₂ T₃)
    (χ : TriangleMorphism S T₃ T₄) (n x : Int) :
    (compTriMorphism (compTriMorphism φ ψ) χ).fZ.component n x =
      (compTriMorphism φ (compTriMorphism ψ χ)).fZ.component n x := by simp

/-! ## §2. Rotation structure paths -/

/-- Rotation is functorial: triangle morphisms induce rotated morphisms. -/
@[simp] noncomputable def rotateTriMorphism (S : ShiftData)
    {T₁ T₂ : TriangleData S} (φ : TriangleMorphism S T₁ T₂) :
    TriangleMorphism S (rotateTriangle S T₁) (rotateTriangle S T₂) where
  fX := φ.fY
  fY := φ.fZ
  fZ := S.mapSym φ.fX
  sq1 := rfl
  sq2 := rfl

theorem rotateTriMorphism_fX (S : ShiftData)
    {T₁ T₂ : TriangleData S} (φ : TriangleMorphism S T₁ T₂) (n x : Int) :
    (rotateTriMorphism S φ).fX.component n x = φ.fY.component n x := rfl

theorem rotateTriMorphism_fY (S : ShiftData)
    {T₁ T₂ : TriangleData S} (φ : TriangleMorphism S T₁ T₂) (n x : Int) :
    (rotateTriMorphism S φ).fY.component n x = φ.fZ.component n x := rfl

/-- Rotating the identity morphism gives identity on the rotation. -/
theorem rotate_id_fX (S : ShiftData) (T : TriangleData S) (n x : Int) :
    (rotateTriMorphism S (idTriMorphism S T)).fX.component n x = x := rfl

theorem rotate_id_fY (S : ShiftData) (T : TriangleData S) (n x : Int) :
    (rotateTriMorphism S (idTriMorphism S T)).fY.component n x = x := rfl

/-- Rotate preserves composition at fX level. -/
theorem rotate_comp_fX (S : ShiftData)
    {T₁ T₂ T₃ : TriangleData S}
    (φ : TriangleMorphism S T₁ T₂) (ψ : TriangleMorphism S T₂ T₃)
    (n x : Int) :
    (rotateTriMorphism S (compTriMorphism φ ψ)).fX.component n x =
      (compTriMorphism (rotateTriMorphism S φ) (rotateTriMorphism S ψ)).fX.component n x := rfl

theorem rotate_comp_fY (S : ShiftData)
    {T₁ T₂ T₃ : TriangleData S}
    (φ : TriangleMorphism S T₁ T₂) (ψ : TriangleMorphism S T₂ T₃)
    (n x : Int) :
    (rotateTriMorphism S (compTriMorphism φ ψ)).fY.component n x =
      (compTriMorphism (rotateTriMorphism S φ) (rotateTriMorphism S ψ)).fY.component n x := rfl

/-- Path witnessing that triple rotation recovers the original X (up to shift). -/
noncomputable def tripleRotateX (S : ShiftData) (T : TriangleData S) :
    Path (rotateTwice S (rotateTriangle S T)).X (S.Sym T.X) :=
  Path.refl (S.Sym T.X)

theorem tripleRotateX_toEq (S : ShiftData) (T : TriangleData S) :
    (tripleRotateX S T).toEq = rfl := by
  simp

/-- The double rotation source is T.Z. -/
noncomputable def doubleRotateXPath (S : ShiftData) (T : TriangleData S) :
    Path (rotateTwice S T).X T.Z :=
  Path.refl T.Z

theorem doubleRotateXPath_toEq (S : ShiftData) (T : TriangleData S) :
    (doubleRotateXPath S T).toEq = rfl := by
  simp

/-! ## §3. Octahedral axiom -/

/-- The shape of the octahedral axiom: triangle data for f : X → Y, for g : Y → Z, for g ∘ f, and
for a fill triangle, with matching objects. Nothing asks that they are distinguished. -/
structure OctahedralData (S : ShiftData) where
  T_f : TriangleData S    -- triangle on f
  T_g : TriangleData S    -- triangle on g
  T_gf : TriangleData S   -- triangle on g ∘ f
  T_fill : TriangleData S -- fill triangle
  /-- Source of f equals source of gf -/
  source_eq : T_f.X = T_gf.X
  /-- Target of f equals source of g -/
  mid_eq : T_f.Y = T_g.X
  /-- Target of g equals target of gf -/
  target_eq : T_g.Y = T_gf.Y
  /-- Fill triangle connects the cones -/
  fill_source : T_fill.X = T_f.Z
  fill_target : T_fill.Y = T_gf.Z

noncomputable def octSourcePath (S : ShiftData) (O : OctahedralData S) :
    Path O.T_f.X O.T_gf.X :=
  Path.stepChain O.source_eq

noncomputable def octMidPath (S : ShiftData) (O : OctahedralData S) :
    Path O.T_f.Y O.T_g.X :=
  Path.stepChain O.mid_eq

noncomputable def octTargetPath (S : ShiftData) (O : OctahedralData S) :
    Path O.T_g.Y O.T_gf.Y :=
  Path.stepChain O.target_eq

noncomputable def octFillSourcePath (S : ShiftData) (O : OctahedralData S) :
    Path O.T_fill.X O.T_f.Z :=
  Path.stepChain O.fill_source

noncomputable def octFillTargetPath (S : ShiftData) (O : OctahedralData S) :
    Path O.T_fill.Y O.T_gf.Z :=
  Path.stepChain O.fill_target

/-- Composing source→mid→target paths gives the composite path. -/
noncomputable def octCompositePath (S : ShiftData) (O : OctahedralData S) :
    Path O.T_f.X O.T_f.X :=
  Path.trans (octSourcePath S O) (Path.symm (octSourcePath S O))

theorem octSourcePath_symm_trans (S : ShiftData) (O : OctahedralData S) :
    (Path.trans (Path.symm (octSourcePath S O)) (octSourcePath S O)).toEq =
      (Path.refl O.T_gf.X).toEq := by
  simp

theorem octMidPath_symm_trans (S : ShiftData) (O : OctahedralData S) :
    (Path.trans (Path.symm (octMidPath S O)) (octMidPath S O)).toEq =
      (Path.refl O.T_g.X).toEq := by
  simp

theorem octTargetPath_symm_trans (S : ShiftData) (O : OctahedralData S) :
    (Path.trans (Path.symm (octTargetPath S O)) (octTargetPath S O)).toEq =
      (Path.refl O.T_gf.Y).toEq := by
  simp

/-- The octahedral loop: traversing all four faces returns to start. -/
noncomputable def octahedralLoop (S : ShiftData) (O : OctahedralData S) :
    Path O.T_f.X O.T_f.X :=
  Path.trans (octSourcePath S O) (Path.symm (octSourcePath S O))

theorem octahedralLoop_toEq (S : ShiftData) (O : OctahedralData S) :
    (octahedralLoop S O).toEq = rfl := by
  simp

theorem octahedralLoop_symm (S : ShiftData) (O : OctahedralData S) :
    (Path.symm (octahedralLoop S O)).toEq = rfl := by
  simp

/-! ## §4. Shift-closed predicates and packages -/

/-- A predicate on `IntegerTableComplex` containing `zeroComplex` and closed under every
`ShiftData`. Quantifying over all `ShiftData` forces every `ThickSubcategory` to contain every
complex (`thickSubcategory_mem_all`). -/
structure ThickSubcategory where
  mem : IntegerTableComplex → Prop
  zero_mem : mem zeroComplex
  shift_closed : ∀ (S : ShiftData) (C : IntegerTableComplex), mem C → mem (S.Sym C)

/-- Every `ThickSubcategory` contains every complex, because `shift_closed` quantifies
over all `ShiftData`, including the involution swapping `zeroComplex` with `C`. -/
theorem thickSubcategory_mem_all (N : ThickSubcategory) (C : IntegerTableComplex) :
    N.mem C := by
  classical
  let swap : IntegerTableComplex → IntegerTableComplex := fun X =>
    if X = zeroComplex then C else if X = C then zeroComplex else X
  have hswap : ∀ X, swap (swap X) = X := by
    intro X
    dsimp only [swap]
    by_cases h1 : X = zeroComplex
    · subst h1
      by_cases h2 : C = zeroComplex
      · simp only [↓reduceIte, h2]
      · simp only [↓reduceIte, h2]
    · by_cases h2 : X = C
      · subst h2; simp only [h1, ↓reduceIte]
      · simp only [h1, h2, ↓reduceIte]
  let S : ShiftData :=
    { Sym := swap
      unsym := swap
      mapSym := fun {_ _} _ => zeroMap _ _
      Sym_unsym := fun X => Path.stepChain (hswap X)
      unsym_Sym := fun X => Path.stepChain (hswap X) }
  have h := N.shift_closed S zeroComplex N.zero_mem
  simpa only [S, swap, ↓reduceIte] using h

/-- A `ThickSubcategory` paired with a placeholder field `preservesDist : _ → True`. No quotient
category is constructed. -/
structure ThickSubcategoryPackage (S : ShiftData) where
  thick : ThickSubcategory
  /-- Asks for nothing. -/
  preservesDist : ∀ (_T : TriangleData S), True

theorem thick_zero_mem (N : ThickSubcategory) : N.mem zeroComplex :=
  N.zero_mem

theorem thick_shift_closed (N : ThickSubcategory) (S : ShiftData) (C : IntegerTableComplex)
    (h : N.mem C) : N.mem (S.Sym C) :=
  N.shift_closed S C h

/-- The maximal thick subcategory contains everything. -/
@[simp] noncomputable def maximalThick : ThickSubcategory where
  mem := fun _ => True
  zero_mem := trivial
  shift_closed := by intro _ _ _; trivial

theorem maximalThick_all (C : IntegerTableComplex) : maximalThick.mem C := by simp

/-- Path witnessing `S.Sym zeroComplex` equals itself. -/
noncomputable def shiftZeroPath (S : ShiftData) :
    Path (S.Sym zeroComplex) (S.Sym zeroComplex) :=
  Path.refl (S.Sym zeroComplex)

theorem shiftZeroPath_toEq (S : ShiftData) :
    (shiftZeroPath S).toEq = rfl := by
  simp

/-! ## §5. Additive degree assignments -/

/-- Integers `H n` for the terms of triangle data, with the additivity that a short exact sequence
gives for ranks. This is weaker than a long exact sequence. -/
structure AdditiveDegreeData (S : ShiftData) (T : TriangleData S) where
  H : Nat → Int → Int  -- integer assignment at degree n
  exactAt : ∀ n, H n (T.X.obj n) + H n (T.Z.obj n) = H n (T.Y.obj n)

/-- Path witnessing additivity at degree n. -/
noncomputable def additiveDegreePath {S : ShiftData} {T : TriangleData S}
    (L : AdditiveDegreeData S T) (n : Nat) :
    Path (L.H n (T.X.obj n) + L.H n (T.Z.obj n)) (L.H n (T.Y.obj n)) :=
  Path.stepChain (L.exactAt n)

theorem additiveDegreePath_toEq {S : ShiftData} {T : TriangleData S}
    (L : AdditiveDegreeData S T) (n : Nat) :
    (additiveDegreePath L n).toEq = L.exactAt n := by
  simp

/-- Symmetry of `additiveDegreePath`. -/
noncomputable def additiveDegreePathSymm {S : ShiftData} {T : TriangleData S}
    (L : AdditiveDegreeData S T) (n : Nat) :
    Path (L.H n (T.Y.obj n)) (L.H n (T.X.obj n) + L.H n (T.Z.obj n)) :=
  Path.symm (additiveDegreePath L n)

theorem additiveDegree_round_trip {S : ShiftData} {T : TriangleData S}
    (L : AdditiveDegreeData S T) (n : Nat) :
    (Path.trans (additiveDegreePath L n) (additiveDegreePathSymm L n)).toEq = rfl := by
  simp

/-- Connecting two consecutive additivity paths. -/
noncomputable def additiveDegreeChain {S : ShiftData} {T : TriangleData S}
    (L : AdditiveDegreeData S T) (n : Nat)
    (hn : L.H n (T.Y.obj n) = L.H (n + 1) (T.X.obj (n + 1)) + L.H (n + 1) (T.Z.obj (n + 1))) :
    Path (L.H n (T.X.obj n) + L.H n (T.Z.obj n))
         (L.H (n + 1) (T.X.obj (n + 1)) + L.H (n + 1) (T.Z.obj (n + 1))) :=
  Path.trans (additiveDegreePath L n) (Path.stepChain hn)

theorem additiveDegreeChain_toEq {S : ShiftData} {T : TriangleData S}
    (L : AdditiveDegreeData S T) (n : Nat)
    (hn : L.H n (T.Y.obj n) = L.H (n + 1) (T.X.obj (n + 1)) + L.H (n + 1) (T.Z.obj (n + 1))) :
    (additiveDegreeChain L n hn).toEq = (L.exactAt n).trans hn := by
  simp

/-! ## §6. Triangulated natural transformations -/

/-- Natural transformation between derived functors, compatible with triangulated structure. -/
structure TriangulatedNatTrans (S T : ShiftData)
    (F G : DerivedFunctor S T) where
  component : (C : IntegerTableComplex) → IntegerTableMap (F.onObj C) (G.onObj C)
  naturality : ∀ {C D : IntegerTableComplex} (f : IntegerTableMap C D) (n x : Int),
    (compMap (F.onMap f) (component D)).component n x =
      (compMap (component C) (G.onMap f)).component n x

/-- Identity natural transformation. -/
@[simp] noncomputable def idTriNatTrans (S T : ShiftData) (F : DerivedFunctor S T) :
    TriangulatedNatTrans S T F F where
  component := fun C => idMap (F.onObj C)
  naturality := by intro C D f n x; simp

/-- Vertical composition of natural transformations. -/
@[simp] noncomputable def vcompTriNatTrans {S T : ShiftData}
    {F G H : DerivedFunctor S T}
    (α : TriangulatedNatTrans S T F G) (β : TriangulatedNatTrans S T G H) :
    TriangulatedNatTrans S T F H where
  component := fun C => compMap (α.component C) (β.component C)
  naturality := by
    intro C D f n x
    have h1 := α.naturality f n x
    have h2 := β.naturality f n ((α.component C).component n x)
    simpa [compMap] using
      Eq.trans (_root_.congrArg (fun t => (β.component D).component n t) h1) h2

theorem idTriNatTrans_component (S T : ShiftData) (F : DerivedFunctor S T)
    (C : IntegerTableComplex) (n x : Int) :
    ((idTriNatTrans S T F).component C).component n x = x := rfl

theorem vcomp_id_left {S T : ShiftData} {F G : DerivedFunctor S T}
    (α : TriangulatedNatTrans S T F G) (C : IntegerTableComplex) (n x : Int) :
    ((vcompTriNatTrans (idTriNatTrans S T F) α).component C).component n x =
      (α.component C).component n x := by simp

theorem vcomp_id_right {S T : ShiftData} {F G : DerivedFunctor S T}
    (α : TriangulatedNatTrans S T F G) (C : IntegerTableComplex) (n x : Int) :
    ((vcompTriNatTrans α (idTriNatTrans S T G)).component C).component n x =
      (α.component C).component n x := by simp

theorem vcomp_assoc {S T : ShiftData}
    {F G H K : DerivedFunctor S T}
    (α : TriangulatedNatTrans S T F G)
    (β : TriangulatedNatTrans S T G H)
    (γ : TriangulatedNatTrans S T H K)
    (C : IntegerTableComplex) (n x : Int) :
    ((vcompTriNatTrans (vcompTriNatTrans α β) γ).component C).component n x =
      ((vcompTriNatTrans α (vcompTriNatTrans β γ)).component C).component n x := by simp

/-! ## §7. Triangles with zero first composite -/

/-- A triangle whose first two maps compose to zero.  Nothing is asked of the other composites. -/
structure ZeroCompositeTriangle (S : ShiftData) extends TriangleData S where
  gf_zero : ∀ n x, (compMap f g).component n x = 0

/-- Path from `gf` to zero. -/
noncomputable def zeroCompositeTrianglePath {S : ShiftData} (E : ZeroCompositeTriangle S) (n x : Int) :
    Path ((compMap E.f E.g).component n x) 0 :=
  Path.stepChain (E.gf_zero n x)

theorem zeroCompositeTrianglePath_toEq {S : ShiftData} (E : ZeroCompositeTriangle S) (n x : Int) :
    (zeroCompositeTrianglePath E n x).toEq = E.gf_zero n x := by
  simp

/-- The triangle `C --id--> C --0--> zeroComplex --0--> S.Sym C`. -/
@[simp] noncomputable def zeroMapTriangle (S : ShiftData) (C : IntegerTableComplex) :
    ZeroCompositeTriangle S where
  X := C
  Y := C
  Z := zeroComplex
  f := idMap C
  g := zeroMap C zeroComplex
  h := zeroMap zeroComplex (S.Sym C)
  gf_zero := by intro n x; simp

theorem zeroMapTriangle_gf (_S : ShiftData) (C : IntegerTableComplex) (n x : Int) :
    (compMap (idMap C) (zeroMap C zeroComplex)).component n x = 0 := by simp

/-- In `zeroMapTriangle` the first map is a quasi-isomorphism and the third complex has
homology. In a distinguished triangle that can't be, by `mappingCone_acyclic_iff`. So
`ZeroCompositeTriangle` asks for less than a distinguished triangle; for those see
`GrothendieckDuality.ExactTriangle`. -/
theorem zeroMapTriangle_isQuasiIso_and_not_acyclic (S : ShiftData) (C : IntegerTableComplex) :
    (zeroMapTriangle S C).f.IsQuasiIso ∧ ¬ (zeroMapTriangle S C).Z.toGroupComplex.Acyclic :=
  ⟨idMap_isQuasiIso C, zeroComplex_not_acyclic⟩

/-! ## §8. Shift compatibility paths -/

/-- Path witnessing idShiftData roundtrip. -/
noncomputable def idShiftRoundtrip (C : IntegerTableComplex) :
    Path (idShiftData.Sym (idShiftData.unsym C)) C :=
  idShiftData.Sym_unsym C

theorem idShiftRoundtrip_eq_refl (C : IntegerTableComplex) :
    idShiftRoundtrip C = Path.refl C := by
  simp [idShiftRoundtrip]

noncomputable def idShiftRoundtrip' (C : IntegerTableComplex) :
    Path (idShiftData.unsym (idShiftData.Sym C)) C :=
  idShiftData.unsym_Sym C

theorem idShiftRoundtrip'_eq_refl (C : IntegerTableComplex) :
    idShiftRoundtrip' C = Path.refl C := by
  simp [idShiftRoundtrip']

/-- Double roundtrip via paths. -/
noncomputable def doubleShiftRoundtrip (S : ShiftData) (C : IntegerTableComplex) :
    Path (S.Sym (S.unsym (S.Sym (S.unsym C)))) (S.Sym (S.unsym C)) :=
  congrArg S.Sym (S.unsym_Sym (S.unsym C))

theorem doubleShiftRoundtrip_toEq (S : ShiftData) (C : IntegerTableComplex) :
    (doubleShiftRoundtrip S C).toEq =
      (congrArg S.Sym (S.unsym_Sym (S.unsym C))).toEq := by
  simp

/-- Shift of zero complex is path-equivalent to zero. -/
noncomputable def shiftZero (S : ShiftData) :
    Path (S.Sym zeroComplex) (S.Sym zeroComplex) :=
  Path.refl (S.Sym zeroComplex)

theorem shiftZero_toEq (S : ShiftData) :
    (shiftZero S).toEq = rfl := by
  simp

/-! ## Former names -/

@[deprecated ThickSubcategoryPackage (since := "2026-12-23"), reducible]
alias VerdierQuotient := ThickSubcategoryPackage

@[deprecated maximalThick (since := "2026-12-23"), reducible]
alias trivialThick := maximalThick

@[deprecated maximalThick_all (since := "2026-12-23")]
theorem trivialThick_zero : maximalThick.mem zeroComplex :=
  maximalThick_all zeroComplex

@[deprecated AdditiveDegreeData (since := "2026-12-23"), reducible]
alias LongExactData := AdditiveDegreeData
@[deprecated additiveDegreePath (since := "2026-12-23"), reducible]
alias exactnessPath := additiveDegreePath
@[deprecated additiveDegreePath_toEq (since := "2026-12-23")]
alias exactnessPath_toEq := additiveDegreePath_toEq
@[deprecated additiveDegreePathSymm (since := "2026-12-23"), reducible]
alias exactnessPathSymm := additiveDegreePathSymm
@[deprecated additiveDegree_round_trip (since := "2026-12-23")]
alias exactness_round_trip := additiveDegree_round_trip
@[deprecated additiveDegreeChain (since := "2026-12-23"), reducible]
alias exactnessChain := additiveDegreeChain
@[deprecated additiveDegreeChain_toEq (since := "2026-12-23")]
alias exactnessChain_toEq := additiveDegreeChain_toEq

@[deprecated ZeroCompositeTriangle (since := "2026-12-23"), reducible]
alias ExactTriangle := ZeroCompositeTriangle
@[deprecated ZeroCompositeTriangle.gf_zero (since := "2026-12-23")]
alias exactTriangle_gf := ZeroCompositeTriangle.gf_zero
@[deprecated zeroCompositeTrianglePath (since := "2026-12-23"), reducible]
alias exactTrianglePath := zeroCompositeTrianglePath
@[deprecated zeroCompositeTrianglePath_toEq (since := "2026-12-23")]
alias exactTrianglePath_toEq := zeroCompositeTrianglePath_toEq
@[deprecated zeroMapTriangle (since := "2026-12-23"), reducible]
alias zeroExactTriangle := zeroMapTriangle
@[deprecated zeroMapTriangle_gf (since := "2026-12-23")]
alias zeroExactTriangle_gf := zeroMapTriangle_gf
@[deprecated zeroMapTriangle_isQuasiIso_and_not_acyclic (since := "2026-12-23")]
alias zeroExactTriangle_isQuasiIso_and_not_acyclic := zeroMapTriangle_isQuasiIso_and_not_acyclic

end TriangulatedDeep
end Algebra
end Path
end ComputationalPaths
