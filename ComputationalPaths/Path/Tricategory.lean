 /-
 # Coherence two-category layer for computational paths
 
 This module adds two fields to `InterchangeTwoCategory`: 4-cells (`CellPath` between
 3-cells) from the pentagon and the triangle of the 2-category to the same two cells under
 the names of `InterchangeTwoCategory`.  The cells agree by definition, so the structure
 `CoherenceTwoCategory` holds no more than a 2-category.  In a tricategory composition of 1-cells is
 associative only up to equivalence, and no such example occurs here.
 -/
 
 import ComputationalPaths.Path.GrayCategory
 import ComputationalPaths.Path.Rewrite.RwEq
 
 namespace ComputationalPaths
 namespace Path
 
 universe u
 
 /-- An `InterchangeTwoCategory` with 4-cells from its pentagon and its triangle to
 themselves.  This is not the general notion of a tricategory. -/
 structure CoherenceTwoCategory.{u_1, u_2} (Obj : Type u) extends
     InterchangeTwoCategory.{_, u_1, u_2} (Obj := Obj) where
   pentagonator :
     ∀ {a b c d e : Obj}
       (f : Hom a b) (g : Hom b c) (h : Hom c d) (k : Hom d e),
       CellPath
         (TwoCategory.pentagonPath toInterchangeTwoCategory.toTwoCategory f g h k)
         (InterchangeTwoCategory.pentagonPath toInterchangeTwoCategory f g h k)
   triangulator :
     ∀ {a b c : Obj} (f : Hom a b) (g : Hom b c),
       CellPath
         (TwoCategory.trianglePath toInterchangeTwoCategory.toTwoCategory f g)
         (InterchangeTwoCategory.trianglePath toInterchangeTwoCategory f g)
 
namespace CoherenceTwoCategory

variable {Obj : Type u}

/-- Build a single explicit rewrite `Step` in the lifted 4-cell universe. -/
@[simp] noncomputable def coherenceStep {α : Sort u} {x y : α} (h : x = y) :
    ComputationalPaths.Step (PLift α) :=
  ComputationalPaths.Step.mk (PLift.up x) (PLift.up y) (_root_.congrArg PLift.up h)

/-- Build a 4-cell from its generating rewrite. -/
@[simp] noncomputable def coherencePath {α : Sort u} {x y : α} (h : x = y) :
    CellPath x y :=
 Path.stepChain (_root_.congrArg PLift.up h)

/-- One-step coherence paths are singleton step traces. -/
@[simp] theorem coherencePath_steps {α : Sort u} {x y : α} (h : x = y) :
    (coherencePath h).steps = [coherenceStep h] := rfl

/-- Underlying pentagon 3-cells agree definitionally. -/
@[simp] theorem pentagonator_eq
    (G : InterchangeTwoCategory (Obj := Obj))
    {a b c d e : Obj}
    (f : G.Hom a b) (g : G.Hom b c) (h : G.Hom c d) (k : G.Hom d e) :
    TwoCategory.pentagonPath G.toTwoCategory f g h k =
      InterchangeTwoCategory.pentagonPath G f g h k := rfl

/-- Underlying triangle 3-cells agree definitionally. -/
@[simp] theorem triangulator_eq
    (G : InterchangeTwoCategory (Obj := Obj))
    {a b c : Obj} (f : G.Hom a b) (g : G.Hom b c) :
    TwoCategory.trianglePath G.toTwoCategory f g =
      InterchangeTwoCategory.trianglePath G f g := rfl

/-- Canonical pentagonator 4-cell built from one explicit step. -/
@[simp] noncomputable def pentagonatorStepData
    (G : InterchangeTwoCategory (Obj := Obj))
    {a b c d e : Obj}
    (f : G.Hom a b) (g : G.Hom b c) (h : G.Hom c d) (k : G.Hom d e) :
    CellPath
      (TwoCategory.pentagonPath G.toTwoCategory f g h k)
      (InterchangeTwoCategory.pentagonPath G f g h k) :=
  coherencePath (pentagonator_eq G f g h k)

/-- Canonical triangulator 4-cell built from one explicit step. -/
@[simp] noncomputable def triangulatorStepData
    (G : InterchangeTwoCategory (Obj := Obj))
    {a b c : Obj} (f : G.Hom a b) (g : G.Hom b c) :
    CellPath
      (TwoCategory.trianglePath G.toTwoCategory f g)
      (InterchangeTwoCategory.trianglePath G f g) :=
  coherencePath (triangulator_eq G f g)

/-- Canonical pentagonator data is a single-step path. -/
@[simp] theorem pentagonatorStepData_steps
    (G : InterchangeTwoCategory (Obj := Obj))
    {a b c d e : Obj}
    (f : G.Hom a b) (g : G.Hom b c) (h : G.Hom c d) (k : G.Hom d e) :
    (pentagonatorStepData G f g h k).steps =
      [coherenceStep (pentagonator_eq G f g h k)] :=
  coherencePath_steps (pentagonator_eq G f g h k)

/-- Canonical triangulator data is a single-step path. -/
@[simp] theorem triangulatorStepData_steps
    (G : InterchangeTwoCategory (Obj := Obj))
    {a b c : Obj} (f : G.Hom a b) (g : G.Hom b c) :
    (triangulatorStepData G f g).steps =
      [coherenceStep (triangulator_eq G f g)] :=
  coherencePath_steps (triangulator_eq G f g)

/-- Pentagon coherence 4-cell in a `CoherenceTwoCategory`. -/
noncomputable def pentagonatorPath (T : CoherenceTwoCategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e) :
     CellPath
       (TwoCategory.pentagonPath T.toInterchangeTwoCategory.toTwoCategory f g h k)
       (T.toInterchangeTwoCategory.pentagonPath f g h k) :=
   T.pentagonator f g h k
 
 /-- Triangle coherence 4-cell in a `CoherenceTwoCategory`. -/
 noncomputable def triangulatorPath (T : CoherenceTwoCategory (Obj := Obj))
     {a b c : Obj} (f : T.Hom a b) (g : T.Hom b c) :
     CellPath
       (TwoCategory.trianglePath T.toInterchangeTwoCategory.toTwoCategory f g)
       (T.toInterchangeTwoCategory.trianglePath f g) :=
   T.triangulator f g
 
 end CoherenceTwoCategory
 
/-- Computational paths form a `CoherenceTwoCategory` in the sense above. -/
noncomputable def pathCoherenceTwoCategory (A : Type u) : CoherenceTwoCategory (Obj := A) where
  toInterchangeTwoCategory := pathInterchangeTwoCategory A
  pentagonator := by
    intro a b c d e f g h k
    exact CoherenceTwoCategory.pentagonatorStepData (pathInterchangeTwoCategory A) f g h k
  triangulator := by
    intro a b c f g
    exact CoherenceTwoCategory.triangulatorStepData (pathInterchangeTwoCategory A) f g

 /-- Forgetting 4-cell data recovers `pathInterchangeTwoCategory`. -/
@[simp] theorem pathCoherenceTwoCategory_to_interchangeTwoCategory (A : Type u) :
    (pathCoherenceTwoCategory A).toInterchangeTwoCategory = pathInterchangeTwoCategory A := by
  rfl

/-- Path coherence two-category pentagonator is carried by one explicit Step. -/
@[simp] theorem pathCoherenceTwoCategory_pentagonator_steps
    (A : Type u)
    {a b c d e : A}
    (f : (pathCoherenceTwoCategory A).Hom a b) (g : (pathCoherenceTwoCategory A).Hom b c)
    (h : (pathCoherenceTwoCategory A).Hom c d) (k : (pathCoherenceTwoCategory A).Hom d e) :
    (CoherenceTwoCategory.pentagonatorPath (pathCoherenceTwoCategory A) f g h k).steps =
      [CoherenceTwoCategory.coherenceStep
        (CoherenceTwoCategory.pentagonator_eq (pathInterchangeTwoCategory A) f g h k)] := by
  rfl

/-- Path coherence two-category triangulator is carried by one explicit Step. -/
@[simp] theorem pathCoherenceTwoCategory_triangulator_steps
    (A : Type u)
    {a b c : A}
    (f : (pathCoherenceTwoCategory A).Hom a b) (g : (pathCoherenceTwoCategory A).Hom b c) :
    (CoherenceTwoCategory.triangulatorPath (pathCoherenceTwoCategory A) f g).steps =
      [CoherenceTwoCategory.coherenceStep
        (CoherenceTwoCategory.triangulator_eq (pathInterchangeTwoCategory A) f g)] := by
  rfl

/-- Coherence two-categories inherit the interchange equation. -/
@[simp] theorem coherenceTwoCategory_interchange_eq
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c : Obj} {f₀ f₁ f₂ : T.Hom a b} {g₀ g₁ g₂ : T.Hom b c}
    (η₁ : T.TwoCell f₀ f₁) (η₂ : T.TwoCell f₁ f₂)
    (θ₁ : T.TwoCell g₀ g₁) (θ₂ : T.TwoCell g₁ g₂) :
    T.vcomp (T.hcomp η₁ θ₁) (T.hcomp η₂ θ₂) =
      T.hcomp (T.vcomp η₁ η₂) (T.vcomp θ₁ θ₂) :=
  T.interchange η₁ η₂ θ₁ θ₂

/-- Coherence two-categories inherit interchange with units. -/
@[simp] theorem coherenceTwoCategory_interchange_unit
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c : Obj} {f₀ f₁ : T.Hom a b} {g₀ g₁ : T.Hom b c}
    (η : T.TwoCell f₀ f₁) (θ : T.TwoCell g₀ g₁) :
    T.vcomp (T.hcomp η (T.id₂ g₀)) (T.hcomp (T.id₂ f₁) θ) =
      T.hcomp η θ :=
  InterchangeTwoCategory.interchange_unit T.toInterchangeTwoCategory η θ

/-- Coherence two-categories inherit interchange associativity. -/
@[simp] theorem coherenceTwoCategory_interchange_assoc
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c : Obj}
    {f₀ f₁ f₂ f₃ : T.Hom a b} {g₀ g₁ g₂ g₃ : T.Hom b c}
    (η₁ : T.TwoCell f₀ f₁) (η₂ : T.TwoCell f₁ f₂) (η₃ : T.TwoCell f₂ f₃)
    (θ₁ : T.TwoCell g₀ g₁) (θ₂ : T.TwoCell g₁ g₂) (θ₃ : T.TwoCell g₂ g₃) :
    T.vcomp (T.vcomp (T.hcomp η₁ θ₁) (T.hcomp η₂ θ₂)) (T.hcomp η₃ θ₃) =
      T.hcomp (T.vcomp η₁ (T.vcomp η₂ η₃))
        (T.vcomp θ₁ (T.vcomp θ₂ θ₃)) :=
  InterchangeTwoCategory.interchange_assoc T.toInterchangeTwoCategory η₁ η₂ η₃ θ₁ θ₂ θ₃

/-- Coherence two-categories inherit interchange with identity on the left. -/
@[simp] theorem coherenceTwoCategory_interchange_id_left
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c : Obj} {f : T.Hom a b} {g₀ g₁ g₂ : T.Hom b c}
    (θ₁ : T.TwoCell g₀ g₁) (θ₂ : T.TwoCell g₁ g₂) :
    T.vcomp (T.hcomp (T.id₂ f) θ₁) (T.hcomp (T.id₂ f) θ₂) =
      T.hcomp (T.id₂ f) (T.vcomp θ₁ θ₂) :=
  InterchangeTwoCategory.interchange_id_left T.toInterchangeTwoCategory θ₁ θ₂

/-- Coherence two-categories inherit interchange with identity on the right. -/
@[simp] theorem coherenceTwoCategory_interchange_id_right
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c : Obj} {f₀ f₁ f₂ : T.Hom a b} {g : T.Hom b c}
    (η₁ : T.TwoCell f₀ f₁) (η₂ : T.TwoCell f₁ f₂) :
    T.vcomp (T.hcomp η₁ (T.id₂ g)) (T.hcomp η₂ (T.id₂ g)) =
      T.hcomp (T.vcomp η₁ η₂) (T.id₂ g) :=
  InterchangeTwoCategory.interchange_id_right T.toInterchangeTwoCategory η₁ η₂

/-- Coherence two-categories inherit interchange units. -/
@[simp] theorem coherenceTwoCategory_interchange_units
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c : Obj} (f : T.Hom a b) (g : T.Hom b c) :
    T.hcomp (T.id₂ f) (T.id₂ g) =
      T.vcomp (T.hcomp (T.id₂ f) (T.id₂ g))
        (T.hcomp (T.id₂ f) (T.id₂ g)) :=
  (InterchangeTwoCategory.interchange_units T.toInterchangeTwoCategory f g).symm

/-- Whiskering `η` on the right and then `θ` on the left gives the horizontal composite. -/
@[simp] theorem coherenceTwoCategory_vcomp_whiskerRight_whiskerLeft
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c : Obj} {f₀ f₁ : T.Hom a b} {g₀ g₁ : T.Hom b c}
    (η : T.TwoCell f₀ f₁) (θ : T.TwoCell g₀ g₁) :
    T.vcomp (T.whiskerRight g₀ η) (T.whiskerLeft f₁ θ) =
      T.hcomp η θ :=
  InterchangeTwoCategory.vcomp_whiskerRight_whiskerLeft T.toInterchangeTwoCategory η θ

/-- Whiskering `θ` on the left and then `η` on the right gives the horizontal composite. -/
@[simp] theorem coherenceTwoCategory_vcomp_whiskerLeft_whiskerRight
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c : Obj} {f₀ f₁ : T.Hom a b} {g₀ g₁ : T.Hom b c}
    (η : T.TwoCell f₀ f₁) (θ : T.TwoCell g₀ g₁) :
    T.vcomp (T.whiskerLeft f₀ θ) (T.whiskerRight g₁ η) =
      T.hcomp η θ :=
  InterchangeTwoCategory.vcomp_whiskerLeft_whiskerRight T.toInterchangeTwoCategory η θ

/-- Explicit one-step coherence cell witnessing interchange. -/
@[simp] noncomputable def coherenceTwoCategory_interchange_path
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c : Obj} {f₀ f₁ f₂ : T.Hom a b} {g₀ g₁ g₂ : T.Hom b c}
    (η₁ : T.TwoCell f₀ f₁) (η₂ : T.TwoCell f₁ f₂)
    (θ₁ : T.TwoCell g₀ g₁) (θ₂ : T.TwoCell g₁ g₂) :
    CellPath
      (T.vcomp (T.hcomp η₁ θ₁) (T.hcomp η₂ θ₂))
      (T.hcomp (T.vcomp η₁ η₂) (T.vcomp θ₁ θ₂)) :=
  CoherenceTwoCategory.coherencePath (coherenceTwoCategory_interchange_eq T η₁ η₂ θ₁ θ₂)

/-- The explicit interchange coherence is carried by one rewrite step. -/
@[simp] theorem coherenceTwoCategory_interchange_path_steps
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c : Obj} {f₀ f₁ f₂ : T.Hom a b} {g₀ g₁ g₂ : T.Hom b c}
    (η₁ : T.TwoCell f₀ f₁) (η₂ : T.TwoCell f₁ f₂)
    (θ₁ : T.TwoCell g₀ g₁) (θ₂ : T.TwoCell g₁ g₂) :
    (coherenceTwoCategory_interchange_path T η₁ η₂ θ₁ θ₂).steps =
      [CoherenceTwoCategory.coherenceStep (coherenceTwoCategory_interchange_eq T η₁ η₂ θ₁ θ₂)] :=
  CoherenceTwoCategory.coherencePath_steps (coherenceTwoCategory_interchange_eq T η₁ η₂ θ₁ θ₂)

/-- Global coherence triple: pentagonator, triangulator, and interchange. -/
noncomputable def coherenceTwoCategory_coherence_triple
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e)
    {a' b' c' : Obj} (f' : T.Hom a' b') (g' : T.Hom b' c')
    {x y z : Obj} {u₀ u₁ u₂ : T.Hom x y} {v₀ v₁ v₂ : T.Hom y z}
    (η₁ : T.TwoCell u₀ u₁) (η₂ : T.TwoCell u₁ u₂)
    (θ₁ : T.TwoCell v₀ v₁) (θ₂ : T.TwoCell v₁ v₂) :
    CellPath
      (TwoCategory.pentagonPath T.toInterchangeTwoCategory.toTwoCategory f g h k)
      (T.toInterchangeTwoCategory.pentagonPath f g h k)
    × CellPath
      (TwoCategory.trianglePath T.toInterchangeTwoCategory.toTwoCategory f' g')
      (T.toInterchangeTwoCategory.trianglePath f' g')
    × CellPath
      (T.vcomp (T.hcomp η₁ θ₁) (T.hcomp η₂ θ₂))
      (T.hcomp (T.vcomp η₁ η₂) (T.vcomp θ₁ θ₂)) := by
  refine ⟨CoherenceTwoCategory.pentagonatorPath T f g h k, CoherenceTwoCategory.triangulatorPath T f' g', ?_⟩
  exact coherenceTwoCategory_interchange_path T η₁ η₂ θ₁ θ₂

/-- The interchange component in `coherenceTwoCategory_coherence_triple` is one explicit step. -/
@[simp] theorem coherenceTwoCategory_coherence_triple_interchange_steps
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e)
    {a' b' c' : Obj} (f' : T.Hom a' b') (g' : T.Hom b' c')
    {x y z : Obj} {u₀ u₁ u₂ : T.Hom x y} {v₀ v₁ v₂ : T.Hom y z}
    (η₁ : T.TwoCell u₀ u₁) (η₂ : T.TwoCell u₁ u₂)
    (θ₁ : T.TwoCell v₀ v₁) (θ₂ : T.TwoCell v₁ v₂) :
    (coherenceTwoCategory_coherence_triple T f g h k f' g' η₁ η₂ θ₁ θ₂).2.2.steps =
      [CoherenceTwoCategory.coherenceStep (coherenceTwoCategory_interchange_eq T η₁ η₂ θ₁ θ₂)] := by
  rfl

/-- Pentagonator naturality with respect to right unit composition. -/
@[simp] theorem coherenceTwoCategory_pentagon_naturality_eq
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e) :
    CellPath.comp
      (CoherenceTwoCategory.pentagonatorPath T f g h k)
      (CellPath.refl (T.toInterchangeTwoCategory.pentagonPath f g h k)) =
    CoherenceTwoCategory.pentagonatorPath T f g h k := by
  simpa [CellPath.comp, CellPath.refl] using
    (Path.trans_refl_right (CoherenceTwoCategory.pentagonatorPath T f g h k))

 /-- Pentagonator naturality with respect to right unit composition. -/
@[simp] noncomputable def coherenceTwoCategory_pentagon_naturality
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e) :
    CellPath
      (CellPath.comp
        (CoherenceTwoCategory.pentagonatorPath T f g h k)
        (CellPath.refl (T.toInterchangeTwoCategory.pentagonPath f g h k)))
      (CoherenceTwoCategory.pentagonatorPath T f g h k) :=
  CoherenceTwoCategory.coherencePath (coherenceTwoCategory_pentagon_naturality_eq T f g h k)

/-- Pentagonator naturality is carried by one explicit rewrite step. -/
@[simp] theorem coherenceTwoCategory_pentagon_naturality_steps
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e) :
    (coherenceTwoCategory_pentagon_naturality T f g h k).steps =
      [CoherenceTwoCategory.coherenceStep (coherenceTwoCategory_pentagon_naturality_eq T f g h k)] :=
  CoherenceTwoCategory.coherencePath_steps (coherenceTwoCategory_pentagon_naturality_eq T f g h k)

/-- Triangulator naturality with respect to right unit composition. -/
@[simp] theorem coherenceTwoCategory_triangle_naturality_eq
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c : Obj} (f : T.Hom a b) (g : T.Hom b c) :
    CellPath.comp
      (CoherenceTwoCategory.triangulatorPath T f g)
      (CellPath.refl (T.toInterchangeTwoCategory.trianglePath f g)) =
    CoherenceTwoCategory.triangulatorPath T f g := by
  simpa [CellPath.comp, CellPath.refl] using
    (Path.trans_refl_right (CoherenceTwoCategory.triangulatorPath T f g))

 /-- Triangulator naturality with respect to right unit composition. -/
@[simp] noncomputable def coherenceTwoCategory_triangle_naturality
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c : Obj} (f : T.Hom a b) (g : T.Hom b c) :
    CellPath
      (CellPath.comp
        (CoherenceTwoCategory.triangulatorPath T f g)
        (CellPath.refl (T.toInterchangeTwoCategory.trianglePath f g)))
      (CoherenceTwoCategory.triangulatorPath T f g) :=
  CoherenceTwoCategory.coherencePath (coherenceTwoCategory_triangle_naturality_eq T f g)

/-- Triangulator naturality is carried by one explicit rewrite step. -/
@[simp] theorem coherenceTwoCategory_triangle_naturality_steps
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c : Obj} (f : T.Hom a b) (g : T.Hom b c) :
    (coherenceTwoCategory_triangle_naturality T f g).steps =
      [CoherenceTwoCategory.coherenceStep (coherenceTwoCategory_triangle_naturality_eq T f g)] :=
  CoherenceTwoCategory.coherencePath_steps (coherenceTwoCategory_triangle_naturality_eq T f g)

/-- Pentagonator and triangulator compositions are coherent under reassociation. -/
@[simp] theorem coherenceTwoCategory_reassoc_pentagon_eq
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e) :
    CellPath.comp
      (CellPath.comp
        (CoherenceTwoCategory.pentagonatorPath T f g h k)
        (CellPath.refl (T.toInterchangeTwoCategory.pentagonPath f g h k)))
      (CellPath.refl (T.toInterchangeTwoCategory.pentagonPath f g h k)) =
    CellPath.comp
      (CoherenceTwoCategory.pentagonatorPath T f g h k)
      (CellPath.comp
        (CellPath.refl (T.toInterchangeTwoCategory.pentagonPath f g h k))
        (CellPath.refl (T.toInterchangeTwoCategory.pentagonPath f g h k))) := by
  simp [CellPath.comp]

/-- Triangulator reassociation equation used in `coherenceTwoCategory_reassoc`. -/
@[simp] theorem coherenceTwoCategory_reassoc_triangle_eq
    (T : CoherenceTwoCategory (Obj := Obj))
    {a' b' c' : Obj} (f' : T.Hom a' b') (g' : T.Hom b' c') :
    CellPath.comp
      (CellPath.comp
        (CoherenceTwoCategory.triangulatorPath T f' g')
        (CellPath.refl (T.toInterchangeTwoCategory.trianglePath f' g')))
      (CellPath.refl (T.toInterchangeTwoCategory.trianglePath f' g')) =
    CellPath.comp
      (CoherenceTwoCategory.triangulatorPath T f' g')
      (CellPath.comp
        (CellPath.refl (T.toInterchangeTwoCategory.trianglePath f' g'))
        (CellPath.refl (T.toInterchangeTwoCategory.trianglePath f' g'))) := by
  simp [CellPath.comp]

 /-- Pentagonator and triangulator compositions are coherent under reassociation. -/
@[simp] noncomputable def coherenceTwoCategory_reassoc
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e)
    {a' b' c' : Obj} (f' : T.Hom a' b') (g' : T.Hom b' c') :
    (CellPath
      (CellPath.comp
        (CellPath.comp
          (CoherenceTwoCategory.pentagonatorPath T f g h k)
          (CellPath.refl (T.toInterchangeTwoCategory.pentagonPath f g h k)))
        (CellPath.refl (T.toInterchangeTwoCategory.pentagonPath f g h k)))
      (CellPath.comp
        (CoherenceTwoCategory.pentagonatorPath T f g h k)
        (CellPath.comp
          (CellPath.refl (T.toInterchangeTwoCategory.pentagonPath f g h k))
          (CellPath.refl (T.toInterchangeTwoCategory.pentagonPath f g h k)))))
    ×
    (CellPath
      (CellPath.comp
        (CellPath.comp
          (CoherenceTwoCategory.triangulatorPath T f' g')
          (CellPath.refl (T.toInterchangeTwoCategory.trianglePath f' g')))
        (CellPath.refl (T.toInterchangeTwoCategory.trianglePath f' g')))
      (CellPath.comp
        (CoherenceTwoCategory.triangulatorPath T f' g')
        (CellPath.comp
          (CellPath.refl (T.toInterchangeTwoCategory.trianglePath f' g'))
          (CellPath.refl (T.toInterchangeTwoCategory.trianglePath f' g'))))) :=
  ⟨CoherenceTwoCategory.coherencePath (coherenceTwoCategory_reassoc_pentagon_eq T f g h k),
    CoherenceTwoCategory.coherencePath (coherenceTwoCategory_reassoc_triangle_eq T f' g')⟩

/-- Pentagon component of `coherenceTwoCategory_reassoc` is one explicit step. -/
@[simp] theorem coherenceTwoCategory_reassoc_pentagon_steps
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e)
    {a' b' c' : Obj} (f' : T.Hom a' b') (g' : T.Hom b' c') :
    (coherenceTwoCategory_reassoc T f g h k f' g').1.steps =
      [CoherenceTwoCategory.coherenceStep (coherenceTwoCategory_reassoc_pentagon_eq T f g h k)] := by
  rfl

/-- Triangle component of `coherenceTwoCategory_reassoc` is one explicit step. -/
@[simp] theorem coherenceTwoCategory_reassoc_triangle_steps
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e)
    {a' b' c' : Obj} (f' : T.Hom a' b') (g' : T.Hom b' c') :
    (coherenceTwoCategory_reassoc T f g h k f' g').2.steps =
      [CoherenceTwoCategory.coherenceStep (coherenceTwoCategory_reassoc_triangle_eq T f' g')] := by
  rfl

/-- The interchange law read from right to left. -/
@[simp] theorem coherenceTwoCategory_interchange_symmetric
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c : Obj} {f₀ f₁ f₂ : T.Hom a b} {g₀ g₁ g₂ : T.Hom b c}
    (η₁ : T.TwoCell f₀ f₁) (η₂ : T.TwoCell f₁ f₂)
    (θ₁ : T.TwoCell g₀ g₁) (θ₂ : T.TwoCell g₁ g₂) :
    T.hcomp (T.vcomp η₁ η₂) (T.vcomp θ₁ θ₂) =
      T.vcomp (T.hcomp η₁ θ₁) (T.hcomp η₂ θ₂) :=
  InterchangeTwoCategory.hcomp_vcomp T.toInterchangeTwoCategory η₁ η₂ θ₁ θ₂

/-- CoherenceTwoCategory hcomp preserves identity on the left. -/
@[simp] theorem coherenceTwoCategory_hcomp_id_left
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c : Obj} {f g : T.Hom a b} (h : T.Hom b c)
    (η : T.TwoCell f g) :
    T.hcomp η (T.id₂ h) = T.whiskerRight h η :=
  T.toInterchangeTwoCategory.toTwoCategory.hcomp_id_left η

/-- CoherenceTwoCategory hcomp preserves identity on the right. -/
@[simp] theorem coherenceTwoCategory_hcomp_id_right
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c : Obj} (f : T.Hom a b) {g h : T.Hom b c}
    (η : T.TwoCell g h) :
    T.hcomp (T.id₂ f) η = T.whiskerLeft f η :=
  T.toInterchangeTwoCategory.toTwoCategory.hcomp_id_right η

/-- CoherenceTwoCategory vertical composition is associative. -/
@[simp] theorem coherenceTwoCategory_vcomp_assoc
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b : Obj} {f g h i : T.Hom a b}
    (η : T.TwoCell f g) (θ : T.TwoCell g h) (ι : T.TwoCell h i) :
    T.vcomp (T.vcomp η θ) ι = T.vcomp η (T.vcomp θ ι) :=
  T.toInterchangeTwoCategory.toTwoCategory.vcomp_assoc η θ ι

/-- CoherenceTwoCategory vertical composition left unit. -/
@[simp] theorem coherenceTwoCategory_vcomp_left_id
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b : Obj} {f g : T.Hom a b} (η : T.TwoCell f g) :
    T.vcomp (T.id₂ f) η = η :=
  T.toInterchangeTwoCategory.toTwoCategory.vcomp_left_id η

/-- CoherenceTwoCategory vertical composition right unit. -/
@[simp] theorem coherenceTwoCategory_vcomp_right_id
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b : Obj} {f g : T.Hom a b} (η : T.TwoCell f g) :
    T.vcomp η (T.id₂ g) = η :=
  T.toInterchangeTwoCategory.toTwoCategory.vcomp_right_id η

/-- Forgetting 4-cells preserves pentagon and triangle coherence data. -/
@[simp] theorem forgetful_to_interchangeTwoCategory_preserves_coherence
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e)
    {a' b' c' : Obj} (f' : T.Hom a' b') (g' : T.Hom b' c') :
    (T.toInterchangeTwoCategory.pentagonPath f g h k =
      TwoCategory.pentagonPath T.toInterchangeTwoCategory.toTwoCategory f g h k) ∧
    (T.toInterchangeTwoCategory.trianglePath f' g' =
      TwoCategory.trianglePath T.toInterchangeTwoCategory.toTwoCategory f' g') := by
  constructor <;> rfl

/-- Pentagonator with identity 1-cells has trivial right-unit composition equation. -/
@[simp] theorem coherenceTwoCategory_unit_coherence_eq
    (T : CoherenceTwoCategory (Obj := Obj)) (a : Obj) :
    CellPath.comp
      (CoherenceTwoCategory.pentagonatorPath T (T.id₁ a) (T.id₁ a) (T.id₁ a) (T.id₁ a))
      (CellPath.refl
        (T.toInterchangeTwoCategory.pentagonPath
          (T.id₁ a) (T.id₁ a) (T.id₁ a) (T.id₁ a))) =
    CoherenceTwoCategory.pentagonatorPath T (T.id₁ a) (T.id₁ a) (T.id₁ a) (T.id₁ a) := by
  simpa [CellPath.comp, CellPath.refl] using
    (Path.trans_refl_right
      (CoherenceTwoCategory.pentagonatorPath T (T.id₁ a) (T.id₁ a) (T.id₁ a) (T.id₁ a)))

/-- Pentagonator with identity 1-cells has trivial right-unit composition. -/
@[simp] noncomputable def coherenceTwoCategory_unit_coherence
    (T : CoherenceTwoCategory (Obj := Obj)) (a : Obj) :
    CellPath
      (CellPath.comp
        (CoherenceTwoCategory.pentagonatorPath T (T.id₁ a) (T.id₁ a) (T.id₁ a) (T.id₁ a))
        (CellPath.refl
          (T.toInterchangeTwoCategory.pentagonPath
            (T.id₁ a) (T.id₁ a) (T.id₁ a) (T.id₁ a))))
      (CoherenceTwoCategory.pentagonatorPath T (T.id₁ a) (T.id₁ a) (T.id₁ a) (T.id₁ a)) :=
  CoherenceTwoCategory.coherencePath (coherenceTwoCategory_unit_coherence_eq T a)

/-- Unit coherence is carried by one explicit rewrite step. -/
@[simp] theorem coherenceTwoCategory_unit_coherence_steps
    (T : CoherenceTwoCategory (Obj := Obj)) (a : Obj) :
    (coherenceTwoCategory_unit_coherence T a).steps =
      [CoherenceTwoCategory.coherenceStep (coherenceTwoCategory_unit_coherence_eq T a)] :=
  CoherenceTwoCategory.coherencePath_steps (coherenceTwoCategory_unit_coherence_eq T a)

/-- Associativity equation for composing the pentagonator with unit 4-cells. -/
@[simp] theorem coherenceTwoCategory_associator_coherence_eq
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e) :
    CellPath.comp
      (CellPath.comp
        (CellPath.refl
          (TwoCategory.pentagonPath T.toInterchangeTwoCategory.toTwoCategory f g h k))
        (CoherenceTwoCategory.pentagonatorPath T f g h k))
      (CellPath.refl (T.toInterchangeTwoCategory.pentagonPath f g h k)) =
    CellPath.comp
      (CellPath.refl
        (TwoCategory.pentagonPath T.toInterchangeTwoCategory.toTwoCategory f g h k))
      (CellPath.comp
        (CoherenceTwoCategory.pentagonatorPath T f g h k)
        (CellPath.refl (T.toInterchangeTwoCategory.pentagonPath f g h k))) := by
  simp [CellPath.comp]

/-- Associativity coherence for composing the pentagonator with unit 4-cells. -/
@[simp] noncomputable def coherenceTwoCategory_associator_coherence
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e) :
    CellPath
      (CellPath.comp
        (CellPath.comp
          (CellPath.refl
            (TwoCategory.pentagonPath T.toInterchangeTwoCategory.toTwoCategory f g h k))
          (CoherenceTwoCategory.pentagonatorPath T f g h k))
        (CellPath.refl (T.toInterchangeTwoCategory.pentagonPath f g h k)))
      (CellPath.comp
        (CellPath.refl
          (TwoCategory.pentagonPath T.toInterchangeTwoCategory.toTwoCategory f g h k))
        (CellPath.comp
          (CoherenceTwoCategory.pentagonatorPath T f g h k)
          (CellPath.refl (T.toInterchangeTwoCategory.pentagonPath f g h k)))) :=
  CoherenceTwoCategory.coherencePath (coherenceTwoCategory_associator_coherence_eq T f g h k)

/-- The two parenthesizations of the three constituent pentagonator
4-cells are rewrite equivalent. -/
noncomputable def coherenceTwoCategory_associator_rweq
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e) :
    let p := CellPath.refl
      (TwoCategory.pentagonPath T.toInterchangeTwoCategory.toTwoCategory f g h k)
    let q := CoherenceTwoCategory.pentagonatorPath T f g h k
    let r := CellPath.refl
      (T.toInterchangeTwoCategory.pentagonPath f g h k)
    RwEq (Path.trans (Path.trans p q) r)
      (Path.trans p (Path.trans q r)) := by
  exact rweq_tt _ _ _

/-- Associator coherence is carried by one explicit rewrite step. -/
@[simp] theorem coherenceTwoCategory_associator_coherence_steps
    (T : CoherenceTwoCategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e) :
    (coherenceTwoCategory_associator_coherence T f g h k).steps =
      [CoherenceTwoCategory.coherenceStep (coherenceTwoCategory_associator_coherence_eq T f g h k)] :=
  CoherenceTwoCategory.coherencePath_steps (coherenceTwoCategory_associator_coherence_eq T f g h k)

/-! ## Former names -/

@[deprecated CoherenceTwoCategory (since := "2026-12-23"), reducible]
alias Tricategory := CoherenceTwoCategory

@[deprecated CoherenceTwoCategory.coherenceStep (since := "2026-12-23"), reducible]
alias Tricategory.coherenceStep := CoherenceTwoCategory.coherenceStep

@[deprecated CoherenceTwoCategory.coherencePath (since := "2026-12-23"), reducible]
alias Tricategory.coherencePath := CoherenceTwoCategory.coherencePath

@[deprecated CoherenceTwoCategory.coherencePath_steps (since := "2026-12-23")]
alias Tricategory.coherencePath_steps := CoherenceTwoCategory.coherencePath_steps

@[deprecated CoherenceTwoCategory.pentagonator_eq (since := "2026-12-23")]
alias Tricategory.pentagonator_eq := CoherenceTwoCategory.pentagonator_eq

@[deprecated CoherenceTwoCategory.triangulator_eq (since := "2026-12-23")]
alias Tricategory.triangulator_eq := CoherenceTwoCategory.triangulator_eq

@[deprecated CoherenceTwoCategory.pentagonatorStepData (since := "2026-12-23"), reducible]
alias Tricategory.pentagonatorStepData := CoherenceTwoCategory.pentagonatorStepData

@[deprecated CoherenceTwoCategory.triangulatorStepData (since := "2026-12-23"), reducible]
alias Tricategory.triangulatorStepData := CoherenceTwoCategory.triangulatorStepData

@[deprecated CoherenceTwoCategory.pentagonatorStepData_steps (since := "2026-12-23")]
alias Tricategory.pentagonatorStepData_steps := CoherenceTwoCategory.pentagonatorStepData_steps

@[deprecated CoherenceTwoCategory.triangulatorStepData_steps (since := "2026-12-23")]
alias Tricategory.triangulatorStepData_steps := CoherenceTwoCategory.triangulatorStepData_steps

@[deprecated CoherenceTwoCategory.pentagonatorPath (since := "2026-12-23"), reducible]
alias Tricategory.pentagonatorPath := CoherenceTwoCategory.pentagonatorPath

@[deprecated CoherenceTwoCategory.triangulatorPath (since := "2026-12-23"), reducible]
alias Tricategory.triangulatorPath := CoherenceTwoCategory.triangulatorPath

@[deprecated pathCoherenceTwoCategory (since := "2026-12-23"), reducible]
alias pathTricategory := pathCoherenceTwoCategory

@[deprecated pathCoherenceTwoCategory_to_interchangeTwoCategory (since := "2026-12-23")]
alias pathTricategory_to_interchangeTwoCategory := pathCoherenceTwoCategory_to_interchangeTwoCategory

@[deprecated pathCoherenceTwoCategory_pentagonator_steps (since := "2026-12-23")]
alias pathTricategory_pentagonator_steps := pathCoherenceTwoCategory_pentagonator_steps

@[deprecated pathCoherenceTwoCategory_triangulator_steps (since := "2026-12-23")]
alias pathTricategory_triangulator_steps := pathCoherenceTwoCategory_triangulator_steps

@[deprecated pathCoherenceTwoCategory_to_interchangeTwoCategory (since := "2026-12-23")]
alias pathTricategory_to_grayCategory := pathCoherenceTwoCategory_to_interchangeTwoCategory

@[deprecated forgetful_to_interchangeTwoCategory_preserves_coherence (since := "2026-12-23")]
alias forgetful_to_grayCategory_preserves_coherence :=
  forgetful_to_interchangeTwoCategory_preserves_coherence

@[deprecated coherenceTwoCategory_interchange_eq (since := "2026-12-23")]
alias tricategory_interchange_eq := coherenceTwoCategory_interchange_eq

@[deprecated coherenceTwoCategory_interchange_unit (since := "2026-12-23")]
alias tricategory_interchange_unit := coherenceTwoCategory_interchange_unit

@[deprecated coherenceTwoCategory_interchange_assoc (since := "2026-12-23")]
alias tricategory_interchange_assoc := coherenceTwoCategory_interchange_assoc

@[deprecated coherenceTwoCategory_interchange_id_left (since := "2026-12-23")]
alias tricategory_interchange_id_left := coherenceTwoCategory_interchange_id_left

@[deprecated coherenceTwoCategory_interchange_id_right (since := "2026-12-23")]
alias tricategory_interchange_id_right := coherenceTwoCategory_interchange_id_right

@[deprecated coherenceTwoCategory_interchange_units (since := "2026-12-23")]
alias tricategory_interchange_units := coherenceTwoCategory_interchange_units

@[deprecated coherenceTwoCategory_vcomp_whiskerRight_whiskerLeft (since := "2026-12-23")]
alias tricategory_vcomp_whiskerRight_whiskerLeft := coherenceTwoCategory_vcomp_whiskerRight_whiskerLeft

@[deprecated coherenceTwoCategory_vcomp_whiskerLeft_whiskerRight (since := "2026-12-23")]
alias tricategory_vcomp_whiskerLeft_whiskerRight := coherenceTwoCategory_vcomp_whiskerLeft_whiskerRight

@[deprecated coherenceTwoCategory_interchange_path (since := "2026-12-23"), reducible]
alias tricategory_interchange_path := coherenceTwoCategory_interchange_path

@[deprecated coherenceTwoCategory_interchange_path_steps (since := "2026-12-23")]
alias tricategory_interchange_path_steps := coherenceTwoCategory_interchange_path_steps

@[deprecated coherenceTwoCategory_coherence_triple (since := "2026-12-23"), reducible]
alias tricategory_coherence_theorem := coherenceTwoCategory_coherence_triple

@[deprecated coherenceTwoCategory_coherence_triple_interchange_steps (since := "2026-12-23")]
alias tricategory_coherence_theorem_interchange_steps :=
  coherenceTwoCategory_coherence_triple_interchange_steps

@[deprecated coherenceTwoCategory_pentagon_naturality_eq (since := "2026-12-23")]
alias tricategory_pentagon_naturality_eq := coherenceTwoCategory_pentagon_naturality_eq

@[deprecated coherenceTwoCategory_pentagon_naturality (since := "2026-12-23"), reducible]
alias tricategory_pentagon_naturality := coherenceTwoCategory_pentagon_naturality

@[deprecated coherenceTwoCategory_pentagon_naturality_steps (since := "2026-12-23")]
alias tricategory_pentagon_naturality_steps := coherenceTwoCategory_pentagon_naturality_steps

@[deprecated coherenceTwoCategory_triangle_naturality_eq (since := "2026-12-23")]
alias tricategory_triangle_naturality_eq := coherenceTwoCategory_triangle_naturality_eq

@[deprecated coherenceTwoCategory_triangle_naturality (since := "2026-12-23"), reducible]
alias tricategory_triangle_naturality := coherenceTwoCategory_triangle_naturality

@[deprecated coherenceTwoCategory_triangle_naturality_steps (since := "2026-12-23")]
alias tricategory_triangle_naturality_steps := coherenceTwoCategory_triangle_naturality_steps

@[deprecated coherenceTwoCategory_reassoc_pentagon_eq (since := "2026-12-23")]
alias tricategory_coherence_pentagon_eq := coherenceTwoCategory_reassoc_pentagon_eq

@[deprecated coherenceTwoCategory_reassoc_triangle_eq (since := "2026-12-23")]
alias tricategory_coherence_triangle_eq := coherenceTwoCategory_reassoc_triangle_eq

@[deprecated coherenceTwoCategory_reassoc (since := "2026-12-23"), reducible]
alias tricategory_coherence := coherenceTwoCategory_reassoc

@[deprecated coherenceTwoCategory_reassoc_pentagon_steps (since := "2026-12-23")]
alias tricategory_coherence_pentagon_steps := coherenceTwoCategory_reassoc_pentagon_steps

@[deprecated coherenceTwoCategory_reassoc_triangle_steps (since := "2026-12-23")]
alias tricategory_coherence_triangle_steps := coherenceTwoCategory_reassoc_triangle_steps

@[deprecated coherenceTwoCategory_interchange_symmetric (since := "2026-12-23")]
alias tricategory_interchange_symmetric := coherenceTwoCategory_interchange_symmetric

@[deprecated coherenceTwoCategory_hcomp_id_left (since := "2026-12-23")]
alias tricategory_hcomp_id_left := coherenceTwoCategory_hcomp_id_left

@[deprecated coherenceTwoCategory_hcomp_id_right (since := "2026-12-23")]
alias tricategory_hcomp_id_right := coherenceTwoCategory_hcomp_id_right

@[deprecated coherenceTwoCategory_vcomp_assoc (since := "2026-12-23")]
alias tricategory_vcomp_assoc := coherenceTwoCategory_vcomp_assoc

@[deprecated coherenceTwoCategory_vcomp_left_id (since := "2026-12-23")]
alias tricategory_vcomp_left_id := coherenceTwoCategory_vcomp_left_id

@[deprecated coherenceTwoCategory_vcomp_right_id (since := "2026-12-23")]
alias tricategory_vcomp_right_id := coherenceTwoCategory_vcomp_right_id

@[deprecated coherenceTwoCategory_unit_coherence_eq (since := "2026-12-23")]
alias tricategory_unit_coherence_eq := coherenceTwoCategory_unit_coherence_eq

@[deprecated coherenceTwoCategory_unit_coherence (since := "2026-12-23"), reducible]
alias tricategory_unit_coherence := coherenceTwoCategory_unit_coherence

@[deprecated coherenceTwoCategory_unit_coherence_steps (since := "2026-12-23")]
alias tricategory_unit_coherence_steps := coherenceTwoCategory_unit_coherence_steps

@[deprecated coherenceTwoCategory_associator_coherence_eq (since := "2026-12-23")]
alias tricategory_associator_coherence_eq := coherenceTwoCategory_associator_coherence_eq

@[deprecated coherenceTwoCategory_associator_coherence (since := "2026-12-23"), reducible]
alias tricategory_associator_coherence := coherenceTwoCategory_associator_coherence

@[deprecated coherenceTwoCategory_associator_rweq (since := "2026-12-23"), reducible]
alias tricategory_associator_rweq := coherenceTwoCategory_associator_rweq

@[deprecated coherenceTwoCategory_associator_coherence_steps (since := "2026-12-23")]
alias tricategory_associator_coherence_steps := coherenceTwoCategory_associator_coherence_steps

@[deprecated coherenceTwoCategory_interchange_eq (since := "2026-12-23")]
alias tricategory_gray_interchange_eq := coherenceTwoCategory_interchange_eq

@[deprecated coherenceTwoCategory_interchange_unit (since := "2026-12-23")]
alias tricategory_gray_interchange_unit := coherenceTwoCategory_interchange_unit

@[deprecated coherenceTwoCategory_interchange_assoc (since := "2026-12-23")]
alias tricategory_gray_interchange_assoc := coherenceTwoCategory_interchange_assoc

@[deprecated coherenceTwoCategory_interchange_id_left (since := "2026-12-23")]
alias tricategory_gray_interchange_id_left := coherenceTwoCategory_interchange_id_left

@[deprecated coherenceTwoCategory_interchange_id_right (since := "2026-12-23")]
alias tricategory_gray_interchange_id_right := coherenceTwoCategory_interchange_id_right

@[deprecated coherenceTwoCategory_interchange_units (since := "2026-12-23")]
alias tricategory_gray_interchange_units := coherenceTwoCategory_interchange_units

@[deprecated coherenceTwoCategory_vcomp_whiskerRight_whiskerLeft (since := "2026-12-23")]
alias tricategory_gray_tensor_naturality := coherenceTwoCategory_vcomp_whiskerRight_whiskerLeft

@[deprecated coherenceTwoCategory_vcomp_whiskerLeft_whiskerRight (since := "2026-12-23")]
alias tricategory_gray_tensor_naturality' := coherenceTwoCategory_vcomp_whiskerLeft_whiskerRight

@[deprecated coherenceTwoCategory_interchange_path (since := "2026-12-23"), reducible]
alias tricategory_gray_interchange_path := coherenceTwoCategory_interchange_path

@[deprecated coherenceTwoCategory_interchange_path_steps (since := "2026-12-23")]
alias tricategory_gray_interchange_path_steps := coherenceTwoCategory_interchange_path_steps

@[deprecated coherenceTwoCategory_interchange_symmetric (since := "2026-12-23")]
alias tricategory_gray_tensor_functorial := coherenceTwoCategory_interchange_symmetric

end Path
end ComputationalPaths
