 /-
 # Tricategory layer for computational paths
 
 This module adds two fields to `InterchangeTwoCategory`: 4-cells (`CellPath` between
 3-cells) from the pentagon and the triangle of the 2-category to the same two cells under
 the names of `InterchangeTwoCategory`.  The cells agree by definition, so the structure
 `Tricategory` holds no more than a 2-category.  In a tricategory composition of 1-cells is
 associative only up to equivalence, and no such example occurs here.
 -/
 
 import ComputationalPaths.Path.GrayCategory
 import ComputationalPaths.Path.Rewrite.RwEq
 
 namespace ComputationalPaths
 namespace Path
 
 universe u
 
 /-- An `InterchangeTwoCategory` with 4-cells from its pentagon and its triangle to
 themselves.  This is not the general notion of a tricategory. -/
 structure Tricategory.{u_1, u_2} (Obj : Type u) extends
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
 
namespace Tricategory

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

/-- Pentagon coherence 4-cell in a tricategory. -/
noncomputable def pentagonatorPath (T : Tricategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e) :
     CellPath
       (TwoCategory.pentagonPath T.toInterchangeTwoCategory.toTwoCategory f g h k)
       (T.toInterchangeTwoCategory.pentagonPath f g h k) :=
   T.pentagonator f g h k
 
 /-- Triangle coherence 4-cell in a tricategory. -/
 noncomputable def triangulatorPath (T : Tricategory (Obj := Obj))
     {a b c : Obj} (f : T.Hom a b) (g : T.Hom b c) :
     CellPath
       (TwoCategory.trianglePath T.toInterchangeTwoCategory.toTwoCategory f g)
       (T.toInterchangeTwoCategory.trianglePath f g) :=
   T.triangulator f g
 
 end Tricategory
 
/-- Computational paths carry a canonical tricategory structure. -/
noncomputable def pathTricategory (A : Type u) : Tricategory (Obj := A) where
  toInterchangeTwoCategory := pathInterchangeTwoCategory A
  pentagonator := by
    intro a b c d e f g h k
    exact Tricategory.pentagonatorStepData (pathInterchangeTwoCategory A) f g h k
  triangulator := by
    intro a b c f g
    exact Tricategory.triangulatorStepData (pathInterchangeTwoCategory A) f g

 /-- Forgetting 4-cell data recovers `pathInterchangeTwoCategory`. -/
@[simp] theorem pathTricategory_to_interchangeTwoCategory (A : Type u) :
    (pathTricategory A).toInterchangeTwoCategory = pathInterchangeTwoCategory A := by
  rfl

/-- Path tricategory pentagonator is carried by one explicit Step. -/
@[simp] theorem pathTricategory_pentagonator_steps
    (A : Type u)
    {a b c d e : A}
    (f : (pathTricategory A).Hom a b) (g : (pathTricategory A).Hom b c)
    (h : (pathTricategory A).Hom c d) (k : (pathTricategory A).Hom d e) :
    (Tricategory.pentagonatorPath (pathTricategory A) f g h k).steps =
      [Tricategory.coherenceStep
        (Tricategory.pentagonator_eq (pathInterchangeTwoCategory A) f g h k)] := by
  rfl

/-- Path tricategory triangulator is carried by one explicit Step. -/
@[simp] theorem pathTricategory_triangulator_steps
    (A : Type u)
    {a b c : A}
    (f : (pathTricategory A).Hom a b) (g : (pathTricategory A).Hom b c) :
    (Tricategory.triangulatorPath (pathTricategory A) f g).steps =
      [Tricategory.coherenceStep
        (Tricategory.triangulator_eq (pathInterchangeTwoCategory A) f g)] := by
  rfl

/-- Tricategories inherit the interchange equation. -/
@[simp] theorem tricategory_interchange_eq
    (T : Tricategory (Obj := Obj))
    {a b c : Obj} {f₀ f₁ f₂ : T.Hom a b} {g₀ g₁ g₂ : T.Hom b c}
    (η₁ : T.TwoCell f₀ f₁) (η₂ : T.TwoCell f₁ f₂)
    (θ₁ : T.TwoCell g₀ g₁) (θ₂ : T.TwoCell g₁ g₂) :
    T.vcomp (T.hcomp η₁ θ₁) (T.hcomp η₂ θ₂) =
      T.hcomp (T.vcomp η₁ η₂) (T.vcomp θ₁ θ₂) :=
  T.interchange η₁ η₂ θ₁ θ₂

/-- Tricategories inherit interchange with units. -/
@[simp] theorem tricategory_interchange_unit
    (T : Tricategory (Obj := Obj))
    {a b c : Obj} {f₀ f₁ : T.Hom a b} {g₀ g₁ : T.Hom b c}
    (η : T.TwoCell f₀ f₁) (θ : T.TwoCell g₀ g₁) :
    T.vcomp (T.hcomp η (T.id₂ g₀)) (T.hcomp (T.id₂ f₁) θ) =
      T.hcomp η θ :=
  InterchangeTwoCategory.interchange_unit T.toInterchangeTwoCategory η θ

/-- Tricategories inherit interchange associativity. -/
@[simp] theorem tricategory_interchange_assoc
    (T : Tricategory (Obj := Obj))
    {a b c : Obj}
    {f₀ f₁ f₂ f₃ : T.Hom a b} {g₀ g₁ g₂ g₃ : T.Hom b c}
    (η₁ : T.TwoCell f₀ f₁) (η₂ : T.TwoCell f₁ f₂) (η₃ : T.TwoCell f₂ f₃)
    (θ₁ : T.TwoCell g₀ g₁) (θ₂ : T.TwoCell g₁ g₂) (θ₃ : T.TwoCell g₂ g₃) :
    T.vcomp (T.vcomp (T.hcomp η₁ θ₁) (T.hcomp η₂ θ₂)) (T.hcomp η₃ θ₃) =
      T.hcomp (T.vcomp η₁ (T.vcomp η₂ η₃))
        (T.vcomp θ₁ (T.vcomp θ₂ θ₃)) :=
  InterchangeTwoCategory.interchange_assoc T.toInterchangeTwoCategory η₁ η₂ η₃ θ₁ θ₂ θ₃

/-- Tricategories inherit interchange with identity on the left. -/
@[simp] theorem tricategory_interchange_id_left
    (T : Tricategory (Obj := Obj))
    {a b c : Obj} {f : T.Hom a b} {g₀ g₁ g₂ : T.Hom b c}
    (θ₁ : T.TwoCell g₀ g₁) (θ₂ : T.TwoCell g₁ g₂) :
    T.vcomp (T.hcomp (T.id₂ f) θ₁) (T.hcomp (T.id₂ f) θ₂) =
      T.hcomp (T.id₂ f) (T.vcomp θ₁ θ₂) :=
  InterchangeTwoCategory.interchange_id_left T.toInterchangeTwoCategory θ₁ θ₂

/-- Tricategories inherit interchange with identity on the right. -/
@[simp] theorem tricategory_interchange_id_right
    (T : Tricategory (Obj := Obj))
    {a b c : Obj} {f₀ f₁ f₂ : T.Hom a b} {g : T.Hom b c}
    (η₁ : T.TwoCell f₀ f₁) (η₂ : T.TwoCell f₁ f₂) :
    T.vcomp (T.hcomp η₁ (T.id₂ g)) (T.hcomp η₂ (T.id₂ g)) =
      T.hcomp (T.vcomp η₁ η₂) (T.id₂ g) :=
  InterchangeTwoCategory.interchange_id_right T.toInterchangeTwoCategory η₁ η₂

/-- Tricategories inherit interchange units. -/
@[simp] theorem tricategory_interchange_units
    (T : Tricategory (Obj := Obj))
    {a b c : Obj} (f : T.Hom a b) (g : T.Hom b c) :
    T.hcomp (T.id₂ f) (T.id₂ g) =
      T.vcomp (T.hcomp (T.id₂ f) (T.id₂ g))
        (T.hcomp (T.id₂ f) (T.id₂ g)) :=
  (InterchangeTwoCategory.interchange_units T.toInterchangeTwoCategory f g).symm

/-- Whiskering `η` on the right and then `θ` on the left gives the horizontal composite. -/
@[simp] theorem tricategory_vcomp_whiskerRight_whiskerLeft
    (T : Tricategory (Obj := Obj))
    {a b c : Obj} {f₀ f₁ : T.Hom a b} {g₀ g₁ : T.Hom b c}
    (η : T.TwoCell f₀ f₁) (θ : T.TwoCell g₀ g₁) :
    T.vcomp (T.whiskerRight g₀ η) (T.whiskerLeft f₁ θ) =
      T.hcomp η θ :=
  InterchangeTwoCategory.vcomp_whiskerRight_whiskerLeft T.toInterchangeTwoCategory η θ

/-- Whiskering `θ` on the left and then `η` on the right gives the horizontal composite. -/
@[simp] theorem tricategory_vcomp_whiskerLeft_whiskerRight
    (T : Tricategory (Obj := Obj))
    {a b c : Obj} {f₀ f₁ : T.Hom a b} {g₀ g₁ : T.Hom b c}
    (η : T.TwoCell f₀ f₁) (θ : T.TwoCell g₀ g₁) :
    T.vcomp (T.whiskerLeft f₀ θ) (T.whiskerRight g₁ η) =
      T.hcomp η θ :=
  InterchangeTwoCategory.vcomp_whiskerLeft_whiskerRight T.toInterchangeTwoCategory η θ

/-- Explicit one-step coherence cell witnessing interchange. -/
@[simp] noncomputable def tricategory_interchange_path
    (T : Tricategory (Obj := Obj))
    {a b c : Obj} {f₀ f₁ f₂ : T.Hom a b} {g₀ g₁ g₂ : T.Hom b c}
    (η₁ : T.TwoCell f₀ f₁) (η₂ : T.TwoCell f₁ f₂)
    (θ₁ : T.TwoCell g₀ g₁) (θ₂ : T.TwoCell g₁ g₂) :
    CellPath
      (T.vcomp (T.hcomp η₁ θ₁) (T.hcomp η₂ θ₂))
      (T.hcomp (T.vcomp η₁ η₂) (T.vcomp θ₁ θ₂)) :=
  Tricategory.coherencePath (tricategory_interchange_eq T η₁ η₂ θ₁ θ₂)

/-- The explicit interchange coherence is carried by one rewrite step. -/
@[simp] theorem tricategory_interchange_path_steps
    (T : Tricategory (Obj := Obj))
    {a b c : Obj} {f₀ f₁ f₂ : T.Hom a b} {g₀ g₁ g₂ : T.Hom b c}
    (η₁ : T.TwoCell f₀ f₁) (η₂ : T.TwoCell f₁ f₂)
    (θ₁ : T.TwoCell g₀ g₁) (θ₂ : T.TwoCell g₁ g₂) :
    (tricategory_interchange_path T η₁ η₂ θ₁ θ₂).steps =
      [Tricategory.coherenceStep (tricategory_interchange_eq T η₁ η₂ θ₁ θ₂)] :=
  Tricategory.coherencePath_steps (tricategory_interchange_eq T η₁ η₂ θ₁ θ₂)

/-- Global tricategorical coherence: pentagonator, triangulator, and interchange. -/
noncomputable def tricategory_coherence_theorem
    (T : Tricategory (Obj := Obj))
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
  refine ⟨Tricategory.pentagonatorPath T f g h k, Tricategory.triangulatorPath T f' g', ?_⟩
  exact tricategory_interchange_path T η₁ η₂ θ₁ θ₂

/-- The interchange component in `tricategory_coherence_theorem` is one explicit step. -/
@[simp] theorem tricategory_coherence_theorem_interchange_steps
    (T : Tricategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e)
    {a' b' c' : Obj} (f' : T.Hom a' b') (g' : T.Hom b' c')
    {x y z : Obj} {u₀ u₁ u₂ : T.Hom x y} {v₀ v₁ v₂ : T.Hom y z}
    (η₁ : T.TwoCell u₀ u₁) (η₂ : T.TwoCell u₁ u₂)
    (θ₁ : T.TwoCell v₀ v₁) (θ₂ : T.TwoCell v₁ v₂) :
    (tricategory_coherence_theorem T f g h k f' g' η₁ η₂ θ₁ θ₂).2.2.steps =
      [Tricategory.coherenceStep (tricategory_interchange_eq T η₁ η₂ θ₁ θ₂)] := by
  rfl

/-- Pentagonator naturality with respect to right unit composition. -/
@[simp] theorem tricategory_pentagon_naturality_eq
    (T : Tricategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e) :
    CellPath.comp
      (Tricategory.pentagonatorPath T f g h k)
      (CellPath.refl (T.toInterchangeTwoCategory.pentagonPath f g h k)) =
    Tricategory.pentagonatorPath T f g h k := by
  simpa [CellPath.comp, CellPath.refl] using
    (Path.trans_refl_right (Tricategory.pentagonatorPath T f g h k))

 /-- Pentagonator naturality with respect to right unit composition. -/
@[simp] noncomputable def tricategory_pentagon_naturality
    (T : Tricategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e) :
    CellPath
      (CellPath.comp
        (Tricategory.pentagonatorPath T f g h k)
        (CellPath.refl (T.toInterchangeTwoCategory.pentagonPath f g h k)))
      (Tricategory.pentagonatorPath T f g h k) :=
  Tricategory.coherencePath (tricategory_pentagon_naturality_eq T f g h k)

/-- Pentagonator naturality is carried by one explicit rewrite step. -/
@[simp] theorem tricategory_pentagon_naturality_steps
    (T : Tricategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e) :
    (tricategory_pentagon_naturality T f g h k).steps =
      [Tricategory.coherenceStep (tricategory_pentagon_naturality_eq T f g h k)] :=
  Tricategory.coherencePath_steps (tricategory_pentagon_naturality_eq T f g h k)

/-- Triangulator naturality with respect to right unit composition. -/
@[simp] theorem tricategory_triangle_naturality_eq
    (T : Tricategory (Obj := Obj))
    {a b c : Obj} (f : T.Hom a b) (g : T.Hom b c) :
    CellPath.comp
      (Tricategory.triangulatorPath T f g)
      (CellPath.refl (T.toInterchangeTwoCategory.trianglePath f g)) =
    Tricategory.triangulatorPath T f g := by
  simpa [CellPath.comp, CellPath.refl] using
    (Path.trans_refl_right (Tricategory.triangulatorPath T f g))

 /-- Triangulator naturality with respect to right unit composition. -/
@[simp] noncomputable def tricategory_triangle_naturality
    (T : Tricategory (Obj := Obj))
    {a b c : Obj} (f : T.Hom a b) (g : T.Hom b c) :
    CellPath
      (CellPath.comp
        (Tricategory.triangulatorPath T f g)
        (CellPath.refl (T.toInterchangeTwoCategory.trianglePath f g)))
      (Tricategory.triangulatorPath T f g) :=
  Tricategory.coherencePath (tricategory_triangle_naturality_eq T f g)

/-- Triangulator naturality is carried by one explicit rewrite step. -/
@[simp] theorem tricategory_triangle_naturality_steps
    (T : Tricategory (Obj := Obj))
    {a b c : Obj} (f : T.Hom a b) (g : T.Hom b c) :
    (tricategory_triangle_naturality T f g).steps =
      [Tricategory.coherenceStep (tricategory_triangle_naturality_eq T f g)] :=
  Tricategory.coherencePath_steps (tricategory_triangle_naturality_eq T f g)

/-- Pentagonator and triangulator compositions are coherent under reassociation. -/
@[simp] theorem tricategory_coherence_pentagon_eq
    (T : Tricategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e) :
    CellPath.comp
      (CellPath.comp
        (Tricategory.pentagonatorPath T f g h k)
        (CellPath.refl (T.toInterchangeTwoCategory.pentagonPath f g h k)))
      (CellPath.refl (T.toInterchangeTwoCategory.pentagonPath f g h k)) =
    CellPath.comp
      (Tricategory.pentagonatorPath T f g h k)
      (CellPath.comp
        (CellPath.refl (T.toInterchangeTwoCategory.pentagonPath f g h k))
        (CellPath.refl (T.toInterchangeTwoCategory.pentagonPath f g h k))) := by
  simp [CellPath.comp]

/-- Triangulator reassociation equation used in tricategory coherence. -/
@[simp] theorem tricategory_coherence_triangle_eq
    (T : Tricategory (Obj := Obj))
    {a' b' c' : Obj} (f' : T.Hom a' b') (g' : T.Hom b' c') :
    CellPath.comp
      (CellPath.comp
        (Tricategory.triangulatorPath T f' g')
        (CellPath.refl (T.toInterchangeTwoCategory.trianglePath f' g')))
      (CellPath.refl (T.toInterchangeTwoCategory.trianglePath f' g')) =
    CellPath.comp
      (Tricategory.triangulatorPath T f' g')
      (CellPath.comp
        (CellPath.refl (T.toInterchangeTwoCategory.trianglePath f' g'))
        (CellPath.refl (T.toInterchangeTwoCategory.trianglePath f' g'))) := by
  simp [CellPath.comp]

 /-- Pentagonator and triangulator compositions are coherent under reassociation. -/
@[simp] noncomputable def tricategory_coherence
    (T : Tricategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e)
    {a' b' c' : Obj} (f' : T.Hom a' b') (g' : T.Hom b' c') :
    (CellPath
      (CellPath.comp
        (CellPath.comp
          (Tricategory.pentagonatorPath T f g h k)
          (CellPath.refl (T.toInterchangeTwoCategory.pentagonPath f g h k)))
        (CellPath.refl (T.toInterchangeTwoCategory.pentagonPath f g h k)))
      (CellPath.comp
        (Tricategory.pentagonatorPath T f g h k)
        (CellPath.comp
          (CellPath.refl (T.toInterchangeTwoCategory.pentagonPath f g h k))
          (CellPath.refl (T.toInterchangeTwoCategory.pentagonPath f g h k)))))
    ×
    (CellPath
      (CellPath.comp
        (CellPath.comp
          (Tricategory.triangulatorPath T f' g')
          (CellPath.refl (T.toInterchangeTwoCategory.trianglePath f' g')))
        (CellPath.refl (T.toInterchangeTwoCategory.trianglePath f' g')))
      (CellPath.comp
        (Tricategory.triangulatorPath T f' g')
        (CellPath.comp
          (CellPath.refl (T.toInterchangeTwoCategory.trianglePath f' g'))
          (CellPath.refl (T.toInterchangeTwoCategory.trianglePath f' g'))))) :=
  ⟨Tricategory.coherencePath (tricategory_coherence_pentagon_eq T f g h k),
    Tricategory.coherencePath (tricategory_coherence_triangle_eq T f' g')⟩

/-- Pentagon component of `tricategory_coherence` is one explicit step. -/
@[simp] theorem tricategory_coherence_pentagon_steps
    (T : Tricategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e)
    {a' b' c' : Obj} (f' : T.Hom a' b') (g' : T.Hom b' c') :
    (tricategory_coherence T f g h k f' g').1.steps =
      [Tricategory.coherenceStep (tricategory_coherence_pentagon_eq T f g h k)] := by
  rfl

/-- Triangle component of `tricategory_coherence` is one explicit step. -/
@[simp] theorem tricategory_coherence_triangle_steps
    (T : Tricategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e)
    {a' b' c' : Obj} (f' : T.Hom a' b') (g' : T.Hom b' c') :
    (tricategory_coherence T f g h k f' g').2.steps =
      [Tricategory.coherenceStep (tricategory_coherence_triangle_eq T f' g')] := by
  rfl

/-- The interchange law read from right to left. -/
@[simp] theorem tricategory_interchange_symmetric
    (T : Tricategory (Obj := Obj))
    {a b c : Obj} {f₀ f₁ f₂ : T.Hom a b} {g₀ g₁ g₂ : T.Hom b c}
    (η₁ : T.TwoCell f₀ f₁) (η₂ : T.TwoCell f₁ f₂)
    (θ₁ : T.TwoCell g₀ g₁) (θ₂ : T.TwoCell g₁ g₂) :
    T.hcomp (T.vcomp η₁ η₂) (T.vcomp θ₁ θ₂) =
      T.vcomp (T.hcomp η₁ θ₁) (T.hcomp η₂ θ₂) :=
  InterchangeTwoCategory.hcomp_vcomp T.toInterchangeTwoCategory η₁ η₂ θ₁ θ₂

/-- Tricategory hcomp preserves identity on the left. -/
@[simp] theorem tricategory_hcomp_id_left
    (T : Tricategory (Obj := Obj))
    {a b c : Obj} {f g : T.Hom a b} (h : T.Hom b c)
    (η : T.TwoCell f g) :
    T.hcomp η (T.id₂ h) = T.whiskerRight h η :=
  T.toInterchangeTwoCategory.toTwoCategory.hcomp_id_left η

/-- Tricategory hcomp preserves identity on the right. -/
@[simp] theorem tricategory_hcomp_id_right
    (T : Tricategory (Obj := Obj))
    {a b c : Obj} (f : T.Hom a b) {g h : T.Hom b c}
    (η : T.TwoCell g h) :
    T.hcomp (T.id₂ f) η = T.whiskerLeft f η :=
  T.toInterchangeTwoCategory.toTwoCategory.hcomp_id_right η

/-- Tricategory vertical composition is associative. -/
@[simp] theorem tricategory_vcomp_assoc
    (T : Tricategory (Obj := Obj))
    {a b : Obj} {f g h i : T.Hom a b}
    (η : T.TwoCell f g) (θ : T.TwoCell g h) (ι : T.TwoCell h i) :
    T.vcomp (T.vcomp η θ) ι = T.vcomp η (T.vcomp θ ι) :=
  T.toInterchangeTwoCategory.toTwoCategory.vcomp_assoc η θ ι

/-- Tricategory vertical composition left unit. -/
@[simp] theorem tricategory_vcomp_left_id
    (T : Tricategory (Obj := Obj))
    {a b : Obj} {f g : T.Hom a b} (η : T.TwoCell f g) :
    T.vcomp (T.id₂ f) η = η :=
  T.toInterchangeTwoCategory.toTwoCategory.vcomp_left_id η

/-- Tricategory vertical composition right unit. -/
@[simp] theorem tricategory_vcomp_right_id
    (T : Tricategory (Obj := Obj))
    {a b : Obj} {f g : T.Hom a b} (η : T.TwoCell f g) :
    T.vcomp η (T.id₂ g) = η :=
  T.toInterchangeTwoCategory.toTwoCategory.vcomp_right_id η

/-- Forgetting tricategorical 4-cells preserves pentagon and triangle coherence data. -/
@[simp] theorem forgetful_to_interchangeTwoCategory_preserves_coherence
    (T : Tricategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e)
    {a' b' c' : Obj} (f' : T.Hom a' b') (g' : T.Hom b' c') :
    (T.toInterchangeTwoCategory.pentagonPath f g h k =
      TwoCategory.pentagonPath T.toInterchangeTwoCategory.toTwoCategory f g h k) ∧
    (T.toInterchangeTwoCategory.trianglePath f' g' =
      TwoCategory.trianglePath T.toInterchangeTwoCategory.toTwoCategory f' g') := by
  constructor <;> rfl

/-- Pentagonator with identity 1-cells has trivial right-unit composition equation. -/
@[simp] theorem tricategory_unit_coherence_eq
    (T : Tricategory (Obj := Obj)) (a : Obj) :
    CellPath.comp
      (Tricategory.pentagonatorPath T (T.id₁ a) (T.id₁ a) (T.id₁ a) (T.id₁ a))
      (CellPath.refl
        (T.toInterchangeTwoCategory.pentagonPath
          (T.id₁ a) (T.id₁ a) (T.id₁ a) (T.id₁ a))) =
    Tricategory.pentagonatorPath T (T.id₁ a) (T.id₁ a) (T.id₁ a) (T.id₁ a) := by
  simpa [CellPath.comp, CellPath.refl] using
    (Path.trans_refl_right
      (Tricategory.pentagonatorPath T (T.id₁ a) (T.id₁ a) (T.id₁ a) (T.id₁ a)))

/-- Pentagonator with identity 1-cells has trivial right-unit composition. -/
@[simp] noncomputable def tricategory_unit_coherence
    (T : Tricategory (Obj := Obj)) (a : Obj) :
    CellPath
      (CellPath.comp
        (Tricategory.pentagonatorPath T (T.id₁ a) (T.id₁ a) (T.id₁ a) (T.id₁ a))
        (CellPath.refl
          (T.toInterchangeTwoCategory.pentagonPath
            (T.id₁ a) (T.id₁ a) (T.id₁ a) (T.id₁ a))))
      (Tricategory.pentagonatorPath T (T.id₁ a) (T.id₁ a) (T.id₁ a) (T.id₁ a)) :=
  Tricategory.coherencePath (tricategory_unit_coherence_eq T a)

/-- Unit coherence is carried by one explicit rewrite step. -/
@[simp] theorem tricategory_unit_coherence_steps
    (T : Tricategory (Obj := Obj)) (a : Obj) :
    (tricategory_unit_coherence T a).steps =
      [Tricategory.coherenceStep (tricategory_unit_coherence_eq T a)] :=
  Tricategory.coherencePath_steps (tricategory_unit_coherence_eq T a)

/-- Associativity equation for composing the pentagonator with unit 4-cells. -/
@[simp] theorem tricategory_associator_coherence_eq
    (T : Tricategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e) :
    CellPath.comp
      (CellPath.comp
        (CellPath.refl
          (TwoCategory.pentagonPath T.toInterchangeTwoCategory.toTwoCategory f g h k))
        (Tricategory.pentagonatorPath T f g h k))
      (CellPath.refl (T.toInterchangeTwoCategory.pentagonPath f g h k)) =
    CellPath.comp
      (CellPath.refl
        (TwoCategory.pentagonPath T.toInterchangeTwoCategory.toTwoCategory f g h k))
      (CellPath.comp
        (Tricategory.pentagonatorPath T f g h k)
        (CellPath.refl (T.toInterchangeTwoCategory.pentagonPath f g h k))) := by
  simp [CellPath.comp]

/-- Associativity coherence for composing the pentagonator with unit 4-cells. -/
@[simp] noncomputable def tricategory_associator_coherence
    (T : Tricategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e) :
    CellPath
      (CellPath.comp
        (CellPath.comp
          (CellPath.refl
            (TwoCategory.pentagonPath T.toInterchangeTwoCategory.toTwoCategory f g h k))
          (Tricategory.pentagonatorPath T f g h k))
        (CellPath.refl (T.toInterchangeTwoCategory.pentagonPath f g h k)))
      (CellPath.comp
        (CellPath.refl
          (TwoCategory.pentagonPath T.toInterchangeTwoCategory.toTwoCategory f g h k))
        (CellPath.comp
          (Tricategory.pentagonatorPath T f g h k)
          (CellPath.refl (T.toInterchangeTwoCategory.pentagonPath f g h k)))) :=
  Tricategory.coherencePath (tricategory_associator_coherence_eq T f g h k)

/-- The two parenthesizations of the three constituent pentagonator
4-cells are rewrite equivalent. -/
noncomputable def tricategory_associator_rweq
    (T : Tricategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e) :
    let p := CellPath.refl
      (TwoCategory.pentagonPath T.toInterchangeTwoCategory.toTwoCategory f g h k)
    let q := Tricategory.pentagonatorPath T f g h k
    let r := CellPath.refl
      (T.toInterchangeTwoCategory.pentagonPath f g h k)
    RwEq (Path.trans (Path.trans p q) r)
      (Path.trans p (Path.trans q r)) := by
  exact rweq_tt _ _ _

/-- Associator coherence is carried by one explicit rewrite step. -/
@[simp] theorem tricategory_associator_coherence_steps
    (T : Tricategory (Obj := Obj))
    {a b c d e : Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) (k : T.Hom d e) :
    (tricategory_associator_coherence T f g h k).steps =
      [Tricategory.coherenceStep (tricategory_associator_coherence_eq T f g h k)] :=
  Tricategory.coherencePath_steps (tricategory_associator_coherence_eq T f g h k)

/-! ## Former names -/

@[deprecated pathTricategory_to_interchangeTwoCategory (since := "2026-12-23")]
alias pathTricategory_to_grayCategory := pathTricategory_to_interchangeTwoCategory

@[deprecated forgetful_to_interchangeTwoCategory_preserves_coherence (since := "2026-12-23")]
alias forgetful_to_grayCategory_preserves_coherence :=
  forgetful_to_interchangeTwoCategory_preserves_coherence

@[deprecated tricategory_interchange_eq (since := "2026-12-23")]
alias tricategory_gray_interchange_eq := tricategory_interchange_eq

@[deprecated tricategory_interchange_unit (since := "2026-12-23")]
alias tricategory_gray_interchange_unit := tricategory_interchange_unit

@[deprecated tricategory_interchange_assoc (since := "2026-12-23")]
alias tricategory_gray_interchange_assoc := tricategory_interchange_assoc

@[deprecated tricategory_interchange_id_left (since := "2026-12-23")]
alias tricategory_gray_interchange_id_left := tricategory_interchange_id_left

@[deprecated tricategory_interchange_id_right (since := "2026-12-23")]
alias tricategory_gray_interchange_id_right := tricategory_interchange_id_right

@[deprecated tricategory_interchange_units (since := "2026-12-23")]
alias tricategory_gray_interchange_units := tricategory_interchange_units

@[deprecated tricategory_vcomp_whiskerRight_whiskerLeft (since := "2026-12-23")]
alias tricategory_gray_tensor_naturality := tricategory_vcomp_whiskerRight_whiskerLeft

@[deprecated tricategory_vcomp_whiskerLeft_whiskerRight (since := "2026-12-23")]
alias tricategory_gray_tensor_naturality' := tricategory_vcomp_whiskerLeft_whiskerRight

@[deprecated tricategory_interchange_path (since := "2026-12-23"), reducible]
alias tricategory_gray_interchange_path := tricategory_interchange_path

@[deprecated tricategory_interchange_path_steps (since := "2026-12-23")]
alias tricategory_gray_interchange_path_steps := tricategory_interchange_path_steps

@[deprecated tricategory_interchange_symmetric (since := "2026-12-23")]
alias tricategory_gray_tensor_functorial := tricategory_interchange_symmetric

end Path
end ComputationalPaths
