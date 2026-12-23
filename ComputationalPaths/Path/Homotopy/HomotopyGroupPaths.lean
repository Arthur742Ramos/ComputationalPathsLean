/-
# Homotopy Groups via Computational Paths

This module develops homotopy group theory using the computational paths framework:
loop spaces, the group structure on π_1, induced maps, lifts of paths, exactness for
maps of pointed types, and the map from π_1 to its abelianization.

Since `RwEq` relates any two parallel paths, `π₁(A, a)` has one element for every type `A`,
and so has `H₁ A a`.  The constructions below use only the group laws and `inducedπ₁_mul`,
not this fact.

## Key Results

- Loop space algebra: composition, inverses, identity
- Group structure on π_1 via RwEq quotient
- Induced homomorphisms on loop spaces
- `H₁`, the abelianization of π_1, with its product; `hurewicz_mul`, `H₁mul_comm`,
  `hurewicz_natural`
- `PathLift`: lifts of a path through a map, traces included
- `ExactAt`: image equal to kernel

## References

- HoTT Book, Chapter 8
- May, "A Concise Course in Algebraic Topology", Chapters 1-4
-/

import ComputationalPaths.Path.Homotopy.HigherHomotopy
import ComputationalPaths.Path.Homotopy.FundamentalGroup
import ComputationalPaths.Path.Homotopy.Fibration
import ComputationalPaths.Path.Homotopy.SuspensionLoop

namespace ComputationalPaths.Path
namespace HomotopyGroupPaths

open HigherHomotopy Fibration SuspensionLoop

universe u v

variable {A : Type u} {B : Type u}

/-! ## Loop Space Algebra -/

/-- Loop composition in the loop space. -/
noncomputable def loopComp {a : A} (l₁ l₂ : LoopSpace A a) : LoopSpace A a :=
  Path.trans l₁ l₂

/-- Loop inverse in the loop space. -/
noncomputable def loopInv {a : A} (l : LoopSpace A a) : LoopSpace A a :=
  Path.symm l

/-- Loop identity is refl. -/
noncomputable def loopId (a : A) : LoopSpace A a :=
  Path.refl a

/-- Loop composition is associative. -/
theorem loopComp_assoc {a : A} (l₁ l₂ l₃ : LoopSpace A a) :
    loopComp (loopComp l₁ l₂) l₃ = loopComp l₁ (loopComp l₂ l₃) := by
  simp [loopComp]

/-- Left identity for loop composition. -/
theorem loopComp_id_left {a : A} (l : LoopSpace A a) :
    loopComp (loopId a) l = l := by
  simp [loopComp, loopId]

/-- Right identity for loop composition. -/
theorem loopComp_id_right {a : A} (l : LoopSpace A a) :
    loopComp l (loopId a) = l := by
  simp [loopComp, loopId]

/-- Double inverse is identity. -/
theorem loopInv_inv {a : A} (l : LoopSpace A a) :
    loopInv (loopInv l) = l := by
  exact Path.symm_symm l

/-- Inverse of composition reverses order. -/
theorem loopInv_comp {a : A} (l₁ l₂ : LoopSpace A a) :
    loopInv (loopComp l₁ l₂) = loopComp (loopInv l₂) (loopInv l₁) := by
  simp [loopInv, loopComp]

/-- Right inverse law via RwEq. -/
noncomputable def loopComp_inv_right_rweq {a : A} (l : LoopSpace A a) :
    RwEq (loopComp l (loopInv l)) (loopId a) :=
  rweq_cmpA_inv_right l

/-- Left inverse law via RwEq. -/
noncomputable def loopComp_inv_left_rweq {a : A} (l : LoopSpace A a) :
    RwEq (loopComp (loopInv l) l) (loopId a) :=
  rweq_cmpA_inv_left l

/-! ## π_1 Group Structure -/

/-- The quotient map from loops to π_1. -/
noncomputable def toπ₁ {a : A} (l : LoopSpace A a) : π₁(A, a) :=
  PiOne.ofLoop l

/-- π_1 multiplication via Quot.lift. -/
noncomputable def π₁mul {a : A} (x y : π₁(A, a)) : π₁(A, a) :=
  PiOne.mul x y

/-- π_1 inverse via Quot.lift. -/
noncomputable def π₁inv {a : A} (x : π₁(A, a)) : π₁(A, a) :=
  PiOne.inv x

/-- The identity element of π_1. -/
noncomputable def π₁id (a : A) : π₁(A, a) :=
  PiOne.id

/-- Left identity for π_1 multiplication. -/
theorem π₁mul_id_left {a : A} (x : π₁(A, a)) :
    π₁mul (π₁id a) x = x := by
  simp [π₁mul, π₁id]

/-- Right identity for π_1 multiplication. -/
theorem π₁mul_id_right {a : A} (x : π₁(A, a)) :
    π₁mul x (π₁id a) = x := by
  simp [π₁mul, π₁id]

/-- The quotient map preserves composition. -/
theorem toπ₁_comp {a : A} (l₁ l₂ : LoopSpace A a) :
    π₁mul (toπ₁ l₁) (toπ₁ l₂) = toπ₁ (loopComp l₁ l₂) := by
  simp [π₁mul, toπ₁, loopComp]

/-- The quotient map preserves inverses. -/
theorem toπ₁_inv {a : A} (l : LoopSpace A a) :
    π₁inv (toπ₁ l) = toπ₁ (loopInv l) := by
  simp [π₁inv, toπ₁, loopInv]

/-- π₁ multiplication is associative. -/
theorem π₁mul_assoc {a : A} (x y z : π₁(A, a)) :
    π₁mul (π₁mul x y) z = π₁mul x (π₁mul y z) := by
  simp [π₁mul]

/-! ## Induced Homomorphisms -/

/-- A map f : A → B induces a map on loop spaces. -/
noncomputable def loopMap (f : A → B) {a : A} (l : LoopSpace A a) : LoopSpace B (f a) :=
  Path.congrArg f l

/-- Loop map preserves refl. -/
theorem loopMap_refl (f : A → B) (a : A) :
    loopMap f (loopId a) = loopId (f a) := by
  simp [loopMap, loopId]

/-- Loop map preserves composition. -/
theorem loopMap_comp (f : A → B) {a : A} (l₁ l₂ : LoopSpace A a) :
    loopMap f (loopComp l₁ l₂) = loopComp (loopMap f l₁) (loopMap f l₂) := by
  simp [loopMap, loopComp]

/-- Loop map preserves inverses. -/
theorem loopMap_inv (f : A → B) {a : A} (l : LoopSpace A a) :
    loopMap f (loopInv l) = loopInv (loopMap f l) := by
  simp [loopMap, loopInv]

/-- Loop map respects function composition. -/
theorem loopMap_comp_fun {C : Type u} (f : B → C) (g : A → B) {a : A}
    (l : LoopSpace A a) :
    loopMap (f ∘ g) l = loopMap f (loopMap g l) := by
  simp [loopMap]

/-! ## Fiber Sequence and Connecting Map -/

/-- A lift of the path `γ` through `p`, starting at `e`: an end point, a path to it, and the
condition that this path projects to `γ` step by step. -/
structure PathLift {E B : Type u} (p : E → B) (e : E) {b₁ b₂ : B}
    (γ : Path b₁ b₂) (h : p e = b₁) where
  /-- The lifted endpoint. -/
  endpoint : E
  /-- The lifted path. -/
  path : Path e endpoint
  /-- The lifted endpoint lies over the end of `γ`. -/
  proj_eq : p endpoint = b₂
  /-- The lifted path projects to `γ`: the images of its steps are the steps of `γ`. -/
  proj_steps : (Path.congrArg p path).steps = γ.steps

/-- Trivial path lift along refl. -/
noncomputable def trivialPathLift {E B : Type u} (p : E → B) (e : E) :
    PathLift p e (Path.refl (p e)) rfl where
  endpoint := e
  path := Path.refl e
  proj_eq := rfl
  proj_steps := rfl

/-- The image of a path in the total space has that path as a lift. -/
noncomputable def pathLiftOfPath {E B : Type u} (p : E → B) {e e' : E} (q : Path e e') :
    PathLift p e (Path.congrArg p q) rfl where
  endpoint := e'
  path := q
  proj_eq := rfl
  proj_steps := rfl

/-- Not every path has a lift with its trace: the constant map to `true` has no lift of the
loop at `true` whose trace is one step at `false`. -/
theorem pathLift_isEmpty :
    PathLift (fun _ : Unit => true) () (Path.mk [Step.mk false false rfl] rfl) rfl → False := by
  intro l
  have h := _root_.congrArg (List.map Step.src) l.proj_steps
  cases hs : l.path.steps with
  | nil => simp [hs] at h
  | cons s t => simp [hs] at h

/-- The end of a lift of a loop at `b` lies over `b`. -/
noncomputable def pathLift_fiber {E B : Type u} (p : E → B) (e : E) {b : B}
    (γ : Path b b) (h : p e = b)
    (lift : PathLift p e γ h) :
    Path (p lift.endpoint) b :=
  Path.stepChain lift.proj_eq

/-! ## Transport of Loops -/

/-- Transport of loops along a path (conjugation). -/
noncomputable def transportLoop {a b : A} (p : Path a b) (l : LoopSpace A a) : LoopSpace A b :=
  Path.trans (Path.symm p) (Path.trans l p)

/-- Transport along refl preserves the loop. -/
theorem transportLoop_refl_path {a : A} (l : LoopSpace A a) :
    transportLoop (Path.refl a) l = l := by
  simp [transportLoop]

/-- Transport of refl loop gives the inverse-then-forward path. -/
theorem transportLoop_refl_loop {a b : A} (p : Path a b) :
    transportLoop p (loopId a) = Path.trans (Path.symm p) p := by
  simp [transportLoop, loopId]

/-- Loop map is compatible with transport (conjugation). -/
theorem loopMap_transport (f : A → B) {a₁ a₂ : A} (p : Path a₁ a₂)
    (l : LoopSpace A a₁) :
    loopMap f (transportLoop p l) =
      transportLoop (Path.congrArg f p) (loopMap f l) := by
  simp [transportLoop, loopMap]

/-! ## Exactness -/

/-- Exactness at `Y`: the image of `f` is the kernel of `g`, the set of points that `g`
sends to `z₀`. -/
structure ExactAt {X Y Z : Type u} (f : X → Y) (g : Y → Z) (z₀ : Z) : Prop where
  /-- Image is contained in kernel. -/
  im_sub_ker : ∀ x : X, g (f x) = z₀
  /-- Kernel is contained in image. -/
  ker_sub_im : ∀ y : Y, g y = z₀ → ∃ x : X, f x = y

/-- The identity followed by a constant map is exact. -/
theorem exactAtId (a : A) : ExactAt (fun x : A => x) (fun _ : A => a) a where
  im_sub_ker := fun _ => rfl
  ker_sub_im := fun y _ => ⟨y, rfl⟩

/-- A null composite is not enough: a constant map followed by itself is exact only if the
type has one element. -/
theorem exactAt_const_iff (a : A) :
    ExactAt (fun _ : A => a) (fun _ : A => a) a ↔ ∀ y : A, a = y := by
  constructor
  · intro ex y
    obtain ⟨_, h⟩ := ex.ker_sub_im y rfl
    exact h
  · intro h
    exact ⟨fun _ => rfl, fun y _ => ⟨a, h y⟩⟩

/-- The composite of adjacent maps in an exact sequence is null. -/
theorem exact_composite_null {X Y Z : Type u} {f : X → Y} {g : Y → Z} {z₀ : Z}
    (ex : ExactAt f g z₀) (x : X) : g (f x) = z₀ :=
  ex.im_sub_ker x

/-! ## Suspension and Loop Map -/

/-- The suspension map on loops: a loop `l` in A gives the 2-cell `merid l` in ΣA, a loop
    at the meridian of `a` in the type of paths from the north to the south pole. -/
noncomputable def suspensionLoopMap {a : A}
    (l : LoopSpace A a) :
    Path (Suspension.merid (X := A) a) (Suspension.merid (X := A) a) :=
  Path.congrArg (fun x => Suspension.merid (X := A) x) l

/-- The suspension of refl is the identity 2-cell. -/
theorem suspensionLoopMap_refl {a : A} :
    @suspensionLoopMap A a (loopId a) =
      Path.refl (Suspension.merid (X := A) a) := by
  rfl

/-- The suspension map preserves composition of loops. -/
theorem suspensionLoopMap_comp {a : A} (l₁ l₂ : LoopSpace A a) :
    suspensionLoopMap (loopComp l₁ l₂) =
      Path.trans (suspensionLoopMap l₁) (suspensionLoopMap l₂) := by
  simp [suspensionLoopMap, loopComp]

/-- The suspension map depends on the loop: a one-step loop doesn't go to the identity
2-cell. -/
theorem suspensionLoopMap_ofEq_ne {a : A} :
    suspensionLoopMap (Path.ofEq (rfl : a = a)) ≠
      Path.refl (Suspension.merid (X := A) a) := by
  intro h
  have hs := _root_.congrArg Path.steps h
  simp [suspensionLoopMap] at hs

/-! ## Path Space Fibration -/

/-- Path space fibration: projects to the endpoint. -/
noncomputable def pathSpaceProj (a : A) : (Σ b : A, Path a b) → A :=
  fun ⟨b, _⟩ => b

/-- The fiber of the path space projection over a, written out.  For its identification with
the loops at a, see `pathSpaceFiberEquiv`. -/
theorem pathSpaceProj_fiber (a : A) :
    Fiber (pathSpaceProj a) a = { x : (Σ b : A, Path a b) // pathSpaceProj a x = a } := by
  rfl

/-- The fiber of the path space projection over a is equivalent to the type of loops at a,
traces included. -/
noncomputable def pathSpaceFiberEquiv (a : A) :
    SimpleEquiv (Fiber (pathSpaceProj a) a) (LoopSpace A a) :=
  fiberEquivFamily (P := fun b => Path a b) a

/-! ## Naturality Theorems -/

/-- congrArg preserves refl. -/
theorem congrArg_refl_loop (f : A → B) (a : A) :
    Path.congrArg f (Path.refl a) = Path.refl (f a) := by
  simp

/-- congrArg preserves trans. -/
theorem congrArg_trans_loop (f : A → B) {a : A} (l₁ l₂ : LoopSpace A a) :
    Path.congrArg f (Path.trans l₁ l₂) =
      Path.trans (Path.congrArg f l₁) (Path.congrArg f l₂) := by
  simp

/-- congrArg preserves symm. -/
theorem congrArg_symm_loop (f : A → B) {a : A} (l : LoopSpace A a) :
    Path.congrArg f (Path.symm l) =
      Path.symm (Path.congrArg f l) := by
  simp

/-- Composition of loopMap with a path transport. -/
theorem loopMap_transportLoop_comp {C : Type u}
    (f : A → B) (g : B → C) {a₁ a₂ : A}
    (p : Path a₁ a₂) (l : LoopSpace A a₁) :
    loopMap g (loopMap f (transportLoop p l)) =
      loopMap (g ∘ f) (transportLoop p l) := by
  simp [loopMap]

/-- Induced map on π₁ from a function. -/
noncomputable def inducedπ₁ (f : A → B) {a : A} : π₁(A, a) → π₁(B, f a) :=
  Quot.lift
    (fun l => PiOne.ofLoop (loopMap f l))
    (fun _ _ h => Quot.sound
      (rweqProp_of_rweq (rweq_congrArg_of_rweq (f := f) (rweq_of_rweqProp h))))

/-- Induced map preserves identity. -/
theorem inducedπ₁_id (f : A → B) {a : A} :
    inducedπ₁ f (π₁id a) = π₁id (f a) := by
  change Quot.mk (rwEqRel B (f a) (f a)) (Path.congrArg f (Path.refl a)) =
    Quot.mk (rwEqRel B (f a) (f a)) (Path.refl (f a))
  exact Quot.sound (rweqProp_of_rweq (rweq_congrArg_refl (f := f) a))

/-- Induced map preserves multiplication. -/
theorem inducedπ₁_mul (f : A → B) {a : A} (x y : π₁(A, a)) :
    inducedπ₁ f (π₁mul x y) = π₁mul (inducedπ₁ f x) (inducedπ₁ f y) := by
  induction x using Quot.ind with
  | _ l₁ =>
  induction y using Quot.ind with
  | _ l₂ => simp [inducedπ₁, π₁mul, loopMap]

/-! ## Abelianization and the Hurewicz map -/

/-- Two elements of π_1 are related if they are `u·c·d·v` and `u·d·c·v`. -/
inductive CommRel (A : Type u) (a : A) : π₁(A, a) → π₁(A, a) → Prop
  | swap (u c d v : π₁(A, a)) :
      CommRel A a (π₁mul (π₁mul u (π₁mul c d)) v) (π₁mul (π₁mul u (π₁mul d c)) v)

/-- The first homology group H_1 as the abelianization of π_1: the quotient by the
equivalence relation generated by swapping two factors.  This relation is the congruence
generated by commutators. -/
def H₁ (A : Type u) (a : A) : Type u :=
  Quot (CommRel A a)

/-- The Hurewicz map π_1 → H_1. -/
def hurewiczMap {a : A} : π₁(A, a) → H₁ A a :=
  fun x => Quot.mk _ x

/-- The product on H_1, induced by the product on π_1. -/
noncomputable def H₁mul {a : A} : H₁ A a → H₁ A a → H₁ A a :=
  Quot.lift
    (fun x => Quot.lift (fun y => hurewiczMap (π₁mul x y))
      (by
        rintro _ _ ⟨u, c, d, v⟩
        have h := CommRel.swap (π₁mul x u) c d v
        simp only [π₁mul_assoc] at h ⊢
        exact Quot.sound h))
    (by
      rintro _ _ ⟨u, c, d, v⟩
      funext z
      induction z using Quot.ind with
      | _ y =>
        have h := CommRel.swap u c d (π₁mul v y)
        simp only [π₁mul_assoc] at h
        show hurewiczMap _ = hurewiczMap _
        simp only [π₁mul_assoc]
        exact Quot.sound h)

/-- The Hurewicz map preserves products. -/
theorem hurewicz_mul {a : A} (x y : π₁(A, a)) :
    hurewiczMap (π₁mul x y) = H₁mul (hurewiczMap x) (hurewiczMap y) := rfl

/-- H_1 is commutative. -/
theorem H₁mul_comm {a : A} (x y : H₁ A a) : H₁mul x y = H₁mul y x := by
  induction x using Quot.ind with
  | _ x =>
  induction y using Quot.ind with
  | _ y =>
    have h := CommRel.swap (π₁id a) x y (π₁id a)
    rw [π₁mul_id_right, π₁mul_id_right, π₁mul_id_left, π₁mul_id_left] at h
    exact Quot.sound h

/-- The Hurewicz map sends the identity of π_1 to a neutral element of H_1. -/
theorem hurewicz_id {a : A} (z : H₁ A a) :
    H₁mul (hurewiczMap (π₁id a)) z = z := by
  induction z using Quot.ind with
  | _ x =>
    show hurewiczMap (π₁mul (π₁id a) x) = hurewiczMap x
    rw [π₁mul_id_left]

/-- The map on H_1 induced by a function. -/
noncomputable def H₁map (f : A → B) {a : A} : H₁ A a → H₁ B (f a) :=
  Quot.lift (fun x => hurewiczMap (inducedπ₁ f x))
    (by
      rintro _ _ ⟨u, c, d, v⟩
      simp only [inducedπ₁_mul]
      exact Quot.sound (CommRel.swap _ _ _ _))

/-- The Hurewicz map is natural: it commutes with the maps induced by `f : A → B`. -/
theorem hurewicz_natural (f : A → B) {a : A} (x : π₁(A, a)) :
    H₁map f (hurewiczMap x) = hurewiczMap (inducedπ₁ f x) := rfl

end HomotopyGroupPaths
end ComputationalPaths.Path
