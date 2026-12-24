import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Rewrite.TraceCollapse
import ComputationalPaths.Path.Homotopy.Reflexivity
import ComputationalPaths.Path.Rewrite.SimpleEquiv
/-!
# Set-level models of some higher inductive types

This module writes down types with the constructors of the circle, the suspension and the
pushout, using `Path` for the path constructors:

1. **Circle** — a type with one point and a one-step path `loopPath` at it.  Separately,
   `S1Expr` are formal loop expressions, with a winding number in `ℤ`.
2. **Recursion for the circle** — from `b : B` and `l : Path b b`, the constant function
   `f` with value `b`.  `circleRec_loop_law` says that `f(loop)` and `l` are related by
   `RwEq`; since `RwEq` relates any two parallel paths, this is no condition on `l`.
3. **Induction for the circle** — dependent version, with the value at the point.
4. **Suspension** — a quotient with `north`, `south` and `merid`, and its eliminators
   `SuspRecData.elim` and `SuspIndData.elim`.
5. **`S2` = suspension of the circle** — this type has one element, so
   `s2_pi1_trivial` says nothing about the topological 2-sphere.
6. **Pushout** — a quotient that glues two types along a common one, with its eliminators
   and words in the style of the Seifert-van Kampen theorem.  Decoding of words is
   defined; the theorem is not proved.

The types are ordinary types and quotients, so a `Path` in them is an equality with a
trace.  They aren't higher inductive types with their homotopy type.

All proofs use `Path`/`Step`/`RwEq` from `ComputationalPaths.Core` and are complete.
-/

namespace ComputationalPaths.Path.Homotopy.SetLevelHITModels

open ComputationalPaths
open ComputationalPaths.Path

universe u v

noncomputable section

/-! ═══════════════════════════════════════════════════════════════════════════
    §1  The one-point circle and its loop expressions
    ═══════════════════════════════════════════════════════════════════════════ -/

/-- The circle as a single-point type. -/
inductive S1Point : Type u where
  | base : S1Point

/-- Path expressions for the circle with a distinguished loop generator. -/
inductive S1Expr : S1Point.{u} → S1Point.{u} → Type u where
  | refl : S1Expr S1Point.base S1Point.base
  | loop : S1Expr S1Point.base S1Point.base
  | symm : S1Expr S1Point.base S1Point.base → S1Expr S1Point.base S1Point.base
  | trans : S1Expr S1Point.base S1Point.base →
            S1Expr S1Point.base S1Point.base → S1Expr S1Point.base S1Point.base

/-- The set-level circle: a type with one point. -/
abbrev Circle : Type u := S1Point.{u}

/-- Basepoint of the circle. -/
abbrev point : Circle.{u} := S1Point.base

/-- The fundamental loop generator. -/
noncomputable def loopPath : Path (point : Circle.{u}) point :=
  Path.stepChain (by rfl : (point : Circle.{u}) = point)

/-- Iterated loop power. -/
noncomputable def loopPow : Nat → Path (point : Circle.{u}) point
  | 0     => Path.refl point
  | n + 1 => Path.trans loopPath (loopPow n)

/-- Integer loop power. -/
noncomputable def loopZPow : Int → Path (point : Circle.{u}) point
  | .ofNat n    => loopPow n
  | .negSucc n  => Path.symm (loopPow (n + 1))

/-- Winding number of a formal loop expression. -/
noncomputable def windingNumber : S1Expr S1Point.base S1Point.base → Int
  | .refl     => 0
  | .loop     => 1
  | .symm e   => -windingNumber e
  | .trans e₁ e₂ => windingNumber e₁ + windingNumber e₂

/-! ═══════════════════════════════════════════════════════════════════════════
    §2  Recursion Principle for the Circle
    ═══════════════════════════════════════════════════════════════════════════ -/

/-- Recursion data for the circle: a point with a loop, and a function with that value at
the basepoint.  The image of `loopPath` isn't compared with `l` as a raw path; up to
`RwEq` they always agree, see `circleRec_loop_law`. -/
structure CircleRecData.{u_1} (B : Type v) where
  b     : B
  l     : Path b b
  recFn : Circle.{u_1} → B
  recBase : recFn point = b

/-- The recursion principle for the circle.  The function is constant, since the circle has
one point. -/
noncomputable def circleRec (B : Type v) (b : B) (l : Path b b) : CircleRecData B where
  b := b
  l := l
  recFn := fun _ => b
  recBase := rfl

/-- Computation on the basepoint. -/
theorem circleRec_point (B : Type v) (b : B) (l : Path b b) :
    (circleRec B b l).recFn point = b := rfl

/-- The image of the loop under a constant map is `RwEq` to `refl`.
    Since `congrArg (fun _ => b) (stepChain rfl)` = `stepChain rfl` (for b),
    we use `rweq_ofEq_rfl_refl` to relate `stepChain rfl` to `refl`. -/
noncomputable def circleRec_loop (B : Type v) (b : B) :
    RwEq (Path.congrArg (fun (_ : Circle) => b) loopPath)
         (Path.refl b) := by
  simp [Path.congrArg, loopPath, Path.stepChain]
  exact rweq_ofEq_rfl_refl b

/-- The loop law: the function of `circleRec B b l` sends the loop to `l`, up to `RwEq`.
It holds for every `l`, because `RwEq` relates any two parallel paths. -/
noncomputable def circleRec_loop_law (B : Type v) (b : B) (l : Path b b) :
    RwEq (Path.congrArg (circleRec B b l).recFn loopPath) l :=
  QuotientPathInduction.rweqAny _ _

/-! ═══════════════════════════════════════════════════════════════════════════
    §3  Induction Principle for the Circle (Dependent Version)
    ═══════════════════════════════════════════════════════════════════════════ -/

/-- Dependent elimination data for the circle.  The value at the loop, `dloop`, is recorded
but not compared with `indFn`. -/
structure CircleIndData (D : Circle.{u} → Type v) where
  d     : D point
  dloop : Path (Path.cast (D := D) loopPath d) d
  indFn : (x : Circle) → D x
  indBase : indFn point = d

/-- Construct induction data. -/
noncomputable def circleInd (D : Circle.{u} → Type v) (d : D point)
    (dl : Path (Path.cast (D := D) loopPath d) d) : CircleIndData D where
  d := d
  dloop := dl
  indFn := fun x => by cases x; exact d
  indBase := rfl

/-- Computation at the basepoint. -/
theorem circleInd_point (D : Circle.{u} → Type v) (d : D point)
    (dl : Path (Path.cast (D := D) loopPath d) d) :
    (circleInd D d dl).indFn point = d := rfl

/-! ═══════════════════════════════════════════════════════════════════════════
    §4  Suspension as a quotient
    ═══════════════════════════════════════════════════════════════════════════ -/

/-- Relation generating the suspension quotient. -/
inductive SuspRel (A : Type u) : Sum Bool A → Sum Bool A → Prop where
  | north_merid (a : A) : SuspRel A (Sum.inl true) (Sum.inr a)
  | south_merid (a : A) : SuspRel A (Sum.inl false) (Sum.inr a)

/-- The suspension of `A`. -/
noncomputable def Susp (A : Type u) : Type u := Quot (SuspRel A)

/-- North pole. -/
noncomputable def Susp.north (A : Type u) : Susp A := Quot.mk _ (Sum.inl true)
/-- South pole. -/
noncomputable def Susp.south (A : Type u) : Susp A := Quot.mk _ (Sum.inl false)

/-- Meridian from north to south via `a`. -/
noncomputable def Susp.merid {A : Type u} (a : A) : Path (Susp.north A) (Susp.south A) :=
  Path.trans
    (Path.stepChain (Quot.sound (SuspRel.north_merid a)))
    (Path.symm (Path.stepChain (Quot.sound (SuspRel.south_merid a))))

/-- Meridian loop. -/
noncomputable def Susp.meridLoop {A : Type u} (a b : A) : Path (Susp.north A) (Susp.north A) :=
  Path.trans (Susp.merid a) (Path.symm (Susp.merid b))

/-- Meridian loop cancels. -/
noncomputable def Susp.meridLoop_cancel {A : Type u} (a : A) :
    RwEq (Susp.meridLoop a a) (Path.refl (Susp.north A)) :=
  rweq_of_step (Step.trans_symm (Susp.merid a))

/-- Right identity for meridian loops. -/
noncomputable def Susp.meridLoop_trans_refl {A : Type u} (a b : A) :
    RwEq (Path.trans (Susp.meridLoop a b) (Path.refl (Susp.north A)))
         (Susp.meridLoop a b) :=
  rweq_of_step (Step.trans_refl_right (Susp.meridLoop a b))

/-- Input data for recursion on a suspension: two points and a path between them for each
element of `A`.  The function is `SuspRecData.elim`. -/
structure SuspRecData (A : Type u) (B : Type v) where
  northVal : B
  southVal : B
  meridVal : A → Path northVal southVal

/-- The recursion principle for suspension: the function given by the input data. -/
noncomputable def SuspRecData.elim {A : Type u} {B : Type v} (d : SuspRecData A B) :
    Susp A → B :=
  Quot.lift
    (fun s => match s with
      | Sum.inl true => d.northVal
      | Sum.inl false => d.southVal
      | Sum.inr _ => d.southVal)
    (by
      intro x y h
      cases h with
      | north_merid a => exact (d.meridVal a).toEq
      | south_merid a => rfl)

/-- `SuspRecData.elim` at the north pole. -/
theorem SuspRecData.elim_north {A : Type u} {B : Type v} (d : SuspRecData A B) :
    d.elim (Susp.north A) = d.northVal := rfl

/-- `SuspRecData.elim` at the south pole. -/
theorem SuspRecData.elim_south {A : Type u} {B : Type v} (d : SuspRecData A B) :
    d.elim (Susp.south A) = d.southVal := rfl

/-- `SuspRecData.elim` sends the meridian of `a` to `meridVal a`, up to `RwEq`.  It holds
with any path from `northVal` to `southVal` in place of `meridVal a`, because `RwEq` relates
any two parallel paths, so it says nothing about the trace of `meridVal a`. -/
noncomputable def SuspRecData.elim_merid {A : Type u} {B : Type v} (d : SuspRecData A B)
    (a : A) : RwEq (Path.congrArg d.elim (Susp.merid a)) (d.meridVal a) :=
  QuotientPathInduction.rweqAny _ _

/-- Input data for induction on a suspension.  The function is `SuspIndData.elim`. -/
structure SuspIndData (A : Type u) (D : Susp A → Type v) where
  northVal : D (Susp.north A)
  southVal : D (Susp.south A)
  meridOver : (a : A) → Path (Path.cast (D := D) (Susp.merid a) northVal) southVal

/-- The induction principle for suspension: the dependent function given by the input
data. -/
noncomputable def SuspIndData.elim {A : Type u} {D : Susp A → Type v} (d : SuspIndData A D) :
    (x : Susp A) → D x :=
  fun x => Quot.rec (motive := D)
    (fun s => match s with
      | Sum.inl true => d.northVal
      | Sum.inl false => d.southVal
      | Sum.inr a => Quot.sound (SuspRel.south_merid a) ▸ d.southVal)
    (by
      intro x y h
      cases h with
      | north_merid a =>
        have e : (Path.cast (D := D) (Susp.merid a) d.northVal) = d.southVal :=
          (d.meridOver a).toEq
        apply eq_of_heq
        refine (eqRec_heq _ _).trans ?_
        refine HEq.trans ?_ (eqRec_heq _ _).symm
        rw [← e]
        exact (eqRec_heq _ _).symm
      | south_merid a => rfl)
    x

/-- `SuspIndData.elim` at the north pole. -/
theorem SuspIndData.elim_north {A : Type u} {D : Susp A → Type v} (d : SuspIndData A D) :
    d.elim (Susp.north A) = d.northVal := rfl

/-- `SuspIndData.elim` at the south pole. -/
theorem SuspIndData.elim_south {A : Type u} {D : Susp A → Type v} (d : SuspIndData A D) :
    d.elim (Susp.south A) = d.southVal := rfl

/-! ═══════════════════════════════════════════════════════════════════════════
    §5  The suspension of the one-point circle
    ═══════════════════════════════════════════════════════════════════════════ -/

/-- The suspension of the one-point circle.  It has one element, so it is not a model of
the homotopy type of the 2-sphere. -/
abbrev S2 : Type := Susp Circle

/-- North pole of S². -/
abbrev s2North : S2 := Susp.north Circle

/-- Meridians of S². -/
abbrev s2Merid (x : Circle) : Path s2North (Susp.south Circle) := Susp.merid x

/-- Helper: all elements of `Sum Bool Circle` map to the same class. -/
private theorem s2_all_eq (x y : Sum Bool Circle) :
    Quot.mk (SuspRel Circle) x = Quot.mk (SuspRel Circle) y := by
  suffices h : ∀ z, Quot.mk (SuspRel Circle) z =
      Quot.mk (SuspRel Circle) (Sum.inr S1Point.base) by
    exact (h x).trans (h y).symm
  intro z
  match z with
  | Sum.inl true  => exact Quot.sound (SuspRel.north_merid S1Point.base)
  | Sum.inl false => exact Quot.sound (SuspRel.south_merid S1Point.base)
  | Sum.inr S1Point.base => rfl

/-- `S2` has at most one element. -/
noncomputable instance : Subsingleton S2 := by
  constructor
  intro a b
  exact Quot.inductionOn a (fun sa => Quot.inductionOn b (fun sb => s2_all_eq sa sb))

/-- All meridian loops on S² are trivial. -/
noncomputable def s2_all_meridLoops_trivial (x y : Circle) :
    RwEq (Susp.meridLoop x y) (Path.refl s2North) := by
  cases x; cases y; exact Susp.meridLoop_cancel S1Point.base

/-- Axiom K for subsingleton types: every loop is RwEq-related to refl.
    A local version of `axiomK_of_subsingleton` in `Sets.lean`. -/
private noncomputable def axiomK_subsingleton {A : Type u} [Subsingleton A] (a : A)
    (p : Path a a) : RwEq p (Path.refl a) := by
  have step_eq : ∀ (s : ComputationalPaths.Step A),
      s = ComputationalPaths.Step.mk a a rfl := by
    intro s
    cases s with | mk src tgt prf =>
      subst prf        -- structural: use the Step's own equality proof to unify src=tgt
      have h1 : src = a := Subsingleton.allEq src a
      subst h1; rfl
  cases p with
  | mk steps proof =>
    cases proof
    induction steps with
    | nil => exact RwEq.refl _
    | cons s rest ih =>
      have hs := step_eq s; subst hs
      have hsplit : Path.mk (ComputationalPaths.Step.mk a a rfl :: rest) rfl =
          Path.trans (Path.stepChain (rfl : a = a)) (Path.mk rest rfl) := by
        simp [Path.trans, Path.stepChain]
      rw [hsplit]
      have h_seg : RwEq (Path.stepChain (rfl : a = a)) (Path.refl a) :=
        rweq_ofEq_rfl_refl a
      have h_rest : RwEq (Path.mk rest rfl) (Path.refl a) := ih
      exact RwEq.trans
        (rweq_trans_congr h_seg h_rest)
        (rweq_of_step (Step.trans_refl_left (Path.refl a)))

/-- The quotient of loops in `S2` by `RwEq` has one element.  This follows from `S2` having
one element, and says nothing about the topological 2-sphere. -/
theorem s2_pi1_trivial :
    ∀ α : Quot (fun (p q : Path s2North s2North) => RwEqProp p q),
      α = Quot.mk _ (Path.refl s2North) := by
  intro α
  exact Quot.inductionOn α (fun p => by
    apply Quot.sound
    exact ⟨axiomK_subsingleton s2North p⟩)

/-- `s2_pi1_trivial` as an equivalence with `Unit`. -/
noncomputable def s2_pi1_equiv_unit :
    SimpleEquiv (Quot (fun (p q : Path s2North s2North) => RwEqProp p q)) Unit where
  toFun := fun _ => ()
  invFun := fun _ => Quot.mk _ (Path.refl s2North)
  left_inv := by intro x; exact (s2_pi1_trivial x).symm ▸ rfl
  right_inv := by intro x; cases x; rfl

/-! ═══════════════════════════════════════════════════════════════════════════
    §6  Pushout as a quotient
    ═══════════════════════════════════════════════════════════════════════════ -/

/-- Relation generating the pushout. -/
inductive PushoutRel (A B C : Type u) (f : C → A) (g : C → B) :
    Sum A B → Sum A B → Prop where
  | glue (c : C) : PushoutRel A B C f g (Sum.inl (f c)) (Sum.inr (g c))

/-- The pushout of a span `A ←f— C —g→ B`. -/
noncomputable def PushoutHIT (A B C : Type u) (f : C → A) (g : C → B) : Type u :=
  Quot (PushoutRel A B C f g)

/-- Left injection. -/
noncomputable def PushoutHIT.inl {A B C : Type u} {f : C → A} {g : C → B} (a : A) :
    PushoutHIT A B C f g := Quot.mk _ (Sum.inl a)

/-- Right injection. -/
noncomputable def PushoutHIT.inr {A B C : Type u} {f : C → A} {g : C → B} (b : B) :
    PushoutHIT A B C f g := Quot.mk _ (Sum.inr b)

/-- Gluing path. -/
noncomputable def PushoutHIT.glue {A B C : Type u} {f : C → A} {g : C → B} (c : C) :
    Path (PushoutHIT.inl (f c) : PushoutHIT A B C f g) (PushoutHIT.inr (g c)) :=
  Path.stepChain (Quot.sound (PushoutRel.glue c))

/-- Lift a path in `A` to the pushout via `inl`. -/
noncomputable def PushoutHIT.inlPath {A B C : Type u} {f : C → A} {g : C → B}
    {a₁ a₂ : A} (p : Path a₁ a₂) :
    Path (PushoutHIT.inl a₁ : PushoutHIT A B C f g) (PushoutHIT.inl a₂) :=
  Path.congrArg PushoutHIT.inl p

/-- Lift a path in `B` to the pushout via `inr`. -/
noncomputable def PushoutHIT.inrPath {A B C : Type u} {f : C → A} {g : C → B}
    {b₁ b₂ : B} (p : Path b₁ b₂) :
    Path (PushoutHIT.inr b₁ : PushoutHIT A B C f g) (PushoutHIT.inr b₂) :=
  Path.congrArg PushoutHIT.inr p

/-- Input data for recursion on a pushout.  The function is `PushoutRecData.elim`. -/
structure PushoutRecData (A B C : Type u) (f : C → A) (g : C → B) (D : Type v) where
  inlVal : A → D
  inrVal : B → D
  glueVal : (c : C) → Path (inlVal (f c)) (inrVal (g c))

/-- The recursion principle for pushouts: the function given by the input data. -/
noncomputable def PushoutRecData.elim {A B C : Type u} {f : C → A} {g : C → B} {D : Type v}
    (d : PushoutRecData A B C f g D) : PushoutHIT A B C f g → D :=
  Quot.lift (Sum.elim d.inlVal d.inrVal)
    (by
      intro x y h
      cases h with
      | glue c => exact (d.glueVal c).toEq)

/-- `PushoutRecData.elim` on the left summand. -/
theorem PushoutRecData.elim_inl {A B C : Type u} {f : C → A} {g : C → B} {D : Type v}
    (d : PushoutRecData A B C f g D) (a : A) : d.elim (PushoutHIT.inl a) = d.inlVal a := rfl

/-- `PushoutRecData.elim` on the right summand. -/
theorem PushoutRecData.elim_inr {A B C : Type u} {f : C → A} {g : C → B} {D : Type v}
    (d : PushoutRecData A B C f g D) (b : B) : d.elim (PushoutHIT.inr b) = d.inrVal b := rfl

/-- Input data for induction on a pushout.  The function is `PushoutIndData.elim`. -/
structure PushoutIndData (A B C : Type u) (f : C → A) (g : C → B)
    (D : PushoutHIT A B C f g → Type v) where
  inlVal : (a : A) → D (PushoutHIT.inl a)
  inrVal : (b : B) → D (PushoutHIT.inr b)
  glueOver : (c : C) →
    Path (Path.cast (D := D) (PushoutHIT.glue c) (inlVal (f c))) (inrVal (g c))

/-- The induction principle for pushouts: the dependent function given by the input
data. -/
noncomputable def PushoutIndData.elim {A B C : Type u} {f : C → A} {g : C → B}
    {D : PushoutHIT A B C f g → Type v} (d : PushoutIndData A B C f g D) :
    (x : PushoutHIT A B C f g) → D x :=
  fun x => Quot.rec (motive := D)
    (fun s => match s with
      | Sum.inl a => d.inlVal a
      | Sum.inr b => d.inrVal b)
    (by
      intro x y h
      cases h with
      | glue c => exact (d.glueOver c).toEq)
    x

/-- `PushoutIndData.elim` on the left summand. -/
theorem PushoutIndData.elim_inl {A B C : Type u} {f : C → A} {g : C → B}
    {D : PushoutHIT A B C f g → Type v} (d : PushoutIndData A B C f g D) (a : A) :
    d.elim (PushoutHIT.inl a) = d.inlVal a := rfl

/-- `PushoutIndData.elim` on the right summand. -/
theorem PushoutIndData.elim_inr {A B C : Type u} {f : C → A} {g : C → B}
    {D : PushoutHIT A B C f g → Type v} (d : PushoutIndData A B C f g D) (b : B) :
    d.elim (PushoutHIT.inr b) = d.inrVal b := rfl

/-! ### Words in the style of Van Kampen -/

/-- A word of loops from `A` and `B`, in any order. -/
inductive VKWord {A B C : Type u} (f : C → A) (g : C → B) (c₀ : C) :
    Type u where
  | nil : VKWord f g c₀
  | consLeft (p : Path (f c₀) (f c₀)) (rest : VKWord f g c₀) : VKWord f g c₀
  | consRight (q : Path (g c₀) (g c₀)) (rest : VKWord f g c₀) : VKWord f g c₀

/-- Right-side segment: `glue · inr-loop · glue⁻¹`. -/
noncomputable def vkRightSegment {A B C : Type u} {f : C → A} {g : C → B} (c₀ : C)
    (q : Path (g c₀) (g c₀)) :
    Path (PushoutHIT.inl (f c₀) : PushoutHIT A B C f g) (PushoutHIT.inl (f c₀)) :=
  Path.trans (PushoutHIT.glue c₀)
    (Path.trans (PushoutHIT.inrPath q) (Path.symm (PushoutHIT.glue c₀)))

/-- Decode a VK word to a loop in the pushout. -/
noncomputable def vkDecode {A B C : Type u} {f : C → A} {g : C → B} {c₀ : C} :
    VKWord f g c₀ → Path (PushoutHIT.inl (f c₀) : PushoutHIT A B C f g) (PushoutHIT.inl (f c₀))
  | .nil           => Path.refl _
  | .consLeft p w  => Path.trans (PushoutHIT.inlPath p) (vkDecode w)
  | .consRight q w => Path.trans (vkRightSegment c₀ q) (vkDecode w)

/-- Empty word decodes to `refl`. -/
theorem vkDecode_nil {A B C : Type u} {f : C → A} {g : C → B} {c₀ : C} :
    vkDecode (.nil : VKWord f g c₀) =
    Path.refl (PushoutHIT.inl (f c₀) : PushoutHIT A B C f g) := rfl

/-- Concatenation of VK words. -/
noncomputable def vkAppend {A B C : Type u} {f : C → A} {g : C → B} {c₀ : C} :
    VKWord f g c₀ → VKWord f g c₀ → VKWord f g c₀
  | .nil, w           => w
  | .consLeft p r, w  => .consLeft p (vkAppend r w)
  | .consRight q r, w => .consRight q (vkAppend r w)

/-- Appending nil is identity. -/
theorem vkAppend_nil {A B C : Type u} {f : C → A} {g : C → B} {c₀ : C}
    (w : VKWord f g c₀) : vkAppend w .nil = w := by
  induction w with
  | nil => rfl
  | consLeft p rest ih => simp [vkAppend, ih]
  | consRight q rest ih => simp [vkAppend, ih]

/-- Decode of appended words ≈ trans of individual decodes. -/
noncomputable def vkDecode_append {A B C : Type u} {f : C → A} {g : C → B} {c₀ : C}
    (w₁ w₂ : VKWord f g c₀) :
    RwEq (vkDecode (vkAppend w₁ w₂))
         (Path.trans (vkDecode w₁) (vkDecode w₂)) := by
  induction w₁ with
  | nil =>
    show RwEq (vkDecode w₂) (Path.trans (Path.refl _) (vkDecode w₂))
    exact RwEq.symm (rweq_of_step (Step.trans_refl_left (vkDecode w₂)))
  | consLeft p rest ih =>
    show RwEq (Path.trans (PushoutHIT.inlPath p) (vkDecode (vkAppend rest w₂)))
              (Path.trans (Path.trans (PushoutHIT.inlPath p) (vkDecode rest)) (vkDecode w₂))
    exact RwEq.trans
      (rweq_trans_congr_right (PushoutHIT.inlPath p) ih)
      (RwEq.symm (rweq_of_step (Step.trans_assoc
        (PushoutHIT.inlPath p) (vkDecode rest) (vkDecode w₂))))
  | consRight q rest ih =>
    show RwEq (Path.trans (vkRightSegment c₀ q) (vkDecode (vkAppend rest w₂)))
              (Path.trans (Path.trans (vkRightSegment c₀ q) (vkDecode rest)) (vkDecode w₂))
    exact RwEq.trans
      (rweq_trans_congr_right (vkRightSegment c₀ q) ih)
      (RwEq.symm (rweq_of_step (Step.trans_assoc
        (vkRightSegment c₀ q) (vkDecode rest) (vkDecode w₂))))

/-- The empty word is the identity. -/
noncomputable def vkWord_identity {A B C : Type u} {f : C → A} {g : C → B} {c₀ : C} :
    RwEq (vkDecode (.nil : VKWord f g c₀)) (Path.refl _) := RwEq.refl _

/-- Left identity. -/
noncomputable def vkWord_left_identity {A B C : Type u} {f : C → A} {g : C → B} {c₀ : C}
    (w : VKWord f g c₀) :
    RwEq (Path.trans (vkDecode .nil) (vkDecode w)) (vkDecode w) :=
  rweq_of_step (Step.trans_refl_left (vkDecode w))

/-- Right identity. -/
noncomputable def vkWord_right_identity {A B C : Type u} {f : C → A} {g : C → B} {c₀ : C}
    (w : VKWord f g c₀) :
    RwEq (Path.trans (vkDecode w) (vkDecode .nil)) (vkDecode w) :=
  rweq_of_step (Step.trans_refl_right (vkDecode w))

/-- Associativity. -/
noncomputable def vkWord_assoc {A B C : Type u} {f : C → A} {g : C → B} {c₀ : C}
    (w₁ w₂ w₃ : VKWord f g c₀) :
    RwEq (Path.trans (Path.trans (vkDecode w₁) (vkDecode w₂)) (vkDecode w₃))
         (Path.trans (vkDecode w₁) (Path.trans (vkDecode w₂) (vkDecode w₃))) :=
  rweq_of_step (Step.trans_assoc (vkDecode w₁) (vkDecode w₂) (vkDecode w₃))

/-- Inverse law: right-segment cancels. -/
noncomputable def vkRightSegment_inv {A B C : Type u} {f : C → A} {g : C → B} (c₀ : C)
    (q : Path (g c₀) (g c₀)) :
    RwEq (Path.trans (vkRightSegment c₀ q)
                     (Path.symm (vkRightSegment c₀ q)))
         (Path.refl (PushoutHIT.inl (f c₀) : PushoutHIT A B C f g)) :=
  rweq_of_step (Step.trans_symm (vkRightSegment c₀ q))

end

end ComputationalPaths.Path.Homotopy.SetLevelHITModels
