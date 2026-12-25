/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.HigherHomotopy
import ComputationalPaths.Path.Homotopy.CoveringSpace
import ComputationalPaths.Path.Homotopy.FundamentalGroup
import ComputationalPaths.Path.Topology.PathConnectedness

/-!
# Fibrations and Fiber Sequences

This module develops the theory of fibrations in the computational paths framework.

## Mathematical Background

A fibration p : E → B is a map with the homotopy lifting property:
given a homotopy in B and a lift of its starting point to E,
the entire homotopy lifts to E.

In HoTT, type families P : B → Type automatically satisfy this property,
making them "fibrations" in the type-theoretic sense.

## Key Concepts

- `Fiber p b`: The fiber of p over b
- `FiberSeq`: Fiber sequence F → E → B
- `connectingMap₁`, `connectingMapPi1`: The boundary map ∂ : π₁(B) → F
- `LongExactSequencePi1`, `longExactSequence`: F's loops, E's loops, B's loops and the
  fiber, with exactness (image = kernel) at π₁(E) and π₁(B)
- `LowDegreeFibrationSequence`, `lowDegreeFibrationSequence`: the continuation to π₀,
  with exactness at π₀(F) and π₀(E)
- `ExSpace`, `ExMap`: spaces over and under `B`, with `B` as a zero object

The part of the long exact sequence with π_n for n ≥ 2 is not here.  The groups that do
occur are small: `π₁(A, a)` is the quotient of loops by `RwEq` and has one element
(`PiOne.eq_id`), and `Pi0 A` is `A` (`Pi0.mk_injective`).  So exactness at π₁(E) and
π₁(B) can't fail for any fibration.  Exactness at π₀(E) says that a point of E lies over
b exactly when it comes from the fiber over b.

## References

- HoTT Book, Chapter 8.3 (Fiber sequences and the long exact sequence)
- May, "A Concise Course in Algebraic Topology"
-/

namespace ComputationalPaths
namespace Path
namespace Fibration

open HigherHomotopy CoveringSpace

universe u v

variable {A : Type u} {B : Type u} {E : Type u}

/-! ## Fibers of Maps

The fiber of a map f : A → B over a point b : B consists of
all points in A that map to b.
-/

/-- The fiber of a map f at a point b. -/
noncomputable def Fiber (f : A → B) (b : B) : Type u :=
  { a : A // f a = b }

/-- Project from fiber to total space. -/
noncomputable def Fiber.point {f : A → B} {b : B} (x : Fiber f b) : A :=
  x.val

/-- The proof that a fiber element maps to the base point. -/
noncomputable def Fiber.prop {f : A → B} {b : B} (x : Fiber f b) : Path (f x.point) b :=
  Path.stepChain x.property

/-- Construct a fiber element. -/
noncomputable def Fiber.mk {f : A → B} {b : B} (a : A) (h : Path (f a) b) : Fiber f b :=
  ⟨a, h.toEq⟩

/-! ## Type Families as Fibrations

In HoTT, a type family P : B → Type is the archetypal fibration.
The total space is Σ(b:B). P(b), and the projection is fst.
-/

/-- The total space of a type family. -/
abbrev Total (P : B → Type u) : Type u := Σ (b : B), P b

/-- The projection from total space to base. -/
noncomputable def Total.proj {P : B → Type u} : Total P → B := Sigma.fst

/-- The fiber of Total.proj over b is equivalent to P(b). -/
noncomputable def fiberEquivFamily {P : B → Type u} (b : B) :
    SimpleEquiv (Fiber (@Total.proj B P) b) (P b) where
  toFun := fun ⟨⟨_, p⟩, h⟩ => Path.transport (Path.stepChain h) p
  invFun := fun p => Fiber.mk (f := @Total.proj B P) (b := b) ⟨b, p⟩ (Path.refl b)
  left_inv := fun ⟨⟨_, _⟩, h⟩ => by subst h; rfl
  right_inv := fun _ => rfl

/-- Path witness for the left round-trip of `fiberEquivFamily`. -/
noncomputable def fiberEquivFamily_left_inv_path {P : B → Type u} (b : B)
    (x : Fiber (@Total.proj B P) b) :
    Path ((fiberEquivFamily b).invFun ((fiberEquivFamily b).toFun x)) x :=
  Path.stepChain ((fiberEquivFamily b).left_inv x)

/-- Path witness for the right round-trip of `fiberEquivFamily`. -/
noncomputable def fiberEquivFamily_right_inv_path {P : B → Type u} (b : B)
    (x : P b) :
    Path ((fiberEquivFamily b).toFun ((fiberEquivFamily b).invFun x)) x :=
  Path.stepChain ((fiberEquivFamily b).right_inv x)

/-! ## Fiber Sequences

A fiber sequence is a sequence F → E → B where F is the fiber of the map E → B.
-/

/-- A fiber sequence consists of a map, basepoints, and a fiber identification. -/
structure FiberSeq (F : Type u) (E : Type u) (B : Type u) where
  /-- The projection map. -/
  proj : E → B
  /-- The basepoint in B. -/
  baseB : B
  /-- The basepoint in E lying over baseB. -/
  baseE : E
  /-- Proof that baseE projects to baseB. -/
  base_proj : Path (proj baseE) baseB
  /-- Function from F to the fiber. -/
  toFiber : F → Fiber proj baseB
  /-- Function from fiber to F. -/
  fromFiber : Fiber proj baseB → F
  /-- Left inverse property. -/
  left_inv : ∀ f, fromFiber (toFiber f) = f
  /-- Right inverse property. -/
  right_inv : ∀ x, toFiber (fromFiber x) = x

namespace FiberSeq

variable {F E B : Type u}

/-- The inclusion of the fiber into the total space. -/
noncomputable def incl (seq : FiberSeq F E B) : F → E :=
  fun f => (seq.toFiber f).point

/-- The fiber inclusion composed with projection is constant. -/
noncomputable def proj_incl (seq : FiberSeq F E B) (f : F) :
    Path (seq.proj (seq.incl f)) seq.baseB :=
  (seq.toFiber f).prop

end FiberSeq

/-! ## Path Lifting for Fibrations

The key property of fibrations is path lifting: a path in the base
can be lifted to a path in the total space.
-/

/-- Lift a path in the base to the total space of a type family.
Given p : Path b₁ b₂ in B and x : P(b₁), we get a path from (b₁, x) to (b₂, transport p x). -/
noncomputable def liftPath {P : B → Type u} {b₁ b₂ : B}
    (p : Path b₁ b₂) (x : P b₁) :
    Path (⟨b₁, x⟩ : Total P) ⟨b₂, Path.transport p x⟩ :=
  CoveringSpace.pathLift p x

/-! ## Connecting Map

The connecting map ∂ : π_n(B, b) → π_{n-1}(F, *) is fundamental
to the long exact sequence of homotopy groups.

For n = 1, ∂ : π₁(B, b) → π₀(F) sends a loop in B to the
endpoint of its lift starting at the basepoint of F.
-/

/-- The connecting map at level 1: π₁(B) → F (as a set map).
Given a loop in B based at b, lift it starting at the basepoint fiber element,
and return the endpoint in F. -/
noncomputable def connectingMap₁ {P : B → Type u} (b : B) (x₀ : P b) :
    LoopSpace B b → P b := fun loop =>
  -- Lift the loop starting at x₀
  -- The lifted path ends at transport(loop)(x₀)
  -- Since loop is a loop (ends at b), transport(loop)(x₀) : P b
  Path.transport loop x₀

/-- The connecting map respects RwEq. -/
theorem connectingMap₁_respects_rweq {P : B → Type u} (b : B) (x₀ : P b)
    {l₁ l₂ : LoopSpace B b} (h : RwEq l₁ l₂) :
    connectingMap₁ b x₀ l₁ = connectingMap₁ b x₀ l₂ := by
  unfold connectingMap₁
  exact Path.transport_of_toEq_eq (rweq_toEq h) x₀

/-- The connecting map descends to the quotient π₁. -/
noncomputable def connectingMapPi1 {P : B → Type u} (b : B) (x₀ : P b) :
    π₁(B, b) → P b :=
  Quot.lift (connectingMap₁ b x₀) (fun _ _ h => connectingMap₁_respects_rweq b x₀ h)

/-- Connecting map of refl is the identity. -/
theorem connectingMap₁_refl {P : B → Type u} (b : B) (x₀ : P b) :
    connectingMap₁ b x₀ (Path.refl b) = x₀ := rfl

/-- Path witness for the refl law of the connecting map. -/
noncomputable def connectingMap₁_refl_path {P : B → Type u} (b : B) (x₀ : P b) :
    Path (connectingMap₁ b x₀ (Path.refl b)) x₀ :=
  Path.stepChain (connectingMap₁_refl b x₀)

/-- Connecting map of composition. -/
theorem connectingMap₁_trans {P : B → Type u} (b : B) (x₀ : P b)
    (l₁ l₂ : LoopSpace B b) :
    connectingMap₁ b x₀ (Path.trans l₁ l₂) =
    connectingMap₁ b (connectingMap₁ b x₀ l₁) l₂ := by
  unfold connectingMap₁
  exact Path.transport_trans l₁ l₂ x₀

/-- Path witness for the composition law of the connecting map. -/
noncomputable def connectingMap₁_trans_path {P : B → Type u} (b : B) (x₀ : P b)
    (l₁ l₂ : LoopSpace B b) :
    Path (connectingMap₁ b x₀ (Path.trans l₁ l₂))
      (connectingMap₁ b (connectingMap₁ b x₀ l₁) l₂) :=
  Path.stepChain (connectingMap₁_trans b x₀ l₁ l₂)

/-! ## Exactness

The fiber sequence F → E → B induces exact sequences on homotopy groups.
Exactness at E means: im(incl) = ker(proj).
-/

/-- A sequence F →i E →p B is exact at E if the image of i equals the kernel of p.
In our setting, this means: e is in im(incl) iff proj(e) = baseB. -/
structure IsExactAt (seq : FiberSeq F E B) where
  /-- Elements in the image of incl map to baseB. -/
  incl_to_base : ∀ f, Path (seq.proj (seq.incl f)) seq.baseB
  /-- Elements mapping to baseB come from the fiber. -/
  base_from_fiber : ∀ e, Path (seq.proj e) seq.baseB → Σ f, Path (seq.incl f) e

/-- The canonical fiber sequence for a type family. -/
noncomputable def canonicalFiberSeq {P : B → Type u} (b : B) (x₀ : P b) :
    FiberSeq (P b) (Total P) B where
  proj := @Total.proj B P
  baseB := b
  baseE := ⟨b, x₀⟩
  base_proj := Path.refl b
  toFiber := fun p => Fiber.mk (f := @Total.proj B P) (b := b) ⟨b, p⟩ (Path.refl b)
  fromFiber := fun x =>
    match x with
    | ⟨⟨b', p⟩, h⟩ => Path.transport (Path.stepChain h) p
  left_inv := fun _ => rfl
  right_inv := fun x =>
    match x with
    | ⟨⟨_, p⟩, h⟩ => by subst h; rfl

/-- The canonical fiber sequence is exact. -/
noncomputable def canonicalFiberSeq_exact {P : B → Type u} (b : B) (x₀ : P b) :
    IsExactAt (canonicalFiberSeq b x₀) where
  incl_to_base := fun f => (canonicalFiberSeq b x₀).proj_incl f
  base_from_fiber := fun ⟨b', p⟩ h => by
    cases h.toEq
    exact ⟨p, Path.refl _⟩

/-- Path witness for the left inverse of the canonical fiber sequence. -/
noncomputable def canonicalFiberSeq_left_inv_path {P : B → Type u} (b : B) (x₀ : P b)
    (x : P b) :
    Path ((canonicalFiberSeq b x₀).fromFiber ((canonicalFiberSeq b x₀).toFiber x)) x :=
  Path.stepChain ((canonicalFiberSeq b x₀).left_inv x)

/-- Path witness for the right inverse of the canonical fiber sequence. -/
noncomputable def canonicalFiberSeq_right_inv_path {P : B → Type u} (b : B) (x₀ : P b)
    (x : Fiber (@Total.proj B P) b) :
    Path ((canonicalFiberSeq b x₀).toFiber ((canonicalFiberSeq b x₀).fromFiber x)) x :=
  Path.stepChain ((canonicalFiberSeq b x₀).right_inv x)

/-! ## Induced Maps on Homotopy Groups

A map f : A → B induces maps f_* : π_n(A, a) → π_n(B, f(a)).
-/

/-- Induced map on loop spaces. -/
noncomputable def inducedLoopMap (f : A → B) (a : A) : LoopSpace A a → LoopSpace B (f a) :=
  Path.congrArg f

/-- Induced map respects RwEq (via context map preservation). -/
noncomputable def inducedLoopMap_respects_rweq (f : A → B) (a : A)
    {l₁ l₂ : LoopSpace A a} (h : RwEq l₁ l₂) :
    RwEq (inducedLoopMap f a l₁) (inducedLoopMap f a l₂) := by
  unfold inducedLoopMap
  exact rweq_context_map_of_rweq ⟨f⟩ h

/-- Induced map on π₁. -/
noncomputable def inducedPi1Map (f : A → B) (a : A) :
    π₁(A, a) → π₁(B, f a) :=
  Quot.lift
    (fun l => Quot.mk _ (inducedLoopMap f a l))
    (fun _ _ h => Quot.sound (rweqProp_of_rweq (inducedLoopMap_respects_rweq f a h)))

/-- Induced map preserves identity. -/
theorem inducedPi1Map_id (a : A) :
    inducedPi1Map (id : A → A) a = id := by
  funext α
  induction α using Quot.ind with
  | _ l =>
    unfold inducedPi1Map inducedLoopMap
    apply Quot.sound
    -- congrArg id l ≈ l
    exact rweqProp_of_rweq (rweq_of_eq (Path.congrArg_id l))

/-- Path witness that the induced π₁ map preserves identities. -/
noncomputable def inducedPi1Map_id_path (a : A) :
    Path (inducedPi1Map (id : A → A) a) id :=
  Path.stepChain (inducedPi1Map_id a)

/-- Induced map respects composition. -/
theorem inducedPi1Map_comp (f : A → B) (g : B → E) (a : A) :
    inducedPi1Map (g ∘ f) a = inducedPi1Map g (f a) ∘ inducedPi1Map f a := by
  funext α
  induction α using Quot.ind with
  | _ l =>
    unfold inducedPi1Map inducedLoopMap Function.comp
    apply Quot.sound
    -- congrArg (g ∘ f) l ≈ congrArg g (congrArg f l)
    exact rweqProp_of_rweq (rweq_of_eq (Path.congrArg_comp g f l))

/-- Path witness that the induced π₁ map respects composition. -/
noncomputable def inducedPi1Map_comp_path (f : A → B) (g : B → E) (a : A) :
    Path (inducedPi1Map (g ∘ f) a) (inducedPi1Map g (f a) ∘ inducedPi1Map f a) :=
  Path.stepChain (inducedPi1Map_comp f g a)

/-! ## Long Exact Sequence Preview

The full long exact sequence of homotopy groups is:

  ... → π_n(F) → π_n(E) → π_n(B) → π_{n-1}(F) → ... → π_1(B) → π_0(F) → π_0(E) → π_0(B)

Key exactness properties:
1. At π_n(E): im(incl_*) = ker(proj_*)
2. At π_n(B): im(proj_*) = ker(∂)
3. At π_{n-1}(F): im(∂) = ker(incl_*)

For computational paths, we establish these for n = 1.
-/

/-- Image of a map on π₁ (as a predicate). -/
noncomputable def imageOnPi1 (f : A → B) (a : A) : π₁(B, f a) → Prop :=
  fun β => ∃ α, inducedPi1Map f a α = β

/-- Kernel of a map on π₁ (elements mapping to identity). -/
noncomputable def kernelOnPi1 (f : A → B) (a : A) : π₁(A, a) → Prop :=
  fun α => inducedPi1Map f a α = Quot.mk _ (Path.refl (f a))

/-! ## The Exact Sequence at the π₁ Level

`HigherHomotopy.PiN` is a one-point type for `n = 0` and `n ≥ 3`, and `π₂` has one
element too, so we do not write down the sequence above π₁. Below are the maps
π₁(F) → π₁(E) → π₁(B) → F with exactness at the two middle terms.
-/

/-- Structure capturing exactness at a point in the sequence.
    Exactness at X means: im(f) = ker(g). -/
structure ExactAt {X Y Z : Type u} (f : X → Y) (g : Y → Z) (z₀ : Z) where
  /-- Image is contained in kernel. -/
  im_subset_ker : ∀ x, Path (g (f x)) z₀
  /-- Kernel is contained in image. -/
  ker_subset_im : ∀ y, Path (g y) z₀ → Σ x, Path (f x) y

/-- Induced maps on `PiN` for a function.  For `n = 1` this is `inducedPi1Map`.  In the
    other degrees it is the constant map at the identity, which is the only map because
    `PiN n` has one element there (`HigherHomotopy.piTwo_eq_id` for `n = 2`). -/
noncomputable def inducedPiNMap (n : Nat) (f : A → B) (a : A) :
    HigherHomotopy.PiN n A a → HigherHomotopy.PiN n B (f a) := by
  cases n with
  | zero =>
      intro _
      exact ULift.up PUnit.unit
  | succ n =>
      cases n with
      | zero =>
          intro α
          exact ULift.up (inducedPi1Map f a α.down)
      | succ n =>
          cases n with
          | zero =>
              intro _
              exact PiTwo.id (A := B) (a := f a)
          | succ n =>
              intro _
              exact ULift.up PUnit.unit

/-- The exact sequence at the π₁ level for a type family fibration:
    π₁(F) →i* π₁(E) →p* π₁(B) →∂ F, exact at π₁(E) and at π₁(B).
    The last map lands in the fiber, which is a pointed set and not a group. -/
structure LongExactSequencePi1 {P : B → Type u} (b : B) (x₀ : P b) where
  /-- The induced map i_* : π₁(F) → π₁(E). -/
  incl_star : π₁(P b, x₀) → π₁(Total P, ⟨b, x₀⟩)
  /-- The induced map p_* : π₁(E) → π₁(B). -/
  proj_star : π₁(Total P, ⟨b, x₀⟩) → π₁(B, b)
  /-- The connecting map ∂ : π₁(B) → P(b). -/
  boundary : π₁(B, b) → P b
  /-- First half of exactness at π₁(E): im(incl_*) ⊆ ker(proj_*). -/
  exact_at_E : ∀ α : π₁(P b, x₀),
    proj_star (incl_star α) = Quot.mk _ (Path.refl b)
  /-- First half of exactness at π₁(B): im(proj_*) ⊆ ker(∂). -/
  exact_at_B : ∀ β : π₁(Total P, ⟨b, x₀⟩),
    boundary (proj_star β) = x₀
  /-- Second half of exactness at π₁(E): ker(proj_*) ⊆ im(incl_*). -/
  ker_sub_im_E : ∀ β : π₁(Total P, ⟨b, x₀⟩),
    proj_star β = Quot.mk _ (Path.refl b) → ∃ α, incl_star α = β
  /-- Second half of exactness at π₁(B): ker(∂) ⊆ im(proj_*). -/
  ker_sub_im_B : ∀ γ : π₁(B, b), boundary γ = x₀ → ∃ β, proj_star β = γ

/-- A loop in the base that fixes `x₀` lifts to a loop in the total space: follow the
lift of the loop and close it up in the fiber. -/
noncomputable def liftLoop {P : B → Type u} {b : B} {x₀ : P b} (l : LoopSpace B b)
    (h : connectingMap₁ b x₀ l = x₀) : LoopSpace (Total P) ⟨b, x₀⟩ :=
  Path.trans (liftPath l x₀)
    (Path.stepChain (_root_.congrArg (fun x => (⟨b, x⟩ : Total P)) h))

/-- The lifted loop projects to the class of the loop one started with. -/
theorem inducedPi1Map_liftLoop {P : B → Type u} {b : B} {x₀ : P b} (l : LoopSpace B b)
    (h : connectingMap₁ b x₀ l = x₀) :
    inducedPi1Map Total.proj ⟨b, x₀⟩ (Quot.mk _ (liftLoop l h)) = (Quot.mk _ l : π₁(B, b)) :=
  Quot.sound (QuotientPathInduction.rweq_total _ _)

/-- Construct the long exact sequence for a type family.
    The construction uses the induced maps on π₁ and the connecting map. -/
noncomputable def longExactSequence {P : B → Type u} (b : B) (x₀ : P b) :
    LongExactSequencePi1 b x₀ where
  incl_star := fun α =>
    -- For α : π₁(P b, x₀), we embed it as a loop in Σ P at ⟨b, x₀⟩
    -- The fiber P b embeds into Total P via x ↦ ⟨b, x⟩
    Quot.lift
      (fun l => Quot.mk _ (Path.congrArg (fun x => (⟨b, x⟩ : Total P)) l))
      (fun _ _ h => Quot.sound (rweqProp_of_rweq (rweq_context_map_of_rweq ⟨fun x => (⟨b,
        x⟩ : Total P)⟩ h)))
      α
  proj_star := fun β =>
    -- For β : π₁(Total P, ⟨b, x₀⟩), project to a loop in B
    -- This is the induced map on π₁
    inducedPi1Map Total.proj ⟨b, x₀⟩ β
  boundary := connectingMapPi1 b x₀
  exact_at_E := fun α => by
    -- proj_star ∘ incl_star maps loops in fiber to constant loops in base
    induction α using Quot.ind with
    | _ l =>
      -- congrArg proj (congrArg (⟨b, ·⟩) l) = refl b
      -- because proj ∘ (fun x => ⟨b, x⟩) = const b
      simp only [inducedPi1Map, inducedLoopMap]
      apply Quot.sound
      -- First use congrArg_comp: congrArg (proj ∘ (⟨b,·⟩)) l = congrArg proj (congrArg (⟨b,·⟩) l)
      -- So symm gives: congrArg proj (congrArg (⟨b,·⟩) l) = congrArg (proj ∘ (⟨b,·⟩)) l
      -- And proj ∘ (fun x => ⟨b, x⟩) = const b
      -- Finally, rweq_congrArg_const gives the result
      apply rweqProp_of_rweq
      apply rweq_trans (rweq_symm (rweq_of_eq (Path.congrArg_comp Total.proj (fun x => ⟨b, x⟩) l)))
      exact rweq_congrArg_const b l
  exact_at_B := fun β => by
    -- boundary ∘ proj_star = transport ∘ proj
    -- For a loop l in Total P at ⟨b, x₀⟩, transport along proj(l) gives x₀
    induction β using Quot.ind with
    | _ l =>
      simp only [connectingMapPi1, inducedPi1Map, inducedLoopMap]
      -- l : Path ⟨b, x₀⟩ ⟨b, x₀⟩ in Total P = Σ P
      -- We need: transport (congrArg Total.proj l) x₀ = x₀
      --
      -- By sigma type path characterization:
      -- - sigmaFst l : Path b b (the base path)
      -- - sigmaSnd l : Path (transport (sigmaFst l) x₀) x₀ (the fiber path)
      --
      -- Since Total.proj = Sigma.fst, we have congrArg Total.proj l = sigmaFst l
      -- Thus: transport (congrArg Total.proj l) x₀ = transport (sigmaFst l) x₀
      -- And (sigmaSnd l).toEq proves: transport (sigmaFst l) x₀ = x₀
      exact (sigmaSnd l).toEq
  ker_sub_im_E := fun β _ =>
    -- π₁(E) has one element, the class of the constant loop, and it comes from the fiber
    ⟨Quot.mk _ (Path.refl x₀), (PiOne.eq_id _).trans (PiOne.eq_id β).symm⟩
  ker_sub_im_B := fun γ h => by
    induction γ using Quot.ind with
    | _ l => exact ⟨Quot.mk _ (liftLoop l h), inducedPi1Map_liftLoop l h⟩

/-! ## The low-degree π₀ tail

The fibration sequence does not stop at `π₁(B)`.  For a type family it
continues

`π₁(B,b) → π₀(P b) → π₀(Total P) → π₀(B)`.

The structure below packages these three maps with exactness of pointed sets at
`π₀(P b)` and at `π₀(Total P)`: each image is the preimage of the base component under
the next map.
-/

/-- The connecting map with codomain the path-component quotient. -/
noncomputable def boundaryPi0 {P : B → Type u} (b : B) (x₀ : P b) :
    π₁(B, b) → _root_.ComputationalPaths.Pi0 (P b) :=
  fun α => _root_.ComputationalPaths.Pi0.mk (connectingMapPi1 b x₀ α)

/-- Map on components induced by the inclusion of the fiber. -/
noncomputable def fiberPi0ToTotalPi0 {P : B → Type u} (b : B) :
    _root_.ComputationalPaths.Pi0 (P b) →
      _root_.ComputationalPaths.Pi0 (Total P) :=
  _root_.ComputationalPaths.Pi0.map (fun x => (⟨b, x⟩ : Total P))

/-- Map on components induced by the total-space projection. -/
noncomputable def totalPi0ToBasePi0 {P : B → Type u} :
    _root_.ComputationalPaths.Pi0 (Total P) →
      _root_.ComputationalPaths.Pi0 B :=
  _root_.ComputationalPaths.Pi0.map (@Total.proj B P)

/-- Projecting a fiber component after including it gives the base component. -/
theorem totalPi0ToBasePi0_fiberPi0ToTotalPi0
    {P : B → Type u} (b : B)
    (x : _root_.ComputationalPaths.Pi0 (P b)) :
    totalPi0ToBasePi0 (P := P) (fiberPi0ToTotalPi0 (P := P) b x) =
      _root_.ComputationalPaths.Pi0.mk b := by
  obtain ⟨point, rfl⟩ := _root_.ComputationalPaths.Pi0.surjective x
  rfl

/-- A boundary component becomes the base total-space component after fiber
inclusion.  The witness is the reverse of the lifted base loop. -/
theorem fiberPi0ToTotalPi0_boundaryPi0
    {P : B → Type u} (b : B) (x₀ : P b) (α : π₁(B, b)) :
    fiberPi0ToTotalPi0 (P := P) b (boundaryPi0 b x₀ α) =
      _root_.ComputationalPaths.Pi0.mk (⟨b, x₀⟩ : Total P) := by
  induction α using Quot.ind with
  | _ loop =>
      change
       _root_.ComputationalPaths.Pi0.mk
           (⟨b, Path.transport loop x₀⟩ : Total P) =
         _root_.ComputationalPaths.Pi0.mk (⟨b, x₀⟩ : Total P)
      exact
       _root_.ComputationalPaths.Pi0.mk_eq_of_path
         (Path.symm (liftPath loop x₀))

/-- A component of the fiber that goes to the base component of the total space comes
from a loop in the base. -/
theorem boundaryPi0_surjective_onto_kernel
    {P : B → Type u} (b : B) (x₀ : P b) (x : _root_.ComputationalPaths.Pi0 (P b))
    (h : fiberPi0ToTotalPi0 (P := P) b x =
      _root_.ComputationalPaths.Pi0.mk (⟨b, x₀⟩ : Total P)) :
    ∃ α, boundaryPi0 b x₀ α = x := by
  obtain ⟨y, rfl⟩ := _root_.ComputationalPaths.Pi0.surjective x
  have h' : (⟨b, y⟩ : Total P) = ⟨b, x₀⟩ := _root_.ComputationalPaths.Pi0.mk_injective h
  -- the equality of pairs is a loop `l` at `b` with `transport l x₀ = y`
  refine ⟨Quot.mk _ (sigmaFst (Path.stepChain h'.symm)), ?_⟩
  exact _root_.congrArg _root_.ComputationalPaths.Pi0.mk
    (sigmaSnd (Path.stepChain h'.symm)).toEq

/-- A component of the total space that lies over the component of `b` comes from the
fiber over `b`. -/
theorem fiberPi0ToTotalPi0_surjective_onto_kernel
    {P : B → Type u} (b : B) (e : _root_.ComputationalPaths.Pi0 (Total P))
    (h : totalPi0ToBasePi0 (P := P) e = _root_.ComputationalPaths.Pi0.mk b) :
    ∃ x, fiberPi0ToTotalPi0 (P := P) b x = e := by
  obtain ⟨⟨b', y⟩, rfl⟩ := _root_.ComputationalPaths.Pi0.surjective e
  have h' : b' = b := _root_.ComputationalPaths.Pi0.mk_injective h
  subst h'
  exact ⟨_root_.ComputationalPaths.Pi0.mk y, rfl⟩

/-- The low-degree tail of the fibration sequence, with exactness at `π₀(F)` and
`π₀(E)`. -/
structure LowDegreeFibrationSequence {P : B → Type u} (b : B) (x₀ : P b) where
  /-- `π₁(B,b) → π₀(F)`. -/
  boundary₀ : π₁(B, b) → _root_.ComputationalPaths.Pi0 (P b)
  /-- `π₀(F) → π₀(E)`. -/
  incl₀ :
    _root_.ComputationalPaths.Pi0 (P b) →
      _root_.ComputationalPaths.Pi0 (Total P)
  /-- `π₀(E) → π₀(B)`. -/
  proj₀ :
    _root_.ComputationalPaths.Pi0 (Total P) →
      _root_.ComputationalPaths.Pi0 B
  /-- First half of exactness at `π₀(F)`: `incl₀ ∘ boundary₀` is constant at the chosen
  component. -/
  incl_boundary₀ :
    ∀ α, incl₀ (boundary₀ α) =
      _root_.ComputationalPaths.Pi0.mk (⟨b, x₀⟩ : Total P)
  /-- First half of exactness at `π₀(E)`: `proj₀ ∘ incl₀` is constant at the base
  component. -/
  proj_incl₀ :
    ∀ x, proj₀ (incl₀ x) = _root_.ComputationalPaths.Pi0.mk b
  /-- Second half of exactness at `π₀(F)`. -/
  ker_incl₀ :
    ∀ x, incl₀ x = _root_.ComputationalPaths.Pi0.mk (⟨b, x₀⟩ : Total P) →
      ∃ α, boundary₀ α = x
  /-- Second half of exactness at `π₀(E)`. -/
  ker_proj₀ :
    ∀ e, proj₀ e = _root_.ComputationalPaths.Pi0.mk b → ∃ x, incl₀ x = e

/-- The low-degree tail for any type-family fibration. -/
noncomputable def lowDegreeFibrationSequence
    {P : B → Type u} (b : B) (x₀ : P b) :
    LowDegreeFibrationSequence b x₀ where
  boundary₀ := boundaryPi0 b x₀
  incl₀ := fiberPi0ToTotalPi0 b
  proj₀ := totalPi0ToBasePi0
  incl_boundary₀ := fiberPi0ToTotalPi0_boundaryPi0 b x₀
  proj_incl₀ := totalPi0ToBasePi0_fiberPi0ToTotalPi0 b
  ker_incl₀ := boundaryPi0_surjective_onto_kernel b x₀
  ker_proj₀ := fiberPi0ToTotalPi0_surjective_onto_kernel b

/-- The composite `p_* ∘ i_*` in the exact sequence is trivial.  This is the inclusion
im ⊆ ker at π₁(E); the other half is the field `ker_sub_im_E`. -/
theorem les_composition_trivial {P : B → Type u} (b : B) (x₀ : P b)
    (les : LongExactSequencePi1 (P := P) b x₀) :
    ∀ α : π₁(P b, x₀), les.proj_star (les.incl_star α) = Quot.mk _ (Path.refl b) :=
  les.exact_at_E

/-! ## Ex-spaces

Spaces over and under a base `B`, and the maps that respect both structure maps.  The base
`B` itself is a zero object. -/

/-- An ex-space over `B`: a space with a projection to `B` and a section of it. -/
structure ExSpace (B : Type u) where
  /-- The total space. -/
  total : Type u
  /-- The projection. -/
  proj : total → B
  /-- The section. -/
  section_ : B → total
  /-- The section is a section of the projection. -/
  section_proj : ∀ b, proj (section_ b) = b

/-- The trivial ex-space: `B` itself. -/
def trivialExSpace (B : Type u) : ExSpace B where
  total := B
  proj b := b
  section_ b := b
  section_proj _ := rfl

/-- The fiber of an ex-space over a point. -/
noncomputable def ExSpace.fiber {B : Type u} (X : ExSpace B) (b : B) : Type u :=
  Fiber X.proj b

/-- The section lands in the fiber. -/
noncomputable def ExSpace.sectionInFiber {B : Type u} (X : ExSpace B) (b : B) : X.fiber b :=
  Fiber.mk (X.section_ b) (Path.stepChain (X.section_proj b))

/-- A map of ex-spaces over the same base. -/
structure ExMap {B : Type u} (X Y : ExSpace B) where
  /-- The map of total spaces. -/
  toFun : X.total → Y.total
  /-- It commutes with the projections. -/
  proj_comm : ∀ x, Y.proj (toFun x) = X.proj x
  /-- It commutes with the sections. -/
  section_comm : ∀ b, toFun (X.section_ b) = Y.section_ b

/-- Two maps of ex-spaces with the same map of total spaces are equal. -/
theorem ExMap.ext {B : Type u} {X Y : ExSpace B} {f g : ExMap X Y} (h : f.toFun = g.toFun) :
    f = g := by
  cases f
  cases g
  cases h
  rfl

/-- The identity map of an ex-space. -/
def ExMap.id {B : Type u} (X : ExSpace B) : ExMap X X where
  toFun x := x
  proj_comm _ := rfl
  section_comm _ := rfl

/-- The composite `g ∘ f` of maps of ex-spaces. -/
def ExMap.comp {B : Type u} {X Y Z : ExSpace B} (g : ExMap Y Z) (f : ExMap X Y) : ExMap X Z where
  toFun x := g.toFun (f.toFun x)
  proj_comm x := (g.proj_comm _).trans (f.proj_comm x)
  section_comm b := (_root_.congrArg g.toFun (f.section_comm b)).trans (g.section_comm b)

theorem ExMap.comp_assoc {B : Type u} {W X Y Z : ExSpace B} (h : ExMap Y Z) (g : ExMap X Y)
    (f : ExMap W X) : (h.comp g).comp f = h.comp (g.comp f) :=
  ExMap.ext rfl

theorem ExMap.id_comp {B : Type u} {X Y : ExSpace B} (f : ExMap X Y) :
    (ExMap.id Y).comp f = f :=
  ExMap.ext rfl

theorem ExMap.comp_id {B : Type u} {X Y : ExSpace B} (f : ExMap X Y) :
    f.comp (ExMap.id X) = f :=
  ExMap.ext rfl

/-- The trivial ex-space is initial: the section is the only map out of it. -/
theorem trivialExSpace_initial {B : Type u} (X : ExSpace B) :
    ∃ f : ExMap (trivialExSpace B) X, f.toFun = X.section_ ∧ ∀ g, g = f :=
  ⟨⟨X.section_, X.section_proj, fun _ => rfl⟩, rfl,
    fun g => ExMap.ext (funext g.section_comm)⟩

/-- The trivial ex-space is terminal: the projection is the only map into it. -/
theorem trivialExSpace_terminal {B : Type u} (X : ExSpace B) :
    ∃ f : ExMap X (trivialExSpace B), f.toFun = X.proj ∧ ∀ g, g = f :=
  ⟨⟨X.proj, fun _ => rfl, X.section_proj⟩, rfl,
    fun g => ExMap.ext (funext g.proj_comm)⟩

/-- The product `B × F` with the section `b ↦ (b, e)`. -/
def prodExSpace (B : Type u) {F : Type u} (e : F) : ExSpace B where
  total := B × F
  proj := Prod.fst
  section_ b := (b, e)
  section_proj _ := rfl

/-- The map `(b, x) ↦ (b, e)` of the product ex-space to itself. -/
def prodExSpaceCollapse (B : Type u) {F : Type u} (e : F) :
    ExMap (prodExSpace B e) (prodExSpace B e) where
  toFun p := (p.1, e)
  proj_comm _ := rfl
  section_comm _ := rfl

/-- If `B` has a point and `F` has a point other than `e`, the collapse isn't the identity. -/
theorem prodExSpaceCollapse_ne_id {B F : Type u} (b : B) {e e' : F} (h : e' ≠ e) :
    prodExSpaceCollapse B e ≠ ExMap.id (prodExSpace B e) := fun hc =>
  h (_root_.congrArg (fun f => (f.toFun (b, e')).2) hc).symm

/-! ## Summary

This module establishes fibration theory for computational paths:

1. **Fibers**: The fiber of f : A → B over b is {a : A | f a = b}

2. **Type families as fibrations**: P : B → Type gives fibration Total P → B

3. **Fiber sequences**: F → E → B with F = Fiber(E → B)

4. **Path lifting**: Paths in B lift to Total P

5. **Connecting map**: ∂ : π₁(B) → P(b) via transport

6. **Exactness**: Canonical fiber sequences are exact

7. **Induced maps**: f : A → B induces f_* : π₁(A) → π₁(B)

8. **Exact sequence**: π₁(F) → π₁(E) → π₁(B) → π₀(F) → π₀(E) → π₀(B),
   exact at the four middle terms.  The homotopy groups above π₁ are not included.

9. **Ex-spaces**: spaces over and under `B`, and their maps
-/

end Fibration
end Path
end ComputationalPaths
