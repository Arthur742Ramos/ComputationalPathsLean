/-
# Fibration Theory via Computational Paths

Fibers of a map, transport between them, lifting of paths, fiber sequences and maps over
a base.  All constructions use the core Path/Step/trans/symm/congrArg/transport API.

Lifting here means lifting of end points.  A `Path` contains a proof that its ends are
equal, so every map has a `PathLifting` (`trivialLifting`), and all of them have the same end
points (`liftedFiber_eq`).  The traces of the lifted paths are neither unique nor compared
with the path in the base; a path in the base can have a trace that no path above it projects
to (`exists_trace_without_lift`).  `Fibration` therefore asks nothing of the map.  The long exact sequence of homotopy groups isn't treated here.
-/

import ComputationalPaths.Path.Basic

namespace ComputationalPaths
namespace Path
namespace FibrationPaths

universe u v w

variable {A : Type u} {B : Type v} {C : Type w}

/-! ## Fibration structure -/

/-- A map p : E → B, given by its total space and projection.  No lifting structure is
part of the record, because every map lifts paths here; see `trivialLifting`. -/
structure Fibration (B : Type v) where
  total : Type v
  proj : total → B

/-- The fiber over a point b. -/
noncomputable def Fiber (fib : Fibration B) (b : B) : Type v :=
  { e : fib.total // fib.proj e = b }

/-- Inclusion of a fiber element into the total space. -/
noncomputable def Fiber.incl {fib : Fibration B} {b : B} (x : Fiber fib b) : fib.total :=
  x.val

/-- The projection of a fiber element equals the base point. -/
theorem Fiber.proj_eq {fib : Fibration B} {b : B} (x : Fiber fib b) :
    fib.proj x.val = b :=
  x.property

/-! ## Fiber transport along paths -/

/-- Transport in the fiber along a path in the base. -/
noncomputable def fiberTransport {fib : Fibration B} {b₁ b₂ : B}
    (p : Path b₁ b₂) (x : Fiber fib b₁) : Fiber fib b₂ :=
  ⟨x.val, x.property.trans p.toEq⟩

/-- Transport along refl is identity. -/
theorem fiberTransport_refl {fib : Fibration B} {b : B}
    (x : Fiber fib b) : fiberTransport (Path.refl b) x = x := by
  simp [fiberTransport]
  exact Subtype.ext rfl

/-- Transport preserves the underlying total space element. -/
theorem fiberTransport_val {fib : Fibration B} {b₁ b₂ : B}
    (p : Path b₁ b₂) (x : Fiber fib b₁) :
    (fiberTransport p x).val = x.val := rfl

/-- Transport along trans composes. -/
theorem fiberTransport_trans {fib : Fibration B} {b₁ b₂ b₃ : B}
    (p : Path b₁ b₂) (q : Path b₂ b₃) (x : Fiber fib b₁) :
    fiberTransport (Path.trans p q) x = fiberTransport q (fiberTransport p x) := by
  exact Subtype.ext rfl

/-- Transport along symm inverts. -/
theorem fiberTransport_symm {fib : Fibration B} {b₁ b₂ : B}
    (p : Path b₁ b₂) (x : Fiber fib b₁) :
    fiberTransport (Path.symm p) (fiberTransport p x) = x := by
  exact Subtype.ext rfl

/-! ## Dependent fibration from a type family -/

/-- Every type family gives a fibration via Sigma. -/
noncomputable def familyFibration (F : B → Type v) : Fibration B where
  total := Σ b, F b
  proj := Sigma.fst

/-- Construct a fiber element from a family element. -/
noncomputable def familyFiber_mk (F : B → Type v) {b : B} (x : F b) :
    Fiber (familyFibration F) b :=
  ⟨⟨b, x⟩, rfl⟩

/-- The fiber of a family fibration over b is F b. -/
noncomputable def familyFiber_proj (F : B → Type v) {b : B}
    (x : Fiber (familyFibration F) b) : F b := by
  have h : x.val.fst = b := x.property
  exact h ▸ x.val.snd

/-! ## Fiber sequence -/

/-- A fiber sequence F → E → B: `incl` is injective and its image is the fiber of `proj`
over the basepoint. -/
structure FiberSeq (B E F : Type v) where
  proj : E → B
  incl : F → E
  basepoint : B
  fiberOver : ∀ x : F, proj (incl x) = basepoint
  /-- Different points of `F` are different in `E`. -/
  incl_injective : ∀ x y : F, incl x = incl y → x = y
  /-- Every point over the basepoint comes from `F`. -/
  fiber_sub_image : ∀ e : E, proj e = basepoint → ∃ x : F, incl x = e

/-- The fiber sequence of a map at a point of the base. -/
noncomputable def fiberSeqOf (fib : Fibration B) (b : B) :
    FiberSeq B fib.total (Fiber fib b) where
  proj := fib.proj
  incl := Fiber.incl
  basepoint := b
  fiberOver := Fiber.proj_eq
  incl_injective := fun _ _ h => Subtype.ext h
  fiber_sub_image := fun e h => ⟨⟨e, h⟩, rfl⟩

/-- The empty type is the fiber only where no point lies over the basepoint. -/
theorem fiberSeq_empty {B E : Type} (fs : FiberSeq B E Empty) (e : E) :
    fs.proj e ≠ fs.basepoint := by
  intro h
  obtain ⟨x, _⟩ := fs.fiber_sub_image e h
  exact x.elim

/-- The inclusion of a fiber sequence maps into the fiber over the basepoint. -/
theorem fiberSeq_incl_proj {B E F : Type v} (fs : FiberSeq B E F) (x : F) :
    fs.proj (fs.incl x) = fs.basepoint :=
  fs.fiberOver x

/-- Path from proj ∘ incl to the basepoint. -/
noncomputable def fiberSeq_proj_incl_path {B E F : Type v} (fs : FiberSeq B E F) (x : F) :
    Path (fs.proj (fs.incl x)) fs.basepoint :=
  Path.mk [Step.mk _ _ (fs.fiberOver x)] (fs.fiberOver x)

/-! ## Lifting of paths -/

/-- Lifting of end points for a map: for a path in the base and a point over its start, a
point `lift` over its end, and a path to it in the total space.

`liftPath` isn't required to project to the given path: its image under `fib.proj` has the
same ends, but may have another trace.  For the map `Unit → Unit`, the empty path and any
other path can be chosen as `liftPath`.  Asking for the projection would exclude most maps,
see `exists_trace_without_lift`. -/
structure PathLifting (fib : Fibration B) where
  lift : {b₁ b₂ : B} → Path b₁ b₂ → Fiber fib b₁ → fib.total
  /-- A path from the given point to `lift`.  Its trace isn't compared with that of `p`. -/
  liftPath : {b₁ b₂ : B} → (p : Path b₁ b₂) → (x : Fiber fib b₁) → Path x.val (lift p x)
  covers : {b₁ b₂ : B} → (p : Path b₁ b₂) → (x : Fiber fib b₁) →
    fib.proj (lift p x) = b₂

/-- The lifted endpoint lies in the target fiber. -/
noncomputable def liftedFiber {fib : Fibration B} (pl : PathLifting fib)
    {b₁ b₂ : B} (p : Path b₁ b₂) (x : Fiber fib b₁) :
    Fiber fib b₂ :=
  ⟨pl.lift p x, pl.covers p x⟩

/-- Trivial lifting: using fiber transport. -/
noncomputable def trivialLifting (fib : Fibration B) : PathLifting fib where
  lift := fun p x => (fiberTransport p x).val
  liftPath := fun _ x => Path.refl x.val
  covers := fun p x => (fiberTransport p x).property

/-- The trivial lifting agrees with fiber transport. -/
theorem trivialLifting_eq (fib : Fibration B) {b₁ b₂ : B}
    (p : Path b₁ b₂) (x : Fiber fib b₁) :
    liftedFiber (trivialLifting fib) p x = fiberTransport p x := by
  exact Subtype.ext rfl

/-- End points of lifts are unique: the end point of any path lifting is the transported
point.  This says nothing about the trace of `liftPath`. -/
theorem liftedFiber_eq {fib : Fibration B} (pl : PathLifting fib) {b₁ b₂ : B}
    (p : Path b₁ b₂) (x : Fiber fib b₁) :
    liftedFiber pl p x = fiberTransport p x :=
  Subtype.ext (pl.liftPath p x).toEq.symm

/-- Lifting of traces fails in general: for the map `Unit → Bool` with value `true`, there is
a path at `true` that isn't the image of any path in `Unit`.  Its trace has a step at
`false`, which isn't in the image of the map. -/
theorem exists_trace_without_lift :
    ∃ p : Path true true, ∀ q : Path () (), Path.congrArg (fun _ : Unit => true) q ≠ p := by
  refine ⟨Path.mk [Step.mk false false rfl] rfl, fun q h => ?_⟩
  have hs := _root_.congrArg (fun r : Path true true => r.steps.map Step.src) h
  obtain ⟨s, e⟩ := q
  cases s with
  | nil => simp [Path.congrArg] at hs
  | cons a t => simp [Path.congrArg] at hs

/-! ## The connecting map -/

/-- The connecting map δ : Ω(B, b) → Fiber sends a loop to transport around it.  Transport
doesn't move points of the total space, so the value is always `x₀`
(`connectingMap_eq`). -/
noncomputable def connectingMap {fib : Fibration B} {b : B}
    (x₀ : Fiber fib b) (l : Path b b) : Fiber fib b :=
  fiberTransport l x₀

/-- The connecting map is constant at `x₀`. -/
theorem connectingMap_eq {fib : Fibration B} {b : B}
    (x₀ : Fiber fib b) (l : Path b b) : connectingMap x₀ l = x₀ :=
  Subtype.ext rfl

/-- The connecting map sends the identity loop to the basepoint fiber element. -/
theorem connectingMap_refl {fib : Fibration B} {b : B}
    (x₀ : Fiber fib b) :
    connectingMap x₀ (Path.refl b) = x₀ := by
  exact fiberTransport_refl x₀

/-- The connecting map respects loop composition. -/
theorem connectingMap_trans {fib : Fibration B} {b : B}
    (x₀ : Fiber fib b) (l₁ l₂ : Path b b) :
    connectingMap x₀ (Path.trans l₁ l₂) =
      connectingMap (connectingMap x₀ l₁) l₂ := by
  exact fiberTransport_trans l₁ l₂ x₀

/-- The connecting map respects loop inverse. -/
theorem connectingMap_symm {fib : Fibration B} {b : B}
    (x₀ : Fiber fib b) (l : Path b b) :
    connectingMap (connectingMap x₀ l) (Path.symm l) = x₀ := by
  exact fiberTransport_symm l x₀

/-! ## Pullback fibration -/

/-- Pullback of a fibration along a map. -/
noncomputable def pullbackFib (fib : Fibration B) (f : B → B) : Fibration B where
  total := { p : B × fib.total // fib.proj p.2 = f p.1 }
  proj := fun p => p.val.1

/-! ## Path-space fibration -/

/-- The path-space fibration: total space is paths from a fixed basepoint. -/
noncomputable def pathSpaceFib (b₀ : B) : Fibration B where
  total := Σ b, Path b₀ b
  proj := Sigma.fst

/-- The path-space fibration base point. -/
noncomputable def pathSpaceFib_basepoint (b₀ : B) :
    Fiber (pathSpaceFib b₀) b₀ :=
  ⟨⟨b₀, Path.refl b₀⟩, rfl⟩

/-- The path-space fibration: fiber elements project correctly. -/
theorem pathSpaceFib_fiber_proj (b₀ b : B)
    (x : Fiber (pathSpaceFib b₀) b) :
    x.val.fst = b :=
  x.property

/-! ## Functoriality of fibrations -/

/-- A map of fibrations. -/
structure FibMap (fib₁ fib₂ : Fibration B) where
  totalMap : fib₁.total → fib₂.total
  commutes : ∀ e, fib₂.proj (totalMap e) = fib₁.proj e

/-- A fibration map sends fibers to fibers. -/
noncomputable def FibMap.fiberMap {fib₁ fib₂ : Fibration B} (fm : FibMap fib₁ fib₂)
    {b : B} (x : Fiber fib₁ b) : Fiber fib₂ b :=
  ⟨fm.totalMap x.val, (fm.commutes x.val).trans x.property⟩

/-- The identity fibration map. -/
noncomputable def FibMap.ident (fib : Fibration B) : FibMap fib fib where
  totalMap := fun x => x
  commutes := fun _ => rfl

/-- Identity fibration map preserves fiber elements. -/
theorem FibMap.ident_fiberMap {fib : Fibration B} {b : B}
    (x : Fiber fib b) :
    (FibMap.ident fib).fiberMap x = x := by
  exact Subtype.ext rfl

/-- Composition of fibration maps. -/
noncomputable def FibMap.comp {fib₁ fib₂ fib₃ : Fibration B}
    (g : FibMap fib₂ fib₃) (f : FibMap fib₁ fib₂) : FibMap fib₁ fib₃ where
  totalMap := g.totalMap ∘ f.totalMap
  commutes := fun e => (g.commutes (f.totalMap e)).trans (f.commutes e)

/-- Composition of fibration maps on fibers. -/
theorem FibMap.comp_fiberMap {fib₁ fib₂ fib₃ : Fibration B}
    (g : FibMap fib₂ fib₃) (f : FibMap fib₁ fib₂) {b : B}
    (x : Fiber fib₁ b) :
    (FibMap.comp g f).fiberMap x = g.fiberMap (f.fiberMap x) := by
  exact Subtype.ext rfl

/-- Fiber map preserves transport. -/
theorem FibMap.fiberMap_transport {fib₁ fib₂ : Fibration B}
    (fm : FibMap fib₁ fib₂) {b₁ b₂ : B} (p : Path b₁ b₂)
    (x : Fiber fib₁ b₁) :
    fm.fiberMap (fiberTransport p x) = fiberTransport p (fm.fiberMap x) := by
  exact Subtype.ext rfl

end FibrationPaths
end Path
end ComputationalPaths
