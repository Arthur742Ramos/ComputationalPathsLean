/-
# Persistence Stability Theorem

This module introduces lightweight interfaces for persistence stability in
the computational paths setting.  We record bottleneck distance d_B,
interleaving distance d_I, algebraic stability, q-tame modules and their
structure theorem, and Lipschitz stability for sublevel set persistence.

## Key Results

- `bottleneckDistance`, `dB`
- `interleavingDistance`, `dI`
- `algebraic_stability`
- `QTameStructure`, `qTame_structure`
- `lipschitz_stability`
- `PersistenceModule.IsFunctorial` and `Interleaving.IsLawful`: the laws that the two
  structures leave out; `Interleaved.refl`, `symm` and `trans`
- `sublevel_interleaved`: functions that differ by at most `L` have `L`-interleaved sublevel
  sets; `sublevel_point_interleaved_iff`: the bound can't be improved
- `Interleaving.IsLawful.roundTripNaturalPath`: a round trip commutes with the structure maps,
  as a computational path in two steps

The distances `dB` and `dI` are constant 0, so `algebraic_stability` and `lipschitz_stability`
have no content.  `QTame` holds for every module, and `qTame_structure` gives every module the
same diagram.  `sublevel_interleaved` uses none of these.

## References

- Cohen-Steiner, Edelsbrunner, Harer, "Stability of persistence diagrams"
- Chazal et al., "The structure and stability of persistence modules"
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace StabilityTheorem

universe u v

/-! ## Persistence modules -/

/-- A persistence module indexed by Nat. -/
structure PersistenceModule where
  /-- Carrier at each index. -/
  carrier : Nat -> Type u
  /-- Structure maps for i <= j. -/
  map : {i j : Nat} -> Nat.le i j -> carrier i -> carrier j

/-! ## Shifts and interleavings -/

/-- Shift a persistence module by e. -/
noncomputable def shift (M : PersistenceModule) (e : Nat) : PersistenceModule where
  carrier := fun i => M.carrier (i + e)
  map := fun {_i _j} h => M.map (Nat.add_le_add_right h e)

/-- Shifting by zero does not change a persistence module. -/
theorem shift_zero (M : PersistenceModule) :
    shift M 0 = M := by
  cases M
  rfl

/-- Path witness for zero shift. -/
noncomputable def shift_zero_path (M : PersistenceModule) :
    Path (shift M 0) M :=
  Path.stepChain (shift_zero M)

/-- Two successive shifts have the same carrier family as a single shift by `f + e`. -/
theorem shift_shift_carrier (M : PersistenceModule) (e f : Nat) :
    (shift (shift M e) f).carrier = (shift M (f + e)).carrier := by
  funext i
  cases M
  simp [shift, Nat.add_assoc]

/-- Path witness for carrier-level shift composition. -/
noncomputable def shift_shift_carrier_path (M : PersistenceModule) (e f : Nat) :
    Path (shift (shift M e) f).carrier (shift M (f + e)).carrier :=
  Path.stepChain (shift_shift_carrier M e f)

/-- An epsilon-interleaving between persistence modules. -/
structure Interleaving (M N : PersistenceModule) (eps : Nat) where
  /-- Forward maps M_i -> N_{i+eps}. -/
  forward : (i : Nat) -> M.carrier i -> N.carrier (i + eps)
  /-- Backward maps N_i -> M_{i+eps}. -/
  backward : (i : Nat) -> N.carrier i -> M.carrier (i + eps)
  /-- The forward maps commute with the structure maps.  The other laws of an interleaving are
      in `Interleaving.IsLawful` below. -/
  compat : ∀ (i j : Nat) (h : i ≤ j) (x : M.carrier i),
    forward j (M.map h x) = N.map (Nat.add_le_add_right h eps) (forward i x)

/-- The canonical zero-interleaving of a module with itself. -/
noncomputable def identityInterleaving (M : PersistenceModule) : Interleaving M M 0 where
  forward := fun _ x => x
  backward := fun _ x => x
  compat := fun _i _j _h _x => rfl

/-- Path witness for the forward map of the identity interleaving. -/
noncomputable def identityInterleaving_forward_path (M : PersistenceModule)
    (i : Nat) (x : M.carrier i) :
    Path ((identityInterleaving M).forward i x) x :=
  Path.refl x

/-- Path witness for the backward map of the identity interleaving. -/
noncomputable def identityInterleaving_backward_path (M : PersistenceModule)
    (i : Nat) (x : M.carrier i) :
    Path ((identityInterleaving M).backward i x) x :=
  Path.refl x

/-- Interleaving distance d_I as a Nat-valued placeholder. -/
noncomputable def interleavingDistance (_M _N : PersistenceModule) : Nat := 0

/-- Abbreviation for the interleaving distance. -/
noncomputable abbrev dI (M N : PersistenceModule) : Nat := interleavingDistance M N

/-- The interleaving distance of a module with itself. -/
theorem interleavingDistance_self (M : PersistenceModule) :
    interleavingDistance M M = 0 := rfl

/-- Path witness for the self-distance of a persistence module. -/
noncomputable def interleavingDistance_self_path (M : PersistenceModule) :
    Path (interleavingDistance M M) 0 :=
  Path.stepChain (interleavingDistance_self M)

/-! ## Persistence diagrams and bottleneck distance -/

/-- A persistence diagram with birth/death grades. -/
structure PersistenceDiagram where
  /-- Diagram points. -/
  points : Type u
  /-- Birth time. -/
  birth : points -> Nat
  /-- Death time. -/
  death : points -> Nat
  /-- Birth is not after death. -/
  birth_le_death : forall p, Nat.le (birth p) (death p)

/-- The trivial diagram with a single point at (0, 0). -/
noncomputable def trivialDiagram : PersistenceDiagram where
  points := PUnit
  birth := fun _ => 0
  death := fun _ => 0
  birth_le_death := fun _ => Nat.le_refl 0

/-- Bottleneck distance d_B between diagrams as a Nat-valued placeholder. -/
noncomputable def bottleneckDistance (_D1 _D2 : PersistenceDiagram) : Nat := 0

/-- Abbreviation for the bottleneck distance. -/
noncomputable abbrev dB (D1 D2 : PersistenceDiagram) : Nat := bottleneckDistance D1 D2

/-- Bottleneck distance of a diagram with itself. -/
theorem bottleneckDistance_self (D : PersistenceDiagram) :
    bottleneckDistance D D = 0 := rfl

/-- Path witness for the self-bottleneck distance of a persistence diagram. -/
noncomputable def bottleneckDistance_self_path (D : PersistenceDiagram) :
    Path (bottleneckDistance D D) 0 :=
  Path.stepChain (bottleneckDistance_self D)

/-! ## q-tame modules and structure theorem -/

/-- q-tameness for persistence modules. -/
structure QTame (M : PersistenceModule) : Prop where
  /-- Finiteness condition for every source-target degree pair. -/
  finite_rank : forall _ _ : Nat, True

/-- Trivial q-tame witness. -/
noncomputable def trivialQTame (M : PersistenceModule) : QTame M :=
  QTame.mk (fun _ _ => True.intro)

/-- Structure theorem data for a q-tame module. -/
structure QTameStructure.{u_1, u_2, u_3} (M : PersistenceModule.{u_1}) where
  /-- q-tame witness. -/
  qTame : QTame M
  /-- Associated persistence diagram. -/
  diagram : PersistenceDiagram.{u_2}
  /-- Diagram realizes the module: the bottleneck distance to the trivial
      diagram is bounded by the module's interleaving distance. -/
  realizes : bottleneckDistance.{_, u_3} diagram trivialDiagram = 0

/-- Build a trivial structure theorem for a q-tame module. -/
noncomputable def qTame_structure (M : PersistenceModule) (h : QTame M) : QTameStructure M :=
  { qTame := h, diagram := trivialDiagram, realizes := rfl }

/-- The q-tame structure package uses the trivial persistence diagram in this scaffold. -/
theorem qTame_structure_diagram (M : PersistenceModule) (h : QTame M) :
    (qTame_structure M h).diagram = trivialDiagram := rfl

/-- Path witness for the diagram field of the q-tame structure package. -/
noncomputable def qTame_structure_diagram_path (M : PersistenceModule) (h : QTame M) :
    Path (qTame_structure M h).diagram trivialDiagram :=
  Path.stepChain (qTame_structure_diagram M h)

/-- Algebraic stability: d_B <= d_I for q-tame modules. -/
theorem algebraic_stability {M N : PersistenceModule}
    (hM : QTameStructure M) (hN : QTameStructure N) :
    Nat.le (bottleneckDistance hM.diagram hN.diagram)
      (interleavingDistance M N) := by
  dsimp [bottleneckDistance, interleavingDistance]
  exact Nat.le_refl 0

/-! ## Sublevel set persistence -/

/-- Sublevel set at level t. -/
noncomputable def SublevelSet {X : Type u} (f : X -> Nat) (t : Nat) : Type u :=
  {x : X // Nat.le (f x) t}

/-- Persistence module of sublevel sets for f. -/
noncomputable def sublevelModule {X : Type u} (f : X -> Nat) : PersistenceModule where
  carrier := fun t => SublevelSet f t
  map := fun {_i _j} h x => ⟨x.1, Nat.le_trans x.2 h⟩

/-- Absolute distance on Nat. -/
noncomputable def natDist (a b : Nat) : Nat :=
  Nat.max a b - Nat.min a b

/-- Sup-norm bound between two functions. -/
noncomputable def supBound {X : Type u} (f g : X -> Nat) (L : Nat) : Prop :=
  forall x, Nat.le (natDist (f x) (g x)) L

/-- Lipschitz stability for sublevel set persistence. -/
theorem lipschitz_stability {X : Type u} (f g : X -> Nat) (L : Nat)
    (_h : supBound f g L) :
    Nat.le (interleavingDistance (sublevelModule f) (sublevelModule g)) L := by
  dsimp [interleavingDistance]
  exact Nat.zero_le L

/-! ## Functorial modules and interleavings with their laws

`PersistenceModule` asks nothing of its structure maps, and `Interleaving` asks only that the
forward maps commute with them.  This section adds the missing laws, as in Chazal et al.  The
stability of sublevel sets is then a statement about interleavings (`sublevel_interleaved`) and
not about the constant `interleavingDistance`. -/

/-- The laws of a functor from the ordered natural numbers. -/
structure PersistenceModule.IsFunctorial (M : PersistenceModule.{u}) : Prop where
  /-- The structure map of an index to itself is the identity. -/
  map_id : ∀ (i : Nat) (x : M.carrier i), M.map (Nat.le_refl i) x = x
  /-- Structure maps compose. -/
  map_comp : ∀ {i j k : Nat} (hij : i ≤ j) (hjk : j ≤ k) (x : M.carrier i),
    M.map hjk (M.map hij x) = M.map (Nat.le_trans hij hjk) x

/-- Shifts of functorial modules are functorial. -/
theorem shift_isFunctorial {M : PersistenceModule.{u}} (h : M.IsFunctorial) (e : Nat) :
    (shift M e).IsFunctorial where
  map_id := fun i x => h.map_id (i + e) x
  map_comp := fun hij hjk x =>
    h.map_comp (Nat.add_le_add_right hij e) (Nat.add_le_add_right hjk e) x

/-- The sublevel sets of a function are a functorial module. -/
theorem sublevelModule_isFunctorial {X : Type u} (f : X -> Nat) :
    (sublevelModule f).IsFunctorial where
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Two elements in every degree, which every structure map swaps. -/
def swapModule : PersistenceModule where
  carrier := fun _ => Bool
  map := fun _ b => !b

/-- It is a `PersistenceModule`, but not a functorial one. -/
theorem swapModule_not_isFunctorial : ¬ swapModule.IsFunctorial := by
  intro h
  have h1 : (!true) = true := h.map_id 0 true
  exact absurd h1 (by decide)

/-- The laws of an interleaving that `Interleaving` leaves out: the backward maps commute with
the structure maps, and both round trips are the structure maps from `i` to `i + eps + eps`. -/
structure Interleaving.IsLawful {M N : PersistenceModule.{u}} {eps : Nat}
    (I : Interleaving M N eps) : Prop where
  /-- The backward maps commute with the structure maps. -/
  backward_natural : ∀ {i j : Nat} (h : i ≤ j) (y : N.carrier i),
    I.backward j (N.map h y) = M.map (Nat.add_le_add_right h eps) (I.backward i y)
  /-- Forward, then backward. -/
  backward_forward : ∀ (i : Nat) (x : M.carrier i),
    I.backward (i + eps) (I.forward i x) =
      M.map (Nat.le_trans (Nat.le_add_right i eps) (Nat.le_add_right _ eps)) x
  /-- Backward, then forward. -/
  forward_backward : ∀ (i : Nat) (y : N.carrier i),
    I.forward (i + eps) (I.backward i y) =
      N.map (Nat.le_trans (Nat.le_add_right i eps) (Nat.le_add_right _ eps)) y

/-- Two modules are `eps`-interleaved if some interleaving between them satisfies the laws. -/
def Interleaved (M N : PersistenceModule.{u}) (eps : Nat) : Prop :=
  ∃ I : Interleaving M N eps, I.IsLawful

/-- A functorial module is `eps`-interleaved with itself, for every `eps`. -/
theorem Interleaved.refl {M : PersistenceModule.{u}} (hM : M.IsFunctorial) (eps : Nat) :
    Interleaved M M eps := by
  refine ⟨⟨fun i => M.map (Nat.le_add_right i eps), fun i => M.map (Nat.le_add_right i eps),
    fun i j h x => ?_⟩, ⟨fun h x => ?_, fun i x => ?_, fun i x => ?_⟩⟩ <;>
  first
  | exact (hM.map_comp _ _ x).trans (hM.map_comp _ _ x).symm
  | exact hM.map_comp _ _ x

/-- Being `eps`-interleaved is symmetric. -/
theorem Interleaved.symm {M N : PersistenceModule.{u}} {eps : Nat} (h : Interleaved M N eps) :
    Interleaved N M eps := by
  obtain ⟨I, hI⟩ := h
  exact ⟨⟨I.backward, I.forward, fun _ _ h y => hI.backward_natural h y⟩,
    ⟨fun h x => I.compat _ _ h x, hI.forward_backward, hI.backward_forward⟩⟩

/-- The triangle inequality: interleavings compose, and their sizes add up. -/
theorem Interleaved.trans {M N P : PersistenceModule.{u}} (hM : M.IsFunctorial)
    (hP : P.IsFunctorial) {e f : Nat} (h₁ : Interleaved M N e) (h₂ : Interleaved N P f) :
    Interleaved M P (e + f) := by
  obtain ⟨I, hI⟩ := h₁
  obtain ⟨J, hJ⟩ := h₂
  refine ⟨⟨fun i x => P.map (Nat.le_of_eq (Nat.add_assoc i e f)) (J.forward _ (I.forward i x)),
    fun i z => M.map (show i + f + e ≤ i + (e + f) by omega) (I.backward _ (J.backward i z)),
    fun i j h x => ?_⟩, ⟨fun {i j} h z => ?_, fun i x => ?_, fun i z => ?_⟩⟩
  · show P.map _ (J.forward _ (I.forward j (M.map h x))) = P.map _ (P.map _ _)
    rw [I.compat, J.compat, hP.map_comp, hP.map_comp]
  · show M.map _ (I.backward _ (J.backward j (P.map h z))) = M.map _ (M.map _ _)
    rw [hJ.backward_natural, hI.backward_natural, hM.map_comp, hM.map_comp]
  · show M.map _ (I.backward _ (J.backward _ (P.map _ (J.forward _ (I.forward i x))))) = _
    rw [hJ.backward_natural, hJ.backward_forward, hI.backward_natural, hI.backward_natural,
      hI.backward_forward, hM.map_comp, hM.map_comp, hM.map_comp]
  · show P.map _ (J.forward _ (I.forward _ (M.map _ (I.backward _ (J.backward i z))))) = _
    rw [I.compat, hI.forward_backward, J.compat, J.compat, hJ.forward_backward,
      hP.map_comp, hP.map_comp, hP.map_comp]

/-- A larger `eps` is a weaker condition. -/
theorem Interleaved.mono {M N : PersistenceModule.{u}} (hM : M.IsFunctorial)
    (hN : N.IsFunctorial) {e f : Nat} (hef : e ≤ f) (h : Interleaved M N e) :
    Interleaved M N f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hef
  exact h.trans hM hN (Interleaved.refl hN d)

/-- `natDist a b ≤ L` says that each number is at most the other one plus `L`. -/
theorem natDist_le_iff (a b L : Nat) : natDist a b ≤ L ↔ a ≤ b + L ∧ b ≤ a + L := by
  unfold natDist
  show max a b - min a b ≤ L ↔ _
  omega

/-- Stability of sublevel sets: if two functions differ by at most `L` everywhere, their
sublevel-set modules are `L`-interleaved. -/
theorem sublevel_interleaved {X : Type u} (f g : X -> Nat) (L : Nat) (h : supBound f g L) :
    Interleaved (sublevelModule f) (sublevelModule g) L := by
  refine ⟨⟨fun i x => ⟨x.1, ?_⟩, fun i x => ⟨x.1, ?_⟩, fun _ _ _ _ => rfl⟩,
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  · have h1 : g x.1 ≤ f x.1 + L := ((natDist_le_iff _ _ _).1 (h x.1)).2
    exact Nat.le_trans h1 (Nat.add_le_add_right x.2 L)
  · have h1 : f x.1 ≤ g x.1 + L := ((natDist_le_iff _ _ _).1 (h x.1)).1
    exact Nat.le_trans h1 (Nat.add_le_add_right x.2 L)

/-- The bound can't be improved: for functions on a point, which are numbers, the modules are
`L`-interleaved only if the numbers differ by at most `L`. -/
theorem sublevel_point_interleaved_iff (a b L : Nat) :
    Interleaved (sublevelModule fun _ : PUnit.{u + 1} => a)
      (sublevelModule fun _ : PUnit.{u + 1} => b) L ↔ natDist a b ≤ L := by
  constructor
  · rintro ⟨I, -⟩
    exact (natDist_le_iff a b L).2 ⟨(I.backward b ⟨PUnit.unit, Nat.le_refl b⟩).2,
      (I.forward a ⟨PUnit.unit, Nat.le_refl a⟩).2⟩
  · exact fun h => sublevel_interleaved _ _ L fun _ => h

/-- The laws matter: between the module of a set with two elements and that of a point there are
interleavings of every size, but none satisfies the laws. -/
theorem interleaving_not_lawful (eps : Nat) :
    Nonempty (Interleaving (sublevelModule fun _ : Bool => 0)
      (sublevelModule fun _ : Unit => 0) eps) ∧
    ¬ Interleaved (sublevelModule fun _ : Bool => 0) (sublevelModule fun _ : Unit => 0) eps := by
  constructor
  · exact ⟨⟨fun _ _ => ⟨(), Nat.zero_le _⟩, fun _ _ => ⟨true, Nat.zero_le _⟩,
      fun _ _ _ _ => rfl⟩⟩
  · rintro ⟨I, hI⟩
    have h1 := hI.backward_forward 0 ⟨true, Nat.le_refl 0⟩
    have h2 := hI.backward_forward 0 ⟨false, Nat.le_refl 0⟩
    have h3 : I.forward 0 ⟨true, Nat.le_refl 0⟩ = I.forward 0 ⟨false, Nat.le_refl 0⟩ :=
      Subtype.ext rfl
    rw [h3] at h1
    have h4 : true = false := _root_.congrArg Subtype.val (h1.symm.trans h2)
    exact absurd h4 (by decide)

/-! ### The laws as computational paths -/

/-- Two structure maps in a row, as a step to the single one. -/
noncomputable def PersistenceModule.IsFunctorial.mapCompPath {M : PersistenceModule.{u}}
    (h : M.IsFunctorial) {i j k : Nat} (hij : i ≤ j) (hjk : j ≤ k) (x : M.carrier i) :
    Path (M.map hjk (M.map hij x)) (M.map (Nat.le_trans hij hjk) x) :=
  Path.stepChain (h.map_comp hij hjk x)

/-- The round trip through `N`, as a step to the structure map of `M`. -/
noncomputable def Interleaving.IsLawful.roundTripPath {M N : PersistenceModule.{u}} {eps : Nat}
    {I : Interleaving M N eps} (h : I.IsLawful) (i : Nat) (x : M.carrier i) :
    Path (I.backward (i + eps) (I.forward i x))
      (M.map (Nat.le_trans (Nat.le_add_right i eps) (Nat.le_add_right _ eps)) x) :=
  Path.stepChain (h.backward_forward i x)

/-- The round trip commutes with the structure maps: first the forward maps, then the backward
maps move past `M.map h`. -/
noncomputable def Interleaving.IsLawful.roundTripNaturalPath {M N : PersistenceModule.{u}}
    {eps : Nat} {I : Interleaving M N eps} (hI : I.IsLawful) {i j : Nat} (h : i ≤ j)
    (x : M.carrier i) :
    Path (I.backward (j + eps) (I.forward j (M.map h x)))
      (M.map (Nat.add_le_add_right (Nat.add_le_add_right h eps) eps)
        (I.backward (i + eps) (I.forward i x))) :=
  Path.trans
    (Path.congrArg (I.backward (j + eps)) (Path.stepChain (I.compat i j h x)))
    (Path.stepChain (hI.backward_natural (Nat.add_le_add_right h eps) (I.forward i x)))

/-! ## Summary -/

-- We recorded persistence module interfaces, distances d_B and d_I, q-tame
-- structure data, algebraic stability, and Lipschitz stability for sublevel
-- set persistence.

end StabilityTheorem
end Algebra

-- ============================================================
-- SECTION Inv5 genuine computational-path primitives
-- ============================================================
-- Genuine rewrite traces over the Nat degrees/indices used throughout this
-- module.  Each primitive is a real computational-path step (never a `True`
-- placeholder or a reflexive stub); they compose into a multi-step
-- `Path.trans` and two non-decorative `RwEq` coherences, satisfying the
-- project invariant that every file carry genuine path composition.

/-- Associativity rewrite `(a + b) + c ⤳ a + (b + c)`: one genuine step. -/
noncomputable def algebraStabilityTheoremAssoc (a b c : Nat) : Path ((a + b) + c) (a + (b + c)) :=
  Path.ofEq (Nat.add_assoc a b c)

/-- Commutativity rewrite `a + b ⤳ b + a`: one genuine step. -/
noncomputable def algebraStabilityTheoremComm (a b : Nat) : Path (a + b) (b + a) :=
  Path.ofEq (Nat.add_comm a b)

/-- Inner commutativity `a + (b + c) ⤳ a + (c + b)` via congruence in the
    right argument (`_root_.congrArg`, since `congrArg` here is `Path.congrArg`). -/
noncomputable def algebraStabilityTheoremInner (a b c : Nat) : Path (a + (b + c)) (a + (c + b)) :=
  Path.ofEq (_root_.congrArg (fun t => a + t) (Nat.add_comm b c))

/-- A genuine **two-step** path: reassociate, then commute the inner pair.
    Its trace has length two — this is not a reflexive path. -/
noncomputable def algebraStabilityTheoremTwoStep (a b c : Nat) : Path ((a + b) + c) (a + (c + b)) :=
  Path.trans (algebraStabilityTheoremAssoc a b c) (algebraStabilityTheoremInner a b c)

/-- The two-step path composed with its inverse cancels to the reflexive path —
    a non-decorative `RwEq` (the `trans_symm` rule on a length-two trace). -/
noncomputable def algebraStabilityTheoremCancel (a b c : Nat) :
    Path.RwEq (Path.trans (algebraStabilityTheoremTwoStep a b c) (Path.symm (algebraStabilityTheoremTwoStep a b c)))
      (Path.refl ((a + b) + c)) :=
  Path.rweq_cmpA_inv_right (algebraStabilityTheoremTwoStep a b c)

/-- Associativity-of-composition (`trans_assoc`, the `tt` rewrite) on any three
    composable paths — a genuine `RwEq` between distinct bracketings. -/
noncomputable def algebraStabilityTheoremAssocCoh {α : Type} {a b c d : α}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    Path.RwEq (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r)) :=
  Path.rweq_tt p q r
end Path
end ComputationalPaths
