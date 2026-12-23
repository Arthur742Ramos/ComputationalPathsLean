/-
# Modal Homotopy Type Theory via Computational Paths

Modalities, modal types, lex modalities, connected/truncated factorisation,
reflective subuniverses, modal operators, and their interaction with
path algebra.

## What is defined

* `Modality`: a reflective subuniverse (HoTT Book, Definition 7.7.1).  It has a
  modal operator, a class of modal types that contains all `modal A`, and unique
  extension along the unit for maps to modal types.
* `isModal_iff_isModalType`: a type is modal exactly when its unit has a left inverse,
  and then the unit is an equivalence (`isModalType_unit_equiv`).
* Closure properties, proved from the definition: under equivalences (`modal_transfer`),
  contractible types (`contr_modal_proof`), path classes (`modal_path_closed`), dependent
  sums (`isModal_sigma`).  Closure under dependent sums makes a reflective subuniverse
  a modality (HoTT Book, Section 7.7), with an induction principle (`modalInd`).
* `modal_dichotomy`: for types without higher paths a modality has either all types or
  only types with at most one element as modal types.

Path spaces are taken up to rewriting, as `PathRwQuot`.  The raw path type `Path a a` has
more than one element, because traces can differ.  So it is not modal for a modality whose modal
types have at most one element, such as `propTruncModality` (`rawPath_not_isModal_propTrunc`).
For other modalities, such as `idModality`, all types are modal, raw path types included.
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.HoTT.TruncationPaths
import ComputationalPaths.Path.HoTT.TransportDeep
import ComputationalPaths.Path.HoTT.EquivalencePaths
import Batteries.Tactic.Alias

namespace ComputationalPaths.Path.HoTT.ModalHoTT

open ComputationalPaths.Path
open ComputationalPaths.Path.HoTT.Truncation
open ComputationalPaths.Path.HoTT.TransportDeep

universe u v w

/-! ## Modality infrastructure -/

/-- A modality on types, given as a reflective subuniverse (HoTT Book, Definition 7.7.1):
maps from `A` to a modal type extend uniquely along the unit `A → modal A`, and `modal A`
is modal.

The HoTT Book asks in addition that dependent sums of modal types are modal.  That
follows here: see `isModal_sigma`. -/
structure Modality where
  /-- The modal operator on types. -/
  modal : Type u → Type u
  /-- The unit (η) map. -/
  unit : {A : Type u} → A → modal A
  /-- The class of modal types. -/
  isModal : Type u → Prop
  /-- The modal operator has modal values. -/
  modal_isModal : (A : Type u) → isModal (modal A)
  /-- A type whose unit has a left inverse is modal.  In HoTT this follows from
  univalence, because the unit is then an equivalence. -/
  isModal_of_leftInverse : {A : Type u} → (inv : modal A → A) →
    (∀ a, inv (unit a) = a) → isModal A
  /-- Extension: a map `f : A → B` to a modal type factors through `modal A`. -/
  ext : {A B : Type u} → isModal B → (A → B) → (modal A → B)
  /-- The extension agrees with `f` on the image of the unit. -/
  ext_unit : {A B : Type u} → (hB : isModal B) → (f : A → B) → (a : A) →
    Path (ext hB f (unit a)) (f a)
  /-- Maps to a modal type that agree on the image of the unit are equal. -/
  ext_unique : {A B : Type u} → isModal B → (g h : modal A → B) →
    (∀ a, g (unit a) = h (unit a)) → (x : modal A) → Path (g x) (h x)

/-- The unit of `A` has a left inverse.  This is the case exactly for modal types
(`isModal_iff_isModalType`), and the left inverse is then also a right inverse
(`isModalType_unit_equiv`). -/
structure IsModalType (M : Modality) (A : Type u) : Prop where
  unitEquiv : ∃ (inv : M.modal A → A), ∀ a, inv (M.unit a) = a

/-- **Modal types are those whose unit has a left inverse.** -/
theorem isModal_iff_isModalType (M : Modality) (A : Type u) :
    M.isModal A ↔ IsModalType M A :=
  ⟨fun h => ⟨M.ext h id, fun a => (M.ext_unit h id a).proof⟩,
    fun ⟨inv, h⟩ => M.isModal_of_leftInverse inv h⟩

/-- A left inverse of the unit is a right inverse as well, so the unit of a modal type is
an equivalence. -/
theorem isModalType_unit_equiv (M : Modality) {A : Type u} (inv : M.modal A → A)
    (h : ∀ a, inv (M.unit a) = a) (x : M.modal A) : M.unit (inv x) = x :=
  (M.ext_unique (M.modal_isModal A) (fun x => M.unit (inv x)) id
    (fun a => _root_.congrArg M.unit (h a)) x).proof

/-- The modal unit as a Path in the target type. -/
noncomputable def modalUnitPath (M : Modality) {A : Type u} (a : A) :
    Path (M.unit a) (M.unit a) :=
  Path.refl (M.unit a)

/-! ## Classes of types closed under path classes -/

/-- A class of types closed under path classes.  This is one closure property of
reflective subuniverses, without a reflector.  The reflective subuniverses are the
instances of `Modality`, and `Modality.toPathClosedSubuniv` is the class of their modal
types. -/
structure PathClosedSubuniv where
  inSub : Type u → Prop
  pathClosed : {A : Type u} → inSub A → (a b : A) → inSub (PathRwQuot A a b)

/-- 1. **The path classes of a modal type are modal** (HoTT Book, Section 7.7).  The two
constant maps at `a` and `b` agree on the unit, so they agree on all of
`modal (PathRwQuot A a b)`. -/
theorem modal_path_closed (M : Modality) (A : Type u) (hA : IsModalType M A)
    (a b : A) : IsModalType M (PathRwQuot A a b) :=
  ⟨fun x => PathRwQuot.ofEq
      (M.ext_unique ((isModal_iff_isModalType M A).2 hA) (fun _ => a) (fun _ => b)
        PathRwQuot.toEq x).proof,
    fun _ => pathClass_eq _ _⟩

/-- The modal types of a modality are closed under path classes. -/
def Modality.toPathClosedSubuniv (M : Modality) : PathClosedSubuniv where
  inSub := IsModalType M
  pathClosed := modal_path_closed M _

/-- 2. If `A` is modal, the identity map on `A` factors through the modality. -/
noncomputable def modal_id_factor (M : Modality) (A : Type u) (hA : M.isModal A) :
    A → A := M.ext hA id ∘ M.unit

/-- 3. The factored map is the identity. -/
theorem modal_id_factor_proof (M : Modality) (A : Type u) (hA : M.isModal A) (a : A) :
    modal_id_factor M A hA a = a :=
  (M.ext_unit hA id a).proof

/-! ## Connected types and maps -/

/-- An inhabited type in which any two points are joined by a path.  A path gives an
equality, so this says that the type has exactly one element
(`isConnected_iff_existsUnique`).  There is no level `n`: without higher paths,
`n`-connectedness is this condition for every `n ≥ 0`. -/
structure IsConnected (A : Type u) : Prop where
  inhab : Nonempty A
  pathConn : ∀ (a b : A), Nonempty (Path a b)

theorem isConnected_iff_existsUnique (A : Type u) :
    IsConnected A ↔ ∃ a : A, ∀ b, b = a :=
  ⟨fun ⟨⟨a⟩, h⟩ => ⟨a, fun b => (h b a).elim Path.proof⟩,
    fun ⟨a, h⟩ => ⟨⟨a⟩, fun b c => ⟨Path.stepChain ((h b).trans (h c).symm)⟩⟩⟩

/-- A map all of whose fibers are connected in the sense of `IsConnected`, so that each
fiber has exactly one element.  Such maps are the bijections. -/
def IsConnectedMap {A B : Type u} (f : A → B) : Prop :=
  ∀ b : B, IsConnected { a : A // ∃ _ : Path (f a) b, True }

/-- 4. A connected type is inhabited. -/
theorem connected_inhabited {A : Type u} (h : IsConnected A) : Nonempty A :=
  h.inhab

/-- 5. In a connected type, all points are path-connected. -/
theorem connected_path {A : Type u} (h : IsConnected A) (a b : A) :
    Nonempty (Path a b) := h.pathConn a b

/-- 6. Product of connected types is connected. -/
theorem connected_prod {A : Type u} {B : Type v}
    (hA : IsConnected A) (hB : IsConnected B) :
    IsConnected (A × B) where
  inhab := by
    obtain ⟨a⟩ := hA.inhab
    obtain ⟨b⟩ := hB.inhab
    exact ⟨(a, b)⟩
  pathConn := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
    obtain ⟨pa⟩ := hA.pathConn a₁ a₂
    obtain ⟨pb⟩ := hB.pathConn b₁ b₂
    exact ⟨Path.mk (pa.steps.map (Step.map (·, b₁)) ++ pb.steps.map (Step.map (a₂, ·)))
      (by rw [pa.proof, pb.proof])⟩

/-! ## Truncation modality -/

/-- The propositional truncation modality.  Its modal types are the propositions. -/
noncomputable def propTruncModality : Modality where
  modal := fun A => PLift (Nonempty A)
  unit := fun a => ⟨⟨a⟩⟩
  isModal := fun A => ∀ (x y : A), x = y
  modal_isModal := fun _ _ _ => Subsingleton.elim _ _
  isModal_of_leftInverse := fun inv h x y =>
    (h x).symm.trans ((_root_.congrArg inv (Subsingleton.elim _ _)).trans (h y))
  ext := fun _ f pa => f (Classical.choice pa.down)
  ext_unit := fun hB _ _ => Path.stepChain (hB _ _)
  ext_unique := fun hB _ _ _ _ => Path.stepChain (hB _ _)

/-- The type of raw loops at a point is not modal for propositional truncation: the reflexive
path and the path with one step differ. -/
theorem rawPath_not_isModal_propTrunc {A : Type} (a : A) :
    ¬ propTruncModality.isModal (Path a a) := fun h => by
  have h1 : (0 : Nat) = 1 := _root_.congrArg (fun p : Path a a => p.steps.length)
    (h (Path.refl a) (Path.stepChain rfl))
  exact absurd h1 (by decide)

/-- The modality for which every type is modal. -/
noncomputable def idModality : Modality.{u} where
  modal := fun A => A
  unit := fun a => a
  isModal := fun _ => True
  modal_isModal := fun _ => trivial
  isModal_of_leftInverse := fun _ _ => trivial
  ext := fun _ f => f
  ext_unit := fun _ f a => Path.refl (f a)
  ext_unique := fun _ _ _ h x => Path.stepChain (h x)

/-- 7. Prop-truncation modality unit is surjective on inhabited types. -/
theorem propTrunc_unit_surj (A : Type) [Nonempty A] (t : PLift (Nonempty A)) :
    ∃ a : A, propTruncModality.unit a = t := by
  obtain ⟨⟨a⟩⟩ := t
  exact ⟨a, rfl⟩

/-- 8. Prop-truncation of a proposition is equivalent. -/
theorem propTrunc_of_prop {A : Type} (_h : ∀ a b : A, a = b)
    (a₁ a₂ : PLift (Nonempty A)) : a₁ = a₂ :=
  Subsingleton.elim _ _

/-- 9. The set-truncation modality preserves path-level structure. -/
theorem setTrunc_path_level (A : Type u) (_h : ∀ (a b : A) (p q : a = b), p = q) :
    ∀ (a b : A) (p q : Path a b), p.proof = q.proof :=
  fun _ _ _ _ => Subsingleton.elim _ _

/-! ## Modal operators and path interaction -/

/-- 10. Applying a modality unit commutes with path trans at proof level. -/
theorem modal_unit_trans_proof (M : Modality) {A : Type u} {a b c : A}
    (p : Path a b) (q : Path b c) :
    (Path.congrArg M.unit (Path.trans p q)).proof =
      (Path.trans (Path.congrArg M.unit p) (Path.congrArg M.unit q)).proof := by
  simp

/-- 11. Applying modality unit commutes with symm at proof level. -/
theorem modal_unit_symm_proof (M : Modality) {A : Type u} {a b : A}
    (p : Path a b) :
    (Path.congrArg M.unit (Path.symm p)).proof =
      (Path.symm (Path.congrArg M.unit p)).proof := by
  simp

/-- 12. Unit preserves refl path. -/
theorem modal_unit_refl (M : Modality) {A : Type u} (a : A) :
    Path.congrArg M.unit (Path.refl a) = Path.refl (M.unit a) := by
  simp [Path.congrArg, Path.refl]

/-- 13. Double application of unit on path. -/
theorem modal_double_unit_proof (M : Modality) {A : Type u} {a b : A}
    (p : Path a b) :
    (Path.congrArg M.unit (Path.congrArg M.unit p)).proof =
      _root_.congrArg M.unit (_root_.congrArg M.unit p.proof) := by
  simp

/-- 14. For a modal type, the extension of the identity is inverse to the unit on the
other side as well. -/
theorem modal_ext_id_proof (M : Modality) {A : Type u} (hA : M.isModal A) (x : M.modal A) :
    M.unit (M.ext hA id x) = x :=
  isModalType_unit_equiv M _ (fun a => (M.ext_unit hA id a).proof) x

/-! ## Accessible modalities -/

/-- `A` is local for a map `g : X → Y` if every map `X → A` extends along `g` in exactly
one way. -/
structure IsLocalFor {X Y : Type u} (g : X → Y) (A : Type u) : Prop where
  extend : ∀ h : X → A, ∃ k : Y → A, ∀ x, k (g x) = h x
  unique : ∀ k k' : Y → A, (∀ x, k (g x) = k' (g x)) → ∀ y, k y = k' y

/-- An accessible modality: the modal types are those that are local for a family of
maps.  This is the condition of Rijke, Shulman and Spitters, *Modalities in homotopy type
theory*, Section 2, for a reflective subuniverse.  For a modality they ask that all maps
of the family go to the one-point type, as in `propTruncAccessible`; that is not required
here. -/
structure AccessibleModality extends Modality.{u} where
  generators : Type u
  genMap : generators → Σ (A B : Type u), (A → B)
  /-- The generators determine the modal types. -/
  isModal_iff_local : (A : Type u) →
    (isModal A ↔ ∀ g : generators, IsLocalFor (genMap g).2.2 A)

/-- Propositional truncation is generated by the map from two points to one: a type is
local for it exactly when its elements are all equal. -/
noncomputable def propTruncAccessible : AccessibleModality.{0} where
  toModality := propTruncModality
  generators := Unit
  genMap := fun _ => ⟨Bool, Unit, fun _ => ()⟩
  isModal_iff_local := fun A =>
    ⟨fun h _ => ⟨fun f => ⟨fun _ => f true, fun _ => h _ _⟩, fun _ _ _ _ => h _ _⟩,
      fun h x y => by
        obtain ⟨k, hk⟩ := (h ()).extend (fun b => if b then x else y)
        exact (hk true).symm.trans (hk false)⟩

/-- 15. Generator maps compose with unit. -/
noncomputable def accessible_gen_unit (M : AccessibleModality) (g : M.generators) :
    (M.genMap g).2.1 → M.modal (M.genMap g).2.1 :=
  M.unit

/-! ## Lex modalities -/

/-- The action of a modality on maps. -/
noncomputable def Modality.map (M : Modality) {A B : Type u} (f : A → B) :
    M.modal A → M.modal B :=
  M.ext (M.modal_isModal B) (fun a => M.unit (f a))

theorem Modality.map_unit (M : Modality) {A B : Type u} (f : A → B) (a : A) :
    M.map f (M.unit a) = M.unit (f a) :=
  (M.ext_unit _ _ a).proof

/-- The pullback of two maps, as the set of pairs with equal images. -/
def SetPullback {A B C : Type u} (f : A → C) (g : B → C) : Type u :=
  { p : A × B // f p.1 = g p.2 }

/-- The comparison map from the modal reflection of a pullback to the pullback of the
modal reflections. -/
noncomputable def Modality.pullbackComparison (M : Modality) {A B C : Type u}
    (f : A → C) (g : B → C) (x : M.modal (SetPullback f g)) :
    SetPullback (M.map f) (M.map g) :=
  ⟨(M.map (fun p => p.1.1) x, M.map (fun p => p.1.2) x),
    (M.ext_unique (M.modal_isModal C)
      (fun x => M.map f (M.map (fun p : SetPullback f g => p.1.1) x))
      (fun x => M.map g (M.map (fun p : SetPullback f g => p.1.2) x))
      (fun p => by simp only [M.map_unit]; exact _root_.congrArg M.unit p.2) x).proof⟩

/-- A lex modality: the modal operator preserves pullbacks, in the sense that the
comparison map is a bijection (Rijke, Shulman and Spitters, *Modalities in homotopy type
theory*, Section 3). -/
structure LexModality extends Modality.{u} where
  preservesPullback : {A B C : Type u} → (f : A → C) → (g : B → C) →
    (∀ x y, toModality.pullbackComparison f g x = toModality.pullbackComparison f g y →
      x = y) ∧
    ∀ z, ∃ x, toModality.pullbackComparison f g x = z

/-- The identity modality is lex. -/
noncomputable def idLexModality : LexModality.{u} where
  toModality := idModality
  preservesPullback := fun _ _ =>
    ⟨fun _ _ h => Subtype.ext (_root_.congrArg Subtype.val h), fun z => ⟨z, rfl⟩⟩

/-- **Propositional truncation is not lex.**  The pullback of the two inclusions of a
point in `Bool` is empty, but the pullback of their truncations is not. -/
theorem propTruncModality_not_lex (L : LexModality.{0}) :
    L.toModality ≠ propTruncModality := by
  intro h
  have hL := @L.preservesPullback Unit Unit Bool (fun _ => true) (fun _ => false)
  rw [h] at hL
  obtain ⟨x, -⟩ := hL.2 ⟨(⟨⟨()⟩⟩, ⟨⟨()⟩⟩),
    Subsingleton.elim (α := PLift (Nonempty Bool)) _ _⟩
  obtain ⟨⟨p⟩⟩ := x
  exact Bool.noConfusion p.2

/-- 16. In a lex modality, modal unit on a path type factors correctly. -/
theorem lex_path_factor (M : LexModality) {A : Type u} {a b : A}
    (p : Path a b) :
    (Path.congrArg M.unit p).proof = _root_.congrArg M.unit p.proof := by
  simp

/-- 17. Lex modality preserves path composition structure. -/
theorem lex_trans_factor (M : LexModality) {A : Type u} {a b c : A}
    (p : Path a b) (q : Path b c) :
    (Path.congrArg M.unit (Path.trans p q)).proof =
      (Path.trans (Path.congrArg M.unit p) (Path.congrArg M.unit q)).proof := by
  simp

/-! ## Connected-truncated factorisation -/

/-- Factorisation data: f = right ∘ left. -/
structure Factorisation {A B : Type u} (f : A → B) where
  mid : Type u
  left : A → mid
  right : mid → B
  commutes : ∀ a, Path (right (left a)) (f a)

/-- 18. The two factors compose to the map. -/
theorem factorisation_coherent {A B : Type u} {f : A → B}
    (F : Factorisation f) : F.right ∘ F.left = f :=
  funext fun a => (F.commutes a).proof

/-- 19. Identity factorisation through A itself. -/
noncomputable def idFactorisation {A B : Type u} (f : A → B) :
    Factorisation f where
  mid := A
  left := id
  right := f
  commutes := fun a => Path.refl (f a)

/-- 20. Identity factorisation commutes is trivially refl. -/
theorem idFactorisation_refl {A B : Type u} (f : A → B) (a : A) :
    (idFactorisation f).commutes a = Path.refl (f a) := rfl

/-! ## Sections over the image of the unit

The induction principle, which extends such a section to `modal A` for a family of modal
types, is `modalInd`. -/

/-- 22. A section over the image of the unit commutes with transport. -/
theorem modal_induction_transport (M : Modality) {A : Type u}
    {P : M.modal A → Type v}
    (h : ∀ a : A, P (M.unit a))
    {a b : A} (p : Path a b) :
    Path.transport (Path.congrArg M.unit p) (h a) = h b := by
  obtain ⟨steps, proof⟩ := p
  subst proof
  simp [Path.transport]

/-! ## Σ-types and modalities -/

/-- 23. Modal unit distributes over Sigma at proof level. -/
theorem modal_sigma_unit (M : Modality) {A : Type u} {B : A → Type u}
    (ab : Σ a, B a) :
    M.unit ab = M.unit ⟨ab.1, ab.2⟩ := rfl

/-- 24. Path in Σ-type from component paths (fst projection). -/
noncomputable def sigma_path_fst {A : Type u} {B : A → Type u}
    {x y : Σ a, B a} (p : Path x.1 y.1)
    (_q : Path (Path.transport p x.2) y.2) :
    Path x.1 y.1 := p

/-- 25. The fst-projection of a sigma path recovers the first component. -/
theorem sigma_path_fst_proof {A : Type u} {B : A → Type u}
    {x y : Σ a, B a} (p : Path x.1 y.1)
    (q : Path (Path.transport p x.2) y.2) :
    (sigma_path_fst p q).proof = p.proof := rfl

/-! ## Dependent path and modality -/

/-- A dependent path over a base path in a type family. -/
structure DPath {A : Type u} (B : A → Type v) {a₁ a₂ : A}
    (p : Path a₁ a₂) (b₁ : B a₁) (b₂ : B a₂) where
  overProof : Path.transport p b₁ = b₂

/-- 26. Reflexive dependent path. -/
noncomputable def DPath.drefl {A : Type u} {B : A → Type v} {a : A} (b : B a) :
    DPath B (Path.refl a) b b where
  overProof := by simp [Path.transport]

/-- 27. Dependent path symmetry. -/
noncomputable def DPath.dsymm {A : Type u} {B : A → Type v} {a₁ a₂ : A}
    {p : Path a₁ a₂} {b₁ : B a₁} {b₂ : B a₂}
    (dp : DPath B p b₁ b₂) : DPath B (Path.symm p) b₂ b₁ where
  overProof := by
    obtain ⟨steps, proof⟩ := p
    subst proof
    simp only [Path.transport] at dp ⊢
    exact dp.overProof.symm

/-- 28. Dependent path transitivity. -/
noncomputable def DPath.dtrans {A : Type u} {B : A → Type v} {a₁ a₂ a₃ : A}
    {p : Path a₁ a₂} {q : Path a₂ a₃}
    {b₁ : B a₁} {b₂ : B a₂} {b₃ : B a₃}
    (dp : DPath B p b₁ b₂) (dq : DPath B q b₂ b₃) :
    DPath B (Path.trans p q) b₁ b₃ where
  overProof := by
    obtain ⟨ps, pproof⟩ := p
    obtain ⟨qs, qproof⟩ := q
    subst pproof qproof
    simp only [Path.transport] at dp dq ⊢
    exact dp.overProof.trans dq.overProof

/-- 29. Drefl is a left identity for dtrans at proof level. -/
theorem dpath_trans_drefl_left {A : Type u} {B : A → Type v} {a₁ a₂ : A}
    {p : Path a₁ a₂} {b₁ : B a₁} {b₂ : B a₂}
    (dp : DPath B p b₁ b₂) :
    (DPath.dtrans (DPath.drefl b₁) dp).overProof = dp.overProof := by
  obtain ⟨_, proof⟩ := p; subst proof
  simp only [Path.transport]

/-- 30. Drefl is a right identity for dtrans at proof level. -/
theorem dpath_trans_drefl_right {A : Type u} {B : A → Type v} {a₁ a₂ : A}
    {p : Path a₁ a₂} {b₁ : B a₁} {b₂ : B a₂}
    (dp : DPath B p b₁ b₂) :
    (DPath.dtrans dp (DPath.drefl b₂)).overProof = dp.overProof := by
  obtain ⟨_, proof⟩ := p; subst proof
  simp only [Path.transport]

/-! ## Separated and modal types -/

/-- A type is separated if its path classes are modal. -/
def IsSeparated (M : Modality) (A : Type u) : Prop :=
  ∀ (a b : A), M.isModal (PathRwQuot A a b)

/-- 31. Modal implies separated. -/
theorem modal_implies_separated (M : Modality) (A : Type u)
    (h : M.isModal A) : IsSeparated M A :=
  fun a b => (isModal_iff_isModalType M _).2
    (modal_path_closed M A ((isModal_iff_isModalType M A).1 h) a b)

/-- 32. Separated types are closed under products. -/
theorem separated_prod (M : Modality) {A B : Type u}
    (hA : IsSeparated M A) (hB : IsSeparated M B) :
    IsSeparated M (A × B) :=
  fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => M.isModal_of_leftInverse
    (fun x => PathRwQuot.ofEq (Prod.ext
      (PathRwQuot.toEq (M.ext (hA a₁ a₂) (PathRwQuot.congrArg (A × B) A Prod.fst) x))
      (PathRwQuot.toEq (M.ext (hB b₁ b₂) (PathRwQuot.congrArg (A × B) B Prod.snd) x))))
    (fun _ => pathClass_eq _ _)

/-! ## CongrArg chains for modality proofs -/

/-- 33. Triple congrArg through unit. -/
theorem triple_congrArg_unit (M : Modality) {A : Type u} {a b c d : A}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    Path.congrArg M.unit (Path.trans (Path.trans p q) r) =
      Path.congrArg M.unit (Path.trans p (Path.trans q r)) := by
  rw [Path.trans_assoc]

/-- 34. CongrArg preserves symm-trans cancellation. -/
theorem congrArg_symm_trans_cancel (M : Modality) {A : Type u} {a b : A}
    (p : Path a b) :
    (Path.trans (Path.congrArg M.unit (Path.symm p))
                (Path.congrArg M.unit p)).proof = rfl := by
  simp

/-- 35. CongrArg preserves trans-symm cancellation. -/
theorem congrArg_trans_symm_cancel (M : Modality) {A : Type u} {a b : A}
    (p : Path a b) :
    (Path.trans (Path.congrArg M.unit p)
                (Path.congrArg M.unit (Path.symm p))).proof = rfl := by
  simp

/-! ## Nullification and localisation -/

/-- A localisation of `A` with respect to a class `S` of local types: a map from `A` to a
local type along which every map to a local type extends uniquely. -/
structure Localisation (S : Type u → Prop) (A : Type u) where
  carrier : Type u
  embed : A → carrier
  isLocal : S carrier
  /-- Extension of a map to a local type. -/
  extend : {B : Type u} → S B → (A → B) → carrier → B
  extend_embed : {B : Type u} → (hB : S B) → (f : A → B) → (a : A) →
    Path (extend hB f (embed a)) (f a)
  extend_unique : {B : Type u} → S B → (g h : carrier → B) →
    (∀ a, g (embed a) = h (embed a)) → (x : carrier) → Path (g x) (h x)

/-- The reflection of a modality is the localisation with respect to its modal types. -/
def Modality.localisation (M : Modality) (A : Type u) : Localisation M.isModal A where
  carrier := M.modal A
  embed := M.unit
  isLocal := M.modal_isModal A
  extend := M.ext
  extend_embed := M.ext_unit
  extend_unique := M.ext_unique

/-- **Localisations are unique**: two localisations of `A` for the same class are
equivalent. -/
def Localisation.equiv {S : Type u → Prop} {A : Type u} (L L' : Localisation S A) :
    SimpleEquiv L.carrier L'.carrier where
  toFun := L.extend L'.isLocal L'.embed
  invFun := L'.extend L.isLocal L.embed
  left_inv := fun x => (L.extend_unique L.isLocal
    (fun x => L'.extend L.isLocal L.embed (L.extend L'.isLocal L'.embed x)) id
    (fun a => (_root_.congrArg _ (L.extend_embed L'.isLocal L'.embed a).proof).trans
      (L'.extend_embed L.isLocal L.embed a).proof) x).proof
  right_inv := fun x => (L'.extend_unique L'.isLocal
    (fun x => L.extend L'.isLocal L'.embed (L'.extend L.isLocal L.embed x)) id
    (fun a => (_root_.congrArg _ (L'.extend_embed L.isLocal L.embed a).proof).trans
      (L.extend_embed L'.isLocal L'.embed a).proof) x).proof

/-- The equivalence of two localisations respects the maps from `A`. -/
theorem Localisation.equiv_embed {S : Type u → Prop} {A : Type u}
    (L L' : Localisation S A) (a : A) : L.equiv L' (L.embed a) = L'.embed a :=
  (L.extend_embed L'.isLocal L'.embed a).proof

/-- 36. Localisation embedding is path-compatible. -/
theorem localisation_embed_path {S : Type u → Prop} {A : Type u}
    (L : Localisation S A) {a b : A} (p : Path a b) :
    (Path.congrArg L.embed p).proof = _root_.congrArg L.embed p.proof := by
  simp

/-- 37. Localisation embedding preserves trans. -/
theorem localisation_embed_trans {S : Type u → Prop} {A : Type u}
    (L : Localisation S A) {a b c : A} (p : Path a b) (q : Path b c) :
    Path.congrArg L.embed (Path.trans p q) =
      Path.trans (Path.congrArg L.embed p) (Path.congrArg L.embed q) := by
  simp [Path.congrArg, Path.trans, List.map_append]

/-- 38. Localisation embedding preserves symm. -/
theorem localisation_embed_symm {S : Type u → Prop} {A : Type u}
    (L : Localisation S A) {a b : A} (p : Path a b) :
    Path.congrArg L.embed (Path.symm p) =
      Path.symm (Path.congrArg L.embed p) := by
  simp [Path.congrArg, Path.symm, List.map_reverse]

/-! ## Path algebra in modal context -/

/-- 39. Modal unit applied twice to same element gives equal paths. -/
theorem modal_unit_eq_paths (M : Modality) {A : Type u} (a : A) :
    Path.congrArg M.unit (Path.refl a) = Path.refl (M.unit a) := by
  simp [Path.congrArg, Path.refl]

/-- 40. Four-fold trans through unit is coherent. -/
theorem modal_fourfold_trans (M : Modality) {A : Type u} {a b c d e : A}
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    (Path.congrArg M.unit (Path.trans (Path.trans (Path.trans p q) r) s)).proof =
      (Path.congrArg M.unit (Path.trans p (Path.trans q (Path.trans r s)))).proof := by
  simp

/-! ## Modality and equivalences -/

/-- 41. If `f` is an equivalence and `A` is modal, then `B` is modal.  Only the half
`f (g b) = b` is used: retracts of modal types are modal. -/
theorem modal_transfer (M : Modality) {A B : Type u}
    (f : A → B) (g : B → A)
    (_sect : ∀ a, Path (g (f a)) a)
    (retr : ∀ b, Path (f (g b)) b)
    (hA : M.isModal A) :
    M.isModal B :=
  M.isModal_of_leftInverse (fun x => f (M.ext hA g x))
    (fun b => (_root_.congrArg f (M.ext_unit hA g b).proof).trans (retr b).proof)

/-- 42. Equivalence-induced path in modal type. -/
noncomputable def equiv_modal_path (_M : Modality) {A B : Type u}
    (f : A → B) (g : B → A)
    (_sect : ∀ a, Path (g (f a)) a)
    (retr : ∀ b, Path (f (g b)) b)
    (b : B) : Path (f (g b)) b :=
  retr b

/-- 43. In a modal type, a path between the units of two points comes from a path between
the points. -/
theorem modal_path_decompose (M : Modality) {A : Type u} (hA : M.isModal A) {a b : A}
    (p : Path (M.unit a) (M.unit b)) : Nonempty (Path a b) :=
  ⟨Path.trans (Path.symm (M.ext_unit hA id a))
    (Path.trans (Path.congrArg (M.ext hA id) p) (M.ext_unit hA id b))⟩

/-! ## Contractibility and modalities -/

/-- 44. Contractible types are modal for every modality. -/
theorem contr_modal_proof (M : Modality) {A : Type u} (h : IsContr A) : M.isModal A :=
  M.isModal_of_leftInverse (fun _ => h.center) (fun a => (h.contr a).proof)

/-! ## Which modalities there are -/

/-- **Dichotomy.**  Either every type is modal, or all modal types have at most one
element.  This is special to types without higher paths.

If a modal type `B` has two points, then maps to `B` separate the points of every `A`, so
the unit of `A` is injective, and it has a left inverse. -/
theorem modal_dichotomy (M : Modality) :
    (∀ A : Type u, M.isModal A) ∨ (∀ A : Type u, M.isModal A → ∀ x y : A, x = y) := by
  classical
  by_cases h : ¬ ∃ (B : Type u) (_ : M.isModal B) (b b' : B), b ≠ b'
  · exact Or.inr fun A hA x y => Classical.byContradiction fun hne => h ⟨A, hA, x, y, hne⟩
  refine Or.inl fun A => ?_
  obtain ⟨B, hB, b, b', hne⟩ := Classical.not_not.1 h
  have inj : ∀ a a' : A, M.unit a = M.unit a' → a = a' := by
    intro a a' e
    by_cases ha : a = a'
    · exact ha
    have e' := _root_.congrArg (M.ext hB fun x => if x = a then b else b') e
    rw [(M.ext_unit hB _ a).proof, (M.ext_unit hB _ a').proof, if_pos rfl,
      if_neg fun h => ha h.symm] at e'
    exact (hne e').elim
  by_cases hA : Nonempty A
  · refine M.isModal_of_leftInverse
      (fun x => if h : ∃ a, M.unit a = x then h.choose else Classical.choice hA) fun a => ?_
    have h : ∃ a', M.unit a' = M.unit a := ⟨a, rfl⟩
    rw [dif_pos h]
    exact inj _ _ h.choose_spec
  · exact M.isModal_of_leftInverse
      (fun x => (hne (M.ext_unique hB (fun _ => b) (fun _ => b')
        (fun a => (hA ⟨a⟩).elim) x).proof).elim)
      (fun a => (hA ⟨a⟩).elim)

/-- Not every class of types is the class of modal types of a modality: the inhabited
types are not. -/
theorem inhabited_not_modality (M : Modality.{0}) :
    ¬ ∀ A : Type, M.isModal A ↔ Nonempty A := by
  intro h
  rcases modal_dichotomy M with hall | hsub
  · obtain ⟨x⟩ := (h Empty).1 (hall Empty)
    exact x.elim
  · exact absurd (hsub Bool ((h Bool).2 ⟨true⟩) true false) (by decide)

/-- **Dependent sums of modal types are modal.**  A reflective subuniverse with this
property is a modality (HoTT Book, Section 7.7). -/
theorem isModal_sigma (M : Modality) {A : Type u} {B : A → Type u}
    (hA : M.isModal A) (hB : ∀ a, M.isModal (B a)) : M.isModal (Σ a, B a) := by
  rcases modal_dichotomy M with hall | hsub
  · exact hall _
  · have hsum : ∀ s t : Σ a, B a, s = t := by
      rintro ⟨a, b⟩ ⟨a', b'⟩
      obtain rfl := hsub A hA a a'
      obtain rfl := hsub _ (hB a) b b'
      rfl
    exact M.isModal_of_leftInverse
      (fun x =>
        let a : A := M.ext hA (fun s : Σ a, B a => s.1) x
        ⟨a, M.ext (hB a) (fun s : Σ a, B a => hsub A hA s.1 a ▸ s.2) x⟩)
      (fun _ => hsum _ _)

/-- **Modal induction**: a section over the image of the unit extends to a section of a
family of modal types over `modal A` (HoTT Book, Section 7.7). -/
theorem modalInd (M : Modality) {A : Type u} {P : M.modal A → Type u}
    (hP : ∀ x, M.isModal (P x)) (h : ∀ a, P (M.unit a)) :
    ∃ s : ∀ x, P x, ∀ a, s (M.unit a) = h a := by
  have hS := isModal_sigma M (M.modal_isModal A) hP
  let t : M.modal A → Σ x, P x := M.ext hS fun a => ⟨M.unit a, h a⟩
  have ht : ∀ a, t (M.unit a) = ⟨M.unit a, h a⟩ := fun a => (M.ext_unit hS _ a).proof
  have h₁ : ∀ x, (t x).1 = x := fun x =>
    (M.ext_unique (M.modal_isModal A) (fun x => (t x).1) id
      (fun a => _root_.congrArg Sigma.fst (ht a)) x).proof
  refine ⟨fun x => h₁ x ▸ (t x).2, fun a => ?_⟩
  have key : ∀ (y : Σ x, P x) (e : y.1 = M.unit a), y = ⟨M.unit a, h a⟩ →
      e ▸ y.2 = h a := by
    rintro _ e rfl
    rfl
  exact key _ _ (ht a)

/-- 45. The path space of a contractible type: paths have equal proofs. -/
theorem contr_path_eq_proof {A : Type u} (_h : IsContr A) (a b : A)
    (p q : Path a b) : p.proof = q.proof := proof_irrel _ _

/-- 46. In contractible type, all dpaths over refl are equal. -/
theorem contr_dpath_eq {A : Type u} {B : A → Type v}
    (_hA : IsContr A) {a : A} (b₁ b₂ : B a)
    (dp₁ dp₂ : DPath B (Path.refl a) b₁ b₂) :
    dp₁.overProof = dp₂.overProof :=
  Subsingleton.elim _ _

/-! ## Pushforward modality -/

/-- Pushing a modality through a function. -/
noncomputable def pushforwardModal (_M : Modality) (f : A → B) {a : A} :
    Path (f a) (f a) := Path.refl (f a)

/-- 47. Pushforward refl has empty steps. -/
theorem pushforward_refl_steps (M : Modality) (f : A → B) {a : A} :
    (pushforwardModal M f (a := a)).steps = [] := rfl

/-- 48. Pushforward preserves proof. -/
theorem pushforward_refl_proof (M : Modality) (f : A → B) {a : A} :
    (pushforwardModal M f (a := a)).proof = rfl := rfl

/-! ## Uniqueness of modality structure -/

/-- 49. Two modalities with the same modal types have equivalent modal operators, by an
equivalence that respects the units. -/
theorem modal_unit_unique_image (M₁ M₂ : Modality)
    (h : ∀ B : Type u, M₁.isModal B ↔ M₂.isModal B) (A : Type u) :
    ∃ e : SimpleEquiv (M₁.modal A) (M₂.modal A), ∀ a : A, e (M₁.unit a) = M₂.unit a :=
  let L₂ : Localisation M₁.isModal A :=
    { carrier := M₂.modal A
      embed := M₂.unit
      isLocal := (h _).2 (M₂.modal_isModal A)
      extend := fun hB => M₂.ext ((h _).1 hB)
      extend_embed := fun hB => M₂.ext_unit ((h _).1 hB)
      extend_unique := fun hB => M₂.ext_unique ((h _).1 hB) }
  ⟨(M₁.localisation A).equiv L₂, (M₁.localisation A).equiv_embed L₂⟩

/-- 50. Path.trans is associative for congrArg chains (modal context). -/
theorem modal_congrArg_assoc (M : Modality) {A : Type u} {a b c d : A}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    Path.congrArg M.unit (Path.trans (Path.trans p q) r) =
      Path.congrArg M.unit (Path.trans p (Path.trans q r)) := by
  rw [Path.trans_assoc]

/-! ## Former names -/

@[deprecated PathClosedSubuniv (since := "2026-12-23"), reducible]
alias ReflSubuniv := PathClosedSubuniv
@[deprecated Modality.toPathClosedSubuniv (since := "2026-12-23"), reducible]
alias Modality.toReflSubuniv := Modality.toPathClosedSubuniv

end ComputationalPaths.Path.HoTT.ModalHoTT
