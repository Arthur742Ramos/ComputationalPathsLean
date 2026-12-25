/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core

/-!
# Categorical Logic

Subobject classifiers, the logical operations on truth values, power objects, Heyting algebras,
Lawvere's hyperdoctrines, Kripke-Joyal forcing for closed formulas, geometric morphisms and
logical functors, each with its laws, and the laws as paths.

Composition is written in the order of the arrows: `comp f g` is `f` followed by `g`.

The definitions follow S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, chapters
IV, VI and VII, and, for hyperdoctrines, F. W. Lawvere, *Adjointness in foundations* (1969).
`CategoricalLogic/SetModel.lean` gives types and functions as a model of all of them.
-/

namespace ComputationalPaths
namespace Path
namespace CategoricalLogic

universe u v w

/-! ## Core categorical infrastructure -/

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- A category with objects, morphisms, identity, and composition. -/
structure Cat where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : (A : Obj) → Hom A A
  comp : {A B C : Obj} → Hom A B → Hom B C → Hom A C
  comp_id_left : ∀ {A B : Obj} (f : Hom A B), comp (id A) f = f
  comp_id_right : ∀ {A B : Obj} (f : Hom A B), comp f (id B) = f
  comp_assoc : ∀ {A B C D : Obj} (f : Hom A B) (g : Hom B C) (h : Hom C D),
    comp (comp f g) h = comp f (comp g h)

variable {C : Cat.{u,v}}

private noncomputable def eq_chain {A : Type u} {a b : A} (h : a = b) : Path a b := by
  cases h
  exact Path.trans
    (Path.congrArg (fun x : A => x) (Path.refl a))
    (Path.refl a)

@[simp] private theorem eq_chain_toEq {A : Type u} {a b : A} (h : a = b) :
    (eq_chain h).toEq = h := by
  cases h
  rfl

/-- Identity path for morphism composition with identity on the left. -/
noncomputable def comp_id_left_path {A B : C.Obj} (f : C.Hom A B) :
    Path (C.comp (C.id A) f) f :=
  eq_chain (C.comp_id_left f)

/-- Identity path for morphism composition with identity on the right. -/
noncomputable def comp_id_right_path {A B : C.Obj} (f : C.Hom A B) :
    Path (C.comp f (C.id B)) f :=
  eq_chain (C.comp_id_right f)

/-- Associativity path for triple composition. -/
noncomputable def comp_assoc_path {A B D E : C.Obj}
    (f : C.Hom A B) (g : C.Hom B D) (h : C.Hom D E) :
    Path (C.comp (C.comp f g) h) (C.comp f (C.comp g h)) :=
  eq_chain (C.comp_assoc f g h)

theorem comp_id_left_path_toEq {A B : C.Obj} (f : C.Hom A B) :
    (comp_id_left_path f).toEq = C.comp_id_left f := by
  simp

theorem comp_id_right_path_toEq {A B : C.Obj} (f : C.Hom A B) :
    (comp_id_right_path f).toEq = C.comp_id_right f := by
  simp

theorem comp_assoc_path_toEq {A B D E : C.Obj}
    (f : C.Hom A B) (g : C.Hom B D) (h : C.Hom D E) :
    (comp_assoc_path f g h).toEq = C.comp_assoc f g h := by
  simp

/-! ## Terminal object -/

/-- A terminal object in a category. -/
structure Terminal (C : Cat.{u,v}) where
  one : C.Obj
  bang : (A : C.Obj) → C.Hom A one
  unique : ∀ {A : C.Obj} (f : C.Hom A one), f = bang A

/-- A morphism to the terminal object is the canonical one. -/
noncomputable def terminal_unique_path (T : Terminal C) {A : C.Obj} (f : C.Hom A T.one) :
    Path f (T.bang A) :=
  eq_chain (T.unique f)

theorem terminal_unique_path_toEq (T : Terminal C) {A : C.Obj} (f : C.Hom A T.one) :
    (terminal_unique_path T f).toEq = T.unique f := by
  simp

/-- Any two morphisms to the terminal object are connected by a path. -/
noncomputable def terminal_morphisms_equal (T : Terminal C) {A : C.Obj}
    (f g : C.Hom A T.one) : Path f g :=
  Path.trans (terminal_unique_path T f) (Path.symm (terminal_unique_path T g))

theorem terminal_morphisms_equal_toEq (T : Terminal C) {A : C.Obj}
    (f g : C.Hom A T.one) :
    (terminal_morphisms_equal T f g).toEq = Eq.trans (T.unique f) (Eq.symm (T.unique g)) := rfl

/-! ## Monomorphisms, pullbacks and products -/

/-- A monomorphism: it can be cancelled on the right. -/
def IsMono {A B : C.Obj} (m : C.Hom A B) : Prop :=
  ∀ {X : C.Obj} (f g : C.Hom X A), C.comp f m = C.comp g m → f = g

/-- The square `f ; k = h ; g` is a pullback of `k` and `g`. -/
structure IsPullback {A B D E : C.Obj} (f : C.Hom A B) (h : C.Hom A D)
    (k : C.Hom B E) (g : C.Hom D E) : Prop where
  comm : C.comp f k = C.comp h g
  lift : ∀ {X : C.Obj} (p : C.Hom X B) (q : C.Hom X D), C.comp p k = C.comp q g →
    ∃ r : C.Hom X A, C.comp r f = p ∧ C.comp r h = q
  ext : ∀ {X : C.Obj} (r r' : C.Hom X A),
    C.comp r f = C.comp r' f → C.comp r h = C.comp r' h → r = r'

/-- Reflecting a pullback square in its diagonal. -/
theorem IsPullback.flip {A B D E : C.Obj} {f : C.Hom A B} {h : C.Hom A D}
    {k : C.Hom B E} {g : C.Hom D E} (s : IsPullback f h k g) : IsPullback h f g k where
  comm := s.comm.symm
  lift := fun p q e => by
    obtain ⟨r, h1, h2⟩ := s.lift q p e.symm
    exact ⟨r, h2, h1⟩
  ext := fun r r' h1 h2 => s.ext r r' h2 h1

/-- `W` with the projections `p` and `q` is a product of `X` and `Y`. -/
structure IsProduct {W X Y : C.Obj} (p : C.Hom W X) (q : C.Hom W Y) : Prop where
  lift : ∀ {Z : C.Obj} (f : C.Hom Z X) (g : C.Hom Z Y),
    ∃ r : C.Hom Z W, C.comp r p = f ∧ C.comp r q = g
  ext : ∀ {Z : C.Obj} (r r' : C.Hom Z W),
    C.comp r p = C.comp r' p → C.comp r q = C.comp r' q → r = r'

/-- Chosen binary products. -/
structure Products (C : Cat.{u,v}) where
  prod : C.Obj → C.Obj → C.Obj
  fst : (A B : C.Obj) → C.Hom (prod A B) A
  snd : (A B : C.Obj) → C.Hom (prod A B) B
  pair : {X A B : C.Obj} → C.Hom X A → C.Hom X B → C.Hom X (prod A B)
  pair_fst : ∀ {X A B : C.Obj} (f : C.Hom X A) (g : C.Hom X B),
    C.comp (pair f g) (fst A B) = f
  pair_snd : ∀ {X A B : C.Obj} (f : C.Hom X A) (g : C.Hom X B),
    C.comp (pair f g) (snd A B) = g
  pair_ext : ∀ {X A B : C.Obj} (f g : C.Hom X (prod A B)),
    C.comp f (fst A B) = C.comp g (fst A B) → C.comp f (snd A B) = C.comp g (snd A B) → f = g

namespace Products

variable (Q : Products C)

/-- The product `f × g` of two maps. -/
def map {A A' B B' : C.Obj} (f : C.Hom A A') (g : C.Hom B B') :
    C.Hom (Q.prod A B) (Q.prod A' B') :=
  Q.pair (C.comp (Q.fst A B) f) (C.comp (Q.snd A B) g)

theorem comp_pair {X Y A B : C.Obj} (k : C.Hom X Y) (f : C.Hom Y A) (g : C.Hom Y B) :
    C.comp k (Q.pair f g) = Q.pair (C.comp k f) (C.comp k g) :=
  Q.pair_ext _ _
    (by rw [C.comp_assoc, Q.pair_fst, Q.pair_fst])
    (by rw [C.comp_assoc, Q.pair_snd, Q.pair_snd])

theorem pair_map {X A A' B B' : C.Obj} (a : C.Hom X A) (b : C.Hom X B)
    (f : C.Hom A A') (g : C.Hom B B') :
    C.comp (Q.pair a b) (Q.map f g) = Q.pair (C.comp a f) (C.comp b g) := by
  unfold map
  rw [Q.comp_pair, ← C.comp_assoc, ← C.comp_assoc, Q.pair_fst, Q.pair_snd]

theorem map_id (A B : C.Obj) : Q.map (C.id A) (C.id B) = C.id (Q.prod A B) :=
  Q.pair_ext _ _
    (by unfold map; rw [Q.pair_fst, C.comp_id_right, C.comp_id_left])
    (by unfold map; rw [Q.pair_snd, C.comp_id_right, C.comp_id_left])

theorem isProduct (A B : C.Obj) : IsProduct (Q.fst A B) (Q.snd A B) where
  lift := fun f g => ⟨Q.pair f g, Q.pair_fst f g, Q.pair_snd f g⟩
  ext := Q.pair_ext

/-- The diagonal is a monomorphism. -/
theorem isMono_diagonal (Q : Products C) (A : C.Obj) :
    IsMono (Q.pair (C.id A) (C.id A)) := by
  intro X f g h
  have h1 := _root_.congrArg (fun k => C.comp k (Q.fst A A)) h
  simpa only [C.comp_assoc, Q.pair_fst, C.comp_id_right] using h1

end Products

/-! ## Subobject classifier -/

/-- A subobject classifier: an object `Ω` with an arrow `true` from the terminal object such that
each monomorphism `m : A → B` is the pullback of `true` along exactly one map `B → Ω`. -/
structure SubobjectClassifier (C : Cat.{u,v}) (T : Terminal C) where
  Ω : C.Obj
  true_arrow : C.Hom T.one Ω
  /-- The characteristic map of a monomorphism. -/
  chi : {A B : C.Obj} → (m : C.Hom A B) → IsMono m → C.Hom B Ω
  isPullback : ∀ {A B : C.Obj} (m : C.Hom A B) (hm : IsMono m),
    IsPullback m (T.bang A) (chi m hm) true_arrow
  chi_unique : ∀ {A B : C.Obj} (m : C.Hom A B) (hm : IsMono m) (χ : C.Hom B Ω),
    IsPullback m (T.bang A) χ true_arrow → χ = chi m hm

variable {T : Terminal C}

/-- The square of a characteristic map commutes. -/
theorem SubobjectClassifier.pullback_condition (Ω : SubobjectClassifier C T)
    {A B : C.Obj} (m : C.Hom A B) (hm : IsMono m) :
    C.comp (T.bang A) Ω.true_arrow = C.comp m (Ω.chi m hm) :=
  (Ω.isPullback m hm).comm.symm

/-- The square that classifies a subobject commutes. -/
noncomputable def subobj_pullback_path (Ω : SubobjectClassifier C T)
    {A B : C.Obj} (m : C.Hom A B) (hm : IsMono m) :
    Path (C.comp (T.bang A) Ω.true_arrow) (C.comp m (Ω.chi m hm)) :=
  eq_chain (Ω.pullback_condition m hm)

theorem subobj_pullback_path_toEq (Ω : SubobjectClassifier C T)
    {A B : C.Obj} (m : C.Hom A B) (hm : IsMono m) :
    (subobj_pullback_path Ω m hm).toEq = Ω.pullback_condition m hm := by
  simp

/-- An arrow out of the terminal object is a monomorphism. -/
theorem isMono_of_terminal (T : Terminal C) {A : C.Obj} (f : C.Hom T.one A) : IsMono f :=
  fun x y _ => (T.unique x).trans (T.unique y).symm

/-- The characteristic map of `true` is the identity of `Ω`. -/
theorem SubobjectClassifier.chi_true (Ω : SubobjectClassifier C T) :
    Ω.chi Ω.true_arrow (isMono_of_terminal T _) = C.id Ω.Ω := by
  refine (Ω.chi_unique _ _ _ ⟨?_, fun p q e => ⟨q, ?_, ?_⟩, fun r r' h _ => ?_⟩).symm
  · rw [C.comp_id_right, ← T.unique (C.id T.one), C.comp_id_left]
  · rw [← e, C.comp_id_right]
  · exact (T.unique _).trans (T.unique _).symm
  · exact (T.unique _).trans (T.unique _).symm

/-- The characteristic map of `true` is the identity of `Ω`, as a path. -/
noncomputable def truth_char_path (Ω : SubobjectClassifier C T) :
    Path (Ω.chi Ω.true_arrow (isMono_of_terminal T _)) (C.id Ω.Ω) :=
  eq_chain Ω.chi_true

theorem truth_char_path_refl (Ω : SubobjectClassifier C T) :
    (truth_char_path Ω).toEq = Ω.chi_true := by
  simp

/-- If there is only one map from `B` to `Ω`, then each monomorphism into `B` has an inverse.  So
the terminal object is a subobject classifier only when all monomorphisms are isomorphisms. -/
theorem SubobjectClassifier.inverse_of_subsingleton (Ω : SubobjectClassifier C T)
    {A B : C.Obj} (h : ∀ x y : C.Hom B Ω.Ω, x = y) (m : C.Hom A B) (hm : IsMono m) :
    ∃ n : C.Hom B A, C.comp n m = C.id B ∧ C.comp m n = C.id A := by
  obtain ⟨n, hn, _⟩ := (Ω.isPullback m hm).lift (C.id B) (T.bang B) (h _ _)
  exact ⟨n, hn, hm _ _ (by rw [C.comp_assoc, hn, C.comp_id_right, C.comp_id_left])⟩

/-! ## Truth of a map to `Ω` and the order -/

namespace SubobjectClassifier

variable (Ω : SubobjectClassifier C T)

/-- The map `X → Ω` that is true everywhere. -/
def trueAt (X : C.Obj) : C.Hom X Ω.Ω := C.comp (T.bang X) Ω.true_arrow

theorem comp_trueAt {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp f (Ω.trueAt Y) = Ω.trueAt X := by
  unfold trueAt
  rw [← C.comp_assoc, T.unique (C.comp f _)]

theorem trueAt_one : Ω.trueAt T.one = Ω.true_arrow := by
  unfold trueAt
  rw [← T.unique (C.id T.one), C.comp_id_left]

/-- The order on the maps `X → Ω`: wherever `a` becomes true, `b` becomes true. -/
def le {X : C.Obj} (a b : C.Hom X Ω.Ω) : Prop :=
  ∀ (Y : C.Obj) (f : C.Hom Y X), C.comp f a = Ω.trueAt Y → C.comp f b = Ω.trueAt Y

theorem le_refl {X : C.Obj} (a : C.Hom X Ω.Ω) : Ω.le a a := fun _ _ h => h

theorem le_trans {X : C.Obj} {a b c : C.Hom X Ω.Ω} (h : Ω.le a b) (k : Ω.le b c) : Ω.le a c :=
  fun Y f e => k Y f (h Y f e)

theorem le_trueAt {X : C.Obj} (a : C.Hom X Ω.Ω) : Ω.le a (Ω.trueAt X) :=
  fun _ f _ => Ω.comp_trueAt f

theorem trueAt_le_iff {X : C.Obj} (a : C.Hom X Ω.Ω) : Ω.le (Ω.trueAt X) a ↔ a = Ω.trueAt X := by
  constructor
  · intro h
    have := h X (C.id X) (C.comp_id_left _)
    rwa [C.comp_id_left] at this
  · rintro rfl
    exact Ω.le_refl _

theorem comp_le {X Y : C.Obj} (g : C.Hom Y X) {a b : C.Hom X Ω.Ω} (h : Ω.le a b) :
    Ω.le (C.comp g a) (C.comp g b) := by
  intro Z f e
  rw [← C.comp_assoc] at e ⊢
  exact h _ _ e

/-- The place where `a : X → Ω` is true exists as a monomorphism. -/
def HasTruthSets : Prop :=
  ∀ {X : C.Obj} (a : C.Hom X Ω.Ω),
    ∃ (A : C.Obj) (m : C.Hom A X), IsPullback m (T.bang A) a Ω.true_arrow

theorem isMono_of_truthSet {A X : C.Obj} {m : C.Hom A X} {a : C.Hom X Ω.Ω}
    (h : IsPullback m (T.bang A) a Ω.true_arrow) : IsMono m :=
  fun f g e => h.ext f g e ((T.unique _).trans (T.unique _).symm)

/-- The order is antisymmetric: two maps to `Ω` that are true at the same places agree. -/
theorem le_antisymm (hΩ : Ω.HasTruthSets) {X : C.Obj} {a b : C.Hom X Ω.Ω}
    (hab : Ω.le a b) (hba : Ω.le b a) : a = b := by
  obtain ⟨A, m, hm⟩ := hΩ a
  have hb : IsPullback m (T.bang A) b Ω.true_arrow := by
    refine ⟨hab _ m hm.comm, fun p q e => ?_, hm.ext⟩
    refine hm.lift p q ?_
    have hq : C.comp q Ω.true_arrow = Ω.trueAt _ := by rw [T.unique q]; rfl
    exact (hba _ p (e.trans hq)).trans hq.symm
  exact (Ω.chi_unique m (Ω.isMono_of_truthSet hm) a hm).trans
    (Ω.chi_unique m (Ω.isMono_of_truthSet hm) b hb).symm

/-- The truth value of the equation `x = y`. -/
def eqAt (Q : Products C) {X Z : C.Obj} (x y : C.Hom X Z) : C.Hom X Ω.Ω :=
  C.comp (Q.pair x y) (Ω.chi (Q.pair (C.id Z) (C.id Z)) (Q.isMono_diagonal Z))

theorem comp_eqAt (Q : Products C) {X Y Z : C.Obj} (f : C.Hom Y X) (x y : C.Hom X Z) :
    C.comp f (Ω.eqAt Q x y) = Ω.eqAt Q (C.comp f x) (C.comp f y) := by
  unfold eqAt
  rw [← C.comp_assoc, Q.comp_pair]

theorem eqAt_eq_true_iff (Q : Products C) {X Z : C.Obj} (x y : C.Hom X Z) :
    Ω.eqAt Q x y = Ω.trueAt X ↔ x = y := by
  constructor
  · intro h
    obtain ⟨r, hr, _⟩ := (Ω.isPullback _ (Q.isMono_diagonal Z)).lift _ _ h
    have h1 := _root_.congrArg (fun k => C.comp k (Q.fst Z Z)) hr
    have h2 := _root_.congrArg (fun k => C.comp k (Q.snd Z Z)) hr
    simp only [C.comp_assoc, Q.pair_fst, Q.pair_snd, C.comp_id_right] at h1 h2
    exact h1.symm.trans h2
  · rintro rfl
    have e : Q.pair x x = C.comp x (Q.pair (C.id Z) (C.id Z)) := by
      rw [Q.comp_pair, C.comp_id_right]
    unfold eqAt
    rw [e, C.comp_assoc, (Ω.isPullback _ (Q.isMono_diagonal Z)).comm]
    exact Ω.comp_trueAt x

end SubobjectClassifier

/-! ## Internal logic connectives via the subobject classifier -/

/-- The logical operations on a subobject classifier: maps `Ω × Ω → Ω` for "and", "or" and
"implies", with the laws that characterize them through the order on maps to `Ω`. -/
structure InternalLogic (C : Cat.{u,v}) (T : Terminal C) (Ω : SubobjectClassifier C T) where
  products : Products C
  andOp : C.Hom (products.prod Ω.Ω Ω.Ω) Ω.Ω
  orOp : C.Hom (products.prod Ω.Ω Ω.Ω) Ω.Ω
  impOp : C.Hom (products.prod Ω.Ω Ω.Ω) Ω.Ω
  negOp : C.Hom Ω.Ω Ω.Ω
  false_arrow : C.Hom T.one Ω.Ω
  /-- `a ∧ b` is the greatest lower bound. -/
  le_and_iff : ∀ {X : C.Obj} (c a b : C.Hom X Ω.Ω),
    Ω.le c (C.comp (products.pair a b) andOp) ↔ Ω.le c a ∧ Ω.le c b
  /-- `a ∨ b` is the least upper bound. -/
  or_le_iff : ∀ {X : C.Obj} (a b c : C.Hom X Ω.Ω),
    Ω.le (C.comp (products.pair a b) orOp) c ↔ Ω.le a c ∧ Ω.le b c
  /-- `c ≤ (a ⇒ b)` exactly when `c ∧ a ≤ b`. -/
  le_imp_iff : ∀ {X : C.Obj} (c a b : C.Hom X Ω.Ω),
    Ω.le c (C.comp (products.pair a b) impOp) ↔ Ω.le (C.comp (products.pair c a) andOp) b
  /-- False is below everything. -/
  false_le : ∀ {X : C.Obj} (a : C.Hom X Ω.Ω), Ω.le (C.comp (T.bang X) false_arrow) a
  /-- `¬ a` is `a ⇒ false`. -/
  neg_eq : ∀ {X : C.Obj} (a : C.Hom X Ω.Ω),
    C.comp a negOp = C.comp (products.pair a (C.comp (T.bang X) false_arrow)) impOp

variable {Ω : SubobjectClassifier C T}

namespace InternalLogic

variable (L : InternalLogic C T Ω)

/-- `a ∧ b` for two maps to `Ω`. -/
def and_ {X : C.Obj} (a b : C.Hom X Ω.Ω) : C.Hom X Ω.Ω := C.comp (L.products.pair a b) L.andOp

/-- `a ∨ b` for two maps to `Ω`. -/
def or_ {X : C.Obj} (a b : C.Hom X Ω.Ω) : C.Hom X Ω.Ω := C.comp (L.products.pair a b) L.orOp

/-- `a ⇒ b` for two maps to `Ω`. -/
def imp_ {X : C.Obj} (a b : C.Hom X Ω.Ω) : C.Hom X Ω.Ω := C.comp (L.products.pair a b) L.impOp

/-- `¬ a` for a map to `Ω`. -/
def neg_ {X : C.Obj} (a : C.Hom X Ω.Ω) : C.Hom X Ω.Ω := C.comp a L.negOp

/-- The map `X → Ω` that is false everywhere. -/
def falseAt (X : C.Obj) : C.Hom X Ω.Ω := C.comp (T.bang X) L.false_arrow

theorem comp_and {X Y : C.Obj} (f : C.Hom Y X) (a b : C.Hom X Ω.Ω) :
    C.comp f (L.and_ a b) = L.and_ (C.comp f a) (C.comp f b) := by
  unfold and_
  rw [← C.comp_assoc, L.products.comp_pair]

theorem comp_or {X Y : C.Obj} (f : C.Hom Y X) (a b : C.Hom X Ω.Ω) :
    C.comp f (L.or_ a b) = L.or_ (C.comp f a) (C.comp f b) := by
  unfold or_
  rw [← C.comp_assoc, L.products.comp_pair]

theorem comp_imp {X Y : C.Obj} (f : C.Hom Y X) (a b : C.Hom X Ω.Ω) :
    C.comp f (L.imp_ a b) = L.imp_ (C.comp f a) (C.comp f b) := by
  unfold imp_
  rw [← C.comp_assoc, L.products.comp_pair]

theorem comp_falseAt {X Y : C.Obj} (f : C.Hom Y X) :
    C.comp f (L.falseAt X) = L.falseAt Y := by
  unfold falseAt
  rw [← C.comp_assoc, T.unique (C.comp f _)]

theorem neg_eq_imp {X : C.Obj} (a : C.Hom X Ω.Ω) : L.neg_ a = L.imp_ a (L.falseAt X) :=
  L.neg_eq a

/-- `a ∧ b` is true exactly when `a` and `b` are true. -/
theorem and_eq_true_iff {X : C.Obj} (a b : C.Hom X Ω.Ω) :
    L.and_ a b = Ω.trueAt X ↔ a = Ω.trueAt X ∧ b = Ω.trueAt X := by
  rw [← Ω.trueAt_le_iff, ← Ω.trueAt_le_iff a, ← Ω.trueAt_le_iff b]
  exact L.le_and_iff _ a b

/-- `a ⇒ b` is true exactly when `a ≤ b`. -/
theorem imp_eq_true_iff {X : C.Obj} (a b : C.Hom X Ω.Ω) :
    L.imp_ a b = Ω.trueAt X ↔ Ω.le a b := by
  rw [← Ω.trueAt_le_iff]
  refine (L.le_imp_iff _ a b).trans ⟨fun h => Ω.le_trans ?_ h, fun h => Ω.le_trans ?_ h⟩
  · exact (L.le_and_iff _ _ _).2 ⟨Ω.le_trueAt a, Ω.le_refl a⟩
  · exact ((L.le_and_iff _ _ _).1 (Ω.le_refl _)).2

/-- `a ≤ a ∨ b`. -/
theorem le_or_left {X : C.Obj} (a b : C.Hom X Ω.Ω) : Ω.le a (L.or_ a b) :=
  ((L.or_le_iff a b _).1 (Ω.le_refl _)).1

/-- `b ≤ a ∨ b`. -/
theorem le_or_right {X : C.Obj} (a b : C.Hom X Ω.Ω) : Ω.le b (L.or_ a b) :=
  ((L.or_le_iff a b _).1 (Ω.le_refl _)).2

/-- `a ∧ b ≤ a`. -/
theorem and_le_left {X : C.Obj} (a b : C.Hom X Ω.Ω) : Ω.le (L.and_ a b) a :=
  ((L.le_and_iff _ a b).1 (Ω.le_refl _)).1

/-- `a ∧ b ≤ b`. -/
theorem and_le_right {X : C.Obj} (a b : C.Hom X Ω.Ω) : Ω.le (L.and_ a b) b :=
  ((L.le_and_iff _ a b).1 (Ω.le_refl _)).2

/-- The laws determine "and": two structures over the same products have the same operation. -/
theorem andOp_unique (hΩ : Ω.HasTruthSets) (L' : InternalLogic C T Ω)
    (h : L'.products = L.products) : HEq L'.andOp L.andOp := by
  obtain ⟨Q, a, o, i, n, f, h1, h2, h3, h4, h5⟩ := L
  obtain ⟨Q', a', o', i', n', f', h1', h2', h3', h4', h5'⟩ := L'
  subst h
  refine heq_of_eq ?_
  have e : Q'.pair (Q'.fst Ω.Ω Ω.Ω) (Q'.snd Ω.Ω Ω.Ω) = C.id _ :=
    Q'.pair_ext _ _ (by rw [Q'.pair_fst, C.comp_id_left]) (by rw [Q'.pair_snd, C.comp_id_left])
  have k1 := fun c => h1 c (Q'.fst Ω.Ω Ω.Ω) (Q'.snd Ω.Ω Ω.Ω)
  have k2 := fun c => h1' c (Q'.fst Ω.Ω Ω.Ω) (Q'.snd Ω.Ω Ω.Ω)
  simp only [e, C.comp_id_left] at k1 k2
  exact Ω.le_antisymm hΩ ((k1 _).2 ((k2 _).1 (Ω.le_refl _))) ((k2 _).2 ((k1 _).1 (Ω.le_refl _)))

/-- True and true is true. -/
theorem and_idempotent : L.and_ Ω.true_arrow Ω.true_arrow = Ω.true_arrow := by
  have h := (L.and_eq_true_iff (Ω.trueAt T.one) (Ω.trueAt T.one)).2 ⟨rfl, rfl⟩
  rwa [Ω.trueAt_one] at h

/-- True or anything is true. -/
theorem true_or {X : C.Obj} (b : C.Hom X Ω.Ω) : L.or_ (Ω.trueAt X) b = Ω.trueAt X :=
  (Ω.trueAt_le_iff _).1 (L.le_or_left _ b)

/-- True or true is true. -/
theorem or_absorb_true : L.or_ Ω.true_arrow Ω.true_arrow = Ω.true_arrow := by
  have h := L.true_or (Ω.trueAt T.one)
  rwa [Ω.trueAt_one] at h

/-- True implies true. -/
theorem imp_true_true : L.imp_ Ω.true_arrow Ω.true_arrow = Ω.true_arrow := by
  have h := (L.imp_eq_true_iff (Ω.trueAt T.one) _).2 (Ω.le_refl _)
  rwa [Ω.trueAt_one] at h

end InternalLogic

/-- `true ∧ true` is `true`. -/
noncomputable def and_idempotent_path (L : InternalLogic C T Ω) :
    Path (L.and_ Ω.true_arrow Ω.true_arrow) Ω.true_arrow :=
  eq_chain L.and_idempotent

/-- `true ∨ true` is `true`. -/
noncomputable def or_absorb_true_path (L : InternalLogic C T Ω) :
    Path (L.or_ Ω.true_arrow Ω.true_arrow) Ω.true_arrow :=
  eq_chain L.or_absorb_true

/-- `true ⇒ true` is `true`. -/
noncomputable def imp_true_true_path (L : InternalLogic C T Ω) :
    Path (L.imp_ Ω.true_arrow Ω.true_arrow) Ω.true_arrow :=
  eq_chain L.imp_true_true

theorem and_idempotent_path_toEq (L : InternalLogic C T Ω) :
    (and_idempotent_path L).toEq = L.and_idempotent := by
  simp

theorem or_absorb_true_path_toEq (L : InternalLogic C T Ω) :
    (or_absorb_true_path L).toEq = L.or_absorb_true := by
  simp

theorem imp_true_true_path_toEq (L : InternalLogic C T Ω) :
    (imp_true_true_path L).toEq = L.imp_true_true := by
  simp

/-- A conjunction of two true statements is true. -/
noncomputable def and_truth_chain (L : InternalLogic C T Ω) {X : C.Obj} {a b : C.Hom X Ω.Ω}
    (ha : Path a (Ω.trueAt X)) (hb : Path b (Ω.trueAt X)) :
    Path (L.and_ a b) (Ω.trueAt X) :=
  eq_chain ((L.and_eq_true_iff a b).2 ⟨ha.toEq, hb.toEq⟩)

/-- A disjunction whose first member is true is true. -/
noncomputable def or_truth_chain (L : InternalLogic C T Ω) {X : C.Obj} {a : C.Hom X Ω.Ω}
    (ha : Path a (Ω.trueAt X)) (b : C.Hom X Ω.Ω) :
    Path (L.or_ a b) (Ω.trueAt X) :=
  Path.trans (Path.congrArg (fun x => L.or_ x b) ha) (eq_chain (L.true_or b))

/-- Modus ponens: from `a` and `a ⇒ b` follows `b`. -/
noncomputable def imp_truth_chain (L : InternalLogic C T Ω) {X : C.Obj} {a b : C.Hom X Ω.Ω}
    (ha : Path a (Ω.trueAt X)) (hab : Path (L.imp_ a b) (Ω.trueAt X)) :
    Path b (Ω.trueAt X) :=
  eq_chain ((Ω.trueAt_le_iff b).1 (ha.toEq ▸ (L.imp_eq_true_iff a b).1 hab.toEq))

/-! ## Power objects -/

/-- Power objects: a relation "member of" on `P(A) × A` such that each map `φ : B × A → Ω`
comes from it along exactly one map `B → P(A)`. -/
structure PowerObject (C : Cat.{u,v}) (T : Terminal C) (Ω : SubobjectClassifier C T) where
  products : Products C
  pow : C.Obj → C.Obj
  /-- The membership relation. -/
  mem : (A : C.Obj) → C.Hom (products.prod (pow A) A) Ω.Ω
  transpose : {A B : C.Obj} → C.Hom (products.prod B A) Ω.Ω → C.Hom B (pow A)
  eval_transpose : ∀ {A B : C.Obj} (φ : C.Hom (products.prod B A) Ω.Ω),
    C.comp (products.map (transpose φ) (C.id A)) (mem A) = φ
  transpose_unique : ∀ {A B : C.Obj} (φ : C.Hom (products.prod B A) Ω.Ω) (t : C.Hom B (pow A)),
    C.comp (products.map t (C.id A)) (mem A) = φ → t = transpose φ

variable {P : PowerObject C T Ω}

namespace PowerObject

/-- Evaluation of a predicate at an element, which is the membership relation. -/
abbrev eval (P : PowerObject C T Ω) (A : C.Obj) : C.Hom (P.products.prod (P.pow A) A) Ω.Ω :=
  P.mem A

/-- Membership comes from itself along the identity of `P(A)`. -/
theorem transpose_mem (P : PowerObject C T Ω) (A : C.Obj) :
    P.transpose (P.mem A) = C.id (P.pow A) :=
  (P.transpose_unique _ _ (by rw [P.products.map_id, C.comp_id_left])).symm

/-- The transpose of a relation is natural in `B`. -/
theorem transpose_comp (P : PowerObject C T Ω) {A B B' : C.Obj} (g : C.Hom B' B)
    (φ : C.Hom (P.products.prod B A) Ω.Ω) :
    P.transpose (C.comp (P.products.map g (C.id A)) φ) = C.comp g (P.transpose φ) := by
  refine (P.transpose_unique _ _ ?_).symm
  have h : P.products.map (C.comp g (P.transpose φ)) (C.id A)
      = C.comp (P.products.map g (C.id A)) (P.products.map (P.transpose φ) (C.id A)) := by
    show _ = C.comp (P.products.pair _ _) _
    rw [P.products.pair_map]
    unfold Products.map
    simp only [C.comp_assoc, C.comp_id_right]
  rw [h, C.comp_assoc, P.eval_transpose]

/-- The map that sends an element to its singleton. -/
def singleton (P : PowerObject C T Ω) (A : C.Obj) : C.Hom A (P.pow A) :=
  P.transpose (Ω.chi (P.products.pair (C.id A) (C.id A)) (P.products.isMono_diagonal A))

/-- The members of a singleton: the relation is the equality of `A`. -/
theorem singleton_mem (P : PowerObject C T Ω) (A : C.Obj) :
    C.comp (P.products.map (P.singleton A) (C.id A)) (P.mem A)
      = Ω.chi (P.products.pair (C.id A) (C.id A)) (P.products.isMono_diagonal A) :=
  P.eval_transpose _

end PowerObject

/-- Evaluating the transpose of `φ` gives `φ`. -/
noncomputable def eval_transpose_path {A B : C.Obj} (φ : C.Hom (P.products.prod B A) Ω.Ω) :
    Path (C.comp (P.products.map (P.transpose φ) (C.id A)) (P.eval A)) φ :=
  eq_chain (P.eval_transpose φ)

theorem eval_transpose_path_toEq {A B : C.Obj} (φ : C.Hom (P.products.prod B A) Ω.Ω) :
    (eval_transpose_path (P := P) φ).toEq = P.eval_transpose φ := by
  simp

/-- Membership comes from itself along the identity of `P(A)`, as a path. -/
noncomputable def pow_self_classify (A : C.Obj) :
    Path (P.transpose (P.mem A)) (C.id (P.pow A)) :=
  eq_chain (P.transpose_mem A)

theorem pow_self_classify_toEq (A : C.Obj) :
    (pow_self_classify (P := P) A).toEq = P.transpose_mem A := by
  simp

/-! ## Mitchell-Bénabou language -/

/-- An interpretation of a propositional language in the truth values `1 → Ω`, with one clause
for each connective.  This is the part of the Mitchell-Bénabou language without variables: terms
are only names for objects, and there are no quantifiers and no membership formulas. -/
structure MBLanguage (C : Cat.{u,v}) (T : Terminal C) (Ω : SubobjectClassifier C T) where
  logic : InternalLogic C T Ω
  Term : Type u
  Formula : Type u
  interpTerm : Term → C.Obj
  interpFormula : Formula → C.Hom T.one Ω.Ω
  andFormula : Formula → Formula → Formula
  orFormula : Formula → Formula → Formula
  impFormula : Formula → Formula → Formula
  negFormula : Formula → Formula
  trueFormula : Formula
  falseFormula : Formula
  true_interp : interpFormula trueFormula = Ω.true_arrow
  false_interp : interpFormula falseFormula = logic.false_arrow
  and_interp : ∀ φ ψ, interpFormula (andFormula φ ψ)
    = logic.and_ (interpFormula φ) (interpFormula ψ)
  or_interp : ∀ φ ψ, interpFormula (orFormula φ ψ)
    = logic.or_ (interpFormula φ) (interpFormula ψ)
  imp_interp : ∀ φ ψ, interpFormula (impFormula φ ψ)
    = logic.imp_ (interpFormula φ) (interpFormula ψ)
  neg_interp : ∀ φ, interpFormula (negFormula φ) = logic.neg_ (interpFormula φ)

/-- The formulas built from atoms by the connectives. -/
inductive PropFormula (α : Type u) : Type u
  | atom : α → PropFormula α
  | true_ : PropFormula α
  | false_ : PropFormula α
  | and_ : PropFormula α → PropFormula α → PropFormula α
  | or_ : PropFormula α → PropFormula α → PropFormula α
  | imp_ : PropFormula α → PropFormula α → PropFormula α
  | neg_ : PropFormula α → PropFormula α

/-- The truth value of a formula when the truth values of the atoms are given. -/
def PropFormula.interp (L : InternalLogic C T Ω) {α : Type u} (v : α → C.Hom T.one Ω.Ω) :
    PropFormula α → C.Hom T.one Ω.Ω
  | atom a => v a
  | true_ => Ω.true_arrow
  | false_ => L.false_arrow
  | and_ φ ψ => L.and_ (φ.interp L v) (ψ.interp L v)
  | or_ φ ψ => L.or_ (φ.interp L v) (ψ.interp L v)
  | imp_ φ ψ => L.imp_ (φ.interp L v) (ψ.interp L v)
  | neg_ φ => L.neg_ (φ.interp L v)

/-- The language with a given set of atoms, one term for each object, and given truth values of
the atoms. -/
def MBLanguage.ofAtoms (L : InternalLogic C T Ω) {α : Type u} (v : α → C.Hom T.one Ω.Ω) :
    MBLanguage C T Ω where
  logic := L
  Term := C.Obj
  Formula := PropFormula α
  interpTerm := fun A => A
  interpFormula := PropFormula.interp L v
  andFormula := .and_
  orFormula := .or_
  impFormula := .imp_
  negFormula := .neg_
  trueFormula := .true_
  falseFormula := .false_
  true_interp := rfl
  false_interp := rfl
  and_interp := fun _ _ => rfl
  or_interp := fun _ _ => rfl
  imp_interp := fun _ _ => rfl
  neg_interp := fun _ => rfl

variable {MB : MBLanguage C T Ω}

/-- The constant path at the object named by a term. -/
noncomputable def mb_term_interp_path (t : MB.Term) :
    Path (MB.interpTerm t) (MB.interpTerm t) :=
  Path.refl (MB.interpTerm t)

/-- The constant path at the truth value of a formula. -/
noncomputable def mb_formula_interp_path (φ : MB.Formula) :
    Path (MB.interpFormula φ) (MB.interpFormula φ) :=
  Path.refl (MB.interpFormula φ)

/-- The formula `true` is interpreted as the arrow `true`. -/
noncomputable def mb_true_interp_path :
    Path (MB.interpFormula MB.trueFormula) Ω.true_arrow :=
  eq_chain MB.true_interp

theorem mb_true_interp_path_toEq :
    (mb_true_interp_path (MB := MB)).toEq = MB.true_interp := by
  simp

/-- `φ and ψ` holds exactly when both hold. -/
theorem mb_and_holds_iff (φ ψ : MB.Formula) :
    MB.interpFormula (MB.andFormula φ ψ) = Ω.true_arrow ↔
      MB.interpFormula φ = Ω.true_arrow ∧ MB.interpFormula ψ = Ω.true_arrow := by
  rw [MB.and_interp, ← Ω.trueAt_one]
  exact MB.logic.and_eq_true_iff _ _

/-- `φ implies ψ` holds exactly when the truth value of `φ` is below that of `ψ`. -/
theorem mb_imp_holds_iff (φ ψ : MB.Formula) :
    MB.interpFormula (MB.impFormula φ ψ) = Ω.true_arrow ↔
      Ω.le (MB.interpFormula φ) (MB.interpFormula ψ) := by
  rw [MB.imp_interp, ← Ω.trueAt_one]
  exact MB.logic.imp_eq_true_iff _ _

/-- Congruence for "and": the truth value depends only on the truth values of the parts. -/
noncomputable def mb_and_congruence {φ φ' ψ ψ' : MB.Formula}
    (h : Path (MB.interpFormula φ) (MB.interpFormula φ'))
    (k : Path (MB.interpFormula ψ) (MB.interpFormula ψ')) :
    Path (MB.interpFormula (MB.andFormula φ ψ)) (MB.interpFormula (MB.andFormula φ' ψ')) :=
  Path.trans (eq_chain (MB.and_interp φ ψ))
    (Path.trans (Path.congrArg (fun x => MB.logic.and_ x _) h)
      (Path.trans (Path.congrArg (fun x => MB.logic.and_ _ x) k)
        (Path.symm (eq_chain (MB.and_interp φ' ψ')))))

/-- Congruence for "or". -/
noncomputable def mb_or_congruence {φ φ' ψ ψ' : MB.Formula}
    (h : Path (MB.interpFormula φ) (MB.interpFormula φ'))
    (k : Path (MB.interpFormula ψ) (MB.interpFormula ψ')) :
    Path (MB.interpFormula (MB.orFormula φ ψ)) (MB.interpFormula (MB.orFormula φ' ψ')) :=
  Path.trans (eq_chain (MB.or_interp φ ψ))
    (Path.trans (Path.congrArg (fun x => MB.logic.or_ x _) h)
      (Path.trans (Path.congrArg (fun x => MB.logic.or_ _ x) k)
        (Path.symm (eq_chain (MB.or_interp φ' ψ')))))

/-- Congruence for "implies". -/
noncomputable def mb_imp_congruence {φ φ' ψ ψ' : MB.Formula}
    (h : Path (MB.interpFormula φ) (MB.interpFormula φ'))
    (k : Path (MB.interpFormula ψ) (MB.interpFormula ψ')) :
    Path (MB.interpFormula (MB.impFormula φ ψ)) (MB.interpFormula (MB.impFormula φ' ψ')) :=
  Path.trans (eq_chain (MB.imp_interp φ ψ))
    (Path.trans (Path.congrArg (fun x => MB.logic.imp_ x _) h)
      (Path.trans (Path.congrArg (fun x => MB.logic.imp_ _ x) k)
        (Path.symm (eq_chain (MB.imp_interp φ' ψ')))))

/-- Congruence for "not". -/
noncomputable def mb_neg_congruence {φ φ' : MB.Formula}
    (h : Path (MB.interpFormula φ) (MB.interpFormula φ')) :
    Path (MB.interpFormula (MB.negFormula φ)) (MB.interpFormula (MB.negFormula φ')) :=
  Path.trans (eq_chain (MB.neg_interp φ))
    (Path.trans (Path.congrArg MB.logic.neg_ h) (Path.symm (eq_chain (MB.neg_interp φ'))))

theorem mb_and_congruence_toEq {φ φ' ψ ψ' : MB.Formula}
    (h : Path (MB.interpFormula φ) (MB.interpFormula φ'))
    (k : Path (MB.interpFormula ψ) (MB.interpFormula ψ')) :
    (mb_and_congruence h k).toEq =
      ((MB.and_interp φ ψ).trans (h.toEq ▸ k.toEq ▸ rfl)).trans (MB.and_interp φ' ψ').symm := rfl

theorem mb_or_congruence_toEq {φ φ' ψ ψ' : MB.Formula}
    (h : Path (MB.interpFormula φ) (MB.interpFormula φ'))
    (k : Path (MB.interpFormula ψ) (MB.interpFormula ψ')) :
    (mb_or_congruence h k).toEq =
      ((MB.or_interp φ ψ).trans (h.toEq ▸ k.toEq ▸ rfl)).trans (MB.or_interp φ' ψ').symm := rfl

theorem mb_imp_congruence_toEq {φ φ' ψ ψ' : MB.Formula}
    (h : Path (MB.interpFormula φ) (MB.interpFormula φ'))
    (k : Path (MB.interpFormula ψ) (MB.interpFormula ψ')) :
    (mb_imp_congruence h k).toEq =
      ((MB.imp_interp φ ψ).trans (h.toEq ▸ k.toEq ▸ rfl)).trans (MB.imp_interp φ' ψ').symm := rfl

theorem mb_neg_congruence_toEq {φ φ' : MB.Formula}
    (h : Path (MB.interpFormula φ) (MB.interpFormula φ')) :
    (mb_neg_congruence h).toEq =
      ((MB.neg_interp φ).trans (h.toEq ▸ rfl)).trans (MB.neg_interp φ').symm := rfl

/-! ## Heyting algebras -/

/-- A Heyting algebra: a partial order with a greatest and a least element, binary greatest lower
and least upper bounds, and an implication with `c ≤ (a ⇒ b)` exactly when `c ∧ a ≤ b`. -/
structure HeytingAlgebra where
  carrier : Type u
  le : carrier → carrier → Prop
  top_ : carrier
  bot_ : carrier
  meet_ : carrier → carrier → carrier
  join_ : carrier → carrier → carrier
  imp_ : carrier → carrier → carrier
  le_refl : ∀ (a : carrier), le a a
  le_trans : ∀ {a b c : carrier}, le a b → le b c → le a c
  le_antisymm : ∀ {a b : carrier}, le a b → le b a → a = b
  le_top : ∀ (a : carrier), le a top_
  bot_le : ∀ (a : carrier), le bot_ a
  le_meet_iff : ∀ (c a b : carrier), le c (meet_ a b) ↔ le c a ∧ le c b
  join_le_iff : ∀ (a b c : carrier), le (join_ a b) c ↔ le a c ∧ le b c
  le_imp_iff : ∀ (c a b : carrier), le c (imp_ a b) ↔ le (meet_ c a) b

namespace HeytingAlgebra

variable (HA : HeytingAlgebra.{u})

theorem meet_le_left (a b : HA.carrier) : HA.le (HA.meet_ a b) a :=
  ((HA.le_meet_iff _ a b).1 (HA.le_refl _)).1

theorem meet_le_right (a b : HA.carrier) : HA.le (HA.meet_ a b) b :=
  ((HA.le_meet_iff _ a b).1 (HA.le_refl _)).2

theorem le_join_left (a b : HA.carrier) : HA.le a (HA.join_ a b) :=
  ((HA.join_le_iff a b _).1 (HA.le_refl _)).1

theorem le_join_right (a b : HA.carrier) : HA.le b (HA.join_ a b) :=
  ((HA.join_le_iff a b _).1 (HA.le_refl _)).2

theorem meet_comm (a b : HA.carrier) : HA.meet_ a b = HA.meet_ b a :=
  HA.le_antisymm ((HA.le_meet_iff _ _ _).2 ⟨HA.meet_le_right a b, HA.meet_le_left a b⟩)
    ((HA.le_meet_iff _ _ _).2 ⟨HA.meet_le_right b a, HA.meet_le_left b a⟩)

theorem join_comm (a b : HA.carrier) : HA.join_ a b = HA.join_ b a :=
  HA.le_antisymm ((HA.join_le_iff _ _ _).2 ⟨HA.le_join_right b a, HA.le_join_left b a⟩)
    ((HA.join_le_iff _ _ _).2 ⟨HA.le_join_right a b, HA.le_join_left a b⟩)

theorem meet_top (a : HA.carrier) : HA.meet_ a HA.top_ = a :=
  HA.le_antisymm (HA.meet_le_left _ _) ((HA.le_meet_iff _ _ _).2 ⟨HA.le_refl a, HA.le_top a⟩)

theorem join_bot (a : HA.carrier) : HA.join_ a HA.bot_ = a :=
  HA.le_antisymm ((HA.join_le_iff _ _ _).2 ⟨HA.le_refl a, HA.bot_le a⟩) (HA.le_join_left _ _)

/-- The order can be read off from the meet. -/
theorem le_iff_meet_eq (a b : HA.carrier) : HA.le a b ↔ HA.meet_ a b = a :=
  ⟨fun h => HA.le_antisymm (HA.meet_le_left _ _) ((HA.le_meet_iff _ _ _).2 ⟨HA.le_refl a, h⟩),
    fun h => h ▸ HA.meet_le_right a b⟩

/-- `a ∧ (a ⇒ b) ≤ b`. -/
theorem meet_imp_le (a b : HA.carrier) : HA.le (HA.meet_ a (HA.imp_ a b)) b := by
  rw [HA.meet_comm]
  exact (HA.le_imp_iff _ a b).1 (HA.le_refl _)

/-- A Heyting algebra is a distributive lattice. -/
theorem distribute (a b c : HA.carrier) :
    HA.meet_ a (HA.join_ b c) = HA.join_ (HA.meet_ a b) (HA.meet_ a c) := by
  refine HA.le_antisymm ?_ ?_
  · rw [HA.meet_comm]
    refine (HA.le_imp_iff _ _ _).1 ((HA.join_le_iff _ _ _).2 ⟨?_, ?_⟩)
    · refine (HA.le_imp_iff _ _ _).2 ?_
      rw [HA.meet_comm]
      exact HA.le_join_left _ _
    · refine (HA.le_imp_iff _ _ _).2 ?_
      rw [HA.meet_comm]
      exact HA.le_join_right _ _
  · refine (HA.join_le_iff _ _ _).2 ⟨(HA.le_meet_iff _ _ _).2 ⟨HA.meet_le_left _ _, ?_⟩,
      (HA.le_meet_iff _ _ _).2 ⟨HA.meet_le_left _ _, ?_⟩⟩
    · exact HA.le_trans (HA.meet_le_right _ _) (HA.le_join_left _ _)
    · exact HA.le_trans (HA.meet_le_right _ _) (HA.le_join_right _ _)

end HeytingAlgebra

/-- Meet is commutative. -/
noncomputable def heyting_meet_comm_path (HA : HeytingAlgebra) (a b : HA.carrier) :
    Path (HA.meet_ a b) (HA.meet_ b a) :=
  eq_chain (HA.meet_comm a b)

/-- Join is commutative. -/
noncomputable def heyting_join_comm_path (HA : HeytingAlgebra) (a b : HA.carrier) :
    Path (HA.join_ a b) (HA.join_ b a) :=
  eq_chain (HA.join_comm a b)

/-- The top element is a unit for meet. -/
noncomputable def heyting_meet_top_path (HA : HeytingAlgebra) (a : HA.carrier) :
    Path (HA.meet_ a HA.top_) a :=
  eq_chain (HA.meet_top a)

/-- The bottom element is a unit for join. -/
noncomputable def heyting_join_bot_path (HA : HeytingAlgebra) (a : HA.carrier) :
    Path (HA.join_ a HA.bot_) a :=
  eq_chain (HA.join_bot a)

theorem heyting_meet_comm_path_toEq (HA : HeytingAlgebra) (a b : HA.carrier) :
    (heyting_meet_comm_path HA a b).toEq = HA.meet_comm a b := by
  simp

theorem heyting_join_comm_path_toEq (HA : HeytingAlgebra) (a b : HA.carrier) :
    (heyting_join_comm_path HA a b).toEq = HA.join_comm a b := by
  simp

theorem heyting_meet_top_path_toEq (HA : HeytingAlgebra) (a : HA.carrier) :
    (heyting_meet_top_path HA a).toEq = HA.meet_top a := by
  simp

theorem heyting_join_bot_path_toEq (HA : HeytingAlgebra) (a : HA.carrier) :
    (heyting_join_bot_path HA a).toEq = HA.join_bot a := by
  simp

/-- Meet double commutativity: swapping twice returns to start. -/
noncomputable def heyting_meet_double_comm (HA : HeytingAlgebra) (a b : HA.carrier) :
    Path (HA.meet_ a b) (HA.meet_ a b) :=
  Path.trans (heyting_meet_comm_path HA a b) (heyting_meet_comm_path HA b a)

theorem heyting_meet_double_comm_toEq (HA : HeytingAlgebra) (a b : HA.carrier) :
    (heyting_meet_double_comm HA a b).toEq =
      Eq.trans (HA.meet_comm a b) (HA.meet_comm b a) := rfl

/-- Join double commutativity. -/
noncomputable def heyting_join_double_comm (HA : HeytingAlgebra) (a b : HA.carrier) :
    Path (HA.join_ a b) (HA.join_ a b) :=
  Path.trans (heyting_join_comm_path HA a b) (heyting_join_comm_path HA b a)

theorem heyting_join_double_comm_toEq (HA : HeytingAlgebra) (a b : HA.carrier) :
    (heyting_join_double_comm HA a b).toEq =
      Eq.trans (HA.join_comm a b) (HA.join_comm b a) := rfl

/-- CongrArg path for meet: congruence in left argument. -/
noncomputable def heyting_meet_congrArg_left (HA : HeytingAlgebra)
    {a a' : HA.carrier} (h : Path a a') (b : HA.carrier) :
    Path (HA.meet_ a b) (HA.meet_ a' b) :=
  Path.congrArg (fun x => HA.meet_ x b) h

/-- CongrArg path for meet: congruence in right argument. -/
noncomputable def heyting_meet_congrArg_right (HA : HeytingAlgebra)
    (a : HA.carrier) {b b' : HA.carrier} (h : Path b b') :
    Path (HA.meet_ a b) (HA.meet_ a b') :=
  Path.congrArg (fun x => HA.meet_ a x) h

/-- CongrArg path for join: congruence in left argument. -/
noncomputable def heyting_join_congrArg_left (HA : HeytingAlgebra)
    {a a' : HA.carrier} (h : Path a a') (b : HA.carrier) :
    Path (HA.join_ a b) (HA.join_ a' b) :=
  Path.congrArg (fun x => HA.join_ x b) h

/-- CongrArg path for join: congruence in right argument. -/
noncomputable def heyting_join_congrArg_right (HA : HeytingAlgebra)
    (a : HA.carrier) {b b' : HA.carrier} (h : Path b b') :
    Path (HA.join_ a b) (HA.join_ a b') :=
  Path.congrArg (fun x => HA.join_ a x) h

/-! ## Lawvere hyperdoctrines -/

/-- The propositional part of a hyperdoctrine: a functor from `C^op` to Heyting algebras.  The
predicates on each object form a Heyting algebra, and substitution preserves the operations.
`QuantifiedHyperdoctrine` adds the quantifiers. -/
structure Hyperdoctrine (C : Cat.{u,v}) where
  Pred : C.Obj → Type w
  subst : {A B : C.Obj} → C.Hom A B → Pred B → Pred A
  le : {A : C.Obj} → Pred A → Pred A → Prop
  top : (A : C.Obj) → Pred A
  bot : (A : C.Obj) → Pred A
  meet : {A : C.Obj} → Pred A → Pred A → Pred A
  join : {A : C.Obj} → Pred A → Pred A → Pred A
  imp : {A : C.Obj} → Pred A → Pred A → Pred A
  le_refl : ∀ {A : C.Obj} (φ : Pred A), le φ φ
  le_trans : ∀ {A : C.Obj} {φ ψ χ : Pred A}, le φ ψ → le ψ χ → le φ χ
  le_antisymm : ∀ {A : C.Obj} {φ ψ : Pred A}, le φ ψ → le ψ φ → φ = ψ
  le_top : ∀ {A : C.Obj} (φ : Pred A), le φ (top A)
  bot_le : ∀ {A : C.Obj} (φ : Pred A), le (bot A) φ
  le_meet_iff : ∀ {A : C.Obj} (χ φ ψ : Pred A), le χ (meet φ ψ) ↔ le χ φ ∧ le χ ψ
  join_le_iff : ∀ {A : C.Obj} (φ ψ χ : Pred A), le (join φ ψ) χ ↔ le φ χ ∧ le ψ χ
  le_imp_iff : ∀ {A : C.Obj} (χ φ ψ : Pred A), le χ (imp φ ψ) ↔ le (meet χ φ) ψ
  subst_id : ∀ {A : C.Obj} (φ : Pred A), subst (C.id A) φ = φ
  subst_comp : ∀ {A B D : C.Obj} (f : C.Hom A B) (g : C.Hom B D) (φ : Pred D),
    subst (C.comp f g) φ = subst f (subst g φ)
  subst_meet : ∀ {A B : C.Obj} (f : C.Hom A B) (φ ψ : Pred B),
    subst f (meet φ ψ) = meet (subst f φ) (subst f ψ)
  subst_join : ∀ {A B : C.Obj} (f : C.Hom A B) (φ ψ : Pred B),
    subst f (join φ ψ) = join (subst f φ) (subst f ψ)
  subst_imp : ∀ {A B : C.Obj} (f : C.Hom A B) (φ ψ : Pred B),
    subst f (imp φ ψ) = imp (subst f φ) (subst f ψ)
  subst_top : ∀ {A B : C.Obj} (f : C.Hom A B), subst f (top B) = top A
  subst_bot : ∀ {A B : C.Obj} (f : C.Hom A B), subst f (bot B) = bot A

namespace Hyperdoctrine

variable (H : Hyperdoctrine.{u, v, w} C)

/-- The Heyting algebra of predicates on `A`. -/
def fibre (A : C.Obj) : HeytingAlgebra.{w} where
  carrier := H.Pred A
  le := H.le
  top_ := H.top A
  bot_ := H.bot A
  meet_ := H.meet
  join_ := H.join
  imp_ := H.imp
  le_refl := H.le_refl
  le_trans := H.le_trans
  le_antisymm := H.le_antisymm
  le_top := H.le_top
  bot_le := H.bot_le
  le_meet_iff := H.le_meet_iff
  join_le_iff := H.join_le_iff
  le_imp_iff := H.le_imp_iff

/-- Substitution is monotone. -/
theorem subst_mono {A B : C.Obj} (f : C.Hom A B) {φ ψ : H.Pred B} (h : H.le φ ψ) :
    H.le (H.subst f φ) (H.subst f ψ) := by
  have e : H.meet φ ψ = φ := ((H.fibre B).le_iff_meet_eq φ ψ).1 h
  refine ((H.fibre A).le_iff_meet_eq (H.subst f φ) (H.subst f ψ)).2 ?_
  exact (H.subst_meet f φ ψ).symm.trans (_root_.congrArg _ e)

end Hyperdoctrine

variable {H : Hyperdoctrine C}

/-- Substitution preserves identity path. -/
noncomputable def subst_id_path {A : C.Obj} (φ : H.Pred A) :
    Path (H.subst (C.id A) φ) φ :=
  eq_chain (H.subst_id φ)

/-- Substitution composition path: functoriality. -/
noncomputable def subst_comp_path {A B D : C.Obj}
    (f : C.Hom A B) (g : C.Hom B D) (φ : H.Pred D) :
    Path (H.subst (C.comp f g) φ) (H.subst f (H.subst g φ)) :=
  eq_chain (H.subst_comp f g φ)

/-- Substitution distributes over meet. -/
noncomputable def subst_meet_path {A B : C.Obj}
    (f : C.Hom A B) (φ ψ : H.Pred B) :
    Path (H.subst f (H.meet φ ψ)) (H.meet (H.subst f φ) (H.subst f ψ)) :=
  eq_chain (H.subst_meet f φ ψ)

/-- Substitution distributes over join. -/
noncomputable def subst_join_path {A B : C.Obj}
    (f : C.Hom A B) (φ ψ : H.Pred B) :
    Path (H.subst f (H.join φ ψ)) (H.join (H.subst f φ) (H.subst f ψ)) :=
  eq_chain (H.subst_join f φ ψ)

/-- Substitution commutes with implication. -/
noncomputable def subst_imp_path {A B : C.Obj}
    (f : C.Hom A B) (φ ψ : H.Pred B) :
    Path (H.subst f (H.imp φ ψ)) (H.imp (H.subst f φ) (H.subst f ψ)) :=
  eq_chain (H.subst_imp f φ ψ)

/-- Substitution preserves top element. -/
noncomputable def subst_top_path {A B : C.Obj} (f : C.Hom A B) :
    Path (H.subst f (H.top B)) (H.top A) :=
  eq_chain (H.subst_top f)

/-- Substitution preserves bottom element. -/
noncomputable def subst_bot_path {A B : C.Obj} (f : C.Hom A B) :
    Path (H.subst f (H.bot B)) (H.bot A) :=
  eq_chain (H.subst_bot f)

theorem subst_id_path_toEq {A : C.Obj} (φ : H.Pred A) :
    (subst_id_path (H := H) φ).toEq = H.subst_id φ := by
  simp

theorem subst_comp_path_toEq {A B D : C.Obj}
    (f : C.Hom A B) (g : C.Hom B D) (φ : H.Pred D) :
    (subst_comp_path (H := H) f g φ).toEq = H.subst_comp f g φ := by
  simp

theorem subst_meet_path_toEq {A B : C.Obj}
    (f : C.Hom A B) (φ ψ : H.Pred B) :
    (subst_meet_path (H := H) f φ ψ).toEq = H.subst_meet f φ ψ := by
  simp

theorem subst_join_path_toEq {A B : C.Obj}
    (f : C.Hom A B) (φ ψ : H.Pred B) :
    (subst_join_path (H := H) f φ ψ).toEq = H.subst_join f φ ψ := by
  simp

theorem subst_top_path_toEq {A B : C.Obj} (f : C.Hom A B) :
    (subst_top_path (H := H) f).toEq = H.subst_top f := by
  simp

theorem subst_bot_path_toEq {A B : C.Obj} (f : C.Hom A B) :
    (subst_bot_path (H := H) f).toEq = H.subst_bot f := by
  simp

/-- Triple substitution coherence: f ∘ g ∘ h. -/
noncomputable def subst_triple_coherence {A B D E : C.Obj}
    (f : C.Hom A B) (g : C.Hom B D) (h : C.Hom D E) (φ : H.Pred E) :
    Path (H.subst (C.comp (C.comp f g) h) φ)
         (H.subst f (H.subst g (H.subst h φ))) :=
  Path.trans
    (eq_chain (H.subst_comp (C.comp f g) h φ))
    (eq_chain (H.subst_comp f g (H.subst h φ)))

theorem subst_triple_coherence_consistent {A B D E : C.Obj}
    (f : C.Hom A B) (g : C.Hom B D) (h : C.Hom D E) (φ : H.Pred E) :
    (subst_triple_coherence (H := H) f g h φ).toEq =
      Eq.trans (H.subst_comp (C.comp f g) h φ)
               (H.subst_comp f g (H.subst h φ)) := by
  simp

/-- Substitution along associativity path. -/
noncomputable def subst_assoc_path {A B D E : C.Obj}
    (f : C.Hom A B) (g : C.Hom B D) (h : C.Hom D E) (φ : H.Pred E) :
    Path (H.subst (C.comp (C.comp f g) h) φ)
         (H.subst (C.comp f (C.comp g h)) φ) :=
  Path.congrArg (fun m => H.subst m φ) (comp_assoc_path f g h)

theorem subst_assoc_path_toEq {A B D E : C.Obj}
    (f : C.Hom A B) (g : C.Hom B D) (h : C.Hom D E) (φ : H.Pred E) :
    (subst_assoc_path (H := H) f g h φ).toEq =
      _root_.congrArg (fun m => H.subst m φ) (C.comp_assoc f g h) := rfl

/-- The meet with the greatest predicate. -/
noncomputable def meet_top_chain {A : C.Obj} (φ : H.Pred A) :
    Path (H.meet φ (H.top A)) φ :=
  eq_chain ((H.fibre A).meet_top φ)

/-- The join with the least predicate. -/
noncomputable def join_bot_chain {A : C.Obj} (φ : H.Pred A) :
    Path (H.join φ (H.bot A)) φ :=
  eq_chain ((H.fibre A).join_bot φ)

/-! ## Quantifiers in hyperdoctrines -/

/-- A hyperdoctrine with quantifiers along every arrow: `∃` is left adjoint and `∀` is right
adjoint to substitution, and `∃` commutes with substitution along pullback squares
(Beck-Chevalley).  For the subsets over the category of types the condition fails for squares that
only commute; see `beck_chevalley_needs_pullback` in `SetModel.lean`. -/
structure QuantifiedHyperdoctrine (C : Cat.{u,v}) extends Hyperdoctrine.{u, v, w} C where
  exists_ : {A B : C.Obj} → C.Hom A B → Pred A → Pred B
  forall_ : {A B : C.Obj} → C.Hom A B → Pred A → Pred B
  exists_le_iff : ∀ {A B : C.Obj} (f : C.Hom A B) (φ : Pred A) (ψ : Pred B),
    le (exists_ f φ) ψ ↔ le φ (subst f ψ)
  le_forall_iff : ∀ {A B : C.Obj} (f : C.Hom A B) (ψ : Pred B) (φ : Pred A),
    le ψ (forall_ f φ) ↔ le (subst f ψ) φ
  beck_chevalley_exists : ∀ {A B D E : C.Obj}
    (f : C.Hom A B) (g : C.Hom D E) (h : C.Hom A D) (k : C.Hom B E)
    (_sq : IsPullback f h k g) (φ : Pred D),
    subst k (exists_ g φ) = exists_ f (subst h φ)

namespace QuantifiedHyperdoctrine

variable (QH : QuantifiedHyperdoctrine.{u, v, w} C)

/-- Substitution, under its older name. -/
abbrev substQ {A B : C.Obj} (f : C.Hom A B) (φ : QH.Pred B) : QH.Pred A := QH.subst f φ

/-- Conjunction, under its older name. -/
abbrev meetQ {A : C.Obj} (φ ψ : QH.Pred A) : QH.Pred A := QH.meet φ ψ

/-- Frobenius reciprocity follows from the adjunction and the implication. -/
theorem frobenius {A B : C.Obj} (f : C.Hom A B) (φ : QH.Pred A) (ψ : QH.Pred B) :
    QH.exists_ f (QH.meetQ φ (QH.substQ f ψ)) = QH.meetQ (QH.exists_ f φ) ψ := by
  have unit : ∀ χ : QH.Pred A, QH.le χ (QH.subst f (QH.exists_ f χ)) :=
    fun χ => (QH.exists_le_iff f χ _).1 (QH.le_refl _)
  refine QH.le_antisymm ?_ ?_
  · refine (QH.exists_le_iff f _ _).2 ?_
    rw [QH.subst_meet]
    refine (QH.le_meet_iff _ _ _).2 ⟨?_, (QH.fibre A).meet_le_right φ _⟩
    exact QH.le_trans ((QH.fibre A).meet_le_left φ _) (unit φ)
  · refine (QH.le_imp_iff _ _ _).1 ((QH.exists_le_iff f _ _).2 ?_)
    rw [QH.subst_imp]
    exact (QH.le_imp_iff _ _ _).2 (unit _)

/-- The Beck-Chevalley condition for `∀` follows from the one for `∃`. -/
theorem beck_chevalley_forall {A B D E : C.Obj}
    (f : C.Hom A B) (g : C.Hom D E) (h : C.Hom A D) (k : C.Hom B E)
    (sq : IsPullback f h k g) (φ : QH.Pred B) :
    QH.subst g (QH.forall_ k φ) = QH.forall_ h (QH.subst f φ) := by
  have key : ∀ χ : QH.Pred D,
      QH.le χ (QH.subst g (QH.forall_ k φ)) ↔ QH.le χ (QH.forall_ h (QH.subst f φ)) := by
    intro χ
    rw [← QH.exists_le_iff, QH.le_forall_iff, QH.beck_chevalley_exists f g h k sq,
      QH.exists_le_iff, QH.le_forall_iff]
  exact QH.le_antisymm ((key _).1 (QH.le_refl _)) ((key _).2 (QH.le_refl _))

end QuantifiedHyperdoctrine

section QHPaths
variable {QH : QuantifiedHyperdoctrine C}

/-- The Beck-Chevalley condition for a pullback square as a path. -/
noncomputable def beck_chevalley_path {A B D E : C.Obj}
    (f : C.Hom A B) (g : C.Hom D E) (h : C.Hom A D) (k : C.Hom B E)
    (sq : IsPullback f h k g) (φ : QH.Pred D) :
    Path (QH.substQ k (QH.exists_ g φ)) (QH.exists_ f (QH.substQ h φ)) :=
  eq_chain (QH.beck_chevalley_exists f g h k sq φ)

/-- Frobenius reciprocity as a path. -/
noncomputable def frobenius_path {A B : C.Obj}
    (f : C.Hom A B) (φ : QH.Pred A) (ψ : QH.Pred B) :
    Path (QH.exists_ f (QH.meetQ φ (QH.substQ f ψ)))
         (QH.meetQ (QH.exists_ f φ) ψ) :=
  eq_chain (QH.frobenius f φ ψ)

theorem beck_chevalley_path_toEq {A B D E : C.Obj}
    (f : C.Hom A B) (g : C.Hom D E) (h : C.Hom A D) (k : C.Hom B E)
    (sq : IsPullback f h k g) (φ : QH.Pred D) :
    (beck_chevalley_path f g h k sq φ).toEq =
      QH.beck_chevalley_exists f g h k sq φ := by
  simp

theorem frobenius_path_toEq {A B : C.Obj}
    (f : C.Hom A B) (φ : QH.Pred A) (ψ : QH.Pred B) :
    (frobenius_path (QH := QH) f φ ψ).toEq = QH.frobenius f φ ψ := by
  simp

end QHPaths

/-! ## Kripke-Joyal semantics -/

/-- An epimorphism: it can be cancelled on the left. -/
def IsEpi {A B : C.Obj} (e : C.Hom A B) : Prop :=
  ∀ {Z : C.Obj} (x y : C.Hom B Z), C.comp e x = C.comp e y → x = y

/-- Two arrows into `U` that are epimorphic together. -/
def JointlyEpi {U V W : C.Obj} (f : C.Hom V U) (g : C.Hom W U) : Prop :=
  ∀ {Z : C.Obj} (x y : C.Hom U Z), C.comp f x = C.comp f y → C.comp g x = C.comp g y → x = y

/-- A Kripke-Joyal forcing relation between objects and closed formulas, given by their truth
values, with the usual clauses for "true", "false", "and", "or" and "implies", monotonicity and local
character.  The clause for "not" follows (`KripkeJoyal.forces_neg_iff`).  Formulas with variables and
quantifiers are not treated. -/
structure KripkeJoyal (C : Cat.{u,v}) (T : Terminal C) (Ω : SubobjectClassifier C T) where
  logic : InternalLogic C T Ω
  forces : C.Obj → C.Hom T.one Ω.Ω → Prop
  monotone : ∀ {U V : C.Obj} (_f : C.Hom U V) (φ : C.Hom T.one Ω.Ω),
    forces V φ → forces U φ
  /-- What is forced on a cover is forced. -/
  local_character : ∀ {U V : C.Obj} (e : C.Hom V U) (φ : C.Hom T.one Ω.Ω),
    IsEpi e → forces V φ → forces U φ
  forces_true : ∀ (U : C.Obj), forces U Ω.true_arrow
  /-- Only an object without two different arrows to the same object forces "false". -/
  forces_false_iff : ∀ (U : C.Obj),
    forces U logic.false_arrow ↔ ∀ {Z : C.Obj} (x y : C.Hom U Z), x = y
  forces_and_iff : ∀ (U : C.Obj) (φ ψ : C.Hom T.one Ω.Ω),
    forces U (logic.and_ φ ψ) ↔ forces U φ ∧ forces U ψ
  forces_or_iff : ∀ (U : C.Obj) (φ ψ : C.Hom T.one Ω.Ω),
    forces U (logic.or_ φ ψ) ↔ ∃ (V W : C.Obj) (f : C.Hom V U) (g : C.Hom W U),
      JointlyEpi f g ∧ forces V φ ∧ forces W ψ
  forces_imp_iff : ∀ (U : C.Obj) (φ ψ : C.Hom T.one Ω.Ω),
    forces U (logic.imp_ φ ψ) ↔ ∀ {V : C.Obj}, C.Hom V U → forces V φ → forces V ψ

/-- The forcing relation of a category with its logic: `U` forces `φ` when `φ` is true after
restriction to `U`.  This proves the clauses. -/
def KripkeJoyal.ofLogic (L : InternalLogic C T Ω) (hΩ : Ω.HasTruthSets) :
    KripkeJoyal C T Ω where
  logic := L
  forces := fun U φ => C.comp (T.bang U) φ = Ω.trueAt U
  monotone := fun {U V} f φ h => by
    have := _root_.congrArg (C.comp f) h
    rwa [← C.comp_assoc, T.unique (C.comp f _), Ω.comp_trueAt] at this
  local_character := fun {U V} e φ he h => he _ _ (by
    rw [← C.comp_assoc, T.unique (C.comp e _), Ω.comp_trueAt]
    exact h)
  forces_true := fun _ => rfl
  forces_false_iff := fun U => by
    constructor
    · intro h Z x y
      refine (Ω.eqAt_eq_true_iff L.products x y).1 ((Ω.trueAt_le_iff _).1 ?_)
      rw [← h]
      exact L.false_le _
    · intro h
      exact h _ _
  forces_and_iff := fun U φ ψ => by
    rw [L.comp_and]
    exact L.and_eq_true_iff _ _
  forces_or_iff := fun U φ ψ => by
    have res : ∀ {V : C.Obj} (f : C.Hom V U) (χ : C.Hom T.one Ω.Ω),
        C.comp f (C.comp (T.bang U) χ) = C.comp (T.bang V) χ := fun f χ => by
      rw [← C.comp_assoc, T.unique (C.comp f _)]
    rw [L.comp_or]
    constructor
    · intro h
      obtain ⟨V, f, hf⟩ := hΩ (C.comp (T.bang U) φ)
      obtain ⟨W, g, hg⟩ := hΩ (C.comp (T.bang U) ψ)
      refine ⟨V, W, f, g, ?_, (res f φ).symm.trans hf.comm, (res g ψ).symm.trans hg.comm⟩
      intro Z x y hx hy
      have below : ∀ {K : C.Obj} (m : C.Hom K U) (a : C.Hom U Ω.Ω),
          IsPullback m (T.bang K) a Ω.true_arrow → C.comp m x = C.comp m y →
          Ω.le a (Ω.eqAt L.products x y) := by
        intro K m a hm e Y k hk
        obtain ⟨r, hr, _⟩ := hm.lift k (T.bang Y) hk
        rw [Ω.comp_eqAt]
        refine (Ω.eqAt_eq_true_iff L.products _ _).2 ?_
        rw [← hr, C.comp_assoc, C.comp_assoc, e]
      refine (Ω.eqAt_eq_true_iff L.products x y).1 ((Ω.trueAt_le_iff _).1 ?_)
      rw [← h]
      exact (L.or_le_iff _ _ _).2 ⟨below f _ hf hx, below g _ hg hy⟩
    · rintro ⟨V, W, f, g, hfg, hV, hW⟩
      refine hfg _ _ ?_ ?_
      · rw [Ω.comp_trueAt]
        exact L.le_or_left _ _ _ f ((res f φ).trans hV)
      · rw [Ω.comp_trueAt]
        exact L.le_or_right _ _ _ g ((res g ψ).trans hW)
  forces_imp_iff := fun U φ ψ => by
    have res : ∀ {V : C.Obj} (f : C.Hom V U) (χ : C.Hom T.one Ω.Ω),
        C.comp f (C.comp (T.bang U) χ) = C.comp (T.bang V) χ := fun f χ => by
      rw [← C.comp_assoc, T.unique (C.comp f _)]
    rw [L.comp_imp, L.imp_eq_true_iff]
    constructor
    · intro h V f hf
      exact (res f ψ).symm.trans (h _ f ((res f φ).trans hf))
    · intro h V f hf
      exact (res f ψ).trans (h f ((res f φ).symm.trans hf))

variable {KJ : KripkeJoyal C T Ω}

/-- The clause for "not": `U` forces `¬ φ` exactly when no `V` over `U` forces `φ`, except those
that force "false". -/
theorem KripkeJoyal.forces_neg_iff (KJ : KripkeJoyal C T Ω) (U : C.Obj) (φ : C.Hom T.one Ω.Ω) :
    KJ.forces U (KJ.logic.neg_ φ) ↔
      ∀ {V : C.Obj}, C.Hom V U → KJ.forces V φ → KJ.forces V KJ.logic.false_arrow := by
  have e : KJ.logic.falseAt T.one = KJ.logic.false_arrow := by
    unfold InternalLogic.falseAt
    rw [← T.unique (C.id T.one), C.comp_id_left]
  rw [KJ.logic.neg_eq_imp, e]
  exact KJ.forces_imp_iff U φ _

/-- An object with two different arrows to the same object doesn't force "false", so forcing is
not the relation that always holds. -/
theorem kj_not_forces_false {U Z : C.Obj} (x y : C.Hom U Z) (h : x ≠ y) :
    ¬ KJ.forces U KJ.logic.false_arrow :=
  fun k => h ((KJ.forces_false_iff U).1 k x y)

/-- "True" is forced: the statement is equal to `True`. -/
noncomputable def kj_forces_true_path (U : C.Obj) :
    Path (KJ.forces U Ω.true_arrow) True :=
  eq_chain (eq_true (KJ.forces_true U))

theorem kj_forces_true_path_toEq (U : C.Obj) :
    (kj_forces_true_path (KJ := KJ) U).toEq = eq_true (KJ.forces_true U) := by
  simp

/-- Kripke-Joyal truth is always forced. -/
theorem kj_truth_witness (U : C.Obj) : KJ.forces U Ω.true_arrow :=
  KJ.forces_true U

/-! ## Geometric morphisms -/

/-- Every object has exactly one arrow to `X`. -/
def IsTerminal (X : C.Obj) : Prop := ∀ A : C.Obj, ∃ f : C.Hom A X, ∀ g : C.Hom A X, g = f

/-- A geometric morphism from `E` to `F`: a direct image functor `E → F` with a left adjoint, the
inverse image `F → E`, that preserves finite limits (the terminal object and pullbacks). -/
structure GeometricMorphism (E F : Cat.{u,v}) where
  directObj : E.Obj → F.Obj
  inverseObj : F.Obj → E.Obj
  directMap : {A B : E.Obj} → E.Hom A B → F.Hom (directObj A) (directObj B)
  inverseMap : {A B : F.Obj} → F.Hom A B → E.Hom (inverseObj A) (inverseObj B)
  direct_id : ∀ A : E.Obj, directMap (E.id A) = F.id (directObj A)
  direct_comp : ∀ {A B D : E.Obj} (f : E.Hom A B) (g : E.Hom B D),
    directMap (E.comp f g) = F.comp (directMap f) (directMap g)
  inverse_id : ∀ A : F.Obj, inverseMap (F.id A) = E.id (inverseObj A)
  inverse_comp : ∀ {A B D : F.Obj} (f : F.Hom A B) (g : F.Hom B D),
    inverseMap (F.comp f g) = E.comp (inverseMap f) (inverseMap g)
  /-- The unit `B → f_* f^* B`. -/
  unit : (B : F.Obj) → F.Hom B (directObj (inverseObj B))
  /-- The counit `f^* f_* A → A`. -/
  counit : (A : E.Obj) → E.Hom (inverseObj (directObj A)) A
  unit_natural : ∀ {B B' : F.Obj} (g : F.Hom B B'),
    F.comp g (unit B') = F.comp (unit B) (directMap (inverseMap g))
  counit_natural : ∀ {A A' : E.Obj} (f : E.Hom A A'),
    E.comp (inverseMap (directMap f)) (counit A') = E.comp (counit A) f
  triangle_inverse : ∀ B : F.Obj,
    E.comp (inverseMap (unit B)) (counit (inverseObj B)) = E.id (inverseObj B)
  triangle_direct : ∀ A : E.Obj,
    F.comp (unit (directObj A)) (directMap (counit A)) = F.id (directObj A)
  inverse_terminal : ∀ X : F.Obj, IsTerminal X → IsTerminal (inverseObj X)
  inverse_pullback : ∀ {A B D G : F.Obj} {f : F.Hom A B} {h : F.Hom A D} {k : F.Hom B G}
    {g : F.Hom D G}, IsPullback f h k g →
      IsPullback (inverseMap f) (inverseMap h) (inverseMap k) (inverseMap g)

/-- The identity geometric morphism. -/
def GeometricMorphism.id (E : Cat.{u,v}) : GeometricMorphism E E where
  directObj := fun A => A
  inverseObj := fun A => A
  directMap := fun f => f
  inverseMap := fun f => f
  direct_id := fun _ => rfl
  direct_comp := fun _ _ => rfl
  inverse_id := fun _ => rfl
  inverse_comp := fun _ _ => rfl
  unit := E.id
  counit := E.id
  unit_natural := fun g => (E.comp_id_right g).trans (E.comp_id_left g).symm
  counit_natural := fun f => (E.comp_id_right f).trans (E.comp_id_left f).symm
  triangle_inverse := fun B => E.comp_id_left (E.id B)
  triangle_direct := fun A => E.comp_id_left (E.id A)
  inverse_terminal := fun _ h => h
  inverse_pullback := fun h => h

/-- The adjunction: maps `f^* B → A` and maps `B → f_* A` correspond. -/
theorem GeometricMorphism.adjunction {E F : Cat.{u,v}} (GM : GeometricMorphism E F)
    {A : E.Obj} {B : F.Obj} (x : E.Hom (GM.inverseObj B) A) (y : F.Hom B (GM.directObj A)) :
    F.comp (GM.unit B) (GM.directMap x) = y ↔ E.comp (GM.inverseMap y) (GM.counit A) = x := by
  constructor
  · rintro rfl
    rw [GM.inverse_comp, E.comp_assoc, GM.counit_natural, ← E.comp_assoc, GM.triangle_inverse,
      E.comp_id_left]
  · rintro rfl
    rw [GM.direct_comp, ← F.comp_assoc, ← GM.unit_natural, F.comp_assoc, GM.triangle_direct,
      F.comp_id_right]

/-- The triangle identity at an inverse image. -/
noncomputable def geom_counit_path {E F : Cat.{u,v}}
    (GM : GeometricMorphism E F) (B : F.Obj) :
    Path (E.comp (GM.inverseMap (GM.unit B)) (GM.counit (GM.inverseObj B)))
      (E.id (GM.inverseObj B)) :=
  eq_chain (GM.triangle_inverse B)

/-- The triangle identity at a direct image. -/
noncomputable def geom_unit_path {E F : Cat.{u,v}}
    (GM : GeometricMorphism E F) (A : E.Obj) :
    Path (F.comp (GM.unit (GM.directObj A)) (GM.directMap (GM.counit A)))
      (F.id (GM.directObj A)) :=
  eq_chain (GM.triangle_direct A)

theorem geom_counit_path_toEq {E F : Cat.{u,v}}
    (GM : GeometricMorphism E F) (B : F.Obj) :
    (geom_counit_path GM B).toEq = GM.triangle_inverse B := by
  simp

theorem geom_unit_path_toEq {E F : Cat.{u,v}}
    (GM : GeometricMorphism E F) (A : E.Obj) :
    (geom_unit_path GM A).toEq = GM.triangle_direct A := by
  simp

/-- The direct image of the first triangle identity. -/
noncomputable def geom_direct_counit_chain {E F : Cat.{u,v}}
    (GM : GeometricMorphism E F) (B : F.Obj) :
    Path (F.comp (GM.directMap (GM.inverseMap (GM.unit B)))
        (GM.directMap (GM.counit (GM.inverseObj B))))
      (F.id (GM.directObj (GM.inverseObj B))) :=
  Path.trans (Path.symm (eq_chain (GM.direct_comp _ _)))
    (Path.trans (Path.congrArg GM.directMap (geom_counit_path GM B))
      (eq_chain (GM.direct_id _)))

/-! ## Logical functors -/

/-- The relation `ε : W → Ω` on the product `P × A` (with projections `p` and `q`) makes `P` a power
object of `A`: each relation on a product `B × A` comes from `ε` along exactly one map `B → P`. -/
structure IsPowerObject (Ω : SubobjectClassifier C T) {W P A : C.Obj}
    (p : C.Hom W P) (q : C.Hom W A) (ε : C.Hom W Ω.Ω) : Prop where
  isProduct : IsProduct p q
  classify : ∀ {V B : C.Obj} (p' : C.Hom V B) (q' : C.Hom V A), IsProduct p' q' →
    ∀ φ : C.Hom V Ω.Ω, ∃ t : C.Hom B P,
      ∃ m : C.Hom V W, C.comp m p = C.comp p' t ∧ C.comp m q = q' ∧ C.comp m ε = φ
  ext : ∀ {V B : C.Obj} (p' : C.Hom V B) (q' : C.Hom V A), IsProduct p' q' →
    ∀ (t t' : C.Hom B P) (m m' : C.Hom V W),
      C.comp m p = C.comp p' t → C.comp m q = q' →
      C.comp m' p = C.comp p' t' → C.comp m' q = q' →
      C.comp m ε = C.comp m' ε → t = t'

/-- The membership relation of a chosen power object has the property. -/
theorem PowerObject.isPowerObject (P : PowerObject C T Ω) (A : C.Obj) :
    IsPowerObject Ω (P.products.fst (P.pow A) A) (P.products.snd (P.pow A) A) (P.mem A) where
  isProduct := P.products.isProduct _ _
  classify := fun {V B} p' q' h φ => by
    obtain ⟨i, hi1, hi2⟩ := h.lift (P.products.fst B A) (P.products.snd B A)
    have hj : C.comp (P.products.pair p' q') i = C.id V := by
      refine h.ext _ _ ?_ ?_
      · rw [C.comp_assoc, hi1, P.products.pair_fst, C.comp_id_left]
      · rw [C.comp_assoc, hi2, P.products.pair_snd, C.comp_id_left]
    refine ⟨P.transpose (C.comp i φ),
      C.comp (P.products.pair p' q') (P.products.map (P.transpose (C.comp i φ)) (C.id A)),
      ?_, ?_, ?_⟩
    · rw [P.products.pair_map, P.products.pair_fst]
    · rw [P.products.pair_map, P.products.pair_snd, C.comp_id_right]
    · rw [C.comp_assoc, P.eval_transpose, ← C.comp_assoc, hj, C.comp_id_left]
  ext := fun {V B} p' q' h t t' m m' h1 h2 h1' h2' e => by
    obtain ⟨i, hi1, hi2⟩ := h.lift (P.products.fst B A) (P.products.snd B A)
    have key : ∀ (s : C.Hom B (P.pow A)) (n : C.Hom V (P.products.prod (P.pow A) A)),
        C.comp n (P.products.fst _ _) = C.comp p' s → C.comp n (P.products.snd _ _) = q' →
        C.comp (P.products.map s (C.id A)) (P.mem A) = C.comp i (C.comp n (P.mem A)) := by
      intro s n k1 k2
      rw [← C.comp_assoc]
      refine _root_.congrArg (fun x => C.comp x (P.mem A)) (P.products.pair_ext _ _ ?_ ?_)
      · unfold Products.map
        rw [P.products.pair_fst, C.comp_assoc, k1, ← C.comp_assoc, hi1]
      · unfold Products.map
        rw [P.products.pair_snd, C.comp_assoc, k2, hi2, C.comp_id_right]
    exact (P.transpose_unique _ _ (key t m h1 h2)).trans
      (P.transpose_unique _ _ ((key t' m' h1' h2').trans (by rw [e]))).symm

/-- A logical functor: it preserves the terminal object, `Ω` with its arrow `true`, pullbacks (and
so all finite limits), and power objects.  The terminal object and `Ω` are preserved on the
nose. -/
structure LogicalFunctor (E F : Cat.{u,v})
    (TE : Terminal E) (TF : Terminal F)
    (ΩE : SubobjectClassifier E TE) (ΩF : SubobjectClassifier F TF) where
  mapObj : E.Obj → F.Obj
  mapHom : {A B : E.Obj} → E.Hom A B → F.Hom (mapObj A) (mapObj B)
  preserves_id : ∀ (A : E.Obj), mapHom (E.id A) = F.id (mapObj A)
  preserves_comp : ∀ {A B D : E.Obj} (f : E.Hom A B) (g : E.Hom B D),
    mapHom (E.comp f g) = F.comp (mapHom f) (mapHom g)
  preserves_terminal : mapObj TE.one = TF.one
  preserves_omega : mapObj ΩE.Ω = ΩF.Ω
  preserves_true : preserves_omega ▸ mapHom ΩE.true_arrow = ΩF.trueAt (mapObj TE.one)
  preserves_pullback : ∀ {A B D G : E.Obj} {f : E.Hom A B} {h : E.Hom A D} {k : E.Hom B G}
    {g : E.Hom D G}, IsPullback f h k g →
      IsPullback (mapHom f) (mapHom h) (mapHom k) (mapHom g)
  preserves_power : ∀ {W P A : E.Obj} {p : E.Hom W P} {q : E.Hom W A} {ε : E.Hom W ΩE.Ω},
    IsPowerObject ΩE p q ε →
      IsPowerObject ΩF (mapHom p) (mapHom q) (preserves_omega ▸ mapHom ε)

/-- The identity is a logical functor. -/
def LogicalFunctor.id (E : Cat.{u,v}) (TE : Terminal E) (ΩE : SubobjectClassifier E TE) :
    LogicalFunctor E E TE TE ΩE ΩE where
  mapObj := fun A => A
  mapHom := fun f => f
  preserves_id := fun _ => rfl
  preserves_comp := fun _ _ => rfl
  preserves_terminal := rfl
  preserves_omega := rfl
  preserves_true := ΩE.trueAt_one.symm
  preserves_pullback := fun h => h
  preserves_power := fun h => h

variable {E F : Cat.{u,v}} {TE : Terminal E} {TF : Terminal F}
         {ΩE : SubobjectClassifier E TE} {ΩF : SubobjectClassifier F TF}

/-- A logical functor preserves identities. -/
noncomputable def logical_preserves_id_path (LF : LogicalFunctor E F TE TF ΩE ΩF) (A : E.Obj) :
    Path (LF.mapHom (E.id A)) (F.id (LF.mapObj A)) :=
  eq_chain (LF.preserves_id A)

/-- A logical functor preserves composition. -/
noncomputable def logical_preserves_comp_path (LF : LogicalFunctor E F TE TF ΩE ΩF)
    {A B D : E.Obj} (f : E.Hom A B) (g : E.Hom B D) :
    Path (LF.mapHom (E.comp f g)) (F.comp (LF.mapHom f) (LF.mapHom g)) :=
  eq_chain (LF.preserves_comp f g)

/-- A logical functor preserves the terminal object. -/
noncomputable def logical_preserves_terminal_path (LF : LogicalFunctor E F TE TF ΩE ΩF) :
    Path (LF.mapObj TE.one) TF.one :=
  eq_chain LF.preserves_terminal

/-- A logical functor preserves the subobject classifier. -/
noncomputable def logical_preserves_omega_path (LF : LogicalFunctor E F TE TF ΩE ΩF) :
    Path (LF.mapObj ΩE.Ω) ΩF.Ω :=
  eq_chain LF.preserves_omega

theorem logical_preserves_id_path_toEq (LF : LogicalFunctor E F TE TF ΩE ΩF)
    (A : E.Obj) :
    (logical_preserves_id_path LF A).toEq = LF.preserves_id A := by
  simp

theorem logical_preserves_comp_path_toEq (LF : LogicalFunctor E F TE TF ΩE ΩF)
    {A B D : E.Obj} (f : E.Hom A B) (g : E.Hom B D) :
    (logical_preserves_comp_path LF f g).toEq = LF.preserves_comp f g := by
  simp

theorem logical_preserves_terminal_path_toEq (LF : LogicalFunctor E F TE TF ΩE ΩF) :
    (logical_preserves_terminal_path LF).toEq = LF.preserves_terminal := by
  simp

theorem logical_preserves_omega_path_toEq (LF : LogicalFunctor E F TE TF ΩE ΩF) :
    (logical_preserves_omega_path LF).toEq = LF.preserves_omega := by
  simp

/-- Logical functor preserves triple composition. -/
noncomputable def logical_preserves_triple_comp (LF : LogicalFunctor E F TE TF ΩE ΩF)
    {A B D G : E.Obj} (f : E.Hom A B) (g : E.Hom B D) (h : E.Hom D G) :
    Path (LF.mapHom (E.comp (E.comp f g) h))
         (F.comp (F.comp (LF.mapHom f) (LF.mapHom g)) (LF.mapHom h)) :=
  Path.trans
    (logical_preserves_comp_path LF (E.comp f g) h)
    (Path.congrArg (fun m => F.comp m (LF.mapHom h))
      (logical_preserves_comp_path LF f g))

theorem logical_preserves_triple_comp_toEq (LF : LogicalFunctor E F TE TF ΩE ΩF)
    {A B D G : E.Obj} (f : E.Hom A B) (g : E.Hom B D) (h : E.Hom D G) :
    (logical_preserves_triple_comp LF f g h).toEq =
      Eq.trans (LF.preserves_comp (E.comp f g) h)
        (_root_.congrArg (fun m => F.comp m (LF.mapHom h)) (LF.preserves_comp f g)) := rfl

/-! ## Assignments of objects and truth values to a theory -/

/-- The names used by a theory: its sorts, its relation and function symbols and names for
its axioms.  A geometric theory has arities for the symbols and formulas for the axioms as
well, and they are not recorded here. -/
structure TheoryNames where
  Sort_ : Type u
  RelSymbol : Type u
  FunSymbol : Type u
  axioms_ : Type u

/-- An assignment of an object to each sort and of a truth value `1 → Ω` to each relation
symbol of a `TheoryNames`.  This is not a classifying topos: function symbols are not
interpreted, no axiom is required to hold, and no universal property is stated. -/
structure TheoryAssignment.{u_1} (C : Cat.{u,v}) (T : Terminal C)
    (Ω : SubobjectClassifier C T) where
  theory : TheoryNames.{u_1}
  sortObj : TheoryNames.Sort_ theory → C.Obj
  relValue : TheoryNames.RelSymbol theory → C.Hom T.one Ω.Ω

/-- The constant path at the object of a sort. -/
noncomputable def theoryAssignment_sort_path {D : Cat.{u,v}} {TD : Terminal D}
    {ΩD : SubobjectClassifier D TD}
    (CT : TheoryAssignment D TD ΩD) (s : CT.theory.Sort_) :
    Path (CT.sortObj s) (CT.sortObj s) :=
  Path.refl _

/-- The constant path at the truth value of a symbol. -/
noncomputable def theoryAssignment_rel_path {D : Cat.{u,v}} {TD : Terminal D}
    {ΩD : SubobjectClassifier D TD}
    (CT : TheoryAssignment D TD ΩD) (r : CT.theory.RelSymbol) :
    Path (CT.relValue r) (CT.relValue r) :=
  Path.refl _

theorem theoryAssignment_sort_path_toEq {D : Cat.{u,v}} {TD : Terminal D}
    {ΩD : SubobjectClassifier D TD}
    (CT : TheoryAssignment D TD ΩD) (s : CT.theory.Sort_) :
    (theoryAssignment_sort_path CT s).toEq = rfl := rfl

theorem theoryAssignment_rel_path_toEq {D : Cat.{u,v}} {TD : Terminal D}
    {ΩD : SubobjectClassifier D TD}
    (CT : TheoryAssignment D TD ΩD) (r : CT.theory.RelSymbol) :
    (theoryAssignment_rel_path CT r).toEq = rfl := rfl

end CategoricalLogic
end Path
end ComputationalPaths
