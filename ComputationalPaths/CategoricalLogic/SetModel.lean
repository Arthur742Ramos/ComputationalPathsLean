/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.CategoricalLogic.SubobjectClassifiers

/-!
# Types as a model of categorical logic

The category of types and functions with `Prop` as the object of truth values.  It has a subobject
classifier, the logical operations, power objects, the hyperdoctrine of subsets with quantifiers,
and the forcing relation, all in the sense of `CategoricalLogic/SubobjectClassifiers.lean`.

Two laws of the model are given as computational paths: the characteristic map of a subset is the
predicate that defines it (`typeOmega_chi_path`), and `U` forces `φ` exactly when `φ` follows from
an element of `U` (`typeForcing_path`).

The last section shows what the laws exclude: a one-point object of truth values, the
Beck-Chevalley condition for all commutative squares, and "everything is forced".
-/

namespace ComputationalPaths
namespace Path
namespace CategoricalLogic
namespace SetModel

/-- Types and functions. -/
def typeCat : Cat.{1, 0} where
  Obj := Type
  Hom := fun A B => A → B
  id := fun _ x => x
  comp := fun f g x => g (f x)
  comp_id_left := fun _ => rfl
  comp_id_right := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- The one-point type is terminal. -/
def typeTerminal : Terminal typeCat where
  one := Unit
  bang := fun _ _ => ()
  unique := fun _ => rfl

/-- Pairs. -/
def typeProducts : Products typeCat where
  prod := fun A B => A × B
  fst := fun _ _ => Prod.fst
  snd := fun _ _ => Prod.snd
  pair := fun f g x => (f x, g x)
  pair_fst := fun _ _ => rfl
  pair_snd := fun _ _ => rfl
  pair_ext := fun _f _g h1 h2 => funext fun x => Prod.ext (congrFun h1 x) (congrFun h2 x)

/-- A monomorphism of types is injective. -/
theorem injective_of_isMono {A B : Type} {m : A → B} (hm : IsMono (C := typeCat) m) {x y : A}
    (h : m x = m y) : x = y :=
  congrFun (hm (X := Unit) (fun _ => x) (fun _ => y) (funext fun _ => h)) ()

/-- A square of types is a pullback when each compatible pair comes from exactly one element. -/
theorem isPullback_of_exists {A B D E : Type} {f : A → B} {h : A → D} {k : B → E} {g : D → E}
    (comm : ∀ a, k (f a) = g (h a)) (lift : ∀ b d, k b = g d → ∃ a, f a = b ∧ h a = d)
    (ext : ∀ a a', f a = f a' → h a = h a' → a = a') :
    IsPullback (C := typeCat) f h k g where
  comm := funext comm
  lift := fun p q e => by
    have hr := fun x => lift (p x) (q x) (congrFun e x)
    exact ⟨fun x => (hr x).choose, funext fun x => (hr x).choose_spec.1,
      funext fun x => (hr x).choose_spec.2⟩
  ext := fun _ _ h1 h2 => funext fun x => ext _ _ (congrFun h1 x) (congrFun h2 x)

/-- Propositions classify subsets: the characteristic map of `m` sends `b` to "`b` is in the image
of `m`". -/
def typeOmega : SubobjectClassifier typeCat typeTerminal where
  Ω := Prop
  true_arrow := fun _ => True
  chi := fun m _ b => ∃ a, m a = b
  isPullback := fun {A B} m hm => by
    refine isPullback_of_exists (fun a => eq_true ⟨a, rfl⟩) (fun b _ h => ?_)
      (fun a a' h _ => injective_of_isMono hm h)
    obtain ⟨a, ha⟩ := of_eq_true h
    exact ⟨a, ha, rfl⟩
  chi_unique := fun {A B} m hm χ h => funext fun b => propext ⟨fun hb => by
      obtain ⟨r, hr, _⟩ := h.lift (X := Unit) (fun _ => b) (fun _ => ())
        (funext fun _ => eq_true hb)
      exact ⟨r (), congrFun hr ()⟩,
    fun ⟨a, ha⟩ => ha ▸ of_eq_true (congrFun h.comm a)⟩

/-- The order on predicates is implication. -/
theorem typeOmega_le_iff {X : Type} (a b : X → Prop) :
    typeOmega.le (X := X) a b ↔ ∀ x, a x → b x := by
  constructor
  · intro h x hx
    exact of_eq_true (congrFun (h Unit (fun _ => x) (funext fun _ => eq_true hx)) ())
  · intro h Y f hf
    exact funext fun y => eq_true (h _ (of_eq_true (congrFun hf y)))

/-- Each predicate has a set of elements where it is true. -/
theorem typeOmega_hasTruthSets : typeOmega.HasTruthSets := by
  intro X a
  refine ⟨{x : X // a x}, Subtype.val, isPullback_of_exists (fun x => eq_true x.2)
    (fun b _ h => ⟨⟨b, of_eq_true h⟩, rfl, rfl⟩) (fun _ _ h _ => Subtype.ext h)⟩

/-- The characteristic map of the subset `{x // a x}` is the predicate `a`. -/
noncomputable def typeOmega_chi_path {X : Type} (a : X → Prop) :
    Path (typeOmega.chi (A := {x : X // a x}) (B := X) Subtype.val
      fun _ _ h => funext fun y => Subtype.ext (congrFun h y)) a :=
  Path.stepChain (funext fun _ => propext ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩)

/-- The connectives of `Prop`. -/
def typeLogic : InternalLogic typeCat typeTerminal typeOmega where
  products := typeProducts
  andOp := fun p => p.1 ∧ p.2
  orOp := fun p => p.1 ∨ p.2
  impOp := fun p => p.1 → p.2
  negOp := fun p => ¬ p
  false_arrow := fun _ => False
  le_and_iff := fun c a b => by
    refine (typeOmega_le_iff _ _).trans ?_
    refine Iff.trans ?_ (and_congr (typeOmega_le_iff c a) (typeOmega_le_iff c b)).symm
    exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩,
      fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩
  or_le_iff := fun a b c => by
    refine (typeOmega_le_iff _ _).trans ?_
    refine Iff.trans ?_ (and_congr (typeOmega_le_iff a c) (typeOmega_le_iff b c)).symm
    exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
      fun h x hx => hx.elim (h.1 x) (h.2 x)⟩
  le_imp_iff := fun c a b => by
    refine (typeOmega_le_iff _ _).trans (Iff.trans ?_ (typeOmega_le_iff _ _).symm)
    exact ⟨fun h x hx => h x hx.1 hx.2, fun h x hc ha => h x ⟨hc, ha⟩⟩
  false_le := fun a => (typeOmega_le_iff _ _).2 fun _ h => h.elim
  neg_eq := fun _ => rfl

/-- The power object of `A` is `A → Prop`. -/
def typePower : PowerObject typeCat typeTerminal typeOmega where
  products := typeProducts
  pow := fun A => A → Prop
  mem := fun _ p => p.1 p.2
  transpose := fun φ b a => φ (b, a)
  eval_transpose := fun _ => rfl
  transpose_unique := fun _ _ h => funext fun b => funext fun a => congrFun h (b, a)

/-- Subsets with images and "for all in the fibre". -/
def subsets : QuantifiedHyperdoctrine.{1, 0, 0} typeCat where
  Pred := fun A => A → Prop
  subst := fun f φ a => φ (f a)
  le := fun φ ψ => ∀ x, φ x → ψ x
  top := fun _ _ => True
  bot := fun _ _ => False
  meet := fun φ ψ x => φ x ∧ ψ x
  join := fun φ ψ x => φ x ∨ ψ x
  imp := fun φ ψ x => φ x → ψ x
  le_refl := fun _ _ h => h
  le_trans := fun h k x hx => k x (h x hx)
  le_antisymm := fun h k => funext fun x => propext ⟨h x, k x⟩
  le_top := fun _ _ _ => trivial
  bot_le := fun _ _ h => h.elim
  le_meet_iff := fun _ _ _ =>
    ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩, fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩
  join_le_iff := fun _ _ _ =>
    ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
      fun h x hx => hx.elim (h.1 x) (h.2 x)⟩
  le_imp_iff := fun _ _ _ => ⟨fun h x hx => h x hx.1 hx.2, fun h x hc ha => h x ⟨hc, ha⟩⟩
  subst_id := fun _ => rfl
  subst_comp := fun _ _ _ => rfl
  subst_meet := fun _ _ _ => rfl
  subst_join := fun _ _ _ => rfl
  subst_imp := fun _ _ _ => rfl
  subst_top := fun _ => rfl
  subst_bot := fun _ => rfl
  exists_ := fun f φ b => ∃ a, f a = b ∧ φ a
  forall_ := fun f φ b => ∀ a, f a = b → φ a
  exists_le_iff := fun f _ _ =>
    ⟨fun h a ha => h (f a) ⟨a, rfl, ha⟩, fun h _ ⟨a, e, ha⟩ => e ▸ h a ha⟩
  le_forall_iff := fun f _ _ =>
    ⟨fun h a ha => h (f a) ha a rfl, fun h _ hb a e => h a (e.symm ▸ hb)⟩
  beck_chevalley_exists := fun f g h k sq φ => funext fun b => propext
    ⟨fun ⟨d, e, hd⟩ => by
      obtain ⟨r, h1, h2⟩ := sq.lift (X := Unit) (fun _ => b) (fun _ => d) (funext fun _ => e.symm)
      have h3 : h (r ()) = d := congrFun h2 ()
      exact ⟨r (), congrFun h1 (), show φ (h (r ())) from h3.symm ▸ hd⟩,
    fun ⟨a, e, ha⟩ => ⟨h a, (congrFun sq.comm a).symm.trans (e ▸ rfl), ha⟩⟩

/-- The forcing relation of types. -/
def typeForcing : KripkeJoyal typeCat typeTerminal typeOmega :=
  KripkeJoyal.ofLogic typeLogic typeOmega_hasTruthSets

/-- A type forces a proposition exactly when the proposition holds as soon as the type has an
element. -/
theorem typeForcing_iff (U : Type) (φ : Unit → Prop) : typeForcing.forces U φ ↔ (U → φ ()) :=
  ⟨fun h u => of_eq_true (congrFun h u), fun h => funext fun u => eq_true (h u)⟩

/-- `typeForcing_iff` as a path between the two statements. -/
noncomputable def typeForcing_path (U : Type) (φ : Unit → Prop) :
    Path (typeForcing.forces U φ) (U → φ ()) :=
  Path.stepChain (propext (typeForcing_iff U φ))

/-! ## What the laws exclude -/

/-- The one-point type doesn't classify the subsets of types.  With a characteristic map for each
arrow and only a commutative square it did. -/
theorem no_unit_classifier (Ω : SubobjectClassifier typeCat typeTerminal) : Ω.Ω ≠ Unit := by
  intro h
  have hs : ∀ x y : typeCat.Hom Unit Ω.Ω, x = y := by
    have : ∀ (X : Type), X = Unit → ∀ x y : Unit → X, x = y := by
      rintro _ rfl x y
      exact funext fun _ => rfl
    exact this _ h
  obtain ⟨n, _⟩ := Ω.inverse_of_subsingleton (A := Empty) hs (fun e => e.elim)
    (fun f _ _ => funext fun x => (f x).elim)
  exact (n ()).elim

/-- For subsets the Beck-Chevalley condition fails for some square that commutes but isn't a
pullback, here with an empty corner. -/
theorem beck_chevalley_needs_pullback :
    ∃ (A B D E : Type) (f : A → B) (g : D → E) (h : A → D) (k : B → E) (φ : D → Prop),
      typeCat.comp f k = typeCat.comp h g ∧
        subsets.subst k (subsets.exists_ g φ) ≠ subsets.exists_ f (subsets.subst h φ) := by
  refine ⟨Empty, Unit, Unit, Unit, Empty.elim, fun x => x, Empty.elim, fun x => x, fun _ => True,
    funext fun x => x.elim, fun e => ?_⟩
  obtain ⟨a, _⟩ := (congrFun e ()).mp ⟨(), rfl, trivial⟩
  exact a.elim

/-- The one-point type doesn't force "false". -/
theorem unit_not_forces_false (KJ : KripkeJoyal typeCat typeTerminal typeOmega) :
    ¬ KJ.forces Unit KJ.logic.false_arrow :=
  kj_not_forces_false (Z := Bool) (fun _ => true) (fun _ => false)
    fun h => Bool.noConfusion (congrFun h ())

end SetModel
end CategoricalLogic
end Path
end ComputationalPaths
