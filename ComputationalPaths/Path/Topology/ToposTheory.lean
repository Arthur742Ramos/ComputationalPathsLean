/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core

/-!
# Elementary toposes

Categories with a terminal object, products, a subobject classifier, power objects and
exponentials, each with its universal property, and the topos of types as an example.

## Main results

- `typesTopos`: types and functions form a topos, with `Prop` as the object of truth values
- `terminal_subsingleton`, `omega_has_two_points`: what terminal objects and classifiers of types
  can't be
- `InternalLogic`: disjunction, implication and falsity, specified by the order on truth values.
  `internalLogic_types` computes them for types, and `excluded_middle_types` follows
- `idTopology`, `denseTopology`: two Lawvere-Tierney topologies on every topos.
  `types_topologies`: types have no others. `negation_not_topology`
- `isSheaf_idTopology`, `isSheaf_denseTopology_iff`: every object is a sheaf for the first, and a
  type is a sheaf for the second exactly if it has one element
- `GeometricMorphism.inverseImage_empty`: the inverse image of the empty type is empty

## References

- Mac Lane and Moerdijk, "Sheaves in Geometry and Logic"
- Johnstone, "Topos Theory"
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace ToposTheory

universe u v u' v'

/-! ## Categories, products and terminal objects -/

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- A category with laws as paths. -/
structure Category where
  /-- Objects. -/
  Obj : Type u
  /-- Morphisms. -/
  Hom : Obj → Obj → Type v
  /-- Identities. -/
  id : ∀ A, Hom A A
  /-- Composition, first map first. -/
  comp : ∀ {A B C}, Hom A B → Hom B C → Hom A C
  /-- Associativity. -/
  assoc : ∀ {A B C D} (f : Hom A B) (g : Hom B C) (h : Hom C D),
    Path (comp (comp f g) h) (comp f (comp g h))
  /-- Left unit. -/
  id_left : ∀ {A B} (f : Hom A B), Path (comp (id A) f) f
  /-- Right unit. -/
  id_right : ∀ {A B} (f : Hom A B), Path (comp f (id B)) f

/-- A product of two objects. -/
structure BinaryProduct (C : Category.{u, v}) (A B : C.Obj) where
  /-- The product. -/
  prodObj : C.Obj
  /-- First projection. -/
  fst : C.Hom prodObj A
  /-- Second projection. -/
  snd : C.Hom prodObj B
  /-- The map with given components. -/
  lift : ∀ {X}, C.Hom X A → C.Hom X B → C.Hom X prodObj
  /-- Its first component. -/
  fst_lift : ∀ {X} (f : C.Hom X A) (g : C.Hom X B), Path (C.comp (lift f g) fst) f
  /-- Its second component. -/
  snd_lift : ∀ {X} (f : C.Hom X A) (g : C.Hom X B), Path (C.comp (lift f g) snd) g
  /-- A map is determined by its components. -/
  hom_ext : ∀ {X} (h k : C.Hom X prodObj), Path (C.comp h fst) (C.comp k fst) →
    Path (C.comp h snd) (C.comp k snd) → Path h k

/-- A terminal object. -/
structure TerminalObject (C : Category.{u, v}) where
  /-- The object. -/
  obj : C.Obj
  /-- The map from each object. -/
  arrow : ∀ A, C.Hom A obj
  /-- It is the only one. -/
  uniq : ∀ {A} (f : C.Hom A obj), Path f (arrow A)

/-- Two maps to a terminal object agree. -/
theorem TerminalObject.hom_ext {C : Category.{u, v}} (T : TerminalObject C) {A : C.Obj}
    (f g : C.Hom A T.obj) : f = g :=
  (T.uniq f).toEq.trans (T.uniq g).toEq.symm

/-- Composition after a pair. -/
theorem BinaryProduct.comp_lift {C : Category.{u, v}} {A B : C.Obj} (P : BinaryProduct C A B)
    {X Y : C.Obj} (h : C.Hom Y X) (f : C.Hom X A) (g : C.Hom X B) :
    C.comp h (P.lift f g) = P.lift (C.comp h f) (C.comp h g) :=
  (P.hom_ext _ _
    (Path.stepChain (by rw [(C.assoc _ _ _).toEq, (P.fst_lift _ _).toEq, (P.fst_lift _ _).toEq]))
    (Path.stepChain (by
      rw [(C.assoc _ _ _).toEq, (P.snd_lift _ _).toEq, (P.snd_lift _ _).toEq]))).toEq

/-- Two products of the same objects are isomorphic. -/
noncomputable def BinaryProduct.compare {C : Category.{u, v}} {A B : C.Obj}
    (P Q : BinaryProduct C A B) :
    Path (C.comp (P.lift Q.fst Q.snd) (Q.lift P.fst P.snd)) (C.id Q.prodObj) :=
  Q.hom_ext _ _
    (Path.stepChain (by
      rw [(C.assoc _ _ _).toEq, (Q.fst_lift _ _).toEq, (P.fst_lift _ _).toEq,
        (C.id_left _).toEq]))
    (Path.stepChain (by
      rw [(C.assoc _ _ _).toEq, (Q.snd_lift _ _).toEq, (P.snd_lift _ _).toEq,
        (C.id_left _).toEq]))

/-! ## Monomorphisms, pullbacks and functors -/

/-- A map that can be cancelled on the right. -/
def Mono (C : Category.{u, v}) {A B : C.Obj} (m : C.Hom A B) : Prop :=
  ∀ (X : C.Obj) (h k : C.Hom X A), C.comp h m = C.comp k m → h = k

/-- The square with sides `p`, `f` and `q`, `g` is a pullback. -/
structure IsPullback (C : Category.{u, v}) {P A B D : C.Obj} (f : C.Hom A D) (g : C.Hom B D)
    (p : C.Hom P A) (q : C.Hom P B) : Prop where
  /-- The square commutes. -/
  comm : C.comp p f = C.comp q g
  /-- Maps that agree in `D` factor through `P`. -/
  lift : ∀ (X : C.Obj) (h : C.Hom X A) (k : C.Hom X B), C.comp h f = C.comp k g →
    ∃ l : C.Hom X P, C.comp l p = h ∧ C.comp l q = k
  /-- In only one way. -/
  hom_ext : ∀ (X : C.Obj) (h k : C.Hom X P), C.comp h p = C.comp k p →
    C.comp h q = C.comp k q → h = k

/-- A functor. -/
structure Functor (C : Category.{u, v}) (D : Category.{u', v'}) where
  /-- On objects. -/
  onObj : C.Obj → D.Obj
  /-- On morphisms. -/
  onHom : ∀ {A B}, C.Hom A B → D.Hom (onObj A) (onObj B)
  /-- Identities. -/
  map_id : ∀ A, Path (onHom (C.id A)) (D.id (onObj A))
  /-- Composites. -/
  map_comp : ∀ {A B C'} (f : C.Hom A B) (g : C.Hom B C'),
    Path (onHom (C.comp f g)) (D.comp (onHom f) (onHom g))

/-- The identity functor. -/
noncomputable def Functor.identity (C : Category.{u, v}) : Functor C C where
  onObj A := A
  onHom f := f
  map_id _ := Path.refl _
  map_comp _ _ := Path.refl _

/-! ## Classifiers, power objects and exponentials -/

/-- A subobject classifier: each monomorphism is the pullback of `truth` along exactly one map. -/
structure SubobjectClassifier (C : Category.{u, v}) (T : TerminalObject C) where
  /-- The object of truth values. -/
  omega : C.Obj
  /-- The value "true". -/
  truth : C.Hom T.obj omega
  /-- The characteristic map of a monomorphism. -/
  char : ∀ {A B} (m : C.Hom A B), Mono C m → C.Hom B omega
  /-- The monomorphism is the pullback of `truth` along it. -/
  char_pullback : ∀ {A B} (m : C.Hom A B) (hm : Mono C m),
    IsPullback C (char m hm) truth m (T.arrow A)
  /-- No other map has this property. -/
  char_unique : ∀ {A B} (m : C.Hom A B) (hm : Mono C m) (χ : C.Hom B omega),
    IsPullback C χ truth m (T.arrow A) → Path χ (char m hm)

/-- Every map from a terminal object is a monomorphism, so `truth` is one. -/
theorem mono_of_terminal {C : Category.{u, v}} (T : TerminalObject C) {A : C.Obj}
    (m : C.Hom T.obj A) : Mono C m := fun _ h k _ => T.hom_ext h k

/-- A power object of `A`: maps from `X` to it are predicates on `A × X`. -/
structure PowerObject (C : Category.{u, v}) (T : TerminalObject C)
    (S : SubobjectClassifier C T) (A : C.Obj) where
  /-- The object. -/
  power : C.Obj
  /-- Its product with `A`. -/
  prod : BinaryProduct C A power
  /-- Membership. -/
  member : C.Hom prod.prodObj S.omega
  /-- The map of a predicate. -/
  transpose : ∀ {X} (p : BinaryProduct C A X), C.Hom p.prodObj S.omega → C.Hom X power
  /-- The predicate can be recovered from it. -/
  transpose_beta : ∀ {X} (p : BinaryProduct C A X) (g : C.Hom p.prodObj S.omega),
    Path (C.comp (prod.lift p.fst (C.comp p.snd (transpose p g))) member) g
  /-- No other map has this property. -/
  transpose_unique : ∀ {X} (p : BinaryProduct C A X) (g : C.Hom p.prodObj S.omega)
    (t : C.Hom X power), Path (C.comp (prod.lift p.fst (C.comp p.snd t)) member) g →
      Path t (transpose p g)

/-- Two maps to the power object with the same predicate on `A × X` agree. -/
noncomputable def power_object_ext {C : Category.{u, v}} {T : TerminalObject C}
    {S : SubobjectClassifier C T} {A : C.Obj} (P : PowerObject C T S A) {X : C.Obj}
    (p : BinaryProduct C A X) (h k : C.Hom X P.power)
    (e : Path (C.comp (P.prod.lift p.fst (C.comp p.snd h)) P.member)
      (C.comp (P.prod.lift p.fst (C.comp p.snd k)) P.member)) : Path h k :=
  Path.trans (P.transpose_unique p _ h e) (Path.symm (P.transpose_unique p _ k (Path.refl _)))

/-- An exponential of `B` by `A`: maps from `X` to it are maps from `X × A` to `B`. -/
structure ExponentialObject (C : Category.{u, v}) (A B : C.Obj) where
  /-- The object. -/
  expObj : C.Obj
  /-- Its product with `A`. -/
  prod : BinaryProduct C expObj A
  /-- Evaluation. -/
  eval : C.Hom prod.prodObj B
  /-- The map of a map of two arguments. -/
  curry : ∀ {X} (p : BinaryProduct C X A), C.Hom p.prodObj B → C.Hom X expObj
  /-- The map of two arguments can be recovered from it. -/
  curry_beta : ∀ {X} (p : BinaryProduct C X A) (g : C.Hom p.prodObj B),
    Path (C.comp (prod.lift (C.comp p.fst (curry p g)) p.snd) eval) g
  /-- No other map has this property. -/
  curry_unique : ∀ {X} (p : BinaryProduct C X A) (g : C.Hom p.prodObj B)
    (t : C.Hom X expObj), Path (C.comp (prod.lift (C.comp p.fst t) p.snd) eval) g →
      Path t (curry p g)

/-! ## Elementary toposes -/

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- An elementary topos, with chosen structure except for pullbacks. -/
structure ElementaryTopos where
  /-- The category. -/
  cat : Category.{u, v}
  /-- The terminal object. -/
  terminal : TerminalObject cat
  /-- Products. -/
  products : ∀ A B : cat.Obj, BinaryProduct cat A B
  /-- Pullbacks. -/
  pullbacks : ∀ {A B D : cat.Obj} (f : cat.Hom A D) (g : cat.Hom B D),
    ∃ (P : cat.Obj) (p : cat.Hom P A) (q : cat.Hom P B), IsPullback cat f g p q
  /-- The classifier. -/
  subobjectClassifier : SubobjectClassifier cat terminal
  /-- Power objects. -/
  powerObject : ∀ A : cat.Obj, PowerObject cat terminal subobjectClassifier A
  /-- Exponentials. -/
  exponential : ∀ A B : cat.Obj, ExponentialObject cat A B

/-- The object of truth values. -/
abbrev Omega (T : ElementaryTopos.{u, v}) : T.cat.Obj :=
  T.subobjectClassifier.omega

/-- The terminal object. -/
abbrev Terminal (T : ElementaryTopos.{u, v}) : T.cat.Obj :=
  T.terminal.obj

namespace ElementaryTopos

variable (T : ElementaryTopos.{u, v})

/-- The pair of two predicates. -/
abbrev pair {X : T.cat.Obj} (p q : T.cat.Hom X (Omega T)) :
    T.cat.Hom X (T.products (Omega T) (Omega T)).prodObj :=
  (T.products (Omega T) (Omega T)).lift p q

/-- The predicate that is always true. -/
def always (X : T.cat.Obj) : T.cat.Hom X (Omega T) :=
  T.cat.comp (T.terminal.arrow X) T.subobjectClassifier.truth

/-- Conjunction, as the characteristic map of the point `(true, true)`. -/
def meet : T.cat.Hom (T.products (Omega T) (Omega T)).prodObj (Omega T) :=
  T.subobjectClassifier.char (T.pair T.subobjectClassifier.truth T.subobjectClassifier.truth)
    (mono_of_terminal T.terminal _)

/-- The order on predicates: `p` is the conjunction of `p` and `q`. -/
def Implies {X : T.cat.Obj} (p q : T.cat.Hom X (Omega T)) : Prop :=
  T.cat.comp (T.pair p q) T.meet = p

theorem comp_always {X Y : T.cat.Obj} (f : T.cat.Hom X Y) :
    T.cat.comp f (T.always Y) = T.always X := by
  rw [always, ← (T.cat.assoc _ _ _).toEq]
  exact _root_.congrArg (T.cat.comp · _) (T.terminal.hom_ext _ _)

theorem always_terminal : T.always (Terminal T) = T.subobjectClassifier.truth := by
  rw [always, T.terminal.hom_ext (T.terminal.arrow _) (T.cat.id _)]
  exact (T.cat.id_left _).toEq

/-- True and true is true. -/
theorem pair_always_meet (X : T.cat.Obj) :
    T.cat.comp (T.pair (T.always X) (T.always X)) T.meet = T.always X := by
  have h := (T.subobjectClassifier.char_pullback
    (T.pair T.subobjectClassifier.truth T.subobjectClassifier.truth)
    (mono_of_terminal T.terminal _)).comm
  have h' : T.pair (T.always X) (T.always X) = T.cat.comp (T.terminal.arrow X)
      (T.pair T.subobjectClassifier.truth T.subobjectClassifier.truth) :=
    ((T.products _ _).comp_lift _ _ _).symm
  rw [h', (T.cat.assoc _ _ _).toEq]
  exact (_root_.congrArg (T.cat.comp _) h).trans (T.comp_always _)

end ElementaryTopos

/-! ## The topos of types -/

/-- Types and functions. -/
noncomputable abbrev typesCategory : Category.{1, 0} where
  Obj := Type
  Hom A B := A → B
  id _ := fun x => x
  comp f g := fun x => g (f x)
  assoc _ _ _ := Path.refl _
  id_left _ := Path.refl _
  id_right _ := Path.refl _

/-- The type with one element. -/
noncomputable abbrev typesTerminal : TerminalObject typesCategory where
  obj := Unit
  arrow _ := fun _ => ()
  uniq _ := Path.refl _

/-- Pairs. -/
noncomputable abbrev typesProduct (A B : Type) : BinaryProduct typesCategory A B where
  prodObj := A × B
  fst := Prod.fst
  snd := Prod.snd
  lift f g := fun x => (f x, g x)
  fst_lift _ _ := Path.refl _
  snd_lift _ _ := Path.refl _
  hom_ext _ _ e₁ e₂ := Path.stepChain
    (funext fun x => Prod.ext (congrFun e₁.toEq x) (congrFun e₂.toEq x))

/-- A monomorphism of types is injective. -/
theorem injective_of_mono {A B : Type} {m : A → B} (hm : Mono typesCategory m) {a b : A}
    (h : m a = m b) : a = b :=
  congrFun (hm Unit (fun _ => a) (fun _ => b) (funext fun _ => h)) ()

/-- Propositions classify subtypes. The characteristic map of `m` says that a point is in the
image. -/
noncomputable abbrev typesClassifier : SubobjectClassifier typesCategory typesTerminal where
  omega := Prop
  truth := fun _ => True
  char m _ := fun b => ∃ a, m a = b
  char_pullback m hm :=
    { comm := funext fun a => eq_true ⟨a, rfl⟩
      lift := fun X h k e => by
        have hx : ∀ x, ∃ a, m a = h x := fun x => of_eq_true (congrFun e x)
        exact ⟨fun x => (hx x).choose, funext fun x => (hx x).choose_spec, rfl⟩
      hom_ext := fun X h k e _ => hm X h k e }
  char_unique m _ χ hp := Path.stepChain (funext fun b => propext
    ⟨fun hb => by
      obtain ⟨l, hl, _⟩ := hp.lift Unit (fun _ => b) (fun _ => ()) (funext fun _ => eq_true hb)
      exact ⟨l (), congrFun hl ()⟩,
    fun ⟨a, ha⟩ => ha ▸ of_eq_true (congrFun hp.comm a)⟩)

section Elements

variable {A B : Type} (p : BinaryProduct typesCategory A B)

/-- The element of a product with given components. -/
def element (a : A) (b : B) : p.prodObj :=
  p.lift (X := Unit) (fun _ => a) (fun _ => b) ()

theorem fst_element (a : A) (b : B) : p.fst (element p a b) = a :=
  congrFun (p.fst_lift (X := Unit) (fun _ => a) (fun _ => b)).toEq ()

theorem snd_element (a : A) (b : B) : p.snd (element p a b) = b :=
  congrFun (p.snd_lift (X := Unit) (fun _ => a) (fun _ => b)).toEq ()

theorem element_eta (z : p.prodObj) : element p (p.fst z) (p.snd z) = z :=
  congrFun (p.hom_ext (X := Unit) (fun _ => element p (p.fst z) (p.snd z)) (fun _ => z)
    (Path.stepChain (funext fun _ => fst_element p _ _))
    (Path.stepChain (funext fun _ => snd_element p _ _))).toEq ()

end Elements

/-- The predicates on a type. -/
noncomputable abbrev typesPower (A : Type) :
    PowerObject typesCategory typesTerminal typesClassifier A where
  power := A → Prop
  prod := typesProduct A (A → Prop)
  member := fun z => z.2 z.1
  transpose p g := fun x a => g (element p a x)
  transpose_beta p g := Path.stepChain (funext fun z => _root_.congrArg g (element_eta p z))
  transpose_unique p g t h := Path.stepChain (funext fun x => funext fun a => by
    have e : t (p.snd (element p a x)) (p.fst (element p a x)) = g (element p a x) :=
      congrFun h.toEq (element p a x)
    rwa [snd_element, fst_element] at e)

/-- The functions between two types. -/
noncomputable abbrev typesExponential (A B : Type) : ExponentialObject typesCategory A B where
  expObj := A → B
  prod := typesProduct (A → B) A
  eval := fun z => z.1 z.2
  curry p g := fun x a => g (element p x a)
  curry_beta p g := Path.stepChain (funext fun z => _root_.congrArg g (element_eta p z))
  curry_unique p g t h := Path.stepChain (funext fun x => funext fun a => by
    have e : t (p.fst (element p x a)) (p.snd (element p x a)) = g (element p x a) :=
      congrFun h.toEq (element p x a)
    rwa [snd_element, fst_element] at e)

/-- The topos of types. -/
noncomputable abbrev typesTopos : ElementaryTopos.{1, 0} where
  cat := typesCategory
  terminal := typesTerminal
  products := typesProduct
  pullbacks := fun {A B _} f g =>
    ⟨{ z : A × B // f z.1 = g z.2 }, fun z => z.1.1, fun z => z.1.2,
      { comm := funext fun z => z.2
        lift := fun _ h k e => ⟨fun x => ⟨(h x, k x), congrFun e x⟩, rfl, rfl⟩
        hom_ext := fun _ _ _ e₁ e₂ => funext fun x =>
          Subtype.ext (Prod.ext (congrFun e₁ x) (congrFun e₂ x)) }⟩
  subobjectClassifier := typesClassifier
  powerObject := typesPower
  exponential := typesExponential

/-- A terminal type has at most one element, so `Bool` isn't one. -/
theorem terminal_subsingleton (T : TerminalObject typesCategory) (a b : T.obj) : a = b :=
  congrFun (T.hom_ext (A := Unit) (fun _ => a) (fun _ => b)) ()

theorem terminal_ne_bool (T : TerminalObject typesCategory) : T.obj ≠ Bool := by
  intro h
  have key : ∀ X : Type, X = Bool → (∀ a b : X, a = b) → False := by
    rintro _ rfl hb
    exact Bool.noConfusion (hb true false)
  exact key _ h (terminal_subsingleton T)

/-- A classifier for types has two different values, because the empty type and the whole of
`Unit` are different subobjects. -/
theorem omega_has_two_points (T : TerminalObject typesCategory)
    (S : SubobjectClassifier typesCategory T) : ∃ a b : S.omega, a ≠ b := by
  have hm : Mono typesCategory (A := Empty) (B := Unit) (fun e => e.elim) :=
    fun _ h _ _ => funext fun x => (h x).elim
  refine ⟨S.char (A := Empty) (B := Unit) (fun e => e.elim) hm (), S.truth (T.arrow Unit ()),
    fun h => ?_⟩
  obtain ⟨l, _⟩ := (S.char_pullback (A := Empty) (B := Unit) (fun e => e.elim) hm).lift Unit
    (fun _ => ()) (T.arrow Unit) (funext fun _ => h)
  exact (l ()).elim

/-! ## Internal logic -/

/-- Conjunction of propositions. -/
theorem meet_types (p q : Prop) : typesTopos.meet (p, q) = (p ∧ q) := by
  show (∃ _ : Unit, (True, True) = (p, q)) = (p ∧ q)
  refine propext ⟨?_, ?_⟩
  · rintro ⟨_, h⟩
    exact ⟨of_eq_true (_root_.congrArg Prod.fst h).symm,
      of_eq_true (_root_.congrArg Prod.snd h).symm⟩
  · rintro ⟨hp, hq⟩
    exact ⟨(), by rw [eq_true hp, eq_true hq]⟩

/-- The order on predicates is implication at each point. -/
theorem implies_types {X : Type} (p q : X → Prop) :
    typesTopos.Implies (X := X) p q ↔ ∀ x, p x → q x := by
  constructor
  · intro h x hx
    have hc : typesTopos.meet (p x, q x) = p x := congrFun h x
    rw [meet_types] at hc
    exact (hc.mpr hx).2
  · intro h
    refine funext fun x => ?_
    show typesTopos.meet (p x, q x) = p x
    rw [meet_types]
    exact propext ⟨And.left, fun hx => ⟨hx, h x hx⟩⟩

/-- Falsity, disjunction and implication, specified by the order on predicates. Truth and
conjunction are part of the topos. -/
structure InternalLogic (T : ElementaryTopos.{u, v}) where
  /-- Falsity. -/
  falsity : T.cat.Hom (Terminal T) (Omega T)
  /-- Disjunction. -/
  orOp : T.cat.Hom (T.products (Omega T) (Omega T)).prodObj (Omega T)
  /-- Implication. -/
  impOp : T.cat.Hom (T.products (Omega T) (Omega T)).prodObj (Omega T)
  /-- Falsity implies every predicate. -/
  falsity_law : ∀ {X : T.cat.Obj} (p : T.cat.Hom X (Omega T)),
    T.Implies (T.cat.comp (T.terminal.arrow X) falsity) p
  /-- Disjunction is the least upper bound. -/
  or_law : ∀ {X : T.cat.Obj} (p q r : T.cat.Hom X (Omega T)),
    T.Implies (T.cat.comp (T.pair p q) orOp) r ↔ T.Implies p r ∧ T.Implies q r
  /-- Implication is adjoint to conjunction. -/
  imp_law : ∀ {X : T.cat.Obj} (p q r : T.cat.Hom X (Omega T)),
    T.Implies r (T.cat.comp (T.pair p q) impOp) ↔ T.Implies (T.cat.comp (T.pair r p) T.meet) q

/-- The logic of propositions. -/
noncomputable def typesLogic : InternalLogic typesTopos where
  falsity := fun _ => False
  orOp := fun z => z.1 ∨ z.2
  impOp := fun z => z.1 → z.2
  falsity_law p := (implies_types _ p).2 fun _ h => h.elim
  or_law p q r := by
    rw [implies_types, implies_types, implies_types]
    exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
      fun h x hx => hx.elim (h.1 x) (h.2 x)⟩
  imp_law {X} p q r := by
    rw [implies_types, implies_types]
    refine forall_congr' fun x => ?_
    show (r x → p x → q x) ↔ (typesTopos.meet (r x, p x) → q x)
    rw [meet_types]
    exact and_imp.symm

/-- The laws determine the operations for types. -/
theorem internalLogic_types (L : InternalLogic typesTopos) (p q : Prop) :
    L.falsity () = False ∧ L.orOp (p, q) = (p ∨ q) ∧ L.impOp (p, q) = (p → q) := by
  have hor : ∀ r : Prop, (L.orOp (p, q) → r) ↔ (p → r) ∧ (q → r) := by
    intro r
    have h := L.or_law (X := Unit) (fun _ => p) (fun _ => q) (fun _ => r)
    rw [implies_types, implies_types, implies_types] at h
    exact ⟨fun e => ⟨(h.1 fun _ => e).1 (), (h.1 fun _ => e).2 ()⟩,
      fun e => h.2 ⟨fun _ => e.1, fun _ => e.2⟩ ()⟩
  have himp : ∀ r : Prop, (r → L.impOp (p, q)) ↔ (r ∧ p → q) := by
    intro r
    have h := L.imp_law (X := Unit) (fun _ => p) (fun _ => q) (fun _ => r)
    rw [implies_types, implies_types] at h
    have hm : typesTopos.meet (r, p) = (r ∧ p) := meet_types r p
    exact ⟨fun e hx => h.1 (fun _ => e) () (hm.mpr hx), fun e => h.2 (fun _ hx => e (hm.mp hx)) ()⟩
  refine ⟨eq_false fun h => ?_, propext ⟨?_, ?_⟩, propext ⟨fun h hp => ?_, fun h => ?_⟩⟩
  · exact (implies_types _ _).1 (L.falsity_law (X := Unit) fun _ => False) () h
  · exact (hor (p ∨ q)).2 ⟨Or.inl, Or.inr⟩
  · have h := (hor (L.orOp (p, q))).1 fun x => x
    exact fun hx => hx.elim h.1 h.2
  · exact (himp True).1 (fun _ => h) ⟨trivial, hp⟩
  · exact (himp True).2 (fun hx => h hx.2) trivial

/-- Types satisfy excluded middle: `p` or `p → false` is true. -/
theorem excluded_middle_types (L : InternalLogic typesTopos) (p : Prop) :
    L.orOp (p, L.impOp (p, L.falsity ())) = True := by
  rw [(internalLogic_types L _ _).2.1, (internalLogic_types L _ _).2.2,
    (internalLogic_types L p p).1]
  exact eq_true (Classical.em p)

/-! ## Geometric morphisms -/

/-- A geometric morphism: an adjunction whose left adjoint preserves the terminal object and
pullbacks. -/
structure GeometricMorphism (T : ElementaryTopos.{u, v}) (S : ElementaryTopos.{u', v'}) where
  /-- The right adjoint. -/
  directImage : Functor T.cat S.cat
  /-- The left adjoint. -/
  inverseImage : Functor S.cat T.cat
  /-- The unit. -/
  unit : ∀ X : S.cat.Obj, S.cat.Hom X (directImage.onObj (inverseImage.onObj X))
  /-- The counit. -/
  counit : ∀ Y : T.cat.Obj, T.cat.Hom (inverseImage.onObj (directImage.onObj Y)) Y
  /-- The unit is natural. -/
  unit_natural : ∀ {X X' : S.cat.Obj} (f : S.cat.Hom X X'),
    Path (S.cat.comp f (unit X'))
      (S.cat.comp (unit X) (directImage.onHom (inverseImage.onHom f)))
  /-- The counit is natural. -/
  counit_natural : ∀ {Y Y' : T.cat.Obj} (g : T.cat.Hom Y Y'),
    Path (T.cat.comp (counit Y) g)
      (T.cat.comp (inverseImage.onHom (directImage.onHom g)) (counit Y'))
  /-- First triangle identity. -/
  triangle : ∀ X : S.cat.Obj,
    Path (T.cat.comp (inverseImage.onHom (unit X)) (counit (inverseImage.onObj X)))
      (T.cat.id (inverseImage.onObj X))
  /-- Second triangle identity. -/
  triangle' : ∀ Y : T.cat.Obj,
    Path (S.cat.comp (unit (directImage.onObj Y)) (directImage.onHom (counit Y)))
      (S.cat.id (directImage.onObj Y))
  /-- The inverse image of the terminal object is terminal. -/
  terminal : ∀ {Y : T.cat.Obj}, (∃ _ : T.cat.Hom Y (inverseImage.onObj (Terminal S)), True) ∧
    ∀ f g : T.cat.Hom Y (inverseImage.onObj (Terminal S)), f = g
  /-- The inverse image of a pullback is a pullback. -/
  pullback : ∀ {P A B D : S.cat.Obj} {f : S.cat.Hom A D} {g : S.cat.Hom B D}
    {p : S.cat.Hom P A} {q : S.cat.Hom P B}, IsPullback S.cat f g p q →
      IsPullback T.cat (inverseImage.onHom f) (inverseImage.onHom g) (inverseImage.onHom p)
        (inverseImage.onHom q)

/-- The identity. -/
noncomputable def GeometricMorphism.identity (T : ElementaryTopos.{u, v}) :
    GeometricMorphism T T where
  directImage := Functor.identity T.cat
  inverseImage := Functor.identity T.cat
  unit := T.cat.id
  counit := T.cat.id
  unit_natural f := Path.trans (T.cat.id_right f) (Path.symm (T.cat.id_left f))
  counit_natural f := Path.trans (T.cat.id_left f) (Path.symm (T.cat.id_right f))
  triangle X := T.cat.id_left (T.cat.id X)
  triangle' X := T.cat.id_left (T.cat.id X)
  terminal := ⟨⟨T.terminal.arrow _, trivial⟩, T.terminal.hom_ext⟩
  pullback h := h

/-- The inverse image of the empty type is empty. So the constant functor with value `Unit`, which
preserves the terminal object and pullbacks, is not the inverse image of a geometric morphism. -/
theorem GeometricMorphism.inverseImage_empty (m : GeometricMorphism typesTopos typesTopos)
    (x : m.inverseImage.onObj Empty) : False :=
  (m.counit Empty (m.inverseImage.onHom (A := Empty) (fun e => e.elim) x)).elim

/-! ## Lawvere-Tierney topologies -/

/-- A Lawvere-Tierney topology: an operation on truth values that preserves truth and conjunction
and is idempotent. -/
structure LawvereTierneyTopology (T : ElementaryTopos.{u, v}) where
  /-- The operation. -/
  j : T.cat.Hom (Omega T) (Omega T)
  /-- It preserves truth. -/
  j_truth : Path (T.cat.comp T.subobjectClassifier.truth j) T.subobjectClassifier.truth
  /-- It is idempotent. -/
  j_idem : Path (T.cat.comp j j) j
  /-- It preserves conjunction. -/
  j_meet : Path (T.cat.comp T.meet j)
    (T.cat.comp (T.pair (T.cat.comp (T.products (Omega T) (Omega T)).fst j)
      (T.cat.comp (T.products (Omega T) (Omega T)).snd j)) T.meet)

/-- The identity is a topology on every topos. -/
noncomputable def idTopology (T : ElementaryTopos.{u, v}) : LawvereTierneyTopology T where
  j := T.cat.id _
  j_truth := T.cat.id_right _
  j_idem := T.cat.id_right _
  j_meet := Path.stepChain (by
    have h : T.pair (T.cat.comp (T.products (Omega T) (Omega T)).fst (T.cat.id _))
        (T.cat.comp (T.products (Omega T) (Omega T)).snd (T.cat.id _)) = T.cat.id _ :=
      ((T.products (Omega T) (Omega T)).hom_ext _ _
        (Path.stepChain (by
          rw [((T.products _ _).fst_lift _ _).toEq, (T.cat.id_right _).toEq,
            (T.cat.id_left _).toEq]))
        (Path.stepChain (by
          rw [((T.products _ _).snd_lift _ _).toEq, (T.cat.id_right _).toEq,
            (T.cat.id_left _).toEq]))).toEq
    rw [h, (T.cat.id_right _).toEq, (T.cat.id_left _).toEq])

/-- So is the operation with constant value "true". Every subobject is dense for it. -/
noncomputable def denseTopology (T : ElementaryTopos.{u, v}) : LawvereTierneyTopology T where
  j := T.always _
  j_truth := Path.stepChain ((T.comp_always _).trans T.always_terminal)
  j_idem := Path.stepChain (T.comp_always _)
  j_meet := Path.stepChain (by
    rw [T.comp_always, T.comp_always, T.comp_always, T.pair_always_meet])

/-- Types have no other topologies. -/
theorem types_topologies (J : LawvereTierneyTopology typesTopos) :
    J.j = (fun p => p) ∨ J.j = fun _ => True := by
  have ht : J.j True = True := congrFun J.j_truth.toEq ()
  by_cases hf : J.j False
  · refine Or.inr (funext fun p => ?_)
    by_cases hp : p
    · rw [eq_true hp, ht]
    · rw [eq_false hp]
      exact eq_true hf
  · refine Or.inl (funext fun p => ?_)
    by_cases hp : p
    · rw [eq_true hp, ht]
    · rw [eq_false hp]
      exact eq_false hf

/-- Negation is not a topology. -/
theorem negation_not_topology (J : LawvereTierneyTopology typesTopos) : J.j ≠ Not := by
  intro h
  have ht : J.j True = True := congrFun J.j_truth.toEq ()
  rw [h] at ht
  exact (of_eq_true ht) trivial

/-! ## Sheaves -/

/-- A predicate that the topology leaves unchanged. -/
structure ClosedPredicate (T : ElementaryTopos.{u, v}) (J : LawvereTierneyTopology T) where
  /-- The object. -/
  obj : T.cat.Obj
  /-- The predicate. -/
  predicate : T.cat.Hom obj (Omega T)
  /-- It is closed. -/
  closed : Path (T.cat.comp predicate J.j) predicate

/-- A monomorphism is dense if the closure of its image is everything. -/
def IsDense {T : ElementaryTopos.{u, v}} (J : LawvereTierneyTopology T) {A B : T.cat.Obj}
    (m : T.cat.Hom A B) (hm : Mono T.cat m) : Prop :=
  T.cat.comp (T.subobjectClassifier.char m hm) J.j = T.always B

/-- A sheaf: every map from a dense subobject extends in exactly one way. -/
def IsSheaf {T : ElementaryTopos.{u, v}} (J : LawvereTierneyTopology T) (F : T.cat.Obj) : Prop :=
  ∀ {A B : T.cat.Obj} (m : T.cat.Hom A B) (hm : Mono T.cat m), IsDense J m hm →
    ∀ f : T.cat.Hom A F, ∃ g : T.cat.Hom B F, T.cat.comp m g = f ∧
      ∀ g', T.cat.comp m g' = f → g' = g

/-- Every object is a sheaf for the identity, because only isomorphisms are dense. -/
theorem isSheaf_idTopology (T : ElementaryTopos.{u, v}) (F : T.cat.Obj) :
    IsSheaf (idTopology T) F := by
  intro A B m hm hd f
  have hd' : T.subobjectClassifier.char m hm = T.always B :=
    (T.cat.id_right _).toEq.symm.trans hd
  obtain ⟨l, hl, _⟩ := (T.subobjectClassifier.char_pullback m hm).lift B (T.cat.id B)
    (T.terminal.arrow B) ((T.cat.id_left _).toEq.trans hd')
  have hl' : T.cat.comp m l = T.cat.id A := hm _ _ _ (by
    rw [(T.cat.assoc _ _ _).toEq, hl, (T.cat.id_right _).toEq, (T.cat.id_left _).toEq])
  refine ⟨T.cat.comp l f, ?_, fun g' hg' => ?_⟩
  · rw [← (T.cat.assoc _ _ _).toEq, hl', (T.cat.id_left _).toEq]
  · rw [← hg', ← (T.cat.assoc _ _ _).toEq, hl, (T.cat.id_left _).toEq]

/-- A type is a sheaf for the dense topology exactly if it has one element. -/
theorem isSheaf_denseTopology_iff (F : Type) :
    IsSheaf (denseTopology typesTopos) F ↔ ∃ a : F, ∀ b, b = a := by
  constructor
  · intro h
    obtain ⟨g, _, hg⟩ := h (A := Empty) (B := Unit) (fun e => e.elim)
      (fun _ k _ _ => funext fun x => (k x).elim) (typesTopos.comp_always _) (fun e => e.elim)
    exact ⟨g (), fun b => congrFun (hg (fun _ => b) (funext fun e => e.elim)) ()⟩
  · rintro ⟨a, ha⟩ A B m hm _ f
    exact ⟨fun _ => a, funext fun x => (ha (f x)).symm, fun g' _ => funext fun x => ha (g' x)⟩

/-- `Bool` is a sheaf for the identity and not for the dense topology. -/
theorem bool_sheaf : IsSheaf (idTopology typesTopos) Bool ∧
    ¬ IsSheaf (denseTopology typesTopos) Bool := by
  refine ⟨isSheaf_idTopology typesTopos Bool, fun h => ?_⟩
  obtain ⟨a, ha⟩ := (isSheaf_denseTopology_iff Bool).1 h
  exact Bool.noConfusion ((ha true).trans (ha false).symm)

end ToposTheory
end Topology
end Path
end ComputationalPaths
