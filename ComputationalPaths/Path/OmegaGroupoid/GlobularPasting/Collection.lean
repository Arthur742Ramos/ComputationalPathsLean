/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.OmegaGroupoid.GlobularPasting.StrictModel

/-!
# Collections and operads

Globular collections over the pasting diagrams, their substitution as a monoidal structure, and
the monad of an operad.
-/

namespace ComputationalPaths.Path.OmegaFoundations

universe u v w u₁

namespace GlobularSet

/-- The terminal globular set has exactly one cell at every dimension. -/
def terminal : GlobularSet.{u} where
  Cell _ := PUnit.{u + 1}
  source _ := PUnit.unit
  target _ := PUnit.unit
  source_source _ := rfl
  target_source _ := rfl

/-- The unique map to the terminal globular set. -/
def terminalMap (G : GlobularSet.{u}) : Map G terminal.{u} where
  app _ := PUnit.unit
  source_app _ := rfl
  target_app _ := rfl

theorem terminalMap_unique {G : GlobularSet.{u}} (f : Map G terminal.{u}) : f = terminalMap G := by
  apply Map.ext
  intro n p
  exact @Subsingleton.elim PUnit _ _ _

/-- Cellwise unique lifts of a globular square assemble into a unique
globular cone lift. Boundary compatibility follows from uniqueness. -/
theorem square_globular_pullback {A B C D X : GlobularSet.{u}}
    (f : Map A B) (g : Map A C) (h : Map B D) (k : Map C D)
    (lift : ∀ {n} (p : B.Cell n) (q : C.Cell n), h.app p = k.app q →
      ∃! r : A.Cell n, f.app r = p ∧ g.app r = q)
    (p : Map X B) (q : Map X C) (hpq : Map.comp h p = Map.comp k q) :
    ∃! d : Map X A, Map.comp f d = p ∧ Map.comp g d = q := by
  have ex (n : Nat) (x : X.Cell n) := lift (p.app x) (q.app x)
    (_root_.congrArg (fun t : Map X D => t.app x) hpq)
  let d {n : Nat} (x : X.Cell n) := (ex n x).choose
  have hd {n : Nat} (x : X.Cell n) : f.app (d x) = p.app x ∧ g.app (d x) = q.app x :=
    (ex n x).choose_spec.1
  let r : Map X A := {
    app := d
    source_app := fun x => (ex _ (X.source x)).choose_spec.2 _ ⟨
      (f.source_app _).symm.trans ((_root_.congrArg B.source (hd x).1).trans (p.source_app x)),
      (g.source_app _).symm.trans ((_root_.congrArg C.source (hd x).2).trans (q.source_app x))⟩
    target_app := fun x => (ex _ (X.target x)).choose_spec.2 _ ⟨
      (f.target_app _).symm.trans ((_root_.congrArg B.target (hd x).1).trans (p.target_app x)),
      (g.target_app _).symm.trans ((_root_.congrArg C.target (hd x).2).trans (q.target_app x))⟩ }
  refine ⟨r, ⟨?_, ?_⟩, ?_⟩
  · apply Map.ext
    intro n x
    exact (hd x).1
  · apply Map.ext
    intro n x
    exact (hd x).2
  · intro s hs
    apply Map.ext
    intro n x
    exact (ex n x).choose_spec.2 (s.app x) ⟨
      _root_.congrArg (fun t : Map X B => t.app x) hs.1,
      _root_.congrArg (fun t : Map X C => t.app x) hs.2⟩

end GlobularSet

/-- A collection of operations with arities in the implemented pasting
monad. This is the slice presentation of Raftogianis, Proposition 3.2;
substitution and an operad structure are additional data, not presumed. -/
structure GlobularCollection where
  operations : GlobularSet.{u}
  arity : GlobularSet.Map operations (Pasting.globular GlobularSet.terminal.{u})

namespace GlobularCollection

/-- Forget labels, retaining the entire recursive globular pasting shape. -/
def shape (G : GlobularSet.{u}) : GlobularSet.Map (Pasting.globular G)
    (Pasting.globular GlobularSet.terminal.{u}) := Pasting.mapGlobular (GlobularSet.terminalMap G)

theorem shape_map {G H : GlobularSet.{u}} (f : GlobularSet.Map G H)
    {n : Nat} (p : Pasting n G) : (shape H).app (Pasting.map f p) = (shape G).app p := by
  exact (Pasting.map_comp f (GlobularSet.terminalMap H) p).trans
    (_root_.congrArg (fun k => Pasting.map k p)
      (GlobularSet.terminalMap_unique (GlobularSet.Map.comp (GlobularSet.terminalMap H) f)))

/-- An operation and an actual labelled input diagram with matching arity. -/
def application (C : GlobularCollection.{u}) (G : GlobularSet.{u}) : GlobularSet.{u} :=
  GlobularSet.pullback C.arity (shape G)

/-- The operation of a labelled operation. -/
def operation (C : GlobularCollection.{u}) (G : GlobularSet.{u}) :
    GlobularSet.Map (C.application G) C.operations := GlobularSet.pullbackFst C.arity (shape G)

/-- The input diagram of a labelled operation. -/
def inputs (C : GlobularCollection.{u}) (G : GlobularSet.{u}) :
    GlobularSet.Map (C.application G) (Pasting.globular G) :=
    GlobularSet.pullbackSnd C.arity (shape G)

/-- Relabelling leaves the operation itself unchanged. -/
def map (C : GlobularCollection.{u}) {G H : GlobularSet.{u}} (f : GlobularSet.Map G H) :
    GlobularSet.Map (C.application G) (C.application H) where
  app p := ⟨⟨p.val.1, Pasting.map f p.val.2⟩, p.property.trans (shape_map f p.val.2).symm⟩
  source_app p := Subtype.ext (Prod.ext rfl ((Pasting.mapGlobular f).source_app p.val.2))
  target_app p := Subtype.ext (Prod.ext rfl ((Pasting.mapGlobular f).target_app p.val.2))

/-- A collection as a functor on globular sets. -/
def functor (C : GlobularCollection.{u}) :
    CategoryTheory.Functor GlobularSet.{u} GlobularSet.{u} where
  obj := C.application
  map := C.map
  map_id G := by
    apply GlobularSet.Map.ext
    intro n p
    exact Subtype.ext (Prod.ext rfl (Pasting.map_id G p.val.2))
  map_comp f g := by
    apply GlobularSet.Map.ext
    intro n p
    exact Subtype.ext (Prod.ext rfl (Pasting.map_comp f g p.val.2).symm)

/-- The collection's arity transformation is an actual natural transformation. -/
def arityTransformation (C : GlobularCollection.{u}) :
    CategoryTheory.NatTrans C.functor Pasting.pastingFunctor where
  app := C.inputs
  naturality {X Y} f := by
    apply GlobularSet.Map.ext
    intro n p
    rfl

/-- Each arity naturality square has a unique labelled-operation lift. -/
theorem arity_cartesian (C : GlobularCollection.{u}) {G H : GlobularSet.{u}}
    (f : GlobularSet.Map G H) {n : Nat} (p : Pasting n G) (q : (C.application H).Cell n)
    (h : Pasting.map f p = (C.inputs H).app q) :
    ∃! r : (C.application G).Cell n, (C.inputs G).app r = p ∧ (C.map f).app r = q := by
  let r : (C.application G).Cell n := ⟨⟨q.val.1, p⟩,
    q.property.trans ((_root_.congrArg (shape H).app h.symm).trans (shape_map f p))⟩
  refine ⟨r, ⟨rfl, Subtype.ext (Prod.ext rfl h)⟩, ?_⟩
  intro s hs
  apply Subtype.ext
  exact Prod.ext (_root_.congrArg (fun t : (C.application H).Cell n => t.val.1) hs.2) hs.1

/-- The same square is a pullback in globular sets, including both boundary
equations and uniqueness for arbitrary globular cones. -/
theorem arity_globular_pullback (C : GlobularCollection.{u}) {G H X : GlobularSet.{u}}
    (f : GlobularSet.Map G H) (p : GlobularSet.Map X (Pasting.globular G))
    (q : GlobularSet.Map X (C.application H))
    (h : GlobularSet.Map.comp (Pasting.mapGlobular f) p = GlobularSet.Map.comp (C.inputs H) q) :
    ∃! d : GlobularSet.Map X (C.application G),
      GlobularSet.Map.comp (C.inputs G) d = p ∧ GlobularSet.Map.comp (C.map f) d = q := by
  let d : GlobularSet.Map X (C.application G) := GlobularSet.pullbackLift C.arity (shape G)
    (GlobularSet.Map.comp (C.operation H) q) p (by
      apply GlobularSet.Map.ext
      intro n x
      have hx := _root_.congrArg (fun k : GlobularSet.Map X (Pasting.globular H) => k.app x) h
      exact (q.app x).property.trans
        ((_root_.congrArg (shape H).app hx.symm).trans (shape_map f (p.app x))))
  refine ⟨d, ⟨?_, ?_⟩, ?_⟩
  · apply GlobularSet.Map.ext
    intro n x
    rfl
  · apply GlobularSet.Map.ext
    intro n x
    exact Subtype.ext (Prod.ext rfl
      (_root_.congrArg (fun k : GlobularSet.Map X (Pasting.globular H) => k.app x) h))
  · intro e he
    apply GlobularSet.Map.ext
    intro n x
    apply Subtype.ext
    exact Prod.ext
      (_root_.congrArg (fun k : GlobularSet.Map X (C.application H) => (k.app x).val.1) he.2)
      (_root_.congrArg (fun k : GlobularSet.Map X (Pasting.globular G) => k.app x) he.1)

/-- The induced collection functor preserves globular pullbacks. Both
operation data and recursively labelled inputs are recovered uniquely. -/
theorem application_pullback_universal (C : GlobularCollection.{u}) {G H K X : GlobularSet.{u}}
    (f : GlobularSet.Map G K) (g : GlobularSet.Map H K)
    (p : GlobularSet.Map X (C.application G)) (q : GlobularSet.Map X (C.application H))
    (h : GlobularSet.Map.comp (C.map f) p = GlobularSet.Map.comp (C.map g) q) :
    ∃! d : GlobularSet.Map X (C.application (GlobularSet.pullback f g)),
      GlobularSet.Map.comp (C.map (GlobularSet.pullbackFst f g)) d = p ∧
      GlobularSet.Map.comp (C.map (GlobularSet.pullbackSnd f g)) d = q := by
  obtain ⟨t, ht, hu⟩ := Pasting.pasting_pullback_universal f g
    (GlobularSet.Map.comp (C.inputs G) p) (GlobularSet.Map.comp (C.inputs H) q) (by
      apply GlobularSet.Map.ext
      intro n x
      exact _root_.congrArg (fun k : GlobularSet.Map X (C.application K) => (k.app x).val.2) h)
  obtain ⟨d, hd, hdu⟩ := C.arity_globular_pullback (GlobularSet.pullbackFst f g) t p ht.1
  have hdq : GlobularSet.Map.comp (C.map (GlobularSet.pullbackSnd f g)) d = q := by
    apply GlobularSet.Map.ext
    intro n x
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · exact (_root_.congrArg (fun k : GlobularSet.Map X (C.application G) => (k.app x).val.1)
        hd.2).trans
        (_root_.congrArg (fun k : GlobularSet.Map X (C.application K) => (k.app x).val.1) h)
    · exact (_root_.congrArg (fun z => Pasting.map (GlobularSet.pullbackSnd f g) z)
        (_root_.congrArg (fun k : GlobularSet.Map X (Pasting.globular (GlobularSet.pullback f g)) =>
          k.app x) hd.1)).trans
          (_root_.congrArg (fun k : GlobularSet.Map X (Pasting.globular H) => k.app x) ht.2)
  refine ⟨d, ⟨hd.2, hdq⟩, ?_⟩
  intro e he
  apply hdu e
  refine ⟨?_, he.1⟩
  apply hu (GlobularSet.Map.comp (C.inputs (GlobularSet.pullback f g)) e)
  constructor
  · apply GlobularSet.Map.ext
    intro n x
    exact _root_.congrArg (fun k : GlobularSet.Map X (C.application G) => (k.app x).val.2) he.1
  · apply GlobularSet.Map.ext
    intro n x
    exact _root_.congrArg (fun k : GlobularSet.Map X (C.application H) => (k.app x).val.2) he.2

/-- Forgetting labels over the terminal globular set changes nothing. -/
theorem shape_terminal {n : Nat} (p : Pasting n GlobularSet.terminal.{u}) :
    (shape GlobularSet.terminal).app p = p := by
  have h : GlobularSet.terminalMap GlobularSet.terminal.{u} =
      GlobularSet.Map.id GlobularSet.terminal :=
    (GlobularSet.terminalMap_unique (GlobularSet.Map.id GlobularSet.terminal)).symm
  exact (_root_.congrArg (fun k => Pasting.map k p) h).trans (Pasting.map_id _ p)

/-- Recover the original operation by labelling its arity in the terminal
globular set. This is inverse to the operation projection at the terminal. -/
def atTerminal (C : GlobularCollection.{u}) :
    GlobularSet.Map C.operations (C.application GlobularSet.terminal) where
  app p := ⟨⟨p, C.arity.app p⟩, (shape_terminal (C.arity.app p)).symm⟩
  source_app p := Subtype.ext (Prod.ext rfl (C.arity.source_app p))
  target_app p := Subtype.ext (Prod.ext rfl (C.arity.target_app p))

/-- Applying a collection to the terminal globular set gives back its operations. -/
def applicationTerminalIso (C : GlobularCollection.{u}) :
    CategoryTheory.Iso (C.application GlobularSet.terminal) C.operations where
  hom := C.operation GlobularSet.terminal
  inv := C.atTerminal
  hom_inv_id := by
    apply GlobularSet.Map.ext
    intro n p
    exact Subtype.ext (Prod.ext rfl (p.property.trans (shape_terminal p.val.2)))
  inv_hom_id := by
    apply GlobularSet.Map.ext
    intro n p
    rfl

theorem atTerminal_arity (C : GlobularCollection.{u}) :
    GlobularSet.Map.comp (C.inputs GlobularSet.terminal) C.atTerminal = C.arity := by
  apply GlobularSet.Map.ext
  intro n p
  rfl

/-- The identity collection selects singleton arities in every dimension. -/
def identity : GlobularCollection.{u} where
  operations := GlobularSet.terminal
  arity := Pasting.singletonGlobular GlobularSet.terminal

/-- A cell as an application of the identity collection. -/
def identityApplicationIn (G : GlobularSet.{u}) :
    GlobularSet.Map G (identity.application G) where
  app p := ⟨⟨PUnit.unit, Pasting.singleton p⟩,
    (Pasting.map_singleton (GlobularSet.terminalMap G) p).symm⟩
  source_app p := Subtype.ext (Prod.ext rfl (Pasting.source_singleton G p))
  target_app p := Subtype.ext (Prod.ext rfl (Pasting.target_singleton G p))

theorem identityApplication_lift (G : GlobularSet.{u}) :
    ∃! d : GlobularSet.Map (identity.application G) G,
      GlobularSet.Map.comp (Pasting.singletonGlobular G) d = identity.inputs G ∧
      GlobularSet.Map.comp (GlobularSet.terminalMap G) d = identity.operation G := by
  apply Pasting.singleton_globular_pullback (GlobularSet.terminalMap G)
  apply GlobularSet.Map.ext
  intro n p
  exact p.property.symm

/-- The cell in an application of the identity collection. -/
noncomputable def identityApplicationOut (G : GlobularSet.{u}) :
    GlobularSet.Map (identity.application G) G := (identityApplication_lift G).choose

theorem identityApplicationOut_inputs (G : GlobularSet.{u}) :
    GlobularSet.Map.comp (Pasting.singletonGlobular G) (identityApplicationOut G) =
    identity.inputs G :=
  (identityApplication_lift G).choose_spec.1.1

/-- Applying the identity collection does nothing, up to isomorphism. -/
noncomputable def identityApplicationIso (G : GlobularSet.{u}) :
    CategoryTheory.Iso (identity.application G) G where
  hom := identityApplicationOut G
  inv := identityApplicationIn G
  hom_inv_id := by
    apply GlobularSet.Map.ext
    intro n p
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · exact @Subsingleton.elim PUnit _ _ _
    · exact _root_.congrArg (fun k : GlobularSet.Map (identity.application G)
        (Pasting.globular G) => k.app p)
        (identityApplicationOut_inputs G)
  inv_hom_id := by
    apply GlobularSet.Map.ext
    intro n p
    apply Pasting.singleton_injective G
    exact _root_.congrArg (fun k : GlobularSet.Map (identity.application G) (Pasting.globular G) =>
      k.app ((identityApplicationIn G).app p)) (identityApplicationOut_inputs G)

theorem identityApplicationOut_natural {G H : GlobularSet.{u}} (f : GlobularSet.Map G H) :
    GlobularSet.Map.comp (identityApplicationOut H) (identity.map f) =
      GlobularSet.Map.comp f (identityApplicationOut G) := by
  apply GlobularSet.Map.ext
  intro n p
  apply Pasting.singleton_injective H
  exact (_root_.congrArg (fun k : GlobularSet.Map (identity.application H) (Pasting.globular H) =>
      k.app ((identity.map f).app p)) (identityApplicationOut_inputs H)).trans
    ((_root_.congrArg (fun q => Pasting.map f q)
      (_root_.congrArg (fun k : GlobularSet.Map (identity.application G) (Pasting.globular G) =>
        k.app p)
        (identityApplicationOut_inputs G)).symm).trans
      (Pasting.map_singleton f ((identityApplicationOut G).app p)))

/-- Substitution of collections: an outer operation whose inputs are inner
operations. Its arity is obtained by the verified globular multiplication. -/
noncomputable def substitute (C D : GlobularCollection.{u}) : GlobularCollection.{u} where
  operations := C.application D.operations
  arity := GlobularSet.Map.comp (Pasting.flattenGlobular GlobularSet.terminal)
    (GlobularSet.Map.comp (Pasting.mapGlobular D.arity) (C.inputs D.operations))

/-- The operation part of a nested labelled operation forgets only the
inner input labels, not the inner operations or their placement. -/
def substitutionOperation (C D : GlobularCollection.{u}) (G : GlobularSet.{u}) :
    GlobularSet.Map (C.application (D.application G)) (C.application D.operations) :=
  C.map (D.operation G)

/-- The input diagram of a nested application, flattened. -/
noncomputable def substitutionInputs (C D : GlobularCollection.{u}) (G : GlobularSet.{u}) :
    GlobularSet.Map (C.application (D.application G)) (Pasting.globular G) :=
  GlobularSet.Map.comp (Pasting.flattenGlobular G)
    (GlobularSet.Map.comp (Pasting.mapGlobular (D.inputs G)) (C.inputs (D.application G)))

theorem substitution_match (C D : GlobularCollection.{u}) (G : GlobularSet.{u}) :
    GlobularSet.Map.comp (C.substitute D).arity (C.substitutionOperation D G) =
      GlobularSet.Map.comp (shape G) (C.substitutionInputs D G) := by
  apply GlobularSet.Map.ext
  intro n p
  change (Pasting.flattenGlobular GlobularSet.terminal).app
      (Pasting.map D.arity (Pasting.map (D.operation G) p.val.2)) =
    (shape G).app ((Pasting.flattenGlobular G).app (Pasting.map (D.inputs G) p.val.2))
  apply Eq.trans (_root_.congrArg (Pasting.flattenGlobular GlobularSet.terminal).app
    (Pasting.map_comp (D.operation G) D.arity p.val.2))
  apply Eq.trans (_root_.congrArg (fun k => (Pasting.flattenGlobular GlobularSet.terminal).app
    (Pasting.map k p.val.2)) (GlobularSet.pullback_condition D.arity (shape G)))
  exact (_root_.congrArg (Pasting.flattenGlobular GlobularSet.terminal).app
    (Pasting.map_comp (D.inputs G) (shape G) p.val.2).symm).trans
      (Pasting.flatten_natural (GlobularSet.terminalMap G) (Pasting.map (D.inputs G) p.val.2)).symm

/-- Flatten the inputs of a nested application, preserving the outer
operation, every inner operation, and the combined arity. -/
noncomputable def substitutionComparison (C D : GlobularCollection.{u}) (G : GlobularSet.{u}) :
    GlobularSet.Map (C.application (D.application G)) ((C.substitute D).application G) :=
  GlobularSet.pullbackLift (C.substitute D).arity (shape G)
    (C.substitutionOperation D G) (C.substitutionInputs D G) (C.substitution_match D G)

theorem substitutionComparison_operation (C D : GlobularCollection.{u}) (G : GlobularSet.{u}) :
    GlobularSet.Map.comp ((C.substitute D).operation G) (C.substitutionComparison D G) =
      C.substitutionOperation D G := by
  apply GlobularSet.Map.ext
  intro n p
  rfl

theorem substitutionComparison_inputs (C D : GlobularCollection.{u}) (G : GlobularSet.{u}) :
    GlobularSet.Map.comp ((C.substitute D).inputs G) (C.substitutionComparison D G) =
      C.substitutionInputs D G := by
  apply GlobularSet.Map.ext
  intro n p
  rfl

/-- The substitution comparison commutes with arbitrary relabelling of
inputs. Its operation component remains the same nested operation. -/
theorem substitutionComparison_natural (C D : GlobularCollection.{u})
    {G H : GlobularSet.{u}} (f : GlobularSet.Map G H) :
    GlobularSet.Map.comp (C.substitutionComparison D H) (C.map (D.map f)) =
      GlobularSet.Map.comp ((C.substitute D).map f) (C.substitutionComparison D G) := by
  have hop : GlobularSet.Map.comp (D.operation H) (D.map f) = D.operation G := by
    apply GlobularSet.Map.ext
    intro n p
    rfl
  have hin : GlobularSet.Map.comp (D.inputs H) (D.map f) =
      GlobularSet.Map.comp (Pasting.mapGlobular f) (D.inputs G) := by
    apply GlobularSet.Map.ext
    intro n p
    rfl
  apply GlobularSet.Map.ext
  intro n p
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · apply Subtype.ext
    exact Prod.ext rfl ((Pasting.map_comp (D.map f) (D.operation H) p.val.2).trans
      (_root_.congrArg (fun k => Pasting.map k p.val.2) hop))
  · exact (_root_.congrArg (Pasting.flattenGlobular H).app
      ((Pasting.map_comp (D.map f) (D.inputs H) p.val.2).trans
        ((_root_.congrArg (fun k => Pasting.map k p.val.2) hin).trans
          (Pasting.map_comp (D.inputs G) (Pasting.mapGlobular f) p.val.2).symm))).trans
        (Pasting.flatten_natural f (Pasting.map (D.inputs G) p.val.2)).symm

/-- The substitution comparison has a unique inverse on every cell.
Multiplication cartesianness recovers the nested input diagram, and pasting
pullback preservation then recovers its inner-operation labels. -/
theorem substitutionComparison_unique_lift (C D : GlobularCollection.{u}) (G : GlobularSet.{u})
    {n : Nat} (p : ((C.substitute D).application G).Cell n) :
    ∃! r : (C.application (D.application G)).Cell n,
      (C.substitutionComparison D G).app r = p := by
  obtain ⟨t, ⟨ht, hs⟩, hu⟩ := Pasting.flatten_cartesian (GlobularSet.terminalMap G)
    p.val.2 (Pasting.map D.arity p.val.1.val.2) p.property.symm
  obtain ⟨w, hw, hw'⟩ := Pasting.pullback_pasting_exists D.arity (shape G)
    p.val.1.val.2 t hs.symm
  let r : (C.application (D.application G)).Cell n := ⟨⟨p.val.1.val.1, w⟩,
    p.val.1.property.trans ((_root_.congrArg (shape D.operations).app hw.symm).trans
      (shape_map (D.operation G) w))⟩
  refine ⟨r, ?_, ?_⟩
  · apply Subtype.ext
    exact Prod.ext (Subtype.ext (Prod.ext rfl hw))
      ((_root_.congrArg (Pasting.flattenGlobular G).app hw').trans ht)
  · intro s he
    have ho : s.val.1 = p.val.1.val.1 :=
      _root_.congrArg (fun z : ((C.substitute D).application G).Cell n => z.val.1.val.1) he
    have hm : Pasting.map (D.operation G) s.val.2 = p.val.1.val.2 :=
      _root_.congrArg (fun z : ((C.substitute D).application G).Cell n => z.val.1.val.2) he
    have hf : (Pasting.flattenGlobular G).app (Pasting.map (D.inputs G) s.val.2) = p.val.2 :=
      _root_.congrArg (fun z : ((C.substitute D).application G).Cell n => z.val.2) he
    have hshape : Pasting.map (shape G) (Pasting.map (D.inputs G) s.val.2) =
        Pasting.map D.arity p.val.1.val.2 :=
      (Pasting.map_comp (D.inputs G) (shape G) s.val.2).trans
        ((_root_.congrArg (fun k => Pasting.map k s.val.2)
          (GlobularSet.pullback_condition D.arity (shape G)).symm).trans
          ((Pasting.map_comp (D.operation G) D.arity s.val.2).symm.trans
            (_root_.congrArg (Pasting.map D.arity) hm)))
    have hi := hu (Pasting.map (D.inputs G) s.val.2) ⟨hf, hshape⟩
    exact Subtype.ext (Prod.ext ho (Pasting.pullback_pasting_ext D.arity (shape G)
      s.val.2 w (hm.trans hw.symm) (hi.trans hw'.symm)))

/-- The verified cellwise inverse respects both adjacent globular maps by
uniqueness; it does not add or quotient any nested operation data. -/
noncomputable def substitutionComparisonInverse (C D : GlobularCollection.{u})
    (G : GlobularSet.{u}) :
    GlobularSet.Map ((C.substitute D).application G) (C.application (D.application G)) where
  app p := (C.substitutionComparison_unique_lift D G p).choose
  source_app p := (C.substitutionComparison_unique_lift D G
    (((C.substitute D).application G).source p)).choose_spec.2 _
      (((C.substitutionComparison D G).source_app _).symm.trans
        (_root_.congrArg ((C.substitute D).application G).source
          (C.substitutionComparison_unique_lift D G p).choose_spec.1))
  target_app p := (C.substitutionComparison_unique_lift D G
    (((C.substitute D).application G).target p)).choose_spec.2 _
      (((C.substitutionComparison D G).target_app _).symm.trans
        (_root_.congrArg ((C.substitute D).application G).target
          (C.substitutionComparison_unique_lift D G p).choose_spec.1))

/-- Applying a substitution of collections is applying one collection after the other, up to
isomorphism. -/
noncomputable def substitutionComparisonIso (C D : GlobularCollection.{u}) (G : GlobularSet.{u}) :
    CategoryTheory.Iso (C.application (D.application G)) ((C.substitute D).application G) where
  hom := C.substitutionComparison D G
  inv := C.substitutionComparisonInverse D G
  hom_inv_id := by
    apply GlobularSet.Map.ext
    intro n p
    exact ((C.substitutionComparison_unique_lift D G
      ((C.substitutionComparison D G).app p)).choose_spec.2 p rfl).symm
  inv_hom_id := by
    apply GlobularSet.Map.ext
    intro n p
    exact (C.substitutionComparison_unique_lift D G p).choose_spec.1

/-- Substitution of collections implements composition of their actual
application functors, naturally in the input globular set. -/
noncomputable def substitutionFunctorIso (C D : GlobularCollection.{u}) :
    CategoryTheory.Iso (CategoryTheory.Functor.comp D.functor C.functor) (C.substitute D).functor :=
  CategoryTheory.NatIso.ofComponents (fun G => C.substitutionComparisonIso D G)
    (fun f => C.substitutionComparison_natural D f)

/-- Maps of collections preserve the actual recursive arity, not merely
the dimension or number of inputs. -/
structure Hom (C D : GlobularCollection.{u}) where
  operations : GlobularSet.Map C.operations D.operations
  arity : GlobularSet.Map.comp D.arity operations = C.arity

namespace Hom

/-- The identity map of a collection. -/
def id (C : GlobularCollection.{u}) : Hom C C where
  operations := GlobularSet.Map.id C.operations
  arity := rfl

/-- The composite of two maps of collections. -/
def comp {C D E : GlobularCollection.{u}} (g : Hom D E) (f : Hom C D) : Hom C E where
  operations := GlobularSet.Map.comp g.operations f.operations
  arity := by
    apply GlobularSet.Map.ext
    intro n p
    exact (_root_.congrArg (fun k : GlobularSet.Map D.operations
      (Pasting.globular GlobularSet.terminal) =>
      k.app (f.operations.app p)) g.arity).trans
        (_root_.congrArg (fun k : GlobularSet.Map C.operations
          (Pasting.globular GlobularSet.terminal) => k.app p) f.arity)

@[ext] theorem ext {C D : GlobularCollection.{u}} {f g : Hom C D}
    (h : f.operations = g.operations) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- Apply a collection map without changing a single input label. -/
def application {C D : GlobularCollection.{u}} (f : Hom C D) (G : GlobularSet.{u}) :
    GlobularSet.Map (C.application G) (D.application G) where
  app p := ⟨⟨f.operations.app p.val.1, p.val.2⟩,
    (_root_.congrArg (fun k : GlobularSet.Map C.operations
      (Pasting.globular GlobularSet.terminal) =>
      k.app p.val.1) f.arity).trans p.property⟩
  source_app p := Subtype.ext (Prod.ext (f.operations.source_app p.val.1) rfl)
  target_app p := Subtype.ext (Prod.ext (f.operations.target_app p.val.1) rfl)

theorem application_natural {C D : GlobularCollection.{u}} (f : Hom C D)
    {G H : GlobularSet.{u}} (g : GlobularSet.Map G H) :
    GlobularSet.Map.comp (f.application H) (C.map g) =
      GlobularSet.Map.comp (D.map g) (f.application G) := by
  apply GlobularSet.Map.ext
  intro n p
  rfl

/-- A map of collections as a natural transformation. -/
def transformation {C D : GlobularCollection.{u}} (f : Hom C D) :
    CategoryTheory.NatTrans C.functor D.functor where
  app := f.application
  naturality {_X _Y} g := f.application_natural g

theorem application_id (C : GlobularCollection.{u}) (G : GlobularSet.{u}) :
    (id C).application G = GlobularSet.Map.id (C.application G) := by
  apply GlobularSet.Map.ext
  intro n p
  rfl

theorem application_comp {C D E : GlobularCollection.{u}} (g : Hom D E) (f : Hom C D)
    (G : GlobularSet.{u}) :
    (comp g f).application G = GlobularSet.Map.comp (g.application G) (f.application G) := by
  apply GlobularSet.Map.ext
  intro n p
  rfl

theorem application_inputs {C D : GlobularCollection.{u}} (f : Hom C D) (G : GlobularSet.{u}) :
    GlobularSet.Map.comp (D.inputs G) (f.application G) = C.inputs G := by
  apply GlobularSet.Map.ext
  intro n p
  rfl

/-- A map of operation collections induces cartesian naturality squares:
the original operation and all original labels have a unique joint lift. -/
theorem application_cartesian {C D : GlobularCollection.{u}} (f : Hom C D)
    {G H : GlobularSet.{u}} (g : GlobularSet.Map G H) {n : Nat}
    (p : (D.application G).Cell n) (q : (C.application H).Cell n)
    (h : (D.map g).app p = (f.application H).app q) :
    ∃! r : (C.application G).Cell n, (f.application G).app r = p ∧ (C.map g).app r = q := by
  have ho : p.val.1 = f.operations.app q.val.1 :=
    _root_.congrArg (fun z : (D.application H).Cell n => z.val.1) h
  have hi : Pasting.map g p.val.2 = q.val.2 :=
    _root_.congrArg (fun z : (D.application H).Cell n => z.val.2) h
  let r : (C.application G).Cell n := ⟨⟨q.val.1, p.val.2⟩,
    (_root_.congrArg (fun k : GlobularSet.Map C.operations
      (Pasting.globular GlobularSet.terminal) =>
      k.app q.val.1) f.arity).symm.trans
        ((_root_.congrArg D.arity.app ho.symm).trans p.property)⟩
  refine ⟨r, ⟨Subtype.ext (Prod.ext ho.symm rfl), Subtype.ext (Prod.ext rfl hi)⟩, ?_⟩
  intro s hs
  exact Subtype.ext (Prod.ext
    (_root_.congrArg (fun z : (C.application H).Cell n => z.val.1) hs.2)
    (_root_.congrArg (fun z : (D.application G).Cell n => z.val.2) hs.1))

/-- Substitute arity-preserving maps into both the outer and inner
operation positions. Every labelled inner operation is retained. -/
noncomputable def substitute {C D E F : GlobularCollection.{u}} (f : Hom C E) (g : Hom D F) :
    Hom (C.substitute D) (E.substitute F) where
  operations := GlobularSet.Map.comp (f.application F.operations) (C.map g.operations)
  arity := by
    apply GlobularSet.Map.ext
    intro n p
    change (Pasting.flattenGlobular GlobularSet.terminal).app
      (Pasting.map F.arity (Pasting.map g.operations p.val.2)) =
      (Pasting.flattenGlobular GlobularSet.terminal).app (Pasting.map D.arity p.val.2)
    exact _root_.congrArg (Pasting.flattenGlobular GlobularSet.terminal).app
      ((Pasting.map_comp g.operations F.arity p.val.2).trans
        (_root_.congrArg (fun k => Pasting.map k p.val.2) g.arity))

theorem substitute_id (C D : GlobularCollection.{u}) :
    substitute (id C) (id D) = id (C.substitute D) := by
  apply ext
  apply GlobularSet.Map.ext
  intro n p
  exact Subtype.ext (Prod.ext rfl (Pasting.map_id D.operations p.val.2))

theorem substitute_comp {C D E F J K : GlobularCollection.{u}}
    (f : Hom C E) (g : Hom D F) (h : Hom E J) (k : Hom F K) :
    substitute (comp h f) (comp k g) = comp (substitute h k) (substitute f g) := by
  apply ext
  apply GlobularSet.Map.ext
  intro n p
  exact Subtype.ext (Prod.ext rfl (Pasting.map_comp g.operations k.operations p.val.2).symm)

/-- The comparison from nested applications is natural in both operation
collections as well as in input labels. -/
theorem substitute_comparison {C D E F : GlobularCollection.{u}} (f : Hom C E) (g : Hom D F)
    (G : GlobularSet.{u}) :
    GlobularSet.Map.comp ((substitute f g).application G) (C.substitutionComparison D G) =
      GlobularSet.Map.comp (E.substitutionComparison F G)
        (GlobularSet.Map.comp (f.application (F.application G)) (C.map (g.application G))) := by
  have hop : GlobularSet.Map.comp (F.operation G) (g.application G) =
      GlobularSet.Map.comp g.operations (D.operation G) := by
    apply GlobularSet.Map.ext
    intro n p
    rfl
  apply GlobularSet.Map.ext
  intro n p
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · apply Subtype.ext
    refine Prod.ext rfl ?_
    exact (Pasting.map_comp (D.operation G) g.operations p.val.2).trans
      ((_root_.congrArg (fun k => Pasting.map k p.val.2) hop.symm).trans
        (Pasting.map_comp (g.application G) (F.operation G) p.val.2).symm)
  · exact _root_.congrArg (Pasting.flattenGlobular G).app
      (((Pasting.map_comp (g.application G) (F.inputs G) p.val.2).trans
        (_root_.congrArg (fun k => Pasting.map k p.val.2) (g.application_inputs G))).symm)

/-- The left unit law for substitution, as a map. -/
noncomputable def leftUnit (C : GlobularCollection.{u}) : Hom (identity.substitute C) C where
  operations := identityApplicationOut C.operations
  arity := by
    apply GlobularSet.Map.ext
    intro n p
    have hp := _root_.congrArg (fun k : GlobularSet.Map (identity.application C.operations)
      (Pasting.globular C.operations) => k.app p) (identityApplicationOut_inputs C.operations)
    change C.arity.app ((identityApplicationOut C.operations).app p) =
      (Pasting.flattenGlobular GlobularSet.terminal).app (Pasting.map C.arity p.val.2)
    exact ((Pasting.flatten_singleton (C.arity.app
      ((identityApplicationOut C.operations).app p))).symm.trans
      (_root_.congrArg (Pasting.flattenGlobular GlobularSet.terminal).app
        ((Pasting.map_singleton C.arity ((identityApplicationOut C.operations).app p)).symm.trans
          (_root_.congrArg (Pasting.map C.arity) hp))))

/-- The inverse of `leftUnit`. -/
def leftUnitInv (C : GlobularCollection.{u}) : Hom C (identity.substitute C) where
  operations := identityApplicationIn C.operations
  arity := by
    apply GlobularSet.Map.ext
    intro n p
    exact (_root_.congrArg (Pasting.flattenGlobular GlobularSet.terminal).app
      (Pasting.map_singleton C.arity p)).trans (Pasting.flatten_singleton (C.arity.app p))

/-- The right unit law for substitution, as a map. -/
def rightUnit (C : GlobularCollection.{u}) : Hom (C.substitute identity) C where
  operations := C.operation GlobularSet.terminal
  arity := by
    apply GlobularSet.Map.ext
    intro n p
    exact p.property.trans ((shape_terminal p.val.2).trans
      (Pasting.flatten_map_singleton p.val.2).symm)

/-- The inverse of `rightUnit`. -/
def rightUnitInv (C : GlobularCollection.{u}) : Hom C (C.substitute identity) where
  operations := C.atTerminal
  arity := by
    apply GlobularSet.Map.ext
    intro n p
    exact Pasting.flatten_map_singleton (C.arity.app p)

/-- Left substitution units commute with every arity-preserving map. -/
theorem leftUnit_natural {C D : GlobularCollection.{u}} (f : Hom C D) :
    comp (leftUnit D) (substitute (id identity) f) = comp f (leftUnit C) := by
  apply ext
  exact identityApplicationOut_natural f.operations

/-- Right substitution units commute with every arity-preserving map. -/
theorem rightUnit_natural {C D : GlobularCollection.{u}} (f : Hom C D) :
    comp (rightUnit D) (substitute f (id identity)) = comp f (rightUnit C) := by
  apply ext
  apply GlobularSet.Map.ext
  intro n p
  rfl

/-- Terminal-labelled applications detect equality of collection maps.
This uses the actual terminal recovery map, not an injectivity premise. -/
theorem application_faithful {C D : GlobularCollection.{u}} {f g : Hom C D}
    (h : f.application GlobularSet.terminal = g.application GlobularSet.terminal) : f = g := by
  apply ext
  apply GlobularSet.Map.ext
  intro n p
  exact _root_.congrArg (fun k : GlobularSet.Map (C.application GlobularSet.terminal)
    (D.application GlobularSet.terminal) => (k.app (C.atTerminal.app p)).val.1) h

/-- Reassociate substitution from right nesting to left nesting. The
arity equation is the actual pasting multiplication associativity law. -/
noncomputable def associateInv (C D E : GlobularCollection.{u}) :
    Hom (C.substitute (D.substitute E)) ((C.substitute D).substitute E) where
  operations := C.substitutionComparison D E.operations
  arity := by
    apply GlobularSet.Map.ext
    intro n p
    change (Pasting.flattenGlobular GlobularSet.terminal).app
      (Pasting.map E.arity ((Pasting.flattenGlobular E.operations).app
        (Pasting.map (D.inputs E.operations) p.val.2))) =
      (Pasting.flattenGlobular GlobularSet.terminal).app
        (Pasting.map (D.substitute E).arity p.val.2)
    refine (_root_.congrArg (Pasting.flattenGlobular GlobularSet.terminal).app
      (Pasting.flatten_natural E.arity (Pasting.map (D.inputs E.operations) p.val.2))).trans ?_
    refine (Pasting.flatten_assoc GlobularSet.terminal
      (Pasting.map (Pasting.mapGlobular E.arity)
        (Pasting.map (D.inputs E.operations) p.val.2))).trans ?_
    apply _root_.congrArg (Pasting.flattenGlobular GlobularSet.terminal).app
    exact (Pasting.map_comp (Pasting.mapGlobular E.arity)
      (Pasting.flattenGlobular GlobularSet.terminal)
      (Pasting.map (D.inputs E.operations) p.val.2)).trans
        (Pasting.map_comp (D.inputs E.operations)
          (GlobularSet.Map.comp (Pasting.flattenGlobular GlobularSet.terminal)
            (Pasting.mapGlobular E.arity)) p.val.2)

/-- Reassociate substitution from left nesting to right nesting. -/
noncomputable def associate (C D E : GlobularCollection.{u}) :
    Hom ((C.substitute D).substitute E) (C.substitute (D.substitute E)) where
  operations := C.substitutionComparisonInverse D E.operations
  arity := by
    apply GlobularSet.Map.ext
    intro n p
    have h := _root_.congrArg (fun k : GlobularSet.Map (C.substitute (D.substitute E)).operations
      (Pasting.globular GlobularSet.terminal) =>
        k.app ((C.substitutionComparisonInverse D E.operations).app p)) (associateInv C D E).arity
    exact h.symm.trans (_root_.congrArg ((C.substitute D).substitute E).arity.app
      ((C.substitutionComparison_unique_lift D E.operations p).choose_spec.1))

/-- Reassociation is natural in all three operation collections. -/
theorem associateInv_natural {C D E F J K : GlobularCollection.{u}}
    (f : Hom C F) (g : Hom D J) (h : Hom E K) :
    comp (substitute (substitute f g) h) (associateInv C D E) =
      comp (associateInv F J K) (substitute f (substitute g h)) := by
  apply ext
  apply GlobularSet.Map.ext
  intro n p
  have hn := _root_.congrArg (fun k : GlobularSet.Map (C.application (D.application E.operations))
    ((C.substitute D).application K.operations) => k.app p)
      (C.substitutionComparison_natural D h.operations)
  have hm := _root_.congrArg (fun k : GlobularSet.Map (C.application (D.application K.operations))
    ((F.substitute J).application K.operations) =>
      k.app ((C.map (D.map h.operations)).app p)) (substitute_comparison f g K.operations)
  refine (_root_.congrArg ((substitute f g).application K.operations).app hn.symm).trans ?_
  refine hm.trans ?_
  apply _root_.congrArg (F.substitutionComparison J K.operations).app
  apply _root_.congrArg (f.application (J.application K.operations)).app
  apply Subtype.ext
  exact Prod.ext rfl (Pasting.map_comp (D.map h.operations) (g.application K.operations) p.val.2)

/-- Triangle coherence, written with the inverse associator so that the
equation directly exposes the implemented flattening of singleton inputs. -/
theorem triangle_inv (C D : GlobularCollection.{u}) :
    comp (substitute (rightUnit C) (id D)) (associateInv C identity D) =
      substitute (id C) (leftUnit D) := by
  apply ext
  apply GlobularSet.Map.ext
  intro n p
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change Pasting.map (GlobularSet.Map.id D.operations) ((Pasting.flattenGlobular D.operations).app
      (Pasting.map (identity.inputs D.operations) p.val.2)) =
    Pasting.map (identityApplicationOut D.operations) p.val.2
  refine (Pasting.map_id D.operations _).trans ?_
  exact (_root_.congrArg (fun k => (Pasting.flattenGlobular D.operations).app
    (Pasting.map k p.val.2))
    (identityApplicationOut_inputs D.operations).symm).trans
      ((_root_.congrArg (Pasting.flattenGlobular D.operations).app
        (Pasting.map_comp (identityApplicationOut D.operations)
          (Pasting.singletonGlobular D.operations) p.val.2).symm).trans
          (Pasting.flatten_map_singleton (Pasting.map (identityApplicationOut D.operations)
            p.val.2)))

/-- Pentagon coherence for substitution, oriented along inverse associators. -/
theorem pentagon_inv (A B C D : GlobularCollection.{u}) :
    comp (associateInv (A.substitute B) C D) (associateInv A B (C.substitute D)) =
      comp (substitute (associateInv A B C) (id D))
        (comp (associateInv A (B.substitute C) D) (substitute (id A) (associateInv B C D))) := by
  apply ext
  apply GlobularSet.Map.ext
  intro n p
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · apply Subtype.ext
    refine Prod.ext ?_ ?_
    · apply Subtype.ext
      refine Prod.ext rfl ?_
      change Pasting.map (B.operation (C.application D.operations)) p.val.2 =
        Pasting.map (B.operation C.operations)
          (Pasting.map ((B.substitute C).operation D.operations)
          (Pasting.map (B.substitutionComparison C D.operations) p.val.2))
      exact ((Pasting.map_comp ((B.substitute C).operation D.operations) (B.operation C.operations)
        (Pasting.map (B.substitutionComparison C D.operations) p.val.2)).trans
          (Pasting.map_comp (B.substitutionComparison C D.operations)
            (GlobularSet.Map.comp (B.operation C.operations)
              ((B.substitute C).operation D.operations)) p.val.2)).symm
    · change Pasting.map (C.operation D.operations)
        ((Pasting.flattenGlobular (C.application D.operations)).app
          (Pasting.map (B.inputs (C.application D.operations)) p.val.2)) =
        (Pasting.flattenGlobular C.operations).app
          (Pasting.map (B.inputs C.operations)
            (Pasting.map ((B.substitute C).operation D.operations)
            (Pasting.map (B.substitutionComparison C D.operations) p.val.2)))
      refine (Pasting.flatten_natural (C.operation D.operations)
        (Pasting.map (B.inputs (C.application D.operations)) p.val.2)).trans ?_
      apply _root_.congrArg (Pasting.flattenGlobular C.operations).app
      exact (Pasting.map_comp (B.inputs (C.application D.operations))
        (Pasting.mapGlobular (C.operation D.operations)) p.val.2).trans
          ((Pasting.map_comp ((B.substitute C).operation D.operations) (B.inputs C.operations)
            (Pasting.map (B.substitutionComparison C D.operations) p.val.2)).trans
              (Pasting.map_comp (B.substitutionComparison C D.operations)
                (GlobularSet.Map.comp (B.inputs C.operations)
                  ((B.substitute C).operation D.operations)) p.val.2)).symm
  · change (Pasting.flattenGlobular D.operations).app
        (Pasting.map (C.inputs D.operations)
          ((Pasting.flattenGlobular (C.application D.operations)).app
          (Pasting.map (B.inputs (C.application D.operations)) p.val.2))) =
      Pasting.map (GlobularSet.Map.id D.operations) ((Pasting.flattenGlobular D.operations).app
        (Pasting.map ((B.substitute C).inputs D.operations)
          (Pasting.map (B.substitutionComparison C D.operations) p.val.2)))
    refine Eq.trans ?_ (Pasting.map_id D.operations _).symm
    refine (_root_.congrArg (Pasting.flattenGlobular D.operations).app
      (Pasting.flatten_natural (C.inputs D.operations)
        (Pasting.map (B.inputs (C.application D.operations)) p.val.2))).trans ?_
    refine (Pasting.flatten_assoc D.operations
      (Pasting.map (Pasting.mapGlobular (C.inputs D.operations))
        (Pasting.map (B.inputs (C.application D.operations)) p.val.2))).trans ?_
    apply _root_.congrArg (Pasting.flattenGlobular D.operations).app
    exact ((Pasting.map_comp (Pasting.mapGlobular (C.inputs D.operations))
      (Pasting.flattenGlobular D.operations)
      (Pasting.map (B.inputs (C.application D.operations)) p.val.2)).trans
        (Pasting.map_comp (B.inputs (C.application D.operations))
          (GlobularSet.Map.comp (Pasting.flattenGlobular D.operations)
            (Pasting.mapGlobular (C.inputs D.operations))) p.val.2)).trans
            (Pasting.map_comp (B.substitutionComparison C D.operations)
              ((B.substitute C).inputs D.operations) p.val.2).symm

end Hom

/-- Globular collections and their maps form a category. -/
instance : CategoryTheory.Category.{u} GlobularCollection.{u} where
  Hom := Hom
  id := Hom.id
  comp f g := Hom.comp g f
  id_comp _f := Hom.ext rfl
  comp_id _f := Hom.ext rfl
  assoc _f _g _h := Hom.ext rfl

/-- Substituting a collection into the identity collection is isomorphic
to the original collection, with exact preservation of arities. -/
noncomputable def leftUnitIso (C : GlobularCollection.{u}) :
    CategoryTheory.Iso (identity.substitute C) C where
  hom := Hom.leftUnit C
  inv := Hom.leftUnitInv C
  hom_inv_id := Hom.ext (identityApplicationIso C.operations).hom_inv_id
  inv_hom_id := Hom.ext (identityApplicationIso C.operations).inv_hom_id

/-- Substituting the identity collection into a collection does nothing, up to isomorphism. -/
def rightUnitIso (C : GlobularCollection.{u}) :
    CategoryTheory.Iso (C.substitute identity) C where
  hom := Hom.rightUnit C
  inv := Hom.rightUnitInv C
  hom_inv_id := Hom.ext C.applicationTerminalIso.hom_inv_id
  inv_hom_id := Hom.ext C.applicationTerminalIso.inv_hom_id

/-- Substitution of collections is associative, up to isomorphism. -/
noncomputable def associatorIso (C D E : GlobularCollection.{u}) :
    CategoryTheory.Iso ((C.substitute D).substitute E) (C.substitute (D.substitute E)) where
  hom := Hom.associate C D E
  inv := Hom.associateInv C D E
  hom_inv_id := Hom.ext (C.substitutionComparisonIso D E.operations).inv_hom_id
  inv_hom_id := Hom.ext (C.substitutionComparisonIso D E.operations).hom_inv_id

open CategoryTheory

/-- Substitution preserves isomorphisms. -/
noncomputable def substituteIso {A B C D : GlobularCollection.{u}} (f : A ≅ B) (g : C ≅ D) :
    A.substitute C ≅ B.substitute D where
  hom := Hom.substitute f.hom g.hom
  inv := Hom.substitute f.inv g.inv
  hom_inv_id := by
    change Hom.comp (Hom.substitute f.inv g.inv) (Hom.substitute f.hom g.hom) = Hom.id _
    exact (Hom.substitute_comp f.hom g.hom f.inv g.inv).symm.trans
      ((_root_.congrArg₂ Hom.substitute f.hom_inv_id g.hom_inv_id).trans (Hom.substitute_id A C))
  inv_hom_id := by
    change Hom.comp (Hom.substitute f.hom g.hom) (Hom.substitute f.inv g.inv) = Hom.id _
    exact (Hom.substitute_comp f.inv g.inv f.hom g.hom).symm.trans
      ((_root_.congrArg₂ Hom.substitute f.inv_hom_id g.inv_hom_id).trans (Hom.substitute_id B D))

theorem associate_natural {A B C D E F : GlobularCollection.{u}}
    (f : Hom A D) (g : Hom B E) (h : Hom C F) :
    Hom.substitute (Hom.substitute f g) h ≫ (associatorIso D E F).hom =
      (associatorIso A B C).hom ≫ Hom.substitute f (Hom.substitute g h) := by
  apply (Iso.inv_comp_eq (associatorIso A B C)).mp
  have hn := _root_.congrArg (fun k => k ≫ (associatorIso D E F).hom)
    (Hom.associateInv_natural f g h)
  change ((associatorIso A B C).inv ≫ Hom.substitute (Hom.substitute f g) h) ≫
      (associatorIso D E F).hom =
    (Hom.substitute f (Hom.substitute g h) ≫ (associatorIso D E F).inv) ≫
      (associatorIso D E F).hom at hn
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hn

theorem triangle (A B : GlobularCollection.{u}) :
    (associatorIso A identity B).hom ≫ Hom.substitute (Hom.id A) (Hom.leftUnit B) =
      Hom.substitute (Hom.rightUnit A) (Hom.id B) := by
  exact ((Iso.inv_comp_eq (associatorIso A identity B)).mp (Hom.triangle_inv A B)).symm

theorem pentagon (A B C D : GlobularCollection.{u}) :
    Hom.substitute (associatorIso A B C).hom (Hom.id D) ≫
      (associatorIso A (B.substitute C) D).hom ≫
        Hom.substitute (Hom.id A) (associatorIso B C D).hom =
      (associatorIso (A.substitute B) C D).hom ≫ (associatorIso A B (C.substitute D)).hom := by
  exact (Iso.inv_eq_inv
    ((substituteIso (associatorIso A B C) (Iso.refl D)).trans
      ((associatorIso A (B.substitute C) D).trans (substituteIso (Iso.refl A)
        (associatorIso B C D))))
    ((associatorIso (A.substitute B) C D).trans (associatorIso A B (C.substitute D)))).mp
      (Hom.pentagon_inv A B C D).symm

noncomputable instance monoidalStructure : MonoidalCategoryStruct GlobularCollection.{u} where
  tensorObj := substitute
  tensorHom := Hom.substitute
  whiskerLeft A {_B _C} f := Hom.substitute (Hom.id A) f
  whiskerRight {_B _C} f A := Hom.substitute f (Hom.id A)
  tensorUnit := identity
  associator := associatorIso
  leftUnitor := leftUnitIso
  rightUnitor := rightUnitIso

noncomputable instance monoidalCategory : MonoidalCategory GlobularCollection.{u} :=
    MonoidalCategory.ofTensorHom
  (id_tensorHom_id := Hom.substitute_id)
  (id_tensorHom := fun _X {_Y _Z} _f => rfl)
  (tensorHom_id := fun {_X _Y} _f _Z => rfl)
  (tensorHom_comp_tensorHom := fun {_X₁ _Y₁ _Z₁ _X₂ _Y₂ _Z₂} f g h k =>
    (Hom.substitute_comp f g h k).symm)
  (associator_naturality := associate_natural)
  (leftUnitor_naturality := Hom.leftUnit_natural)
  (rightUnitor_naturality := Hom.rightUnit_natural)
  (pentagon := pentagon)
  (triangle := triangle)

/-- A monoid in the verified substitution category supplies labelled
unit operations. No action on a particular globular carrier is assumed. -/
noncomputable def operadUnit (C : GlobularCollection.{u}) [MonObj C] (G : GlobularSet.{u}) :
    GlobularSet.Map G (C.application G) :=
  GlobularSet.Map.comp ((MonObj.one (X := C)).application G) (identityApplicationIn G)

/-- The multiplication of the monad of an operad: flatten, then multiply the operations. -/
noncomputable def operadMul (C : GlobularCollection.{u}) [MonObj C] (G : GlobularSet.{u}) :
    GlobularSet.Map (C.application (C.application G)) (C.application G) :=
  GlobularSet.Map.comp ((MonObj.mul (X := C)).application G) (C.substitutionComparison C G)

theorem operadUnit_natural (C : GlobularCollection.{u}) [MonObj C] {G H : GlobularSet.{u}}
    (f : GlobularSet.Map G H) :
    GlobularSet.Map.comp (C.operadUnit H) f = GlobularSet.Map.comp (C.map f) (C.operadUnit G) := by
  apply GlobularSet.Map.ext
  intro n p
  exact Subtype.ext (Prod.ext rfl (Pasting.map_singleton f p).symm)

theorem operadMul_natural (C : GlobularCollection.{u}) [MonObj C] {G H : GlobularSet.{u}}
    (f : GlobularSet.Map G H) :
    GlobularSet.Map.comp (C.operadMul H) (C.map (C.map f)) =
      GlobularSet.Map.comp (C.map f) (C.operadMul G) := by
  apply GlobularSet.Map.ext
  intro n p
  have hc := _root_.congrArg (fun k : GlobularSet.Map (C.application (C.application G))
    ((C.substitute C).application H) => k.app p) (C.substitutionComparison_natural C f)
  have hm := _root_.congrArg (fun k : GlobularSet.Map ((C.substitute C).application G)
    (C.application H) => k.app ((C.substitutionComparison C G).app p))
      ((MonObj.mul (X := C)).application_natural f)
  exact (_root_.congrArg ((MonObj.mul (X := C)).application H).app hc).trans hm

/-- The unit of the monad of an operad, as a natural transformation. -/
noncomputable def operadUnitTransformation (C : GlobularCollection.{u}) [MonObj C] :
    NatTrans (Functor.id GlobularSet.{u}) C.functor where
  app := C.operadUnit
  naturality {_X _Y} f := C.operadUnit_natural f

/-- The multiplication of the monad of an operad, as a natural transformation. -/
noncomputable def operadMulTransformation (C : GlobularCollection.{u}) [MonObj C] :
    NatTrans (Functor.comp C.functor C.functor) C.functor where
  app := C.operadMul
  naturality {_X _Y} f := C.operadMul_natural f

theorem operadUnit_arity (C : GlobularCollection.{u}) [MonObj C] (G : GlobularSet.{u}) :
    GlobularSet.Map.comp (C.inputs G) (C.operadUnit G) = Pasting.singletonGlobular G := by
  apply GlobularSet.Map.ext
  intro n p
  rfl

theorem operadMul_arity (C : GlobularCollection.{u}) [MonObj C] (G : GlobularSet.{u}) :
    GlobularSet.Map.comp (C.inputs G) (C.operadMul G) =
      GlobularSet.Map.comp (Pasting.flattenGlobular G)
        (GlobularSet.Map.comp (Pasting.mapGlobular (C.inputs G)) (C.inputs (C.application G))) := by
  apply GlobularSet.Map.ext
  intro n p
  rfl

/-- The outer labelled unit law follows from the monoid's actual left
unit equation and the singleton law for complete input diagrams. -/
theorem operad_left_unit (C : GlobularCollection.{u}) [MonObj C] (G : GlobularSet.{u}) :
    GlobularSet.Map.comp (C.operadMul G) (C.operadUnit (C.application G)) =
      GlobularSet.Map.id (C.application G) := by
  apply GlobularSet.Map.ext
  intro n p
  have h := _root_.congrArg (fun k : Hom (identity.substitute C) C =>
    k.operations.app ((identityApplicationIn C.operations).app p.val.1)) (MonObj.one_mul C)
  have hp := _root_.congrArg (fun k : GlobularSet.Map C.operations C.operations => k.app p.val.1)
    (identityApplicationIso C.operations).inv_hom_id
  have hc : (C.substitutionOperation C G).app ((C.operadUnit (C.application G)).app p) =
      (Hom.substitute (MonObj.one (X := C)) (Hom.id C)).operations.app
        ((identityApplicationIn C.operations).app p.val.1) := by
    apply Subtype.ext
    exact Prod.ext rfl ((Pasting.map_singleton (C.operation G) p).trans
      (Pasting.map_id C.operations (Pasting.singleton p.val.1)).symm)
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · exact (_root_.congrArg (MonObj.mul (X := C)).operations.app hc).trans (h.trans hp)
  · exact (_root_.congrArg (Pasting.flattenGlobular G).app
      (Pasting.map_singleton (C.inputs G) p)).trans
      (Pasting.flatten_singleton p.val.2)

/-- Replacing every input by its labelled unit is neutral. This is the
monoid's right unit law, with every original input label recovered. -/
theorem operad_right_unit (C : GlobularCollection.{u}) [MonObj C] (G : GlobularSet.{u}) :
    GlobularSet.Map.comp (C.operadMul G) (C.map (C.operadUnit G)) =
      GlobularSet.Map.id (C.application G) := by
  apply GlobularSet.Map.ext
  intro n p
  have h := _root_.congrArg (fun k : Hom (C.substitute identity) C =>
    k.operations.app ((C.map (GlobularSet.terminalMap G)).app p)) (MonObj.mul_one C)
  have ho : GlobularSet.Map.comp (C.operation G) (C.operadUnit G) =
      GlobularSet.Map.comp (MonObj.one (X := C)).operations (GlobularSet.terminalMap G) := by
    apply GlobularSet.Map.ext
    intro n p
    rfl
  have hc : (C.substitutionOperation C G).app ((C.map (C.operadUnit G)).app p) =
      (Hom.substitute (Hom.id C) (MonObj.one (X := C))).operations.app
        ((C.map (GlobularSet.terminalMap G)).app p) := by
    apply Subtype.ext
    exact Prod.ext rfl ((Pasting.map_comp (C.operadUnit G) (C.operation G) p.val.2).trans
      ((_root_.congrArg (fun k => Pasting.map k p.val.2) ho).trans
        (Pasting.map_comp (GlobularSet.terminalMap G)
          (MonObj.one (X := C)).operations p.val.2).symm))
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · exact (_root_.congrArg (MonObj.mul (X := C)).operations.app hc).trans h
  · exact (_root_.congrArg (Pasting.flattenGlobular G).app
      ((Pasting.map_comp (C.operadUnit G) (C.inputs G) p.val.2).trans
        (_root_.congrArg (fun k => Pasting.map k p.val.2) (C.operadUnit_arity G)))).trans
          (Pasting.flatten_map_singleton p.val.2)

theorem operad_assoc_operations (C : GlobularCollection.{u}) [MonObj C] :
    Hom.comp (MonObj.mul (X := C))
      (Hom.comp (Hom.substitute (MonObj.mul (X := C)) (Hom.id C)) (Hom.associateInv C C C)) =
    Hom.comp (MonObj.mul (X := C)) (Hom.substitute (Hom.id C) (MonObj.mul (X := C))) := by
  have h := _root_.congrArg (fun k => (associatorIso C C C).inv ≫ k) (MonObj.mul_assoc C)
  change (associatorIso C C C).inv ≫
      (Hom.substitute (MonObj.mul (X := C)) (Hom.id C) ≫ MonObj.mul (X := C)) =
    (associatorIso C C C).inv ≫ ((associatorIso C C C).hom ≫
      Hom.substitute (Hom.id C) (MonObj.mul (X := C)) ≫ MonObj.mul (X := C)) at h
  change ((associatorIso C C C).inv ≫ Hom.substitute (MonObj.mul (X := C)) (Hom.id C)) ≫
    MonObj.mul (X := C) = Hom.substitute (Hom.id C) (MonObj.mul (X := C)) ≫ MonObj.mul (X := C)
  simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using h

/-- Associativity on complete labelled applications. The monoid equation
controls operations; globular flattening associativity controls the labels. -/
theorem operad_assoc (C : GlobularCollection.{u}) [MonObj C] (G : GlobularSet.{u}) :
    GlobularSet.Map.comp (C.operadMul G) (C.map (C.operadMul G)) =
      GlobularSet.Map.comp (C.operadMul G) (C.operadMul (C.application G)) := by
  apply GlobularSet.Map.ext
  intro n p
  let r := (C.map (C.map (C.operation G))).app p
  have ha := _root_.congrArg (fun k : Hom (C.substitute (C.substitute C)) C => k.operations.app r)
    (C.operad_assoc_operations)
  have ho : GlobularSet.Map.comp (C.operation G) (C.operadMul G) =
      GlobularSet.Map.comp (MonObj.mul (X := C)).operations (C.map (C.operation G)) := by
    apply GlobularSet.Map.ext
    intro n p
    rfl
  have hr : (C.substitutionOperation C G).app ((C.map (C.operadMul G)).app p) =
      (Hom.substitute (Hom.id C) (MonObj.mul (X := C))).operations.app r := by
    apply Subtype.ext
    exact Prod.ext rfl ((Pasting.map_comp (C.operadMul G) (C.operation G) p.val.2).trans
      ((_root_.congrArg (fun k => Pasting.map k p.val.2) ho).trans
        (Pasting.map_comp (C.map (C.operation G)) (MonObj.mul (X := C)).operations p.val.2).symm))
  have hl : (C.substitutionOperation C G).app ((C.operadMul (C.application G)).app p) =
      (Hom.substitute (MonObj.mul (X := C)) (Hom.id C)).operations.app
        ((Hom.associateInv C C C).operations.app r) := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · apply _root_.congrArg (MonObj.mul (X := C)).operations.app
      apply Subtype.ext
      refine Prod.ext rfl ?_
      exact (Pasting.map_comp (C.map (C.operation G)) (C.operation C.operations) p.val.2).symm
    · change Pasting.map (C.operation G) ((Pasting.flattenGlobular (C.application G)).app
          (Pasting.map (C.inputs (C.application G)) p.val.2)) =
        Pasting.map (GlobularSet.Map.id C.operations) ((Pasting.flattenGlobular C.operations).app
          (Pasting.map (C.inputs C.operations) (Pasting.map (C.map (C.operation G)) p.val.2)))
      refine (Pasting.flatten_natural (C.operation G)
        (Pasting.map (C.inputs (C.application G)) p.val.2)).trans ?_
      refine Eq.trans ?_ (Pasting.map_id C.operations _).symm
      apply _root_.congrArg (Pasting.flattenGlobular C.operations).app
      exact (Pasting.map_comp (C.inputs (C.application G))
        (Pasting.mapGlobular (C.operation G)) p.val.2).trans
        (Pasting.map_comp (C.map (C.operation G)) (C.inputs C.operations) p.val.2).symm
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · exact (_root_.congrArg (MonObj.mul (X := C)).operations.app hr).trans
      (ha.symm.trans (_root_.congrArg (MonObj.mul (X := C)).operations.app hl).symm)
  · symm
    change (Pasting.flattenGlobular G).app (Pasting.map (C.inputs G)
        ((Pasting.flattenGlobular (C.application G)).app
          (Pasting.map (C.inputs (C.application G)) p.val.2))) =
      (Pasting.flattenGlobular G).app (Pasting.map (C.inputs G)
        (Pasting.map (C.operadMul G) p.val.2))
    refine (_root_.congrArg (Pasting.flattenGlobular G).app
      (Pasting.flatten_natural (C.inputs G)
        (Pasting.map (C.inputs (C.application G)) p.val.2))).trans ?_
    refine (Pasting.flatten_assoc G (Pasting.map (Pasting.mapGlobular (C.inputs G))
      (Pasting.map (C.inputs (C.application G)) p.val.2))).trans ?_
    apply _root_.congrArg (Pasting.flattenGlobular G).app
    exact ((Pasting.map_comp (Pasting.mapGlobular (C.inputs G)) (Pasting.flattenGlobular G)
      (Pasting.map (C.inputs (C.application G)) p.val.2)).trans
        (Pasting.map_comp (C.inputs (C.application G))
          (GlobularSet.Map.comp (Pasting.flattenGlobular G) (Pasting.mapGlobular (C.inputs G)))
            p.val.2)).trans
            ((_root_.congrArg (fun k => Pasting.map k p.val.2) (C.operadMul_arity G).symm).trans
              (Pasting.map_comp (C.operadMul G) (C.inputs G) p.val.2).symm)

/-- A collection monoid induces an actual lawful monad on globular sets.
All laws are proved for the implemented labelled-operation maps. -/
noncomputable def operadMonad (C : GlobularCollection.{u}) [MonObj C] : Monad GlobularSet.{u} where
  toFunctor := C.functor
  η := C.operadUnitTransformation
  μ := C.operadMulTransformation
  assoc := C.operad_assoc
  left_unit := C.operad_left_unit
  right_unit := C.operad_right_unit

/-- Arity is a monad morphism to the concrete labelled-pasting monad.
No quotient of operation or input data is introduced by this bridge. -/
noncomputable def operadArityMonadHom (C : GlobularCollection.{u}) [MonObj C] :
    MonadHom C.operadMonad Pasting.pastingMonad where
  toNatTrans := C.arityTransformation
  app_η := C.operadUnit_arity
  app_μ G := by
    apply GlobularSet.Map.ext
    intro n p
    rfl

/-- Unit naturality uniquely lifts the original globular cell, not just
its singleton input shape. -/
theorem operadUnit_cartesian (C : GlobularCollection.{u}) [MonObj C]
    {G H : GlobularSet.{u}} (f : GlobularSet.Map G H) {n : Nat}
    (p : (C.application G).Cell n) (q : H.Cell n)
    (h : (C.map f).app p = (C.operadUnit H).app q) :
    ∃! r : G.Cell n, (C.operadUnit G).app r = p ∧ f.app r = q := by
  have ho := _root_.congrArg (fun z : (C.application H).Cell n => z.val.1) h
  have hi := _root_.congrArg (fun z : (C.application H).Cell n => z.val.2) h
  obtain ⟨r, ⟨hr, hf⟩, hu⟩ := Pasting.singleton_cartesian f p.val.2 q hi
  refine ⟨r, ⟨Subtype.ext (Prod.ext ho.symm hr), hf⟩, ?_⟩
  intro s hs
  exact hu s ⟨_root_.congrArg (fun z : (C.application G).Cell n => z.val.2) hs.1, hs.2⟩

/-- Multiplication naturality uniquely recovers all nested operations and
labels using the cartesian collection map and substitution isomorphism. -/
theorem operadMul_cartesian (C : GlobularCollection.{u}) [MonObj C]
    {G H : GlobularSet.{u}} (f : GlobularSet.Map G H) {n : Nat}
    (p : (C.application G).Cell n) (q : (C.application (C.application H)).Cell n)
    (h : (C.map f).app p = (C.operadMul H).app q) :
    ∃! r : (C.application (C.application G)).Cell n,
      (C.operadMul G).app r = p ∧ (C.map (C.map f)).app r = q := by
  obtain ⟨s, ⟨hs, hf⟩, hu⟩ := (MonObj.mul (X := C)).application_cartesian f p
    ((C.substitutionComparison C H).app q) h
  obtain ⟨r, hr, hur⟩ := C.substitutionComparison_unique_lift C G s
  have hn (t : (C.application (C.application G)).Cell n) :=
    _root_.congrArg (fun k : GlobularSet.Map (C.application (C.application G))
      ((C.substitute C).application H) => k.app t) (C.substitutionComparison_natural C f)
  have hfr : (C.map (C.map f)).app r = q := by
    have he := (hn r).trans ((_root_.congrArg ((C.substitute C).map f).app hr).trans hf)
    obtain ⟨w, hw, huw⟩ :=
      C.substitutionComparison_unique_lift C H ((C.substitutionComparison C H).app q)
    exact (huw _ he).trans (huw q rfl).symm
  refine ⟨r, ⟨(_root_.congrArg ((MonObj.mul (X := C)).application G).app hr).trans hs, hfr⟩, ?_⟩
  intro t ht
  apply hur t
  apply hu ((C.substitutionComparison C G).app t)
  exact ⟨ht.1, (hn t).symm.trans (_root_.congrArg (C.substitutionComparison C H).app ht.2)⟩

theorem operadUnit_globular_pullback (C : GlobularCollection.{u}) [MonObj C]
    {G H X : GlobularSet.{u}} (f : GlobularSet.Map G H)
    (p : GlobularSet.Map X (C.application G)) (q : GlobularSet.Map X H)
    (h : GlobularSet.Map.comp (C.map f) p = GlobularSet.Map.comp (C.operadUnit H) q) :
    ∃! r : GlobularSet.Map X G,
      GlobularSet.Map.comp (C.operadUnit G) r = p ∧ GlobularSet.Map.comp f r = q :=
  GlobularSet.square_globular_pullback (C.operadUnit G) f (C.map f) (C.operadUnit H)
    (C.operadUnit_cartesian f) p q h

theorem operadMul_globular_pullback (C : GlobularCollection.{u}) [MonObj C]
    {G H X : GlobularSet.{u}} (f : GlobularSet.Map G H)
    (p : GlobularSet.Map X (C.application G))
    (q : GlobularSet.Map X (C.application (C.application H)))
    (h : GlobularSet.Map.comp (C.map f) p = GlobularSet.Map.comp (C.operadMul H) q) :
    ∃! r : GlobularSet.Map X (C.application (C.application G)),
      GlobularSet.Map.comp (C.operadMul G) r = p ∧
      GlobularSet.Map.comp (C.map (C.map f)) r = q :=
  GlobularSet.square_globular_pullback (C.operadMul G) (C.map (C.map f)) (C.map f) (C.operadMul H)
    (C.operadMul_cartesian f) p q h

end GlobularCollection

/-- Interpretation of composable path-labelled chains keeps the endpoints
and composes the actual computational traces. -/
noncomputable def evalPathChain {A : Type u} {a b : A} :
    Chain (fun a b : A => Path a b) a b → Path a b
  | .nil a => Path.refl a
  | .cons p ps => Path.trans p (evalPathChain ps)

theorem evalPathChain_append {A : Type u} {a b c : A}
    (p : Chain (fun a b : A => Path a b) a b)
    (q : Chain (fun a b : A => Path a b) b c) :
    evalPathChain (p.append q) = Path.trans (evalPathChain p) (evalPathChain q) := by
  induction p with
  | nil => exact (Path.trans_refl_left _).symm
  | cons e p ih =>
    exact (_root_.congrArg (Path.trans e) (ih q)).trans
      (Path.trans_assoc e (evalPathChain p) (evalPathChain q)).symm

/-- Substitution of actual computational-path chains agrees with composing
the substituted traces, including their stored rewrite-step lists. -/
theorem evalPathChain_bind {A : Type u}
    (f : {a b : A} → Path a b → Chain (fun a b : A => Path a b) a b)
    {a b : A} (p : Chain (fun a b : A => Path a b) a b) :
    evalPathChain (p.bind f) = evalPathChain (p.map (fun e => evalPathChain (f e))) := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    exact (evalPathChain_append (f e) (p.bind f)).trans
      (_root_.congrArg (Path.trans (evalPathChain (f e))) ih)

/-- The associativity step for paths, as a rewrite equivalence. -/
noncomputable def pathChainAssoc {A : Type u} {a b c d : A}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    RwEq (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r)) :=
  RwEq.step (Step.trans_assoc p q r)

end ComputationalPaths.Path.OmegaFoundations
