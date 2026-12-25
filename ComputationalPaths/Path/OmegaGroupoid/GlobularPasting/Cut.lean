/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.OmegaGroupoid.GlobularPasting.Diagram

/-!
# Composition along a cut

A `Cut n` says in which dimension two diagrams meet. This file defines boundaries and compositions
for each cut and proves that they fit together.
-/

namespace ComputationalPaths.Path.OmegaFoundations

universe u v w u₁

namespace Pasting

/-- The same composition axis one cell dimension higher. -/
inductive Cut.Raise : {n : Nat} → Cut n → Cut (n + 1) → Prop where
  | bottom {n : Nat} : Raise (bottom : Cut (n + 1)) (bottom : Cut (n + 2))
  | lift {n : Nat} {c : Cut n} {d : Cut (n + 1)} : Raise c d → Raise (.lift c) (.lift d)

theorem Cut.Raise.height_eq {n : Nat} {c : Cut n} {d : Cut (n + 1)} (h : Raise c d) :
    c.height = d.height := by
  induction h with
  | bottom => rfl
  | lift _ ih => exact _root_.congrArg Nat.succ ih

namespace CutBoundary

/-- A globular chain of globular labels. The shifted pasting carrier is
exactly this construction applied to the pasting carriers of hom sets. -/
def chainGlobular {O : Type u} (E : O → O → GlobularSet.{u}) : GlobularSet.{u} where
  Cell n := Σ a b : O, Chain (fun x y => (E x y).Cell n) a b
  source p := ⟨p.1, p.2.1, p.2.2.map (fun {x y} e => (E x y).source e)⟩
  target p := ⟨p.1, p.2.1, p.2.2.map (fun {x y} e => (E x y).target e)⟩
  source_source p := by
    rcases p with ⟨a, b, p⟩
    apply _root_.congrArg (fun q => (⟨a, b, q⟩ : Σ a b : O, Chain (fun x y => (E x y).Cell _) a b))
    exact (Chain.map_map _ _ p).trans
      ((Chain.map_congr _ _ (fun {x y} e => (E x y).source_source e) p).trans
        (Chain.map_map _ _ p).symm)
  target_source p := by
    rcases p with ⟨a, b, p⟩
    apply _root_.congrArg (fun q => (⟨a, b, q⟩ : Σ a b : O, Chain (fun x y => (E x y).Cell _) a b))
    exact (Chain.map_map _ _ p).trans
      ((Chain.map_congr _ _ (fun {x y} e => (E x y).target_source e) p).trans
        (Chain.map_map _ _ p).symm)

theorem sourceZero_chain {O : Type u} (E : O → O → GlobularSet.{u})
    {n : Nat} {a b : O} (p : Chain (fun x y => (E x y).Cell n) a b) :
    (chainGlobular E).sourceZero (⟨a, b, p⟩ : (chainGlobular E).Cell n) =
      ⟨a, b, p.map (fun {x y} e => (E x y).sourceZero e)⟩ := by
  induction n with
  | zero =>
      exact _root_.congrArg (fun q => (⟨a, b, q⟩ : (chainGlobular E).Cell 0)) (Chain.map_id p).symm
  | succ n ih =>
    exact (ih (p.map (fun {x y} e => (E x y).source e))).trans
      (_root_.congrArg (fun q => (⟨a, b, q⟩ : (chainGlobular E).Cell 0)) (Chain.map_map _ _ p))

theorem targetZero_chain {O : Type u} (E : O → O → GlobularSet.{u})
    {n : Nat} {a b : O} (p : Chain (fun x y => (E x y).Cell n) a b) :
    (chainGlobular E).targetZero (⟨a, b, p⟩ : (chainGlobular E).Cell n) =
      ⟨a, b, p.map (fun {x y} e => (E x y).targetZero e)⟩ := by
  induction n with
  | zero =>
      exact _root_.congrArg (fun q => (⟨a, b, q⟩ : (chainGlobular E).Cell 0)) (Chain.map_id p).symm
  | succ n ih =>
    exact (ih (p.map (fun {x y} e => (E x y).target e))).trans
      (_root_.congrArg (fun q => (⟨a, b, q⟩ : (chainGlobular E).Cell 0)) (Chain.map_map _ _ p))

/-- Canonical cut boundaries on any globular set. Lifting a cut forgets one
object level; it does not replace the cells by formal pasting syntax. -/
def source : {n : Nat} → (c : Cut n) → (G : GlobularSet.{u}) → G.Cell n → G.Cell c.height
  | _, .bottom, G, p => G.sourceZero p
  | _, .lift c, G, p => source c G.shift p

/-- The target of a cell at the dimension of a cut. -/
def target : {n : Nat} → (c : Cut n) → (G : GlobularSet.{u}) → G.Cell n → G.Cell c.height
  | _, .bottom, G, p => G.targetZero p
  | _, .lift c, G, p => target c G.shift p

theorem source_chain {O : Type u} {n : Nat} (c : Cut n)
    (E : O → O → GlobularSet.{u}) {a b : O} (p : Chain (fun x y => (E x y).Cell n) a b) :
    source c (chainGlobular E) ⟨a, b, p⟩ =
      ⟨a, b, p.map (fun {x y} e => source c (E x y) e)⟩ := by
  induction c generalizing E with
  | bottom => exact sourceZero_chain E p
  | lift c ih => exact ih (fun x y => (E x y).shift) p

theorem target_chain {O : Type u} {n : Nat} (c : Cut n)
    (E : O → O → GlobularSet.{u}) {a b : O} (p : Chain (fun x y => (E x y).Cell n) a b) :
    target c (chainGlobular E) ⟨a, b, p⟩ =
      ⟨a, b, p.map (fun {x y} e => target c (E x y) e)⟩ := by
  induction c generalizing E with
  | bottom => exact targetZero_chain E p
  | lift c ih => exact ih (fun x y => (E x y).shift) p

theorem source_map {n : Nat} (c : Cut n) {G H : GlobularSet.{u}}
    (f : GlobularSet.Map G H) (p : G.Cell n) : source c H (f.app p) = f.app (source c G p) := by
  induction c generalizing G H with
  | bottom => exact f.sourceZero p
  | lift c ih => exact ih f.shift p

theorem target_map {n : Nat} (c : Cut n) {G H : GlobularSet.{u}}
    (f : GlobularSet.Map G H) (p : G.Cell n) : target c H (f.app p) = f.app (target c G p) := by
  induction c generalizing G H with
  | bottom => exact f.targetZero p
  | lift c ih => exact ih f.shift p

theorem source_constant {n : Nat} (c : Cut n) {X : Type u} (p : X) :
    source c (GlobularSet.constant X) p = p := by
  induction c with
  | @bottom n =>
    change (GlobularSet.constant X).sourceZero (n := n + 1) p = p
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  | lift c ih => exact ih

theorem target_constant {n : Nat} (c : Cut n) {X : Type u} (p : X) :
    target c (GlobularSet.constant X) p = p := by
  induction c with
  | @bottom n =>
    change (GlobularSet.constant X).targetZero (n := n + 1) p = p
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  | lift c ih => exact ih

theorem sourceZero_source_lift {n : Nat} (c : Cut n) (G : GlobularSet.{u}) (p : G.Cell (n + 1)) :
    G.sourceZero (source (.lift c) G p) = G.sourceZero p :=
  (source_map c G.sourceZeroMap p).symm.trans (source_constant c _)

theorem targetZero_source_lift {n : Nat} (c : Cut n) (G : GlobularSet.{u}) (p : G.Cell (n + 1)) :
    G.targetZero (source (.lift c) G p) = G.targetZero p :=
  (source_map c G.targetZeroMap p).symm.trans (source_constant c _)

theorem sourceZero_target_lift {n : Nat} (c : Cut n) (G : GlobularSet.{u}) (p : G.Cell (n + 1)) :
    G.sourceZero (target (.lift c) G p) = G.sourceZero p :=
  (target_map c G.sourceZeroMap p).symm.trans (target_constant c _)

theorem targetZero_target_lift {n : Nat} (c : Cut n) (G : GlobularSet.{u}) (p : G.Cell (n + 1)) :
    G.targetZero (target (.lift c) G p) = G.targetZero p :=
  (target_map c G.targetZeroMap p).symm.trans (target_constant c _)

/-- Restricting a canonical boundary to a hom set retains its actual
underlying cell, with the cut shifted by one in the original tower. -/
theorem source_hom {n : Nat} (c : Cut n) (G : GlobularSet.{u}) {a b : G.Cell 0}
    (p : (G.hom a b).Cell n) : source (.lift c) G p.val = (source c (G.hom a b) p).val :=
  source_map c (G.homInclusion a b) p

theorem target_hom {n : Nat} (c : Cut n) (G : GlobularSet.{u}) {a b : G.Cell 0}
    (p : (G.hom a b).Cell n) : target (.lift c) G p.val = (target c (G.hom a b) p).val :=
  target_map c (G.homInclusion a b) p

end CutBoundary

/-- Operations at every canonical cut, with their actual cut-boundary laws.
This is boundary data only, not a declaration of strict category laws. -/
structure CutOperations (G : GlobularSet.{u}) where
  compose : {n : Nat} → (c : Cut n) → (p q : G.Cell n) →
    CutBoundary.target c G p = CutBoundary.source c G q → G.Cell n
  source_compose : ∀ {n} (c : Cut n) (p q : G.Cell n) h,
    CutBoundary.source c G (compose c p q h) = CutBoundary.source c G p
  target_compose : ∀ {n} (c : Cut n) (p q : G.Cell n) h,
    CutBoundary.target c G (compose c p q h) = CutBoundary.target c G q
  unit : {n : Nat} → (c : Cut n) → G.Cell c.height → G.Cell n
  source_unit : ∀ {n} (c : Cut n) (p : G.Cell c.height), CutBoundary.source c G (unit c p) = p
  target_unit : ∀ {n} (c : Cut n) (p : G.Cell c.height), CutBoundary.target c G (unit c p) = p

namespace CutOperations

@[ext] theorem ext {G : GlobularSet.{u}} (C D : CutOperations G)
    (hc : @C.compose = @D.compose) (hu : @C.unit = @D.unit) : C = D := by
  cases C
  cases D
  cases hc
  cases hu
  rfl

/-- A globular map preserving the actual operations at every cut. -/
structure Preserves {G H : GlobularSet.{u}} (C : CutOperations G) (D : CutOperations H)
    (f : GlobularSet.Map G H) : Prop where
  compose : ∀ {n} (c : Cut n) (p q : G.Cell n) h h',
    f.app (C.compose c p q h) = D.compose c (f.app p) (f.app q) h'
  unit : ∀ {n} (c : Cut n) (p : G.Cell c.height), f.app (C.unit c p) = D.unit c (f.app p)

/-- Composable pairs in the underlying globular set of cut operations. -/
def Pair {G : GlobularSet.{u}} (_C : CutOperations G) {n : Nat} (c : Cut n) :=
  { p : G.Cell n × G.Cell n // CutBoundary.target c G p.1 = CutBoundary.source c G p.2 }

/-- Apply a globular map to both cells of a composable pair. -/
def pairMap {G H : GlobularSet.{u}} (C : CutOperations G) (D : CutOperations H)
    (f : GlobularSet.Map G H) {n : Nat} (c : Cut n) (p : C.Pair c) : D.Pair c :=
  ⟨(f.app p.val.1, f.app p.val.2), (CutBoundary.target_map c f p.val.1).trans
    ((_root_.congrArg f.app p.property).trans (CutBoundary.source_map c f p.val.2).symm)⟩

/-- Compose a composable pair. -/
def composePair {G : GlobularSet.{u}} (C : CutOperations G) {n : Nat} (c : Cut n)
    (p : C.Pair c) : G.Cell n := C.compose c p.val.1 p.val.2 p.property

/-- A preserving map with unique lifts of all primitive cut operations.
This is an explicit premise for recursive-evaluation lifting, not an axiom
about arbitrary maps or arbitrary globular cells. -/
structure Cartesian {G H : GlobularSet.{u}} (C : CutOperations G) (D : CutOperations H)
    (f : GlobularSet.Map G H) : Prop extends Preserves C D f where
  unit_lift : ∀ {n} (c : Cut n) (p : G.Cell n) (q : H.Cell c.height),
    f.app p = D.unit c q → ∃! r : G.Cell c.height, C.unit c r = p ∧ f.app r = q
  compose_lift : ∀ {n} (c : Cut n) (p : G.Cell n) (q : D.Pair c),
    f.app p = D.composePair c q →
    ∃! r : C.Pair c, C.composePair c r = p ∧ pairMap C D f c r = q

/-- Composing with a unit on the right does nothing. -/
def RightUnital {G : GlobularSet.{u}} (C : CutOperations G) : Prop :=
  ∀ {n} (c : Cut n) (p : G.Cell n),
    C.compose c p (C.unit c (CutBoundary.target c G p))
      (C.source_unit c (CutBoundary.target c G p)).symm = p

/-- Composing with a unit on the left does nothing. -/
def LeftUnital {G : GlobularSet.{u}} (C : CutOperations G) : Prop :=
  ∀ {n} (c : Cut n) (p : G.Cell n),
    C.compose c (C.unit c (CutBoundary.source c G p)) p
      (C.target_unit c (CutBoundary.source c G p)) = p

/-- Composition along each cut is associative. -/
def Associative {G : GlobularSet.{u}} (C : CutOperations G) : Prop :=
  ∀ {n} (c : Cut n) (p q r : G.Cell n) hpq hqr hl hr,
    C.compose c (C.compose c p q hpq) r hl = C.compose c p (C.compose c q r hqr) hr

/-- Adjacent-boundary compatibility is separate from cut-boundary laws.
Matching witnesses are explicit; no composability or coherence is assumed
merely because two expressions have the same normal form. -/
structure Compatible {G : GlobularSet.{u}} (C : CutOperations G) : Prop where
  source_compose : ∀ {n} {c : Cut n} {d : Cut (n + 1)} (_ : Cut.Raise c d)
    (p q : G.Cell (n + 1)) h h',
    G.source (C.compose d p q h) = C.compose c (G.source p) (G.source q) h'
  target_compose : ∀ {n} {c : Cut n} {d : Cut (n + 1)} (_ : Cut.Raise c d)
    (p q : G.Cell (n + 1)) h h',
    G.target (C.compose d p q h) = C.compose c (G.target p) (G.target q) h'
  source_unit : ∀ {n} {c : Cut n} {d : Cut (n + 1)} (_ : Cut.Raise c d)
    (p : G.Cell c.height) (q : G.Cell d.height), HEq p q → G.source (C.unit d q) = C.unit c p
  target_unit : ∀ {n} {c : Cut n} {d : Cut (n + 1)} (_ : Cut.Raise c d)
    (p : G.Cell c.height) (q : G.Cell d.height), HEq p q → G.target (C.unit d q) = C.unit c p

/-- All cuts restrict to each actual hom globular set. Composition is the
parent operation one cut higher; no new cells or choices are introduced. -/
def hom {G : GlobularSet.{u}} (C : CutOperations G) (a b : G.Cell 0) :
    CutOperations (G.hom a b) where
  compose c p q h := by
    have hh : CutBoundary.target (.lift c) G p.val = CutBoundary.source (.lift c) G q.val :=
      (CutBoundary.target_hom c G p).trans
        ((_root_.congrArg Subtype.val h).trans (CutBoundary.source_hom c G q).symm)
    let r := C.compose (.lift c) p.val q.val hh
    have hs : G.sourceZero r = a :=
      (CutBoundary.sourceZero_source_lift c G r).symm.trans
        ((_root_.congrArg G.sourceZero (C.source_compose (.lift c) p.val q.val hh)).trans
          ((CutBoundary.sourceZero_source_lift c G p.val).trans p.property.1))
    have ht : G.targetZero r = b :=
      (CutBoundary.targetZero_target_lift c G r).symm.trans
        ((_root_.congrArg G.targetZero (C.target_compose (.lift c) p.val q.val hh)).trans
          ((CutBoundary.targetZero_target_lift c G q.val).trans q.property.2))
    exact ⟨r, hs, ht⟩
  source_compose c p q h := by
    apply Subtype.ext
    exact (CutBoundary.source_hom c G _).symm.trans
      ((C.source_compose (.lift c) p.val q.val _).trans (CutBoundary.source_hom c G p))
  target_compose c p q h := by
    apply Subtype.ext
    exact (CutBoundary.target_hom c G _).symm.trans
      ((C.target_compose (.lift c) p.val q.val _).trans (CutBoundary.target_hom c G q))
  unit c p := by
    let r := C.unit (.lift c) p.val
    have hs : G.sourceZero r = a :=
      (CutBoundary.sourceZero_source_lift c G r).symm.trans
        ((_root_.congrArg G.sourceZero (C.source_unit (.lift c) p.val)).trans p.property.1)
    have ht : G.targetZero r = b :=
      (CutBoundary.targetZero_target_lift c G r).symm.trans
        ((_root_.congrArg G.targetZero (C.target_unit (.lift c) p.val)).trans p.property.2)
    exact ⟨r, hs, ht⟩
  source_unit c p := by
    apply Subtype.ext
    exact (CutBoundary.source_hom c G _).symm.trans (C.source_unit (.lift c) p.val)
  target_unit c p := by
    apply Subtype.ext
    exact (CutBoundary.target_hom c G _).symm.trans (C.target_unit (.lift c) p.val)

/-- Restriction preserves the underlying composite exactly. -/
theorem hom_compose_val {G : GlobularSet.{u}} (C : CutOperations G) {a b : G.Cell 0}
    {n : Nat} (c : Cut n) (p q : (G.hom a b).Cell n)
    (h : CutBoundary.target c (G.hom a b) p = CutBoundary.source c (G.hom a b) q) :
    ((C.hom a b).compose c p q h).val = C.compose (.lift c) p.val q.val
      ((CutBoundary.target_hom c G p).trans
        ((_root_.congrArg Subtype.val h).trans (CutBoundary.source_hom c G q).symm)) := rfl

theorem hom_unit_val {G : GlobularSet.{u}} (C : CutOperations G) {a b : G.Cell 0}
    {n : Nat} (c : Cut n) (p : (G.hom a b).Cell c.height) :
    ((C.hom a b).unit c p).val = C.unit (.lift c) p.val := rfl

theorem hom_val_heq {G : GlobularSet.{u}} {a b : G.Cell 0} {n m : Nat}
    (p : (G.hom a b).Cell n) (q : (G.hom a b).Cell m) (hn : n = m) (hp : HEq p q) :
    HEq p.val q.val := by
  cases hn
  cases hp
  rfl

/-- Boundary compatibility, as well as the operations themselves, survives
restriction to the genuine hom globular sets. -/
theorem Compatible.hom {G : GlobularSet.{u}} {C : CutOperations G}
    (L : Compatible C) (a b : G.Cell 0) : Compatible (C.hom a b) where
  source_compose w p q _h _h' := Subtype.ext (L.source_compose w.lift p.val q.val _ _)
  target_compose w p q _h _h' := Subtype.ext (L.target_compose w.lift p.val q.val _ _)
  source_unit w p q hp := Subtype.ext
    (L.source_unit w.lift p.val q.val (hom_val_heq p q w.height_eq hp))
  target_unit w p q hp := Subtype.ext
    (L.target_unit w.lift p.val q.val (hom_val_heq p q w.height_eq hp))

theorem RightUnital.hom {G : GlobularSet.{u}} {C : CutOperations G}
    (R : C.RightUnital) (a b : G.Cell 0) : (C.hom a b).RightUnital := by
  intro n c p
  apply Subtype.ext
  change C.compose (.lift c) p.val (C.unit (.lift c) (CutBoundary.target c (G.hom a b) p).val)
    _ = p.val
  simp only [← CutBoundary.target_hom]
  exact R (.lift c) p.val

theorem LeftUnital.hom {G : GlobularSet.{u}} {C : CutOperations G}
    (R : C.LeftUnital) (a b : G.Cell 0) : (C.hom a b).LeftUnital := by
  intro n c p
  apply Subtype.ext
  change C.compose (.lift c) (C.unit (.lift c) (CutBoundary.source c (G.hom a b) p).val)
    p.val _ = p.val
  simp only [← CutBoundary.source_hom]
  exact R (.lift c) p.val

theorem Associative.hom {G : GlobularSet.{u}} {C : CutOperations G}
    (A : C.Associative) (a b : G.Cell 0) : (C.hom a b).Associative := by
  intro n c p q r hpq hqr hl hr
  exact Subtype.ext (A (.lift c) p.val q.val r.val _ _ _ _)

theorem Preserves.hom {G H : GlobularSet.{u}} {C : CutOperations G} {D : CutOperations H}
    {f : GlobularSet.Map G H} (P : Preserves C D f) (a b : G.Cell 0) :
    Preserves (C.hom a b) (D.hom (f.app a) (f.app b)) (f.hom a b) where
  compose c p q _h _h' := Subtype.ext (P.compose (.lift c) p.val q.val _ _)
  unit c p := Subtype.ext (P.unit (.lift c) p.val)

/-- Primitive unit lifts restrict to the actual fixed-endpoint homs.
The endpoint witnesses are derived from the lifted unit equation. -/
theorem Cartesian.unit_lift_hom {G H : GlobularSet.{u}} {C : CutOperations G} {D : CutOperations H}
    {f : GlobularSet.Map G H} (K : Cartesian C D f) (a b : G.Cell 0)
    {n : Nat} (c : Cut n) (p : (G.hom a b).Cell n)
    (q : (H.hom (f.app a) (f.app b)).Cell c.height)
    (h : (f.hom a b).app p = (D.hom (f.app a) (f.app b)).unit c q) :
    ∃! r : (G.hom a b).Cell c.height,
      (C.hom a b).unit c r = p ∧ (f.hom a b).app r = q := by
  obtain ⟨r, ⟨hr, hf⟩, hu⟩ := K.unit_lift (.lift c) p.val q.val (_root_.congrArg Subtype.val h)
  have hs : G.sourceZero r = a :=
    (_root_.congrArg G.sourceZero (C.source_unit (.lift c) r)).symm.trans
      ((CutBoundary.sourceZero_source_lift c G (C.unit (.lift c) r)).trans
        ((_root_.congrArg G.sourceZero hr).trans p.property.1))
  have ht : G.targetZero r = b :=
    (_root_.congrArg G.targetZero (C.target_unit (.lift c) r)).symm.trans
      ((CutBoundary.targetZero_target_lift c G (C.unit (.lift c) r)).trans
        ((_root_.congrArg G.targetZero hr).trans p.property.2))
  refine ⟨⟨r, hs, ht⟩, ⟨Subtype.ext hr, Subtype.ext hf⟩, ?_⟩
  intro s hs
  exact Subtype.ext (hu s.val ⟨_root_.congrArg Subtype.val hs.1, _root_.congrArg Subtype.val hs.2⟩)

/-- A composable pair in a hom set is a composable pair one dimension up. -/
def homPairVal {G : GlobularSet.{u}} (C : CutOperations G) (a b : G.Cell 0)
    {n : Nat} (c : Cut n) (p : (C.hom a b).Pair c) : C.Pair (.lift c) :=
  ⟨(p.val.1.val, p.val.2.val), (CutBoundary.target_hom c G p.val.1).trans
    ((_root_.congrArg Subtype.val p.property).trans (CutBoundary.source_hom c G p.val.2).symm)⟩

/-- A lifted-cut composite has the zero-boundaries of each factor. -/
theorem compose_lift_endpoints {G : GlobularSet.{u}} (C : CutOperations G) {n : Nat} (c : Cut n)
    (r : C.Pair (.lift c)) :
    (G.sourceZero (C.composePair (.lift c) r) = G.sourceZero r.val.1 ∧
      G.targetZero (C.composePair (.lift c) r) = G.targetZero r.val.1) ∧
    (G.sourceZero (C.composePair (.lift c) r) = G.sourceZero r.val.2 ∧
      G.targetZero (C.composePair (.lift c) r) = G.targetZero r.val.2) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (CutBoundary.sourceZero_source_lift c G _).symm.trans
      ((_root_.congrArg G.sourceZero (C.source_compose (.lift c) r.val.1 r.val.2 r.property)).trans
        (CutBoundary.sourceZero_source_lift c G _))
  · exact (CutBoundary.targetZero_source_lift c G _).symm.trans
      ((_root_.congrArg G.targetZero (C.source_compose (.lift c) r.val.1 r.val.2 r.property)).trans
        (CutBoundary.targetZero_source_lift c G _))
  · exact (CutBoundary.sourceZero_target_lift c G _).symm.trans
      ((_root_.congrArg G.sourceZero (C.target_compose (.lift c) r.val.1 r.val.2 r.property)).trans
        (CutBoundary.sourceZero_target_lift c G _))
  · exact (CutBoundary.targetZero_target_lift c G _).symm.trans
      ((_root_.congrArg G.targetZero (C.target_compose (.lift c) r.val.1 r.val.2 r.property)).trans
        (CutBoundary.targetZero_target_lift c G _))

theorem Cartesian.compose_lift_hom {G H : GlobularSet.{u}} {C : CutOperations G}
    {D : CutOperations H}
    {f : GlobularSet.Map G H} (K : Cartesian C D f) (a b : G.Cell 0)
    {n : Nat} (c : Cut n) (p : (G.hom a b).Cell n)
    (q : (D.hom (f.app a) (f.app b)).Pair c)
    (h : (f.hom a b).app p = (D.hom (f.app a) (f.app b)).composePair c q) :
    ∃! r : (C.hom a b).Pair c, (C.hom a b).composePair c r = p ∧
      pairMap (C.hom a b) (D.hom (f.app a) (f.app b)) (f.hom a b) c r = q := by
  obtain ⟨r, ⟨hr, hf⟩, hu⟩ := K.compose_lift (.lift c) p.val
    (homPairVal D (f.app a) (f.app b) c q) (_root_.congrArg Subtype.val h)
  have ep := compose_lift_endpoints C c r
  have es := (_root_.congrArg G.sourceZero hr).trans p.property.1
  have et := (_root_.congrArg G.targetZero hr).trans p.property.2
  let r₁ : (G.hom a b).Cell n := ⟨r.val.1, ep.1.1.symm.trans es, ep.1.2.symm.trans et⟩
  let r₂ : (G.hom a b).Cell n := ⟨r.val.2, ep.2.1.symm.trans es, ep.2.2.symm.trans et⟩
  let s : (C.hom a b).Pair c := ⟨(r₁, r₂), Subtype.ext
    ((CutBoundary.target_hom c G r₁).symm.trans (r.property.trans (CutBoundary.source_hom c G r₂)))⟩
  refine ⟨s, ⟨Subtype.ext hr, ?_⟩, ?_⟩
  · exact Subtype.ext (Prod.ext
      (Subtype.ext (_root_.congrArg (fun z : D.Pair (.lift c) => z.val.1) hf))
      (Subtype.ext (_root_.congrArg (fun z : D.Pair (.lift c) => z.val.2) hf)))
  · intro t ht
    have he : homPairVal C a b c t = r := hu (homPairVal C a b c t)
      ⟨_root_.congrArg Subtype.val ht.1,
        _root_.congrArg (homPairVal D (f.app a) (f.app b) c) ht.2⟩
    exact Subtype.ext (Prod.ext
      (Subtype.ext (_root_.congrArg (fun z : C.Pair (.lift c) => z.val.1) he))
      (Subtype.ext (_root_.congrArg (fun z : C.Pair (.lift c) => z.val.2) he)))

/-- Unique primitive lifts survive every genuine hom restriction. -/
theorem Cartesian.hom {G H : GlobularSet.{u}} {C : CutOperations G} {D : CutOperations H}
    {f : GlobularSet.Map G H} (K : Cartesian C D f) (a b : G.Cell 0) :
    Cartesian (C.hom a b) (D.hom (f.app a) (f.app b)) (f.hom a b) where
  toPreserves := K.toPreserves.hom a b
  unit_lift := K.unit_lift_hom a b
  compose_lift := K.compose_lift_hom a b

end CutOperations

theorem Cut.height_at (k n : Nat) : (Cut.at k n).height = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact _root_.congrArg Nat.succ ih

/-- The source of a diagram at the dimension of a cut. -/
def cutSource : {n : Nat} → (c : Cut n) → {G : GlobularSet.{u}} → Pasting n G → Pasting c.height G
  | _, .bottom, _, ⟨a, _, _⟩ => a
  | _, .lift c, G, ⟨a, b, p⟩ => ⟨a, b, p.map (fun {x y} e => cutSource c (G := G.hom x y) e)⟩

/-- The target of a diagram at the dimension of a cut. -/
def cutTarget : {n : Nat} → (c : Cut n) → {G : GlobularSet.{u}} → Pasting n G → Pasting c.height G
  | _, .bottom, _, ⟨_, b, _⟩ => b
  | _, .lift c, G, ⟨a, b, p⟩ => ⟨a, b, p.map (fun {x y} e => cutTarget c (G := G.hom x y) e)⟩

/-- The implemented pasting boundary is the canonical globular cut, on
all diagrams and every cut, not only on singleton generators. -/
theorem canonical_source_eq_cutSource {n : Nat} (c : Cut n) {G : GlobularSet.{u}}
    (p : Pasting n G) : CutBoundary.source c (globular G) p = cutSource c p := by
  induction c generalizing G with
  | bottom => rcases p with ⟨a, b, p⟩; exact sourceZero_pack p
  | lift c ih =>
    rcases p with ⟨a, b, p⟩
    change CutBoundary.source c (CutBoundary.chainGlobular (fun x y => globular (G.hom x y)))
      ⟨a, b, p⟩ = pack (p.map (fun e => cutSource c e))
    exact (CutBoundary.source_chain c (fun x y => globular (G.hom x y)) p).trans
      (_root_.congrArg pack (Chain.map_congr _ _ (fun e => ih e) p))

theorem canonical_target_eq_cutTarget {n : Nat} (c : Cut n) {G : GlobularSet.{u}}
    (p : Pasting n G) : CutBoundary.target c (globular G) p = cutTarget c p := by
  induction c generalizing G with
  | bottom => rcases p with ⟨a, b, p⟩; exact targetZero_pack p
  | lift c ih =>
    rcases p with ⟨a, b, p⟩
    change CutBoundary.target c (CutBoundary.chainGlobular (fun x y => globular (G.hom x y)))
      ⟨a, b, p⟩ = pack (p.map (fun e => cutTarget c e))
    exact (CutBoundary.target_chain c (fun x y => globular (G.hom x y)) p).trans
      (_root_.congrArg pack (Chain.map_congr _ _ (fun e => ih e) p))

/-- Compose two diagrams along a cut where their boundaries agree. -/
noncomputable def cutCompose {n : Nat} (c : Cut n) {G : GlobularSet.{u}}
    (p q : Pasting n G) (h : cutTarget c p = cutSource c q) : Pasting n G := by
  induction c generalizing G with
  | bottom =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    change b = c at h
    cases h
    exact pack (horizontal p q)
  | lift c ih =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨d, e, q⟩
    have ha : a = d := _root_.congrArg Sigma.fst h
    have hb : b = e := _root_.congrArg (fun z => z.2.1) h
    cases ha
    cases hb
    have hp : p.map (fun e => cutTarget c e) = q.map (fun e => cutSource c e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    exact pack (Chain.zipOver (fun e => cutTarget c e) (fun e => cutSource c e)
      (fun {x y} e d h => ih (G := G.hom x y) e d h) p q hp)

/-- Both prescribed factors and their actual cut match are retained. -/
def CutPair {n : Nat} (c : Cut n) (G : GlobularSet.{u}) :=
  { p : Pasting n G × Pasting n G // cutTarget c p.1 = cutSource c p.2 }

/-- The factor-pair chain underlying a lifted-cut composition. -/
noncomputable def cutPairChain {n : Nat} (c : Cut n) {G : GlobularSet.{u}} {a b : G.Cell 0}
    (p q : Horizontal n G a b)
    (h : p.map (fun e => cutTarget c e) = q.map (fun e => cutSource c e)) :
    Chain (fun x y => CutPair c (G.hom x y)) a b :=
  Chain.zipOver (fun e => cutTarget c e) (fun e => cutSource c e)
    (fun e f h => ⟨(e, f), h⟩) p q h

theorem cutPairChain_left {n : Nat} (c : Cut n) {G : GlobularSet.{u}} {a b : G.Cell 0}
    (p q : Horizontal n G a b)
    (h : p.map (fun e => cutTarget c e) = q.map (fun e => cutSource c e)) :
    (cutPairChain c p q h).map (fun r => r.val.1) = p :=
  (Chain.map_zipOver_left (fun e => cutTarget c e) (fun e => cutSource c e)
    (fun e f h => (⟨(e, f), h⟩ : CutPair c _)) (fun r => r.val.1) (fun e => e)
    (fun _ _ _ => rfl) p q h).trans (Chain.map_id p)

theorem cutPairChain_right {n : Nat} (c : Cut n) {G : GlobularSet.{u}} {a b : G.Cell 0}
    (p q : Horizontal n G a b)
    (h : p.map (fun e => cutTarget c e) = q.map (fun e => cutSource c e)) :
    (cutPairChain c p q h).map (fun r => r.val.2) = q :=
  (Chain.map_zipOver_right (fun e => cutTarget c e) (fun e => cutSource c e)
    (fun e f h => (⟨(e, f), h⟩ : CutPair c _)) (fun r => r.val.2) (fun e => e)
    (fun _ _ _ => rfl) p q h).trans (Chain.map_id q)

theorem cutPairChain_composable {n : Nat} (c : Cut n) {G : GlobularSet.{u}} {a b : G.Cell 0}
    (r : Chain (fun x y => CutPair c (G.hom x y)) a b) :
    (r.map (fun p => p.val.1)).map (fun p => cutTarget c p) =
      (r.map (fun p => p.val.2)).map (fun p => cutSource c p) :=
  (Chain.map_map _ _ r).trans ((Chain.map_congr _ _ (fun p => p.property) r).trans
    (Chain.map_map _ _ r).symm)

/-- Packing both factors and recovering them loses no factor data. -/
theorem cutPairChain_roundtrip {n : Nat} (c : Cut n) {G : GlobularSet.{u}} {a b : G.Cell 0}
    (r : Chain (fun x y => CutPair c (G.hom x y)) a b) :
    cutPairChain c (r.map (fun p => p.val.1)) (r.map (fun p => p.val.2))
      (cutPairChain_composable c r) = r := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    change Chain.cons p (cutPairChain c (r.map (fun p => p.val.1)) (r.map (fun p => p.val.2)) _) = _
    exact _root_.congrArg (Chain.cons p) ih

/-- Composing the retained factor pairs gives the implemented aligned
composition, with each original matching witness still available. -/
theorem cutPairChain_compose {n : Nat} (c : Cut n) {G : GlobularSet.{u}} {a b : G.Cell 0}
    (p q : Horizontal n G a b)
    (h : p.map (fun e => cutTarget c e) = q.map (fun e => cutSource c e)) :
    (cutPairChain c p q h).map (fun r => cutCompose c r.val.1 r.val.2 r.property) =
      Chain.zipOver (fun e => cutTarget c e) (fun e => cutSource c e)
        (fun e f h => cutCompose c e f h) p q h := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons e q => cases h
  | @cons a d b e p ih =>
    cases q with
    | nil => cases h
    | @cons _ d' _ f q =>
      have hc := h
      simp only [Chain.map] at hc
      injection hc with _ hd _ he hp
      cases hd
      have he' := eq_of_heq he
      have hp' := eq_of_heq hp
      change Chain.cons (cutCompose c e f he')
        ((cutPairChain c p q hp').map (fun r => cutCompose c r.val.1 r.val.2 r.property)) = _
      exact _root_.congrArg (Chain.cons (cutCompose c e f he')) (ih q hp')

theorem cutCompose_lift_pairs {n : Nat} (c : Cut n) {G : GlobularSet.{u}} {a b : G.Cell 0}
    (p q : Horizontal n G a b)
    (h : p.map (fun e => cutTarget c e) = q.map (fun e => cutSource c e)) :
    cutCompose (.lift c) (pack p) (pack q) (_root_.congrArg pack h) =
      pack ((cutPairChain c p q h).map (fun r => cutCompose c r.val.1 r.val.2 r.property)) :=
  _root_.congrArg pack (cutPairChain_compose c p q h).symm

theorem cutSource_cutCompose {n : Nat} (c : Cut n) {G : GlobularSet.{u}}
    (p q : Pasting n G) (h : cutTarget c p = cutSource c q) :
    cutSource c (cutCompose c p q h) = cutSource c p := by
  induction c generalizing G with
  | bottom =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    change b = c at h
    cases h
    rfl
  | lift c ih =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨d, e, q⟩
    have ha : a = d := _root_.congrArg Sigma.fst h
    have hb : b = e := _root_.congrArg (fun z => z.2.1) h
    cases ha
    cases hb
    have hp : p.map (fun e => cutTarget c e) = q.map (fun e => cutSource c e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    exact _root_.congrArg pack (Chain.map_zipOver_left _ _ _ _ _ (fun e f he => ih e f he) p q hp)

theorem cutTarget_cutCompose {n : Nat} (c : Cut n) {G : GlobularSet.{u}}
    (p q : Pasting n G) (h : cutTarget c p = cutSource c q) :
    cutTarget c (cutCompose c p q h) = cutTarget c q := by
  induction c generalizing G with
  | bottom =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    change b = c at h
    cases h
    rfl
  | lift c ih =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨d, e, q⟩
    have ha : a = d := _root_.congrArg Sigma.fst h
    have hb : b = e := _root_.congrArg (fun z => z.2.1) h
    cases ha
    cases hb
    have hp : p.map (fun e => cutTarget c e) = q.map (fun e => cutSource c e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    exact _root_.congrArg pack (Chain.map_zipOver_right _ _ _ _ _ (fun e f he => ih e f he) p q hp)

/-- Iterated identity diagram at a specified cut of any dimension. -/
noncomputable def cutUnit {n : Nat} (c : Cut n) {G : GlobularSet.{u}} (p : Pasting c.height G) :
    Pasting n G := by
  induction c generalizing G with
  | bottom => exact ⟨p, p, .nil p⟩
  | lift c ih =>
    rcases p with ⟨a, b, p⟩
    exact pack (p.map (fun {x y} e => ih (G := G.hom x y) e))

theorem cutSource_cutUnit {n : Nat} (c : Cut n) {G : GlobularSet.{u}} (p : Pasting c.height G) :
    cutSource c (cutUnit c p) = p := by
  induction c generalizing G with
  | bottom => rfl
  | lift c ih =>
    rcases p with ⟨a, b, p⟩
    exact _root_.congrArg pack ((Chain.map_map _ _ p).trans
      ((Chain.map_congr _ (fun e => e) (fun e => ih e) p).trans (Chain.map_id p)))

theorem cutTarget_cutUnit {n : Nat} (c : Cut n) {G : GlobularSet.{u}} (p : Pasting c.height G) :
    cutTarget c (cutUnit c p) = p := by
  induction c generalizing G with
  | bottom => rfl
  | lift c ih =>
    rcases p with ⟨a, b, p⟩
    exact _root_.congrArg pack ((Chain.map_map _ _ p).trans
      ((Chain.map_congr _ (fun e => e) (fun e => ih e) p).trans (Chain.map_id p)))

/-- The cut-indexed identity is a left unit for the existing composition. -/
theorem cutCompose_left_unit {n : Nat} (c : Cut n) {G : GlobularSet.{u}} (p : Pasting n G) :
    cutCompose c (cutUnit c (cutSource c p)) p (cutTarget_cutUnit c (cutSource c p)) = p := by
  induction c generalizing G with
  | bottom => rcases p with ⟨a, b, p⟩; rfl
  | lift c ih =>
    rcases p with ⟨a, b, p⟩
    change cutCompose (.lift c) (pack ((p.map (fun e => cutSource c e)).map (fun e => cutUnit c e)))
      (pack p) _ = pack p
    simp only [Chain.map_map]
    exact _root_.congrArg pack (Chain.zipOver_map_left
      (fun e => cutTarget c e) (fun e => cutSource c e) (fun e f h => cutCompose c e f h)
      (fun e => cutUnit c (cutSource c e)) (fun e => cutTarget_cutUnit c (cutSource c e))
      (fun e => ih e) p)

theorem cutCompose_right_unit {n : Nat} (c : Cut n) {G : GlobularSet.{u}} (p : Pasting n G) :
    cutCompose c p (cutUnit c (cutTarget c p)) (cutSource_cutUnit c (cutTarget c p)).symm = p := by
  induction c generalizing G with
  | bottom => rcases p with ⟨a, b, p⟩; exact _root_.congrArg pack (Chain.append_nil p)
  | lift c ih =>
    rcases p with ⟨a, b, p⟩
    change cutCompose (.lift c) (pack p)
      (pack ((p.map (fun e => cutTarget c e)).map (fun e => cutUnit c e))) _ = pack p
    simp only [Chain.map_map]
    exact _root_.congrArg pack (Chain.zipOver_map_right
      (fun e => cutTarget c e) (fun e => cutSource c e) (fun e f h => cutCompose c e f h)
      (fun e => cutUnit c (cutTarget c e)) (fun e => (cutSource_cutUnit c (cutTarget c e)).symm)
      (fun e => ih e) p)

/-- Strict associativity of the existing operation at every cut. -/
theorem cutCompose_assoc {n : Nat} (c : Cut n) {G : GlobularSet.{u}}
    (p q r : Pasting n G) (h : cutTarget c p = cutSource c q) (j : cutTarget c q = cutSource c r) :
    cutCompose c (cutCompose c p q h) r ((cutTarget_cutCompose c p q h).trans j) =
      cutCompose c p (cutCompose c q r j) (h.trans (cutSource_cutCompose c q r j).symm) := by
  induction c generalizing G with
  | bottom =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    rcases r with ⟨e, f, r⟩
    change b = c at h
    change d = e at j
    cases h
    cases j
    exact _root_.congrArg pack (Chain.append_assoc p q r)
  | lift c ih =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨d, e, q⟩
    rcases r with ⟨f, g, r⟩
    have ha : a = d := _root_.congrArg Sigma.fst h
    have hb : b = e := _root_.congrArg (fun z => z.2.1) h
    have hc : d = f := _root_.congrArg Sigma.fst j
    have hd : e = g := _root_.congrArg (fun z => z.2.1) j
    cases ha
    cases hb
    cases hc
    cases hd
    have hp : p.map (fun e => cutTarget c e) = q.map (fun e => cutSource c e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    have hq : q.map (fun e => cutTarget c e) = r.map (fun e => cutSource c e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj j).2)).2
    exact _root_.congrArg pack (Chain.zipOver_assoc _ _ _
      (fun e f h => cutTarget_cutCompose c e f h) (fun e f h => cutSource_cutCompose c e f h)
      (fun e f g h j => ih e f g h j) p q r hp hq)

/-- The actual labelled pasting operations satisfy the canonical cut
interface and can therefore be restricted to every iterated hom set. -/
noncomputable def cutOperations (G : GlobularSet.{u}) : CutOperations (globular G) where
  compose c p q h := cutCompose c p q
    ((canonical_target_eq_cutTarget c p).symm.trans (h.trans (canonical_source_eq_cutSource c q)))
  source_compose c p q _h :=
    (canonical_source_eq_cutSource c _).trans
      ((cutSource_cutCompose c p q _).trans (canonical_source_eq_cutSource c p).symm)
  target_compose c p q _h :=
    (canonical_target_eq_cutTarget c _).trans
      ((cutTarget_cutCompose c p q _).trans (canonical_target_eq_cutTarget c q).symm)
  unit c p := cutUnit (G := G) c p
  source_unit c p := (canonical_source_eq_cutSource c (cutUnit c p)).trans (cutSource_cutUnit c p)
  target_unit c p := (canonical_target_eq_cutTarget c (cutUnit c p)).trans (cutTarget_cutUnit c p)

theorem source_cutCompose {n : Nat} {c : Cut n} {d : Cut (n + 1)} (w : Cut.Raise c d)
    {G : GlobularSet.{u}} (p q : Pasting (n + 1) G)
    (h : cutTarget d p = cutSource d q)
    (h' : cutTarget c (source p) = cutSource c (source q)) :
    source (cutCompose d p q h) = cutCompose c (source p) (source q) h' := by
  induction w generalizing G with
  | bottom =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    change b = c at h
    cases h
    exact _root_.congrArg pack (Chain.map_append _ p q)
  | @lift n c d w ih =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨e, f, q⟩
    have ha : a = e := _root_.congrArg Sigma.fst h
    have hb : b = f := _root_.congrArg (fun z => z.2.1) h
    cases ha
    cases hb
    have hp : p.map (fun e => cutTarget d e) = q.map (fun e => cutSource d e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    have hp' : (p.map (fun e => source e)).map (fun e => cutTarget c e) =
        (q.map (fun e => source e)).map (fun e => cutSource c e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h').2)).2
    exact _root_.congrArg pack (Chain.map_zipOver _ _ _ _ _ _ _ (fun e f he hf => ih e f he hf)
      p q hp hp')

theorem target_cutCompose {n : Nat} {c : Cut n} {d : Cut (n + 1)} (w : Cut.Raise c d)
    {G : GlobularSet.{u}} (p q : Pasting (n + 1) G)
    (h : cutTarget d p = cutSource d q)
    (h' : cutTarget c (target p) = cutSource c (target q)) :
    target (cutCompose d p q h) = cutCompose c (target p) (target q) h' := by
  induction w generalizing G with
  | bottom =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    change b = c at h
    cases h
    exact _root_.congrArg pack (Chain.map_append _ p q)
  | @lift n c d w ih =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨e, f, q⟩
    have ha : a = e := _root_.congrArg Sigma.fst h
    have hb : b = f := _root_.congrArg (fun z => z.2.1) h
    cases ha
    cases hb
    have hp : p.map (fun e => cutTarget d e) = q.map (fun e => cutSource d e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    have hp' : (p.map (fun e => target e)).map (fun e => cutTarget c e) =
        (q.map (fun e => target e)).map (fun e => cutSource c e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h').2)).2
    exact _root_.congrArg pack (Chain.map_zipOver _ _ _ _ _ _ _ (fun e f he hf => ih e f he hf)
      p q hp hp')

theorem source_cutUnit_reindex {n : Nat} {c : Cut n} {d : Cut (n + 1)} (w : Cut.Raise c d)
    {G : GlobularSet.{u}} (p : Pasting c.height G) :
    source (cutUnit d (reindex w.height_eq p)) = cutUnit c p := by
  induction w generalizing G with
  | bottom => rfl
  | @lift n c d w ih =>
    rcases p with ⟨a, b, p⟩
    change source (cutUnit (.lift d) (reindex (_root_.congrArg Nat.succ w.height_eq) (pack p))) = _
    refine (_root_.congrArg (fun z : Pasting (d.height + 1) G => source (cutUnit (.lift d) z))
      (reindex_pack w.height_eq p)).trans ?_
    change pack (((p.map (fun e => reindex w.height_eq e)).map (fun e => cutUnit d e)).map
      (fun e => source e)) = pack (p.map (fun e => cutUnit c e))
    exact _root_.congrArg pack ((Chain.map_map _ _ _).trans
      ((Chain.map_map _ _ p).trans (Chain.map_congr _ _ (fun e => ih e) p)))

theorem target_cutUnit_reindex {n : Nat} {c : Cut n} {d : Cut (n + 1)} (w : Cut.Raise c d)
    {G : GlobularSet.{u}} (p : Pasting c.height G) :
    target (cutUnit d (reindex w.height_eq p)) = cutUnit c p := by
  induction w generalizing G with
  | bottom => rfl
  | @lift n c d w ih =>
    rcases p with ⟨a, b, p⟩
    change target (cutUnit (.lift d) (reindex (_root_.congrArg Nat.succ w.height_eq) (pack p))) = _
    refine (_root_.congrArg (fun z : Pasting (d.height + 1) G => target (cutUnit (.lift d) z))
      (reindex_pack w.height_eq p)).trans ?_
    change pack (((p.map (fun e => reindex w.height_eq e)).map (fun e => cutUnit d e)).map
      (fun e => target e)) = pack (p.map (fun e => cutUnit c e))
    exact _root_.congrArg pack ((Chain.map_map _ _ _).trans
      ((Chain.map_map _ _ p).trans (Chain.map_congr _ _ (fun e => ih e) p)))

/-- All adjacent boundaries commute with the concrete cut operations. -/
theorem cutOperations_compatible (G : GlobularSet.{u}) :
    CutOperations.Compatible (cutOperations G) where
  source_compose w p q h h' := source_cutCompose w p q _ _
  target_compose w p q h h' := target_cutCompose w p q _ _
  source_unit w p q hp := by
    have hq : reindex w.height_eq p = q := eq_of_heq ((reindex_heq w.height_eq p).trans hp)
    exact (_root_.congrArg (fun z => source (cutUnit _ z)) hq.symm).trans
      (source_cutUnit_reindex w p)
  target_unit w p q hp := by
    have hq : reindex w.height_eq p = q := eq_of_heq ((reindex_heq w.height_eq p).trans hp)
    exact (_root_.congrArg (fun z => target (cutUnit _ z)) hq.symm).trans
      (target_cutUnit_reindex w p)

theorem cutOperations_rightUnital (G : GlobularSet.{u}) : (cutOperations G).RightUnital := by
  intro n c p
  change Pasting n G at p
  change cutCompose c p (cutUnit c (CutBoundary.target c (globular G) p)) _ = p
  simp only [canonical_target_eq_cutTarget]
  exact cutCompose_right_unit c p

theorem cutOperations_leftUnital (G : GlobularSet.{u}) : (cutOperations G).LeftUnital := by
  intro n c p
  change Pasting n G at p
  change cutCompose c (cutUnit c (CutBoundary.source c (globular G) p)) p _ = p
  simp only [canonical_source_eq_cutSource]
  exact cutCompose_left_unit c p

theorem cutOperations_associative (G : GlobularSet.{u}) : (cutOperations G).Associative := by
  intro n c p q r hpq hqr hl hr
  exact cutCompose_assoc c p q r _ _

/-- Empty horizontal units also have unique lifts under relabelling, in
every positive dimension. A nonempty chain cannot map to such a unit. -/
theorem horizontal_unit_cartesian {G H : GlobularSet.{u}} (f : GlobularSet.Map G H)
    {n : Nat} (p : Pasting (n + 1) G) (c : H.Cell 0)
    (h : map f p = cutUnit (.bottom : Cut (n + 1)) c) :
    ∃! a : G.Cell 0, cutUnit (.bottom : Cut (n + 1)) a = p ∧ f.app a = c := by
  rcases p with ⟨a, b, p⟩
  have ha : f.app a = c := _root_.congrArg Sigma.fst h
  have hb : f.app b = c := _root_.congrArg (fun z => z.2.1) h
  cases p with
  | nil =>
    refine ⟨a, ⟨rfl, ha⟩, ?_⟩
    intro d hd
    exact _root_.congrArg Sigma.fst hd.1
  | @cons _ y _ e p =>
    have hc := Chain.packed_eq_heq _ _ h
    exact False.elim (Chain.nil_not_heq_cons (D := fun x y => Pasting n (H.hom x y))
      (map (f.hom a y) e)
      (p.mapAlong (F := fun x y => Pasting n (H.hom x y)) f.app
        (fun {x y} e => map (f.hom x y) e)) ha.symm hb.symm (HEq.symm hc))

/-- Unique lifting of an actual horizontal cut factorization in every
positive dimension. The original intermediate vertex and both factors are
recovered even when the globular relabelling identifies labels. -/
theorem horizontal_cut_cartesian {G H : GlobularSet.{u}} (f : GlobularSet.Map G H)
    {n : Nat} {a b : G.Cell 0} (p : Horizontal n G a b) (c : H.Cell 0)
    (q : Horizontal n H (f.app a) c) (r : Horizontal n H c (f.app b))
    (h : map f (pack p) = pack (q.append r)) :
    ∃! s : Σ y : G.Cell 0, Horizontal n G a y × Horizontal n G y b,
      f.app s.1 = c ∧ s.2.1.append s.2.2 = p ∧
      map f (pack s.2.1) = pack q ∧ map f (pack s.2.2) = pack r := by
  have hm : HEq (p.mapAlong (F := fun x y => Pasting n (H.hom x y)) f.app
      (fun {x y} e => map (f.hom x y) e)) (q.append r) := Chain.packed_eq_heq _ _ h
  obtain ⟨y, p₁, p₂, hy, hp, h₁, h₂⟩ := Chain.split_mapAlong f.app
    (fun {x y} e => map (f.hom x y) e) q r p rfl rfl hm
  have hp₁ : map f (pack p₁) = pack q := Chain.packed_eq_of_heq _ _ rfl hy h₁
  have hp₂ : map f (pack p₂) = pack r := Chain.packed_eq_of_heq _ _ hy rfl h₂
  refine ⟨⟨y, p₁, p₂⟩, ⟨hy, hp, hp₁, hp₂⟩, ?_⟩
  rintro ⟨z, q₁, q₂⟩ ⟨hz, hq, hq₁, hq₂⟩
  have hprefix : HEq (q₁.mapAlong (F := fun x y => Pasting n (H.hom x y)) f.app
      (fun {x y} e => map (f.hom x y) e))
      (p₁.mapAlong (F := fun x y => Pasting n (H.hom x y)) f.app
        (fun {x y} e => map (f.hom x y) e)) :=
    HEq.trans (Chain.packed_eq_heq _ _ hq₁) (HEq.symm h₁)
  obtain ⟨hzy, he, hf⟩ := Chain.split_mapAlong_unique (F := fun x y => Pasting n (H.hom x y)) f.app
    (fun {x y} e => map (f.hom x y) e) q₁ q₂ p₁ p₂ (hz.trans hy.symm) hprefix (hq.trans hp.symm)
  cases hzy
  exact _root_.congrArg (fun z => (⟨y, z⟩ : Σ y : G.Cell 0,
    Horizontal n G a y × Horizontal n G y b))
    (Prod.ext (eq_of_heq he) (eq_of_heq hf))

theorem map_cutCompose {n : Nat} (c : Cut n) {G H : GlobularSet.{u}} (f : GlobularSet.Map G H)
    (p q : Pasting n G) (h : cutTarget c p = cutSource c q)
    (h' : cutTarget c (map f p) = cutSource c (map f q)) :
    map f (cutCompose c p q h) = cutCompose c (map f p) (map f q) h' := by
  induction c generalizing G H with
  | bottom =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    change b = c at h
    cases h
    exact map_horizontal f p q
  | @lift n c ih =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨d, e, q⟩
    have ha : a = d := _root_.congrArg Sigma.fst h
    have hb : b = e := _root_.congrArg (fun z => z.2.1) h
    cases ha
    cases hb
    have hp : p.map (fun e => cutTarget c e) = q.map (fun e => cutSource c e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    have hp' : (p.mapAlong f.app (fun {x y} e => map (f.hom x y) e)).map (fun e => cutTarget c e) =
        (q.mapAlong f.app (fun {x y} e => map (f.hom x y) e)).map (fun e => cutSource c e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h').2)).2
    exact _root_.congrArg (pack (G := H)) (Chain.mapAlong_zipOver
      (F := fun x y => Pasting n (H.hom x y)) f.app (fun {x y} e => map (f.hom x y) e)
      (fun e => cutTarget c e) (fun e => cutSource c e)
      (fun e => cutTarget c e) (fun e => cutSource c e)
      (fun e d h => cutCompose c e d h) (fun e d h => cutCompose c e d h)
      (fun {x y} e d h j => ih (f.hom x y) e d h j) p q hp hp')

theorem map_cutUnit {n : Nat} (c : Cut n) {G H : GlobularSet.{u}} (f : GlobularSet.Map G H)
    (p : Pasting c.height G) : map f (cutUnit c p) = cutUnit c (map f p) := by
  induction c generalizing G H with
  | bottom => rfl
  | lift c ih =>
    rcases p with ⟨a, b, p⟩
    exact _root_.congrArg pack
      (Chain.mapAlong_natural _ _ _ _ _ (fun {x y} e => (ih (f.hom x y) e).symm) p).symm

theorem mapGlobular_preserves {G H : GlobularSet.{u}} (f : GlobularSet.Map G H) :
    CutOperations.Preserves (cutOperations G) (cutOperations H) (mapGlobular f) where
  compose c p q _h _h' := map_cutCompose c f p q _ _
  unit c p := map_cutUnit c f p

theorem cutSource_map {n : Nat} (c : Cut n) {G H : GlobularSet.{u}}
    (f : GlobularSet.Map G H) (p : Pasting n G) :
    cutSource c (map f p) = map f (cutSource c p) :=
  (canonical_source_eq_cutSource c (map f p)).symm.trans
    ((CutBoundary.source_map c (mapGlobular f) p).trans
      (_root_.congrArg (map f) (canonical_source_eq_cutSource c p)))

theorem cutTarget_map {n : Nat} (c : Cut n) {G H : GlobularSet.{u}}
    (f : GlobularSet.Map G H) (p : Pasting n G) :
    cutTarget c (map f p) = map f (cutTarget c p) :=
  (canonical_target_eq_cutTarget c (map f p)).symm.trans
    ((CutBoundary.target_map c (mapGlobular f) p).trans
      (_root_.congrArg (map f) (canonical_target_eq_cutTarget c p)))

/-- Relabel both factors without discarding their cut-matching equation. -/
def cutPairMap {n : Nat} (c : Cut n) {G H : GlobularSet.{u}}
    (f : GlobularSet.Map G H) (p : CutPair c G) : CutPair c H :=
  ⟨(map f p.val.1, map f p.val.2), (cutTarget_map c f p.val.1).trans
    ((_root_.congrArg (map f) p.property).trans (cutSource_map c f p.val.2).symm)⟩

/-- Compose a pair of diagrams that match along a cut. -/
noncomputable def cutPairCompose {n : Nat} (c : Cut n) {G : GlobularSet.{u}}
    (p : CutPair c G) : Pasting n G := cutCompose c p.val.1 p.val.2 p.property

theorem cutPairMap_compose {n : Nat} (c : Cut n) {G H : GlobularSet.{u}}
    (f : GlobularSet.Map G H) (p : CutPair c G) :
    map f (cutPairCompose c p) = cutPairCompose c (cutPairMap c f p) :=
  map_cutCompose c f p.val.1 p.val.2 _ _

/-- Prescribed composition lifts keep both target factors, not just their
composite. This is the induction interface for arbitrary cut dimensions. -/
def CutCompositionCartesian {n : Nat} (c : Cut n) {G H : GlobularSet.{u}}
    (f : GlobularSet.Map G H) : Prop :=
  ∀ (p : Pasting n G) (q : CutPair c H), map f p = cutPairCompose c q →
    ∃! r : CutPair c G, cutPairCompose c r = p ∧ cutPairMap c f r = q

/-- The arbitrary-cut composition interface holds for the horizontal
cut in every positive dimension, using the actual factor-pair map. -/
theorem cutCompositionCartesian_bottom {G H : GlobularSet.{u}}
    (f : GlobularSet.Map G H) (n : Nat) : CutCompositionCartesian (.bottom : Cut (n + 1)) f := by
  intro p q h
  rcases p with ⟨a, b, p⟩
  rcases q with ⟨⟨⟨c, d, q⟩, ⟨e, k, r⟩⟩, hq⟩
  change d = e at hq
  cases hq
  have ha : f.app a = c := _root_.congrArg Sigma.fst h
  have hb : f.app b = k := _root_.congrArg (fun z => z.2.1) h
  cases ha
  cases hb
  obtain ⟨⟨y, p₁, p₂⟩, ⟨hy, hp, h₁, h₂⟩, hu⟩ := horizontal_cut_cartesian f p d q r h
  let s : CutPair (.bottom : Cut (n + 1)) G := ⟨(pack p₁, pack p₂), rfl⟩
  refine ⟨s, ⟨_root_.congrArg pack hp, Subtype.ext (Prod.ext h₁ h₂)⟩, ?_⟩
  rintro ⟨⟨⟨a', y', s₁⟩, ⟨z', b', s₂⟩⟩, hs⟩ ⟨hscomp, hsmap⟩
  change y' = z' at hs
  cases hs
  have haa : a' = a := _root_.congrArg Sigma.fst hscomp
  have hbb : b' = b := _root_.congrArg (fun z => z.2.1) hscomp
  cases haa
  cases hbb
  have hl : map f (pack s₁) = pack q := _root_.congrArg (fun z => z.val.1) hsmap
  have hr : map f (pack s₂) = pack r := _root_.congrArg (fun z => z.val.2) hsmap
  have hm : f.app y' = d := _root_.congrArg (fun z => z.2.1) hl
  have happ : s₁.append s₂ = p := eq_of_heq (Chain.packed_eq_heq _ _ hscomp)
  have he := hu ⟨y', s₁, s₂⟩ ⟨hm, happ, hl, hr⟩
  have hv := _root_.congrArg Sigma.fst he
  cases hv
  have he' : (s₁, s₂) = (p₁, p₂) := eq_of_heq (Sigma.mk.inj he).2
  have hl' := _root_.congrArg Prod.fst he'
  have hr' := _root_.congrArg Prod.snd he'
  cases hl'
  cases hr'
  rfl

/-- Assemble the two factors of a lifted cut from their aligned pair chain. -/
def packCutPairChain {n : Nat} (c : Cut n) {G : GlobularSet.{u}} {a b : G.Cell 0}
    (r : Chain (fun x y => CutPair c (G.hom x y)) a b) : CutPair (.lift c) G :=
  ⟨(pack (r.map (fun p => p.val.1)), pack (r.map (fun p => p.val.2))),
    _root_.congrArg pack (cutPairChain_composable c r)⟩

theorem packCutPairChain_compose {n : Nat} (c : Cut n) {G : GlobularSet.{u}} {a b : G.Cell 0}
    (r : Chain (fun x y => CutPair c (G.hom x y)) a b) :
    cutPairCompose (.lift c) (packCutPairChain c r) = pack (r.map (fun p => cutPairCompose c p)) :=
  (cutCompose_lift_pairs c _ _ (cutPairChain_composable c r)).trans
    (_root_.congrArg (fun r => pack (r.map (fun p => cutPairCompose c p)))
      (cutPairChain_roundtrip c r))

theorem packCutPairChain_roundtrip {n : Nat} (c : Cut n) {G : GlobularSet.{u}} {a b : G.Cell 0}
    (p q : Horizontal n G a b)
    (h : p.map (fun e => cutTarget c e) = q.map (fun e => cutSource c e)) :
    packCutPairChain c (cutPairChain c p q h) =
      (⟨(pack p, pack q), _root_.congrArg pack h⟩ : CutPair (.lift c) G) :=
  Subtype.ext (Prod.ext (_root_.congrArg pack (cutPairChain_left c p q h))
    (_root_.congrArg pack (cutPairChain_right c p q h)))

theorem packCutPairChain_map {n : Nat} (c : Cut n) {G H : GlobularSet.{u}}
    (f : GlobularSet.Map G H) {a b : G.Cell 0}
    (r : Chain (fun x y => CutPair c (G.hom x y)) a b) :
    cutPairMap (.lift c) f (packCutPairChain c r) =
      packCutPairChain c (r.mapAlong f.app (fun {x y} p => cutPairMap c (f.hom x y) p)) := by
  apply Subtype.ext
  apply Prod.ext
  · exact _root_.congrArg pack (Chain.mapAlong_natural
      (E := fun x y => CutPair c (G.hom x y)) (D := fun x y => Pasting n (G.hom x y))
      (F := fun x y => CutPair c (H.hom x y)) (K := fun x y => Pasting n (H.hom x y)) f.app
        (fun p => p.val.1)
      (fun p => p.val.1) (fun {x y} p => cutPairMap c (f.hom x y) p)
      (fun {x y} p => map (f.hom x y) p) (fun p => rfl) r).symm
  · exact _root_.congrArg pack (Chain.mapAlong_natural
      (E := fun x y => CutPair c (G.hom x y)) (D := fun x y => Pasting n (G.hom x y))
      (F := fun x y => CutPair c (H.hom x y)) (K := fun x y => Pasting n (H.hom x y)) f.app
        (fun p => p.val.2)
      (fun p => p.val.2) (fun {x y} p => cutPairMap c (f.hom x y) p)
      (fun {x y} p => map (f.hom x y) p) (fun p => rfl) r).symm

theorem packCutPairChain_injective {n : Nat} (c : Cut n) {G : GlobularSet.{u}} {a b : G.Cell 0} :
    Function.Injective (packCutPairChain c (G := G) (a := a) (b := b)) := by
  intro p q h
  have hl : p.map (fun r => r.val.1) = q.map (fun r => r.val.1) :=
    eq_of_heq (Chain.packed_eq_heq _ _ (_root_.congrArg (fun r => r.val.1) h))
  have hr : p.map (fun r => r.val.2) = q.map (fun r => r.val.2) :=
    eq_of_heq (Chain.packed_eq_heq _ _ (_root_.congrArg (fun r => r.val.2) h))
  exact Chain.mapAlong_joint_injective (E := fun x y => CutPair c (G.hom x y))
    (F := fun x y => Pasting n (G.hom x y))
    (D := fun x y => Pasting n (G.hom x y)) (fun x => x) (fun x => x)
    (fun p => p.val.1) (fun p => p.val.2) (fun _ _ h _ => h)
    (fun p q h₁ h₂ => Subtype.ext (Prod.ext h₁ h₂)) p q
    ((Chain.mapAlong_identity_vertices _ p).trans
      (hl.trans (Chain.mapAlong_identity_vertices _ q).symm))
    ((Chain.mapAlong_identity_vertices _ p).trans
      (hr.trans (Chain.mapAlong_identity_vertices _ q).symm))

theorem cutPair_hom_reindex {n : Nat} (c : Cut n) {H : GlobularSet.{u}}
    {a b a' b' : H.Cell 0} (p : Pasting n (H.hom a b)) (q : CutPair c (H.hom a' b'))
    (ha : a = a') (hb : b = b') (h : HEq p (cutPairCompose c q)) :
    ∃ q' : CutPair c (H.hom a b), p = cutPairCompose c q' ∧ HEq q' q := by
  cases ha
  cases hb
  exact ⟨q, eq_of_heq h, HEq.rfl⟩

/-- Every prescribed cut factorization after relabelling lifts to actual
factors in the original globular pasting carrier. Uniqueness is separate. -/
theorem cutComposition_lift_exists {n : Nat} (c : Cut n) {G H : GlobularSet.{u}}
    (f : GlobularSet.Map G H) (p : Pasting n G) (q : CutPair c H)
    (h : map f p = cutPairCompose c q) :
    ∃ r : CutPair c G, cutPairCompose c r = p ∧ cutPairMap c f r = q := by
  induction c generalizing G H with
  | bottom => exact (cutCompositionCartesian_bottom f _ p q h).exists
  | @lift n c ih =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨⟨⟨x, y, q₁⟩, ⟨x', y', q₂⟩⟩, hq⟩
    have hx : x = x' := _root_.congrArg Sigma.fst hq
    have hy : y = y' := _root_.congrArg (fun z => z.2.1) hq
    cases hx
    cases hy
    have hq' : q₁.map (fun e => cutTarget c e) = q₂.map (fun e => cutSource c e) :=
      eq_of_heq (Chain.packed_eq_heq _ _ hq)
    let t := cutPairChain c q₁ q₂ hq'
    have hp : map f (pack p) = pack (t.map (fun e => cutPairCompose c e)) :=
      h.trans (cutCompose_lift_pairs c q₁ q₂ hq')
    have ha : f.app a = x := _root_.congrArg Sigma.fst hp
    have hb : f.app b = y := _root_.congrArg (fun z => z.2.1) hp
    have hc := Chain.packed_eq_heq _ _ hp
    obtain ⟨s, hs, hsm⟩ := Chain.lift_mapAlong_square
      (R := fun x y => CutPair c (G.hom x y))
      (F := fun x y => Pasting n (H.hom x y)) (D := fun x y => CutPair c (H.hom x y))
      f.app (fun {x y} e => map (f.hom x y) e) (fun e => cutPairCompose c e)
      (fun e => cutPairCompose c e) (fun {x y} e => cutPairMap c (f.hom x y) e) (by
        intro a b x y e d ha hb he
        obtain ⟨d', hd, hdd⟩ := cutPair_hom_reindex c _ d ha hb he
        obtain ⟨r, hr, hs⟩ := ih (f.hom a b) e d' hd
        exact ⟨r, hr, HEq.trans (heq_of_eq hs) hdd⟩) p t ha hb hc
    refine ⟨packCutPairChain c s,
      (packCutPairChain_compose c s).trans (_root_.congrArg pack hs), ?_⟩
    have hm : (⟨f.app a, f.app b, s.mapAlong f.app (fun {x y} e => cutPairMap c (f.hom x y) e)⟩ :
        Σ x y : H.Cell 0, Chain (fun x y => CutPair c (H.hom x y)) x y) = ⟨x, y, t⟩ :=
      Chain.packed_eq_of_heq _ _ ha hb hsm
    exact (packCutPairChain_map c f s).trans
      ((_root_.congrArg (fun z : Σ x y : H.Cell 0, Chain (fun x y => CutPair c (H.hom x y)) x y =>
        packCutPairChain c z.2.2) hm).trans (packCutPairChain_roundtrip c q₁ q₂ hq'))

/-- A cut factor pair is determined by its composite and its prescribed
relabelled pair. This proves uniqueness independently of chosen lifts. -/
theorem cutComposition_lift_unique {n : Nat} (c : Cut n) {G H : GlobularSet.{u}}
    (f : GlobularSet.Map G H) (p q : CutPair c G)
    (hc : cutPairCompose c p = cutPairCompose c q) (hm : cutPairMap c f p = cutPairMap c f q) :
    p = q := by
  induction c generalizing G H with
  | bottom =>
    exact (cutCompositionCartesian_bottom f _ (cutPairCompose _ q) (cutPairMap _ f q)
      (cutPairMap_compose _ f q)).unique ⟨hc, hm⟩ ⟨rfl, rfl⟩
  | @lift n c ih =>
    rcases p with ⟨⟨⟨a, b, p₁⟩, ⟨a', b', p₂⟩⟩, hp⟩
    have ha : a = a' := _root_.congrArg Sigma.fst hp
    have hb : b = b' := _root_.congrArg (fun z => z.2.1) hp
    cases ha
    cases hb
    rcases q with ⟨⟨⟨x, y, q₁⟩, ⟨x', y', q₂⟩⟩, hq⟩
    have hx : x = x' := _root_.congrArg Sigma.fst hq
    have hy : y = y' := _root_.congrArg (fun z => z.2.1) hq
    cases hx
    cases hy
    have ha : a = x := _root_.congrArg Sigma.fst hc
    have hb : b = y := _root_.congrArg (fun z => z.2.1) hc
    cases ha
    cases hb
    have hp' : p₁.map (fun e => cutTarget c e) = p₂.map (fun e => cutSource c e) :=
      eq_of_heq (Chain.packed_eq_heq _ _ hp)
    have hq' : q₁.map (fun e => cutTarget c e) = q₂.map (fun e => cutSource c e) :=
      eq_of_heq (Chain.packed_eq_heq _ _ hq)
    let r := cutPairChain c p₁ p₂ hp'
    let s := cutPairChain c q₁ q₂ hq'
    have hr := packCutPairChain_roundtrip c p₁ p₂ hp'
    have hs := packCutPairChain_roundtrip c q₁ q₂ hq'
    have heval : r.map (fun e => cutPairCompose c e) = s.map (fun e => cutPairCompose c e) :=
      eq_of_heq (Chain.packed_eq_heq _ _ ((cutCompose_lift_pairs c p₁ p₂ hp').symm.trans
        (hc.trans (cutCompose_lift_pairs c q₁ q₂ hq'))))
    have hmap : r.mapAlong (F := fun x y => CutPair c (H.hom x y)) f.app
        (fun {x y} e => cutPairMap c (f.hom x y) e) =
        s.mapAlong (F := fun x y => CutPair c (H.hom x y)) f.app
          (fun {x y} e => cutPairMap c (f.hom x y) e) := by
      apply packCutPairChain_injective c
      exact (packCutPairChain_map c f r).symm.trans
        ((_root_.congrArg (cutPairMap (.lift c) f) hr).trans
          (hm.trans ((_root_.congrArg (cutPairMap (.lift c) f) hs).symm.trans
            (packCutPairChain_map c f s))))
    have hrs : r = s := Chain.mapAlong_joint_injective
      (F := fun x y => Pasting n (G.hom x y)) (D := fun x y => CutPair c (H.hom x y))
      (fun x => x) f.app (fun p => cutPairCompose c p)
      (fun {x y} p => cutPairMap c (f.hom x y) p) (fun _ _ h _ => h)
      (fun {x y} p q h₁ h₂ => ih (f.hom x y) p q h₁ h₂) r s
      ((Chain.mapAlong_identity_vertices _ r).trans
        (heval.trans (Chain.mapAlong_identity_vertices _ s).symm)) hmap
    exact hr.symm.trans ((_root_.congrArg (packCutPairChain c) hrs).trans hs)

theorem cutComposition_cartesian {n : Nat} (c : Cut n) {G H : GlobularSet.{u}}
    (f : GlobularSet.Map G H) : CutCompositionCartesian c f := by
  intro p q h
  obtain ⟨r, hr, hs⟩ := cutComposition_lift_exists c f p q h
  refine ⟨r, ⟨hr, hs⟩, ?_⟩
  intro s ht
  exact cutComposition_lift_unique c f s r (ht.1.trans hr.symm) (ht.2.trans hs.symm)

theorem cutUnit_hom_heq {n : Nat} (c : Cut n) {H : GlobularSet.{u}}
    {a b a' b' : H.Cell 0} (p : Pasting n (H.hom a b))
    (q : Pasting c.height (H.hom a' b')) (ha : a = a') (hb : b = b')
    (h : HEq p (cutUnit c q)) : ∃ q' : Pasting c.height (H.hom a b), p = cutUnit c q' := by
  cases ha
  cases hb
  exact ⟨q, eq_of_heq h⟩

/-- Relabelling reflects the iterated-unit retraction at every cut, not
only at the horizontal boundary. The proof descends through genuine homs. -/
theorem cutUnit_retract_of_map {n : Nat} (c : Cut n) {G H : GlobularSet.{u}}
    (f : GlobularSet.Map G H) (p : Pasting n G) (q : Pasting c.height H)
    (h : map f p = cutUnit c q) : cutUnit c (cutSource c p) = p := by
  induction c generalizing G H with
  | bottom =>
    obtain ⟨a, ⟨ha, hf⟩, hu⟩ := horizontal_unit_cartesian f p q h
    rw [← ha]
    rfl
  | @lift n c ih =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨a', b', q⟩
    have ha : f.app a = a' := _root_.congrArg Sigma.fst h
    have hb : f.app b = b' := _root_.congrArg (fun z => z.2.1) h
    have hc := Chain.packed_eq_heq _ _ h
    have hr : p.map (fun e => cutUnit c (cutSource c e)) = p :=
      Chain.map_retract_of_mapAlong (F := fun x y => Pasting n (H.hom x y))
        (D := fun x y => Pasting c.height (H.hom x y)) f.app
        (fun {x y} e => map (f.hom x y) e) (fun e => cutUnit c e)
        (fun e => cutUnit c (cutSource c e)) (by
          intro x y a b e d hx hy he
          obtain ⟨d', hd⟩ := cutUnit_hom_heq c _ d hx hy he
          exact ih (f.hom x y) e d' hd) p q ha hb hc
    exact _root_.congrArg pack ((Chain.map_map _ _ p).trans hr)

/-- The naturality square of every cut unit has a unique cell lift. -/
theorem cutUnit_cartesian {n : Nat} (c : Cut n) {G H : GlobularSet.{u}}
    (f : GlobularSet.Map G H) (p : Pasting n G) (q : Pasting c.height H)
    (h : map f p = cutUnit c q) :
    ∃! r : Pasting c.height G, cutUnit c r = p ∧ map f r = q := by
  refine ⟨cutSource c p, ⟨cutUnit_retract_of_map c f p q h, ?_⟩, ?_⟩
  · exact (cutSource_map c f p).symm.trans
      ((_root_.congrArg (cutSource c) h).trans (cutSource_cutUnit c q))
  · intro r hr
    exact (cutSource_cutUnit c r).symm.trans (_root_.congrArg (cutSource c) hr.1)

/-- Convert canonical-boundary pairs to the concrete pasting presentation. -/
def cutOperationsPairToCutPair {n : Nat} (c : Cut n) {G : GlobularSet.{u}}
    (p : (cutOperations G).Pair c) : CutPair c G :=
  ⟨p.val, (canonical_target_eq_cutTarget c p.val.1).symm.trans
    (p.property.trans (canonical_source_eq_cutSource c p.val.2))⟩

/-- A pair of diagrams that match along a cut is a composable pair for `cutOperations`. -/
def cutPairToCutOperationsPair {n : Nat} (c : Cut n) {G : GlobularSet.{u}}
    (p : CutPair c G) : (cutOperations G).Pair c :=
  ⟨p.val, (canonical_target_eq_cutTarget c p.val.1).trans
    (p.property.trans (canonical_source_eq_cutSource c p.val.2).symm)⟩

/-- The proved primitive lifting results instantiate the generic interface
on every relabelling of the actual pasting globular sets. -/
theorem mapGlobular_cartesian {G H : GlobularSet.{u}} (f : GlobularSet.Map G H) :
    CutOperations.Cartesian (cutOperations G) (cutOperations H) (mapGlobular f) where
  toPreserves := mapGlobular_preserves f
  unit_lift c p q h := cutUnit_cartesian c f p q h
  compose_lift c p q h := by
    obtain ⟨r, ⟨hr, hm⟩, hu⟩ := cutComposition_cartesian c f p (cutOperationsPairToCutPair c q) h
    refine ⟨cutPairToCutOperationsPair c r,
      ⟨hr, Subtype.ext (_root_.congrArg (fun p : CutPair c H => p.val) hm)⟩, ?_⟩
    intro s hs
    have he : cutOperationsPairToCutPair c s = r := hu (cutOperationsPairToCutPair c s)
      ⟨hs.1, Subtype.ext (_root_.congrArg (fun p : (cutOperations H).Pair c => p.val) hs.2)⟩
    exact Subtype.ext (_root_.congrArg (fun p : CutPair c G => p.val) he)

theorem cutSource_at (k n : Nat) {G : GlobularSet.{u}} (p : Pasting (n + k + 1) G) :
    HEq (cutSource (Cut.at k n) p) (sourceAt k n p) := by
  induction k generalizing G with
  | zero => rcases p with ⟨a, b, p⟩; rfl
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    exact pack_heq (Cut.height_at k n) _ _
      (Chain.map_heq (by rw [Cut.height_at]) _ _ (fun e => ih e) p)

theorem cutTarget_at (k n : Nat) {G : GlobularSet.{u}} (p : Pasting (n + k + 1) G) :
    HEq (cutTarget (Cut.at k n) p) (targetAt k n p) := by
  induction k generalizing G with
  | zero => rcases p with ⟨a, b, p⟩; rfl
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    exact pack_heq (Cut.height_at k n) _ _
      (Chain.map_heq (by rw [Cut.height_at]) _ _ (fun e => ih e) p)

theorem cutCompose_at (k n : Nat) {G : GlobularSet.{u}} (p q : Pasting (n + k + 1) G)
    (h : cutTarget (Cut.at k n) p = cutSource (Cut.at k n) q)
    (h' : targetAt k n p = sourceAt k n q) :
    cutCompose (Cut.at k n) p q h = composeAt k n p q h' := by
  induction k generalizing G with
  | zero =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    change b = c at h
    cases h
    rfl
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    have ha : a = c := _root_.congrArg Sigma.fst h
    have hb : b = d := _root_.congrArg (fun z => z.2.1) h
    cases ha
    cases hb
    have hp : p.map (fun e => cutTarget (Cut.at k n) e) =
      q.map (fun e => cutSource (Cut.at k n) e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    have hp' : p.map (fun e => targetAt k n e) = q.map (fun e => sourceAt k n e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h').2)).2
    exact _root_.congrArg pack (Chain.zipOver_congr _ _ _ _ _ _ (fun e d h j => ih e d h j)
      p q hp hp')

theorem cutCompose_at_eq (k n : Nat) {G : GlobularSet.{u}} (p q : Pasting (n + k + 1) G)
    (h : cutTarget (Cut.at k n) p = cutSource (Cut.at k n) q) :
    cutCompose (Cut.at k n) p q h = composeAt k n p q
      (eq_of_heq ((cutTarget_at k n p).symm.trans ((heq_of_eq h).trans (cutSource_at k n q)))) :=
  cutCompose_at k n p q h _

/-- Strict order of two lower boundaries of the same dimension. -/
inductive Cut.Below : {n : Nat} → Cut n → Cut n → Prop where
  | bottom {n : Nat} (c : Cut n) : Below .bottom (.lift c)
  | lift {n : Nat} {c d : Cut n} : Below c d → Below (.lift c) (.lift d)

/-- Restrict a lower composition axis to the dimension of a higher cut. -/
def Cut.restrict : {n : Nat} → (c d : Cut n) → Below c d → Cut d.height
  | _, .bottom, .bottom, h => nomatch h
  | _, .bottom, .lift _, _ => .bottom
  | _, .lift _, .bottom, h => nomatch h
  | _, .lift c, .lift d, h => .lift (restrict c d (by cases h; assumption))

/-- The lower of two cuts, as a cut of the boundary at the higher one. -/
abbrev Cut.Below.restrict {n : Nat} {c d : Cut n} (h : Below c d) : Cut d.height :=
    Cut.restrict c d h

theorem Cut.Below.restrict_height {n : Nat} {c d : Cut n} (h : Below c d) :
    h.restrict.height = c.height := by
  induction h with
  | bottom => rfl
  | lift h ih => exact _root_.congrArg Nat.succ ih

theorem Cut.height_lt {n : Nat} (c : Cut n) : c.height < n := by
  induction c with
  | bottom => exact Nat.zero_lt_succ _
  | lift c ih => exact Nat.succ_lt_succ ih

/-- Every ordinary index `k < n` determines one composition axis. -/
def Cut.ofFin : {n : Nat} → Fin n → Cut n
  | 0, k => Fin.elim0 k
  | _ + 1, ⟨0, _⟩ => .bottom
  | _ + 1, ⟨k + 1, h⟩ => .lift (ofFin ⟨k, Nat.lt_of_succ_lt_succ h⟩)

theorem Cut.height_ofFin {n : Nat} (k : Fin n) : (ofFin k).height = k.val := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    rcases k with ⟨k, h⟩
    cases k with
    | zero => rfl
    | succ k => exact _root_.congrArg Nat.succ (ih ⟨k, Nat.lt_of_succ_lt_succ h⟩)

theorem Cut.height_injective {n : Nat} : Function.Injective (@height n) := by
  intro c
  induction c with
  | bottom =>
    intro d h
    cases d with
    | bottom => rfl
    | lift d => exact False.elim (Nat.noConfusion h)
  | lift c ih =>
    intro d h
    cases d with
    | bottom => exact False.elim (Nat.noConfusion h)
    | lift d => exact _root_.congrArg Cut.lift (ih (Nat.succ.inj h))

/-- The structural axes are exactly the standard indices, without missing
or duplicate lower-dimensional compositions. -/
def Cut.finEquiv (n : Nat) : Cut n ≃ Fin n where
  toFun c := ⟨c.height, c.height_lt⟩
  invFun := ofFin
  left_inv c := height_injective (height_ofFin ⟨c.height, c.height_lt⟩)
  right_inv k := Fin.ext (height_ofFin k)

/-- Preserve an axis while increasing the dimension of its cells. -/
def Cut.up : {n : Nat} → Cut n → Cut (n + 1)
  | _, .bottom => .bottom
  | _, .lift c => .lift c.up

theorem Cut.raise_up {n : Nat} (c : Cut n) : Raise c c.up := by
  induction c with
  | bottom => exact .bottom
  | lift c ih => exact .lift ih

theorem Cut.height_up {n : Nat} (c : Cut n) : c.up.height = c.height :=
  c.raise_up.height_eq.symm

/-- The highest cut: composition along the adjacent boundary. -/
def Cut.top : (n : Nat) → Cut (n + 1)
  | 0 => .bottom
  | n + 1 => .lift (top n)

theorem Cut.height_top (n : Nat) : (top n).height = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact _root_.congrArg Nat.succ ih

theorem Cut.raise_iff_height {n : Nat} (c : Cut n) (d : Cut (n + 1)) :
    Raise c d ↔ c.height = d.height := by
  refine ⟨Raise.height_eq, fun h => ?_⟩
  have hd : c.up = d := height_injective (c.height_up.trans h)
  exact hd ▸ c.raise_up

theorem CutBoundary.source_top (G : GlobularSet.{u}) {n : Nat}
    (p : G.Cell (n + 1)) : HEq (source (Cut.top n) G p) (G.source p) := by
  induction n generalizing G with
  | zero => rfl
  | succ n ih => exact ih G.shift p

theorem CutBoundary.target_top (G : GlobularSet.{u}) {n : Nat}
    (p : G.Cell (n + 1)) : HEq (target (Cut.top n) G p) (G.target p) := by
  induction n generalizing G with
  | zero => rfl
  | succ n ih => exact ih G.shift p

/-- Dimension transport for existing globular cells; no cells are adjoined. -/
def CutBoundary.castCell (G : GlobularSet.{u}) {n m : Nat} (h : n = m)
    (p : G.Cell n) : G.Cell m := h ▸ p

theorem CutBoundary.castCell_heq (G : GlobularSet.{u}) {n m : Nat} (h : n = m)
    (p : G.Cell n) : HEq (castCell G h p) p := by cases h; rfl

theorem CutBoundary.map_castCell {G H : GlobularSet.{u}} (f : GlobularSet.Map G H)
    {n m : Nat} (h : n = m) (p : G.Cell n) :
    f.app (castCell G h p) = castCell H h (f.app p) := by cases h; rfl

theorem CutBoundary.source_heq (G : GlobularSet.{u}) {n m : Nat} (h : n = m)
    (c : Cut n) (d : Cut m) (hc : c.height = d.height)
    (p : G.Cell n) (q : G.Cell m) (hp : HEq p q) :
    HEq (source c G p) (source d G q) := by
  cases h
  cases Cut.height_injective hc
  cases eq_of_heq hp
  rfl

theorem CutBoundary.target_heq (G : GlobularSet.{u}) {n m : Nat} (h : n = m)
    (c : Cut n) (d : Cut m) (hc : c.height = d.height)
    (p : G.Cell n) (q : G.Cell m) (hp : HEq p q) :
    HEq (target c G p) (target d G q) := by
  cases h
  cases Cut.height_injective hc
  cases eq_of_heq hp
  rfl

theorem CutBoundary.source_up_source (G : GlobularSet.{u}) {n : Nat} (c : Cut n)
    (p : G.Cell (n + 1)) : HEq (source c G (G.source p)) (source c.up G p) := by
  induction c generalizing G with
  | bottom => rfl
  | lift c ih => exact ih G.shift p

theorem CutBoundary.target_up_target (G : GlobularSet.{u}) {n : Nat} (c : Cut n)
    (p : G.Cell (n + 1)) : HEq (target c G (G.target p)) (target c.up G p) := by
  induction c generalizing G with
  | bottom => rfl
  | lift c ih => exact ih G.shift p

theorem CutBoundary.source_up_target (G : GlobularSet.{u}) {n : Nat} (c : Cut n)
    (p : G.Cell (n + 1)) : HEq (source c G (G.target p)) (source c.up G p) := by
  induction c generalizing G with
  | bottom => exact heq_of_eq (G.sourceZero_globular p).symm
  | lift c ih => exact ih G.shift p

theorem CutBoundary.target_up_source (G : GlobularSet.{u}) {n : Nat} (c : Cut n)
    (p : G.Cell (n + 1)) : HEq (target c G (G.source p)) (target c.up G p) := by
  induction c generalizing G with
  | bottom => exact heq_of_eq (G.targetZero_globular p)
  | lift c ih => exact ih G.shift p

theorem CutBoundary.source_matching (G : GlobularSet.{u}) {n : Nat} (c : Cut n)
    (p q : G.Cell (n + 1)) (h : target c.up G p = source c.up G q) :
    target c G (G.source p) = source c G (G.source q) :=
  eq_of_heq ((target_up_source G c p).trans
    ((heq_of_eq h).trans (source_up_source G c q).symm))

theorem CutBoundary.target_matching (G : GlobularSet.{u}) {n : Nat} (c : Cut n)
    (p q : G.Cell (n + 1)) (h : target c.up G p = source c.up G q) :
    target c G (G.target p) = source c G (G.target q) :=
  eq_of_heq ((target_up_target G c p).trans
    ((heq_of_eq h).trans (source_up_target G c q).symm))

/-- Raise cell dimension any number of times without changing the axis. -/
def Cut.upIter {n : Nat} : (k : Nat) → Cut n → Cut (n + k)
  | 0, c => c
  | k + 1, c => (c.upIter k).up

theorem Cut.height_upIter {n : Nat} (c : Cut n) (k : Nat) :
    (c.upIter k).height = c.height := by
  induction k with
  | zero => rfl
  | succ k ih => exact (c.upIter k).height_up.trans ih

theorem CutBoundary.sourceIter_matching (G : GlobularSet.{u}) {n : Nat} (c : Cut n)
    (k : Nat) (p q : G.Cell (n + k))
    (h : target (c.upIter k) G p = source (c.upIter k) G q) :
    target c G (G.sourceIter k p) = source c G (G.sourceIter k q) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (G.source p) (G.source q) (source_matching G (c.upIter k) p q h)

theorem CutBoundary.targetIter_matching (G : GlobularSet.{u}) {n : Nat} (c : Cut n)
    (k : Nat) (p q : G.Cell (n + k))
    (h : target (c.upIter k) G p = source (c.upIter k) G q) :
    target c G (G.targetIter k p) = source c G (G.targetIter k q) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (G.target p) (G.target q) (target_matching G (c.upIter k) p q h)

/-- Structural cut source is exactly repeated adjacent source, at every
ordinary numerical boundary dimension. -/
theorem CutBoundary.source_eq_sourceIter (G : GlobularSet.{u}) {n : Nat} (k : Nat)
    (c : Cut (n + k + 1)) (h : c.height = n) (p : G.Cell (n + k + 1)) :
    HEq (source c G p) (G.sourceIter (k + 1) p) := by
  induction k with
  | zero =>
    have hc : c = Cut.top n := Cut.height_injective (h.trans (Cut.height_top n).symm)
    cases hc
    exact source_top G p
  | succ k ih =>
    let d : Cut (n + k + 1) := Cut.ofFin ⟨n, by omega⟩
    have hd : d.height = n := Cut.height_ofFin _
    exact (source_heq G rfl c d.up (h.trans (d.height_up.trans hd).symm) p p HEq.rfl).trans
      ((source_up_source G d p).symm.trans (ih d hd (G.source p)))

theorem CutBoundary.target_eq_targetIter (G : GlobularSet.{u}) {n : Nat} (k : Nat)
    (c : Cut (n + k + 1)) (h : c.height = n) (p : G.Cell (n + k + 1)) :
    HEq (target c G p) (G.targetIter (k + 1) p) := by
  induction k with
  | zero =>
    have hc : c = Cut.top n := Cut.height_injective (h.trans (Cut.height_top n).symm)
    cases hc
    exact target_top G p
  | succ k ih =>
    let d : Cut (n + k + 1) := Cut.ofFin ⟨n, by omega⟩
    have hd : d.height = n := Cut.height_ofFin _
    exact (target_heq G rfl c d.up (h.trans (d.height_up.trans hd).symm) p p HEq.rfl).trans
      ((target_up_target G d p).symm.trans (ih d hd (G.target p)))

theorem Cut.below_iff_height {n : Nat} (c d : Cut n) : Below c d ↔ c.height < d.height := by
  constructor
  · intro h
    induction h with
    | bottom => exact Nat.zero_lt_succ _
    | lift h ih => exact Nat.succ_lt_succ ih
  · intro h
    induction c with
    | bottom =>
      cases d with
      | bottom => exact False.elim (Nat.lt_irrefl 0 h)
      | lift d => exact .bottom d
    | lift c ih =>
      cases d with
      | bottom => exact False.elim (Nat.not_lt_zero _ h)
      | lift d => exact .lift (ih d (Nat.lt_of_succ_lt_succ h))

/-- The four inner composability equations imply both outer equations,
for every pair of strictly ordered boundary dimensions. -/
theorem cutGrid_composable {n : Nat} {c d : Cut n} (below : Cut.Below c d)
    {G : GlobularSet.{u}} (p q r s : Pasting n G)
    (hpq : cutTarget c p = cutSource c q) (hrs : cutTarget c r = cutSource c s)
    (hpr : cutTarget d p = cutSource d r) (hqs : cutTarget d q = cutSource d s) :
    cutTarget d (cutCompose c p q hpq) = cutSource d (cutCompose c r s hrs) ∧
      cutTarget c (cutCompose d p r hpr) = cutSource c (cutCompose d q s hqs) := by
  induction below generalizing G with
  | bottom d =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, e, q⟩
    rcases r with ⟨f, g, r⟩
    rcases s with ⟨i, j, s⟩
    change b = c at hpq
    change g = i at hrs
    cases hpq
    cases hrs
    have ha : a = f := _root_.congrArg Sigma.fst hpr
    have hb : b = g := _root_.congrArg (fun z => z.2.1) hpr
    cases ha
    cases hb
    have he : e = j := _root_.congrArg (fun z => z.2.1) hqs
    cases he
    have hp : p.map (fun e => cutTarget d e) = r.map (fun e => cutSource d e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hpr).2)).2
    have hq : q.map (fun e => cutTarget d e) = s.map (fun e => cutSource d e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hqs).2)).2
    exact ⟨_root_.congrArg pack ((Chain.map_append _ p q).trans
      ((_root_.congrArg₂ Chain.append hp hq).trans (Chain.map_append _ r s).symm)), rfl⟩
  | @lift n c d below ih =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨e, f, q⟩
    rcases r with ⟨g, i, r⟩
    rcases s with ⟨j, k, s⟩
    have ha : a = e := _root_.congrArg Sigma.fst hpq
    have hb : b = f := _root_.congrArg (fun z => z.2.1) hpq
    have hc : a = g := _root_.congrArg Sigma.fst hpr
    have hd : b = i := _root_.congrArg (fun z => z.2.1) hpr
    have he : g = j := _root_.congrArg Sigma.fst hrs
    have hf : i = k := _root_.congrArg (fun z => z.2.1) hrs
    cases ha
    cases hb
    cases hc
    cases hd
    cases he
    cases hf
    have hpq' : p.map (fun e => cutTarget c e) = q.map (fun e => cutSource c e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hpq).2)).2
    have hrs' : r.map (fun e => cutTarget c e) = s.map (fun e => cutSource c e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hrs).2)).2
    have hpr' : p.map (fun e => cutTarget d e) = r.map (fun e => cutSource d e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hpr).2)).2
    have hqs' : q.map (fun e => cutTarget d e) = s.map (fun e => cutSource d e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hqs).2)).2
    have hg := Chain.zipOver_grid
      (fun e => cutTarget c e) (fun e => cutSource c e)
      (fun e => cutTarget d e) (fun e => cutSource d e)
      (fun e f h => cutCompose c e f h) (fun e f h => cutCompose d e f h)
      (fun e f g h a b c d => ih e f g h a b c d) p q r s hpq' hrs' hpr' hqs'
    exact ⟨_root_.congrArg pack hg.1, _root_.congrArg pack hg.2⟩

/-- All-dimensional interchange, for any strictly ordered pair of cuts.
The six equalities specify the four inner and two outer composites. -/
theorem cutCompose_interchange {n : Nat} {c d : Cut n} (below : Cut.Below c d)
    {G : GlobularSet.{u}} (p q r s : Pasting n G)
    (hpq : cutTarget c p = cutSource c q) (hrs : cutTarget c r = cutSource c s)
    (hpr : cutTarget d p = cutSource d r) (hqs : cutTarget d q = cutSource d s)
    (hrow : cutTarget d (cutCompose c p q hpq) = cutSource d (cutCompose c r s hrs))
    (hcol : cutTarget c (cutCompose d p r hpr) = cutSource c (cutCompose d q s hqs)) :
    cutCompose d (cutCompose c p q hpq) (cutCompose c r s hrs) hrow =
      cutCompose c (cutCompose d p r hpr) (cutCompose d q s hqs) hcol := by
  induction below generalizing G with
  | bottom d =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, e, q⟩
    rcases r with ⟨f, g, r⟩
    rcases s with ⟨i, j, s⟩
    change b = c at hpq
    change g = i at hrs
    cases hpq
    cases hrs
    have ha : a = f := _root_.congrArg Sigma.fst hpr
    have hb : b = g := _root_.congrArg (fun z => z.2.1) hpr
    cases ha
    cases hb
    have he : e = j := _root_.congrArg (fun z => z.2.1) hqs
    cases he
    have hp : p.map (fun e => cutTarget d e) = r.map (fun e => cutSource d e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hpr).2)).2
    have hq : q.map (fun e => cutTarget d e) = s.map (fun e => cutSource d e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hqs).2)).2
    exact _root_.congrArg pack (Chain.zipOver_append _ _ _ p r hp q s hq)
  | @lift n c d below ih =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨e, f, q⟩
    rcases r with ⟨g, i, r⟩
    rcases s with ⟨j, k, s⟩
    have ha : a = e := _root_.congrArg Sigma.fst hpq
    have hb : b = f := _root_.congrArg (fun z => z.2.1) hpq
    have hc : a = g := _root_.congrArg Sigma.fst hpr
    have hd : b = i := _root_.congrArg (fun z => z.2.1) hpr
    have he : g = j := _root_.congrArg Sigma.fst hrs
    have hf : i = k := _root_.congrArg (fun z => z.2.1) hrs
    cases ha
    cases hb
    cases hc
    cases hd
    cases he
    cases hf
    have hpq' : p.map (fun e => cutTarget c e) = q.map (fun e => cutSource c e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hpq).2)).2
    have hrs' : r.map (fun e => cutTarget c e) = s.map (fun e => cutSource c e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hrs).2)).2
    have hpr' : p.map (fun e => cutTarget d e) = r.map (fun e => cutSource d e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hpr).2)).2
    have hqs' : q.map (fun e => cutTarget d e) = s.map (fun e => cutSource d e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hqs).2)).2
    have hrow' : (Chain.zipOver (fun e => cutTarget c e) (fun e => cutSource c e)
        (fun e f h => cutCompose c e f h) p q hpq').map (fun e => cutTarget d e) =
      (Chain.zipOver (fun e => cutTarget c e) (fun e => cutSource c e)
        (fun e f h => cutCompose c e f h) r s hrs').map (fun e => cutSource d e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hrow).2)).2
    have hcol' : (Chain.zipOver (fun e => cutTarget d e) (fun e => cutSource d e)
        (fun e f h => cutCompose d e f h) p r hpr').map (fun e => cutTarget c e) =
      (Chain.zipOver (fun e => cutTarget d e) (fun e => cutSource d e)
        (fun e f h => cutCompose d e f h) q s hqs').map (fun e => cutSource c e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hcol).2)).2
    exact _root_.congrArg pack (Chain.zipOver_interchange
      (fun e => cutTarget c e) (fun e => cutSource c e)
      (fun e => cutTarget d e) (fun e => cutSource d e)
      (fun e f h => cutCompose c e f h) (fun e f h => cutCompose d e f h)
      (fun e f g h a b c d r s => ih e f g h a b c d r s) p q r s hpq' hrs' hpr' hqs' hrow' hcol')

/-- Interchange on a composable grid, with both outer composites justified
by the four supplied inner composability equations. -/
theorem cutCompose_interchange_grid {n : Nat} {c d : Cut n} (below : Cut.Below c d)
    {G : GlobularSet.{u}} (p q r s : Pasting n G)
    (hpq : cutTarget c p = cutSource c q) (hrs : cutTarget c r = cutSource c s)
    (hpr : cutTarget d p = cutSource d r) (hqs : cutTarget d q = cutSource d s) :
    cutCompose d (cutCompose c p q hpq) (cutCompose c r s hrs)
      (cutGrid_composable below p q r s hpq hrs hpr hqs).1 =
    cutCompose c (cutCompose d p r hpr) (cutCompose d q s hqs)
      (cutGrid_composable below p q r s hpq hrs hpr hqs).2 :=
  cutCompose_interchange below p q r s hpq hrs hpr hqs _ _

/-- Interchange of the actual cut operations, with explicit matching for
the four inner and two outer composites. -/
def CutOperations.Interchange {G : GlobularSet.{u}} (C : CutOperations G) : Prop :=
  ∀ {n} {c d : Cut n} (_ : Cut.Below c d) (p q r s : G.Cell n) hpq hrs hpr hqs hrow hcol,
    C.compose d (C.compose c p q hpq) (C.compose c r s hrs) hrow =
      C.compose c (C.compose d p r hpr) (C.compose d q s hqs) hcol

theorem CutOperations.Interchange.hom {G : GlobularSet.{u}} {C : CutOperations G}
    (I : C.Interchange) (a b : G.Cell 0) : (C.hom a b).Interchange := by
  intro n c d below p q r s hpq hrs hpr hqs hrow hcol
  exact Subtype.ext (I below.lift p.val q.val r.val s.val _ _ _ _ _ _)

theorem cutOperations_interchange (G : GlobularSet.{u}) : (cutOperations G).Interchange := by
  intro n c d below p q r s hpq hrs hpr hqs hrow hcol
  exact cutCompose_interchange below p q r s _ _ _ _ _ _

/-- A lower-cut identity is idempotent under composition at a higher cut.
This law is needed for the empty-chain case of higher-cut fold preservation. -/
def CutOperations.UnitIdempotent {G : GlobularSet.{u}} (C : CutOperations G) : Prop :=
  ∀ {n} {c d : Cut n} (_ : Cut.Below c d) (p : G.Cell c.height) h,
    C.compose d (C.unit c p) (C.unit c p) h = C.unit c p

theorem CutOperations.UnitIdempotent.hom {G : GlobularSet.{u}} {C : CutOperations G}
    (U : C.UnitIdempotent) (a b : G.Cell 0) : (C.hom a b).UnitIdempotent := by
  intro n c d below p h
  exact Subtype.ext (U below.lift p.val _)

theorem cutCompose_unit_idempotent {n : Nat} {c d : Cut n} (below : Cut.Below c d)
    {G : GlobularSet.{u}} (p : Pasting c.height G)
    (h : cutTarget d (cutUnit c p) = cutSource d (cutUnit c p)) :
    cutCompose d (cutUnit c p) (cutUnit c p) h = cutUnit c p := by
  induction below generalizing G with
  | bottom d => rfl
  | @lift n c d below ih =>
    rcases p with ⟨a, b, p⟩
    have hp : (p.map (fun e => cutUnit c e)).map (fun e => cutTarget d e) =
        (p.map (fun e => cutUnit c e)).map (fun e => cutSource d e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    induction p with
    | nil => rfl
    | @cons x z y e p ihp =>
      have hc := hp
      simp only [Chain.map] at hc
      injection hc with hx hz hy he ht
      exact _root_.congrArg pack (_root_.congrArg₂ Chain.cons (ih e he)
        (by
          have hh := ihp (_root_.congrArg pack ht) ht
          exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hh).2)).2))

theorem cutOperations_unitIdempotent (G : GlobularSet.{u}) : (cutOperations G).UnitIdempotent := by
  intro n c d below p h
  exact cutCompose_unit_idempotent below p _

/-- Identities at a higher cut preserve lower composition and lower
identities. These are explicit laws, not consequences of boundaries alone. -/
structure CutOperations.UnitCompatible {G : GlobularSet.{u}} (C : CutOperations G) : Prop where
  compose : ∀ {n} {c d : Cut n} (w : Cut.Below c d) (p q : G.Cell d.height) h h',
    C.unit d (C.compose w.restrict p q h) = C.compose c (C.unit d p) (C.unit d q) h'
  unit : ∀ {n} {c d : Cut n} (w : Cut.Below c d)
    (p : G.Cell w.restrict.height) (q : G.Cell c.height), HEq p q → C.unit d (C.unit w.restrict p) =
      C.unit c q

theorem CutOperations.UnitCompatible.hom {G : GlobularSet.{u}} {C : CutOperations G}
    (U : C.UnitCompatible) (a b : G.Cell 0) : (C.hom a b).UnitCompatible where
  compose w p q _h _h' := Subtype.ext (U.compose w.lift p.val q.val _ _)
  unit w p q hpq := Subtype.ext (U.unit w.lift p.val q.val (hom_val_heq p q w.restrict_height hpq))

theorem cutUnit_compose {n : Nat} {c d : Cut n} (w : Cut.Below c d) {G : GlobularSet.{u}}
    (p q : Pasting d.height G) (h : cutTarget w.restrict p = cutSource w.restrict q)
    (h' : cutTarget c (cutUnit d p) = cutSource c (cutUnit d q)) :
    cutUnit d (cutCompose w.restrict p q h) = cutCompose c (cutUnit d p) (cutUnit d q) h' := by
  induction w generalizing G with
  | bottom d =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    change b = c at h
    cases h
    exact _root_.congrArg pack (Chain.map_append _ p q)
  | @lift n c d w ih =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨e, f, q⟩
    have ha : a = e := _root_.congrArg Sigma.fst h
    have hb : b = f := _root_.congrArg (fun z => z.2.1) h
    cases ha
    cases hb
    have hp : p.map (fun e => cutTarget w.restrict e) = q.map (fun e => cutSource w.restrict e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    have hp' : (p.map (fun e => cutUnit d e)).map (fun e => cutTarget c e) =
        (q.map (fun e => cutUnit d e)).map (fun e => cutSource c e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h').2)).2
    exact _root_.congrArg pack (Chain.map_zipOver _ _ _ _ _ _ _ (fun e f he hf => ih e f he hf)
      p q hp hp')

theorem cutUnit_unit_reindex {n : Nat} {c d : Cut n} (w : Cut.Below c d) {G : GlobularSet.{u}}
    (p : Pasting w.restrict.height G) :
    cutUnit d (cutUnit w.restrict p) = cutUnit c (reindex w.restrict_height p) := by
  induction w generalizing G with
  | bottom d => rfl
  | @lift n c d w ih =>
    rcases p with ⟨a, b, p⟩
    have hr := _root_.congrArg (fun z : Pasting (c.height + 1) G => cutUnit (.lift c) z)
      (reindex_pack w.restrict_height p)
    refine Eq.trans ?_ hr.symm
    change pack ((p.map (fun e => cutUnit w.restrict e)).map (fun e => cutUnit d e)) =
      pack ((p.map (fun e => reindex w.restrict_height e)).map (fun e => cutUnit c e))
    exact _root_.congrArg pack ((Chain.map_map _ _ p).trans
      ((Chain.map_congr _ _ (fun e => ih e) p).trans (Chain.map_map _ _ p).symm))

theorem cutOperations_unitCompatible (G : GlobularSet.{u}) : (cutOperations G).UnitCompatible where
  compose w p q h h' := cutUnit_compose w p q _ _
  unit w p q hpq := by
    have hq : reindex w.restrict_height p = q :=
      eq_of_heq ((reindex_heq w.restrict_height p).trans hpq)
    exact (cutUnit_unit_reindex w p).trans (_root_.congrArg (fun z => cutUnit _ z) hq)

/-- Horizontal operations used to evaluate chains. Boundary preservation is
part of the data; associativity is not silently assumed by the evaluator. -/
structure HorizontalComposition (H : GlobularSet.{u}) where
  unit : (n : Nat) → (a : H.Cell 0) → (H.hom a a).Cell n
  mul : {n : Nat} → {a b c : H.Cell 0} →
    (H.hom a b).Cell n → (H.hom b c).Cell n → (H.hom a c).Cell n
  source_unit : ∀ n a, (H.hom a a).source (unit (n + 1) a) = unit n a
  target_unit : ∀ n a, (H.hom a a).target (unit (n + 1) a) = unit n a
  source_mul : ∀ {n a b c} (p : (H.hom a b).Cell (n + 1)) (q : (H.hom b c).Cell (n + 1)),
    (H.hom a c).source (mul p q) = mul ((H.hom a b).source p) ((H.hom b c).source q)
  target_mul : ∀ {n a b c} (p : (H.hom a b).Cell (n + 1)) (q : (H.hom b c).Cell (n + 1)),
    (H.hom a c).target (mul p q) = mul ((H.hom a b).target p) ((H.hom b c).target q)

/-- The unit loop at an object, for composition along objects. -/
def CutOperations.horizontalUnit {H : GlobularSet.{u}} (C : CutOperations H)
    (n : Nat) (a : H.Cell 0) : (H.hom a a).Cell n :=
  ⟨C.unit (.bottom : Cut (n + 1)) a,
    C.source_unit (.bottom : Cut (n + 1)) a, C.target_unit (.bottom : Cut (n + 1)) a⟩

/-- Composition along objects, on hom sets. -/
def CutOperations.horizontalMul {H : GlobularSet.{u}} (C : CutOperations H)
    {n : Nat} {a b c : H.Cell 0} (p : (H.hom a b).Cell n) (q : (H.hom b c).Cell n) :
    (H.hom a c).Cell n :=
  ⟨C.compose (.bottom : Cut (n + 1)) p.val q.val (p.property.2.trans q.property.1.symm),
    (C.source_compose (.bottom : Cut (n + 1)) p.val q.val _).trans p.property.1,
    (C.target_compose (.bottom : Cut (n + 1)) p.val q.val _).trans q.property.2⟩

/-- Primitive cartesianness recovers a horizontal intermediate object and
both fixed-endpoint factors. Relabelling equalities retain their raw cells. -/
theorem CutOperations.Cartesian.horizontal_factor_lift {G H : GlobularSet.{u}}
    {C : CutOperations G} {D : CutOperations H} {f : GlobularSet.Map G H}
    (K : CutOperations.Cartesian C D f) {n : Nat} (a b : G.Cell 0)
    (p : (G.hom a b).Cell n) (c : H.Cell 0)
    (q : (H.hom (f.app a) c).Cell n) (r : (H.hom c (f.app b)).Cell n)
    (h : f.app p.val = (D.horizontalMul q r).val) :
    ∃! s : Σ y : G.Cell 0, (G.hom a y).Cell n × (G.hom y b).Cell n,
      f.app s.1 = c ∧ C.horizontalMul s.2.1 s.2.2 = p ∧
      f.app s.2.1.val = q.val ∧ f.app s.2.2.val = r.val := by
  let qr : D.Pair (.bottom : Cut (n + 1)) := ⟨(q.val, r.val), q.property.2.trans r.property.1.symm⟩
  obtain ⟨s, ⟨hs, hf⟩, hu⟩ := K.compose_lift (.bottom : Cut (n + 1)) p.val qr h
  have h₁ : f.app s.val.1 = q.val :=
    _root_.congrArg (fun z : D.Pair (.bottom : Cut (n + 1)) => z.val.1) hf
  have h₂ : f.app s.val.2 = r.val :=
    _root_.congrArg (fun z : D.Pair (.bottom : Cut (n + 1)) => z.val.2) hf
  have ha : G.sourceZero s.val.1 = a :=
    (C.source_compose .bottom s.val.1 s.val.2 s.property).symm.trans
      ((_root_.congrArg G.sourceZero hs).trans p.property.1)
  have hb : G.targetZero s.val.2 = b :=
    (C.target_compose .bottom s.val.1 s.val.2 s.property).symm.trans
      ((_root_.congrArg G.targetZero hs).trans p.property.2)
  let y := G.targetZero s.val.1
  let s₁ : (G.hom a y).Cell n := ⟨s.val.1, ha, rfl⟩
  let s₂ : (G.hom y b).Cell n := ⟨s.val.2, s.property.symm, hb⟩
  have hy : f.app y = c := (f.targetZero s.val.1).symm.trans
    ((_root_.congrArg H.targetZero h₁).trans q.property.2)
  refine ⟨⟨y, s₁, s₂⟩, ⟨hy, Subtype.ext hs, h₁, h₂⟩, ?_⟩
  rintro ⟨z, t₁, t₂⟩ ⟨hz, ht, ht₁, ht₂⟩
  let t : C.Pair (.bottom : Cut (n + 1)) :=
    ⟨(t₁.val, t₂.val), t₁.property.2.trans t₂.property.1.symm⟩
  have he : t = s := hu t ⟨_root_.congrArg Subtype.val ht, Subtype.ext (Prod.ext ht₁ ht₂)⟩
  have he₁ : t₁.val = s.val.1 :=
    _root_.congrArg (fun z : C.Pair (.bottom : Cut (n + 1)) => z.val.1) he
  have he₂ : t₂.val = s.val.2 :=
    _root_.congrArg (fun z : C.Pair (.bottom : Cut (n + 1)) => z.val.2) he
  have hzy : z = y := t₁.property.2.symm.trans (_root_.congrArg G.targetZero he₁)
  cases hzy
  exact _root_.congrArg (fun z => (⟨y, z⟩ : Σ y : G.Cell 0,
    (G.hom a y).Cell n × (G.hom y b).Cell n))
    (Prod.ext (Subtype.ext he₁) (Subtype.ext he₂))

/-- The empty-fold lifting case determines both original endpoints and
the actual unit cell, rather than assuming they already coincide. -/
theorem CutOperations.Cartesian.horizontal_unit_lift {G H : GlobularSet.{u}}
    {C : CutOperations G} {D : CutOperations H} {f : GlobularSet.Map G H}
    (K : CutOperations.Cartesian C D f) {n : Nat} (a b : G.Cell 0)
    (p : (G.hom a b).Cell n) (c : H.Cell 0)
    (h : f.app p.val = (D.horizontalUnit n c).val) :
    a = b ∧ (C.horizontalUnit n a).val = p.val ∧ f.app a = c := by
  obtain ⟨r, ⟨hr, hf⟩, hu⟩ := K.unit_lift (.bottom : Cut (n + 1)) p.val c h
  have ha : r = a := (C.source_unit (.bottom : Cut (n + 1)) r).symm.trans
    ((_root_.congrArg G.sourceZero hr).trans p.property.1)
  have hb : r = b := (C.target_unit (.bottom : Cut (n + 1)) r).symm.trans
    ((_root_.congrArg G.targetZero hr).trans p.property.2)
  exact ⟨ha.symm.trans hb, (_root_.congrArg (C.unit (.bottom : Cut (n + 1))) ha.symm).trans hr,
    (_root_.congrArg f.app ha.symm).trans hf⟩

/-- Compatible cut operations give the horizontal operations used by the
evaluator, on the genuine hom fibres of the same globular set. -/
def CutOperations.horizontal {H : GlobularSet.{u}} (C : CutOperations H) (L : C.Compatible) :
    HorizontalComposition H where
  unit := C.horizontalUnit
  mul := C.horizontalMul
  source_unit n a := Subtype.ext (L.source_unit (Cut.Raise.bottom (n := n)) a a (HEq.rfl))
  target_unit n a := Subtype.ext (L.target_unit (Cut.Raise.bottom (n := n)) a a (HEq.rfl))
  source_mul {n _a _b _c} p q :=
    Subtype.ext (L.source_compose (Cut.Raise.bottom (n := n)) p.val q.val _ _)
  target_mul {n _a _b _c} p q :=
    Subtype.ext (L.target_compose (Cut.Raise.bottom (n := n)) p.val q.val _ _)

theorem CutOperations.horizontal_right_unit {H : GlobularSet.{u}} {C : CutOperations H}
    (L : C.Compatible) (R : C.RightUnital) {n : Nat} {a b : H.Cell 0} (p : (H.hom a b).Cell n) :
    (C.horizontal L).mul p ((C.horizontal L).unit n b) = p := by
  apply Subtype.ext
  change C.compose (.bottom : Cut (n + 1)) p.val (C.unit (.bottom : Cut (n + 1)) b) _ = p.val
  have h : CutBoundary.target (.bottom : Cut (n + 1)) H p.val = b := p.property.2
  simpa only [h] using R (.bottom : Cut (n + 1)) p.val

theorem CutOperations.horizontal_left_unit {H : GlobularSet.{u}} {C : CutOperations H}
    (L : C.Compatible) (U : C.LeftUnital) {n : Nat} {a b : H.Cell 0} (p : (H.hom a b).Cell n) :
    (C.horizontal L).mul ((C.horizontal L).unit n a) p = p := by
  apply Subtype.ext
  change C.compose (.bottom : Cut (n + 1)) (C.unit (.bottom : Cut (n + 1)) a) p.val _ = p.val
  have h : CutBoundary.source (.bottom : Cut (n + 1)) H p.val = a := p.property.1
  simpa only [h] using U (.bottom : Cut (n + 1)) p.val

theorem CutOperations.horizontal_assoc {H : GlobularSet.{u}} {C : CutOperations H}
    (L : C.Compatible) (A : C.Associative) {n : Nat} {a b c d : H.Cell 0}
    (p : (H.hom a b).Cell n) (q : (H.hom b c).Cell n) (r : (H.hom c d).Cell n) :
    (C.horizontal L).mul ((C.horizontal L).mul p q) r =
      (C.horizontal L).mul p ((C.horizontal L).mul q r) :=
  Subtype.ext (A (.bottom : Cut (n + 1)) p.val q.val r.val _ _ _ _)

theorem CutOperations.horizontal_interchange {H : GlobularSet.{u}} {C : CutOperations H}
    (I : C.Interchange) {n : Nat} (c : Cut n) {a b d : H.Cell 0}
    (p r : (H.hom a b).Cell n) (q s : (H.hom b d).Cell n)
    (hpr : CutBoundary.target c (H.hom a b) p = CutBoundary.source c (H.hom a b) r)
    (hqs : CutBoundary.target c (H.hom b d) q = CutBoundary.source c (H.hom b d) s)
    (hrow : CutBoundary.target c (H.hom a d) (C.horizontalMul p q) =
      CutBoundary.source c (H.hom a d) (C.horizontalMul r s)) :
    (C.hom a d).compose c (C.horizontalMul p q) (C.horizontalMul r s) hrow =
      C.horizontalMul ((C.hom a b).compose c p r hpr) ((C.hom b d).compose c q s hqs) :=
  Subtype.ext (I (Cut.Below.bottom c) p.val q.val r.val s.val _ _ _ _ _ _)

theorem CutOperations.horizontal_unit_compose {H : GlobularSet.{u}} {C : CutOperations H}
    (U : C.UnitCompatible) {n : Nat} (c : Cut n) {a b d : H.Cell 0}
    (p : (H.hom a b).Cell c.height) (q : (H.hom b d).Cell c.height) :
    (C.hom a d).unit c (C.horizontalMul p q) =
      C.horizontalMul ((C.hom a b).unit c p) ((C.hom b d).unit c q) :=
  Subtype.ext (U.compose (Cut.Below.bottom c) p.val q.val _ _)

theorem CutOperations.horizontal_unit_unit {H : GlobularSet.{u}} {C : CutOperations H}
    (U : C.UnitCompatible) {n : Nat} (c : Cut n) (a : H.Cell 0) :
    (C.hom a a).unit c (C.horizontalUnit c.height a) = C.horizontalUnit n a :=
  Subtype.ext (U.unit (Cut.Below.bottom c) a a HEq.rfl)

theorem CutOperations.Preserves.horizontal_unit {G H : GlobularSet.{u}}
    {C : CutOperations G} {D : CutOperations H} {f : GlobularSet.Map G H}
    (P : Preserves C D f) (n : Nat) (a : G.Cell 0) :
    (f.hom a a).app (C.horizontalUnit n a) = D.horizontalUnit n (f.app a) :=
  Subtype.ext (P.unit (.bottom : Cut (n + 1)) a)

theorem CutOperations.Preserves.horizontal_mul {G H : GlobularSet.{u}}
    {C : CutOperations G} {D : CutOperations H} {f : GlobularSet.Map G H}
    (P : Preserves C D f) {n : Nat} {a b c : G.Cell 0}
    (p : (G.hom a b).Cell n) (q : (G.hom b c).Cell n) :
    (f.hom a c).app (C.horizontalMul p q) =
      D.horizontalMul ((f.hom a b).app p) ((f.hom b c).app q) :=
  Subtype.ext (P.compose (.bottom : Cut (n + 1)) p.val q.val _ _)

/-- All finite iterated hom contexts of a fixed globular set. This allows a
single evaluation recursion to descend into the actual target hom sets. -/
inductive HomContext (H : GlobularSet.{u}) : GlobularSet.{u} → Type (u + 1) where
  | root : HomContext H H
  | hom {K : GlobularSet.{u}} : HomContext H K → (a b : K.Cell 0) → HomContext H (K.hom a b)

/-- Iterate the proved restriction through an arbitrary hom context. There
is no fixed maximum depth and every underlying operation is inherited. -/
def CutOperations.inContext {H : GlobularSet.{u}} (C : CutOperations H) :
    {K : GlobularSet.{u}} → HomContext H K → CutOperations K
  | _, .root => C
  | _, .hom h a b => (C.inContext h).hom a b

theorem CutOperations.inContext_hom {H K : GlobularSet.{u}} (C : CutOperations H)
    (h : HomContext H K) (a b : K.Cell 0) :
    C.inContext (h.hom a b) = (C.inContext h).hom a b := rfl

theorem CutOperations.Compatible.inContext {H K : GlobularSet.{u}} {C : CutOperations H}
    (L : C.Compatible) (h : HomContext H K) : (C.inContext h).Compatible := by
  induction h with
  | root => exact L
  | hom h a b ih => exact ih.hom a b

theorem CutOperations.RightUnital.inContext {H K : GlobularSet.{u}} {C : CutOperations H}
    (R : C.RightUnital) (h : HomContext H K) : (C.inContext h).RightUnital := by
  induction h with
  | root => exact R
  | hom h a b ih => exact ih.hom a b

theorem CutOperations.LeftUnital.inContext {H K : GlobularSet.{u}} {C : CutOperations H}
    (U : C.LeftUnital) (h : HomContext H K) : (C.inContext h).LeftUnital := by
  induction h with
  | root => exact U
  | hom h a b ih => exact ih.hom a b

theorem CutOperations.Associative.inContext {H K : GlobularSet.{u}} {C : CutOperations H}
    (A : C.Associative) (h : HomContext H K) : (C.inContext h).Associative := by
  induction h with
  | root => exact A
  | hom h a b ih => exact ih.hom a b

theorem CutOperations.Interchange.inContext {H K : GlobularSet.{u}} {C : CutOperations H}
    (I : C.Interchange) (h : HomContext H K) : (C.inContext h).Interchange := by
  induction h with
  | root => exact I
  | hom h a b ih => exact ih.hom a b

theorem CutOperations.UnitIdempotent.inContext {H K : GlobularSet.{u}} {C : CutOperations H}
    (U : C.UnitIdempotent) (h : HomContext H K) : (C.inContext h).UnitIdempotent := by
  induction h with
  | root => exact U
  | hom h a b ih => exact ih.hom a b

theorem CutOperations.UnitCompatible.inContext {H K : GlobularSet.{u}} {C : CutOperations H}
    (U : C.UnitCompatible) (h : HomContext H K) : (C.inContext h).UnitCompatible := by
  induction h with
  | root => exact U
  | hom h a b ih => exact ih.hom a b

/-- Horizontal compositions on every iterated hom set of `H`. -/
abbrev RecursiveComposition (H : GlobularSet.{u}) :=
  ∀ {K : GlobularSet.{u}}, HomContext H K → HorizontalComposition K

/-- Compatible cut operations give horizontal compositions on every iterated hom set. -/
def CutOperations.recursive {H : GlobularSet.{u}} (C : CutOperations H) (L : C.Compatible) :
    RecursiveComposition H := fun h => (C.inContext h).horizontal (L.inContext h)

/-- The concrete pasting carrier now supplies operations in every iterated
hom context, including the boundary equations needed by evaluation. -/
noncomputable def recursiveComposition (G : GlobularSet.{u}) : RecursiveComposition (globular G) :=
  (cutOperations G).recursive (cutOperations_compatible G)

theorem recursiveComposition_right_unit (G : GlobularSet.{u}) {K : GlobularSet.{u}}
    (h : HomContext (globular G) K) {n : Nat} {a b : K.Cell 0} (p : (K.hom a b).Cell n) :
    (recursiveComposition G h).mul p ((recursiveComposition G h).unit n b) = p :=
  CutOperations.horizontal_right_unit ((cutOperations_compatible G).inContext h)
    (CutOperations.RightUnital.inContext (cutOperations_rightUnital G) h) p

end Pasting
end ComputationalPaths.Path.OmegaFoundations
