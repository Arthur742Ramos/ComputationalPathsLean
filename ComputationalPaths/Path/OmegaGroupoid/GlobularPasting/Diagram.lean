/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.OmegaGroupoid.GlobularPasting.Chain

/-!
# Pasting diagrams

The type `Pasting n G` of pasting diagrams of dimension `n` in a globular set `G`, defined by
recursion on the dimension, with its boundaries, identities and horizontal composition.
-/

namespace ComputationalPaths.Path.OmegaFoundations

universe u v w u₁

/-- The dimension-recursive labelled pasting carrier. -/
def Pasting : Nat → GlobularSet.{u} → Type u
  | 0, G => G.Cell 0
  | n + 1, G => Σ (a b : G.Cell 0), Chain (fun a b => Pasting n (G.hom a b)) a b

namespace Pasting

/-- A single original cell regarded as a labelled pasting diagram. At every
successor dimension the lower label lies in the appropriate hom globular set. -/
def singleton : {n : Nat} → {G : GlobularSet.{u}} → G.Cell n → Pasting n G
  | 0, _, a => a
  | n + 1, G, c =>
      ⟨G.sourceZero c, G.targetZero c,
        Chain.single (singleton (n := n) (G := G.hom (G.sourceZero c) (G.targetZero c))
          ⟨c, rfl, rfl⟩)⟩

/-- Recover an original cell only from a recursively singleton diagram.
Composite and identity diagrams do not pretend to be generating cells. -/
def atom? : {n : Nat} → {G : GlobularSet.{u}} → Pasting n G → Option (G.Cell n)
  | 0, _, a => some a
  | n + 1, G, ⟨a, b, .cons d (.nil _)⟩ =>
      (atom? (n := n) (G := G.hom a b) d).map Subtype.val
  | _ + 1, _, ⟨_, _, .nil _⟩ => none
  | _ + 1, _, ⟨_, _, .cons _ (.cons _ _)⟩ => none

theorem atom_singleton {n : Nat} (G : GlobularSet.{u}) (c : G.Cell n) :
    atom? (singleton c) = some c := by
  induction n generalizing G with
  | zero => rfl
  | succ n ih =>
    change (atom? (singleton (G := G.hom (G.sourceZero c) (G.targetZero c))
      (⟨c, rfl, rfl⟩ : (G.hom (G.sourceZero c) (G.targetZero c)).Cell n))).map Subtype.val = some c
    exact _root_.congrArg (Option.map Subtype.val)
      (ih (G.hom (G.sourceZero c) (G.targetZero c)) ⟨c, rfl, rfl⟩)

/-- The proposed unit retains every original cell, in every dimension. -/
theorem singleton_injective {n : Nat} (G : GlobularSet.{u}) {c d : G.Cell n}
    (h : singleton c = singleton d) : c = d := by
  have he := _root_.congrArg (atom? (G := G)) h
  rw [atom_singleton, atom_singleton] at he
  exact Option.some.inj he

/-- Dimension-recursive relabelling by a globular map. -/
def map : {n : Nat} → {G H : GlobularSet.{u}} → GlobularSet.Map G H → Pasting n G → Pasting n H
  | 0, _, _, f, a => f.app a
  | n + 1, _, _, f, ⟨a, b, p⟩ =>
      ⟨f.app a, f.app b, p.mapAlong f.app (fun {x y} d => map (n := n) (f.hom x y) d)⟩

theorem map_id {n : Nat} (G : GlobularSet.{u}) (c : Pasting n G) :
    map (GlobularSet.Map.id G) c = c := by
  induction n generalizing G with
  | zero => rfl
  | succ n ih =>
    rcases c with ⟨a, b, p⟩
    apply _root_.congrArg (fun q => (⟨a, b, q⟩ : Pasting (n + 1) G))
    refine (Chain.mapAlong_congr (fun x => x) _ (fun d => d) ?_ p).trans (Chain.mapAlong_id p)
    intro x y d
    simp only [GlobularSet.Map.hom_id]
    exact ih (G.hom x y) d

theorem map_comp {n : Nat} {G H K : GlobularSet.{u}}
    (f : GlobularSet.Map G H) (g : GlobularSet.Map H K) (c : Pasting n G) :
    map g (map f c) = map (GlobularSet.Map.comp g f) c := by
  induction n generalizing G H K with
  | zero => rfl
  | succ n ih =>
    rcases c with ⟨a, b, p⟩
    apply _root_.congrArg (fun q => (⟨g.app (f.app a), g.app (f.app b), q⟩ : Pasting (n + 1) K))
    refine (Chain.mapAlong_comp _ _ _ _ p).trans (Chain.mapAlong_congr _ _ _ ?_ p)
    intro x y d
    simp only [GlobularSet.Map.hom_comp]
    exact ih (f.hom x y) (g.hom (f.app x) (f.app y)) d

/-- The source of a pasting diagram, one dimension down. -/
def source : {n : Nat} → {G : GlobularSet.{u}} → Pasting (n + 1) G → Pasting n G
  | 0, _, ⟨a, _, _⟩ => a
  | n + 1, G, ⟨a, b, p⟩ =>
      ⟨a, b, p.map (fun {x y} d => source (n := n) (G := G.hom x y) d)⟩

/-- The target of a pasting diagram, one dimension down. -/
def target : {n : Nat} → {G : GlobularSet.{u}} → Pasting (n + 1) G → Pasting n G
  | 0, _, ⟨_, b, _⟩ => b
  | n + 1, G, ⟨a, b, p⟩ =>
      ⟨a, b, p.map (fun {x y} d => target (n := n) (G := G.hom x y) d)⟩

theorem singleton_of_hom {n : Nat} (G : GlobularSet.{u})
    {a b : G.Cell 0} (c : (G.hom a b).Cell n) :
    (⟨a, b, Chain.single (singleton c)⟩ : Pasting (n + 1) G) = singleton c.val := by
  rcases c with ⟨c, ha, hb⟩
  cases ha
  cases hb
  rfl

theorem map_singleton {n : Nat} {G H : GlobularSet.{u}} (f : GlobularSet.Map G H)
    (c : G.Cell n) : map f (singleton c) = singleton (f.app c) := by
  induction n generalizing G H with
  | zero => rfl
  | succ n ih =>
    let d : (G.hom (G.sourceZero c) (G.targetZero c)).Cell n := ⟨c, rfl, rfl⟩
    change (⟨f.app (G.sourceZero c), f.app (G.targetZero c),
      Chain.single (map (f.hom _ _) (singleton d))⟩ : Pasting (n + 1) H) = _
    exact (_root_.congrArg (fun q => (⟨f.app (G.sourceZero c), f.app (G.targetZero c),
      Chain.single q⟩ : Pasting (n + 1) H)) (ih (f.hom _ _) d)).trans
        (singleton_of_hom H ((f.hom _ _).app d))

/-- Relabelling cannot hide a composite as an atomic generator. -/
theorem atom_map {n : Nat} {G H : GlobularSet.{u}} (f : GlobularSet.Map G H)
    (p : Pasting n G) : atom? (map f p) = (atom? p).map f.app := by
  induction n generalizing G H with
  | zero => rfl
  | succ n ih =>
    rcases p with ⟨a, b, p⟩
    cases p with
    | nil => rfl
    | cons d q =>
      cases q with
      | nil =>
        change (atom? (map (f.hom _ _) d)).map Subtype.val =
          ((atom? d).map Subtype.val).map f.app
        rw [ih]
        cases atom? d <;> rfl
      | cons e r => rfl

/-- Successful extraction characterizes a genuine singleton diagram. -/
theorem singleton_of_atom {n : Nat} {G : GlobularSet.{u}} (p : Pasting n G)
    (c : G.Cell n) (h : atom? p = some c) : singleton c = p := by
  induction n generalizing G with
  | zero => exact Option.some.inj h.symm
  | succ n ih =>
    rcases p with ⟨a, b, p⟩
    cases p with
    | nil => cases h
    | cons d q =>
      cases q with
      | cons e r => cases h
      | nil =>
        change (atom? d).map Subtype.val = some c at h
        cases hd : atom? d with
        | none =>
          rw [hd] at h
          change none = some c at h
          cases h
        | some e =>
          rw [hd] at h
          have hc : e.val = c := Option.some.inj h
          subst c
          exact (singleton_of_hom G e).symm.trans
            (_root_.congrArg (fun z => (⟨a, b, Chain.single z⟩ : Pasting (n + 1) G))
              (ih d e hd))

/-- Pointwise pullback property of the natural unit, with no injectivity
assumption on the relabelling map. -/
theorem singleton_cartesian {n : Nat} {G H : GlobularSet.{u}}
    (f : GlobularSet.Map G H) (p : Pasting n G) (c : H.Cell n)
    (h : map f p = singleton c) :
    ∃! d : G.Cell n, singleton d = p ∧ f.app d = c := by
  have ha : (atom? p).map f.app = some c :=
    (atom_map f p).symm.trans ((_root_.congrArg atom? h).trans (atom_singleton H c))
  cases hp : atom? p with
  | none => simp [hp] at ha
  | some d =>
    have hd : f.app d = c := by simpa [hp] using ha
    refine ⟨d, ⟨singleton_of_atom p d hp, hd⟩, ?_⟩
    intro e he
    exact singleton_injective G (he.1.trans (singleton_of_atom p d hp).symm)

theorem source_singleton {n : Nat} (G : GlobularSet.{u}) (c : G.Cell (n + 1)) :
    source (singleton c) = singleton (G.source c) := by
  induction n generalizing G with
  | zero => rfl
  | succ n ih =>
    let H := G.hom (G.sourceZero c) (G.targetZero c)
    let d : H.Cell (n + 1) := ⟨c, rfl, rfl⟩
    change (⟨G.sourceZero c, G.targetZero c,
      Chain.single (source (singleton d))⟩ : Pasting (n + 1) G) = _
    exact (_root_.congrArg (fun q => (⟨G.sourceZero c, G.targetZero c,
      Chain.single q⟩ : Pasting (n + 1) G)) (ih H d)).trans
        (singleton_of_hom G (H.source d))

theorem target_singleton {n : Nat} (G : GlobularSet.{u}) (c : G.Cell (n + 1)) :
    target (singleton c) = singleton (G.target c) := by
  induction n generalizing G with
  | zero => rfl
  | succ n ih =>
    let H := G.hom (G.sourceZero c) (G.targetZero c)
    let d : H.Cell (n + 1) := ⟨c, rfl, rfl⟩
    change (⟨G.sourceZero c, G.targetZero c,
      Chain.single (target (singleton d))⟩ : Pasting (n + 1) G) = _
    exact (_root_.congrArg (fun q => (⟨G.sourceZero c, G.targetZero c,
      Chain.single q⟩ : Pasting (n + 1) G)) (ih H d)).trans
        (singleton_of_hom G (H.target d))

theorem source_map {n : Nat} {G H : GlobularSet.{u}} (f : GlobularSet.Map G H)
    (c : Pasting (n + 1) G) : source (map f c) = map f (source c) := by
  induction n generalizing G H with
  | zero => rcases c with ⟨a, b, p⟩; rfl
  | succ n ih =>
    rcases c with ⟨a, b, p⟩
    apply _root_.congrArg (fun q => (⟨f.app a, f.app b, q⟩ : Pasting (n + 1) H))
    exact Chain.mapAlong_natural _ _ _ _ _ (fun {x y} d => ih (f.hom x y) d) p

theorem target_map {n : Nat} {G H : GlobularSet.{u}} (f : GlobularSet.Map G H)
    (c : Pasting (n + 1) G) : target (map f c) = map f (target c) := by
  induction n generalizing G H with
  | zero => rcases c with ⟨a, b, p⟩; rfl
  | succ n ih =>
    rcases c with ⟨a, b, p⟩
    apply _root_.congrArg (fun q => (⟨f.app a, f.app b, q⟩ : Pasting (n + 1) H))
    exact Chain.mapAlong_natural _ _ _ _ _ (fun {x y} d => ih (f.hom x y) d) p

theorem source_source {n : Nat} (G : GlobularSet.{u}) (c : Pasting (n + 2) G) :
    source (source c) = source (target c) := by
  induction n generalizing G with
  | zero => rcases c with ⟨a, b, p⟩; rfl
  | succ n ih =>
    rcases c with ⟨a, b, p⟩
    apply _root_.congrArg (fun q => (⟨a, b, q⟩ : Pasting (n + 1) G))
    simp only [Chain.map_map]
    apply Chain.map_congr
    intro x y d
    exact ih (G.hom x y) d

theorem target_source {n : Nat} (G : GlobularSet.{u}) (c : Pasting (n + 2) G) :
    target (source c) = target (target c) := by
  induction n generalizing G with
  | zero => rcases c with ⟨a, b, p⟩; rfl
  | succ n ih =>
    rcases c with ⟨a, b, p⟩
    apply _root_.congrArg (fun q => (⟨a, b, q⟩ : Pasting (n + 1) G))
    simp only [Chain.map_map]
    apply Chain.map_congr
    intro x y d
    exact ih (G.hom x y) d

/-- All-dimensional pasting diagrams with checked globular boundaries. -/
def globular (G : GlobularSet.{u}) : GlobularSet.{u} where
  Cell n := Pasting n G
  source := source
  target := target
  source_source := source_source G
  target_source := target_source G

/-- Relabelling along a globular map, as a map of the globular sets of diagrams. -/
def mapGlobular {G H : GlobularSet.{u}} (f : GlobularSet.Map G H) :
    GlobularSet.Map (globular G) (globular H) where
  app := map f
  source_app := source_map f
  target_app := target_map f

/-- The generating-cell inclusion is an injective globular map in all dimensions. -/
def singletonGlobular (G : GlobularSet.{u}) : GlobularSet.Map G (globular G) where
  app := singleton
  source_app := source_singleton G
  target_app := target_singleton G

theorem singleton_natural {G H : GlobularSet.{u}} (f : GlobularSet.Map G H) :
    GlobularSet.Map.comp (mapGlobular f) (singletonGlobular G) =
      GlobularSet.Map.comp (singletonGlobular H) f := by
  apply GlobularSet.Map.ext
  intro n c
  exact map_singleton f c

/-- The unit naturality square has the universal lifting property in the
category of globular sets, not just separately on its cell sets. -/
theorem singleton_globular_pullback {G H X : GlobularSet.{u}}
    (f : GlobularSet.Map G H) (p : GlobularSet.Map X (globular G))
    (q : GlobularSet.Map X H)
    (h : GlobularSet.Map.comp (mapGlobular f) p =
      GlobularSet.Map.comp (singletonGlobular H) q) :
    ∃! d : GlobularSet.Map X G,
      GlobularSet.Map.comp (singletonGlobular G) d = p ∧
      GlobularSet.Map.comp f d = q := by
  have liftExists (n : Nat) (x : X.Cell n) := singleton_cartesian f (p.app x) (q.app x)
    (_root_.congrArg (fun k : GlobularSet.Map X (globular H) => k.app x) h)
  let d {n : Nat} (x : X.Cell n) : G.Cell n := (liftExists n x).choose
  have hd {n : Nat} (x : X.Cell n) : singleton (d x) = p.app x ∧ f.app (d x) = q.app x :=
    (liftExists n x).choose_spec.1
  let D : GlobularSet.Map X G := {
    app := d
    source_app := fun x => singleton_injective G
      ((source_singleton G (d x)).symm.trans
        ((_root_.congrArg source (hd x).1).trans
          ((p.source_app x).trans (hd (X.source x)).1.symm)))
    target_app := fun x => singleton_injective G
      ((target_singleton G (d x)).symm.trans
        ((_root_.congrArg target (hd x).1).trans
          ((p.target_app x).trans (hd (X.target x)).1.symm))) }
  refine ⟨D, ⟨?_, ?_⟩, ?_⟩
  · apply GlobularSet.Map.ext
    intro n x
    exact (hd x).1
  · apply GlobularSet.Map.ext
    intro n x
    exact (hd x).2
  · intro e he
    apply GlobularSet.Map.ext
    intro n x
    exact singleton_injective G
      ((_root_.congrArg (fun k : GlobularSet.Map X (globular G) => k.app x) he.1).trans
        (hd x).1.symm)

/-- The lawful endofunctor of recursively labelled pasting diagrams.
Monad unit/multiplication and the universal property are separate obligations. -/
def pastingFunctor : CategoryTheory.Functor GlobularSet.{u} GlobularSet.{u} where
  obj := globular
  map := mapGlobular
  map_id G := by
    apply GlobularSet.Map.ext
    intro n c
    exact map_id G c
  map_comp f g := by
    apply GlobularSet.Map.ext
    intro n c
    exact (map_comp f g c).symm

/-- The canonical comparison from pastings of matched labels to matched
pastings. Its invertibility and the full image-cone universal property are
proved below; the comparison alone would not establish preservation. -/
def pullbackComparison {G H K : GlobularSet.{u}}
    (f : GlobularSet.Map G K) (g : GlobularSet.Map H K) :
    GlobularSet.Map (globular (GlobularSet.pullback f g))
      (GlobularSet.pullback (mapGlobular f) (mapGlobular g)) :=
  GlobularSet.pullbackLift (mapGlobular f) (mapGlobular g)
    (mapGlobular (GlobularSet.pullbackFst f g)) (mapGlobular (GlobularSet.pullbackSnd f g)) (by
      apply GlobularSet.Map.ext
      intro n p
      exact (map_comp (GlobularSet.pullbackFst f g) f p).trans
        ((_root_.congrArg (fun k => map k p) (GlobularSet.pullback_condition f g)).trans
          (map_comp (GlobularSet.pullbackSnd f g) g p).symm))

theorem pullbackComparison_fst {G H K : GlobularSet.{u}}
    (f : GlobularSet.Map G K) (g : GlobularSet.Map H K) :
    GlobularSet.Map.comp (GlobularSet.pullbackFst (mapGlobular f) (mapGlobular g))
      (pullbackComparison f g) = mapGlobular (GlobularSet.pullbackFst f g) := by
  apply GlobularSet.Map.ext
  intro n p
  rfl

theorem pullbackComparison_snd {G H K : GlobularSet.{u}}
    (f : GlobularSet.Map G K) (g : GlobularSet.Map H K) :
    GlobularSet.Map.comp (GlobularSet.pullbackSnd (mapGlobular f) (mapGlobular g))
      (pullbackComparison f g) = mapGlobular (GlobularSet.pullbackSnd f g) := by
  apply GlobularSet.Map.ext
  intro n p
  rfl

/-- The comparison retains the original pair of labels on every generator. -/
theorem pullbackComparison_singleton {G H K : GlobularSet.{u}}
    (f : GlobularSet.Map G K) (g : GlobularSet.Map H K) {n : Nat}
    (p : (GlobularSet.pullback f g).Cell n) :
    ((pullbackComparison f g).app (singleton p)).val =
      (singleton p.val.1, singleton p.val.2) :=
  Prod.ext (map_singleton (GlobularSet.pullbackFst f g) p)
    (map_singleton (GlobularSet.pullbackSnd f g) p)

theorem map_homInclusion_heq {K : GlobularSet.{u}} {a b c d : K.Cell 0} {n : Nat}
    (p : Pasting n (K.hom a b)) (q : Pasting n (K.hom c d))
    (ha : a = c) (hb : b = d) (h : HEq p q) :
    map (GlobularSet.homInclusion K a b) p = map (GlobularSet.homInclusion K c d) q := by
  cases ha
  cases hb
  cases h
  rfl

/-- Reconstruct a labelled pasting from two matching projections in every
dimension. Internal vertices and hom labels are reconstructed recursively. -/
theorem pullback_pasting_exists {n : Nat} {G H K : GlobularSet.{u}}
    (f : GlobularSet.Map G K) (g : GlobularSet.Map H K)
    (p : Pasting n G) (q : Pasting n H) (h : map f p = map g q) :
    ∃ r : Pasting n (GlobularSet.pullback f g),
      map (GlobularSet.pullbackFst f g) r = p ∧ map (GlobularSet.pullbackSnd f g) r = q := by
  induction n generalizing G H K with
  | zero => exact ⟨⟨(p, q), h⟩, rfl, rfl⟩
  | succ n ih =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨a', b', q⟩
    have ha : f.app a = g.app a' := _root_.congrArg Sigma.fst h
    have hb : f.app b = g.app b' := _root_.congrArg (fun z => z.2.1) h
    have hc : HEq (p.mapAlong (F := fun x y => Pasting n (K.hom x y)) f.app
        (fun {x y} e => map (f.hom x y) e))
        (q.mapAlong (F := fun x y => Pasting n (K.hom x y)) g.app
          (fun {x y} e => map (g.hom x y) e)) := by
      exact Chain.packed_eq_heq _ _ h
    let B := GlobularSet.pullback f g
    let R (x y : B.Cell 0) := Pasting n (B.hom x y)
    have edge {x y : B.Cell 0} (e : Pasting n (G.hom x.val.1 y.val.1))
        (d : Pasting n (H.hom x.val.2 y.val.2))
        (he : HEq (map (f.hom _ _) e) (map (g.hom _ _) d)) :
        ∃ r : R x y, map ((GlobularSet.pullbackFst f g).hom x y) r = e ∧
          map ((GlobularSet.pullbackSnd f g).hom x y) r = d := by
      let f' := GlobularSet.Map.comp f.shift (GlobularSet.homInclusion G x.val.1 y.val.1)
      let g' := GlobularSet.Map.comp g.shift (GlobularSet.homInclusion H x.val.2 y.val.2)
      have hm : map f' e = map g' d :=
        (map_comp (f.hom _ _) (GlobularSet.homInclusion K _ _) e).symm.trans
          ((map_homInclusion_heq _ _ x.property y.property he).trans
            (map_comp (g.hom _ _) (GlobularSet.homInclusion K _ _) d))
      obtain ⟨r, hr, hs⟩ := ih f' g' e d hm
      refine ⟨map (GlobularSet.pullbackHomBackward f g x y) r, ?_, ?_⟩
      · exact (map_comp _ _ r).trans
          ((_root_.congrArg (fun k => map k r)
            (GlobularSet.pullbackHomBackward_fst f g x y)).trans hr)
      · exact (map_comp _ _ r).trans
          ((_root_.congrArg (fun k => map k r)
            (GlobularSet.pullbackHomBackward_snd f g x y)).trans hs)
    let op {x y : B.Cell 0} (e : Pasting n (G.hom x.val.1 y.val.1))
        (d : Pasting n (H.hom x.val.2 y.val.2))
        (he : HEq (map (f.hom _ _) e) (map (g.hom _ _) d)) : R x y := (edge e d he).choose
    refine ⟨⟨⟨(a, a'), ha⟩, ⟨(b, b'), hb⟩,
      Chain.zipAlong (D := fun x y => Pasting n (K.hom x y)) f.app g.app
        (fun e => map (f.hom _ _) e)
        (fun d => map (g.hom _ _) d) R op p q ha hb hc⟩, ?_, ?_⟩
    · apply _root_.congrArg (fun z => (⟨a, b, z⟩ : Pasting (n + 1) G))
      exact Chain.zipAlong_left _ _ _ _ R op
        (fun {x y} r => map ((GlobularSet.pullbackFst f g).hom x y) r)
        (fun e d he => (edge e d he).choose_spec.1) p q ha hb hc
    · apply _root_.congrArg (fun z => (⟨a', b', z⟩ : Pasting (n + 1) H))
      exact Chain.zipAlong_right _ _ _ _ R op
        (fun {x y} r => map ((GlobularSet.pullbackSnd f g).hom x y) r)
        (fun e d he => (edge e d he).choose_spec.2) p q ha hb hc

/-- Both pullback projections jointly determine the complete labelled
pasting, including every internal vertex and higher-dimensional label. -/
theorem pullback_pasting_ext {n : Nat} {G H K : GlobularSet.{u}}
    (f : GlobularSet.Map G K) (g : GlobularSet.Map H K)
    (p q : Pasting n (GlobularSet.pullback f g))
    (hs : map (GlobularSet.pullbackFst f g) p = map (GlobularSet.pullbackFst f g) q)
    (ht : map (GlobularSet.pullbackSnd f g) p = map (GlobularSet.pullbackSnd f g) q) : p = q := by
  induction n generalizing G H K with
  | zero => exact Subtype.ext (Prod.ext hs ht)
  | succ n ih =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨a', b', q⟩
    have ha : a = a' := Subtype.ext (Prod.ext (_root_.congrArg Sigma.fst hs)
      (_root_.congrArg Sigma.fst ht))
    have hb : b = b' := Subtype.ext (Prod.ext (_root_.congrArg (fun z => z.2.1) hs)
      (_root_.congrArg (fun z => z.2.1) ht))
    cases ha
    cases hb
    have edge {x y : (GlobularSet.pullback f g).Cell 0}
        (e d : Pasting n ((GlobularSet.pullback f g).hom x y))
        (h₁ : map ((GlobularSet.pullbackFst f g).hom x y) e =
          map ((GlobularSet.pullbackFst f g).hom x y) d)
        (h₂ : map ((GlobularSet.pullbackSnd f g).hom x y) e =
          map ((GlobularSet.pullbackSnd f g).hom x y) d) : e = d := by
      let f' := GlobularSet.Map.comp f.shift (GlobularSet.homInclusion G x.val.1 y.val.1)
      let g' := GlobularSet.Map.comp g.shift (GlobularSet.homInclusion H x.val.2 y.val.2)
      let F := GlobularSet.pullbackHomForward f g x y
      let B := GlobularSet.pullbackHomBackward f g x y
      have hF : map F e = map F d := ih f' g' _ _
        ((map_comp F (GlobularSet.pullbackFst f' g') e).trans
          (h₁.trans (map_comp F (GlobularSet.pullbackFst f' g') d).symm))
        ((map_comp F (GlobularSet.pullbackSnd f' g') e).trans
          (h₂.trans (map_comp F (GlobularSet.pullbackSnd f' g') d).symm))
      have inverse (z : Pasting n ((GlobularSet.pullback f g).hom x y)) :
          map B (map F z) = z :=
        (map_comp F B z).trans
          ((_root_.congrArg (fun k => map k z)
            (GlobularSet.pullbackHom_backward_forward f g x y)).trans
            (map_id _ z))
      exact (inverse e).symm.trans ((_root_.congrArg (map B) hF).trans (inverse d))
    apply _root_.congrArg (fun z => (⟨a, b, z⟩ : Pasting (n + 1) (GlobularSet.pullback f g)))
    exact Chain.mapAlong_joint_injective
      (F := fun x y => Pasting n (G.hom x y)) (D := fun x y => Pasting n (H.hom x y))
      (fun x : (GlobularSet.pullback f g).Cell 0 => x.val.1) (fun x => x.val.2)
      (fun {x y} e => map ((GlobularSet.pullbackFst f g).hom x y) e)
      (fun {x y} e => map ((GlobularSet.pullbackSnd f g).hom x y) e)
      (fun x y hx hy => Subtype.ext (Prod.ext hx hy)) (fun e d h₁ h₂ => edge e d h₁ h₂)
      p q (eq_of_heq (Chain.packed_eq_heq _ _ hs)) (eq_of_heq (Chain.packed_eq_heq _ _ ht))

theorem pullbackComparison_injective {G H K : GlobularSet.{u}}
    (f : GlobularSet.Map G K) (g : GlobularSet.Map H K) (n : Nat) :
    Function.Injective ((pullbackComparison f g).app (n := n)) := by
  intro p q h
  exact pullback_pasting_ext f g p q (_root_.congrArg (fun z => z.val.1) h)
    (_root_.congrArg (fun z => z.val.2) h)

theorem pullbackComparison_surjective {G H K : GlobularSet.{u}}
    (f : GlobularSet.Map G K) (g : GlobularSet.Map H K) (n : Nat) :
    Function.Surjective ((pullbackComparison f g).app (n := n)) := by
  intro p
  obtain ⟨r, hr, hs⟩ := pullback_pasting_exists f g p.val.1 p.val.2 p.property
  exact ⟨r, Subtype.ext (Prod.ext hr hs)⟩

/-- Diagrams labelled in a pullback are matching pairs of diagrams. -/
noncomputable def pullbackComparisonEquiv {G H K : GlobularSet.{u}}
    (f : GlobularSet.Map G K) (g : GlobularSet.Map H K) (n : Nat) :
    Pasting n (GlobularSet.pullback f g) ≃
      (GlobularSet.pullback (mapGlobular f) (mapGlobular g)).Cell n :=
  Equiv.ofBijective ((pullbackComparison f g).app (n := n))
    ⟨pullbackComparison_injective f g n, pullbackComparison_surjective f g n⟩

/-- The cellwise inverse respects adjacent boundaries because the forward
comparison is globular and injective in every dimension. -/
noncomputable def pullbackComparisonInverse {G H K : GlobularSet.{u}}
    (f : GlobularSet.Map G K) (g : GlobularSet.Map H K) :
    GlobularSet.Map (GlobularSet.pullback (mapGlobular f) (mapGlobular g))
      (globular (GlobularSet.pullback f g)) where
  app {n} := (pullbackComparisonEquiv f g n).symm
  source_app {n} p := by
    apply pullbackComparison_injective f g n
    exact ((pullbackComparison f g).source_app _).symm.trans
      ((_root_.congrArg (GlobularSet.pullback (mapGlobular f) (mapGlobular g)).source
        ((pullbackComparisonEquiv f g (n + 1)).apply_symm_apply p)).trans
          ((pullbackComparisonEquiv f g n).apply_symm_apply _).symm)
  target_app {n} p := by
    apply pullbackComparison_injective f g n
    exact ((pullbackComparison f g).target_app _).symm.trans
      ((_root_.congrArg (GlobularSet.pullback (mapGlobular f) (mapGlobular g)).target
        ((pullbackComparisonEquiv f g (n + 1)).apply_symm_apply p)).trans
          ((pullbackComparisonEquiv f g n).apply_symm_apply _).symm)

/-- Pasting commutes with the actual matched-cell pullback up to a globular
isomorphism. This does not assert cartesianness of monad multiplication. -/
noncomputable def pullbackComparisonIso {G H K : GlobularSet.{u}}
    (f : GlobularSet.Map G K) (g : GlobularSet.Map H K) :
    CategoryTheory.Iso (globular (GlobularSet.pullback f g))
      (GlobularSet.pullback (mapGlobular f) (mapGlobular g)) where
  hom := pullbackComparison f g
  inv := pullbackComparisonInverse f g
  hom_inv_id := by
    apply GlobularSet.Map.ext
    intro n p
    exact (pullbackComparisonEquiv f g n).symm_apply_apply p
  inv_hom_id := by
    apply GlobularSet.Map.ext
    intro n p
    exact (pullbackComparisonEquiv f g n).apply_symm_apply p

/-- The image of every canonical globular pullback cone has the full
universal property. This is stronger than a cellwise bijection alone. -/
theorem pasting_pullback_universal {G H K X : GlobularSet.{u}}
    (f : GlobularSet.Map G K) (g : GlobularSet.Map H K)
    (p : GlobularSet.Map X (globular G)) (q : GlobularSet.Map X (globular H))
    (h : GlobularSet.Map.comp (mapGlobular f) p = GlobularSet.Map.comp (mapGlobular g) q) :
    ∃! d : GlobularSet.Map X (globular (GlobularSet.pullback f g)),
      GlobularSet.Map.comp (mapGlobular (GlobularSet.pullbackFst f g)) d = p ∧
      GlobularSet.Map.comp (mapGlobular (GlobularSet.pullbackSnd f g)) d = q := by
  let l := GlobularSet.pullbackLift (mapGlobular f) (mapGlobular g) p q h
  let d := GlobularSet.Map.comp (pullbackComparisonInverse f g) l
  have hd {n : Nat} (x : X.Cell n) :
      ((pullbackComparison f g).app (d.app x)).val = (p.app x, q.app x) :=
    _root_.congrArg Subtype.val ((pullbackComparisonEquiv f g n).apply_symm_apply (l.app x))
  refine ⟨d, ⟨?_, ?_⟩, ?_⟩
  · apply GlobularSet.Map.ext
    intro n x
    exact _root_.congrArg Prod.fst (hd x)
  · apply GlobularSet.Map.ext
    intro n x
    exact _root_.congrArg Prod.snd (hd x)
  · intro e he
    apply GlobularSet.Map.ext
    intro n x
    exact pullback_pasting_ext f g _ _
      ((_root_.congrArg (fun k : GlobularSet.Map X (globular G) => k.app x) he.1).trans
        (_root_.congrArg Prod.fst (hd x)).symm)
      ((_root_.congrArg (fun k : GlobularSet.Map X (globular H) => k.app x) he.2).trans
        (_root_.congrArg Prod.snd (hd x)).symm)

/-- Identity pastings in every dimension: the empty chain on an object,
and recursively the identity on each label in higher dimensions. -/
def identity : {n : Nat} → {G : GlobularSet.{u}} → Pasting n G → Pasting (n + 1) G
  | 0, _, a => ⟨a, a, .nil a⟩
  | n + 1, G, ⟨a, b, p⟩ =>
      ⟨a, b, p.map (fun {x y} d => identity (n := n) (G := G.hom x y) d)⟩

theorem source_identity {n : Nat} (G : GlobularSet.{u}) (c : Pasting n G) :
    source (identity c) = c := by
  induction n generalizing G with
  | zero => rfl
  | succ n ih =>
    rcases c with ⟨a, b, p⟩
    apply _root_.congrArg (fun q => (⟨a, b, q⟩ : Pasting (n + 1) G))
    exact (Chain.map_map _ _ p).trans
      ((Chain.map_congr _ (fun d => d) (fun {x y} d => ih (G.hom x y) d) p).trans (Chain.map_id p))

theorem target_identity {n : Nat} (G : GlobularSet.{u}) (c : Pasting n G) :
    target (identity c) = c := by
  induction n generalizing G with
  | zero => rfl
  | succ n ih =>
    rcases c with ⟨a, b, p⟩
    apply _root_.congrArg (fun q => (⟨a, b, q⟩ : Pasting (n + 1) G))
    exact (Chain.map_map _ _ p).trans
      ((Chain.map_congr _ (fun d => d) (fun {x y} d => ih (G.hom x y) d) p).trans (Chain.map_id p))

/-- The identities of pasting diagrams, with their boundary equations. -/
def identities (G : GlobularSet.{u}) : GlobularSet.Identities (globular G) where
  identity := identity
  source_identity := source_identity G
  target_identity := target_identity G

/-- Positive-dimensional diagrams with their zero endpoints exposed in the
type. This is exactly the chain fibre of `Pasting (n+1) G`, not a new carrier. -/
abbrev Horizontal (n : Nat) (G : GlobularSet.{u}) (a b : G.Cell 0) :=
  Chain (fun x y => Pasting n (G.hom x y)) a b

/-- The diagram of a chain with given ends. -/
def pack {n : Nat} {G : GlobularSet.{u}} {a b : G.Cell 0}
    (p : Horizontal n G a b) : Pasting (n + 1) G := ⟨a, b, p⟩

theorem pack_heq {n m : Nat} {G : GlobularSet.{u}} {a b : G.Cell 0}
    (h : n = m) (p : Horizontal n G a b) (q : Horizontal m G a b) (hp : HEq p q) :
    HEq (pack p) (pack q) := by
  cases h
  cases hp
  rfl

/-- Change only the arithmetic presentation of the dimension. -/
def reindex {n m : Nat} {G : GlobularSet.{u}} (h : n = m) (p : Pasting n G) : Pasting m G :=
  h ▸ p

theorem reindex_trans {n m l : Nat} {G : GlobularSet.{u}} (h : n = m) (j : m = l)
    (p : Pasting n G) : reindex j (reindex h p) = reindex (h.trans j) p := by
  cases h
  cases j
  rfl

theorem reindex_source {n m : Nat} {G : GlobularSet.{u}} (h : n = m)
    (p : Pasting (n + 1) G) :
    source (reindex (_root_.congrArg Nat.succ h) p) = reindex h (source p) := by
  cases h
  rfl

theorem reindex_target {n m : Nat} {G : GlobularSet.{u}} (h : n = m)
    (p : Pasting (n + 1) G) :
    target (reindex (_root_.congrArg Nat.succ h) p) = reindex h (target p) := by
  cases h
  rfl

theorem reindex_heq {n m : Nat} {G : GlobularSet.{u}} (h : n = m) (p : Pasting n G) :
    HEq (reindex h p) p := by
  cases h
  rfl

theorem reindex_pack {n m : Nat} {G : GlobularSet.{u}} {a b : G.Cell 0}
    (h : n = m) (p : Horizontal n G a b) :
    reindex (_root_.congrArg Nat.succ h) (pack p) = pack (p.map (fun e => reindex h e)) := by
  cases h
  exact _root_.congrArg pack (Chain.map_id p).symm

theorem sourceZero_pack {n : Nat} {G : GlobularSet.{u}} {a b : G.Cell 0}
    (p : Horizontal n G a b) : (globular G).sourceZero (n := n + 1) (pack p) = a := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (p.map (fun d => source d))

theorem targetZero_pack {n : Nat} {G : GlobularSet.{u}} {a b : G.Cell 0}
    (p : Horizontal n G a b) : (globular G).targetZero (n := n + 1) (pack p) = b := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (p.map (fun d => target d))

/-- Composition along the zero boundary, in every positive dimension. -/
def horizontal {n : Nat} {G : GlobularSet.{u}} {a b c : G.Cell 0}
    (p : Horizontal n G a b) (q : Horizontal n G b c) : Horizontal n G a c :=
  p.append q

theorem horizontal_assoc {n : Nat} {G : GlobularSet.{u}} {a b c d : G.Cell 0}
    (p : Horizontal n G a b) (q : Horizontal n G b c) (r : Horizontal n G c d) :
    horizontal (horizontal p q) r = horizontal p (horizontal q r) :=
  Chain.append_assoc p q r

theorem horizontal_left_unit {n : Nat} {G : GlobularSet.{u}} {a b : G.Cell 0}
    (p : Horizontal n G a b) : horizontal (.nil a) p = p := rfl

theorem horizontal_right_unit {n : Nat} {G : GlobularSet.{u}} {a b : G.Cell 0}
    (p : Horizontal n G a b) : horizontal p (.nil b) = p := Chain.append_nil p

theorem source_horizontal {n : Nat} {G : GlobularSet.{u}} {a b c : G.Cell 0}
    (p : Horizontal (n + 1) G a b) (q : Horizontal (n + 1) G b c) :
    source (pack (horizontal p q)) =
      pack (horizontal (p.map (fun d => source d)) (q.map (fun d => source d))) :=
  _root_.congrArg pack (Chain.map_append (fun d => source d) p q)

theorem target_horizontal {n : Nat} {G : GlobularSet.{u}} {a b c : G.Cell 0}
    (p : Horizontal (n + 1) G a b) (q : Horizontal (n + 1) G b c) :
    target (pack (horizontal p q)) =
      pack (horizontal (p.map (fun d => target d)) (q.map (fun d => target d))) :=
  _root_.congrArg pack (Chain.map_append (fun d => target d) p q)

theorem identity_horizontal {n : Nat} {G : GlobularSet.{u}} {a b c : G.Cell 0}
    (p : Horizontal n G a b) (q : Horizontal n G b c) :
    identity (pack (horizontal p q)) =
      pack (horizontal (p.map (fun d => identity d)) (q.map (fun d => identity d))) :=
  _root_.congrArg pack (Chain.map_append (fun d => identity d) p q)

theorem map_horizontal {n : Nat} {G H : GlobularSet.{u}} (f : GlobularSet.Map G H)
    {a b c : G.Cell 0} (p : Horizontal n G a b) (q : Horizontal n G b c) :
    map f (pack (horizontal p q)) = pack (horizontal
      (p.mapAlong f.app (fun {x y} d => map (f.hom x y) d))
      (q.mapAlong f.app (fun {x y} d => map (f.hom x y) d))) :=
  _root_.congrArg (pack (G := H))
    (Chain.mapAlong_append (F := fun x y => Pasting n (H.hom x y)) f.app
      (fun {x y} d => map (f.hom x y) d) p q)

theorem source_horizontal_one {G : GlobularSet.{u}} {a b c : G.Cell 0}
    (p : Horizontal 0 G a b) (q : Horizontal 0 G b c) :
    source (pack (horizontal p q)) = a := rfl

theorem target_horizontal_one {G : GlobularSet.{u}} {a b c : G.Cell 0}
    (p : Horizontal 0 G a b) (q : Horizontal 0 G b c) :
    target (pack (horizontal p q)) = c := rfl

/-- Composition along the adjacent boundary. At dimension one this is
concatenation; higher dimensions align boundary chains and recursively
compose their labels in the corresponding hom globular set. -/
noncomputable def vertical {n : Nat} {G : GlobularSet.{u}}
    (p q : Pasting (n + 1) G) (h : target p = source q) : Pasting (n + 1) G := by
  induction n generalizing G with
  | zero =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    change b = c at h
    cases h
    exact pack (horizontal p q)
  | succ n ih =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    have ha : a = c := _root_.congrArg Sigma.fst h
    have hb : b = d := _root_.congrArg (fun z => z.2.1) h
    cases ha
    cases hb
    have hp : p.map (fun e => target e) = q.map (fun e => source e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    exact pack (Chain.zipOver (fun e => target e) (fun e => source e)
      (fun {x y} e f he => ih (G := G.hom x y) e f he) p q hp)

theorem source_vertical {n : Nat} {G : GlobularSet.{u}}
    (p q : Pasting (n + 1) G) (h : target p = source q) :
    source (vertical p q h) = source p := by
  induction n generalizing G with
  | zero =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    change b = c at h
    cases h
    rfl
  | succ n ih =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    have ha : a = c := _root_.congrArg Sigma.fst h
    have hb : b = d := _root_.congrArg (fun z => z.2.1) h
    cases ha
    cases hb
    have hp : p.map (fun e => target e) = q.map (fun e => source e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    change pack ((Chain.zipOver (fun e => target e) (fun e => source e)
      (fun e f he => vertical e f he) p q hp).map (fun e => source e)) =
        pack (p.map (fun e => source e))
    exact _root_.congrArg pack (Chain.map_zipOver_left _ _ _ _ _
      (fun e f he => ih e f he) p q hp)

theorem target_vertical {n : Nat} {G : GlobularSet.{u}}
    (p q : Pasting (n + 1) G) (h : target p = source q) :
    target (vertical p q h) = target q := by
  induction n generalizing G with
  | zero =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    change b = c at h
    cases h
    rfl
  | succ n ih =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    have ha : a = c := _root_.congrArg Sigma.fst h
    have hb : b = d := _root_.congrArg (fun z => z.2.1) h
    cases ha
    cases hb
    have hp : p.map (fun e => target e) = q.map (fun e => source e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    change pack ((Chain.zipOver (fun e => target e) (fun e => source e)
      (fun e f he => vertical e f he) p q hp).map (fun e => target e)) =
        pack (q.map (fun e => target e))
    exact _root_.congrArg pack (Chain.map_zipOver_right _ _ _ _ _
      (fun e f he => ih e f he) p q hp)

/-- The recursive operation inhabits the prescribed globular composite
boundary, rather than merely returning an unrelated cell of the same dimension. -/
noncomputable def verticalCell {n : Nat} {G : GlobularSet.{u}}
    (p q : Pasting (n + 1) G) (h : target p = source q) :
    (globular G).CellOver ((globular G).compositeBoundary (n := n) p q h) :=
  ⟨vertical p q h, source_vertical p q h, target_vertical p q h⟩

theorem vertical_left_unit {n : Nat} {G : GlobularSet.{u}} (p : Pasting (n + 1) G) :
    vertical (identity (source p)) p (target_identity G (source p)) = p := by
  induction n generalizing G with
  | zero => rcases p with ⟨a, b, p⟩; rfl
  | succ n ih =>
    rcases p with ⟨a, b, p⟩
    simp only [identity, source, Chain.map_map]
    exact _root_.congrArg pack (Chain.zipOver_map_left
      (fun e => target e) (fun e => source e) (fun e f h => vertical e f h)
      (fun e => identity (source e)) (fun {x y} e => target_identity (G.hom x y) (source e))
      (fun e => ih e) p)

theorem vertical_right_unit {n : Nat} {G : GlobularSet.{u}} (p : Pasting (n + 1) G) :
    vertical p (identity (target p)) (source_identity G (target p)).symm = p := by
  induction n generalizing G with
  | zero =>
    rcases p with ⟨a, b, p⟩
    exact _root_.congrArg pack (Chain.append_nil p)
  | succ n ih =>
    rcases p with ⟨a, b, p⟩
    simp only [identity, target, Chain.map_map]
    exact _root_.congrArg pack (Chain.zipOver_map_right
      (fun e => target e) (fun e => source e) (fun e f h => vertical e f h)
      (fun e => identity (target e)) (fun {x y} e => (source_identity (G.hom x y) (target e)).symm)
      (fun e => ih e) p)

theorem vertical_assoc {n : Nat} {G : GlobularSet.{u}}
    (p q r : Pasting (n + 1) G) (h : target p = source q) (k : target q = source r) :
    vertical (vertical p q h) r ((target_vertical p q h).trans k) =
      vertical p (vertical q r k) (h.trans (source_vertical q r k).symm) := by
  induction n generalizing G with
  | zero =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    rcases r with ⟨e, f, r⟩
    change b = c at h
    change d = e at k
    cases h
    cases k
    exact _root_.congrArg pack (Chain.append_assoc p q r)
  | succ n ih =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    rcases r with ⟨e, f, r⟩
    have ha : a = c := _root_.congrArg Sigma.fst h
    have hb : b = d := _root_.congrArg (fun z => z.2.1) h
    have hc : c = e := _root_.congrArg Sigma.fst k
    have hd : d = f := _root_.congrArg (fun z => z.2.1) k
    cases ha
    cases hb
    cases hc
    cases hd
    have hp : p.map (fun e => target e) = q.map (fun e => source e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    have hq : q.map (fun e => target e) = r.map (fun e => source e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj k).2)).2
    exact _root_.congrArg pack (Chain.zipOver_assoc
      (fun e => target e) (fun e => source e) (fun e f h => vertical e f h)
      (fun e f h => target_vertical e f h) (fun e f h => source_vertical e f h)
      (fun e f g h k => ih e f g h k) p q r hp hq)

/-- The adjacent composition with zero endpoints exposed for horizontal
composition. `pack_verticalFibre` identifies it with `vertical`. -/
noncomputable def verticalFibre {n : Nat} {G : GlobularSet.{u}} {a b : G.Cell 0}
    (p q : Horizontal (n + 1) G a b)
    (h : p.map (fun e => target e) = q.map (fun e => source e)) : Horizontal (n + 1) G a b :=
  Chain.zipOver (fun e => target e) (fun e => source e) (fun e f h => vertical e f h) p q h

theorem pack_verticalFibre {n : Nat} {G : GlobularSet.{u}} {a b : G.Cell 0}
    (p q : Horizontal (n + 1) G a b)
    (h : p.map (fun e => target e) = q.map (fun e => source e)) :
    pack (verticalFibre p q h) = vertical (pack p) (pack q) (_root_.congrArg pack h) := rfl

/-- Strict interchange between zero-boundary and adjacent-boundary
composition, in all dimensions at least two. -/
theorem vertical_horizontal_interchange {n : Nat} {G : GlobularSet.{u}} {a b c : G.Cell 0}
    (p q : Horizontal (n + 1) G a b) (r s : Horizontal (n + 1) G b c)
    (h : p.map (fun e => target e) = q.map (fun e => source e))
    (k : r.map (fun e => target e) = s.map (fun e => source e)) :
    verticalFibre (horizontal p r) (horizontal q s)
      ((Chain.map_append _ p r).trans ((_root_.congrArg₂ Chain.append h k).trans
        (Chain.map_append _ q s).symm)) =
      horizontal (verticalFibre p q h) (verticalFibre r s k) :=
  Chain.zipOver_append _ _ _ p q h r s k

/-- Source at dimension `k` of a diagram at dimension `n+k+1`.
The excess dimension `n+1` is arbitrary, not a fixed truncation bound. -/
def sourceAt : (k n : Nat) → {G : GlobularSet.{u}} → Pasting (n + k + 1) G → Pasting k G
  | 0, _, _, ⟨a, _, _⟩ => a
  | k + 1, n, G, ⟨a, b, p⟩ =>
      ⟨a, b, p.map (fun {x y} e => sourceAt k n (G := G.hom x y) e)⟩

/-- The target of a diagram at dimension `k`. -/
def targetAt : (k n : Nat) → {G : GlobularSet.{u}} → Pasting (n + k + 1) G → Pasting k G
  | 0, _, _, ⟨_, b, _⟩ => b
  | k + 1, n, G, ⟨a, b, p⟩ =>
      ⟨a, b, p.map (fun {x y} e => targetAt k n (G := G.hom x y) e)⟩

theorem sourceAt_map (k n : Nat) {G H : GlobularSet.{u}} (f : GlobularSet.Map G H)
    (p : Pasting (n + k + 1) G) : sourceAt k n (map f p) = map f (sourceAt k n p) := by
  induction k generalizing G H with
  | zero => rcases p with ⟨a, b, p⟩; rfl
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    exact _root_.congrArg pack (Chain.mapAlong_natural _ _ _ _ _
      (fun {x y} e => ih (f.hom x y) e) p)

theorem targetAt_map (k n : Nat) {G H : GlobularSet.{u}} (f : GlobularSet.Map G H)
    (p : Pasting (n + k + 1) G) : targetAt k n (map f p) = map f (targetAt k n p) := by
  induction k generalizing G H with
  | zero => rcases p with ⟨a, b, p⟩; rfl
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    exact _root_.congrArg pack (Chain.mapAlong_natural _ _ _ _ _
      (fun {x y} e => ih (f.hom x y) e) p)

theorem sourceAt_adjacent (k : Nat) {G : GlobularSet.{u}} (p : Pasting (0 + k + 1) G) :
    HEq (sourceAt k 0 p) (source p) := by
  induction k generalizing G with
  | zero => rcases p with ⟨a, b, p⟩; rfl
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    exact pack_heq (Nat.zero_add k).symm _ _
      (Chain.map_heq (by rw [Nat.zero_add]) _ _ (fun {x y} e => ih e) p)

theorem targetAt_adjacent (k : Nat) {G : GlobularSet.{u}} (p : Pasting (0 + k + 1) G) :
    HEq (targetAt k 0 p) (target p) := by
  induction k generalizing G with
  | zero => rcases p with ⟨a, b, p⟩; rfl
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    exact pack_heq (Nat.zero_add k).symm _ _
      (Chain.map_heq (by rw [Nat.zero_add]) _ _ (fun {x y} e => ih e) p)

theorem excess_succ_dimension (k n : Nat) : n + k + 2 = (n + 1) + k + 1 := by
  rw [Nat.succ_add]

/-- Increasing the dimension gap is exactly taking one more source in the
original globular tower; reindex changes dimension arithmetic only. -/
theorem sourceAt_step (k n : Nat) {G : GlobularSet.{u}} (p : Pasting (n + k + 2) G) :
    sourceAt k (n + 1) (reindex (excess_succ_dimension k n) p) = sourceAt k n (source p) := by
  induction k generalizing G with
  | zero => rcases p with ⟨a, b, p⟩; rfl
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    change sourceAt (k + 1) (n + 1)
      (reindex (_root_.congrArg Nat.succ (excess_succ_dimension k n)) (pack p)) = _
    rw [reindex_pack]
    change pack ((p.map (fun e => reindex (excess_succ_dimension k n) e)).map
      (fun e => sourceAt k (n + 1) e)) =
      pack ((p.map (fun e => source e)).map (fun e => sourceAt k n e))
    apply _root_.congrArg pack
    simp only [Chain.map_map]
    exact Chain.map_congr _ _ (fun e => ih e) p

theorem targetAt_step (k n : Nat) {G : GlobularSet.{u}} (p : Pasting (n + k + 2) G) :
    targetAt k (n + 1) (reindex (excess_succ_dimension k n) p) = targetAt k n (target p) := by
  induction k generalizing G with
  | zero => rcases p with ⟨a, b, p⟩; rfl
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    change targetAt (k + 1) (n + 1)
      (reindex (_root_.congrArg Nat.succ (excess_succ_dimension k n)) (pack p)) = _
    rw [reindex_pack]
    change pack ((p.map (fun e => reindex (excess_succ_dimension k n) e)).map
      (fun e => targetAt k (n + 1) e)) =
      pack ((p.map (fun e => target e)).map (fun e => targetAt k n e))
    apply _root_.congrArg pack
    simp only [Chain.map_map]
    exact Chain.map_congr _ _ (fun e => ih e) p

theorem sourceAt_globular (k n : Nat) {G : GlobularSet.{u}} (p : Pasting (n + k + 2) G) :
    sourceAt k n (source p) = sourceAt k n (target p) := by
  induction k generalizing G with
  | zero => rcases p with ⟨a, b, p⟩; rfl
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    apply _root_.congrArg pack
    simp only [Chain.map_map]
    exact Chain.map_congr _ _ (fun e => ih e) p

theorem targetAt_globular (k n : Nat) {G : GlobularSet.{u}} (p : Pasting (n + k + 2) G) :
    targetAt k n (source p) = targetAt k n (target p) := by
  induction k generalizing G with
  | zero => rcases p with ⟨a, b, p⟩; rfl
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    apply _root_.congrArg pack
    simp only [Chain.map_map]
    exact Chain.map_congr _ _ (fun e => ih e) p

theorem sourceAt_lower (k n : Nat) {G : GlobularSet.{u}} (p : Pasting (n + k + 2) G) :
    source (sourceAt (k + 1) n p) =
      sourceAt k (n + 1) (reindex (excess_succ_dimension k n) p) := by
  induction k generalizing G with
  | zero => rcases p with ⟨a, b, p⟩; rfl
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    change _ = sourceAt (k + 1) (n + 1)
      (reindex (_root_.congrArg Nat.succ (excess_succ_dimension k n)) (pack p))
    rw [reindex_pack]
    apply _root_.congrArg pack
    simp only [Chain.map_map]
    exact Chain.map_congr _ _ (fun e => ih e) p

theorem targetAt_lower (k n : Nat) {G : GlobularSet.{u}} (p : Pasting (n + k + 2) G) :
    target (targetAt (k + 1) n p) =
      targetAt k (n + 1) (reindex (excess_succ_dimension k n) p) := by
  induction k generalizing G with
  | zero => rcases p with ⟨a, b, p⟩; rfl
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    change _ = targetAt (k + 1) (n + 1)
      (reindex (_root_.congrArg Nat.succ (excess_succ_dimension k n)) (pack p))
    rw [reindex_pack]
    apply _root_.congrArg pack
    simp only [Chain.map_map]
    exact Chain.map_congr _ _ (fun e => ih e) p

/-- Direct identification with the existing tower's iterated source. -/
theorem sourceAt_eq_sourceIter (k n : Nat) {G : GlobularSet.{u}}
    (p : Pasting (n + k + 1) G) :
    sourceAt k n p = (globular G).sourceIter (n := k) (n + 1)
      (reindex (by omega) p) := by
  induction n with
  | zero =>
    change sourceAt k 0 p = source (reindex (_root_.congrArg Nat.succ (Nat.zero_add k)) p)
    rw [reindex_source (Nat.zero_add k)]
    exact eq_of_heq ((sourceAt_adjacent k p).trans (reindex_heq (Nat.zero_add k) (source p)).symm)
  | succ n ih =>
    let q := reindex (excess_succ_dimension k n).symm p
    have hs := sourceAt_step k n q
    have hc : reindex (excess_succ_dimension k n) q = p := by
      dsimp [q]
      rw [reindex_trans]
      rfl
    rw [hc] at hs
    refine hs.trans ((ih (source q)).trans ?_)
    change (globular G).sourceIter (n := k) (n + 1) (reindex _ (source q)) =
      (globular G).sourceIter (n := k) (n + 1) (source (reindex _ p))
    apply _root_.congrArg ((globular G).sourceIter (n := k) (n + 1))
    dsimp [q]
    rw [reindex_source (by omega), reindex_trans, reindex_source (by omega)]

theorem targetAt_eq_targetIter (k n : Nat) {G : GlobularSet.{u}}
    (p : Pasting (n + k + 1) G) :
    targetAt k n p = (globular G).targetIter (n := k) (n + 1)
      (reindex (by omega) p) := by
  induction n with
  | zero =>
    change targetAt k 0 p = target (reindex (_root_.congrArg Nat.succ (Nat.zero_add k)) p)
    rw [reindex_target (Nat.zero_add k)]
    exact eq_of_heq ((targetAt_adjacent k p).trans (reindex_heq (Nat.zero_add k) (target p)).symm)
  | succ n ih =>
    let q := reindex (excess_succ_dimension k n).symm p
    have hs := targetAt_step k n q
    have hc : reindex (excess_succ_dimension k n) q = p := by
      dsimp [q]
      rw [reindex_trans]
      rfl
    rw [hc] at hs
    refine hs.trans ((ih (target q)).trans ?_)
    change (globular G).targetIter (n := k) (n + 1) (reindex _ (target q)) =
      (globular G).targetIter (n := k) (n + 1) (target (reindex _ p))
    apply _root_.congrArg ((globular G).targetIter (n := k) (n + 1))
    dsimp [q]
    rw [reindex_target (by omega), reindex_trans, reindex_target (by omega)]

/-- Composition at an arbitrary lower boundary. Recursion is on the actual
boundary dimension, reducing to horizontal concatenation in each hom tower. -/
noncomputable def composeAt (k n : Nat) {G : GlobularSet.{u}}
    (p q : Pasting (n + k + 1) G) (h : targetAt k n p = sourceAt k n q) :
    Pasting (n + k + 1) G := by
  induction k generalizing G with
  | zero =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    change b = c at h
    cases h
    exact pack (horizontal p q)
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    have ha : a = c := _root_.congrArg Sigma.fst h
    have hb : b = d := _root_.congrArg (fun z => z.2.1) h
    cases ha
    cases hb
    have hp : p.map (fun e => targetAt k n e) = q.map (fun e => sourceAt k n e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    exact pack (Chain.zipOver (fun e => targetAt k n e) (fun e => sourceAt k n e)
      (fun {x y} e f he => ih (G := G.hom x y) e f he) p q hp)

theorem sourceAt_composeAt (k n : Nat) {G : GlobularSet.{u}}
    (p q : Pasting (n + k + 1) G) (h : targetAt k n p = sourceAt k n q) :
    sourceAt k n (composeAt k n p q h) = sourceAt k n p := by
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
    have hp : p.map (fun e => targetAt k n e) = q.map (fun e => sourceAt k n e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    exact _root_.congrArg pack (Chain.map_zipOver_left _ _ _ _ _
      (fun e f he => ih e f he) p q hp)

theorem targetAt_composeAt (k n : Nat) {G : GlobularSet.{u}}
    (p q : Pasting (n + k + 1) G) (h : targetAt k n p = sourceAt k n q) :
    targetAt k n (composeAt k n p q h) = targetAt k n q := by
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
    have hp : p.map (fun e => targetAt k n e) = q.map (fun e => sourceAt k n e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    exact _root_.congrArg pack (Chain.map_zipOver_right _ _ _ _ _
      (fun e f he => ih e f he) p q hp)

/-- The identity diagram over a `k`-cell in dimension `n+k+1`. -/
def identityAt : (k n : Nat) → {G : GlobularSet.{u}} → Pasting k G → Pasting (n + k + 1) G
  | 0, _, _, a => ⟨a, a, .nil a⟩
  | k + 1, n, G, ⟨a, b, p⟩ =>
      ⟨a, b, p.map (fun {x y} e => identityAt k n (G := G.hom x y) e)⟩

theorem map_identityAt (k n : Nat) {G H : GlobularSet.{u}} (f : GlobularSet.Map G H)
    (p : Pasting k G) : map f (identityAt k n p) = identityAt k n (map f p) := by
  induction k generalizing G H with
  | zero => rfl
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    apply _root_.congrArg pack
    exact (Chain.mapAlong_natural _ _ _ _ _ (fun {x y} e => (ih (f.hom x y) e).symm) p).symm

theorem sourceAt_identityAt (k n : Nat) {G : GlobularSet.{u}} (p : Pasting k G) :
    sourceAt k n (identityAt k n p) = p := by
  induction k generalizing G with
  | zero => rfl
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    exact _root_.congrArg pack ((Chain.map_map _ _ p).trans
      ((Chain.map_congr _ (fun e => e) (fun e => ih e) p).trans (Chain.map_id p)))

theorem targetAt_identityAt (k n : Nat) {G : GlobularSet.{u}} (p : Pasting k G) :
    targetAt k n (identityAt k n p) = p := by
  induction k generalizing G with
  | zero => rfl
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    exact _root_.congrArg pack ((Chain.map_map _ _ p).trans
      ((Chain.map_congr _ (fun e => e) (fun e => ih e) p).trans (Chain.map_id p)))

theorem composeAt_left_unit (k n : Nat) {G : GlobularSet.{u}} (p : Pasting (n + k + 1) G) :
    composeAt k n (identityAt k n (sourceAt k n p)) p
      (targetAt_identityAt k n (sourceAt k n p)) = p := by
  induction k generalizing G with
  | zero => rcases p with ⟨a, b, p⟩; rfl
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    simp only [identityAt, sourceAt, Chain.map_map]
    exact _root_.congrArg pack (Chain.zipOver_map_left
      (fun e => targetAt k n e) (fun e => sourceAt k n e) (fun e f h => composeAt k n e f h)
      (fun e => identityAt k n (sourceAt k n e)) (fun e => targetAt_identityAt k n (sourceAt k n e))
      (fun e => ih e) p)

theorem composeAt_right_unit (k n : Nat) {G : GlobularSet.{u}} (p : Pasting (n + k + 1) G) :
    composeAt k n p (identityAt k n (targetAt k n p))
      (sourceAt_identityAt k n (targetAt k n p)).symm = p := by
  induction k generalizing G with
  | zero =>
    rcases p with ⟨a, b, p⟩
    exact _root_.congrArg pack (Chain.append_nil p)
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    simp only [identityAt, targetAt, Chain.map_map]
    exact _root_.congrArg pack (Chain.zipOver_map_right
      (fun e => targetAt k n e) (fun e => sourceAt k n e) (fun e f h => composeAt k n e f h)
      (fun e => identityAt k n (targetAt k n e))
        (fun e => (sourceAt_identityAt k n (targetAt k n e)).symm)
      (fun e => ih e) p)

theorem composeAt_assoc (k n : Nat) {G : GlobularSet.{u}}
    (p q r : Pasting (n + k + 1) G)
    (h : targetAt k n p = sourceAt k n q) (j : targetAt k n q = sourceAt k n r) :
    composeAt k n (composeAt k n p q h) r ((targetAt_composeAt k n p q h).trans j) =
      composeAt k n p (composeAt k n q r j) (h.trans (sourceAt_composeAt k n q r j).symm) := by
  induction k generalizing G with
  | zero =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    rcases r with ⟨e, f, r⟩
    change b = c at h
    change d = e at j
    cases h
    cases j
    exact _root_.congrArg pack (Chain.append_assoc p q r)
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    rcases r with ⟨e, f, r⟩
    have ha : a = c := _root_.congrArg Sigma.fst h
    have hb : b = d := _root_.congrArg (fun z => z.2.1) h
    have hc : c = e := _root_.congrArg Sigma.fst j
    have hd : d = f := _root_.congrArg (fun z => z.2.1) j
    cases ha
    cases hb
    cases hc
    cases hd
    have hp : p.map (fun e => targetAt k n e) = q.map (fun e => sourceAt k n e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    have hq : q.map (fun e => targetAt k n e) = r.map (fun e => sourceAt k n e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj j).2)).2
    exact _root_.congrArg pack (Chain.zipOver_assoc
      (fun e => targetAt k n e) (fun e => sourceAt k n e) (fun e f h => composeAt k n e f h)
      (fun e f h => targetAt_composeAt k n e f h) (fun e f h => sourceAt_composeAt k n e f h)
      (fun e f g h j => ih e f g h j) p q r hp hq)

theorem map_composeAt (k n : Nat) {G H : GlobularSet.{u}} (f : GlobularSet.Map G H)
    (p q : Pasting (n + k + 1) G) (h : targetAt k n p = sourceAt k n q)
    (h' : targetAt k n (map f p) = sourceAt k n (map f q)) :
    map f (composeAt k n p q h) = composeAt k n (map f p) (map f q) h' := by
  induction k generalizing G H with
  | zero =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    change b = c at h
    cases h
    exact map_horizontal f p q
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    have ha : a = c := _root_.congrArg Sigma.fst h
    have hb : b = d := _root_.congrArg (fun z => z.2.1) h
    cases ha
    cases hb
    have hp : p.map (fun e => targetAt k n e) = q.map (fun e => sourceAt k n e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    have hp' : (p.mapAlong f.app (fun {x y} e => map (f.hom x y) e)).map (fun e => targetAt k n e) =
        (q.mapAlong f.app (fun {x y} e => map (f.hom x y) e)).map (fun e => sourceAt k n e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h').2)).2
    exact _root_.congrArg (pack (G := H)) (Chain.mapAlong_zipOver
      (F := fun x y => Pasting (n + k + 1) (H.hom x y)) f.app
      (fun {x y} e => map (f.hom x y) e)
      (fun e => targetAt k n e) (fun e => sourceAt k n e)
      (fun e => targetAt k n e) (fun e => sourceAt k n e)
      (fun e d h => composeAt k n e d h) (fun e d h => composeAt k n e d h)
      (fun {x y} e d h j => ih (f.hom x y) e d h j) p q hp hp')

/-- Relabelling supplies its own composability proof from the original one. -/
theorem map_composeAt_natural (k n : Nat) {G H : GlobularSet.{u}} (f : GlobularSet.Map G H)
    (p q : Pasting (n + k + 1) G) (h : targetAt k n p = sourceAt k n q) :
    map f (composeAt k n p q h) = composeAt k n (map f p) (map f q)
      ((targetAt_map k n f p).trans ((_root_.congrArg (map f) h).trans (sourceAt_map k n f q).symm))
      :=
  map_composeAt k n f p q h _

/-- Adjacent source, indexed so the dimension gap decreases without hiding
arithmetic casts inside a composition. `dropSource_eq` identifies this with
the existing source operation. -/
def dropSource : (k n : Nat) → {G : GlobularSet.{u}} →
    Pasting ((n + 1) + k + 1) G → Pasting (n + k + 1) G
  | 0, _, _, p => source p
  | k + 1, n, G, ⟨a, b, p⟩ =>
      ⟨a, b, p.map (fun {x y} e => dropSource k n (G := G.hom x y) e)⟩

/-- The target of a diagram, with its dimension written as `n + k + 1`. -/
def dropTarget : (k n : Nat) → {G : GlobularSet.{u}} →
    Pasting ((n + 1) + k + 1) G → Pasting (n + k + 1) G
  | 0, _, _, p => target p
  | k + 1, n, G, ⟨a, b, p⟩ =>
      ⟨a, b, p.map (fun {x y} e => dropTarget k n (G := G.hom x y) e)⟩

theorem dropSource_eq (k n : Nat) {G : GlobularSet.{u}} (p : Pasting ((n + 1) + k + 1) G) :
    dropSource k n p = source (reindex (excess_succ_dimension k n).symm p) := by
  induction k generalizing G with
  | zero => rfl
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    change _ = source (reindex (_root_.congrArg Nat.succ (excess_succ_dimension k n).symm) (pack p))
    rw [reindex_pack (excess_succ_dimension k n).symm]
    apply _root_.congrArg pack
    exact (Chain.map_congr _ _ (fun e => ih e) p).trans (Chain.map_map _ _ p).symm

theorem dropTarget_eq (k n : Nat) {G : GlobularSet.{u}} (p : Pasting ((n + 1) + k + 1) G) :
    dropTarget k n p = target (reindex (excess_succ_dimension k n).symm p) := by
  induction k generalizing G with
  | zero => rfl
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    change _ = target (reindex (_root_.congrArg Nat.succ (excess_succ_dimension k n).symm) (pack p))
    rw [reindex_pack (excess_succ_dimension k n).symm]
    apply _root_.congrArg pack
    exact (Chain.map_congr _ _ (fun e => ih e) p).trans (Chain.map_map _ _ p).symm

theorem sourceAt_dropSource (k n : Nat) {G : GlobularSet.{u}} (p : Pasting ((n + 1) + k + 1) G) :
    sourceAt k n (dropSource k n p) = sourceAt k (n + 1) p := by
  induction k generalizing G with
  | zero => rcases p with ⟨a, b, p⟩; rfl
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    exact _root_.congrArg pack ((Chain.map_map _ _ p).trans (Chain.map_congr _ _ (fun e => ih e) p))

theorem targetAt_dropSource (k n : Nat) {G : GlobularSet.{u}} (p : Pasting ((n + 1) + k + 1) G) :
    targetAt k n (dropSource k n p) = targetAt k (n + 1) p := by
  induction k generalizing G with
  | zero => rcases p with ⟨a, b, p⟩; rfl
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    exact _root_.congrArg pack ((Chain.map_map _ _ p).trans (Chain.map_congr _ _ (fun e => ih e) p))

theorem sourceAt_dropTarget (k n : Nat) {G : GlobularSet.{u}} (p : Pasting ((n + 1) + k + 1) G) :
    sourceAt k n (dropTarget k n p) = sourceAt k (n + 1) p := by
  induction k generalizing G with
  | zero => rcases p with ⟨a, b, p⟩; rfl
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    exact _root_.congrArg pack ((Chain.map_map _ _ p).trans (Chain.map_congr _ _ (fun e => ih e) p))

theorem targetAt_dropTarget (k n : Nat) {G : GlobularSet.{u}} (p : Pasting ((n + 1) + k + 1) G) :
    targetAt k n (dropTarget k n p) = targetAt k (n + 1) p := by
  induction k generalizing G with
  | zero => rcases p with ⟨a, b, p⟩; rfl
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    exact _root_.congrArg pack ((Chain.map_map _ _ p).trans (Chain.map_congr _ _ (fun e => ih e) p))

theorem dropSource_composeAt (k n : Nat) {G : GlobularSet.{u}}
    (p q : Pasting ((n + 1) + k + 1) G) (h : targetAt k (n + 1) p = sourceAt k (n + 1) q)
    (h' : targetAt k n (dropSource k n p) = sourceAt k n (dropSource k n q)) :
    dropSource k n (composeAt k (n + 1) p q h) =
      composeAt k n (dropSource k n p) (dropSource k n q) h' := by
  induction k generalizing G with
  | zero =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    change b = c at h
    cases h
    exact source_horizontal p q
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    have ha : a = c := _root_.congrArg Sigma.fst h
    have hb : b = d := _root_.congrArg (fun z => z.2.1) h
    cases ha
    cases hb
    have hp : p.map (fun e => targetAt k (n + 1) e) = q.map (fun e => sourceAt k (n + 1) e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    have hp' : (p.map (fun e => dropSource k n e)).map (fun e => targetAt k n e) =
        (q.map (fun e => dropSource k n e)).map (fun e => sourceAt k n e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h').2)).2
    exact _root_.congrArg pack (Chain.map_zipOver
      (fun e => targetAt k (n + 1) e) (fun e => sourceAt k (n + 1) e)
      (fun e => targetAt k n e) (fun e => sourceAt k n e)
      (fun e d h => composeAt k (n + 1) e d h) (fun e d h => composeAt k n e d h)
      (fun e => dropSource k n e) (fun e d h j => ih e d h j) p q hp hp')

theorem dropTarget_composeAt (k n : Nat) {G : GlobularSet.{u}}
    (p q : Pasting ((n + 1) + k + 1) G) (h : targetAt k (n + 1) p = sourceAt k (n + 1) q)
    (h' : targetAt k n (dropTarget k n p) = sourceAt k n (dropTarget k n q)) :
    dropTarget k n (composeAt k (n + 1) p q h) =
      composeAt k n (dropTarget k n p) (dropTarget k n q) h' := by
  induction k generalizing G with
  | zero =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    change b = c at h
    cases h
    exact target_horizontal p q
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    have ha : a = c := _root_.congrArg Sigma.fst h
    have hb : b = d := _root_.congrArg (fun z => z.2.1) h
    cases ha
    cases hb
    have hp : p.map (fun e => targetAt k (n + 1) e) = q.map (fun e => sourceAt k (n + 1) e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    have hp' : (p.map (fun e => dropTarget k n e)).map (fun e => targetAt k n e) =
        (q.map (fun e => dropTarget k n e)).map (fun e => sourceAt k n e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h').2)).2
    exact _root_.congrArg pack (Chain.map_zipOver
      (fun e => targetAt k (n + 1) e) (fun e => sourceAt k (n + 1) e)
      (fun e => targetAt k n e) (fun e => sourceAt k n e)
      (fun e d h => composeAt k (n + 1) e d h) (fun e d h => composeAt k n e d h)
      (fun e => dropTarget k n e) (fun e d h j => ih e d h j) p q hp hp')

/-- Adjacent source preserves composition with a derived, not assumed,
lower-dimensional composability witness. -/
theorem dropSource_composeAt_boundary (k n : Nat) {G : GlobularSet.{u}}
    (p q : Pasting ((n + 1) + k + 1) G) (h : targetAt k (n + 1) p = sourceAt k (n + 1) q) :
    dropSource k n (composeAt k (n + 1) p q h) =
      composeAt k n (dropSource k n p) (dropSource k n q)
        ((targetAt_dropSource k n p).trans (h.trans (sourceAt_dropSource k n q).symm)) :=
  dropSource_composeAt k n p q h _

theorem dropTarget_composeAt_boundary (k n : Nat) {G : GlobularSet.{u}}
    (p q : Pasting ((n + 1) + k + 1) G) (h : targetAt k (n + 1) p = sourceAt k (n + 1) q) :
    dropTarget k n (composeAt k (n + 1) p q h) =
      composeAt k n (dropTarget k n p) (dropTarget k n q)
        ((targetAt_dropTarget k n p).trans (h.trans (sourceAt_dropTarget k n q).symm)) :=
  dropTarget_composeAt k n p q h _

theorem dropSource_identityAt (k n : Nat) {G : GlobularSet.{u}} (p : Pasting k G) :
    dropSource k n (identityAt k (n + 1) p) = identityAt k n p := by
  induction k generalizing G with
  | zero => rfl
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    exact _root_.congrArg pack ((Chain.map_map _ _ p).trans (Chain.map_congr _ _ (fun e => ih e) p))

theorem dropTarget_identityAt (k n : Nat) {G : GlobularSet.{u}} (p : Pasting k G) :
    dropTarget k n (identityAt k (n + 1) p) = identityAt k n p := by
  induction k generalizing G with
  | zero => rfl
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    exact _root_.congrArg pack ((Chain.map_map _ _ p).trans (Chain.map_congr _ _ (fun e => ih e) p))

/-- The general operation at the zero boundary is exactly horizontal
concatenation on the existing endpoint fibre. -/
theorem composeAt_horizontal (n : Nat) {G : GlobularSet.{u}} {a b c : G.Cell 0}
    (p : Horizontal n G a b) (q : Horizontal n G b c) :
    composeAt 0 n (pack p) (pack q) rfl = pack (horizontal p q) := rfl

/-- At gap one, the general operation is the previously verified adjacent
composition on the very same cells. -/
theorem composeAt_adjacent (k : Nat) {G : GlobularSet.{u}} (p q : Pasting (0 + k + 1) G)
    (h : targetAt k 0 p = sourceAt k 0 q) (h' : target p = source q) :
    composeAt k 0 p q h = vertical p q h' := by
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
    have hp : p.map (fun e => targetAt k 0 e) = q.map (fun e => sourceAt k 0 e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    have hp' : p.map (fun e => target e) = q.map (fun e => source e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h').2)).2
    exact _root_.congrArg pack (Chain.zipOver_congr
      (fun e => targetAt k 0 e) (fun e => sourceAt k 0 e)
      (fun e => target e) (fun e => source e)
      (fun e d h => composeAt k 0 e d h) (fun e d h => vertical e d h)
      (fun e d h j => ih e d h j) p q hp hp')

theorem composeAt_adjacent_eq (k : Nat) {G : GlobularSet.{u}} (p q : Pasting (0 + k + 1) G)
    (h : targetAt k 0 p = sourceAt k 0 q) :
    composeAt k 0 p q h = vertical p q
      (eq_of_heq ((targetAt_adjacent k p).symm.trans ((heq_of_eq h).trans (sourceAt_adjacent k q))))
      :=
  composeAt_adjacent k p q h _

theorem identityAt_adjacent (k : Nat) {G : GlobularSet.{u}} (p : Pasting k G) :
    HEq (identityAt k 0 p) (identity p) := by
  induction k generalizing G with
  | zero => rfl
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    exact pack_heq (_root_.congrArg Nat.succ (Nat.zero_add k)) _ _
      (Chain.map_heq (by rw [Nat.zero_add]) _ _ (fun e => ih e) p)

/-- The higher identities are iterates of the existing identity operation. -/
theorem identityAt_step (k n : Nat) {G : GlobularSet.{u}} (p : Pasting k G) :
    reindex (excess_succ_dimension k n) (identity (identityAt k n p)) = identityAt k (n + 1) p := by
  induction k generalizing G with
  | zero => rfl
  | succ k ih =>
    rcases p with ⟨a, b, p⟩
    change reindex (_root_.congrArg Nat.succ (excess_succ_dimension k n))
      (pack ((p.map (fun e => identityAt k n e)).map (fun e => identity e))) = _
    rw [reindex_pack (excess_succ_dimension k n)]
    apply _root_.congrArg pack
    simp only [Chain.map_map]
    exact Chain.map_congr _ _ (fun e => ih e) p

/-- General composition with zero endpoints exposed. Packing recovers the
same `composeAt` operation, now at boundary dimension `k+1`. -/
noncomputable def composeAtFibre (k n : Nat) {G : GlobularSet.{u}} {a b : G.Cell 0}
    (p q : Horizontal (n + k + 1) G a b)
    (h : p.map (fun e => targetAt k n e) = q.map (fun e => sourceAt k n e)) :
    Horizontal (n + k + 1) G a b :=
  Chain.zipOver (fun e => targetAt k n e) (fun e => sourceAt k n e)
    (fun e d h => composeAt k n e d h) p q h

theorem pack_composeAtFibre (k n : Nat) {G : GlobularSet.{u}} {a b : G.Cell 0}
    (p q : Horizontal (n + k + 1) G a b)
    (h : p.map (fun e => targetAt k n e) = q.map (fun e => sourceAt k n e)) :
    pack (composeAtFibre k n p q h) = composeAt (k + 1) n (pack p) (pack q)
    (_root_.congrArg pack h) := rfl

/-- Interchange with the zero-boundary composition holds for every higher
boundary, not only the adjacent one. -/
theorem composeAt_horizontal_interchange (k n : Nat) {G : GlobularSet.{u}} {a b c : G.Cell 0}
    (p q : Horizontal (n + k + 1) G a b) (r s : Horizontal (n + k + 1) G b c)
    (h : p.map (fun e => targetAt k n e) = q.map (fun e => sourceAt k n e))
    (j : r.map (fun e => targetAt k n e) = s.map (fun e => sourceAt k n e)) :
    composeAtFibre k n (horizontal p r) (horizontal q s)
      ((Chain.map_append _ p r).trans ((_root_.congrArg₂ Chain.append h j).trans
        (Chain.map_append _ q s).symm)) =
      horizontal (composeAtFibre k n p q h) (composeAtFibre k n r s j) :=
  Chain.zipOver_append _ _ _ p q h r s j

/-- A lower boundary of a positive dimension, indexed without arithmetic
casts. This is an index for the existing pasting carrier, not a new tower. -/
inductive Cut : Nat → Type where
  | bottom {n : Nat} : Cut (n + 1)
  | lift {n : Nat} : Cut n → Cut (n + 1)

/-- The dimension of the boundary that a cut composes along. -/
def Cut.height : {n : Nat} → Cut n → Nat
  | _, .bottom => 0
  | _, .lift c => c.height + 1

/-- The cut at dimension `k` for cells of dimension `n + k + 1`. -/
def Cut.at : (k n : Nat) → Cut (n + k + 1)
  | 0, _ => .bottom
  | k + 1, n => .lift (Cut.at k n)

end Pasting
end ComputationalPaths.Path.OmegaFoundations
