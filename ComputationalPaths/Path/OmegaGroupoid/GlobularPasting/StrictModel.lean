/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.OmegaGroupoid.GlobularPasting.Flattening

/-!
# Strict models and the free construction

Globular sets with strict compositions and identities, their maps, and the adjunction between the
free model and the forgetful functor.
-/

namespace ComputationalPaths.Path.OmegaFoundations

universe u v w u₁

namespace Pasting

/-- Adjacent identities with their two boundary equations, independently of
cut identities, strict composition laws, and any higher filling hypothesis. -/
structure AdjacentIdentities (G : GlobularSet.{u}) where
  identity : {n : Nat} → G.Cell n → G.Cell (n + 1)
  source_identity : ∀ {n} (p : G.Cell n), G.source (identity p) = p
  target_identity : ∀ {n} (p : G.Cell n), G.target (identity p) = p

namespace AdjacentIdentities

@[ext] theorem ext {G : GlobularSet.{u}} (I J : AdjacentIdentities G)
    (h : @I.identity = @J.identity) : I = J := by
  cases I
  cases J
  cases h
  rfl

/-- The iterated identity on a cell, from dimension `n` up to dimension `m`. -/
def extend {G : GlobularSet.{u}} (I : AdjacentIdentities G) {n m : Nat}
    (h : n ≤ m) (p : G.Cell n) : G.Cell m := Nat.leRecOn h I.identity p

theorem extend_refl {G : GlobularSet.{u}} (I : AdjacentIdentities G) {n : Nat}
    (p : G.Cell n) : I.extend (Nat.le_refl n) p = p := Nat.leRecOn_self p

theorem extend_succ {G : GlobularSet.{u}} (I : AdjacentIdentities G) {n m : Nat}
    (h : n ≤ m) (p : G.Cell n) :
    I.extend (Nat.le_succ_of_le h) p = I.identity (I.extend h p) := Nat.leRecOn_succ h p

theorem extend_trans {G : GlobularSet.{u}} (I : AdjacentIdentities G) {n m k : Nat}
    (h : n ≤ m) (j : m ≤ k) (p : G.Cell n) :
    I.extend j (I.extend h p) = I.extend (Nat.le_trans h j) p := (Nat.leRecOn_trans h j p).symm

theorem extend_heq {G : GlobularSet.{u}} (I : AdjacentIdentities G) {n m n' m' : Nat}
    (hn : n = n') (hm : m = m') (h : n ≤ m) (j : n' ≤ m')
    (p : G.Cell n) (q : G.Cell n') (hp : HEq p q) : HEq (I.extend h p) (I.extend j q) := by
  cases hn
  cases hm
  cases eq_of_heq hp
  rfl

theorem source_extend {G : GlobularSet.{u}} (I : AdjacentIdentities G) {n m : Nat}
    (h : n ≤ m) (p : G.Cell n) : G.source (I.extend (Nat.le_succ_of_le h) p) = I.extend h p := by
  rw [I.extend_succ, I.source_identity]

theorem target_extend {G : GlobularSet.{u}} (I : AdjacentIdentities G) {n m : Nat}
    (h : n ≤ m) (p : G.Cell n) : G.target (I.extend (Nat.le_succ_of_le h) p) = I.extend h p := by
  rw [I.extend_succ, I.target_identity]

theorem source_extend_cut {G : GlobularSet.{u}} (I : AdjacentIdentities G) {n m : Nat}
    (h : n < m) (c : Cut m) (hc : c.height = n) (p : G.Cell n) :
    HEq (CutBoundary.source c G (I.extend h.le p)) p := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | rfl
    · let d : Cut m := Cut.ofFin ⟨n, hlt⟩
      have hd : d.height = n := Cut.height_ofFin _
      exact (CutBoundary.source_heq G rfl c d.up
        (hc.trans (d.height_up.trans hd).symm) _ _ HEq.rfl).trans
        ((CutBoundary.source_up_source G d _).symm.trans
          ((heq_of_eq (_root_.congrArg (CutBoundary.source d G) (I.source_extend hlt.le p))).trans
            (ih hlt d hd)))
    · have he : c = Cut.top n := Cut.height_injective (hc.trans (Cut.height_top n).symm)
      cases he
      exact (CutBoundary.source_top G _).trans
        (heq_of_eq ((I.source_extend (Nat.le_refl n) p).trans (I.extend_refl p)))

theorem target_extend_cut {G : GlobularSet.{u}} (I : AdjacentIdentities G) {n m : Nat}
    (h : n < m) (c : Cut m) (hc : c.height = n) (p : G.Cell n) :
    HEq (CutBoundary.target c G (I.extend h.le p)) p := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | rfl
    · let d : Cut m := Cut.ofFin ⟨n, hlt⟩
      have hd : d.height = n := Cut.height_ofFin _
      exact (CutBoundary.target_heq G rfl c d.up
        (hc.trans (d.height_up.trans hd).symm) _ _ HEq.rfl).trans
        ((CutBoundary.target_up_target G d _).symm.trans
          ((heq_of_eq (_root_.congrArg (CutBoundary.target d G) (I.target_extend hlt.le p))).trans
            (ih hlt d hd)))
    · have he : c = Cut.top n := Cut.height_injective (hc.trans (Cut.height_top n).symm)
      cases he
      exact (CutBoundary.target_top G _).trans
        (heq_of_eq ((I.target_extend (Nat.le_refl n) p).trans (I.extend_refl p)))

/-- Every higher identity is constructed from the adjacent identity map. -/
def cutUnit {G : GlobularSet.{u}} (I : AdjacentIdentities G) {n : Nat}
    (c : Cut n) (p : G.Cell c.height) : G.Cell n := I.extend c.height_lt.le p

theorem source_cutUnit {G : GlobularSet.{u}} (I : AdjacentIdentities G) {n : Nat}
    (c : Cut n) (p : G.Cell c.height) : CutBoundary.source c G (I.cutUnit c p) = p :=
  eq_of_heq (I.source_extend_cut c.height_lt c rfl p)

theorem target_cutUnit {G : GlobularSet.{u}} (I : AdjacentIdentities G) {n : Nat}
    (c : Cut n) (p : G.Cell c.height) : CutBoundary.target c G (I.cutUnit c p) = p :=
  eq_of_heq (I.target_extend_cut c.height_lt c rfl p)

theorem source_cutUnit_raise {G : GlobularSet.{u}} (I : AdjacentIdentities G) {n : Nat}
    {c : Cut n} {d : Cut (n + 1)} (w : Cut.Raise c d)
    (p : G.Cell c.height) (q : G.Cell d.height) (hp : HEq p q) :
    G.source (I.cutUnit d q) = I.cutUnit c p := by
  have hd : d.height ≤ n := by rw [← w.height_eq]; exact c.height_lt.le
  exact (I.source_extend hd q).trans
    (eq_of_heq (I.extend_heq w.height_eq.symm rfl hd c.height_lt.le q p hp.symm))

theorem target_cutUnit_raise {G : GlobularSet.{u}} (I : AdjacentIdentities G) {n : Nat}
    {c : Cut n} {d : Cut (n + 1)} (w : Cut.Raise c d)
    (p : G.Cell c.height) (q : G.Cell d.height) (hp : HEq p q) :
    G.target (I.cutUnit d q) = I.cutUnit c p := by
  have hd : d.height ≤ n := by rw [← w.height_eq]; exact c.height_lt.le
  exact (I.target_extend hd q).trans
    (eq_of_heq (I.extend_heq w.height_eq.symm rfl hd c.height_lt.le q p hp.symm))

/-- Nested cut identities reduce to a single identity extension. This is
derived from iteration, not required as additional structure. -/
theorem cutUnit_cutUnit {G : GlobularSet.{u}} (I : AdjacentIdentities G) {n : Nat}
    {c d : Cut n} (w : Cut.Below c d) (p : G.Cell w.restrict.height)
    (q : G.Cell c.height) (hp : HEq p q) :
    I.cutUnit d (I.cutUnit w.restrict p) = I.cutUnit c q := by
  exact eq_of_heq ((heq_of_eq (I.extend_trans w.restrict.height_lt.le d.height_lt.le p)).trans
    (I.extend_heq w.restrict_height rfl _ _ p q hp))

/-- Identity extension retains both boundaries at any lower composition
axis; no compatibility with composition is assumed here. -/
theorem extend_boundaries {G : GlobularSet.{u}} (I : AdjacentIdentities G) {n m : Nat}
    (hnm : n ≤ m) (c : Cut n) (d : Cut m) (hd : c.height = d.height) (p : G.Cell n) :
    HEq (CutBoundary.source d G (I.extend hnm p)) (CutBoundary.source c G p) ∧
      HEq (CutBoundary.target d G (I.extend hnm p)) (CutBoundary.target c G p) := by
  induction m, hnm using Nat.le_induction with
  | base =>
    cases Cut.height_injective hd
    rw [I.extend_refl]
    exact ⟨HEq.rfl, HEq.rfl⟩
  | succ m hnm ih =>
    let e : Cut m := Cut.ofFin ⟨c.height, Nat.lt_of_lt_of_le c.height_lt hnm⟩
    have he : e.height = c.height := Cut.height_ofFin _
    have he' : d.height = e.up.height := hd.symm.trans (e.height_up.trans he).symm
    have hb := ih e he.symm
    constructor
    · exact (CutBoundary.source_heq G rfl d e.up he' _ _ HEq.rfl).trans
        ((CutBoundary.source_up_source G e _).symm.trans
          ((heq_of_eq (_root_.congrArg (CutBoundary.source e G)
            (I.source_extend hnm p))).trans hb.1))
    · exact (CutBoundary.target_heq G rfl d e.up he' _ _ HEq.rfl).trans
        ((CutBoundary.target_up_target G e _).symm.trans
          ((heq_of_eq (_root_.congrArg (CutBoundary.target e G)
            (I.target_extend hnm p))).trans hb.2))

theorem extend_matching {G : GlobularSet.{u}} (I : AdjacentIdentities G) {n m : Nat}
    (hnm : n ≤ m) (c : Cut n) (d : Cut m) (hd : c.height = d.height) (p q : G.Cell n)
    (h : CutBoundary.target c G p = CutBoundary.source c G q) :
    CutBoundary.target d G (I.extend hnm p) = CutBoundary.source d G (I.extend hnm q) :=
  eq_of_heq ((I.extend_boundaries hnm c d hd p).2.trans
    ((heq_of_eq h).trans (I.extend_boundaries hnm c d hd q).1.symm))

/-- Preserving the adjacent identity forces preservation of every iterated
identity, with no separately assumed higher-unit compatibility. -/
theorem map_extend {G H : GlobularSet.{u}} (I : AdjacentIdentities G) (J : AdjacentIdentities H)
    (f : GlobularSet.Map G H)
    (hf : ∀ {n} (p : G.Cell n), f.app (I.identity p) = J.identity (f.app p))
    {n m : Nat} (h : n ≤ m) (p : G.Cell n) :
    f.app (I.extend h p) = J.extend h (f.app p) := by
  induction m, h using Nat.le_induction with
  | base => rw [I.extend_refl, J.extend_refl]
  | succ m h ih => rw [I.extend_succ h, J.extend_succ h, hf, ih]

end AdjacentIdentities

/-- Binary composition data without separately stored higher identities. -/
structure CutCompositions (G : GlobularSet.{u}) where
  compose : {n : Nat} → (c : Cut n) → (p q : G.Cell n) →
    CutBoundary.target c G p = CutBoundary.source c G q → G.Cell n
  source_compose : ∀ {n} (c : Cut n) (p q : G.Cell n) h,
    CutBoundary.source c G (compose c p q h) = CutBoundary.source c G p
  target_compose : ∀ {n} (c : Cut n) (p q : G.Cell n) h,
    CutBoundary.target c G (compose c p q h) = CutBoundary.target c G q

@[ext] theorem CutCompositions.ext {G : GlobularSet.{u}} (C D : CutCompositions G)
    (h : @C.compose = @D.compose) : C = D := by
  cases C
  cases D
  cases h
  rfl

/-- Cut operations from compositions and adjacent identities. -/
def CutCompositions.withIdentities {G : GlobularSet.{u}} (D : CutCompositions G)
    (I : AdjacentIdentities G) : CutOperations G where
  compose := D.compose
  source_compose := D.source_compose
  target_compose := D.target_compose
  unit := I.cutUnit
  source_unit := I.source_cutUnit
  target_unit := I.target_cutUnit

theorem CutCompositions.compose_heq {G : GlobularSet.{u}} (D : CutCompositions G)
    {n m : Nat} (hnm : n = m) (c : Cut n) (d : Cut m) (hc : c.height = d.height)
    (p q : G.Cell n) (r s : G.Cell m) (hp : HEq p r) (hq : HEq q s) h h' :
    HEq (D.compose c p q h) (D.compose d r s h') := by
  cases hnm
  cases Cut.height_injective hc
  cases eq_of_heq hp
  cases eq_of_heq hq
  rfl

/-- A strict presentation uses adjacent identity and binary compositions;
all higher identities in its laws are generated by iteration. The structural
axis index is equivalent to the ordinary `k < n` index by `Cut.finEquiv`. -/
structure StrictPresentation (G : GlobularSet.{u}) where
  identities : AdjacentIdentities G
  compositions : CutCompositions G
  source_compose : ∀ {n} {c : Cut n} {d : Cut (n + 1)} (_w : Cut.Raise c d)
    (p q : G.Cell (n + 1)) h h',
    G.source (compositions.compose d p q h) = compositions.compose c (G.source p) (G.source q) h'
  target_compose : ∀ {n} {c : Cut n} {d : Cut (n + 1)} (_w : Cut.Raise c d)
    (p q : G.Cell (n + 1)) h h',
    G.target (compositions.compose d p q h) = compositions.compose c (G.target p) (G.target q) h'
  leftUnital : (compositions.withIdentities identities).LeftUnital
  rightUnital : (compositions.withIdentities identities).RightUnital
  associative : (compositions.withIdentities identities).Associative
  interchange : (compositions.withIdentities identities).Interchange
  nullary_exchange : ∀ {n} (c : Cut n) (p q : G.Cell n) h h',
    identities.identity (compositions.compose c p q h) =
      compositions.compose c.up (identities.identity p) (identities.identity q) h'

namespace StrictPresentation

@[ext] theorem ext {G : GlobularSet.{u}} (S T : StrictPresentation G)
    (hi : S.identities = T.identities) (hc : S.compositions = T.compositions) : S = T := by
  cases S
  cases T
  cases hi
  cases hc
  rfl

/-- The cut operations of a strict presentation. -/
def operations {G : GlobularSet.{u}} (S : StrictPresentation G) : CutOperations G :=
  S.compositions.withIdentities S.identities

theorem compatible {G : GlobularSet.{u}} (S : StrictPresentation G) : S.operations.Compatible where
  source_compose := S.source_compose
  target_compose := S.target_compose
  source_unit := S.identities.source_cutUnit_raise
  target_unit := S.identities.target_cutUnit_raise

/-- Iterated nullary exchange supplies preservation by identity extension
through every dimension gap, with matching derived from the input cells. -/
theorem extend_compose {G : GlobularSet.{u}} (S : StrictPresentation G) {n m : Nat}
    (hnm : n ≤ m) (c : Cut n) (d : Cut m) (hd : c.height = d.height)
    (p q : G.Cell n) h h' :
    S.identities.extend hnm (S.compositions.compose c p q h) =
      S.compositions.compose d (S.identities.extend hnm p) (S.identities.extend hnm q) h' := by
  induction m, hnm using Nat.le_induction with
  | base =>
    simp only [S.identities.extend_refl]
    exact eq_of_heq (S.compositions.compose_heq rfl c d hd p q p q HEq.rfl HEq.rfl h _)
  | succ m hnm ih =>
    let e : Cut m := Cut.ofFin ⟨c.height, Nat.lt_of_lt_of_le c.height_lt hnm⟩
    have he : e.height = c.height := Cut.height_ofFin _
    have hm := S.identities.extend_matching hnm c e he.symm p q h
    have hu := S.identities.extend_matching (Nat.le_succ_of_le hnm) c e.up
      (e.height_up.trans he).symm p q h
    rw [S.identities.extend_succ hnm p, S.identities.extend_succ hnm q] at hu
    calc
      S.identities.extend (Nat.le_succ_of_le hnm) (S.compositions.compose c p q h) =
          S.identities.identity (S.identities.extend hnm (S.compositions.compose c p q h)) :=
        S.identities.extend_succ hnm _
      _ = S.identities.identity
          (S.compositions.compose e (S.identities.extend hnm p) (S.identities.extend hnm q) hm) :=
        _root_.congrArg S.identities.identity (ih e he.symm hm)
      _ = S.compositions.compose e.up
          (S.identities.identity (S.identities.extend hnm p))
          (S.identities.identity (S.identities.extend hnm q)) hu := S.nullary_exchange e _ _ hm hu
      _ = _ := eq_of_heq (S.compositions.compose_heq rfl e.up d
        ((e.height_up.trans he).trans hd) _ _ _ _
        (heq_of_eq (S.identities.extend_succ hnm p).symm)
        (heq_of_eq (S.identities.extend_succ hnm q).symm) hu h')

theorem unitCompatible {G : GlobularSet.{u}} (S : StrictPresentation G) :
    S.operations.UnitCompatible where
  compose w p q h h' := S.extend_compose _ w.restrict _ w.restrict_height p q h h'
  unit := S.identities.cutUnit_cutUnit

/-- Higher-cut idempotence of a lower identity is a consequence of the
ordinary unit law and identity iteration, not an extra strict axiom. -/
theorem unitIdempotent {G : GlobularSet.{u}} (S : StrictPresentation G) :
    S.operations.UnitIdempotent := by
  intro n c d w p h
  let r := CutBoundary.castCell G w.restrict_height.symm p
  let e := S.identities.cutUnit w.restrict r
  have hx : S.identities.cutUnit d e = S.identities.cutUnit c p :=
    S.identities.cutUnit_cutUnit w r p (CutBoundary.castCell_heq _ _ p)
  have hs : CutBoundary.source d G (S.identities.cutUnit c p) = e :=
    (_root_.congrArg (CutBoundary.source d G) hx.symm).trans (S.identities.source_cutUnit d e)
  have he := S.leftUnital d (S.identities.cutUnit c p)
  change S.compositions.compose d (S.identities.cutUnit d
    (CutBoundary.source d G (S.identities.cutUnit c p))) (S.identities.cutUnit c p) _ = _ at he
  have hu := (_root_.congrArg (S.identities.cutUnit d) hs).trans hx
  have hz := S.compositions.compose_heq rfl d d rfl _ _ _ _
    (heq_of_eq hu) HEq.rfl
    (S.operations.target_unit d (CutBoundary.source d G (S.identities.cutUnit c p))) h
  exact (eq_of_heq hz).symm.trans he

end StrictPresentation

/-- Bundled models of the explicitly verified cut laws. This name deliberately
does not identify them with an external presentation of strict omega-categories. -/
structure CutModel where
  carrier : GlobularSet.{u}
  operations : CutOperations carrier
  compatible : operations.Compatible
  leftUnital : operations.LeftUnital
  rightUnital : operations.RightUnital
  associative : operations.Associative
  interchange : operations.Interchange
  unitIdempotent : operations.UnitIdempotent
  unitCompatible : operations.UnitCompatible

/-- The adjacent-identity strict presentation reconstructs every cut law
required by the verified free-model adjunction. -/
def StrictPresentation.toCutModel {G : GlobularSet.{u}} (S : StrictPresentation G) :
    CutModel.{u} where
  carrier := G
  operations := S.operations
  compatible := S.compatible
  leftUnital := S.leftUnital
  rightUnital := S.rightUnital
  associative := S.associative
  interchange := S.interchange
  unitIdempotent := S.unitIdempotent
  unitCompatible := S.unitCompatible

namespace CutModel

@[ext] theorem ext (C D : CutModel.{u}) (h : C.carrier = D.carrier)
    (ho : HEq C.operations D.operations) : C = D := by
  cases C
  cases D
  cases h
  cases eq_of_heq ho
  rfl

/-- Boundary preservation at every level strictly above the composition
axis, obtained by dimension induction from adjacent compatibility. -/
theorem sourceIter_compose (C : CutModel.{u}) {n : Nat} (c : Cut n) (k : Nat)
    (p q : C.carrier.Cell (n + k))
    (h : CutBoundary.target (c.upIter k) C.carrier p =
      CutBoundary.source (c.upIter k) C.carrier q)
    (h' : CutBoundary.target c C.carrier (C.carrier.sourceIter k p) =
      CutBoundary.source c C.carrier (C.carrier.sourceIter k q)) :
    C.carrier.sourceIter k (C.operations.compose (c.upIter k) p q h) =
      C.operations.compose c (C.carrier.sourceIter k p) (C.carrier.sourceIter k q) h' := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hs := CutBoundary.source_matching C.carrier (c.upIter k) p q h
    change C.carrier.sourceIter k (C.carrier.source
      (C.operations.compose (c.upIter k).up p q h)) = _
    rw [C.compatible.source_compose (c.upIter k).raise_up p q h hs]
    exact ih (C.carrier.source p) (C.carrier.source q) hs h'

theorem targetIter_compose (C : CutModel.{u}) {n : Nat} (c : Cut n) (k : Nat)
    (p q : C.carrier.Cell (n + k))
    (h : CutBoundary.target (c.upIter k) C.carrier p =
      CutBoundary.source (c.upIter k) C.carrier q)
    (h' : CutBoundary.target c C.carrier (C.carrier.targetIter k p) =
      CutBoundary.source c C.carrier (C.carrier.targetIter k q)) :
    C.carrier.targetIter k (C.operations.compose (c.upIter k) p q h) =
      C.operations.compose c (C.carrier.targetIter k p) (C.carrier.targetIter k q) h' := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hs := CutBoundary.target_matching C.carrier (c.upIter k) p q h
    change C.carrier.targetIter k (C.carrier.target
      (C.operations.compose (c.upIter k).up p q h)) = _
    rw [C.compatible.target_compose (c.upIter k).raise_up p q h hs]
    exact ih (C.carrier.target p) (C.carrier.target q) hs h'

/-- The single adjacent identity used in the standard strict-category
presentation, extracted from the highest cut. -/
noncomputable def identity (C : CutModel.{u}) {n : Nat} (p : C.carrier.Cell n) :
    C.carrier.Cell (n + 1) :=
  C.operations.unit (Cut.top n) (CutBoundary.castCell C.carrier (Cut.height_top n).symm p)

theorem source_identity (C : CutModel.{u}) {n : Nat} (p : C.carrier.Cell n) :
    C.carrier.source (C.identity p) = p := by
  exact eq_of_heq ((CutBoundary.source_top C.carrier (C.identity p)).symm.trans
    ((heq_of_eq (C.operations.source_unit _ _)).trans (CutBoundary.castCell_heq _ _ p)))

theorem target_identity (C : CutModel.{u}) {n : Nat} (p : C.carrier.Cell n) :
    C.carrier.target (C.identity p) = p := by
  exact eq_of_heq ((CutBoundary.target_top C.carrier (C.identity p)).symm.trans
    ((heq_of_eq (C.operations.target_unit _ _)).trans (CutBoundary.castCell_heq _ _ p)))

theorem identity_matching (C : CutModel.{u}) {n : Nat} (c : Cut n)
    (p q : C.carrier.Cell n)
    (h : CutBoundary.target c C.carrier p = CutBoundary.source c C.carrier q) :
    CutBoundary.target c.up C.carrier (C.identity p) =
      CutBoundary.source c.up C.carrier (C.identity q) :=
  eq_of_heq ((CutBoundary.target_up_target C.carrier c (C.identity p)).symm.trans
    ((heq_of_eq (_root_.congrArg (CutBoundary.target c C.carrier) (C.target_identity p))).trans
      ((heq_of_eq h).trans
        ((heq_of_eq (_root_.congrArg (CutBoundary.source c C.carrier)
          (C.source_identity q))).symm.trans
          (CutBoundary.source_up_source C.carrier c (C.identity q))))))

theorem unit_heq (C : CutModel.{u}) {n m : Nat} (h : n = m)
    (c : Cut n) (d : Cut m) (hc : c.height = d.height)
    (p : C.carrier.Cell c.height) (q : C.carrier.Cell d.height) (hp : HEq p q) :
    HEq (C.operations.unit c p) (C.operations.unit d q) := by
  cases h
  have hd := Cut.height_injective hc
  cases hd
  cases eq_of_heq hp
  rfl

theorem compose_heq (C : CutModel.{u}) {n m : Nat} (h : n = m)
    (c : Cut n) (d : Cut m) (hc : c.height = d.height)
    (p q : C.carrier.Cell n) (r s : C.carrier.Cell m)
    (hp : HEq p r) (hq : HEq q s) h₁ h₂ :
    HEq (C.operations.compose c p q h₁) (C.operations.compose d r s h₂) := by
  cases h
  cases Cut.height_injective hc
  cases eq_of_heq hp
  cases eq_of_heq hq
  rfl

/-- Nullary exchange in the adjacent-identity convention: the adjacent
identity preserves composition at every lower numerical axis. -/
theorem identity_compose (C : CutModel.{u}) {n : Nat} (c : Cut n)
    (p q : C.carrier.Cell n) h h' :
    C.identity (C.operations.compose c p q h) =
      C.operations.compose c.up (C.identity p) (C.identity q) h' := by
  let w : Cut.Below c.up (Cut.top n) := (Cut.below_iff_height _ _).mpr
    (by rw [c.height_up, Cut.height_top]; exact c.height_lt)
  let r := CutBoundary.castCell C.carrier (Cut.height_top n).symm p
  let s := CutBoundary.castCell C.carrier (Cut.height_top n).symm q
  have hh : w.restrict.height = c.height := w.restrict_height.trans c.height_up
  have hr : HEq r p := CutBoundary.castCell_heq _ _ p
  have hs : HEq s q := CutBoundary.castCell_heq _ _ q
  have hm : CutBoundary.target w.restrict C.carrier r = CutBoundary.source w.restrict C.carrier s :=
    eq_of_heq ((CutBoundary.target_heq C.carrier (Cut.height_top n) w.restrict c hh r p hr).trans
      ((heq_of_eq h).trans
        (CutBoundary.source_heq C.carrier (Cut.height_top n) w.restrict c hh s q hs).symm))
  have hc := C.compose_heq (Cut.height_top n) w.restrict c hh r s p q hr hs hm h
  have ht : C.operations.compose w.restrict r s hm =
      CutBoundary.castCell C.carrier (Cut.height_top n).symm (C.operations.compose c p q h) :=
    eq_of_heq (hc.trans (CutBoundary.castCell_heq _ _ _).symm)
  have he := C.unitCompatible.compose w r s hm h'
  rw [ht] at he
  exact he

/-- Taking one adjacent identity after a cut identity gives precisely the
identity at the same numerical cut one dimension higher. -/
theorem identity_unit (C : CutModel.{u}) {n : Nat} (c : Cut n)
    (p : C.carrier.Cell c.height) :
    C.identity (C.operations.unit c p) = C.operations.unit c.up
      (CutBoundary.castCell C.carrier c.height_up.symm p) := by
  let w : Cut.Below c.up (Cut.top n) := (Cut.below_iff_height _ _).mpr
    (by rw [c.height_up, Cut.height_top]; exact c.height_lt)
  let q := CutBoundary.castCell C.carrier c.height_up.symm p
  let r := CutBoundary.castCell C.carrier w.restrict_height.symm q
  have hr : HEq r p := (CutBoundary.castCell_heq _ _ q).trans
    (CutBoundary.castCell_heq _ _ p)
  have hu := C.unit_heq (Cut.height_top n) w.restrict c
    (w.restrict_height.trans c.height_up) r p hr
  have ht : C.operations.unit w.restrict r =
      CutBoundary.castCell C.carrier (Cut.height_top n).symm (C.operations.unit c p) :=
    eq_of_heq (hu.trans (CutBoundary.castCell_heq _ _ _).symm)
  have he := C.unitCompatible.unit w r q (CutBoundary.castCell_heq _ _ q)
  rw [ht] at he
  exact he

/-- The `k`-fold iterated identity on a cell. -/
noncomputable def identityIter (C : CutModel.{u}) {n : Nat} :
    (k : Nat) → C.carrier.Cell n → C.carrier.Cell (n + k)
  | 0, p => p
  | k + 1, p => C.identity (C.identityIter k p)

/-- The stored identity at an arbitrary cut is exactly repeated application
of the adjacent identity, as required by the standard convention. -/
theorem unit_identityIter (C : CutModel.{u}) {n : Nat} (k : Nat)
    (c : Cut (n + k + 1)) (h : c.height = n)
    (p : C.carrier.Cell c.height) (q : C.carrier.Cell n) (hp : HEq p q) :
    C.operations.unit c p = C.identityIter (k + 1) q := by
  induction k with
  | zero =>
    exact eq_of_heq (C.unit_heq rfl c (Cut.top n) (h.trans (Cut.height_top n).symm)
      p (CutBoundary.castCell C.carrier (Cut.height_top n).symm q)
      (hp.trans (CutBoundary.castCell_heq _ _ q).symm))
  | succ k ih =>
    let d : Cut (n + k + 1) := Cut.ofFin ⟨n, by omega⟩
    have hd : d.height = n := Cut.height_ofFin _
    let r := CutBoundary.castCell C.carrier hd.symm q
    have hr : HEq r q := CutBoundary.castCell_heq _ _ q
    calc
      C.operations.unit c p = C.operations.unit d.up
          (CutBoundary.castCell C.carrier d.height_up.symm r) :=
        eq_of_heq (C.unit_heq rfl c d.up (h.trans (d.height_up.trans hd).symm)
          p _ (hp.trans (hr.symm.trans (CutBoundary.castCell_heq _ _ r).symm)))
      _ = C.identity (C.operations.unit d r) := (C.identity_unit d r).symm
      _ = C.identity (C.identityIter (k + 1) q) := _root_.congrArg C.identity (ih d hd r hr)
      _ = C.identityIter (k + 1 + 1) q := rfl

/-- The adjacent identities of a cut model. -/
noncomputable def adjacentIdentities (C : CutModel.{u}) : AdjacentIdentities C.carrier where
  identity := C.identity
  source_identity := C.source_identity
  target_identity := C.target_identity

theorem adjacent_extend_cut (C : CutModel.{u}) {n m : Nat} (h : n < m)
    (c : Cut m) (hc : c.height = n) (p : C.carrier.Cell n)
    (q : C.carrier.Cell c.height) (hp : HEq p q) :
    C.adjacentIdentities.extend h.le p = C.operations.unit c q := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | rfl
    · let d : Cut m := Cut.ofFin ⟨n, hlt⟩
      have hd : d.height = n := Cut.height_ofFin _
      let r := CutBoundary.castCell C.carrier hd.symm p
      have hr : HEq r p := CutBoundary.castCell_heq _ _ p
      calc
        C.adjacentIdentities.extend h.le p = C.identity (C.adjacentIdentities.extend hlt.le p) :=
          C.adjacentIdentities.extend_succ hlt.le p
        _ = C.identity (C.operations.unit d r) := _root_.congrArg C.identity (ih hlt d hd r hr.symm)
        _ = C.operations.unit d.up (CutBoundary.castCell C.carrier d.height_up.symm r) :=
          C.identity_unit d r
        _ = C.operations.unit c q := eq_of_heq (C.unit_heq rfl d.up c
          ((d.height_up.trans hd).trans hc.symm) _ q
          ((CutBoundary.castCell_heq _ _ r).trans (hr.trans hp)))
    · calc
        C.adjacentIdentities.extend h.le p = C.identity p :=
          (C.adjacentIdentities.extend_succ (Nat.le_refl n) p).trans
            (_root_.congrArg C.identity (C.adjacentIdentities.extend_refl p))
        _ = C.operations.unit c q := eq_of_heq (C.unit_heq rfl (Cut.top n) c
          ((Cut.height_top n).trans hc.symm) _ q ((CutBoundary.castCell_heq _ _ p).trans hp))

theorem adjacent_cutUnit (C : CutModel.{u}) {n : Nat} (c : Cut n) (p : C.carrier.Cell c.height) :
    C.adjacentIdentities.cutUnit c p = C.operations.unit c p :=
  C.adjacent_extend_cut c.height_lt c rfl p p HEq.rfl

/-- The compositions of a cut model, without its units. -/
def compositions (C : CutModel.{u}) : CutCompositions C.carrier where
  compose := C.operations.compose
  source_compose := C.operations.source_compose
  target_compose := C.operations.target_compose

/-- Reconstructing cut identities from adjacent identities retains the
original complete operation record, not merely its cell boundaries. -/
theorem operations_recovered (C : CutModel.{u}) :
    C.compositions.withIdentities C.adjacentIdentities = C.operations := by
  apply CutOperations.ext
  · rfl
  · funext n c p
    exact C.adjacent_cutUnit c p

/-- The strict presentation of a cut model. -/
noncomputable def strictPresentation (C : CutModel.{u}) : StrictPresentation C.carrier where
  identities := C.adjacentIdentities
  compositions := C.compositions
  source_compose := C.compatible.source_compose
  target_compose := C.compatible.target_compose
  leftUnital := C.operations_recovered.symm ▸ C.leftUnital
  rightUnital := C.operations_recovered.symm ▸ C.rightUnital
  associative := C.operations_recovered.symm ▸ C.associative
  interchange := C.operations_recovered.symm ▸ C.interchange
  nullary_exchange := C.identity_compose

theorem strictPresentation_operations (C : CutModel.{u}) :
    C.strictPresentation.toCutModel.operations = C.operations := C.operations_recovered

theorem strictPresentation_roundTrip (C : CutModel.{u}) : C.strictPresentation.toCutModel = C :=
  CutModel.ext _ _ rfl (heq_of_eq C.operations_recovered)

end CutModel

namespace StrictPresentation

theorem identity_recovered
    {G : GlobularSet.{u}} (S : StrictPresentation G) {n : Nat} (p : G.Cell n) :
    S.toCutModel.identity p = S.identities.identity p := by
  exact eq_of_heq ((S.identities.extend_heq (Cut.height_top n) rfl _ (Nat.le_succ n)
    _ p (CutBoundary.castCell_heq _ _ p)).trans (heq_of_eq (Nat.leRecOn_succ' p)))

theorem roundTrip
    {G : GlobularSet.{u}} (S : StrictPresentation G) :
    S.toCutModel.strictPresentation = S := by
  apply StrictPresentation.ext
  · apply AdjacentIdentities.ext
    funext n p
    exact S.identity_recovered p
  · apply CutCompositions.ext
    rfl

end StrictPresentation

namespace CutModel

/-- A map of cut models: a globular map that preserves compositions and units. -/
structure Hom (C D : CutModel.{u}) where
  map : GlobularSet.Map C.carrier D.carrier
  preserves : CutOperations.Preserves C.operations D.operations map

theorem Hom.identity {C D : CutModel.{u}} (f : Hom C D) {n : Nat} (p : C.carrier.Cell n) :
    f.map.app (C.identity p) = D.identity (f.map.app p) := by
  change f.map.app (C.operations.unit (Cut.top n) _) = D.operations.unit (Cut.top n) _
  rw [f.preserves.unit, CutBoundary.map_castCell]

@[ext] theorem Hom.ext {C D : CutModel.{u}} (f g : Hom C D)
    (h : f.map = g.map) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- The identity map of a cut model. -/
def Hom.id (C : CutModel.{u}) : Hom C C where
  map := GlobularSet.Map.id C.carrier
  preserves := ⟨fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩

/-- The composite of two maps of cut models. -/
def Hom.comp {C D E : CutModel.{u}} (f : Hom C D) (g : Hom D E) : Hom C E where
  map := GlobularSet.Map.comp g.map f.map
  preserves := by
    constructor
    · intro n c p q h h'
      have hm := (CutBoundary.target_map c f.map p).trans
        ((_root_.congrArg f.map.app h).trans (CutBoundary.source_map c f.map q).symm)
      exact (_root_.congrArg g.map.app (f.preserves.compose c p q h hm)).trans
        (g.preserves.compose c (f.map.app p) (f.map.app q) hm h')
    · intro n c p
      exact (_root_.congrArg g.map.app (f.preserves.unit c p)).trans
        (g.preserves.unit c (f.map.app p))

instance : CategoryTheory.Category CutModel.{u} where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _f := Hom.ext _ _ rfl
  comp_id _f := Hom.ext _ _ rfl
  assoc _f _g _h := Hom.ext _ _ rfl

/-- A cut model is an algebra for the pasting monad. -/
noncomputable def algebra (C : CutModel.{u}) : CategoryTheory.Monad.Algebra pastingMonad :=
  cutOperationsAlgebra C.operations C.compatible C.leftUnital C.rightUnital
    C.associative C.interchange C.unitIdempotent C.unitCompatible

/-- The cut-law bridge acts on actual algebra homomorphisms, not merely on
objects or unrelated cellwise functions. -/
noncomputable def algebraMap {C D : CutModel.{u}} (f : Hom C D) :
    CategoryTheory.Monad.Algebra.Hom C.algebra D.algebra where
  f := f.map
  h := by
    apply GlobularSet.Map.ext
    intro n p
    exact (preserves_evaluation C.operations D.operations C.compatible D.compatible
      f.map f.preserves p).symm

/-- The functor from cut models to algebras for the pasting monad. -/
noncomputable def algebraFunctor :
    CategoryTheory.Functor CutModel.{u} (CategoryTheory.Monad.Algebra pastingMonad) where
  obj := algebra
  map := algebraMap
  map_id _C := CategoryTheory.Monad.Algebra.Hom.ext rfl
  map_comp _f _g := CategoryTheory.Monad.Algebra.Hom.ext rfl

instance : algebraFunctor.{u}.Faithful where
  map_injective h := Hom.ext _ _ (_root_.congrArg CategoryTheory.Monad.Algebra.Hom.f h)

theorem algebra_singleton (C : CutModel.{u}) {n : Nat} (p : C.carrier.Cell n) :
    C.algebra.a.app (singleton p) = p :=
  _root_.congrArg (fun k => k.app p) C.algebra.unit

theorem algebra_preserves (C : CutModel.{u}) :
    CutOperations.Preserves (cutOperations C.carrier) C.operations C.algebra.a :=
  evaluateGlobular_preserves C.operations C.compatible C.leftUnital C.associative
    C.interchange C.unitIdempotent C.unitCompatible (GlobularSet.Map.id C.carrier)

-- `C.algebra.A` is `C.carrier` only after unfolding `algebra`. Without the old
-- transparency setting `simp` does not see this, and `algebra_singleton` does not apply.
set_option backward.isDefEq.respectTransparency false in
/-- Algebra homomorphisms recover every cut operation by testing on pastings
of singleton generators, including cuts arbitrarily far below the top. -/
theorem algebraHom_preserves {C D : CutModel.{u}}
    (f : CategoryTheory.Monad.Algebra.Hom C.algebra D.algebra) :
    CutOperations.Preserves C.operations D.operations f.f := by
  have comm {n : Nat} (p : Pasting n C.carrier) :
      f.f.app (C.algebra.a.app p) = D.algebra.a.app (map f.f p) :=
    (_root_.congrArg (fun k => k.app p) f.h).symm
  constructor
  · intro n c p q h h'
    let s := singletonGlobular C.carrier
    have hs := (CutBoundary.target_map c s p).trans
      ((_root_.congrArg s.app h).trans (CutBoundary.source_map c s q).symm)
    have hs' := (canonical_target_eq_cutTarget c (s.app p)).symm.trans
      (hs.trans (canonical_source_eq_cutSource c (s.app q)))
    have he := comm (cutCompose c (s.app p) (s.app q) hs')
    have hc := C.algebra_preserves.compose c (s.app p) (s.app q) hs
      (by simpa only [s, singletonGlobular, algebra_singleton] using h)
    have hm := map_cut_composable (mapGlobular f.f) c (s.app p) (s.app q) hs'
    have hm' := (canonical_target_eq_cutTarget c (map f.f (s.app p))).symm.trans
      (hm.trans (canonical_source_eq_cutSource c (map f.f (s.app q))))
    rw [map_cutCompose c f.f _ _ hs' hm'] at he
    have hd := D.algebra_preserves.compose c (map f.f (s.app p)) (map f.f (s.app q)) hm
      (by simpa only [s, singletonGlobular, map_singleton, algebra_singleton] using h')
    change C.algebra.a.app (cutCompose c (s.app p) (s.app q) hs') = _ at hc
    change D.algebra.a.app (cutCompose c _ _ hm') = _ at hd
    rw [hc, hd] at he
    simpa only [s, singletonGlobular, map_singleton, algebra_singleton] using he
  · intro n c p
    have he := comm (cutUnit c (singleton p))
    rw [map_cutUnit] at he
    have hc := C.algebra_preserves.unit c (singleton p)
    have hd := D.algebra_preserves.unit c (map f.f (singleton p))
    change C.algebra.a.app (cutUnit c _) = _ at hc
    change D.algebra.a.app (cutUnit c _) = _ at hd
    rw [hc, hd] at he
    simpa only [map_singleton, algebra_singleton] using he

instance : algebraFunctor.{u}.Full where
  map_surjective f := ⟨⟨f.f, algebraHom_preserves f⟩,
    CategoryTheory.Monad.Algebra.Hom.ext rfl⟩

/-- No morphism-level information is lost or added by the evaluation bridge.
An equivalence on all algebra objects and a comparison with a standard
strict-category presentation remain separate obligations. -/
noncomputable def algebraHomEquiv (C D : CutModel.{u}) :
    Hom C D ≃ CategoryTheory.Monad.Algebra.Hom C.algebra D.algebra where
  toFun := algebraMap
  invFun f := ⟨f.f, algebraHom_preserves f⟩
  left_inv _f := Hom.ext _ _ rfl
  right_inv _f := CategoryTheory.Monad.Algebra.Hom.ext rfl

/-- The actual labelled-pasting model satisfies all seven cut-law packages. -/
noncomputable def free (G : GlobularSet.{u}) : CutModel.{u} where
  carrier := globular G
  operations := cutOperations G
  compatible := cutOperations_compatible G
  leftUnital := cutOperations_leftUnital G
  rightUnital := cutOperations_rightUnital G
  associative := cutOperations_associative G
  interchange := cutOperations_interchange G
  unitIdempotent := cutOperations_unitIdempotent G
  unitCompatible := cutOperations_unitCompatible G

/-- The functor that forgets the operations of a cut model. -/
def forget : CategoryTheory.Functor CutModel.{u} GlobularSet.{u} where
  obj C := C.carrier
  map f := f.map

/-- The free cut model on a globular set, as a functor. -/
noncomputable def freeFunctor : CategoryTheory.Functor GlobularSet.{u} CutModel.{u} where
  obj := free
  map f := ⟨mapGlobular f, mapGlobular_preserves f⟩
  map_id G := Hom.ext _ _ (pastingFunctor.map_id G)
  map_comp f g := Hom.ext _ _ (pastingFunctor.map_comp f g)

/-- Extend a globular map to a map from the free cut model. -/
noncomputable def extend {G : GlobularSet.{u}} (C : CutModel.{u})
    (f : GlobularSet.Map G C.carrier) : Hom (free G) C where
  map := evaluateGlobular (C.operations.recursive C.compatible) .root f
  preserves := evaluateGlobular_preserves C.operations C.compatible C.leftUnital
    C.associative C.interchange C.unitIdempotent C.unitCompatible f

/-- The free extension and restriction to generators are inverse functions
on actual cut-model morphisms in all dimensions. -/
noncomputable def freeHomEquiv (G : GlobularSet.{u}) (C : CutModel.{u}) :
    Hom (free G) C ≃ GlobularSet.Map G C.carrier where
  toFun f := GlobularSet.Map.comp f.map (singletonGlobular G)
  invFun := extend C
  left_inv f := by
    apply Hom.ext
    apply GlobularSet.Map.ext
    intro n p
    exact (preserves_recovered C.operations C.compatible f.map f.preserves p).symm
  right_inv f := evaluateGlobular_extends C.operations C.compatible C.rightUnital f

/-- This adjunction is for the explicit cut-law presentation. Identification
with a standard definition of strict omega-categories is still required. -/
noncomputable def freeForgetAdjunction : CategoryTheory.Adjunction freeFunctor forget :=
  CategoryTheory.Adjunction.mkOfHomEquiv {
    homEquiv := freeHomEquiv
    homEquiv_naturality_left_symm := by
      intro G H C f g
      apply Hom.ext
      apply GlobularSet.Map.ext
      intro n p
      exact (evaluate_precompose (C.operations.recursive C.compatible) .root g f p).symm
    homEquiv_naturality_right := by
      intro G C D f g
      apply GlobularSet.Map.ext
      intro n p
      rfl }

theorem freeForget_unit (G : GlobularSet.{u}) :
    freeForgetAdjunction.unit.app G = singletonGlobular G := rfl

theorem freeForget_counit (C : CutModel.{u}) :
    (freeForgetAdjunction.counit.app C).map = C.algebra.a := rfl

/-- The multiplication induced by the free/forgetful adjunction is literally
the already verified recursive flattening, not a newly chosen operation. -/
theorem freeForget_multiplication (G : GlobularSet.{u}) :
    freeForgetAdjunction.toMonad.μ.app G = flattenGlobular G := rfl

/-- The existing monad, including its functor, unit and multiplication,
is exactly the monad of the free cut-model adjunction. -/
theorem freeForget_monad : freeForgetAdjunction.toMonad = pastingMonad := rfl

theorem evaluation_recovered (C : CutModel.{u}) :
    C.strictPresentation.toCutModel.algebra.a = C.algebra.a := by
  have eval_eq (D E : CutOperations C.carrier) (L : D.Compatible) (M : E.Compatible) (h : D = E) :
      evaluateGlobular (D.recursive L) .root (GlobularSet.Map.id C.carrier) =
        evaluateGlobular (E.recursive M) .root (GlobularSet.Map.id C.carrier) := by
    cases h
    rfl
  exact eval_eq _ _ _ _ C.operations_recovered

end CutModel

/-- Bundled strict presentations with ordinary adjacent identities. -/
structure StrictModel where
  carrier : GlobularSet.{u}
  presentation : StrictPresentation carrier

namespace StrictModel

/-- The cut model of a strict model. -/
def toCut (S : StrictModel.{u}) : CutModel.{u} := S.presentation.toCutModel

/-- The strict model of a cut model. -/
noncomputable def ofCut (C : CutModel.{u}) : StrictModel.{u} := ⟨C.carrier, C.strictPresentation⟩

/-- A map of strict models: a globular map that preserves compositions and adjacent identities. -/
structure Hom (S T : StrictModel.{u}) where
  map : GlobularSet.Map S.carrier T.carrier
  compose : ∀ {n} (c : Cut n) (p q : S.carrier.Cell n) h h',
    map.app (S.presentation.compositions.compose c p q h) =
      T.presentation.compositions.compose c (map.app p) (map.app q) h'
  identity : ∀ {n} (p : S.carrier.Cell n), map.app (S.presentation.identities.identity p) =
    T.presentation.identities.identity (map.app p)

@[ext] theorem Hom.ext {S T : StrictModel.{u}} (f g : Hom S T) (h : f.map = g.map) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- The identity map of a strict model. -/
def Hom.id (S : StrictModel.{u}) : Hom S S where
  map := GlobularSet.Map.id S.carrier
  compose _ _ _ _ _ := rfl
  identity _ := rfl

/-- The composite of two maps of strict models. -/
def Hom.comp {S T U : StrictModel.{u}} (f : Hom S T) (g : Hom T U) : Hom S U where
  map := GlobularSet.Map.comp g.map f.map
  compose c p q h h' := by
    have hm := (CutBoundary.target_map c f.map p).trans
      ((_root_.congrArg f.map.app h).trans (CutBoundary.source_map c f.map q).symm)
    exact (_root_.congrArg g.map.app (f.compose c p q h hm)).trans
      (g.compose c (f.map.app p) (f.map.app q) hm h')
  identity p := (_root_.congrArg g.map.app (f.identity p)).trans (g.identity (f.map.app p))

instance : CategoryTheory.Category StrictModel.{u} where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _f := Hom.ext _ _ rfl
  comp_id _f := Hom.ext _ _ rfl
  assoc _f _g _h := Hom.ext _ _ rfl

/-- A map of strict models preserves the iterated units too, so it is a map of cut models. -/
def Hom.toCut {S T : StrictModel.{u}} (f : Hom S T) : CutModel.Hom S.toCut T.toCut where
  map := f.map
  preserves.compose := f.compose
  preserves.unit c p :=
    S.presentation.identities.map_extend T.presentation.identities f.map f.identity c.height_lt.le p

/-- A map of cut models is a map of strict models. -/
noncomputable def homOfCut {C D : CutModel.{u}} (f : CutModel.Hom C D) :
    Hom (ofCut C) (ofCut D) where
  map := f.map
  compose := f.preserves.compose
  identity := f.identity

/-- The functor from strict models to cut models. -/
def toCutFunctor : CategoryTheory.Functor StrictModel.{u} CutModel.{u} where
  obj := toCut
  map := Hom.toCut
  map_id _S := CutModel.Hom.ext _ _ rfl
  map_comp _f _g := CutModel.Hom.ext _ _ rfl

/-- The functor from cut models to strict models. -/
noncomputable def ofCutFunctor : CategoryTheory.Functor CutModel.{u} StrictModel.{u} where
  obj := ofCut
  map := homOfCut
  map_id _C := Hom.ext _ _ rfl
  map_comp _f _g := Hom.ext _ _ rfl

/-- A cut model is isomorphic to the one built from its strict model. -/
noncomputable def unitIso (C : CutModel.{u}) : CategoryTheory.Iso C (toCut (ofCut C)) where
  hom.map := GlobularSet.Map.id C.carrier
  hom.preserves := by
    change CutOperations.Preserves C.operations
      (C.compositions.withIdentities C.adjacentIdentities) _
    rw [C.operations_recovered]
    exact (CutModel.Hom.id C).preserves
  inv.map := GlobularSet.Map.id C.carrier
  inv.preserves := by
    change CutOperations.Preserves (C.compositions.withIdentities C.adjacentIdentities)
      C.operations _
    rw [C.operations_recovered]
    exact (CutModel.Hom.id C).preserves
  hom_inv_id := CutModel.Hom.ext _ _ rfl
  inv_hom_id := CutModel.Hom.ext _ _ rfl

/-- A strict model is isomorphic to the one built from its cut model. -/
noncomputable def counitIso (S : StrictModel.{u}) : CategoryTheory.Iso (ofCut S.toCut) S where
  hom.map := GlobularSet.Map.id S.carrier
  hom.compose _ _ _ _ _ := rfl
  hom.identity p := S.presentation.identity_recovered p
  inv.map := GlobularSet.Map.id S.carrier
  inv.compose _ _ _ _ _ := rfl
  inv.identity p := (S.presentation.identity_recovered p).symm
  hom_inv_id := Hom.ext _ _ rfl
  inv_hom_id := Hom.ext _ _ rfl

/-- The comparison is an actual equivalence of categories. Both comparison
isomorphisms act identically on every globular cell. -/
noncomputable def equivalence : CategoryTheory.Equivalence CutModel.{u} StrictModel.{u} where
  functor := ofCutFunctor
  inverse := toCutFunctor
  unitIso := CategoryTheory.NatIso.ofComponents unitIso (by
    intro C D f
    apply CutModel.Hom.ext
    rfl)
  counitIso := CategoryTheory.NatIso.ofComponents counitIso (by
    intro S T f
    apply Hom.ext
    rfl)
  functor_unitIso_comp C := Hom.ext _ _ rfl

/-- The free strict model on a globular set, as a functor. -/
noncomputable def freeFunctor : CategoryTheory.Functor GlobularSet.{u} StrictModel.{u} :=
  CutModel.freeFunctor.comp ofCutFunctor

/-- The functor that forgets the operations of a strict model. -/
def forget : CategoryTheory.Functor StrictModel.{u} GlobularSet.{u} :=
  toCutFunctor.comp CutModel.forget

/-- The free strict model is left adjoint to the forgetful functor. -/
noncomputable def freeForgetAdjunction : CategoryTheory.Adjunction freeFunctor forget :=
  CutModel.freeForgetAdjunction.comp equivalence.toAdjunction

theorem freeForget_unit (G : GlobularSet.{u}) :
    freeForgetAdjunction.unit.app G = singletonGlobular G := rfl

/-- Transporting the adjunction to adjacent-identity strict presentations
does not change its recursive pasting multiplication. -/
theorem freeForget_multiplication (G : GlobularSet.{u}) :
    freeForgetAdjunction.toMonad.μ.app G = flattenGlobular G := by
  change (CutModel.free G).strictPresentation.toCutModel.algebra.a = flattenGlobular G
  exact (CutModel.free G).evaluation_recovered

/-- Identification with the free strict-presentation monad includes all
functor, unit, and multiplication data. -/
theorem freeForget_monad : freeForgetAdjunction.{u}.toMonad = pastingMonad.{u} := by
  have monad_ext (T U : CategoryTheory.Monad GlobularSet.{u})
      (hf : T.toFunctor = U.toFunctor) (hu : HEq T.η U.η) (hm : HEq T.μ U.μ) : T = U := by
    cases T
    cases U
    cases hf
    cases eq_of_heq hu
    cases eq_of_heq hm
    rfl
  apply monad_ext
  · rfl
  · rfl
  · apply heq_of_eq
    apply CategoryTheory.NatTrans.ext
    funext G
    exact freeForget_multiplication G

end StrictModel
end Pasting
end ComputationalPaths.Path.OmegaFoundations
