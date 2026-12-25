/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.HigherCategory.InfinityCategoryPaths
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Setoid.Basic
import Mathlib.Tactic.FinCases

/-!
# nerves as test cases for the conditions on ∞-categories

Two families of quasi-categories, used to test the definitions of
`ComputationalPaths.InfinityCategoryPaths`.

1. The nerve of a preorder.  Terminal and initial vertices are greatest and least elements
   (`nerve_isTerminal_iff`, `nerve_isInitial_iff`), pullback squares are greatest lower
   bounds (`nerve_isPullback_iff`) and colimits are least upper bounds
   (`nerve_isColimit_iff`).  So:
   - the nerve of a complete lattice is a `PresentableCat` (`latticePresentable`);
   - its colimits are universal exactly when finite meets distribute over all joins
     (`nerve_hasUniversalColimits_iff`), which fails for the equivalence relations on
     three points (`setoid_not_hasUniversalColimits`);
   - it never satisfies descent, unless it has only one element
     (`nerve_not_hasDescent`), so it is not an `InfTopos` (`nerve_not_infTopos`).
   A functor between nerves is a monotone map, a natural transformation is an inequality
   (`natTrans_le`), and an adjunction is a Galois connection (`galoisAdj`,
   `galoisConnection_of_adj`).
2. The nerve of the idempotent completion of a semigroup.  If the semigroup has a zero, then
   `0` is a zero object, and no other idempotent is terminal
   (`idempotents_isTerminal_iff`, `idempotents_isInitial`).

They also test the symmetric monoidal structures.  A commutative monoid gives one on a discrete
quasi-category (`monoidSymMonCat`).  On the quasi-category with one object and the
automorphisms `1` and `-1`, the associator `-1` gives a `SymMonData` that doesn't satisfy the
pentagon (`signs_not_coherent`).
-/

namespace ComputationalPaths.InfinityCategoryPaths

universe u v w

/-! ## Filling families of faces -/

/-- Two different faces of a simplex are `i.castSucc` and `j.succ` with `i ≤ j`. -/
theorem exists_face_pair {n : Nat} {a b : Fin (n + 2)} (h : a < b) :
    ∃ i j : Fin (n + 1), i ≤ j ∧ i.castSucc = a ∧ j.succ = b := by
  have ha : a.val < n + 1 := by have := b.isLt; have : a.val < b.val := h; omega
  have hb : b.val - 1 < n + 1 := by have := b.isLt; omega
  have hab : a.val < b.val := h
  refine ⟨⟨a.val, ha⟩, ⟨b.val - 1, hb⟩, ?_, Fin.ext rfl, Fin.ext ?_⟩
  · change a.val ≤ b.val - 1; omega
  · change b.val - 1 + 1 = b.val; omega

/-- A vertex that lies on two different faces lies on their common face. -/
theorem exists_common_vertex {n : Nat} {i j : Fin (n + 2)} (hij : i ≤ j) {s r : Fin (n + 2)}
    (h : j.succ.succAbove s = i.castSucc.succAbove r) :
    ∃ t : Fin (n + 1), s = i.succAbove t ∧ r = j.succAbove t := by
  have hsi : s ≠ i := by
    rintro rfl
    have h1 : j.succ.succAbove s = s.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hij)
    exact Fin.succAbove_ne _ _ (h.symm.trans h1)
  obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hsi
  refine ⟨t, rfl, ?_⟩
  rw [succAbove_face_face i j hij t] at h
  exact (Fin.succAbove_right_injective h).symm

/-- In a simplex of dimension at least 2, one of the two ends lies off a given edge of the
spine. -/
theorem exists_end_avoiding {n : Nat} (u : Fin (n + 2)) :
    ∃ j : Fin (n + 3), (j = 0 ∨ j = Fin.last (n + 2)) ∧ j ≠ u.castSucc ∧ j ≠ u.succ := by
  by_cases hu : u.val = 0
  · refine ⟨Fin.last _, Or.inr rfl, fun h => ?_, fun h => ?_⟩
    · have : n + 2 = u.val := _root_.congrArg Fin.val h
      omega
    · have : n + 2 = u.val + 1 := _root_.congrArg Fin.val h
      omega
  · refine ⟨0, Or.inl rfl, fun h => ?_, fun h => ?_⟩
    · have : 0 = u.val := _root_.congrArg Fin.val h
      omega
    · have : 0 = u.val + 1 := _root_.congrArg Fin.val h
      omega

/-- Faces `x j`, for the `j` in a set `S`, that agree on common faces. -/
def Compatible (X : FaceSet.{u}) {n : Nat} (S : Fin (n + 3) → Prop)
    (x : (j : Fin (n + 3)) → S j → X.cells (n + 1)) : Prop :=
  ∀ (i j : Fin (n + 2)), i ≤ j → ∀ (hi : S i.castSucc) (hj : S j.succ),
    X.face i (x j.succ hj) = X.face j (x i.castSucc hi)

section PosetNerve

variable {P : Type u} [Preorder P]

theorem nerve_compatible_vertex {n : Nat} {S : Fin (n + 3) → Prop}
    {x : (j : Fin (n + 3)) → S j → (SSet.nerve P).cells (n + 1)}
    (hx : Compatible (SSet.nerve P).toFaceSet S x) {a b : Fin (n + 3)} (ha : S a) (hb : S b)
    {s r : Fin (n + 2)} (h : a.succAbove s = b.succAbove r) : (x a ha).1 s = (x b hb).1 r := by
  have key : ∀ {a b : Fin (n + 3)} (ha : S a) (hb : S b) {s r : Fin (n + 2)}, a < b →
      b.succAbove s = a.succAbove r → (x b hb).1 s = (x a ha).1 r := by
    intro a b ha hb s r hab h
    obtain ⟨i, j, hij, rfl, rfl⟩ := exists_face_pair hab
    obtain ⟨t, rfl, rfl⟩ := exists_common_vertex hij h
    exact congrFun (_root_.congrArg Subtype.val (hx i j hij ha hb)) t
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact (key ha hb hab h.symm).symm
  · rw [Fin.succAbove_right_injective h]
  · exact key hb ha hab h

/-- In the nerve of a preorder, a compatible family of faces has a filler as soon as every
vertex and every edge of the spine lies on one of the faces. -/
theorem nerve_fill {n : Nat} {S : Fin (n + 3) → Prop}
    (hS : ∀ u : Fin (n + 2), ∃ j, S j ∧ j ≠ u.castSucc ∧ j ≠ u.succ)
    (x : (j : Fin (n + 3)) → S j → (SSet.nerve P).cells (n + 1))
    (hx : Compatible (SSet.nerve P).toFaceSet S x) :
    ∃ σ : (SSet.nerve P).cells (n + 2), ∀ j hj, (SSet.nerve P).face j σ = x j hj := by
  have h1 : ∀ u : Fin (n + 3), ∃ j, S j ∧ u ≠ j := by
    intro u
    rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨v, rfl⟩
    · obtain ⟨j, hj, h, -⟩ := hS 0; exact ⟨j, hj, h.symm⟩
    · obtain ⟨j, hj, -, h⟩ := hS v; exact ⟨j, hj, h.symm⟩
  have h2 : ∀ u : Fin (n + 3), ∃ (p : P), ∀ j (hj : S j) s, j.succAbove s = u →
      (x j hj).1 s = p := by
    intro u
    obtain ⟨j, hj, hu⟩ := h1 u
    obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hu
    exact ⟨(x j hj).1 s, fun j' hj' s' h => nerve_compatible_vertex hx hj' hj h⟩
  choose σ hσ using h2
  refine ⟨⟨σ, Fin.monotone_iff_le_succ.mpr fun u => ?_⟩, fun j hj =>
    Subtype.ext (funext fun s => (hσ _ j hj s rfl).symm)⟩
  obtain ⟨j, hj, h3, h4⟩ := hS u
  obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq h3.symm
  obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq h4.symm
  rw [← hσ _ j hj s hs, ← hσ _ j hj r hr]
  refine (x j hj).2 ((Fin.strictMono_succAbove j).le_iff_le.mp ?_)
  rw [hs, hr]
  exact (Fin.castSucc_lt_succ).le

/-- The nerve of a preorder fills inner horns. -/
theorem nerve_hasInnerHornFillers : HasInnerHornFillers (SSet.nerve P) := by
  intro n k hk x hx
  match n, k, hk, x, hx with
  | 0, k, hk, _, _ => exact absurd hk (InfCatThm.no_inner_horn_1 k)
  | n + 1, k, hk, x, hx =>
      refine nerve_fill (S := fun j => j ≠ k) (fun u => ?_) x hx
      obtain ⟨j, hj, h⟩ := exists_end_avoiding u
      refine ⟨j, ?_, h⟩
      rintro rfl
      rcases hj with rfl | rfl
      · exact absurd hk.1 (lt_irrefl _)
      · exact absurd hk.2 (lt_irrefl _)

/-- The nerve of a preorder, as a quasi-category. -/
def nerveQCat (P : Type u) [Preorder P] : QCat.{u} := ⟨SSet.nerve P, nerve_hasInnerHornFillers⟩

/-- The boundary of a simplex of dimension at least 2 has a filler. -/
theorem nerve_fill_sphere (n : Nat) (x : Fin (n + 3) → (SSet.nerve P).cells (n + 1))
    (hx : (SSet.nerve P).IsSphere (n + 1) x) :
    ∃ σ : (SSet.nerve P).cells (n + 2), ∀ j, (SSet.nerve P).face j σ = x j := by
  obtain ⟨σ, hσ⟩ := nerve_fill (S := fun _ => True) (fun u => by
    obtain ⟨j, -, h⟩ := exists_end_avoiding u
    exact ⟨j, trivial, h⟩)
    (fun j _ => x j) (fun i j hij _ _ => hx i j hij)
  exact ⟨σ, fun j => hσ j trivial⟩

/-- An edge of the nerve is a pair `a ≤ b`. -/
def nerveEdge {a b : P} (h : a ≤ b) : (SSet.nerve P).cells 1 :=
  ⟨fun t => if t = 0 then a else b, Fin.monotone_iff_le_succ.mpr fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h⟩

/-- A vertex of the nerve is terminal exactly when it is a greatest element. -/
theorem nerve_isTerminal_iff (v : (SSet.nerve P).cells 0) :
    (SSet.nerve P).IsTerminal v ↔ ∀ a : P, a ≤ v.1 0 := by
  constructor
  · intro h a
    obtain ⟨σ, hσ⟩ := h 0 (fun j : Fin 2 => if j = 0 then v else SSet.nerveConst a 0) trivial rfl
    have h0 : σ.1 1 = v.1 0 := congrFun (_root_.congrArg Subtype.val (hσ 0)) 0
    have h1 : σ.1 0 = a := congrFun (_root_.congrArg Subtype.val (hσ 1)) 0
    rw [← h0, ← h1]
    exact σ.2 (Fin.zero_le _)
  · intro h n x hx hv
    match n, x, hx, hv with
    | 0, x, _, hv =>
        have hv : x 0 = v := hv
        refine ⟨nerveEdge (a := (x 1).1 0) (b := v.1 0) (h _), Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
        · rw [hv]
          refine Subtype.ext (funext fun t => ?_)
          obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) _ _
          rfl
        · refine Subtype.ext (funext fun t => ?_)
          obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) _ _
          rfl
    | n + 1, x, hx, _ => exact nerve_fill_sphere n x hx

/-- A vertex of the nerve is initial exactly when it is a least element. -/
theorem nerve_isInitial_iff (v : (SSet.nerve P).cells 0) :
    (SSet.nerve P).IsInitial v ↔ ∀ a : P, v.1 0 ≤ a := by
  rw [FaceSet.isInitial_iff]
  constructor
  · intro h a
    obtain ⟨σ, hσ⟩ := h 0 (fun j : Fin 2 => if j = 0 then SSet.nerveConst a 0 else v) trivial rfl
    have h0 : σ.1 1 = a := congrFun (_root_.congrArg Subtype.val (hσ 0)) 0
    have h1 : σ.1 0 = v.1 0 := congrFun (_root_.congrArg Subtype.val (hσ 1)) 0
    rw [← h0, ← h1]
    exact σ.2 (Fin.zero_le _)
  · intro h n x hx hv
    match n, x, hx, hv with
    | 0, x, _, hv =>
        have hv : x 1 = v := hv
        refine ⟨nerveEdge (a := v.1 0) (b := (x 0).1 0) (h _), Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
        · refine Subtype.ext (funext fun t => ?_)
          obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) _ _
          rfl
        · rw [hv]
          refine Subtype.ext (funext fun t => ?_)
          obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) _ _
          rfl
    | n + 1, x, hx, _ => exact nerve_fill_sphere n x hx

/-! ## Vertices -/

/-- The vertex number `t` of a cell. -/
def FaceSet.vertex (X : FaceSet.{u}) : (n : Nat) → Fin (n + 1) → X.cells n → X.cells 0
  | 0, _, σ => σ
  | n + 1, t, σ =>
      if h : t = Fin.last (n + 1) then vertex X n (Fin.last n) (X.face 0 σ)
      else vertex X n (t.castPred h) (X.face (Fin.last (n + 1)) σ)

theorem SMap.vertex {X : SSet.{u}} {Y : SSet.{v}} (F : SMap X Y) : (n : Nat) →
    (t : Fin (n + 1)) → (σ : X.cells n) →
    F.mapCells (X.toFaceSet.vertex n t σ) = Y.toFaceSet.vertex n t (F.mapCells σ)
  | 0, _, _ => rfl
  | n + 1, t, σ => by
      unfold FaceSet.vertex
      split_ifs with h
      · rw [SMap.vertex F n, F.comm_face]
      · rw [SMap.vertex F n, F.comm_face]

theorem nerve_vertex : (n : Nat) → (t : Fin (n + 1)) → (σ : (SSet.nerve P).cells n) →
    (SSet.nerve P).toFaceSet.vertex n t σ = SSet.nerveConst (σ.1 t) 0
  | 0, _, σ => Subtype.ext (funext fun _ =>
      _root_.congrArg σ.1 (Subsingleton.elim (α := Fin 1) _ _))
  | n + 1, t, σ => by
      unfold FaceSet.vertex
      split_ifs with h
      · rw [nerve_vertex n]
        subst h
        refine _root_.congrArg (SSet.nerveConst · 0) (_root_.congrArg σ.1 ?_)
        rw [Fin.zero_succAbove, Fin.succ_last]
      · rw [nerve_vertex n]
        refine _root_.congrArg (SSet.nerveConst · 0) (_root_.congrArg σ.1 ?_)
        rw [Fin.succAbove_last]
        exact Fin.castSucc_castPred t h

theorem prod_vertex {X : SSet.{u}} {Y : SSet.{v}} : (n : Nat) → (t : Fin (n + 1)) →
    (σ : (X.prod Y).cells n) → (X.prod Y).toFaceSet.vertex n t σ =
      (X.toFaceSet.vertex n t σ.1, Y.toFaceSet.vertex n t σ.2)
  | 0, _, _ => rfl
  | n + 1, t, σ => by
      unfold FaceSet.vertex
      split_ifs with h
      · rw [prod_vertex n]; rfl
      · rw [prod_vertex n]; rfl

/-- A map into the nerve of a preorder is determined by its values on vertices. -/
theorem smap_nerve_apply {X : SSet.{v}} (F : SMap X (SSet.nerve P)) {n : Nat} (σ : X.cells n)
    (t : Fin (n + 1)) :
    (F.mapCells σ).1 t = (F.mapCells (X.toFaceSet.vertex n t σ)).1 0 := by
  rw [F.vertex, nerve_vertex]; rfl

/-! ## Cocones in the nerve of a preorder -/

section Cocones

variable {K : SSet.{v}} {n : Nat}

/-- The map `K × Δ¹ × Δⁿ → N(P)` with values `p a` at the end `0` of `Δ¹` and `y a` at the
end `1`. -/
def posetMap (p : Fin (n + 1) → SMap K (SSet.nerve P)) (y : Fin (n + 1) → P)
    (hp : ∀ a b, a ≤ b → ∀ k : K.cells 0, ((p a).mapCells k).1 0 ≤ ((p b).mapCells k).1 0)
    (hy : Monotone y) (hpy : ∀ a (k : K.cells 0), ((p a).mapCells k).1 0 ≤ y a) :
    SMap ((K.prod (SSet.stdSimplex 1)).prod (SSet.stdSimplex n)) (SSet.nerve P) where
  mapCells := fun σ => ⟨fun t => if σ.1.2.1 t = 0 then ((p (σ.2.1 t)).mapCells σ.1.1).1 t
      else y (σ.2.1 t), by
    intro s t hst
    have h1 : σ.1.2.1 s ≤ σ.1.2.1 t := σ.1.2.2 hst
    have h2 : σ.2.1 s ≤ σ.2.1 t := σ.2.2 hst
    dsimp only
    split_ifs with h h' h'
    · refine le_trans ?_ (((p (σ.2.1 t)).mapCells σ.1.1).2 hst)
      rw [smap_nerve_apply (p (σ.2.1 s)), smap_nerve_apply (p (σ.2.1 t))]
      exact hp _ _ h2 _
    · rw [smap_nerve_apply]
      exact (hpy _ _).trans (hy h2)
    · exact absurd (le_antisymm (h1.trans h'.le) (Fin.zero_le _)) h
    · exact hy h2⟩
  comm_face := fun i σ => Subtype.ext (funext fun t => by
    change (if σ.1.2.1 _ = 0 then ((p _).mapCells (K.face i σ.1.1)).1 t else _) = _
    rw [(p _).comm_face]
    rfl)
  comm_degen := fun i σ => Subtype.ext (funext fun t => by
    change (if σ.1.2.1 _ = 0 then ((p _).mapCells (K.degen i σ.1.1)).1 t else _) = _
    rw [(p _).comm_degen]
    rfl)

/-- The cell of cocones with diagrams `p a` and tips `y a`, for `a = 0, …, n`. -/
def posetCell (p : Fin (n + 1) → SMap K (SSet.nerve P)) (y : Fin (n + 1) → P)
    (hp : ∀ a b, a ≤ b → ∀ k : K.cells 0, ((p a).mapCells k).1 0 ≤ ((p b).mapCells k).1 0)
    (hy : Monotone y) (hpy : ∀ a (k : K.cells 0), ((p a).mapCells k).1 0 ≤ y a) :
    SSet.CoconeCell K (SSet.nerve P) n where
  map := posetMap p y hp hy hpy
  tip := SMap.nerve y hy
  map_tip := fun _ _ => rfl

theorem posetCell_diagram (p : Fin (n + 1) → SMap K (SSet.nerve P)) (y : Fin (n + 1) → P)
    (hp : ∀ a b, a ≤ b → ∀ k : K.cells 0, ((p a).mapCells k).1 0 ≤ ((p b).mapCells k).1 0)
    (hy : Monotone y) (hpy : ∀ a (k : K.cells 0), ((p a).mapCells k).1 0 ≤ y a)
    (i : Fin (n + 1)) : (posetCell p y hp hy hpy).diagram i = p i := rfl

theorem cocone_map_apply (T : SSet.CoconeCell K (SSet.nerve P) n) {m : Nat}
    (σ : ((K.prod (SSet.stdSimplex 1)).prod (SSet.stdSimplex n)).cells m) (t : Fin (m + 1)) :
    (T.map.mapCells σ).1 t = if σ.1.2.1 t = 0 then
      ((T.diagram (σ.2.1 t)).mapCells σ.1.1).1 t else (T.tipVertex (σ.2.1 t)).1 0 := by
  rw [smap_nerve_apply, prod_vertex, prod_vertex, nerve_vertex, nerve_vertex]
  split_ifs with h
  · rw [h, smap_nerve_apply (T.diagram _)]; rfl
  · have h : σ.1.2.1 t = 1 := by revert h; generalize σ.1.2.1 t = b; revert b; decide
    rw [h, T.map_tip]; rfl

theorem cocone_tip_apply (T : SSet.CoconeCell K (SSet.nerve P) n) {m : Nat}
    (a : (SSet.stdSimplex n).cells m) (t : Fin (m + 1)) :
    (T.tip.mapCells a).1 t = (T.tipVertex (a.1 t)).1 0 := by
  rw [smap_nerve_apply, nerve_vertex]; rfl

/-- A cell of cocones in the nerve of a preorder is determined by its diagrams and tips. -/
theorem cocone_ext {T T' : SSet.CoconeCell K (SSet.nerve P) n}
    (hd : ∀ i, T.diagram i = T'.diagram i)
    (ht : ∀ i, (T.tipVertex i).1 0 = (T'.tipVertex i).1 0) : T = T' := by
  refine SSet.CoconeCell.ext (SMap.ext fun m σ => Subtype.ext (funext fun t => ?_))
    (SMap.ext fun m a => Subtype.ext (funext fun t => ?_))
  · rw [cocone_map_apply, cocone_map_apply, hd, ht]
  · rw [cocone_tip_apply, cocone_tip_apply, ht]

theorem cocone_diagram_le_tip (T : SSet.CoconeCell K (SSet.nerve P) n) (i : Fin (n + 1))
    (k : K.cells 0) : ((T.diagram i).mapCells k).1 0 ≤ (T.tipVertex i).1 0 := by
  have h := (T.map.mapCells ((K.degen 0 k, SSet.arrow), SSet.nerveConst i 1)).2
    (Fin.zero_le (1 : Fin 2))
  have h0 := cocone_map_apply T ((K.degen 0 k, SSet.arrow), SSet.nerveConst i 1) 0
  have h1 := cocone_map_apply T ((K.degen 0 k, SSet.arrow), SSet.nerveConst i 1) 1
  replace h0 := h0.trans (if_pos rfl)
  replace h1 := h1.trans (if_neg (show (1 : Fin 2) ≠ 0 by decide))
  refine le_trans (le_of_eq ?_) ((h0.symm.le.trans h).trans h1.le)
  change _ = ((T.diagram i).mapCells (K.degen 0 k)).1 0
  rw [(T.diagram i).comm_degen]
  rfl

theorem cocone_tip_le_tip (T : SSet.CoconeCell K (SSet.nerve P) n) {i j : Fin (n + 1)}
    (h : i ≤ j) : (T.tipVertex i).1 0 ≤ (T.tipVertex j).1 0 := by
  have h := (T.tip.mapCells (nerveEdge h)).2 (Fin.zero_le (1 : Fin 2))
  rw [cocone_tip_apply, cocone_tip_apply] at h
  exact h

end Cocones

/-! ## Colimits are least upper bounds, pullbacks are greatest lower bounds -/

theorem isTerminal_of_equiv {A : FaceSet.{u}} {B : FaceSet.{v}}
    (φ : ∀ n, A.cells n ≃ B.cells n)
    (hφ : ∀ n i σ, φ n (A.face i σ) = B.face i (φ (n + 1) σ)) (a : A.cells 0)
    (h : B.IsTerminal (φ 0 a)) : A.IsTerminal a := by
  intro n x hx hv
  have hlast : ∀ n σ, φ 0 (A.lastVertex n σ) = B.lastVertex n (φ n σ) := by
    intro n
    induction n with
    | zero => intro σ; rfl
    | succ n ih =>
        intro σ
        exact (ih _).trans (_root_.congrArg (B.lastVertex n) (hφ n 0 σ))
  obtain ⟨σ, hσ⟩ := h n (fun j => φ n (x j)) (by
    match n, x, hx with
    | 0, _, _ => trivial
    | n + 1, x, hx => intro i j hij; rw [← hφ, ← hφ, hx i j hij]) (by rw [← hlast, hv])
  refine ⟨(φ (n + 1)).symm σ, fun j => (φ n).injective ?_⟩
  rw [hφ, Equiv.apply_symm_apply]
  exact hσ j

/-- Terminal vertices correspond under an isomorphism of simplicial sets. -/
theorem isTerminal_congr {A : FaceSet.{u}} {B : FaceSet.{v}} (φ : ∀ n, A.cells n ≃ B.cells n)
    (hφ : ∀ n i σ, φ n (A.face i σ) = B.face i (φ (n + 1) σ)) (a : A.cells 0) :
    A.IsTerminal a ↔ B.IsTerminal (φ 0 a) := by
  refine ⟨fun h => isTerminal_of_equiv (fun n => (φ n).symm) (fun n i σ => ?_) (φ 0 a) ?_,
    isTerminal_of_equiv φ hφ a⟩
  · rw [Equiv.symm_apply_eq, hφ, Equiv.apply_symm_apply]
  · rwa [Equiv.symm_apply_apply]

/-- Initial vertices correspond under an isomorphism of simplicial sets. -/
theorem isInitial_congr {A : FaceSet.{u}} {B : FaceSet.{v}} (φ : ∀ n, A.cells n ≃ B.cells n)
    (hφ : ∀ n i σ, φ n (A.face i σ) = B.face i (φ (n + 1) σ)) (a : A.cells 0) :
    A.IsInitial a ↔ B.IsInitial (φ 0 a) :=
  isTerminal_congr (A := A.op) (B := B.op) φ (fun n i σ => hφ n i.rev σ) a

section Colimits

variable {K : SSet.{v}}

/-- Cocones under `p : K → N(P)` are the chains of upper bounds of the values of `p`. -/
def coconesEquiv (p : SMap K (SSet.nerve P)) (n : Nat) :
    (SSet.cocones p).cells n ≃
      (SSet.nerve { y : P // ∀ k : K.cells 0, (p.mapCells k).1 0 ≤ y }).cells n where
  toFun := fun T => ⟨fun t => ⟨(T.1.tipVertex t).1 0, fun k => by
    have h := cocone_diagram_le_tip T.1 t k
    rwa [show T.1.diagram t = p from SMap.ext fun _ k => T.2 k _] at h⟩,
    fun _ _ h => cocone_tip_le_tip T.1 h⟩
  invFun := fun y => ⟨posetCell (fun _ => p) (fun t => (y.1 t).1) (fun _ _ _ _ => le_rfl)
    (fun _ _ h => y.2 h) (fun t k => (y.1 t).2 k), fun _ _ => rfl⟩
  left_inv := fun T => Subtype.ext (cocone_ext
    (fun i => SMap.ext fun _ k => (T.2 k _).symm) (fun _ => rfl))
  right_inv := fun _ => rfl

/-- A cocone in the nerve of a preorder is a colimit exactly when its tip is a least upper
bound of the values of the diagram on vertices. -/
theorem nerve_isColimit_iff (c : K.Cocone (SSet.nerve P)) : c.IsColimit ↔
    IsLUB (Set.range fun k : K.cells 0 => ((c.diagram 0).mapCells k).1 0)
      ((c.tipVertex 0).1 0) := by
  refine (isInitial_congr (coconesEquiv (c.diagram 0)) (fun _ _ _ => rfl) _).trans ?_
  rw [nerve_isInitial_iff]
  constructor
  · intro h
    refine ⟨?_, fun y hy => h ⟨y, fun k => hy ⟨k, rfl⟩⟩⟩
    rintro _ ⟨k, rfl⟩
    exact cocone_diagram_le_tip c 0 k
  · intro h y
    refine h.2 ?_
    rintro _ ⟨k, rfl⟩
    exact y.2 k

/-- The nerve of a preorder has all colimits of size `w` exactly when every family indexed by
a type of size `w` has a least upper bound. -/
theorem nerve_hasColimits_iff : (SSet.nerve P).HasColimits.{u, w} ↔
    ∀ (I : Type w) (f : I → P), ∃ y, IsLUB (Set.range f) y := by
  constructor
  · intro h I f
    obtain ⟨c, hc, hl⟩ := h (SSet.discrete I)
      ⟨fun {m} i => SSet.nerveConst (f i) m, fun _ _ => rfl, fun _ _ => rfl⟩
    rw [nerve_isColimit_iff, hc] at hl
    exact ⟨_, hl⟩
  · intro h K p
    obtain ⟨y, hy⟩ := h (K.cells 0) fun k => (p.mapCells k).1 0
    refine ⟨posetCell (fun _ => p) (fun _ => y) (fun _ _ _ _ => le_rfl) monotone_const
      (fun _ k => hy.1 ⟨k, rfl⟩), rfl, ?_⟩
    rw [nerve_isColimit_iff]
    exact hy

end Colimits

section Pullbacks

theorem nerve_lastEdge : (n : Nat) → (σ : (SSet.nerve P).cells (n + 1)) → (t : Fin 2) →
    ((SSet.nerve P).toFaceSet.lastEdge n σ).1 t = σ.1 ⟨t.val + n, by omega⟩
  | 0, σ, t => rfl
  | n + 1, σ, t => by
      refine (nerve_lastEdge n ((SSet.nerve P).face 0 σ) t).trans (_root_.congrArg σ.1 ?_)
      rw [Fin.zero_succAbove]
      rfl

/-- The sequence `w 0, …, w n, b, d`. -/
def extendTwo {n : Nat} (w : Fin (n + 1) → P) (b d : P) (u : Fin (n + 3)) : P :=
  if h : u.val ≤ n then w ⟨u.val, by omega⟩ else if u.val = n + 1 then b else d

theorem extendTwo_monotone {n : Nat} {w : Fin (n + 1) → P} {b d : P} (hw : Monotone w)
    (hb : ∀ t, w t ≤ b) (hd : b ≤ d) : Monotone (extendTwo w b d) := by
  intro s t hst
  have hst : s.val ≤ t.val := hst
  unfold extendTwo
  split_ifs
  all_goals first
    | exact hw hst
    | exact hb _
    | exact (hb _).trans hd
    | exact le_rfl
    | exact hd
    | omega

omit [Preorder P] in
theorem extendTwo_low {n : Nat} (w : Fin (n + 1) → P) (b d : P) (t : Fin (n + 1)) :
    extendTwo w b d t.castSucc.castSucc = w t := dif_pos (Nat.lt_succ_iff.mp t.isLt)

theorem extendTwo_lastEdge {n : Nat} {w : Fin (n + 1) → P} {f : (SSet.nerve P).cells 1}
    (h : Monotone (extendTwo w (f.1 0) (f.1 1))) :
    (SSet.nerve P).toFaceSet.lastEdge (n + 1) ⟨_, h⟩ = f := by
  refine Subtype.ext (funext fun t => (nerve_lastEdge _ _ t).trans ?_)
  revert t
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · have h1 : ¬(0 + (n + 1) ≤ n) := by omega
    have h2 : 0 + (n + 1) = n + 1 := by omega
    exact (dif_neg h1).trans (if_pos h2)
  · have h1 : ¬(1 + (n + 1) ≤ n) := by omega
    have h2 : ¬(1 + (n + 1) = n + 1) := by omega
    exact (dif_neg h1).trans (if_neg h2)

/-- A sequence is recovered from its first vertices and its last edge. -/
theorem extendTwo_eq {n : Nat} (σ : (SSet.nerve P).cells (n + 2)) {f : (SSet.nerve P).cells 1}
    (h : (SSet.nerve P).toFaceSet.lastEdge (n + 1) σ = f) :
    extendTwo (fun t => σ.1 t.castSucc.castSucc) (f.1 0) (f.1 1) = σ.1 := by
  subst h
  funext u
  rw [nerve_lastEdge, nerve_lastEdge]
  have := u.isLt
  unfold extendTwo
  split_ifs with h1 h2
  · rfl
  · exact _root_.congrArg σ.1 (Fin.ext (by change 0 + (n + 1) = u.val; omega))
  · exact _root_.congrArg σ.1 (Fin.ext (by change 1 + (n + 1) = u.val; omega))

theorem skip_low {n : Nat} (t : Fin (n + 1)) :
    (Fin.last (n + 1)).castSucc.succAbove t.castSucc = t.castSucc.castSucc :=
  Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last t))

theorem skip_last {n : Nat} :
    (Fin.last (n + 1)).castSucc.succAbove (Fin.last (n + 1)) = Fin.last (n + 2) :=
  (Fin.succAbove_of_le_castSucc _ _ le_rfl).trans (Fin.succ_last _)

theorem le_of_lastEdge {n : Nat} (σ : (SSet.nerve P).cells (n + 2))
    {f : (SSet.nerve P).cells 1} (h : (SSet.nerve P).toFaceSet.lastEdge (n + 1) σ = f)
    (t : Fin (n + 1)) : σ.1 t.castSucc.castSucc ≤ f.1 0 := by
  subst h
  rw [nerve_lastEdge]
  refine σ.2 ?_
  change t.val ≤ 0 + (n + 1)
  have := t.isLt
  omega

theorem low_face {n : Nat} (i : Fin (n + 2)) (t : Fin (n + 1)) :
    i.castSucc.castSucc.succAbove t.castSucc.castSucc = (i.succAbove t).castSucc.castSucc := by
  apply Fin.ext
  simp only [val_succAbove, Fin.val_castSucc]

theorem cone_low_eq {f g : (SSet.nerve P).cells 1} {n : Nat}
    (p : ((SSet.nerve P).toFaceSet.cones f g).cells n) (t : Fin (n + 1)) :
    p.1.1.1 t.castSucc.castSucc = p.1.2.1 t.castSucc.castSucc := by
  have ha := congrFun (_root_.congrArg Subtype.val p.2.2.2) t.castSucc
  change p.1.1.1 _ = p.1.2.1 _ at ha
  rwa [skip_low] at ha

/-- Cones over a cospan `b → d ← c` in the nerve are the chains of common lower bounds of `b`
and `c`. -/
def conesEquiv (f g : (SSet.nerve P).cells 1) (h : f.1 1 = g.1 1) (n : Nat) :
    ((SSet.nerve P).toFaceSet.cones f g).cells n ≃
      (SSet.nerve { w : P // w ≤ f.1 0 ∧ w ≤ g.1 0 }).cells n where
  toFun := fun p => ⟨fun t => ⟨p.1.1.1 t.castSucc.castSucc, le_of_lastEdge _ p.2.1 t,
    (cone_low_eq p t).le.trans (le_of_lastEdge _ p.2.2.1 t)⟩, fun _ _ hst => p.1.1.2 hst⟩
  invFun := fun w => ⟨(⟨extendTwo (fun t => (w.1 t).1) (f.1 0) (f.1 1),
      extendTwo_monotone (fun _ _ hst => w.2 hst) (fun t => (w.1 t).2.1) (f.2 (Fin.zero_le _))⟩,
    ⟨extendTwo (fun t => (w.1 t).1) (g.1 0) (g.1 1),
      extendTwo_monotone (fun _ _ hst => w.2 hst) (fun t => (w.1 t).2.2) (g.2 (Fin.zero_le _))⟩),
    extendTwo_lastEdge _, extendTwo_lastEdge _, Subtype.ext (funext fun t => by
      change extendTwo (fun t => (w.1 t).1) (f.1 0) (f.1 1) _ =
        extendTwo (fun t => (w.1 t).1) (g.1 0) (g.1 1) _
      rcases Fin.eq_castSucc_or_eq_last t with ⟨s, rfl⟩ | rfl
      · rw [skip_low, extendTwo_low, extendTwo_low]
      · rw [skip_last, h]
        have h1 : ¬(Fin.last (n + 2)).val ≤ n := by rw [Fin.val_last]; omega
        have h2 : ¬(Fin.last (n + 2)).val = n + 1 := by rw [Fin.val_last]; omega
        unfold extendTwo
        rw [dif_neg h1, dif_neg h1, if_neg h2, if_neg h2])⟩
  left_inv := fun p => Subtype.ext (Prod.ext (Subtype.ext (extendTwo_eq _ p.2.1))
    (Subtype.ext ((_root_.congrArg (fun w => extendTwo w (g.1 0) (g.1 1))
      (funext (cone_low_eq p))).trans (extendTwo_eq _ p.2.2.1))))
  right_inv := fun w => Subtype.ext (funext fun t => Subtype.ext
    (extendTwo_low (fun t => (w.1 t).1) (f.1 0) (f.1 1) t))

/-- A square in the nerve of a preorder is a pullback exactly when its first corner is a
greatest lower bound of the two middle corners. -/
theorem nerve_isPullback_iff (Q : (SSet.nerve P).toFaceSet.Square) :
    Q.IsPullback ↔ IsGLB {Q.upper.1 1, Q.lower.1 1} (Q.upper.1 0) := by
  have h0 : Q.upper.1 0 = Q.lower.1 0 := congrFun (_root_.congrArg Subtype.val Q.diagonal) 0
  have h1 : Q.right.1 1 = Q.bottom.1 1 := congrFun (_root_.congrArg Subtype.val Q.diagonal) 1
  refine (isTerminal_congr (conesEquiv Q.right Q.bottom h1) (fun _ i p =>
    Subtype.ext (funext fun t => Subtype.ext (_root_.congrArg p.1.1.1 (low_face i t)))) _).trans ?_
  rw [nerve_isTerminal_iff]
  constructor
  · intro h
    refine ⟨?_, fun w hw => h ⟨w, hw (Or.inl rfl), hw (Or.inr rfl)⟩⟩
    rintro _ (rfl | rfl)
    · exact Q.upper.2 (Fin.zero_le _)
    · rw [h0]; exact Q.lower.2 (Fin.zero_le _)
  · intro h w
    refine h.2 ?_
    rintro _ (rfl | rfl)
    · exact w.2.1
    · exact w.2.2

end Pullbacks

/-! ## Cartesian transformations -/

section Cartesian

variable {K : SSet.{v}}

/-- On the diagrams, a transformation of cocones in the nerve of a preorder is cartesian
exactly when, for every edge `x → y` of `K`, the value of the source at `x` is a greatest lower
bound of its value at `y` and the value of the target at `x`. -/
theorem nerve_isCartesianOnDiagram_iff (T : SSet.CoconeCell K (SSet.nerve P) 1) :
    T.IsCartesianOnDiagram ↔ ∀ e : K.cells 1,
      IsGLB {((T.diagram 0).mapCells e).1 1, ((T.diagram 1).mapCells e).1 0}
        (((T.diagram 0).mapCells e).1 0) := by
  refine forall_congr' fun e => ?_
  rw [nerve_isPullback_iff]
  have h0 : ((SSet.transformationSquare T.map (e, SSet.nerveConst 0 1)).upper).1 0 =
      ((T.diagram 0).mapCells e).1 0 := by
    refine (cocone_map_apply T _ 0).trans ((if_pos rfl).trans ?_)
    change ((T.diagram 0).mapCells (K.degen 1 e)).1 0 = _
    rw [(T.diagram 0).comm_degen]; rfl
  have h1 : ((SSet.transformationSquare T.map (e, SSet.nerveConst 0 1)).upper).1 1 =
      ((T.diagram 0).mapCells e).1 1 := by
    refine (cocone_map_apply T _ 1).trans ((if_pos rfl).trans ?_)
    change ((T.diagram 0).mapCells (K.degen 1 e)).1 1 = _
    rw [(T.diagram 0).comm_degen]; rfl
  have h2 : ((SSet.transformationSquare T.map (e, SSet.nerveConst 0 1)).lower).1 1 =
      ((T.diagram 1).mapCells e).1 0 := by
    refine (cocone_map_apply T _ 1).trans ((if_pos rfl).trans ?_)
    change ((T.diagram 1).mapCells (K.degen 0 e)).1 1 = _
    rw [(T.diagram 1).comm_degen]; rfl
  rw [h0, h1, h2]

/-- At the tip, a transformation of cocones in the nerve of a preorder is cartesian exactly
when every value of the source diagram is a greatest lower bound of the tip of the source and
the value of the target diagram. -/
theorem nerve_isCartesianAtTip_iff (T : SSet.CoconeCell K (SSet.nerve P) 1) :
    T.IsCartesianAtTip ↔ ∀ k : K.cells 0,
      IsGLB {(T.tipVertex 0).1 0, ((T.diagram 1).mapCells k).1 0}
        (((T.diagram 0).mapCells k).1 0) := by
  refine forall_congr' fun k => ?_
  rw [nerve_isPullback_iff]
  have h0 : ((SSet.transformationSquare T.map (K.degen 0 k, SSet.arrow)).upper).1 0 =
      ((T.diagram 0).mapCells k).1 0 := by
    refine (cocone_map_apply T _ 0).trans ((if_pos rfl).trans ?_)
    change ((T.diagram 0).mapCells (K.degen 1 (K.degen 0 k))).1 0 = _
    rw [(T.diagram 0).comm_degen, (T.diagram 0).comm_degen]; rfl
  have h1 : ((SSet.transformationSquare T.map (K.degen 0 k, SSet.arrow)).upper).1 1 =
      (T.tipVertex 0).1 0 :=
    (cocone_map_apply T _ 1).trans (if_neg (show ¬(1 : Fin 2) = 0 by decide))
  have h2 : ((SSet.transformationSquare T.map (K.degen 0 k, SSet.arrow)).lower).1 1 =
      ((T.diagram 1).mapCells k).1 0 := by
    refine (cocone_map_apply T _ 1).trans ((if_pos rfl).trans ?_)
    change ((T.diagram 1).mapCells (K.degen 0 (K.degen 0 k))).1 1 = _
    rw [(T.diagram 1).comm_degen, (T.diagram 1).comm_degen]; rfl
  rw [h0, h1, h2]

end Cartesian

/-! ## Functors into the nerve of a preorder

A map from `X` to the nerve of a preorder is determined by its values on vertices.  A natural
transformation `F → G` exists exactly when `F ≤ G` on vertices, and an adjunction between two
nerves is a Galois connection. -/

section Functors

variable {K : SSet.{v}} {n : Nat}

/-- The cell of `Hom(K, N(P))` given by an increasing sequence of maps `p 0 ≤ ⋯ ≤ p n`. -/
def homCell (p : Fin (n + 1) → SMap K (SSet.nerve P))
    (hp : ∀ a b, a ≤ b → ∀ k : K.cells 0, ((p a).mapCells k).1 0 ≤ ((p b).mapCells k).1 0) :
    (K.homCx (SSet.nerve P)).cells n where
  mapCells := fun σ => ⟨fun t => ((p (σ.2.1 t)).mapCells σ.1).1 t, by
    intro s t hst
    refine le_trans ?_ (((p (σ.2.1 t)).mapCells σ.1).2 hst)
    change ((p (σ.2.1 s)).mapCells σ.1).1 s ≤ ((p (σ.2.1 t)).mapCells σ.1).1 s
    rw [smap_nerve_apply (p (σ.2.1 s)), smap_nerve_apply (p (σ.2.1 t))]
    exact hp _ _ (σ.2.2 hst) _⟩
  comm_face := fun i σ => Subtype.ext (funext fun t => by
    change ((p _).mapCells (K.face i σ.1)).1 t = _
    rw [(p _).comm_face]
    rfl)
  comm_degen := fun i σ => Subtype.ext (funext fun t => by
    change ((p _).mapCells (K.degen i σ.1)).1 t = _
    rw [(p _).comm_degen]
    rfl)

/-- A cell of `Hom(K, N(P))` is determined by its values at pairs of vertices. -/
theorem homCell_ext {H H' : SMap (K.prod (SSet.stdSimplex n)) (SSet.nerve P)}
    (h : ∀ (i : Fin (n + 1)) (k : K.cells 0),
      (H.mapCells (k, SSet.nerveConst i 0)).1 0 = (H'.mapCells (k, SSet.nerveConst i 0)).1 0) :
    H = H' := by
  refine SMap.ext fun m σ => Subtype.ext (funext fun t => ?_)
  rw [smap_nerve_apply H, smap_nerve_apply H', prod_vertex, nerve_vertex]
  exact h _ _

/-- If `F ≤ G` on vertices, there is a natural transformation from `F` to `G`. -/
def nerveNatTrans {F G : SMap K (SSet.nerve P)}
    (h : ∀ k : K.cells 0, (F.mapCells k).1 0 ≤ (G.mapCells k).1 0) : SMap.NatTrans F G where
  cell := homCell (fun i : Fin 2 => if i = 0 then F else G) (by
    intro a b hab k
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact h k
    · exact absurd (le_antisymm (hab.trans h2.le) (Fin.zero_le _)) h1
    · exact le_rfl)
  source := homCell_ext fun i k => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  target := homCell_ext fun i k => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl

/-- A natural transformation from `F` to `G` shows that `F ≤ G` on vertices. -/
theorem natTrans_le {F G : SMap K (SSet.nerve P)} (η : SMap.NatTrans F G) (k : K.cells 0) :
    (F.mapCells k).1 0 ≤ (G.mapCells k).1 0 := by
  have h0 := η.component_source k
  have h1 := η.component_target k
  have h := (η.component k).2 (Fin.zero_le (1 : Fin 2))
  have e0 : (η.component k).1 0 = (F.mapCells k).1 0 :=
    congrFun (_root_.congrArg Subtype.val h0) 0
  have e1 : (η.component k).1 1 = (G.mapCells k).1 0 :=
    congrFun (_root_.congrArg Subtype.val h1) 0
  rwa [e0, e1] at h

/-- In `Hom(K, N(P))` a triangle exists as soon as its three sides fit together. -/
theorem homCx_isComposite {F G H : SMap K (SSet.nerve P)} (a : SMap.NatTrans F G)
    (b : SMap.NatTrans G H) (c : SMap.NatTrans F H) :
    (K.homCx (SSet.nerve P)).IsComposite a.cell b.cell c.cell := by
  have hFG := natTrans_le a
  have hGH := natTrans_le b
  have ends : ∀ {F G : SMap K (SSet.nerve P)} (η : SMap.NatTrans F G) (i : Fin 2)
      (k : K.cells 0), (SMap.mapCells (X := K.prod (SSet.stdSimplex 1)) η.cell
        (k, SSet.nerveConst i 0)).1 0 = ((if i = 0 then F else G).mapCells k).1 0 := by
    intro F G η i k
    rcases (show i = 0 ∨ i = 1 by revert i; decide) with rfl | rfl
    · rw [η.at_zero]; rfl
    · rw [η.at_one]; rfl
  refine ⟨homCell (fun i : Fin 3 => if i = 0 then F else if i = 1 then G else H) (by
    intro a b hab k
    split_ifs with h1 h2 h2 h3 h4 h5 h6 h7
    all_goals first
      | exact le_rfl
      | exact hFG k
      | exact hGH k
      | exact (hFG k).trans (hGH k)
      | (exfalso; revert a b; decide)), ?_, ?_, ?_⟩
  · refine homCell_ext fun i k => ((?_ : _ = _).trans (ends a i k).symm)
    rcases (show i = 0 ∨ i = 1 by revert i; decide) with rfl | rfl <;> rfl
  · refine homCell_ext fun i k => ((?_ : _ = _).trans (ends b i k).symm)
    rcases (show i = 0 ∨ i = 1 by revert i; decide) with rfl | rfl <;> rfl
  · refine homCell_ext fun i k => ((?_ : _ = _).trans (ends c i k).symm)
    rcases (show i = 0 ∨ i = 1 by revert i; decide) with rfl | rfl <;> rfl

end Functors

end PosetNerve

/-- The monotone map on vertices given by a map of nerves. -/
def nerveFunction {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (F : SMap (SSet.nerve P) (SSet.nerve Q)) (x : P) : Q :=
  (F.mapCells (SSet.nerveConst x 0)).1 0

theorem nerveFunction_mono {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (F : SMap (SSet.nerve P) (SSet.nerve Q)) : Monotone (nerveFunction F) := by
  intro x y hxy
  have h := (F.mapCells (nerveEdge hxy)).2 (Fin.zero_le (1 : Fin 2))
  rw [smap_nerve_apply F (nerveEdge hxy) 0, smap_nerve_apply F (nerveEdge hxy) 1,
    nerve_vertex, nerve_vertex] at h
  exact h

/-- A Galois connection is an adjunction between the nerves. -/
def galoisAdj {P : Type u} {Q : Type v} [Preorder P] [Preorder Q] {l : P → Q} {r : Q → P}
    (h : GaloisConnection l r) : QAdj (nerveQCat P) (nerveQCat Q) where
  leftAdj := SMap.nerve l h.monotone_l
  rightAdj := SMap.nerve r h.monotone_u
  unit := nerveNatTrans fun k => h.le_u_l (k.1 0)
  counit := nerveNatTrans fun k => h.l_u_le (k.1 0)
  triangle_left := homCx_isComposite
    ((nerveNatTrans (F := SMap.id (SSet.nerve P))
      (G := (SMap.nerve r h.monotone_u).comp (SMap.nerve l h.monotone_l))
      fun k => h.le_u_l (k.1 0)).whiskerLeft (SMap.nerve l h.monotone_l))
    (SMap.NatTrans.whiskerRight (SMap.nerve l h.monotone_l) (nerveNatTrans
      (F := (SMap.nerve l h.monotone_l).comp (SMap.nerve r h.monotone_u))
      (G := SMap.id (SSet.nerve Q)) fun k => h.l_u_le (k.1 0)))
    (SMap.NatTrans.id (SMap.nerve l h.monotone_l))
  triangle_right := homCx_isComposite
    (SMap.NatTrans.whiskerRight (SMap.nerve r h.monotone_u) (nerveNatTrans
      (F := SMap.id (SSet.nerve P))
      (G := (SMap.nerve r h.monotone_u).comp (SMap.nerve l h.monotone_l))
      fun k => h.le_u_l (k.1 0)))
    ((nerveNatTrans (F := (SMap.nerve l h.monotone_l).comp (SMap.nerve r h.monotone_u))
      (G := SMap.id (SSet.nerve Q)) fun k => h.l_u_le (k.1 0)).whiskerLeft
        (SMap.nerve r h.monotone_u))
    (SMap.NatTrans.id (SMap.nerve r h.monotone_u))

/-- An adjunction between nerves is a Galois connection.  So two arbitrary maps in opposite
directions are not adjoint. -/
theorem galoisConnection_of_adj {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (A : QAdj (nerveQCat P) (nerveQCat Q)) :
    GaloisConnection (nerveFunction A.leftAdj) (nerveFunction A.rightAdj) := by
  intro x y
  constructor
  · intro h
    have h1 := natTrans_le A.unit (SSet.nerveConst x 0)
    refine le_trans h1 (le_trans (le_of_eq ?_) (nerveFunction_mono A.rightAdj h))
    exact _root_.congrArg (fun σ => (A.rightAdj.mapCells (n := 0) σ).1 0)
      (Subtype.ext (funext fun t => by
        obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl))
  · intro h
    have h1 := natTrans_le A.counit (SSet.nerveConst y 0)
    refine le_trans (nerveFunction_mono A.leftAdj h) (le_trans (le_of_eq ?_) h1)
    exact _root_.congrArg (fun σ => (A.leftAdj.mapCells (n := 0) σ).1 0)
      (Subtype.ext (funext fun t => by
        obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl))

/-! ## Complete lattices -/

/-- The diagram on a discrete simplicial set given by a family. -/
def familyMap {P : Type u} [Preorder P] {I : Type v} (f : I → P) :
    SMap (SSet.discrete I) (SSet.nerve P) where
  mapCells := fun {m} i => SSet.nerveConst (f i) m
  comm_face := fun _ _ => rfl
  comm_degen := fun _ _ => rfl

section Lattice

variable {P : Type u} [CompleteLattice P]

theorem nerve_hasColimits : (SSet.nerve P).HasColimits.{u, w} :=
  nerve_hasColimits_iff.mpr fun _ f => ⟨⨆ i, f i, isLUB_iSup⟩

theorem nerve_hasPullbacks : (SSet.nerve P).toFaceSet.HasPullbacks := by
  intro f g h
  have h : f.1 1 = g.1 1 := congrFun (_root_.congrArg Subtype.val h) 0
  let w : (SSet.nerve { w : P // w ≤ f.1 0 ∧ w ≤ g.1 0 }).cells 0 :=
    SSet.nerveConst ⟨f.1 0 ⊓ g.1 0, inf_le_left, inf_le_right⟩ 0
  let p := (conesEquiv f g h 0).symm w
  refine ⟨⟨p.1.1, p.1.2, p.2.2.2⟩, p.2.1, p.2.2.1, (nerve_isPullback_iff _).mpr ?_⟩
  exact isGLB_pair

/-- The nerve of a complete lattice has all small colimits.  For `P = Set (Type u)`, for
example, it has more than one object. -/
def latticePresentable (P : Type (u + 1)) [CompleteLattice P] : PresentableCat.{u} where
  under := nerveQCat P
  kappa := 0
  cocomplete := nerve_hasColimits

/-- The tip of a colimit in the nerve of a complete lattice is the join of the diagram. -/
noncomputable def nerveColimitPath {K : SSet.{w}} (c : K.Cocone (SSet.nerve P))
    (h : c.IsColimit) :
    Path ((c.tipVertex 0).1 0) (⨆ k : K.cells 0, ((c.diagram 0).mapCells k).1 0) :=
  Path.ofEq ((nerve_isColimit_iff c).mp h).iSup_eq.symm

/-- The first corner of a pullback square in the nerve of a complete lattice is the meet of the
two middle corners. -/
noncomputable def nervePullbackPath (Q : (SSet.nerve P).toFaceSet.Square) (h : Q.IsPullback) :
    Path (Q.upper.1 0) (Q.upper.1 1 ⊓ Q.lower.1 1) :=
  Path.ofEq (((nerve_isPullback_iff Q).mp h).unique isGLB_pair)

/-- Colimits in the nerve of a complete lattice are universal exactly when finite meets
distribute over arbitrary joins, that is, when the lattice is a frame. -/
theorem nerve_hasUniversalColimits_iff : (SSet.nerve P).HasUniversalColimits.{u, w} ↔
    ∀ (I : Type w) (f : I → P) (a : P), a ⊓ ⨆ i, f i = ⨆ i, a ⊓ f i := by
  constructor
  · intro h I f a
    let T : SSet.CoconeCell (SSet.discrete I) (SSet.nerve P) 1 :=
      posetCell (fun c => familyMap fun i => if c = 0 then a ⊓ f i else f i)
        (fun c => if c = 0 then a ⊓ ⨆ i, f i else ⨆ i, f i)
        (fun c d hcd i => by
          change (if c = 0 then _ else _) ≤ (if d = 0 then _ else _)
          split_ifs with h1 h2 h2
          · exact le_rfl
          · exact inf_le_right
          · exact absurd (le_antisymm (hcd.trans h2.le) (Fin.zero_le _)) h1
          · exact le_rfl)
        (fun c d hcd => by
          dsimp only
          split_ifs with h1 h2 h2
          · exact le_rfl
          · exact inf_le_right
          · exact absurd (le_antisymm (hcd.trans h2.le) (Fin.zero_le _)) h1
          · exact le_rfl)
        (fun c i => by
          change (if c = 0 then _ else _) ≤ (if c = 0 then _ else _)
          split_ifs
          · exact inf_le_inf_left a (le_iSup f i)
          · exact le_iSup f i)
    have hT := h (SSet.discrete I) T
      ((nerve_isColimit_iff _).mpr (isLUB_iSup (f := f)))
      ((nerve_isCartesianOnDiagram_iff T).mpr fun i => by
        change IsGLB {a ⊓ f i, f i} (a ⊓ f i)
        have := isGLB_pair (a := a ⊓ f i) (b := f i)
        rwa [inf_assoc, inf_idem] at this)
      ((nerve_isCartesianAtTip_iff T).mpr fun i => by
        change IsGLB {a ⊓ ⨆ i, f i, f i} (a ⊓ f i)
        have := isGLB_pair (a := a ⊓ ⨆ i, f i) (b := f i)
        rwa [inf_assoc, inf_eq_right.mpr (le_iSup f i)] at this)
    have hT : IsLUB (Set.range fun i => a ⊓ f i) (a ⊓ ⨆ i, f i) := (nerve_isColimit_iff _).mp hT
    exact hT.iSup_eq.symm
  · intro h K T h1 _ h2
    rw [nerve_isColimit_iff] at h1 ⊢
    rw [nerve_isCartesianAtTip_iff] at h2
    have h1 : IsLUB (Set.range fun k : K.cells 0 => ((T.diagram 1).mapCells k).1 0)
      ((T.tipVertex 1).1 0) := h1
    change IsLUB (Set.range fun k : K.cells 0 => ((T.diagram 0).mapCells k).1 0)
      ((T.tipVertex 0).1 0)
    have h3 : (T.tipVertex 0).1 0 = ⨆ k : K.cells 0, ((T.diagram 0).mapCells k).1 0 := by
      rw [← inf_eq_left.mpr (cocone_tip_le_tip T (Fin.zero_le 1)), ← h1.iSup_eq, h]
      exact iSup_congr fun k => isGLB_pair.unique (h2 k)
    rw [h3]
    exact isLUB_iSup

/-- In the lattice of equivalence relations on three points, colimits exist but are not
universal: if `a`, `b` and `c` each join one pair of points, then `a ⊓ (b ⊔ c) = a`, while
`a ⊓ b` and `a ⊓ c` are the equality relation. -/
theorem setoid_not_hasUniversalColimits :
    ¬ (SSet.nerve (Setoid (Fin 3))).HasUniversalColimits.{0, 0} := by
  rw [nerve_hasUniversalColimits_iff]
  intro h
  let rel : Fin 3 → Setoid (Fin 3) := fun k => Setoid.ker fun i => decide (i = k)
  -- `rel k` joins the two points other than `k`
  let f : Bool → Setoid (Fin 3) := fun b => if b then rel 0 else rel 1
  have h1 : (rel 2 ⊓ ⨆ b, f b) 0 1 := by
    refine ⟨by change decide _ = decide _; decide, ?_⟩
    have h2 : (⨆ b, f b) 0 2 := (le_iSup f false) (show decide _ = decide _ by decide)
    have h3 : (⨆ b, f b) 2 1 := (le_iSup f true) (show decide _ = decide _ by decide)
    exact (⨆ b, f b).trans' h2 h3
  have h2 : ∀ b, rel 2 ⊓ f b = ⊥ := by
    intro b
    refine le_bot_iff.mp fun x y hxy => ?_
    obtain ⟨h3, h4⟩ := hxy
    change x = y
    cases b
    · change decide (x = 2) = decide (y = 2) at h3
      change decide (x = 1) = decide (y = 1) at h4
      revert x y; decide
    · change decide (x = 2) = decide (y = 2) at h3
      change decide (x = 0) = decide (y = 0) at h4
      revert x y; decide
  rw [h Bool f (rel 2), iSup_congr h2, iSup_const] at h1
  exact absurd (show (0 : Fin 3) = 1 from h1) (by decide)

/-- Descent fails in the nerve of every complete lattice with more than one element: the
square with corners `⊥`, `⊤`, `⊤`, `⊤` would have to be a pullback, because `⊤` is the join of
`⊥` and `⊤` and also of `⊤` and `⊤`. -/
theorem nerve_not_hasDescent [Nontrivial P] : ¬ (SSet.nerve P).HasDescent.{u, w} := by
  intro h
  let g : Fin 2 → ULift.{w} Bool → P := fun c i => if c = 0 then (if i.down then ⊤ else ⊥) else ⊤
  let T : SSet.CoconeCell (SSet.discrete (ULift.{w} Bool)) (SSet.nerve P) 1 :=
    posetCell (fun c => familyMap (g c)) (fun _ => ⊤)
      (fun c d hcd i => by
        change (if c = 0 then _ else _) ≤ (if d = 0 then _ else _)
        by_cases h1 : c = 0
        · by_cases h2 : d = 0
          · rw [if_pos h1, if_pos h2]
          · rw [if_neg h2]; exact le_top
        · rw [if_neg h1, if_neg (fun h2 : d = 0 =>
            h1 (le_antisymm (hcd.trans h2.le) (Fin.zero_le _)))])
      monotone_const (fun _ _ => le_top)
  have hT := h _ T
    ((nerve_isColimit_iff _).mpr (by
      change IsLUB (Set.range fun _ : ULift.{w} Bool => (⊤ : P)) ⊤
      exact ⟨fun _ _ => le_top, fun _ hb => hb ⟨⟨true⟩, rfl⟩⟩))
    ((nerve_isCartesianOnDiagram_iff T).mpr fun i => by
      change IsGLB {g 0 i, ⊤} (g 0 i)
      have := isGLB_pair (a := g 0 i) (b := ⊤)
      rwa [inf_top_eq] at this)
    ((nerve_isColimit_iff _).mpr (by
      change IsLUB (Set.range (g 0)) ⊤
      exact ⟨fun _ _ => le_top, fun _ hb => hb ⟨⟨true⟩, rfl⟩⟩))
  have h1 := (nerve_isCartesianAtTip_iff T).mp hT ⟨false⟩
  have h2 : IsGLB {(⊤ : P), ⊤} ⊥ := h1
  exact bot_ne_top (top_le_iff.mp (h2.2 (by simp [lowerBounds])))

/-- No `InfTopos` is the nerve of a complete lattice with more than one element. -/
theorem nerve_not_infTopos {P : Type (u + 1)} [CompleteLattice P] [Nontrivial P]
    (X : InfTopos.{u}) : X.under ≠ nerveQCat P := by
  intro h
  have hd := X.descent
  rw [h] at hd
  exact nerve_not_hasDescent hd

end Lattice

/-! ## Commutative monoids as symmetric monoidal structures -/

section Monoid

variable {A : Type u}

/-- Equal elements of a set, as a triangle of the discrete simplicial set. -/
theorem discrete_triangle {f g h : A} (hf : f = h) (hg : g = h) :
    (SSet.discrete A).IsComposite f g h := by
  subst hf; subst hg
  exact ⟨g, rfl, rfl, rfl⟩

/-- The multiplication of a monoid on cells of the discrete simplicial set. -/
def cellMul (A : Type u) [Mul A] {n : Nat} (x y : (SSet.discrete A).cells n) :
    (SSet.discrete A).cells n := (show A from x) * (show A from y)

theorem discrete_constCell (a : A) : (n : Nat) → (SSet.discrete A).constCell a n = a
  | 0 => rfl
  | n + 1 => discrete_constCell a n

/-- A commutative monoid, as a tensor product on the discrete quasi-category on its
elements. -/
def monoidSymMonData (A : Type u) [CommMonoid A] : SymMonData.{u} where
  under := (KanCx.discrete A).toQCat
  tensor := ⟨fun σ => cellMul A σ.1 σ.2, fun _ _ => rfl, fun _ _ => rfl⟩
  unit := (1 : A)
  associator := SMap.NatEquiv.ofEq (SMap.ext fun _ σ =>
    mul_assoc (show A from σ.1.1) (show A from σ.1.2) (show A from σ.2))
  leftUnitor := SMap.NatEquiv.ofEq (SMap.ext fun n x =>
    (_root_.congrArg (fun a : A => a * (show A from x)) (discrete_constCell (1 : A) n)).trans
      (one_mul (show A from x)))
  rightUnitor := SMap.NatEquiv.ofEq (SMap.ext fun n x =>
    (_root_.congrArg (fun a : A => (show A from x) * a) (discrete_constCell (1 : A) n)).trans
      (mul_one (show A from x)))
  braiding := SMap.NatEquiv.ofEq (SMap.ext fun _ σ =>
    mul_comm (show A from σ.1) (show A from σ.2))

/-- It satisfies the pentagon, the triangle, the hexagon and the symmetry law. -/
theorem monoidSymMonCat_coherence (A : Type u) [CommMonoid A] :
    MonCoherence (monoidSymMonData A) := by
  let α : A → A → A → A := fun a b c => (monoidSymMonData A).assocMor a b c
  let β : A → A → A := fun a b => (monoidSymMonData A).braidMor a b
  let l : A → A := fun a => (monoidSymMonData A).leftUnitMor a
  let r : A → A := fun a => (monoidSymMonData A).rightUnitMor a
  have ha : ∀ a b c : A, α a b c = a * b * c := fun a b c =>
    ((monoidSymMonData A).assocMor_ends a b c).1
  have hb : ∀ a b : A, β a b = a * b := fun a b =>
    ((monoidSymMonData A).braidMor_ends a b).1
  have hl : ∀ a : A, l a = a := fun a =>
    (monoidSymMonData A).leftUnitor.forward.component_target a
  have hr : ∀ a : A, r a = a := fun a =>
    (monoidSymMonData A).rightUnitor.forward.component_target a
  refine ⟨fun a b c d => ?_, fun a b => ?_, fun a b c => ?_, fun a b => ?_⟩
  · change A at a b c d
    refine ⟨(a * b * c * d : A), (a * b * c * d : A), ?_, ?_, ?_⟩
    · exact discrete_triangle (show α a b c * d = _ by rw [ha])
        (show α a (b * c) d = _ by rw [ha, ← mul_assoc])
    · exact discrete_triangle rfl (show a * α b c d = _ by rw [ha, ← mul_assoc, ← mul_assoc])
    · exact discrete_triangle (show α (a * b) c d = _ by rw [ha])
        (show α a b (c * d) = _ by rw [ha, ← mul_assoc])
  · change A at a b
    exact discrete_triangle (show α a 1 b = r a * b by rw [ha, hr, mul_one])
      (show a * l b = r a * b by rw [hl, hr])
  · change A at a b c
    refine ⟨(a * b * c : A), (a * b * c : A), (a * b * c : A), ?_, ?_, ?_, ?_⟩
    · exact discrete_triangle (show α a b c = _ by rw [ha])
        (show β a (b * c) = _ by rw [hb, ← mul_assoc])
    · exact discrete_triangle rfl
        (show α b c a = _ by rw [ha, mul_assoc, mul_comm c a, ← mul_assoc, mul_comm b a])
    · exact discrete_triangle (show β a b * c = _ by rw [hb])
        (show α b a c = _ by rw [ha, mul_comm b a])
    · exact discrete_triangle rfl
        (show b * β a c = _ by rw [hb, ← mul_assoc, mul_comm b a])
  · change A at a b
    exact discrete_triangle (show β a b = a * b by rw [hb])
      (show β b a = a * b by rw [hb, mul_comm])

/-- A commutative monoid, as a symmetric monoidal structure on the discrete quasi-category on its
elements. -/
def monoidSymMonCat (A : Type u) [CommMonoid A] : SymMonCat.{u} :=
  { monoidSymMonData A with coherence := monoidSymMonCat_coherence A }

/-- The unit of a commutative monoid, as a commutative algebra. -/
def unitAlg (A : Type u) [CommMonoid A] : EInfAlg (monoidSymMonCat A) where
  algebra :=
    { carrier := (1 : A)
      mult := (1 : A)
      unitMor := (1 : A)
      level := by decide
      mult_source := (mul_one (1 : A)).symm
      mult_target := rfl
      unit_source := rfl
      unit_target := rfl
      assoc := ⟨(1 : A), (1 : A), discrete_triangle (mul_one (1 : A)) rfl,
        discrete_triangle (mul_one (1 : A)) rfl,
        discrete_triangle (((monoidSymMonData A).assocMor_ends (1 : A) (1 : A) (1 : A)).1.trans
          (show (1 * 1 * 1 : A) = 1 by rw [mul_one, mul_one])) rfl⟩
      unit_left := discrete_triangle
        ((mul_one (1 : A)).trans
          ((monoidSymMonCat A).leftUnitor.forward.component_target (1 : A)).symm)
        ((monoidSymMonCat A).leftUnitor.forward.component_target (1 : A)).symm
      unit_right := discrete_triangle
        ((mul_one (1 : A)).trans
          ((monoidSymMonCat A).rightUnitor.forward.component_target (1 : A)).symm)
        ((monoidSymMonCat A).rightUnitor.forward.component_target (1 : A)).symm
      comm := fun _ => discrete_triangle
        (((monoidSymMonData A).braidMor_ends (1 : A) (1 : A)).1.trans (mul_one (1 : A))) rfl }

/-- In a commutative monoid, 1 is the only object with an algebra structure: a multiplication
`a ⊗ a → a` and a unit `1 → a` are equations. -/
theorem monoid_alg_carrier {A : Type u} [CommMonoid A] {n : Nat}
    (R : EnAlg n (monoidSymMonCat A)) : (R.carrier : A) = (1 : A) :=
  R.unit_target.symm.trans R.unit_source

/-- A tensor product on a discrete quasi-category is associative and commutative. -/
theorem discrete_tensor_laws (M : SymMonData.{u}) (h : M.under = (KanCx.discrete A).toQCat) :
    (∀ x y z, M.tensorObj (M.tensorObj x y) z = M.tensorObj x (M.tensorObj y z)) ∧
      ∀ x y, M.tensorObj x y = M.tensorObj y x := by
  have key : ∀ f : M.under.Mor, HEq (M.under.src f) (M.under.tgt f) := by
    rw [h]
    exact fun _ => HEq.rfl
  constructor
  · intro x y z
    have h1 := M.assocMor_ends x y z
    exact h1.1.symm.trans ((eq_of_heq (key _)).trans h1.2)
  · intro x y
    have h1 := M.braidMor_ends x y
    exact h1.1.symm.trans ((eq_of_heq (key _)).trans h1.2)

end Monoid

/-! ## The idempotent completion of a semigroup

The objects are the idempotents `e` of a semigroup `A`, and the morphisms `e → f` are the
elements `a` with `e * a = a = a * f`.  If `A` has a zero, then `0` is a zero object. -/

section Idempotents

theorem ordered_congr {A : Type u} {n : Nat} (h : (i j : Fin (n + 1)) → i ≤ j → A)
    {s s' t t' : Fin (n + 1)} (hs : s = s') (ht : t = t') (hst : s ≤ t) (hst' : s' ≤ t') :
    h s t hst = h s' t' hst' := by
  subst hs ht; rfl

/-- The nerve: an `n`-cell assigns to all `i ≤ j` an element `h i j`, with
`h i j * h j k = h i k`.  In particular every `h i i` is idempotent. -/
def SSet.idempotents (A : Type u) [Semigroup A] : SSet.{u} where
  cells := fun n => { h : (i j : Fin (n + 1)) → i ≤ j → A //
    ∀ i j k (hij : i ≤ j) (hjk : j ≤ k), h i j hij * h j k hjk = h i k (hij.trans hjk) }
  face := fun d h => ⟨fun _ _ hst => h.1 _ _ ((Fin.strictMono_succAbove d).monotone hst),
    fun _ _ _ _ _ => h.2 _ _ _ _ _⟩
  face_face := fun i j hij h => Subtype.ext (funext fun s => funext fun t => funext fun _ =>
    ordered_congr h.1 (succAbove_face_face i j hij s) (succAbove_face_face i j hij t) _ _)
  degen := fun d h => ⟨fun _ _ hst => h.1 _ _ (Fin.predAbove_right_monotone d hst),
    fun _ _ _ _ _ => h.2 _ _ _ _ _⟩
  face_degen_self := fun i h => Subtype.ext (funext fun s => funext fun t => funext fun _ =>
    ordered_congr h.1 (predAbove_face_self i s) (predAbove_face_self i t) _ _)
  face_degen_succ := fun i h => Subtype.ext (funext fun s => funext fun t => funext fun _ =>
    ordered_congr h.1 (predAbove_face_succ i s) (predAbove_face_succ i t) _ _)
  face_degen_lt := fun i j hij h => Subtype.ext (funext fun s => funext fun t => funext fun _ =>
    ordered_congr h.1 (predAbove_face_lt i j hij s) (predAbove_face_lt i j hij t) _ _)
  face_degen_gt := fun i j hij h => Subtype.ext (funext fun s => funext fun t => funext fun _ =>
    ordered_congr h.1 (predAbove_face_gt i j hij s) (predAbove_face_gt i j hij t) _ _)
  degen_degen := fun i j hij h => Subtype.ext (funext fun s => funext fun t => funext fun _ =>
    ordered_congr h.1 (predAbove_degen_degen i j hij s) (predAbove_degen_degen i j hij t) _ _)

variable {A : Type u} [Semigroup A]

theorem idempotents_compatible_edge {n : Nat} {S : Fin (n + 3) → Prop}
    {x : (j : Fin (n + 3)) → S j → (SSet.idempotents A).cells (n + 1)}
    (hx : Compatible (SSet.idempotents A).toFaceSet S x) {a b : Fin (n + 3)} (ha : S a)
    (hb : S b) {s r s' r' : Fin (n + 2)} (h : a.succAbove s = b.succAbove r)
    (h' : a.succAbove s' = b.succAbove r') (hs : s ≤ s') (hr : r ≤ r') :
    (x a ha).1 s s' hs = (x b hb).1 r r' hr := by
  have key : ∀ {a b : Fin (n + 3)} (ha : S a) (hb : S b) {s r s' r' : Fin (n + 2)}, a < b →
      b.succAbove s = a.succAbove r → b.succAbove s' = a.succAbove r' → ∀ hs hr,
      (x b hb).1 s s' hs = (x a ha).1 r r' hr := by
    intro a b ha hb s r s' r' hab h h' hs hr
    obtain ⟨i, j, hij, rfl, rfl⟩ := exists_face_pair hab
    obtain ⟨t, rfl, rfl⟩ := exists_common_vertex hij h
    obtain ⟨t', rfl, rfl⟩ := exists_common_vertex hij h'
    have ht : t ≤ t' := (Fin.strictMono_succAbove i).le_iff_le.mp hs
    exact congrFun (congrFun (congrFun (_root_.congrArg Subtype.val (hx i j hij ha hb)) t) t') ht
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact (key ha hb hab h.symm h'.symm _ _).symm
  · exact ordered_congr (x a ha).1 (Fin.succAbove_right_injective h)
      (Fin.succAbove_right_injective h') _ _
  · exact key hb ha hab h h' _ _

/-- If every edge lies on one of the faces of a compatible family, the faces determine
elements `H u v` that satisfy the law for every triangle that lies on one of the faces. -/
theorem idempotents_values {n : Nat} {S : Fin (n + 3) → Prop}
    (hS : ∀ u v : Fin (n + 3), ∃ j, S j ∧ j ≠ u ∧ j ≠ v)
    (x : (j : Fin (n + 3)) → S j → (SSet.idempotents A).cells (n + 1))
    (hx : Compatible (SSet.idempotents A).toFaceSet S x) :
    ∃ H : (u v : Fin (n + 3)) → u ≤ v → A,
      (∀ j hj s t (hst : s ≤ t), H (j.succAbove s) (j.succAbove t)
        ((Fin.strictMono_succAbove j).monotone hst) = (x j hj).1 s t hst) ∧
      ∀ j, S j → ∀ u v w (huv : u ≤ v) (hvw : v ≤ w), j ≠ u → j ≠ v → j ≠ w →
        H u v huv * H v w hvw = H u w (huv.trans hvw) := by
  have h2 : ∀ u v : Fin (n + 3), ∀ _ : u ≤ v, ∃ p : A, ∀ j (hj : S j) s t (hst : s ≤ t),
      j.succAbove s = u → j.succAbove t = v → (x j hj).1 s t hst = p := by
    intro u v huv
    obtain ⟨j, hj, hu, hv⟩ := hS u v
    obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hu.symm
    obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hv.symm
    exact ⟨(x j hj).1 s t ((Fin.strictMono_succAbove j).le_iff_le.mp huv),
      fun j' hj' s' t' _ h h' => idempotents_compatible_edge hx hj' hj h h' _ _⟩
  choose H hH using h2
  refine ⟨H, fun j hj s t hst => (hH _ _ _ j hj s t hst rfl rfl).symm, ?_⟩
  intro j hj u v w huv hvw hu hv hw
  obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hu.symm
  obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hv.symm
  obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hw.symm
  have hst := (Fin.strictMono_succAbove j).le_iff_le.mp huv
  have htr := (Fin.strictMono_succAbove j).le_iff_le.mp hvw
  rw [← hH _ _ _ j hj s t hst rfl rfl, ← hH _ _ _ j hj t r htr rfl rfl,
    ← hH _ _ _ j hj s r (hst.trans htr) rfl rfl]
  exact (x j hj).2 s t r hst htr

/-- Two composable morphisms and their product form a 2-cell. -/
theorem idempotents_compose (f g : (SSet.idempotents A).cells 1)
    (h : f.1 1 1 le_rfl = g.1 0 0 le_rfl) :
    ∃ σ : (SSet.idempotents A).cells 2,
      (SSet.idempotents A).face 2 σ = f ∧ (SSet.idempotents A).face 0 σ = g := by
  have f1 := f.2 0 0 0 le_rfl le_rfl
  have f2 := f.2 0 0 1 le_rfl (by decide)
  have f3 := f.2 0 1 1 (by decide) le_rfl
  have g1 := g.2 0 0 0 le_rfl le_rfl
  have g2 := g.2 0 0 1 le_rfl (by decide)
  have g3 := g.2 0 1 1 (by decide) le_rfl
  have g4 := g.2 1 1 1 le_rfl le_rfl
  let H : Fin 3 → Fin 3 → A := ![![f.1 0 0 le_rfl, f.1 0 1 (by decide),
      f.1 0 1 (by decide) * g.1 0 1 (by decide)],
    ![g.1 0 0 le_rfl, g.1 0 0 le_rfl, g.1 0 1 (by decide)],
    ![g.1 0 0 le_rfl, g.1 0 0 le_rfl, g.1 1 1 le_rfl]]
  refine ⟨⟨fun i j _ => H i j, ?_⟩, ?_, ?_⟩
  · intro i j k hij hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
      | exact absurd hij (by decide)
      | exact absurd hjk (by decide)
      | exact f1
      | exact f2
      | exact g1
      | exact g2
      | exact g3
      | exact g4
      | exact rfl
      | exact (_root_.congrArg _ h.symm).trans f3
      | exact (mul_assoc _ _ _).symm.trans (_root_.congrArg (· * _) f2)
      | exact (mul_assoc _ _ _).trans (_root_.congrArg _ g3)
  · refine Subtype.ext (funext fun i => funext fun j => funext fun hij => ?_)
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl | exact h.symm
  · refine Subtype.ext (funext fun i => funext fun j => funext fun hij => ?_)
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl

theorem exists_avoiding_three {n : Nat} (k u v : Fin (n + 4)) :
    ∃ j : Fin (n + 4), j ≠ k ∧ j ≠ u ∧ j ≠ v := by
  by_contra h
  have h : ∀ j : Fin (n + 4), j.val = k.val ∨ j.val = u.val ∨ j.val = v.val := by
    intro j
    by_contra hj
    exact h ⟨j, fun e => hj (Or.inl (_root_.congrArg _ e)),
      fun e => hj (Or.inr (Or.inl (_root_.congrArg _ e))),
      fun e => hj (Or.inr (Or.inr (_root_.congrArg _ e)))⟩
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩
  have h3 := h ⟨3, by omega⟩
  dsimp only at h0 h1 h2 h3
  omega

/-- The nerve of the idempotent completion fills inner horns. -/
theorem idempotents_hasInnerHornFillers : HasInnerHornFillers (SSet.idempotents A) := by
  intro n k hk x hx
  match n, k, hk, x, hx with
  | 0, k, hk, _, _ => exact absurd hk (InfCatThm.no_inner_horn_1 k)
  | 1, k, hk, x, hx =>
      obtain rfl : k = 1 := by
        have := hk.1; have := hk.2; exact Fin.ext (by change k.val = 1; omega)
      have h := hx 0 1 (by decide) (by decide) (by decide)
      obtain ⟨σ, h2, h0⟩ := idempotents_compose (x 2 (by decide)) (x 0 (by decide)) (by
        exact (congrFun (congrFun (congrFun (_root_.congrArg Subtype.val h) 0) 0) le_rfl))
      refine ⟨σ, fun j hj => ?_⟩
      fin_cases j
      · exact h0
      · exact absurd rfl hj
      · exact h2
  | n + 2, k, hk, x, hx =>
      obtain ⟨H, hH, law⟩ := idempotents_values (S := fun j => j ≠ k)
        (fun u v => exists_avoiding_three k u v) x hx
      refine ⟨⟨H, fun u v w huv hvw => ?_⟩, fun j hj =>
        Subtype.ext (funext fun s => funext fun t => funext fun hst => hH j hj s t hst)⟩
      by_cases hj : ∃ j, j ≠ k ∧ j ≠ u ∧ j ≠ v ∧ j ≠ w
      · obtain ⟨j, hj, hu, hv, hw⟩ := hj
        exact law j hj u v w huv hvw hu hv hw
      · -- `u`, `v`, `w` and `k` are the four vertices of a 3-simplex
        have huv' : u ≠ v := by
          rintro rfl
          obtain ⟨j, h1, h2, h3⟩ := exists_avoiding_three k u w
          exact hj ⟨j, h1, h2, h2, h3⟩
        have hvw' : v ≠ w := by
          rintro rfl
          obtain ⟨j, h1, h2, h3⟩ := exists_avoiding_three k u v
          exact hj ⟨j, h1, h2, h3, h3⟩
        have huk' : u ≠ k := by
          rintro rfl
          obtain ⟨j, h1, h2, h3⟩ := exists_avoiding_three u v w
          exact hj ⟨j, h1, h1, h2, h3⟩
        have hvk' : v ≠ k := by
          rintro rfl
          obtain ⟨j, h1, h2, h3⟩ := exists_avoiding_three v u w
          exact hj ⟨j, h1, h2, h1, h3⟩
        have hwk' : w ≠ k := by
          rintro rfl
          obtain ⟨j, h1, h2, h3⟩ := exists_avoiding_three w u v
          exact hj ⟨j, h1, h2, h3, h1⟩
        have huv1 : u.val < v.val := lt_of_le_of_ne huv fun e => huv' (Fin.ext e)
        have hvw1 : v.val < w.val := lt_of_le_of_ne hvw fun e => hvw' (Fin.ext e)
        have all : ∀ j : Fin (n + 4), j.val = k.val ∨ j.val = u.val ∨ j.val = v.val ∨
            j.val = w.val := by
          intro j
          by_contra h
          exact hj ⟨j, fun e => h (Or.inl (_root_.congrArg _ e)),
            fun e => h (Or.inr (Or.inl (_root_.congrArg _ e))),
            fun e => h (Or.inr (Or.inr (Or.inl (_root_.congrArg _ e)))),
            fun e => h (Or.inr (Or.inr (Or.inr (_root_.congrArg _ e))))⟩
        have hk0 : 0 < k.val := hk.1
        have hk1 : k.val < n + 3 := hk.2
        have huk : u ≤ k := by
          have h0 := all ⟨0, by omega⟩
          dsimp only at h0
          change u.val ≤ k.val
          omega
        have hkw : k ≤ w := by
          have h0 := all ⟨n + 3, by omega⟩
          dsimp only at h0
          have := w.isLt
          change k.val ≤ w.val
          omega
        have huw' : u ≠ w := fun e => by rw [e] at huv1; omega
        have e3 := law v hvk' u k w huk hkw huv'.symm hvk' hvw'
        rcases le_total k v with hkv | hvk
        · have e1 := law w hwk' u k v huk hkv huw'.symm hwk' hvw'.symm
          have e2 := law u huk' k v w hkv hvw huk' huv' huw'
          rw [← e1, mul_assoc, e2, e3]
        · have e1 := law u huk' v k w hvk hkw huv' huk' huw'
          have e2 := law w hwk' u v k huv hvk huw'.symm hvw'.symm hwk'
          rw [← e1, ← mul_assoc, e2, e3]

/-- The idempotent completion of a semigroup, as a quasi-category. -/
def idempotentsQCat (A : Type u) [Semigroup A] : QCat.{u} :=
  ⟨SSet.idempotents A, idempotents_hasInnerHornFillers⟩

theorem idempotents_firstVertex : (n : Nat) → (σ : (SSet.idempotents A).cells n) →
    ((SSet.idempotents A).toFaceSet.firstVertex n σ).1 0 0 le_rfl = σ.1 0 0 le_rfl
  | 0, _ => rfl
  | n + 1, σ => (idempotents_firstVertex n _).trans
      (ordered_congr σ.1 (Fin.succAbove_ne_zero_zero (Fin.last_pos).ne')
        (Fin.succAbove_ne_zero_zero (Fin.last_pos).ne') _ _)

theorem idempotents_lastVertex : (n : Nat) → (σ : (SSet.idempotents A).cells n) →
    ((SSet.idempotents A).toFaceSet.lastVertex n σ).1 0 0 le_rfl =
      σ.1 (Fin.last n) (Fin.last n) le_rfl
  | 0, _ => rfl
  | n + 1, σ => (idempotents_lastVertex n _).trans
      (ordered_congr σ.1 (by rw [Fin.zero_succAbove, Fin.succ_last])
        (by rw [Fin.zero_succAbove, Fin.succ_last]) _ _)

theorem exists_avoiding_two {n : Nat} (u v : Fin (n + 3)) :
    ∃ j : Fin (n + 3), True ∧ j ≠ u ∧ j ≠ v := by
  by_contra h
  have h : ∀ j : Fin (n + 3), j.val = u.val ∨ j.val = v.val := by
    intro j
    by_contra hj
    exact h ⟨j, trivial, fun e => hj (Or.inl (_root_.congrArg _ e)),
      fun e => hj (Or.inr (_root_.congrArg _ e))⟩
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩
  dsimp only at h0 h1 h2
  omega

end Idempotents

/-! ## A tensor product without the pentagon

For a commutative monoid `A` the cells of `SSet.idempotents A` can be multiplied, and this is a
tensor product.  An element `z` with `z * z = 1` gives a natural equivalence from the triple
tensor product to itself, with `z` in every component.  With it as associator the pentagon says
that `z * z * z = z * z`, so it fails unless `z = 1`.  If `A` is a group, the quasi-category has
one object (`idempotents_group_object`), whose automorphisms are the elements of `A`. -/

section Twist

variable {A : Type u} [CommMonoid A]

/-- The product of two cells. -/
def idempotentsMul {n : Nat} (h k : (SSet.idempotents A).cells n) : (SSet.idempotents A).cells n :=
  ⟨fun i j hij => h.1 i j hij * k.1 i j hij, fun i j l hij hjl => by
    rw [mul_mul_mul_comm, h.2 i j l hij hjl, k.2 i j l hij hjl]⟩

/-- The product as a functor. -/
def idempotentsTensor (A : Type u) [CommMonoid A] :
    SMap ((SSet.idempotents A).prod (SSet.idempotents A)) (SSet.idempotents A) :=
  ⟨fun σ => idempotentsMul σ.1 σ.2, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The object `1`. -/
def idempotentsOne (A : Type u) [CommMonoid A] : (SSet.idempotents A).cells 0 :=
  ⟨fun _ _ _ => 1, fun _ _ _ _ _ => one_mul 1⟩

theorem idempotentsOne_constCell : (n : Nat) → (i j : Fin (n + 1)) → (hij : i ≤ j) →
    ((SSet.idempotents A).constCell (idempotentsOne A) n).1 i j hij = 1
  | 0, _, _, _ => rfl
  | n + 1, _, _, _ => idempotentsOne_constCell n _ _ _

variable {X : SSet.{v}}

/-- Multiply a map into `SSet.idempotents A`, as a constant family over `Δⁿ`, by an `n`-cell. -/
def twistCell (F : SMap X (SSet.idempotents A)) {n : Nat} (c : (SSet.idempotents A).cells n) :
    (X.homCx (SSet.idempotents A)).cells n where
  mapCells := fun σ => ⟨fun i j hij =>
      (F.mapCells σ.1).1 i j hij * c.1 (σ.2.1 i) (σ.2.1 j) (σ.2.2 hij), fun i j l hij hjl => by
    rw [mul_mul_mul_comm, (F.mapCells σ.1).2 i j l hij hjl, c.2]⟩
  comm_face := fun i σ => Subtype.ext (funext fun s => funext fun t => funext fun hst => by
    change (F.mapCells (X.face i σ.1)).1 s t hst * _ = _
    rw [F.comm_face]
    rfl)
  comm_degen := fun i σ => Subtype.ext (funext fun s => funext fun t => funext fun hst => by
    change (F.mapCells (X.degen i σ.1)).1 s t hst * _ = _
    rw [F.comm_degen]
    rfl)

/-- The edge `z` from `1` to `1`. -/
def loopEdge (z : A) : (SSet.idempotents A).cells 1 :=
  ⟨fun i j _ => if i = j then 1 else z, fun i j k hij hjk => by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
      | exact absurd hij (by decide)
      | exact absurd hjk (by decide)
      | exact one_mul _
      | exact mul_one _⟩

theorem twistCell_one (F : SMap X (SSet.idempotents A)) (c : (SSet.idempotents A).cells 0)
    (hc : c.1 0 0 le_rfl = 1) : twistCell F c = F.toVertex :=
  SMap.ext fun _ σ => Subtype.ext (funext fun s => funext fun t => funext fun hst => by
    have h : c.1 (σ.2.1 s) (σ.2.1 t) (σ.2.2 hst) = 1 := by
      refine (ordered_congr c.1 ?_ ?_ _ _).trans hc <;> exact Subsingleton.elim (α := Fin 1) _ _
    exact (_root_.congrArg (_ * ·) h).trans (mul_one _))

/-- The transformation from `F` to itself with the component `z` at every vertex. -/
def twistTrans (F : SMap X (SSet.idempotents A)) (z : A) : SMap.NatTrans F F where
  cell := twistCell F (loopEdge z)
  source := twistCell_one F ((SSet.idempotents A).face 1 (loopEdge z)) rfl
  target := twistCell_one F ((SSet.idempotents A).face 0 (loopEdge z)) rfl

theorem twistTrans_isComposite (F : SMap X (SSet.idempotents A)) {z : A} (hz : z * z = 1) :
    (X.homCx (SSet.idempotents A)).IsComposite (twistTrans F z).cell (twistTrans F z).cell
      ((X.homCx (SSet.idempotents A)).idEdge F.toVertex) := by
  obtain ⟨σ, h2, h0⟩ := idempotents_compose (loopEdge z) (loopEdge z) rfl
  have h1 : (SSet.idempotents A).face 1 σ = loopEdge 1 := by
    have e := σ.2 0 1 2 (by decide) (by decide)
    have a2 : σ.1 0 1 (by decide) = z :=
      congrFun (congrFun (congrFun (_root_.congrArg Subtype.val h2) 0) 1) (by decide)
    have a0 : σ.1 1 2 (by decide) = z :=
      congrFun (congrFun (congrFun (_root_.congrArg Subtype.val h0) 0) 1) (by decide)
    have b0 : σ.1 0 0 (by decide) = 1 :=
      congrFun (congrFun (congrFun (_root_.congrArg Subtype.val h2) 0) 0) (by decide)
    have b2 : σ.1 2 2 (by decide) = 1 :=
      congrFun (congrFun (congrFun (_root_.congrArg Subtype.val h0) 1) 1) (by decide)
    rw [a2, a0, hz] at e
    refine Subtype.ext (funext fun i => funext fun j => funext fun hij => ?_)
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | exact b0
      | exact b2
      | exact e.symm
  refine ⟨twistCell F σ, _root_.congrArg (twistCell F) h2, _root_.congrArg (twistCell F) h0,
    (_root_.congrArg (twistCell F) h1).trans ?_⟩
  refine SMap.ext fun _ σ => Subtype.ext (funext fun s => funext fun t => funext fun hst => ?_)
  change (F.mapCells σ.1).1 s t hst * (if _ then (1 : A) else 1) = (F.mapCells σ.1).1 s t hst
  rw [ite_self, mul_one]

/-- It is a natural equivalence if `z * z = 1`. -/
def twistEquiv {F G : SMap X (SSet.idempotents A)} (h : F = G) (z : A) (hz : z * z = 1) :
    SMap.NatEquiv F G := h ▸
  { forward := twistTrans F z
    backward := twistTrans F z
    forward_backward := twistTrans_isComposite F hz
    backward_forward := twistTrans_isComposite F hz }

theorem twistEquiv_component {F G : SMap X (SSet.idempotents A)} (h : F = G) (z : A)
    (hz : z * z = 1) (x : X.cells 0) :
    ((twistEquiv h z hz).forward.component x).1 0 1 (by decide) =
      (F.mapCells x).1 0 0 le_rfl * z := by
  subst h
  change (F.mapCells (X.degen 0 x)).1 0 1 (by decide) * z = _
  rw [F.comm_degen]
  rfl

/-- The product of cells with the associator `z`. -/
def twistedSymMonData (A : Type u) [CommMonoid A] (z : A) (hz : z * z = 1) : SymMonData.{u} where
  under := idempotentsQCat A
  tensor := idempotentsTensor A
  unit := idempotentsOne A
  associator := twistEquiv (SMap.ext fun _ _ => Subtype.ext (funext fun _ => funext fun _ =>
    funext fun _ => mul_assoc _ _ _)) z hz
  leftUnitor := SMap.NatEquiv.ofEq (SMap.ext fun n _ => Subtype.ext (funext fun s =>
    funext fun t => funext fun hst =>
      (_root_.congrArg (· * _) (idempotentsOne_constCell n s t hst)).trans (one_mul _)))
  rightUnitor := SMap.NatEquiv.ofEq (SMap.ext fun n _ => Subtype.ext (funext fun s =>
    funext fun t => funext fun hst =>
      (_root_.congrArg (_ * ·) (idempotentsOne_constCell n s t hst)).trans (mul_one _)))
  braiding := SMap.NatEquiv.ofEq (SMap.ext fun _ _ => Subtype.ext (funext fun _ =>
    funext fun _ => funext fun _ => mul_comm _ _))

/-- A triangle multiplies the values of its sides. -/
theorem idempotents_isComposite_mul {f g h : (SSet.idempotents A).cells 1}
    (H : (SSet.idempotents A).IsComposite f g h) :
    f.1 0 1 (by decide) * g.1 0 1 (by decide) = h.1 0 1 (by decide) := by
  obtain ⟨σ, rfl, rfl, rfl⟩ := H
  exact σ.2 0 1 2 (by decide) (by decide)

/-- The pentagon fails for the associator `z`, unless `z = 1`. -/
theorem twisted_not_coherent (z : A) (hz : z * z = 1) (h1 : z ≠ 1) :
    ¬ MonCoherence (twistedSymMonData A z hz) := by
  intro H
  let e := idempotentsOne A
  obtain ⟨p, q, hp, hq, hq'⟩ := H.pentagon e e e e
  have hα : ∀ a b c : (SSet.idempotents A).cells 0, a.1 0 0 le_rfl = 1 → b.1 0 0 le_rfl = 1 →
      c.1 0 0 le_rfl = 1 →
      ((twistedSymMonData A z hz).assocMor a b c).1 0 1 (by decide) = z := fun a b c ha hb hc =>
    (twistEquiv_component _ z hz _).trans (by
      change a.1 0 0 le_rfl * b.1 0 0 le_rfl * c.1 0 0 le_rfl * z = z
      rw [ha, hb, hc, one_mul, one_mul, one_mul])
  have he : (1 : A) * 1 = 1 := one_mul 1
  have p1 := idempotents_isComposite_mul hp
  have q1 := idempotents_isComposite_mul hq
  have q2 := idempotents_isComposite_mul hq'
  have a1 := hα e e e rfl rfl rfl
  have a2 := hα e ((twistedSymMonData A z hz).tensorObj e e) e rfl he rfl
  have a3 := hα ((twistedSymMonData A z hz).tensorObj e e) e e he rfl rfl
  have a4 := hα e e ((twistedSymMonData A z hz).tensorObj e e) rfl rfl he
  have t1 : ((twistedSymMonData A z hz).tensorMor ((twistedSymMonData A z hz).assocMor e e e)
      ((twistedSymMonData A z hz).under.idMor e)).1 0 1 (by decide) = z :=
    (_root_.congrArg (· * (1 : A)) a1).trans (mul_one z)
  have t2 : ((twistedSymMonData A z hz).tensorMor ((twistedSymMonData A z hz).under.idMor e)
      ((twistedSymMonData A z hz).assocMor e e e)).1 0 1 (by decide) = z :=
    (_root_.congrArg ((1 : A) * ·) a1).trans (one_mul z)
  have e1 : z * z = p.1 0 1 (by decide) :=
    (congr (_root_.congrArg _ t1.symm) a2.symm).trans p1
  have e2 : p.1 0 1 (by decide) * z = q.1 0 1 (by decide) :=
    (_root_.congrArg (_ * ·) t2.symm).trans q1
  have e3 : z * z = q.1 0 1 (by decide) :=
    (congr (_root_.congrArg _ a3.symm) a4.symm).trans q2
  rw [← e1, ← e3, hz, one_mul] at e2
  exact h1 e2

/-- So these data underlie no `SymMonCat`. -/
theorem twisted_not_symMonCat (z : A) (hz : z * z = 1) (h1 : z ≠ 1) (M : SymMonCat.{u}) :
    M.toSymMonData ≠ twistedSymMonData A z hz :=
  fun h => twisted_not_coherent z hz h1 (h ▸ M.coherence)

/-- In a group `1` is the only idempotent, so there is one object. -/
theorem idempotents_group_object {G : Type u} [CommGroup G] (a : (SSet.idempotents G).cells 0) :
    a = idempotentsOne G := by
  refine Subtype.ext (funext fun s => funext fun t => funext fun _ => ?_)
  obtain rfl : s = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact mul_left_cancel ((a.2 0 0 0 le_rfl le_rfl).trans (mul_one _).symm)

/-- The group `{1, -1}` of units of `ℤ` with the associator `-1`: one object with two
automorphisms, and no pentagon. -/
theorem signs_not_coherent :
    ¬ MonCoherence (twistedSymMonData ℤˣ ⟨-1, -1, rfl, rfl⟩ rfl) :=
  twisted_not_coherent _ _ (by decide)

end Twist

section IdempotentsZero

variable {A : Type u} [SemigroupWithZero A]

/-- The edge of zeros between two objects. -/
def zeroEdge (a b : (SSet.idempotents A).cells 0) : (SSet.idempotents A).cells 1 :=
  ⟨fun i j _ => if j = 0 then a.1 0 0 le_rfl else if i = 0 then 0 else b.1 0 0 le_rfl, by
    have ha := a.2 0 0 0 le_rfl le_rfl
    have hb := b.2 0 0 0 le_rfl le_rfl
    intro i j k hij hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
      | exact absurd hij (by decide)
      | exact absurd hjk (by decide)
      | exact ha
      | exact hb
      | exact mul_zero _
      | exact zero_mul _⟩

theorem vertex_ext {a b : (SSet.idempotents A).cells 0}
    (h : a.1 0 0 le_rfl = b.1 0 0 le_rfl) : a = b := by
  refine Subtype.ext (funext fun s => funext fun t => funext fun _ => ?_)
  obtain rfl : s = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact h

theorem zeroEdge_source (a b : (SSet.idempotents A).cells 0) :
    (SSet.idempotents A).face 1 (zeroEdge a b) = a := vertex_ext rfl

theorem zeroEdge_target (a b : (SSet.idempotents A).cells 0) :
    (SSet.idempotents A).face 0 (zeroEdge a b) = b := vertex_ext rfl

/-- The identity of an object. -/
theorem idempotents_degen (a : (SSet.idempotents A).cells 0) :
    ((SSet.idempotents A).degen 0 a).1 0 1 (Fin.zero_le _) = a.1 0 0 le_rfl := rfl

/-- An idempotent is a terminal object of the completion exactly when it is `0`. -/
theorem idempotents_isTerminal_iff (v : (SSet.idempotents A).cells 0) :
    (SSet.idempotents A).IsTerminal v ↔ v.1 0 0 le_rfl = 0 := by
  constructor
  · intro h
    -- a triangle with sides `v`, `v` and `0`
    let I := (SSet.idempotents A).degen 0 v
    obtain ⟨σ, hσ⟩ := h 1 (fun j : Fin 3 => if j = 1 then zeroEdge v v else I) (by
      intro i j hij
      have h1 : (SSet.idempotents A).face 1 I = v := vertex_ext rfl
      have h0 : (SSet.idempotents A).face 0 I = v := vertex_ext rfl
      have h1' := zeroEdge_source v v
      have h0' := zeroEdge_target v v
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hij (by decide)
        | exact h0'.trans h0.symm
        | exact h0.trans h1.symm
        | exact h1.trans h1'.symm) (vertex_ext rfl)
    have e := σ.2 0 1 2 (by decide) (by decide)
    have a0 : σ.1 1 2 (by decide) = v.1 0 0 le_rfl :=
      congrFun (congrFun (congrFun (_root_.congrArg Subtype.val (hσ 0)) 0) 1) (by decide)
    have a1 : σ.1 0 2 (by decide) = 0 :=
      congrFun (congrFun (congrFun (_root_.congrArg Subtype.val (hσ 1)) 0) 1) (by decide)
    have a2 : σ.1 0 1 (by decide) = v.1 0 0 le_rfl :=
      congrFun (congrFun (congrFun (_root_.congrArg Subtype.val (hσ 2)) 0) 1) (by decide)
    rw [a0, a1, a2] at e
    exact (v.2 0 0 0 le_rfl le_rfl).symm.trans e
  · intro hv n x hx hl
    match n, x, hx, hl with
    | 0, x, _, hl =>
        have hl : x 0 = v := hl
        exact ⟨zeroEdge (x 1) (x 0), Fin.forall_fin_two.mpr
          ⟨zeroEdge_target _ _, zeroEdge_source _ _⟩⟩
    | n + 1, x, hx, hl =>
        obtain ⟨H, hH, law⟩ := idempotents_values (S := fun _ => True)
          exists_avoiding_two (fun j _ => x j) (fun i j hij _ _ => hx i j hij)
        have h0 : H (Fin.last _) (Fin.last _) le_rfl = 0 := by
          have h1 := idempotents_lastVertex _ (x 0)
          rw [hl, hv, ← hH 0 trivial] at h1
          exact (ordered_congr H (by rw [Fin.zero_succAbove, Fin.succ_last])
            (by rw [Fin.zero_succAbove, Fin.succ_last]) _ _).trans h1.symm
        have hz : ∀ u, H u (Fin.last _) (Fin.le_last _) = 0 := by
          intro u
          obtain ⟨j, -, h1, h2⟩ := exists_avoiding_two u (Fin.last _)
          rw [← law j trivial u _ _ (Fin.le_last _) le_rfl h1 h2 h2, h0, mul_zero]
        refine ⟨⟨H, fun u v w huv hvw => ?_⟩, fun j => Subtype.ext
          (funext fun s => funext fun t => funext fun hst => hH j trivial s t hst)⟩
        by_cases hw : w = Fin.last _
        · subst hw; rw [hz, hz, mul_zero]
        · exact law (Fin.last _) trivial u v w huv hvw
            (((huv.trans hvw).trans_lt (Fin.lt_last_iff_ne_last.mpr hw)).ne')
            ((hvw.trans_lt (Fin.lt_last_iff_ne_last.mpr hw)).ne') (Ne.symm hw)

/-- The object `0` is initial. -/
theorem idempotents_isInitial (v : (SSet.idempotents A).cells 0) (hv : v.1 0 0 le_rfl = 0) :
    (SSet.idempotents A).IsInitial v := by
  rw [FaceSet.isInitial_iff]
  intro n x hx hl
  match n, x, hx, hl with
  | 0, x, _, _ =>
      exact ⟨zeroEdge (x 1) (x 0), Fin.forall_fin_two.mpr
        ⟨zeroEdge_target _ _, zeroEdge_source _ _⟩⟩
  | n + 1, x, hx, hl =>
      obtain ⟨H, hH, law⟩ := idempotents_values (S := fun _ => True)
        exists_avoiding_two (fun j _ => x j) (fun i j hij _ _ => hx i j hij)
      have h0 : H 0 0 le_rfl = 0 := by
        have h1 := idempotents_firstVertex _ (x (Fin.last _))
        rw [hl, hv, ← hH (Fin.last _) trivial] at h1
        exact (ordered_congr H (Fin.succAbove_ne_zero_zero (Fin.last_pos).ne').symm
          (Fin.succAbove_ne_zero_zero (Fin.last_pos).ne').symm _ _).trans h1.symm
      have hz : ∀ u, H 0 u (Fin.zero_le _) = 0 := by
        intro u
        obtain ⟨j, -, h1, h2⟩ := exists_avoiding_two u 0
        rw [← law j trivial 0 0 u le_rfl (Fin.zero_le _) h2 h2 h1, h0, zero_mul]
      refine ⟨⟨H, fun u v w huv hvw => ?_⟩, fun j => Subtype.ext
        (funext fun s => funext fun t => funext fun hst => hH j trivial s t hst)⟩
      by_cases hu : u = 0
      · subst hu; rw [hz, hz, zero_mul]
      · have hu : 0 < u := Fin.pos_iff_ne_zero.mpr hu
        exact law 0 trivial u v w huv hvw hu.ne (hu.trans_le huv).ne
          (hu.trans_le (huv.trans hvw)).ne

end IdempotentsZero

end ComputationalPaths.InfinityCategoryPaths
