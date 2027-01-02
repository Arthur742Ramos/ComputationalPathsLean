/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.CompPath.SurfaceGroups
import ComputationalPaths.Path.Homotopy.TwoComplex.Aspherical
import Mathlib.Data.List.FinRange

/-!
# Which surfaces are aspherical

`surface S` is the usual presentation of a compact surface: one vertex, a loop for each
handle, crosscap and boundary circle, and one cell.  The cell goes along

* `a b a⁻¹ b⁻¹` for each handle, or `a a` for each crosscap, and then
* once along each boundary circle.

`surface_aspherical_iff`: the complex is aspherical exactly when the surface is neither the
sphere nor the projective plane.  The criterion of `Aspherical.lean` gives one direction.  A
boundary circle is an edge that the cell meets once.  Without boundary the first loop of the
first handle or crosscap is met twice, and the loop between the two places has infinite order.
For the sphere and the projective plane there is a count of cells without boundary.

* `spherePiTwo`, `projectivePlanePiTwo`: the second homotopy group of these two complexes is `ℤ`.

These are statements about the presentations.  That the presentations describe the surfaces is
the classification theorem, which is not proved here.  The general theorem on one relator, due to
Lyndon, is not proved here either.
-/

namespace ComputationalPaths

open TypedPath Path.CompPath

namespace TwoComplex

/-! ## One vertex and one cell -/

/-- One vertex and a loop for each element of `E`. -/
abbrev rose (E : Type) : Graph.{0} := ⟨Unit, fun _ _ => E⟩

/-- Loops of the graph with one vertex. -/
abbrev RoseLoop (E : Type) : Type := BasePath (rose E) () ()

/-- One vertex, a loop for each element of `E`, and one cell between `p` and `refl`. -/
abbrev oneCell {E : Type} (p : RoseLoop E) : TwoComplex.{0} where
  graph := rose E
  Cell _ _ := Unit
  left _ := p
  right _ := .refl (G := rose E) ()

section OneCell

variable {E : Type} {p : RoseLoop E}

/-- The loop of `x`. -/
abbrev loop (x : E) : RoseLoop E := .edge (G := rose E) (v := ()) (w := ()) x

/-- The composite of a list of loops. -/
def comps : List (RoseLoop E) → RoseLoop E
  | [] => .refl (G := rose E) ()
  | q :: l => q.trans (comps l)

/-- The path does not run through the loop `x`. -/
def Avoids (x : E) : {v w : (rose E).Vertex} → BasePath (rose E) v w → Prop
  | _, _, .edge y => y ≠ x
  | _, _, .refl _ => True
  | _, _, .symm q => Avoids x q
  | _, _, .trans q r => Avoids x q ∧ Avoids x r

theorem avoids_comps {x : E} : ∀ {l : List (RoseLoop E)}, (∀ q ∈ l, Avoids x q) →
    Avoids x (comps l)
  | [], _ => trivial
  | q :: _, h => ⟨h q (.head _), avoids_comps fun r hr => h r (.tail _ hr)⟩

/-- The edges of a base path, in the complex `oneCell p`, at the loop `x`. -/
noncomputable abbrev at' (p : RoseLoop E) (x : E) (q : RoseLoop E) :
    (oneCell p).Arrow () () →₀ ℤ :=
  along (X := oneCell p) (a := ()) (b := ()) (I := (rose E).Edge) x (edges (X := oneCell p) q)

theorem at_avoids {x : E} {v w : (rose E).Vertex} (q : BasePath (rose E) v w) (h : Avoids x q) :
    along (X := oneCell p) (a := ()) (b := ()) (I := (rose E).Edge) x
      (edges (X := oneCell p) q) = 0 := by
  induction q with
  | edge y =>
      refine along_single_of_ne (fun f e => h ?_) 1
      cases e; rfl
  | refl => simp [edges]
  | symm q ih => rw [edges, map_neg, along_shift, ih h, Finsupp.mapDomain_zero, neg_zero]
  | trans q r ih ih' =>
      rw [edges, map_add, along_shift, ih h.1, ih' h.2, Finsupp.mapDomain_zero, add_zero]

theorem at_loop (x : E) : at' p x (loop x) = Finsupp.single (arr (.refl _)) 1 :=
  along_single_of (X := oneCell p) (a := ()) (b := ()) (I := (rose E).Edge) x _ 1

theorem at_trans (x : E) (q r : RoseLoop E) :
    at' p x (q.trans r) = at' p x q + (at' p x r).mapDomain (Relations.Class.trans (arr q)) := by
  rw [at', edges, map_add, along_shift]

theorem at_symm (x : E) (q : RoseLoop E) :
    at' p x q.symm = - (at' p x q).mapDomain (Relations.Class.trans (arr q.symm)) := by
  rw [at', edges, map_neg, along_shift]

theorem at_cell (x : E) :
    along (X := oneCell p) (a := ()) (b := ()) (I := (rose E).Edge) x
      (cellBoundary (X := oneCell p) (v := ()) (w := ()) ()) = at' p x p := by
  simp [cellBoundary, edges]

/-- The criterion for one cell. -/
theorem oneCell_aspherical (x : E)
    (h : (∃ (g : (oneCell p).Arrow () ()) (m : ℤ), m ≠ 0 ∧ at' p x p = Finsupp.single g m) ∨
      ∃ (g k : (oneCell p).Arrow () ()) (m n : ℤ), m ≠ 0 ∧ ¬ IsOfFinOrder (g.trans k.symm) ∧
        at' p x p = Finsupp.single g m + Finsupp.single k n) :
    (oneCell p).Aspherical :=
  aspherical_of_private fun _ _ _ => ⟨(), (), x, fun _ _ _ h => absurd rfl h, by
    rw [← at_cell] at h; exact h⟩

end OneCell

/-! ## Surfaces -/

/-- The loop `a b a⁻¹ b⁻¹`. -/
def commLoop {E : Type} (a b : E) : RoseLoop E :=
  ((loop a).trans (loop b)).trans ((loop a).symm.trans (loop b).symm)

/-- The loop around the cell of a surface, for handles. -/
def orientableWord (g b : ℕ) : RoseLoop ((Fin g × Bool) ⊕ Fin b) :=
  (comps ((List.finRange g).map fun i => commLoop (.inl (i, true)) (.inl (i, false)))).trans
    (comps ((List.finRange b).map fun i => loop (.inr i)))

/-- The loop around the cell of a surface, for crosscaps. -/
def nonorientableWord (k b : ℕ) : RoseLoop (Fin k ⊕ Fin b) :=
  (comps ((List.finRange k).map fun i => (loop (.inl i)).trans (loop (.inl i)))).trans
    (comps ((List.finRange b).map fun i => loop (.inr i)))

/-- The presentation of a compact surface with one vertex and one cell. -/
abbrev surface : SurfaceClass → TwoComplex.{0}
  | .orientable g b => oneCell (orientableWord g b)
  | .nonorientable k b => oneCell (nonorientableWord k b)

/-! ### Surfaces with boundary -/

/-- With a boundary circle the cell meets the loop of that circle once. -/
theorem aspherical_of_boundary {E : Type} {b : ℕ} (q : RoseLoop (E ⊕ Fin (b + 1)))
    (h : Avoids (.inr 0) q) :
    (oneCell (q.trans
      (comps ((List.finRange (b + 1)).map fun i => loop (.inr i))))).Aspherical := by
  refine oneCell_aspherical (.inr 0) (.inl ⟨arr (q.trans (.refl _)), 1, one_ne_zero, ?_⟩)
  have hl : Avoids (E := E ⊕ Fin (b + 1)) (.inr 0)
      (comps (((List.finRange b).map Fin.succ).map fun i => loop (.inr i))) := by
    refine avoids_comps fun r hr => ?_
    simp only [List.map_map, List.mem_map, Function.comp] at hr
    obtain ⟨i, -, rfl⟩ := hr
    simp [Avoids]
  rw [List.finRange_succ, List.map_cons, comps, at_trans, at_trans, at_loop,
    at', at_avoids _ h, at', at_avoids _ hl]
  simp only [Finsupp.mapDomain_zero, add_zero, zero_add, Finsupp.mapDomain_single]
  rfl

/-! ### Closed surfaces -/

theorem weigh_comps {E : Type} {A : Type*} [AddCommGroup A] (ω : E → A) (l : List (RoseLoop E)) :
    weigh (G := rose E) (fun x => ω x) (comps l) =
      (l.map (weigh (G := rose E) fun x => ω x)).sum := by
  induction l with
  | nil => rfl
  | cons q l ih => rw [comps, weigh, ih, List.map_cons, List.sum_cons]

theorem weigh_commLoop {E : Type} {A : Type*} [AddCommGroup A] (ω : E → A) (a b : E) :
    weigh (G := rose E) (fun x => ω x) (commLoop a b) = 0 := by
  simp only [commLoop, weigh]; abel

/-- A closed orientable surface with a handle is aspherical. -/
theorem orientable_aspherical (g : ℕ) :
    (oneCell (orientableWord (g + 1) 0)).Aspherical := by
  let a : (Fin (g + 1) × Bool) ⊕ Fin 0 := .inl (0, true)
  let b : (Fin (g + 1) × Bool) ⊕ Fin 0 := .inl (0, false)
  have hab : b ≠ a := by simp [a, b]
  refine oneCell_aspherical a (.inr ⟨arr (.refl _),
    arr (((loop a).trans (loop b)).trans (loop a).symm), 1, -1, one_ne_zero, ?_, ?_⟩)
  · -- The number of times that a loop goes along `b` is a weight.
    let ω : (Fin (g + 1) × Bool) ⊕ Fin 0 → ℤ := fun x => if x = b then 1 else 0
    refine not_isOfFinOrder_of_weigh (X := oneCell (orientableWord (g + 1) 0)) (fun x => ω x)
      (fun _ _ _ => ?_) (p := (BasePath.refl _).trans
        (((loop a).trans (loop b)).trans (loop a).symm).symm) ?_
    · change weigh (G := rose _) (fun x => ω x) (orientableWord (g + 1) 0) = 0
      rw [orientableWord, weigh, weigh_comps, weigh_comps, List.map_map]
      have : (weigh (G := rose _) fun x => ω x) ∘ (fun i : Fin (g + 1) =>
          commLoop (E := (Fin (g + 1) × Bool) ⊕ Fin 0) (.inl (i, true)) (.inl (i, false))) =
          fun _ => 0 := funext fun i => weigh_commLoop ω _ _
      simp [this]
    · simp [weigh, ω, hab.symm]
  · have hl : Avoids a (comps (((List.finRange g).map Fin.succ).map fun i =>
        commLoop (E := (Fin (g + 1) × Bool) ⊕ Fin 0) (.inl (i, true)) (.inl (i, false)))) := by
      refine avoids_comps fun r hr => ?_
      simp only [List.map_map, List.mem_map, Function.comp] at hr
      obtain ⟨i, -, rfl⟩ := hr
      simp [commLoop, Avoids, a]
    have hb : Avoids a (loop b) := hab
    have h₁ : at' (orientableWord (g + 1) 0) a (orientableWord (g + 1) 0) =
        at' (orientableWord (g + 1) 0) a (commLoop a b) := by
      have e : orientableWord (g + 1) 0 = ((commLoop a b).trans (comps (((List.finRange g).map
          Fin.succ).map fun i => commLoop (.inl (i, true)) (.inl (i, false))))).trans
          (comps []) := by
        rw [orientableWord, List.finRange_succ]; rfl
      refine (congrArg (at' (orientableWord (g + 1) 0) a) e).trans ?_
      rw [at_trans, at_trans, at', at', at', at_avoids _ hl, at_avoids (comps _) (by exact trivial)]
      simp only [Finsupp.mapDomain_zero, add_zero]
    rw [h₁, commLoop, at_trans, at_trans, at_trans, at_symm, at_loop, at', at_avoids _ hb, at',
      at_avoids (loop b).symm hb]
    simp only [Finsupp.mapDomain_zero, add_zero, Finsupp.mapDomain_single]
    rw [← Finsupp.single_neg, Finsupp.mapDomain_single]
    congr 2
    exact arr_law (by base_law)

/-- A closed surface with at least two crosscaps is aspherical. -/
theorem nonorientable_aspherical (k : ℕ) :
    (oneCell (nonorientableWord (k + 2) 0)).Aspherical := by
  let a : Fin (k + 2) ⊕ Fin 0 := .inl 0
  refine oneCell_aspherical a (.inr ⟨arr (.refl _), arr (loop a), 1, 1, one_ne_zero, ?_, ?_⟩)
  · -- The weight `1` for the first crosscap and `-1` for the second is balanced.
    let ω : Fin (k + 2) ⊕ Fin 0 → ℤ := fun x => if x = a then 1 else if x = .inl 1 then -1 else 0
    refine not_isOfFinOrder_of_weigh (X := oneCell (nonorientableWord (k + 2) 0)) (fun x => ω x)
      (fun _ _ _ => ?_) (p := (BasePath.refl _).trans (loop a).symm) ?_
    · change weigh (G := rose _) (fun x => ω x) (nonorientableWord (k + 2) 0) = 0
      rw [nonorientableWord, weigh, weigh_comps, weigh_comps, List.map_map]
      have e : ∀ i : Fin k, ω (.inl i.succ.succ) = 0 := fun i => by
        simp [ω, a, Fin.ext_iff]
      simp only [List.finRange_succ, List.map_cons, List.map_map, List.sum_cons]
      have : ((weigh (G := rose _) fun x => ω x) ∘ fun i : Fin (k + 2) =>
          (loop (.inl i)).trans (loop (.inl i))) ∘ Fin.succ ∘ Fin.succ =
          fun _ => 0 := funext fun i => by simp [weigh, e]
      rw [this]
      simp [weigh, ω, a]
    · simp [weigh, ω]
  · have hl : Avoids a (comps (((List.finRange (k + 1)).map Fin.succ).map fun i =>
        (loop (E := Fin (k + 2) ⊕ Fin 0) (.inl i)).trans (loop (.inl i)))) := by
      refine avoids_comps fun r hr => ?_
      simp only [List.map_map, List.mem_map, Function.comp] at hr
      obtain ⟨i, -, rfl⟩ := hr
      simp [Avoids, a]
    have h₁ : at' (nonorientableWord (k + 2) 0) a (nonorientableWord (k + 2) 0) =
        at' (nonorientableWord (k + 2) 0) a ((loop a).trans (loop a)) := by
      have e : nonorientableWord (k + 2) 0 = (((loop a).trans (loop a)).trans
          (comps (((List.finRange (k + 1)).map Fin.succ).map fun i =>
            (loop (.inl i)).trans (loop (.inl i))))).trans (comps []) := by
        rw [nonorientableWord, List.finRange_succ]; rfl
      refine (congrArg (at' (nonorientableWord (k + 2) 0) a) e).trans ?_
      rw [at_trans, at_trans, at', at', at', at_avoids _ hl, at_avoids (comps _) (by exact trivial)]
      simp only [Finsupp.mapDomain_zero, add_zero]
    rw [h₁, at_trans, at_loop, Finsupp.mapDomain_single]
    congr 2
    exact arr_law (.trans_refl _)

/-! ### The sphere and the projective plane -/

/-- How often an element of the second homotopy group uses the cell at the vertex itself. -/
noncomputable def atVertex {E : Type} (p : RoseLoop E) : PiTwo (oneCell p) () →+ ℤ :=
  (Finsupp.applyAddHom (.of (a := ()) (b := ()) () (arr (.refl _)))).comp
    ((boundary (X := oneCell p) (v := ())).ker.subtype.comp PiTwo.toKer)

theorem atVertex_apply {E : Type} (p : RoseLoop E) (d : PiTwo (oneCell p) ()) :
    atVertex p d = d.uses (.of (a := ()) (b := ()) () (arr (.refl _))) := rfl

/-- Without loops every base path is trivial. -/
theorem baseEq_refl {E : Type} [IsEmpty E] {v w : (rose E).Vertex} (q : BasePath (rose E) v w) :
    BaseEq (G := rose E) (v := ()) (w := ()) q (.refl _) := by
  induction q with
  | edge x => exact isEmptyElim x
  | refl => exact .rfl _
  | symm q ih => exact .tr (.symm_congr ih) (by base_law)
  | trans q r ih ih' => exact .tr (.trans_congr ih ih') (.refl_trans _)

/-- One vertex, no loops and one cell: the second homotopy group is `ℤ`. -/
noncomputable def noLoopsPiTwo {E : Type} [IsEmpty E] (p : RoseLoop E) :
    PiTwo (oneCell p) () ≃+ ℤ :=
  AddEquiv.ofBijective (atVertex p) <| by
    have one : ∀ f : (oneCell p).Arrow () (), f = arr (.refl _) := fun f => by
      induction f using Quotient.ind with | _ q => exact arr_law (baseEq_refl q)
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun d hd => PiTwo.uses_injective ?_
      refine Finsupp.ext fun s => ?_
      obtain ⟨_, _, _, f⟩ := s
      have hf := one f
      subst hf
      exact hd
    · intro n
      have hb : cellBoundary (X := oneCell p) (v := ()) (w := ()) () = 0 :=
        sub_eq_zero.2 (edges_law (X := oneCell p) (baseEq_refl p))
      obtain ⟨d, hd⟩ := PiTwo.exists_uses (X := oneCell p) (v := ())
        (c := Finsupp.single (.of (a := ()) (b := ()) () (arr (.refl _))) n) (by
          rw [boundary_single]
          exact (congrArg (fun c => n • shift _ c) hb).trans (by simp))
      exact ⟨d, by rw [atVertex_apply, hd, Finsupp.single_eq_same]⟩

/-- **The second homotopy group of the sphere is `ℤ`.** -/
noncomputable def spherePiTwo : PiTwo (surface (.orientable 0 0)) () ≃+ ℤ :=
  noLoopsPiTwo (orientableWord 0 0)

/-- The loop of the projective plane. -/
private abbrev cross : RoseLoop (Fin 1 ⊕ Fin 0) := loop (.inl 0)

private theorem cross_trans_cross :
    (arr (cross.trans cross) : (oneCell (nonorientableWord 1 0)).Arrow () ()) = arr (.refl _) := by
  have h : (arr (nonorientableWord 1 0) : (oneCell (nonorientableWord 1 0)).Arrow () ()) =
      arr (.refl _) :=
    Deriv.arr_eq (X := oneCell (nonorientableWord 1 0)) (v := ()) (w := ())
      (.cell (X := oneCell (nonorientableWord 1 0)) (v := ()) (w := ()) ())
  refine (arr_law ?_).trans h
  exact .tr (.sym (.trans_refl _)) (.sym (.trans_refl _))

/-- The projective plane has two arrows. -/
private theorem arr_cases {v w : (rose (Fin 1 ⊕ Fin 0)).Vertex}
    (q : BasePath (rose (Fin 1 ⊕ Fin 0)) v w) :
    (arr q : (oneCell (nonorientableWord 1 0)).Arrow () ()) = arr (.refl _) ∨
      (arr q : (oneCell (nonorientableWord 1 0)).Arrow () ()) = arr cross := by
  let A := (oneCell (nonorientableWord 1 0)).Arrow () ()
  let c : A := arr cross
  have hc : c * c = 1 := cross_trans_cross
  have key : ∀ {v w : (rose (Fin 1 ⊕ Fin 0)).Vertex} (q : BasePath (rose (Fin 1 ⊕ Fin 0)) v w),
      (arr q : A) = 1 ∨ (arr q : A) = c := fun q => by
    induction q with
    | edge x =>
        rcases x with x | x
        · rw [Subsingleton.elim x 0]; exact .inr rfl
        · exact x.elim0
    | refl => exact .inl rfl
    | symm q ih =>
        have e : (arr q.symm : A) = (arr q : A)⁻¹ := rfl
        rw [e]
        rcases ih with h | h <;> rw [h]
        · exact .inl inv_one
        · exact .inr (inv_eq_of_mul_eq_one_left hc)
    | trans q r ih ih' =>
        have e : (arr (q.trans r) : A) = (arr q : A) * (arr r : A) := rfl
        rw [e]
        rcases ih with h | h <;> rcases ih' with h' | h' <;> rw [h, h']
        · exact .inl (one_mul _)
        · exact .inr (one_mul _)
        · exact .inr (mul_one _)
        · exact .inl hc
  exact key q

private theorem cross_ne :
    (arr cross : (oneCell (nonorientableWord 1 0)).Arrow () ()) ≠ arr (.refl _) := fun h => by
  have := weigh_eq (X := oneCell (nonorientableWord 1 0)) (A := Fin 2) (fun _ => 1)
    (fun _ _ _ => by rfl) h
  exact absurd this (by decide)

private theorem at_projective :
    at' (nonorientableWord 1 0) (.inl 0) (nonorientableWord 1 0) =
      Finsupp.single (arr (.refl _)) 1 + Finsupp.single (arr cross) 1 := by
  have e : nonorientableWord 1 0 = ((cross.trans cross).trans (comps [])).trans (comps []) := rfl
  refine (congrArg (at' (nonorientableWord 1 0) (.inl 0)) e).trans ?_
  rw [at_trans, at_trans, at_trans, at_loop, at', at_avoids (comps _) (by exact trivial)]
  simp only [Finsupp.mapDomain_zero, add_zero, Finsupp.mapDomain_single]
  congr 2
  exact arr_law (.trans_refl _)

/-- The boundary of a count for the projective plane adds each two opposite places. -/
private theorem boundary_projective
    (c : Chain (oneCell (nonorientableWord 1 0)) (oneCell (nonorientableWord 1 0)).Cell ()) :
    boundary c = 0 ↔ c (.of (a := ()) (b := ()) () (arr (.refl _))) +
      c (.of (a := ()) (b := ()) () (arr cross)) = 0 := by
  let X := oneCell (nonorientableWord 1 0)
  let f : X.Arrow () () →₀ ℤ := along (X := X) (a := ()) (b := ()) (I := X.Cell) () c
  let κ : X.Arrow () () →₀ ℤ :=
    f.mapDomain (·.trans (arr (.refl _))) + f.mapDomain (·.trans (arr cross))
  have hp : Private (X := X) (a := ()) (b := ()) (i := ()) (j := ()) () (.inl 0) :=
    fun _ _ _ h => absurd rfl h
  have hκ : along (X := X) (a := ()) (b := ()) (I := (rose _).Edge) (.inl 0) (boundary c) = κ := by
    rw [along_boundary hp, at_cell, at_projective, spread_add, spread_single, spread_single,
      one_zsmul, one_zsmul]
  let e : X.Arrow () () :=
    arr (X := X) (.refl (G := rose (Fin 1 ⊕ Fin 0)) ())
  let k : X.Arrow () () := arr (X := X) cross
  have he (g : X.Arrow () ()) : (f.mapDomain (·.trans e)) g = f g := by
    have hg := Finsupp.mapDomain_apply_of_injective
      (arrow_trans_injective (X := X) (u := ()) e) f g
    change (f.mapDomain (·.trans e)) (g.trans e) = f g at hg
    rw [show g.trans e = g from arrow_trans_refl g] at hg
    exact hg
  have hk₁ : (f.mapDomain (·.trans k)) e = f k := by
    have hk := Finsupp.mapDomain_apply_of_injective
      (arrow_trans_injective (X := X) (u := ()) k) f k
    change (f.mapDomain (·.trans k)) (k.trans k) = f k at hk
    rw [show k.trans k = e from cross_trans_cross] at hk
    exact hk
  have hk₂ : (f.mapDomain (·.trans k)) k = f e := by
    have hk := Finsupp.mapDomain_apply_of_injective
      (arrow_trans_injective (X := X) (u := ()) k) f e
    change (f.mapDomain (·.trans k)) (e.trans k) = f e at hk
    rw [show e.trans k = k from arrow_refl_trans k] at hk
    exact hk
  have h₁ : κ e = f e + f k := congrArg₂ (· + ·) (he e) hk₁
  have h₂ : κ k = f e + f k := (congrArg₂ (· + ·) (he k) hk₂).trans (add_comm _ _)
  constructor
  · intro h
    rw [h, map_zero] at hκ
    exact h₁.symm.trans (by rw [← hκ]; rfl)
  · intro h
    refine eq_zero_of_along fun _ _ x => ?_
    have hx : x = .inl 0 := by
      rcases x with x | x
      · rw [Subsingleton.elim x 0]
      · exact x.elim0
    subst hx
    refine hκ.trans (Finsupp.ext fun g => ?_)
    induction g using Quotient.ind with | _ q =>
    rcases arr_cases q with e | e
    · exact (congrArg κ e).trans (h₁.trans h)
    · exact (congrArg κ e).trans (h₂.trans h)

/-- **The second homotopy group of the projective plane is `ℤ`.** -/
noncomputable def projectivePlanePiTwo : PiTwo (surface (.nonorientable 1 0)) () ≃+ ℤ :=
  AddEquiv.ofBijective (M := PiTwo (oneCell (nonorientableWord 1 0)) ())
    (atVertex (nonorientableWord 1 0)) <| by
    let P : (oneCell (nonorientableWord 1 0)).At (oneCell (nonorientableWord 1 0)).Cell () :=
      .of (a := ()) (b := ()) () (arr (.refl _))
    let Q : (oneCell (nonorientableWord 1 0)).At (oneCell (nonorientableWord 1 0)).Cell () :=
      .of (a := ()) (b := ()) () (arr cross)
    have hPQ : P ≠ Q := fun h => cross_ne (At.of_injective _ h).symm
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun d hd => PiTwo.uses_injective ?_
      have hd : d.uses P = 0 := hd
      have hQ : d.uses P + d.uses Q = 0 := (boundary_projective _).1
        ((Hom₂.boundary_uses d).trans (sub_self _))
      rw [hd, zero_add] at hQ
      refine Finsupp.ext fun s => ?_
      obtain ⟨_, _, _, f⟩ := s
      induction f using Quotient.ind with | _ q =>
      rcases arr_cases q with e | e
      · exact (congrArg (fun f => d.uses (.of (a := ()) (b := ()) () f)) e).trans hd
      · exact (congrArg (fun f => d.uses (.of (a := ()) (b := ()) () f)) e).trans hQ
    · intro n
      have hP : (Finsupp.single P n - Finsupp.single Q n) P = n := by
        simp [hPQ.symm]
      have hQ : (Finsupp.single P n - Finsupp.single Q n) Q = - n := by
        simp [hPQ]
      obtain ⟨d, hd⟩ := PiTwo.exists_uses (X := oneCell (nonorientableWord 1 0)) (v := ())
        (c := Finsupp.single P n - Finsupp.single Q n)
        ((boundary_projective _).2 ((congrArg₂ (· + ·) hP hQ).trans (add_neg_cancel n)))
      exact ⟨d, by rw [atVertex_apply, hd]; exact hP⟩

/-! ### The classification -/

private theorem not_aspherical {E : Type} {p : RoseLoop E} (e : PiTwo (oneCell p) () ≃+ ℤ) :
    ¬ (oneCell p).Aspherical := fun h => by
  have := (aspherical_iff_piTwo.1 h ()).elim (e.symm 0) (e.symm 1)
  exact zero_ne_one (e.symm.injective this)

/-- **Which surfaces are aspherical.**  In the usual presentation of a compact surface any two
derivations of the same equality are equal, unless the surface is the sphere or the projective
plane.  `nonorientable 0 0` has no crosscaps and is the sphere again. -/
theorem surface_aspherical_iff (S : SurfaceClass) :
    (surface S).Aspherical ↔
      S ≠ .orientable 0 0 ∧ S ≠ .nonorientable 0 0 ∧ S ≠ .nonorientable 1 0 := by
  rcases S with ⟨g, _ | b⟩ | ⟨k, _ | b⟩
  · cases g with
    | zero => exact iff_of_false (not_aspherical spherePiTwo) (by simp)
    | succ g => exact iff_of_true (orientable_aspherical g) (by simp)
  · refine iff_of_true (aspherical_of_boundary _ (avoids_comps fun r hr => ?_)) (by simp)
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    simp [commLoop, Avoids]
  · rcases k with _ | _ | k
    · exact iff_of_false (not_aspherical (noLoopsPiTwo (nonorientableWord 0 0))) (by simp)
    · exact iff_of_false (not_aspherical projectivePlanePiTwo) (by simp)
    · exact iff_of_true (nonorientable_aspherical k) (by simp)
  · refine iff_of_true (aspherical_of_boundary _ (avoids_comps fun r hr => ?_)) (by simp)
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    simp [Avoids]

end TwoComplex

end ComputationalPaths
