/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.HomotopyTheory.SpectralSequence.Differentials
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.PUnit
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Spectral sequence convergence

This module defines convergence of a spectral sequence.  The limiting terms are the permanent
cycles modulo boundaries, and they are the graded pieces of a filtration of the abutment.  Path
witnesses record that page transitions stabilize and that boundaries map to the base element of
the limit.

The pages of `Pages` all have the same terms, so the limiting terms are compared with cycles and
boundaries of all pages at once.  Those terms are sets with a base element.  Convergence is about
groups, so the data here include a group structure on each term, with the base element as zero and
additive differentials.

## Key Results

- `Convergence`: limiting terms, abutment, filtration
- `Convergence.limitEquiv`: the limiting term is the group of permanent cycles modulo the boundaries
- `Convergence.gradedEquiv`: it is also the graded piece `F^p/F^{p+1}` of the abutment
- `Convergence.embed_eq_iff`: two permanent cycles have the same class exactly if their difference
  is a boundary
- `Convergence.limit_trivial_iff`: when a limiting term is a point
- `splitConvergence`: for the pages `ℤ/2` with zero differential the abutment `(ℤ/2)ⁿ⁺¹`, filtered
  by the number of leading zeros
- `no_convergence_to_point`: those pages do not converge to the zero group
- `no_collapse`: for the pages `ℤ/3` with zero differential the classes of 1 and 2 are different

## References

- Weibel, "An Introduction to Homological Algebra", Section 5.2
- McCleary, "A User's Guide to Spectral Sequences", Chapter 2
-/

namespace ComputationalPaths
namespace SpectralSequence

open Path

universe u

/-- Convergence of a spectral sequence in the first quadrant to a graded abelian group with a
finite filtration. -/
structure Convergence (E : Pages.{u}) (D : Differentials E) where
  /-- The terms of the pages are abelian groups. -/
  termGroup : ∀ p q, AddCommGroup (E.term p q)
  /-- The base element is zero. -/
  base_zero : ∀ p q, E.base p q = 0
  /-- The differentials are additive. -/
  d_add : ∀ r p q x y, D.d r p q (x + y) = D.d r p q x + D.d r p q y
  /-- Limiting terms at each bidegree, `E_∞^{p,q}`. -/
  limit : Nat → Nat → Type u
  /-- They are abelian groups. -/
  limitGroup : ∀ p q, AddCommGroup (limit p q)
  /-- Structural map from page terms to limiting terms.  It is meaningful on permanent cycles. -/
  embed : (p q : Nat) → E.term p q → limit p q
  /-- It is additive on permanent cycles. -/
  embed_add : ∀ p q x y, (∀ r, D.IsCycle r p q x) → (∀ r, D.IsCycle r p q y) →
    embed p q (x + y) = embed p q x + embed p q y
  /-- Every element of the limit comes from a permanent cycle. -/
  embed_surjective : ∀ p q (y : limit p q), ∃ x, (∀ r, D.IsCycle r p q x) ∧ embed p q x = y
  /-- A permanent cycle is trivial in the limit exactly if it is a boundary on some page. -/
  embed_eq_base_iff : ∀ p q x, (∀ r, D.IsCycle r p q x) →
    (embed p q x = embed p q (E.base p q) ↔ ∃ r, D.IsBoundary r p q x)
  /-- The abutment in each total degree. -/
  abutment : Nat → Type u
  /-- It is an abelian group. -/
  group : ∀ n, AddCommGroup (abutment n)
  /-- The filtration `F^p` of the abutment in degree `n`. -/
  filtration : (n p : Nat) → AddSubgroup (abutment n)
  /-- It decreases. -/
  filtration_le : ∀ n p, filtration n (p + 1) ≤ filtration n p
  /-- It begins with the whole group. -/
  filtration_zero : ∀ n, filtration n 0 = ⊤
  /-- It ends with zero. -/
  filtration_end : ∀ n, filtration n (n + 1) = ⊥
  /-- The projection `F^p H^{p+q} → E_∞^{p,q}`. -/
  symbol : (p q : Nat) → filtration (p + q) p → limit p q
  /-- It is additive. -/
  symbol_add : ∀ p q a b, symbol p q (a + b) = symbol p q a + symbol p q b
  /-- It is surjective. -/
  symbol_surjective : ∀ p q y, ∃ a, symbol p q a = y
  /-- Its fibres are the cosets of `F^{p+1}`. -/
  symbol_eq_iff : ∀ p q a b, symbol p q a = symbol p q b ↔
    a.1 - b.1 ∈ filtration (p + q) (p + 1)
  /-- Stabilization witness for shifted base terms. -/
  stabilizePath :
    ∀ (r p q : Nat),
      Path (embed p q (E.shift r p q (E.base p q)))
        (embed p q (E.base p q))
  /-- Primitive rewrite witness for right-unit normalization on stabilization. -/
  stabilizeStep :
    ∀ (r p q : Nat),
      Path.Step
        (Path.trans (stabilizePath r p q)
          (Path.refl (embed p q (E.base p q))))
        (stabilizePath r p q)
  /-- Boundary classes become trivial in the limit. -/
  boundaryToLimit :
    ∀ (r p q : Nat),
      Path (embed p q (D.d r p q (D.d r p q (E.base p q))))
        (embed p q (E.base p q))

namespace Convergence

attribute [instance] limitGroup group

variable {E : Pages.{u}} {D : Differentials E} (C : Convergence E D)

/-- A term of the pages, with its group structure. -/
def Term (_ : Convergence E D) (p q : Nat) : Type u := E.term p q

instance (p q : Nat) : AddCommGroup (C.Term p q) := C.termGroup p q

/-- The differential of page `r` as a homomorphism. -/
def dHom (r p q : Nat) : C.Term p q →+ C.Term p q :=
  AddMonoidHom.mk' (D.d r p q) (C.d_add r p q)

/-- The group of permanent cycles. -/
def permanentCycles (p q : Nat) : AddSubgroup (C.Term p q) := ⨅ r, (C.dHom r p q).ker

theorem mem_permanentCycles {p q : Nat} {x : C.Term p q} :
    x ∈ C.permanentCycles p q ↔ ∀ r, D.IsCycle r p q x := by
  refine AddSubgroup.mem_iInf.trans (forall_congr' fun r => ?_)
  show D.d r p q x = _ ↔ D.d r p q x = E.base p q
  rw [C.base_zero]
  exact Iff.rfl

/-- The class of a permanent cycle in the limit, as a homomorphism. -/
def classHom (p q : Nat) : C.permanentCycles p q →+ C.limit p q :=
  AddMonoidHom.mk' (fun x => C.embed p q x.1) fun x y =>
    C.embed_add p q x.1 y.1 (C.mem_permanentCycles.1 x.2) (C.mem_permanentCycles.1 y.2)

theorem classHom_surjective (p q : Nat) : Function.Surjective (C.classHom p q) := fun y => by
  obtain ⟨x, hx, h⟩ := C.embed_surjective p q y
  exact ⟨⟨x, C.mem_permanentCycles.2 hx⟩, h⟩

/-- The class of the base element is zero. -/
theorem embed_base (p q : Nat) : C.embed p q (E.base p q) = 0 := by
  rw [C.base_zero]
  exact (C.classHom p q).map_zero

/-- The class of a permanent cycle is zero exactly if the cycle is a boundary on some page. -/
theorem classHom_eq_zero_iff (p q : Nat) (x : C.permanentCycles p q) :
    C.classHom p q x = 0 ↔ ∃ r, D.IsBoundary r p q x.1 := by
  rw [← C.embed_eq_base_iff p q x.1 (C.mem_permanentCycles.1 x.2), C.embed_base]
  exact Iff.rfl

/-- The group of the permanent cycles that are boundaries on some page. -/
def boundaries (p q : Nat) : AddSubgroup (C.permanentCycles p q) where
  carrier := { x | ∃ r, D.IsBoundary r p q x.1 }
  zero_mem' := (C.classHom_eq_zero_iff p q 0).1 (map_zero _)
  add_mem' := fun {x y} hx hy => (C.classHom_eq_zero_iff p q (x + y)).1 (by
    rw [map_add, (C.classHom_eq_zero_iff p q x).2 hx, (C.classHom_eq_zero_iff p q y).2 hy,
      add_zero])
  neg_mem' := fun {x} hx => (C.classHom_eq_zero_iff p q (-x)).1 (by
    rw [map_neg, (C.classHom_eq_zero_iff p q x).2 hx, neg_zero])

/-- The boundaries are the kernel of the map to the limit. -/
theorem classHom_ker (p q : Nat) : (C.classHom p q).ker = C.boundaries p q :=
  AddSubgroup.ext (C.classHom_eq_zero_iff p q)

/-- The limiting term is the group of permanent cycles modulo the boundaries. -/
noncomputable def limitEquiv (p q : Nat) :
    C.permanentCycles p q ⧸ C.boundaries p q ≃+ C.limit p q :=
  (QuotientAddGroup.quotientAddEquivOfEq (C.classHom_ker p q).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (C.classHom_surjective p q))

/-- Two permanent cycles have the same class in the limit exactly if their difference is a boundary
on some page. -/
theorem embed_eq_iff (p q : Nat) (x y : C.Term p q) (hx : ∀ r, D.IsCycle r p q x)
    (hy : ∀ r, D.IsCycle r p q y) :
    C.embed p q x = C.embed p q y ↔ ∃ r, D.IsBoundary r p q (x - y : C.Term p q) := by
  let x' : C.permanentCycles p q := ⟨x, C.mem_permanentCycles.2 hx⟩
  let y' : C.permanentCycles p q := ⟨y, C.mem_permanentCycles.2 hy⟩
  refine Iff.trans ?_ (C.classHom_eq_zero_iff p q (x' - y'))
  rw [map_sub, sub_eq_zero]
  exact Iff.rfl

/-- If only the base element is a boundary, different permanent cycles have different classes. -/
theorem embed_injective (p q : Nat) (h : ∀ r x, D.IsBoundary r p q x → x = E.base p q)
    (x y : C.Term p q) (hx : ∀ r, D.IsCycle r p q x) (hy : ∀ r, D.IsCycle r p q y)
    (e : C.embed p q x = C.embed p q y) : x = y := by
  obtain ⟨r, hr⟩ := (C.embed_eq_iff p q x y hx hy).1 e
  exact sub_eq_zero.1 ((h r _ hr).trans (C.base_zero p q))

/-- The projection of the filtration as a homomorphism. -/
def symbolHom (p q : Nat) : C.filtration (p + q) p →+ C.limit p q :=
  AddMonoidHom.mk' (C.symbol p q) (C.symbol_add p q)

/-- It sends zero to the class of the base element. -/
theorem symbol_zero (p q : Nat) : C.symbol p q 0 = C.embed p q (E.base p q) :=
  (C.symbolHom p q).map_zero.trans (C.embed_base p q).symm

/-- Its kernel is `F^{p+1}`. -/
theorem symbolHom_ker (p q : Nat) : (C.symbolHom p q).ker =
    (C.filtration (p + q) (p + 1)).addSubgroupOf (C.filtration (p + q) p) := by
  ext a
  rw [AddMonoidHom.mem_ker, ← (C.symbolHom p q).map_zero, AddSubgroup.mem_addSubgroupOf]
  refine (C.symbol_eq_iff p q a 0).trans ?_
  show a.1 - 0 ∈ _ ↔ _
  rw [sub_zero]

/-- The graded piece `F^p/F^{p+1}` of the abutment is the limiting term. -/
noncomputable def gradedEquiv (p q : Nat) :
    C.filtration (p + q) p ⧸
        (C.filtration (p + q) (p + 1)).addSubgroupOf (C.filtration (p + q) p) ≃+ C.limit p q :=
  (QuotientAddGroup.quotientAddEquivOfEq (C.symbolHom_ker p q).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (C.symbol_surjective p q))

/-- A limiting term is a point exactly if every permanent cycle is a boundary. -/
theorem limit_trivial_iff (p q : Nat) :
    (∀ y y' : C.limit p q, y = y') ↔
      ∀ x, (∀ r, D.IsCycle r p q x) → ∃ r, D.IsBoundary r p q x := by
  constructor
  · intro h x hx
    exact (C.embed_eq_base_iff p q x hx).1 (h _ _)
  · intro h
    have key : ∀ y, y = C.embed p q (E.base p q) := by
      intro y
      obtain ⟨x, hx, rfl⟩ := C.embed_surjective p q y
      exact (C.embed_eq_base_iff p q x hx).2 (h x hx)
    exact fun y y' => (key y).trans (key y').symm

/-- If the abutment is zero, so are the limiting terms. -/
theorem limit_trivial_of_abutment (p q : Nat) (h : ∀ a b : C.abutment (p + q), a = b)
    (y y' : C.limit p q) : y = y' := by
  obtain ⟨a, rfl⟩ := C.symbol_surjective p q y
  obtain ⟨b, rfl⟩ := C.symbol_surjective p q y'
  exact _root_.congrArg _ (Subtype.ext (h _ _))

/-- A permanent cycle that represents an element of `F^p` is a boundary on some page exactly if the
element lies in `F^{p+1}`. -/
theorem symbol_mem_iff (p q : Nat) (a : C.filtration (p + q) p) (x : E.term p q)
    (hx : ∀ r, D.IsCycle r p q x) (h : C.symbol p q a = C.embed p q x) :
    a.1 ∈ C.filtration (p + q) (p + 1) ↔ ∃ r, D.IsBoundary r p q x := by
  rw [← C.embed_eq_base_iff p q x hx, ← h, ← C.symbol_zero, C.symbol_eq_iff]
  show _ ↔ a.1 - 0 ∈ _
  rw [sub_zero]

/-- Canonical limiting representative at a bidegree. -/
noncomputable def eventualTerm (p q : Nat) : C.limit p q :=
  C.embed p q (E.base p q)

/-- Shifted limiting representative at a bidegree and page. -/
noncomputable def shiftedTerm (r p q : Nat) : C.limit p q :=
  C.embed p q (E.shift r p q (E.base p q))

/-- The path `stabilizePath`, composed with the reflexive path, reduces to itself. -/
noncomputable def stabilize_rweq (r p q : Nat) :
    RwEq
      (Path.trans (C.stabilizePath r p q) (Path.refl (C.eventualTerm p q)))
      (C.stabilizePath r p q) :=
  rweq_of_step (C.stabilizeStep r p q)

/-- Loop induced by stabilization and its inverse. -/
noncomputable def stabilizationLoop (r p q : Nat) :
    Path (C.shiftedTerm r p q) (C.shiftedTerm r p q) :=
  Path.trans (C.stabilizePath r p q) (Path.symm (C.stabilizePath r p q))

/-- The loop that stabilizes a term and comes back is trivial. -/
noncomputable def stabilizationLoop_contracts (r p q : Nat) :
    RwEq (C.stabilizationLoop r p q) (Path.refl (C.shiftedTerm r p q)) := by
  unfold stabilizationLoop
  exact rweq_cmpA_inv_right (C.stabilizePath r p q)

/-- Transported boundary witness after shifting. -/
noncomputable def boundaryShiftToLimit (r p q : Nat) :
    Path
      (C.embed p q (E.shift r p q (D.d r p q (D.d r p q (E.base p q)))))
      (C.embed p q (E.shift r p q (E.base p q))) :=
  Path.congrArg (fun x => C.embed p q (E.shift r p q x)) (D.dSquaredPath r p q (E.base p q))

/-- Composite convergence witness: shifted boundaries converge to the limit base term. -/
noncomputable def convergedBoundary (r p q : Nat) :
    Path
      (C.embed p q (E.shift r p q (D.d r p q (D.d r p q (E.base p q)))))
      (C.eventualTerm p q) :=
  Path.trans (C.boundaryShiftToLimit r p q) (C.stabilizePath r p q)

/-- The path `convergedBoundary`, composed with the reflexive path, reduces to itself. -/
noncomputable def convergedBoundary_normalizes (r p q : Nat) :
    RwEq
      (Path.trans (C.convergedBoundary r p q) (Path.refl (C.eventualTerm p q)))
      (C.convergedBoundary r p q) :=
  rweq_cmpA_refl_right (C.convergedBoundary r p q)

end Convergence

/-- Trivial convergence package over trivial pages and differentials. -/
noncomputable def trivialConvergence : Convergence trivialPages trivialDifferentials where
  termGroup := fun _ _ => inferInstanceAs (AddCommGroup PUnit)
  base_zero := fun _ _ => rfl
  d_add := fun _ _ _ _ _ => rfl
  limit := fun _ _ => PUnit
  limitGroup := fun _ _ => inferInstance
  embed := fun _ _ _ => PUnit.unit
  embed_add := fun _ _ _ _ _ _ => rfl
  embed_surjective := fun _ _ _ => ⟨PUnit.unit, fun _ => rfl, rfl⟩
  embed_eq_base_iff := fun _ _ _ _ => ⟨fun _ => ⟨0, PUnit.unit, rfl⟩, fun _ => rfl⟩
  abutment := fun _ => PUnit
  group := fun _ => inferInstance
  filtration := fun _ _ => ⊤
  filtration_le := fun _ _ => le_refl _
  filtration_zero := fun _ => rfl
  filtration_end := fun _ => Subsingleton.elim _ _
  symbol := fun _ _ _ => PUnit.unit
  symbol_add := fun _ _ _ _ => rfl
  symbol_surjective := fun _ _ _ => ⟨⟨PUnit.unit, trivial⟩, rfl⟩
  symbol_eq_iff := fun _ _ _ _ => ⟨fun _ => trivial, fun _ => rfl⟩
  stabilizePath := fun _ _ _ => Path.refl PUnit.unit
  stabilizeStep := fun _ _ _ => Path.Step.trans_refl_right (Path.refl PUnit.unit)
  boundaryToLimit := fun _ _ _ => Path.refl PUnit.unit

/-! ## Pages with `ℤ/2` in each bidegree -/

/-- The zero differential on the pages with `ℤ/2` in each bidegree. -/
noncomputable def zeroDifferentials : Differentials (constantPages (ZMod 2) 0) :=
  residueDifferentials 2 0 (by decide)

/-- The vectors of length `n + 1` whose first `p` entries are zero. -/
def leadingZeros (n p : Nat) : AddSubgroup (Fin (n + 1) → ZMod 2) where
  carrier := { f | ∀ i, i.1 < p → f i = 0 }
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {f g} hf hg i hi => by
    show f i + g i = 0
    rw [hf i hi, hg i hi, add_zero]
  neg_mem' := fun {f} hf i hi => by
    show -f i = 0
    rw [hf i hi, neg_zero]

/-- These pages converge to `(ℤ/2)ⁿ⁺¹` in degree `n`, filtered by the number of leading zeros. -/
noncomputable def splitConvergence :
    Convergence (constantPages (ZMod 2) 0) zeroDifferentials where
  termGroup := fun _ _ => inferInstanceAs (AddCommGroup (ZMod 2))
  base_zero := fun _ _ => rfl
  d_add := fun _ _ _ x y => mul_add (R := ZMod 2) 0 x y
  limit := fun _ _ => ZMod 2
  limitGroup := fun _ _ => inferInstance
  embed := fun _ _ x => x
  embed_add := fun _ _ _ _ _ _ => rfl
  embed_surjective := fun _ _ y => ⟨y, fun _ => zero_mul (M₀ := ZMod 2) y, rfl⟩
  embed_eq_base_iff := fun _ _ x _ => by
    constructor
    · rintro rfl
      exact ⟨0, (0 : ZMod 2), zero_mul (M₀ := ZMod 2) 0⟩
    · rintro ⟨_, y, rfl⟩
      exact zero_mul (M₀ := ZMod 2) y
  abutment := fun n => Fin (n + 1) → ZMod 2
  group := fun _ => inferInstance
  filtration := leadingZeros
  filtration_le := fun _ _ _ hf i hi => hf i (Nat.lt_succ_of_lt hi)
  filtration_zero := fun _ => by
    ext f
    exact ⟨fun _ => trivial, fun _ i hi => absurd hi (Nat.not_lt_zero _)⟩
  filtration_end := fun n => by
    ext f
    rw [AddSubgroup.mem_bot]
    exact ⟨fun hf => funext fun i => hf i i.2, fun hf i _ => congrFun hf i⟩
  symbol := fun p q f => f.1 ⟨p, by omega⟩
  symbol_add := fun _ _ _ _ => rfl
  symbol_surjective := fun p q y =>
    ⟨⟨fun i => if i.1 = p then y else 0, fun i hi => if_neg (Nat.ne_of_lt hi)⟩, if_pos rfl⟩
  symbol_eq_iff := fun p q f g => by
    constructor
    · intro h i hi
      show f.1 i - g.1 i = 0
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · rw [f.2 i hi, g.2 i hi, sub_zero]
      · have hi' : i = ⟨p, by omega⟩ := Fin.ext hi
        rw [hi', h, sub_self]
    · intro h
      exact sub_eq_zero.1 (h ⟨p, by omega⟩ (Nat.lt_succ_self p))
  stabilizePath := fun _ _ _ => Path.refl _
  stabilizeStep := fun _ _ _ => Path.Step.trans_refl_right _
  boundaryToLimit := fun _ _ _ => Path.stepChain (zero_mul (M₀ := ZMod 2) _)

/-- They do not converge to zero: no term of a limit is a point, and no abutment is zero. -/
theorem no_convergence_to_point
    (C : Convergence (constantPages (ZMod 2) 0) zeroDifferentials) (p q : Nat) :
    (¬ ∀ y y' : C.limit p q, y = y') ∧ ¬ ∀ a b : C.abutment (p + q), a = b := by
  have h : ¬ ∀ y y' : C.limit p q, y = y' := by
    intro h
    obtain ⟨_, y, hy⟩ := (C.limit_trivial_iff p q).1 h (1 : ZMod 2)
      (fun _ => zero_mul (M₀ := ZMod 2) 1)
    have h1 : (0 : ZMod 2) = 1 := (zero_mul (M₀ := ZMod 2) y).symm.trans hy
    exact absurd h1 (by decide)
  exact ⟨h, fun h' => h (C.limit_trivial_of_abutment p q h')⟩

/-- Different classes stay different in the limit: with zero differential on `ℤ/3`, a map that
identifies 1 and 2 is not the map to a limit. -/
theorem no_collapse (C : Convergence (constantPages (ZMod 3) 0)
    (residueDifferentials 3 0 (by decide))) (p q : Nat) :
    C.embed p q (1 : ZMod 3) ≠ C.embed p q (2 : ZMod 3) := fun h =>
  absurd (C.embed_injective p q (fun _ _ ⟨y, hy⟩ => hy.symm.trans (zero_mul (M₀ := ZMod 3) y))
    (1 : ZMod 3) (2 : ZMod 3) (fun _ => zero_mul (M₀ := ZMod 3) 1)
    (fun _ => zero_mul (M₀ := ZMod 3) 2) h) (by decide : ¬ (1 : ZMod 3) = 2)

end SpectralSequence
end ComputationalPaths
