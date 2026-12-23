import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Rewrite.TraceCollapse

/-!
# Operadic path coherence

This module packages operadic composition laws directly as rewrite paths.
Associativity and unit laws are provided as `Rw`/`RwEq` witnesses built from
LND_EQ-TRS rewrite rules (`Step.trans_assoc`, `Step.trans_refl_*`), not by
wrapping propositional equalities with `Path.stepChain`.  The operations are the
binary ones of a category: `compose` has no other arities.

`Rw` relates all parallel paths, so these laws don't restrict the operations.
`IsStrict` states them as equalities, which concatenation satisfies and the
composition that forgets the steps doesn't.
-/

namespace ComputationalPaths
namespace Operad

open Path
open Path.Step

universe u

/-- Operadic composition data where coherence is recorded as rewrite paths. -/
structure PathCoherentOperad (A : Type u) where
  compose : {a b c : A} → Path a b → Path b c → Path a c
  unit : (a : A) → Path a a
  assoc_rw : {a b c d : A} → (f : Path a b) → (g : Path b c) → (h : Path c d) →
    Rw (compose (compose f g) h) (compose f (compose g h))
  left_unit_rw : {a b : A} → (f : Path a b) → Rw (compose (unit a) f) f
  right_unit_rw : {a b : A} → (f : Path a b) → Rw (compose f (unit b)) f

namespace PathCoherentOperad

/-- Canonical operadic composition from path concatenation. -/
noncomputable def canonical (A : Type u) : PathCoherentOperad A where
  compose := fun f g => Path.trans f g
  unit := Path.refl
  assoc_rw := fun f g h =>
    rw_of_step (Step.trans_assoc f g h)
  left_unit_rw := fun f =>
    rw_of_step (Step.trans_refl_left f)
  right_unit_rw := fun f =>
    rw_of_step (Step.trans_refl_right f)

variable {A : Type u}

/-- Associativity coherence as rewrite equivalence. -/
noncomputable def assoc {a b c d : A}
    (f : Path a b) (g : Path b c) (h : Path c d) :
    RwEq ((canonical A).compose ((canonical A).compose f g) h)
      ((canonical A).compose f ((canonical A).compose g h)) :=
  rweq_of_rw ((canonical A).assoc_rw f g h)

/-- Left unitality coherence as rewrite equivalence. -/
noncomputable def left_unit {a b : A} (f : Path a b) :
    RwEq ((canonical A).compose ((canonical A).unit a) f) f :=
  rweq_of_rw ((canonical A).left_unit_rw f)

/-- Right unitality coherence as rewrite equivalence. -/
noncomputable def right_unit {a b : A} (f : Path a b) :
    RwEq ((canonical A).compose f ((canonical A).unit b)) f :=
  rweq_of_rw ((canonical A).right_unit_rw f)

/-- First pentagon route: reassociate `( ((f·g)·h)·k )` in two rewrite steps. -/
theorem pentagon_left_route {a b c d e : A}
    (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e) :
    Rw ((canonical A).compose ((canonical A).compose ((canonical A).compose f g) h) k)
      ((canonical A).compose f ((canonical A).compose g ((canonical A).compose h k))) := by
  apply Rw.tail
  · exact rw_of_step (Step.trans_assoc ((canonical A).compose f g) h k)
  · exact Step.trans_assoc f g ((canonical A).compose h k)

/-- Second pentagon route: congruence + associativity rewrites. -/
theorem pentagon_right_route {a b c d e : A}
    (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e) :
    Rw ((canonical A).compose ((canonical A).compose ((canonical A).compose f g) h) k)
      ((canonical A).compose f ((canonical A).compose g ((canonical A).compose h k))) := by
  apply Rw.tail
  · apply Rw.tail
    · apply Rw.tail
      · exact Rw.refl _
      · exact Step.trans_congr_left k (Step.trans_assoc f g h)
    · exact Step.trans_assoc f ((canonical A).compose g h) k
  · exact Step.trans_congr_right f (Step.trans_assoc g h k)

/-- Pentagon coherence as a genuine rewrite equivalence witness. -/
noncomputable def pentagon {a b c d e : A}
    (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e) :
    RwEq ((canonical A).compose ((canonical A).compose ((canonical A).compose f g) h) k)
      ((canonical A).compose f ((canonical A).compose g ((canonical A).compose h k))) :=
  rweq_of_rw (pentagon_left_route f g h k)

/-! ## The laws as equalities

`Rw` relates any two parallel paths (`QuotientPathInduction.rw_any`), so the
fields of a `PathCoherentOperad` hold for every composition and every unit.  The
canonical composition satisfies the laws as equalities of paths, which is a
condition. -/

/-- Any composition and any units satisfy the laws up to `Rw`. -/
def ofOperations (compose : {a b c : A} → Path a b → Path b c → Path a c)
    (unit : (a : A) → Path a a) : PathCoherentOperad A where
  compose := compose
  unit := unit
  assoc_rw _ _ _ := QuotientPathInduction.rw_any _ _
  left_unit_rw _ := QuotientPathInduction.rw_any _ _
  right_unit_rw _ := QuotientPathInduction.rw_any _ _

/-- The associativity and unit laws as equalities of paths. -/
structure IsStrict (O : PathCoherentOperad A) : Prop where
  assoc : ∀ {a b c d : A} (f : Path a b) (g : Path b c) (h : Path c d),
    O.compose (O.compose f g) h = O.compose f (O.compose g h)
  left_unit : ∀ {a b : A} (f : Path a b), O.compose (O.unit a) f = f
  right_unit : ∀ {a b : A} (f : Path a b), O.compose f (O.unit b) = f

/-- Concatenation of paths satisfies the laws as equalities. -/
theorem canonical_isStrict (A : Type u) : (canonical A).IsStrict where
  assoc f g h := Path.trans_assoc f g h
  left_unit f := Path.trans_refl_left f
  right_unit f := Path.trans_refl_right f

/-- Composition that keeps the equality and forgets the steps. -/
noncomputable def traceFree (A : Type u) : PathCoherentOperad A :=
  ofOperations (fun f g => QuotientPathInduction.emptyTrace (f.proof.trans g.proof)) Path.refl

/-- The composition that forgets the steps is associative, but it has no units. -/
theorem traceFree_left_unit_iff {a b : A} (f : Path a b) :
    (traceFree A).compose ((traceFree A).unit a) f = f ↔ f.steps = [] := by
  obtain ⟨steps, proof⟩ := f
  constructor
  · intro h
    exact (_root_.congrArg Path.steps h).symm
  · intro h
    simp only at h
    subst h
    rfl

/-- So it is not strict on any type with an element. -/
theorem traceFree_not_isStrict (a : A) : ¬ (traceFree A).IsStrict := by
  intro h
  have h' := (traceFree_left_unit_iff (Path.ofEq (rfl : a = a))).mp (h.left_unit _)
  simp at h'

/-- In a strict structure the units are determined by the composition. -/
theorem unit_unique (O O' : PathCoherentOperad A) (h : O.IsStrict) (h' : O'.IsStrict)
    (hc : ∀ {a b c : A} (f : Path a b) (g : Path b c), O.compose f g = O'.compose f g) (a : A) :
    O.unit a = O'.unit a := by
  rw [← h'.right_unit (O.unit a), ← hc, h.left_unit]

end PathCoherentOperad
end Operad
end ComputationalPaths
