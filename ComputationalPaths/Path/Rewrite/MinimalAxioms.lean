/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Which groupoid laws follow from which

Take arrows with identities, composition, inverses and a relation `~` that is an
equivalence and a congruence for composition and inverses. Four laws are enough
for the usual groupoid laws:

- left unit, `id · p ~ p`;
- associativity, `(p · q) · r ~ p · (q · r)`;
- right inverse, `p · p⁻¹ ~ id`;
- involution, `(p⁻¹)⁻¹ ~ p`.

`MinimalGroupoidAxioms` records these, and from them we derive the left inverse
law, the right unit law, `id⁻¹ ~ id`, uniqueness of inverses and
`(p · q)⁻¹ ~ q⁻¹ · p⁻¹`. So the primitive rules `symm_refl` and
`symm_trans_congr` are not independent of these four.

Over the first three laws, the left inverse law `p⁻¹ · p ~ id` can replace
involution (`GroupoidBase.inv_inv_of_inv_comp`). Involution can't simply be
dropped: on two elements with `x · y = y` and `x⁻¹ = id`, the first three laws
hold, and involution and the right unit law fail.

The four laws are sufficient. No claim is made that they are a minimal set.

Computational paths modulo `RwEqProp`, the `Prop`-valued form of `RwEq`, are an
instance, which gives `RwEq` derivations of three of the rules.
-/

namespace ComputationalPaths
namespace Path
namespace MinimalAxioms

universe u v

/-- Arrows with identities, composition, inverses and a congruence, satisfying
left unit, associativity and the right inverse law. -/
structure GroupoidBase {Obj : Type u} (Hom : Obj → Obj → Type v) where
  id : ∀ a, Hom a a
  comp : ∀ {a b c}, Hom a b → Hom b c → Hom a c
  inv : ∀ {a b}, Hom a b → Hom b a
  Rel : ∀ {a b}, Hom a b → Hom a b → Prop
  equiv : ∀ a b, Equivalence (Rel (a := a) (b := b))
  comp_congr : ∀ {a b c} {p p' : Hom a b} {q q' : Hom b c},
    Rel p p' → Rel q q' → Rel (comp p q) (comp p' q')
  inv_congr : ∀ {a b} {p p' : Hom a b}, Rel p p' → Rel (inv p) (inv p')
  id_comp : ∀ {a b} (p : Hom a b), Rel (comp (id a) p) p
  assoc : ∀ {a b c d} (p : Hom a b) (q : Hom b c) (r : Hom c d),
    Rel (comp (comp p q) r) (comp p (comp q r))
  comp_inv : ∀ {a b} (p : Hom a b), Rel (comp p (inv p)) (id a)

/-- The four laws: `GroupoidBase` together with involution of inverses. -/
structure MinimalGroupoidAxioms {Obj : Type u} (Hom : Obj → Obj → Type v)
    extends GroupoidBase Hom where
  inv_inv : ∀ {a b} (p : Hom a b), Rel (inv (inv p)) p

namespace GroupoidBase

variable {Obj : Type u} {Hom : Obj → Obj → Type v} (G : GroupoidBase Hom)

theorem rel_refl {a b : Obj} (p : Hom a b) : G.Rel p p := (G.equiv a b).refl p

theorem rel_symm {a b : Obj} {p q : Hom a b} (h : G.Rel p q) : G.Rel q p :=
  (G.equiv a b).symm h

theorem rel_trans {a b : Obj} {p q r : Hom a b} (h : G.Rel p q) (k : G.Rel q r) :
    G.Rel p r :=
  (G.equiv a b).trans h k

/-- The right unit law follows once inverses cancel on the left:
`p · id ~ p · (p⁻¹ · p) ~ (p · p⁻¹) · p ~ id · p ~ p`. -/
theorem comp_id_of_inv_comp
    (h : ∀ {a b : Obj} (p : Hom a b), G.Rel (G.comp (G.inv p) p) (G.id b))
    {a b : Obj} (p : Hom a b) : G.Rel (G.comp p (G.id b)) p :=
  G.rel_trans (G.comp_congr (G.rel_refl p) (G.rel_symm (h p)))
    (G.rel_trans (G.rel_symm (G.assoc p (G.inv p) p))
      (G.rel_trans (G.comp_congr (G.comp_inv p) (G.rel_refl p)) (G.id_comp p)))

/-- Involution follows from the left inverse law:
`p⁻¹⁻¹ ~ p⁻¹⁻¹ · (p⁻¹ · p) ~ (p⁻¹⁻¹ · p⁻¹) · p ~ id · p ~ p`. -/
theorem inv_inv_of_inv_comp
    (h : ∀ {a b : Obj} (p : Hom a b), G.Rel (G.comp (G.inv p) p) (G.id b))
    {a b : Obj} (p : Hom a b) : G.Rel (G.inv (G.inv p)) p :=
  G.rel_trans (G.rel_symm (G.comp_id_of_inv_comp h (G.inv (G.inv p))))
    (G.rel_trans (G.comp_congr (G.rel_refl _) (G.rel_symm (h p)))
      (G.rel_trans (G.rel_symm (G.assoc (G.inv (G.inv p)) (G.inv p) p))
        (G.rel_trans (G.comp_congr (h (G.inv p)) (G.rel_refl p)) (G.id_comp p))))

end GroupoidBase

namespace MinimalGroupoidAxioms

variable {Obj : Type u} {Hom : Obj → Obj → Type v} (G : MinimalGroupoidAxioms Hom)

/-- The left inverse law: `p⁻¹ · p ~ p⁻¹ · p⁻¹⁻¹ ~ id`. -/
theorem inv_comp {a b : Obj} (p : Hom a b) :
    G.Rel (G.comp (G.inv p) p) (G.id b) :=
  G.rel_trans (G.comp_congr (G.rel_refl _) (G.rel_symm (G.inv_inv p)))
    (G.comp_inv (G.inv p))

/-- The right unit law. -/
theorem comp_id {a b : Obj} (p : Hom a b) : G.Rel (G.comp p (G.id b)) p :=
  G.comp_id_of_inv_comp G.inv_comp p

/-- The identity is its own inverse: `id⁻¹ ~ id · id⁻¹ ~ id`. -/
theorem inv_id (a : Obj) : G.Rel (G.inv (G.id a)) (G.id a) :=
  G.rel_trans (G.rel_symm (G.id_comp _)) (G.comp_inv (G.id a))

/-- A right inverse of `p` is related to `p⁻¹`. -/
theorem eq_inv_of_comp_eq_id {a b : Obj} {p : Hom a b} {q : Hom b a}
    (h : G.Rel (G.comp p q) (G.id a)) : G.Rel q (G.inv p) :=
  G.rel_trans (G.rel_symm (G.id_comp q))
    (G.rel_trans (G.comp_congr (G.rel_symm (G.inv_comp p)) (G.rel_refl q))
      (G.rel_trans (G.assoc (G.inv p) p q)
        (G.rel_trans (G.comp_congr (G.rel_refl _) h) (G.comp_id (G.inv p)))))

/-- Inversion reverses composition: `(p · q)⁻¹ ~ q⁻¹ · p⁻¹`. -/
theorem inv_comp_rev {a b c : Obj} (p : Hom a b) (q : Hom b c) :
    G.Rel (G.inv (G.comp p q)) (G.comp (G.inv q) (G.inv p)) := by
  refine G.rel_symm (G.eq_inv_of_comp_eq_id ?_)
  have cancel : G.Rel (G.comp q (G.comp (G.inv q) (G.inv p))) (G.inv p) :=
    G.rel_trans (G.rel_symm (G.assoc q (G.inv q) (G.inv p)))
      (G.rel_trans (G.comp_congr (G.comp_inv q) (G.rel_refl _)) (G.id_comp _))
  exact G.rel_trans (G.assoc p q _)
    (G.rel_trans (G.comp_congr (G.rel_refl p) cancel) (G.comp_inv p))

end MinimalGroupoidAxioms

/-! ## Computational paths -/

section Paths

/-- Computational paths modulo `RwEqProp` satisfy the four laws. -/
noncomputable def pathAxioms (A : Type u) :
    MinimalGroupoidAxioms (fun a b : A => Path a b) where
  id := Path.refl
  comp := Path.trans
  inv := Path.symm
  Rel := RwEqProp
  equiv := fun _ _ =>
    ⟨fun p => ⟨RwEq.refl p⟩, fun ⟨h⟩ => ⟨rweq_symm h⟩,
      fun ⟨h⟩ ⟨k⟩ => ⟨rweq_trans h k⟩⟩
  comp_congr := fun {_ _ _ _ p' q _} ⟨h⟩ ⟨k⟩ =>
    ⟨rweq_trans (rweq_trans_congr_left q h) (rweq_trans_congr_right p' k)⟩
  inv_congr := fun ⟨h⟩ => ⟨rweq_symm_congr h⟩
  id_comp := fun p => ⟨rweq_cmpA_refl_left p⟩
  assoc := fun p q r => ⟨rweq_tt p q r⟩
  comp_inv := fun p => ⟨rweq_cmpA_inv_right p⟩
  inv_inv := fun p => ⟨rweq_ss p⟩

variable {A : Type u} {a b : A} (p : Path a b)

/-- `trans_refl_right` from left unit, associativity, right inverse and
involution. -/
noncomputable def derive_trans_refl_right :
    RwEq (Path.trans p (Path.refl b)) p :=
  rweq_of_rweqProp ((pathAxioms A).comp_id p)

/-- `symm_trans` from `trans_symm` and `symm_symm`. -/
noncomputable def derive_symm_trans :
    RwEq (Path.trans (Path.symm p) p) (Path.refl b) :=
  rweq_of_rweqProp ((pathAxioms A).inv_comp p)

/-- `symm_symm` from left unit, associativity and the two inverse laws. -/
noncomputable def derive_symm_symm_from_both_inverses :
    RwEq (Path.symm (Path.symm p)) p :=
  rweq_of_rweqProp
    ((pathAxioms A).toGroupoidBase.inv_inv_of_inv_comp
      (fun q => ⟨rweq_cmpA_inv_left q⟩) p)

end Paths

/-! ## Involution does not follow from the other three laws -/

/-- Two elements with `x · y = y`, identity `false` and `x⁻¹ = false`. -/
def rightProjection : GroupoidBase (fun _ _ : Unit => Bool) where
  id := fun _ => false
  comp := fun _ y => y
  inv := fun _ => false
  Rel := Eq
  equiv := fun _ _ => ⟨Eq.refl, Eq.symm, Eq.trans⟩
  comp_congr := fun _ h => h
  inv_congr := fun _ => rfl
  id_comp := fun _ => rfl
  assoc := fun _ _ _ => rfl
  comp_inv := fun _ => rfl

theorem rightProjection_not_inv_inv :
    ¬ rightProjection.Rel (a := ()) (b := ())
      (rightProjection.inv (a := ()) (b := ())
        (rightProjection.inv (a := ()) (b := ()) true)) true :=
  Bool.false_ne_true

theorem rightProjection_not_comp_id :
    ¬ rightProjection.Rel (a := ()) (b := ())
      (rightProjection.comp (a := ()) (b := ()) (c := ()) true
        (rightProjection.id ())) true :=
  Bool.false_ne_true

/-- No four-law structure extends `rightProjection`. -/
theorem rightProjection_no_extension
    (G : MinimalGroupoidAxioms (fun _ _ : Unit => Bool)) :
    G.toGroupoidBase ≠ rightProjection := by
  intro h
  have k : rightProjection.Rel (a := ()) (b := ())
      (rightProjection.inv (a := ()) (b := ())
        (rightProjection.inv (a := ()) (b := ()) true)) true := by
    rw [← h]
    exact G.inv_inv (a := ()) (b := ()) true
  exact rightProjection_not_inv_inv k

end MinimalAxioms
end Path
end ComputationalPaths
