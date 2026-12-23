/-
# Coherence laws of monoidal categories, and path data for a tensor product

The file has two parts.

**Part I** states coherence laws where they can fail.  `MonoidalPathCategory` is a
monoidal category with its own types of morphisms, and each law is a `Path` between
morphisms.  From the axioms it derives:

- the pentagon for inverse associators (`pentagon_coherence`);
- Kelly's triangle and `λ_I = ρ_I` (`triangle_coherence`, `unit_coherence`);
- the Yang--Baxter hexagon of a braiding (`hexagon_coherence`);
- the second hexagon of a symmetry from the first (`syllepsis_coherence`);
- the coherence step of Mac Lane's strictification (`strictification_witness`).

Types with the cartesian product and the swap are a nontrivial model.  A sign
category shows that the hexagon rejects a natural, self-inverse swap.

**Part II** treats the elements of a type as objects and the paths between them as
the only morphisms.  There the proof of an equality is unique, so any two routes
between the same ends have the same proof, and `RwEq` relates any two parallel
paths.  A diagram in Part II therefore commutes whatever the associator, unitors or
swap are.  Its results are about the traces of paths, or are instances of proof
irrelevance, and the docstrings say which.
-/

import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths
namespace Path
namespace OmegaGroupoid
namespace CoherencePathsDeep

universe u v

open ComputationalPaths

/-! ## Part I. Monoidal categories with morphisms -/

/-- A monoidal category (Mac Lane, *Categories for the Working Mathematician*, VII.1)
with every law stored as a computational path between morphisms.

`comp f g` is `f` first, then `g`.  The associator and the unitors are natural
isomorphisms, and `pentagon` and `triangle` are the two coherence axioms.  The
morphisms are arbitrary types, so a law here can fail: compare
`typeBraiding_ne_id` and `signMonoidal_braid_eq_false` below. -/
structure MonoidalPathCategory (Obj : Type u) where
  Hom : Obj → Obj → Type v
  id : (a : Obj) → Hom a a
  comp : {a b c : Obj} → Hom a b → Hom b c → Hom a c
  id_comp : ∀ {a b : Obj} (f : Hom a b), Path (comp (id a) f) f
  comp_id : ∀ {a b : Obj} (f : Hom a b), Path (comp f (id b)) f
  comp_assoc : ∀ {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    Path (comp (comp f g) h) (comp f (comp g h))
  tensor : Obj → Obj → Obj
  unit : Obj
  tensorHom : {a a' b b' : Obj} → Hom a a' → Hom b b' → Hom (tensor a b) (tensor a' b')
  tensor_id : ∀ a b : Obj, Path (tensorHom (id a) (id b)) (id (tensor a b))
  tensor_comp : ∀ {a a' a'' b b' b'' : Obj} (f : Hom a a') (f' : Hom a' a'')
    (g : Hom b b') (g' : Hom b' b''),
    Path (tensorHom (comp f f') (comp g g')) (comp (tensorHom f g) (tensorHom f' g'))
  assoc : (a b c : Obj) → Hom (tensor (tensor a b) c) (tensor a (tensor b c))
  assocInv : (a b c : Obj) → Hom (tensor a (tensor b c)) (tensor (tensor a b) c)
  assoc_hom_inv : ∀ a b c, Path (comp (assoc a b c) (assocInv a b c)) (id _)
  assoc_inv_hom : ∀ a b c, Path (comp (assocInv a b c) (assoc a b c)) (id _)
  leftUnit : (a : Obj) → Hom (tensor unit a) a
  leftUnitInv : (a : Obj) → Hom a (tensor unit a)
  leftUnit_hom_inv : ∀ a, Path (comp (leftUnit a) (leftUnitInv a)) (id _)
  leftUnit_inv_hom : ∀ a, Path (comp (leftUnitInv a) (leftUnit a)) (id _)
  rightUnit : (a : Obj) → Hom (tensor a unit) a
  rightUnitInv : (a : Obj) → Hom a (tensor a unit)
  rightUnit_hom_inv : ∀ a, Path (comp (rightUnit a) (rightUnitInv a)) (id _)
  rightUnit_inv_hom : ∀ a, Path (comp (rightUnitInv a) (rightUnit a)) (id _)
  assoc_natural : ∀ {a a' b b' c c' : Obj} (f : Hom a a') (g : Hom b b') (h : Hom c c'),
    Path (comp (tensorHom (tensorHom f g) h) (assoc a' b' c'))
      (comp (assoc a b c) (tensorHom f (tensorHom g h)))
  leftUnit_natural : ∀ {a a' : Obj} (f : Hom a a'),
    Path (comp (tensorHom (id unit) f) (leftUnit a')) (comp (leftUnit a) f)
  rightUnit_natural : ∀ {a a' : Obj} (f : Hom a a'),
    Path (comp (tensorHom f (id unit)) (rightUnit a')) (comp (rightUnit a) f)
  pentagon : ∀ a b c d : Obj,
    Path (comp (tensorHom (assoc a b c) (id d))
        (comp (assoc a (tensor b c) d) (tensorHom (id a) (assoc b c d))))
      (comp (assoc (tensor a b) c d) (assoc a b (tensor c d)))
  triangle : ∀ a b : Obj,
    Path (comp (assoc a unit b) (tensorHom (id a) (leftUnit b)))
      (tensorHom (rightUnit a) (id b))

namespace MonoidalPathCategory
variable {Obj : Type u} (M : MonoidalPathCategory.{u, v} Obj)

/-- A morphism with a left inverse can be cancelled on the left. -/
theorem cancel_left {a b c : Obj} {i : M.Hom a b} {j : M.Hom b a}
    (hji : M.comp j i = M.id b) {f g : M.Hom b c} (h : M.comp i f = M.comp i g) : f = g := by
  rw [← (M.id_comp f).toEq, ← (M.id_comp g).toEq, ← hji, (M.comp_assoc _ _ _).toEq,
    (M.comp_assoc _ _ _).toEq, h]

/-- A morphism with a right inverse can be cancelled on the right. -/
theorem cancel_right {a b c : Obj} {i : M.Hom b c} {j : M.Hom c b}
    (hij : M.comp i j = M.id b) {f g : M.Hom a b} (h : M.comp f i = M.comp g i) : f = g := by
  rw [← (M.comp_id f).toEq, ← (M.comp_id g).toEq, ← hij, ← (M.comp_assoc _ _ _).toEq,
    ← (M.comp_assoc _ _ _).toEq, h]

/-- Associativity of composition as an equation, for rewriting. -/
theorem comp_assoc_eq {a b c d : Obj} (f : M.Hom a b) (g : M.Hom b c) (h : M.Hom c d) :
    M.comp (M.comp f g) h = M.comp f (M.comp g h) := (M.comp_assoc f g h).toEq

/-- Composites of split pairs split. -/
theorem comp_comp_inv {a b c : Obj} {f : M.Hom a b} {f' : M.Hom b a} {g : M.Hom b c}
    {g' : M.Hom c b} (hf : M.comp f f' = M.id a) (hg : M.comp g g' = M.id b) :
    M.comp (M.comp f g) (M.comp g' f') = M.id a := by
  rw [M.comp_assoc_eq, ← M.comp_assoc_eq g, hg, (M.id_comp _).toEq, hf]

/-- Tensoring with an object on the left preserves composition. -/
theorem left_whisker_comp (a : Obj) {b c d : Obj} (f : M.Hom b c) (g : M.Hom c d) :
    M.tensorHom (M.id a) (M.comp f g) =
      M.comp (M.tensorHom (M.id a) f) (M.tensorHom (M.id a) g) := by
  have h := (M.tensor_comp (M.id a) (M.id a) f g).toEq
  rwa [(M.id_comp (M.id a)).toEq] at h

/-- Tensoring with an object on the right preserves composition. -/
theorem right_whisker_comp {b c d : Obj} (f : M.Hom b c) (g : M.Hom c d) (a : Obj) :
    M.tensorHom (M.comp f g) (M.id a) =
      M.comp (M.tensorHom f (M.id a)) (M.tensorHom g (M.id a)) := by
  have h := (M.tensor_comp f g (M.id a) (M.id a)).toEq
  rwa [(M.id_comp (M.id a)).toEq] at h

/-- Tensoring with the unit object on the left is faithful. -/
theorem unit_left_faithful {a b : Obj} {f g : M.Hom a b}
    (h : M.tensorHom (M.id M.unit) f = M.tensorHom (M.id M.unit) g) : f = g := by
  apply M.cancel_left (M.leftUnit_inv_hom a).toEq
  rw [← (M.leftUnit_natural f).toEq, ← (M.leftUnit_natural g).toEq, h]

/-- Tensoring with the unit object on the right is faithful. -/
theorem unit_right_faithful {a b : Obj} {f g : M.Hom a b}
    (h : M.tensorHom f (M.id M.unit) = M.tensorHom g (M.id M.unit)) : f = g := by
  apply M.cancel_left (M.rightUnit_inv_hom a).toEq
  rw [← (M.rightUnit_natural f).toEq, ← (M.rightUnit_natural g).toEq, h]

end MonoidalPathCategory

open MonoidalPathCategory
variable {Obj : Type u}

/-! ### Consequences of the axioms -/

/-- `I ⊗ λ_a = λ_{I ⊗ a}`: whiskering the left unitor by the unit gives the left
unitor of `I ⊗ a`. -/
theorem leftUnit_path_eq (M : MonoidalPathCategory.{u, v} Obj) (a : Obj) :
    M.tensorHom (M.id M.unit) (M.leftUnit a) = M.leftUnit (M.tensor M.unit a) :=
  M.cancel_right (M.leftUnit_hom_inv a).toEq (M.leftUnit_natural (M.leftUnit a)).toEq

/-- `ρ_a ⊗ I = ρ_{a ⊗ I}`: whiskering the right unitor by the unit gives the right
unitor of `a ⊗ I`. -/
theorem rightUnit_path_eq (M : MonoidalPathCategory.{u, v} Obj) (a : Obj) :
    M.tensorHom (M.rightUnit a) (M.id M.unit) = M.rightUnit (M.tensor a M.unit) :=
  M.cancel_right (M.rightUnit_hom_inv a).toEq (M.rightUnit_natural (M.rightUnit a)).toEq

/-- The pentagon for the inverse associators, derived from the pentagon axiom:
the two routes `a ⊗ (b ⊗ (c ⊗ d)) ⟶ ((a ⊗ b) ⊗ c) ⊗ d` agree. -/
theorem pentagon_coherence (M : MonoidalPathCategory.{u, v} Obj) (a b c d : Obj) :
    M.comp (M.tensorHom (M.id a) (M.assocInv b c d))
        (M.comp (M.assocInv a (M.tensor b c) d) (M.tensorHom (M.assocInv a b c) (M.id d))) =
      M.comp (M.assocInv a b (M.tensor c d)) (M.assocInv (M.tensor a b) c d) := by
  have e₁ : M.comp (M.tensorHom (M.assocInv a b c) (M.id d))
      (M.tensorHom (M.assoc a b c) (M.id d)) = M.id _ := by
    rw [← M.right_whisker_comp, (M.assoc_inv_hom a b c).toEq, (M.tensor_id _ _).toEq]
  have e₂ : M.comp (M.tensorHom (M.id a) (M.assocInv b c d))
      (M.tensorHom (M.id a) (M.assoc b c d)) = M.id _ := by
    rw [← M.left_whisker_comp, (M.assoc_inv_hom b c d).toEq, (M.tensor_id _ _).toEq]
  apply M.cancel_right (M.assoc_hom_inv (M.tensor a b) c d).toEq
  apply M.cancel_right (M.assoc_hom_inv a b (M.tensor c d)).toEq
  rw [M.comp_assoc_eq, ← (M.pentagon a b c d).toEq]
  simp only [M.comp_assoc_eq]
  rw [← M.comp_assoc_eq (M.tensorHom (M.assocInv a b c) (M.id d)), e₁, (M.id_comp _).toEq,
    ← M.comp_assoc_eq (M.assocInv a (M.tensor b c) d), (M.assoc_inv_hom _ _ _).toEq,
    (M.id_comp _).toEq, e₂, ← M.comp_assoc_eq (M.assocInv (M.tensor a b) c d),
    (M.assoc_inv_hom _ _ _).toEq, (M.id_comp _).toEq, (M.assoc_inv_hom _ _ _).toEq]

/-- **Kelly's triangle** (1964): `α_{I,a,b} ≫ λ_{a ⊗ b} = λ_a ⊗ b`.  It is not an
axiom of `MonoidalPathCategory`; it follows from the pentagon and the triangle. -/
theorem triangle_coherence (M : MonoidalPathCategory.{u, v} Obj) (a b : Obj) :
    M.comp (M.assoc M.unit a b) (M.leftUnit (M.tensor a b)) =
      M.tensorHom (M.leftUnit a) (M.id b) := by
  apply M.unit_left_faithful
  apply M.cancel_left (M.assoc_inv_hom M.unit (M.tensor M.unit a) b).toEq
  have e : M.comp (M.tensorHom (M.assocInv M.unit M.unit a) (M.id b))
      (M.tensorHom (M.assoc M.unit M.unit a) (M.id b)) = M.id _ := by
    rw [← M.right_whisker_comp, (M.assoc_inv_hom _ _ _).toEq, (M.tensor_id _ _).toEq]
  apply M.cancel_left e
  have p := (M.pentagon M.unit M.unit a b).toEq
  have n₁ := (M.assoc_natural (M.id M.unit) (M.leftUnit a) (M.id b)).toEq
  have n₂ := (M.assoc_natural (M.rightUnit M.unit) (M.id a) (M.id b)).toEq
  rw [(M.tensor_id a b).toEq] at n₂
  rw [M.left_whisker_comp, ← n₁, ← M.comp_assoc_eq (M.assoc M.unit (M.tensor M.unit a) b),
    ← M.comp_assoc_eq, p, M.comp_assoc_eq, (M.triangle M.unit (M.tensor a b)).toEq, ← n₂,
    ← M.comp_assoc_eq, ← M.right_whisker_comp, (M.triangle M.unit a).toEq]

/-- **Kelly's theorem**: the two unitors agree at the unit object, `λ_I = ρ_I`. -/
theorem unit_coherence (M : MonoidalPathCategory.{u, v} Obj) :
    M.leftUnit M.unit = M.rightUnit M.unit := by
  apply M.unit_right_faithful
  rw [← triangle_coherence, ← leftUnit_path_eq, (M.triangle M.unit M.unit).toEq]

/-- The inverse unitors agree at the unit object too. -/
theorem unitors_agree_at_unit (M : MonoidalPathCategory.{u, v} Obj) :
    M.leftUnitInv M.unit = M.rightUnitInv M.unit := by
  apply M.cancel_right (M.leftUnit_hom_inv M.unit).toEq
  rw [(M.leftUnit_inv_hom _).toEq, unit_coherence, (M.rightUnit_inv_hom _).toEq]

/-- The interchange law for whiskerings: `(f ⊗ b) ≫ (a' ⊗ g) = (a ⊗ g) ≫ (f ⊗ b')`. -/
theorem interchange_law (M : MonoidalPathCategory.{u, v} Obj) {a a' b b' : Obj}
    (f : M.Hom a a') (g : M.Hom b b') :
    M.comp (M.tensorHom f (M.id b)) (M.tensorHom (M.id a') g) =
      M.comp (M.tensorHom (M.id a) g) (M.tensorHom f (M.id b')) := by
  rw [← (M.tensor_comp _ _ _ _).toEq, ← (M.tensor_comp _ _ _ _).toEq, (M.comp_id _).toEq,
    (M.id_comp _).toEq, (M.id_comp _).toEq, (M.comp_id _).toEq]

/-- The inverse right unitor is natural. -/
theorem unitor_natural (M : MonoidalPathCategory.{u, v} Obj) {a b : Obj} (f : M.Hom a b) :
    M.comp f (M.rightUnitInv b) =
      M.comp (M.rightUnitInv a) (M.tensorHom f (M.id M.unit)) := by
  apply M.cancel_right (M.rightUnit_hom_inv b).toEq
  rw [M.comp_assoc_eq, M.comp_assoc_eq, (M.rightUnit_inv_hom b).toEq, (M.comp_id f).toEq,
    (M.rightUnit_natural f).toEq, ← M.comp_assoc_eq, (M.rightUnit_inv_hom a).toEq,
    (M.id_comp f).toEq]

/-! ### Braidings and symmetries -/

/-- A braiding on a monoidal category (Joyal--Street): a natural isomorphism
`a ⊗ b ⟶ b ⊗ a` satisfying both hexagon axioms. -/
structure BraidingLaws (M : MonoidalPathCategory.{u, v} Obj) where
  braid : (a b : Obj) → M.Hom (M.tensor a b) (M.tensor b a)
  braidInv : (a b : Obj) → M.Hom (M.tensor b a) (M.tensor a b)
  braid_hom_inv : ∀ a b, Path (M.comp (braid a b) (braidInv a b)) (M.id _)
  braid_inv_hom : ∀ a b, Path (M.comp (braidInv a b) (braid a b)) (M.id _)
  natural : ∀ {a a' b b' : Obj} (f : M.Hom a a') (g : M.Hom b b'),
    Path (M.comp (M.tensorHom f g) (braid a' b')) (M.comp (braid a b) (M.tensorHom g f))
  hexagon : ∀ a b c : Obj,
    Path (M.comp (M.assoc a b c) (M.comp (braid a (M.tensor b c)) (M.assoc b c a)))
      (M.comp (M.tensorHom (braid a b) (M.id c))
        (M.comp (M.assoc b a c) (M.tensorHom (M.id b) (braid a c))))
  hexagonInv : ∀ a b c : Obj,
    Path (M.comp (M.assocInv a b c) (M.comp (braid (M.tensor a b) c) (M.assocInv c a b)))
      (M.comp (M.tensorHom (M.id a) (braid b c))
        (M.comp (M.assocInv a c b) (M.tensorHom (braid a c) (M.id b))))

/-- A braiding is a symmetry when going past and back is the identity. -/
def BraidingLaws.IsSymmetric {M : MonoidalPathCategory.{u, v} Obj} (B : BraidingLaws M) : Prop :=
  ∀ a b, M.comp (B.braid a b) (B.braid b a) = M.id (M.tensor a b)

/-- The inverse of a braiding is natural. -/
theorem braid_naturality {M : MonoidalPathCategory.{u, v} Obj} (B : BraidingLaws M)
    {a a' b b' : Obj} (f : M.Hom a a') (g : M.Hom b b') :
    M.comp (M.tensorHom g f) (B.braidInv a' b') =
      M.comp (B.braidInv a b) (M.tensorHom f g) := by
  apply M.cancel_right (B.braid_hom_inv a' b').toEq
  rw [M.comp_assoc_eq, M.comp_assoc_eq, (B.braid_inv_hom a' b').toEq, (M.comp_id _).toEq,
    (B.natural f g).toEq, ← M.comp_assoc_eq, (B.braid_inv_hom a b).toEq, (M.id_comp _).toEq]

/-- In a symmetric monoidal category the inverse of `c_{a,b}` is `c_{b,a}`.  This
needs the symmetry hypothesis; it is not true of every braiding. -/
theorem braid_self_inverse {M : MonoidalPathCategory.{u, v} Obj} (B : BraidingLaws M)
    (hB : B.IsSymmetric) (a b : Obj) : B.braidInv a b = B.braid b a := by
  apply M.cancel_left (B.braid_inv_hom a b).toEq
  rw [(B.braid_hom_inv a b).toEq, hB]

/-- The **Yang--Baxter hexagon**: the two ways of reversing three objects with
adjacent swaps, `(a ⊗ b) ⊗ c ⟶ c ⊗ (b ⊗ a)`, agree in every braided monoidal
category (Joyal--Street, *Braided tensor categories*).  It follows from the first
hexagon axiom and naturality. -/
theorem hexagon_coherence {M : MonoidalPathCategory.{u, v} Obj} (B : BraidingLaws M)
    (a b c : Obj) :
    M.comp (M.tensorHom (B.braid a b) (M.id c))
        (M.comp (M.assoc b a c)
          (M.comp (M.tensorHom (M.id b) (B.braid a c))
            (M.comp (M.assocInv b c a)
              (M.comp (M.tensorHom (B.braid b c) (M.id a)) (M.assoc c b a))))) =
      M.comp (M.assoc a b c)
        (M.comp (M.tensorHom (M.id a) (B.braid b c))
          (M.comp (M.assocInv a c b)
            (M.comp (M.tensorHom (B.braid a c) (M.id b))
              (M.comp (M.assoc c a b) (M.tensorHom (M.id c) (B.braid a b)))))) := by
  have h₁ := (B.hexagon a b c).toEq
  have h₂ := (B.hexagon a c b).toEq
  have n := (B.natural (M.id a) (B.braid b c)).toEq
  rw [← h₂, ← M.comp_assoc_eq (M.assocInv a c b), (M.assoc_inv_hom _ _ _).toEq,
    (M.id_comp _).toEq, ← M.comp_assoc_eq (M.tensorHom (M.id a) (B.braid b c)), n,
    ← M.comp_assoc_eq (M.assoc b a c), ← M.comp_assoc_eq (M.tensorHom (B.braid a b) (M.id c)),
    ← h₁]
  simp only [M.comp_assoc_eq]
  rw [← M.comp_assoc_eq (M.assoc b c a), (M.assoc_hom_inv _ _ _).toEq, (M.id_comp _).toEq]

/-- For a symmetry the second hexagon follows from the first.  So a symmetric
monoidal category needs one hexagon axiom.  At the level of categories a syllepsis
is the equation `c_{a,b} ≫ c_{b,a} = id`, the hypothesis `symm`; there are no
2-cells here. -/
theorem syllepsis_coherence (M : MonoidalPathCategory.{u, v} Obj)
    (σ : (a b : Obj) → M.Hom (M.tensor a b) (M.tensor b a))
    (symm : ∀ a b, M.comp (σ a b) (σ b a) = M.id (M.tensor a b))
    (hexagon : ∀ a b c : Obj,
      M.comp (M.assoc a b c) (M.comp (σ a (M.tensor b c)) (M.assoc b c a)) =
        M.comp (M.tensorHom (σ a b) (M.id c))
          (M.comp (M.assoc b a c) (M.tensorHom (M.id b) (σ a c))))
    (a b c : Obj) :
    M.comp (M.assocInv a b c) (M.comp (σ (M.tensor a b) c) (M.assocInv c a b)) =
      M.comp (M.tensorHom (M.id a) (σ b c))
        (M.comp (M.assocInv a c b) (M.tensorHom (σ a c) (M.id b))) := by
  have back : M.comp
      (M.comp (M.assocInv a b c) (M.comp (σ (M.tensor a b) c) (M.assocInv c a b)))
      (M.comp (M.assoc c a b) (M.comp (σ c (M.tensor a b)) (M.assoc a b c))) = M.id _ := by
    simp only [M.comp_assoc_eq]
    rw [← M.comp_assoc_eq (M.assocInv c a b), (M.assoc_inv_hom _ _ _).toEq, (M.id_comp _).toEq,
      ← M.comp_assoc_eq (σ (M.tensor a b) c), symm, (M.id_comp _).toEq,
      (M.assoc_inv_hom _ _ _).toEq]
  have e₁ : M.comp (M.tensorHom (M.id a) (σ c b)) (M.tensorHom (M.id a) (σ b c)) = M.id _ := by
    rw [← M.left_whisker_comp, symm, (M.tensor_id _ _).toEq]
  have e₂ : M.comp (M.tensorHom (σ c a) (M.id b)) (M.tensorHom (σ a c) (M.id b)) = M.id _ := by
    rw [← M.right_whisker_comp, symm, (M.tensor_id _ _).toEq]
  have forth : M.comp
      (M.comp (M.assoc c a b) (M.comp (σ c (M.tensor a b)) (M.assoc a b c)))
      (M.comp (M.tensorHom (M.id a) (σ b c))
        (M.comp (M.assocInv a c b) (M.tensorHom (σ a c) (M.id b)))) = M.id _ := by
    rw [hexagon c a b]
    simp only [M.comp_assoc_eq]
    rw [← M.comp_assoc_eq (M.tensorHom (M.id a) (σ c b)), e₁, (M.id_comp _).toEq,
      ← M.comp_assoc_eq (M.assoc a c b), (M.assoc_hom_inv _ _ _).toEq, (M.id_comp _).toEq, e₂]
  rw [← (M.comp_id (M.comp (M.assocInv a b c) _)).toEq, ← forth, ← M.comp_assoc_eq, back,
    (M.id_comp _).toEq]

/-- In a symmetric monoidal category, moving `a` past `b ⊗ c` in one go and back
past `c` and then `b` is the identity.  An equation between morphisms: there are no
higher cells here. -/
theorem higher_syllepsis {M : MonoidalPathCategory.{u, v} Obj} (B : BraidingLaws M)
    (hB : B.IsSymmetric) (a b c : Obj) :
    M.comp (M.assoc a b c)
        (M.comp (B.braid a (M.tensor b c))
          (M.comp (M.assoc b c a)
            (M.comp (M.tensorHom (M.id b) (B.braid c a))
              (M.comp (M.assocInv b a c) (M.tensorHom (B.braid b a) (M.id c)))))) =
      M.id (M.tensor (M.tensor a b) c) := by
  have e₁ : M.comp (M.tensorHom (M.id b) (B.braid a c)) (M.tensorHom (M.id b) (B.braid c a)) =
      M.id _ := by
    rw [← M.left_whisker_comp, hB, (M.tensor_id _ _).toEq]
  have e₂ : M.comp (M.tensorHom (B.braid a b) (M.id c)) (M.tensorHom (B.braid b a) (M.id c)) =
      M.id _ := by
    rw [← M.right_whisker_comp, hB, (M.tensor_id _ _).toEq]
  rw [← M.comp_assoc_eq (B.braid a (M.tensor b c)), ← M.comp_assoc_eq (M.assoc a b c),
    (B.hexagon a b c).toEq]
  simp only [M.comp_assoc_eq]
  rw [← M.comp_assoc_eq (M.tensorHom (M.id b) (B.braid a c)), e₁, (M.id_comp _).toEq,
    ← M.comp_assoc_eq (M.assoc b a c), (M.assoc_hom_inv _ _ _).toEq, (M.id_comp _).toEq, e₂]

/-! ### Words and strictification -/

/-- The right-bracketed tensor product of a word of objects. -/
def wordTensor (M : MonoidalPathCategory.{u, v} Obj) : List Obj → Obj
  | [] => M.unit
  | x :: xs => M.tensor x (wordTensor M xs)

/-- The comparison `X_xs ⊗ X_ys ⟶ X_{xs ++ ys}` between the tensor of two words and
their concatenation, built from associators and one left unitor. -/
def wordComparison (M : MonoidalPathCategory.{u, v} Obj) : (xs ys : List Obj) →
    M.Hom (M.tensor (wordTensor M xs) (wordTensor M ys)) (wordTensor M (xs ++ ys))
  | [], ys => M.leftUnit (wordTensor M ys)
  | x :: xs, ys => M.comp (M.assoc x (wordTensor M xs) (wordTensor M ys))
      (M.tensorHom (M.id x) (wordComparison M xs ys))

/-- The inverse of `wordComparison`. -/
def wordComparisonInv (M : MonoidalPathCategory.{u, v} Obj) : (xs ys : List Obj) →
    M.Hom (wordTensor M (xs ++ ys)) (M.tensor (wordTensor M xs) (wordTensor M ys))
  | [], ys => M.leftUnitInv (wordTensor M ys)
  | x :: xs, ys => M.comp (M.tensorHom (M.id x) (wordComparisonInv M xs ys))
      (M.assocInv x (wordTensor M xs) (wordTensor M ys))

/-- `wordComparison` is an isomorphism, first half. -/
theorem wordComparison_hom_inv (M : MonoidalPathCategory.{u, v} Obj) (xs ys : List Obj) :
    M.comp (wordComparison M xs ys) (wordComparisonInv M xs ys) = M.id _ := by
  induction xs with
  | nil => exact (M.leftUnit_hom_inv _).toEq
  | cons x xs ih =>
      exact M.comp_comp_inv (M.assoc_hom_inv _ _ _).toEq
        (show M.comp (M.tensorHom (M.id x) (wordComparison M xs ys))
            (M.tensorHom (M.id x) (wordComparisonInv M xs ys)) = M.id _ by
          rw [← M.left_whisker_comp, ih, (M.tensor_id _ _).toEq])

/-- `wordComparison` is an isomorphism, second half. -/
theorem wordComparison_inv_hom (M : MonoidalPathCategory.{u, v} Obj) (xs ys : List Obj) :
    M.comp (wordComparisonInv M xs ys) (wordComparison M xs ys) = M.id _ := by
  induction xs with
  | nil => exact (M.leftUnit_inv_hom _).toEq
  | cons x xs ih =>
      exact M.comp_comp_inv
        (show M.comp (M.tensorHom (M.id x) (wordComparisonInv M xs ys))
            (M.tensorHom (M.id x) (wordComparison M xs ys)) = M.id _ by
          rw [← M.left_whisker_comp, ih, (M.tensor_id _ _).toEq])
        (M.assoc_inv_hom _ _ _).toEq

/-- The identity morphism along an equality of objects. -/
def idOfEq (M : MonoidalPathCategory.{u, v} Obj) {a b : Obj} (h : a = b) : M.Hom a b :=
  h ▸ M.id a

/-- Whiskering an identity along an equality is an identity along an equality. -/
theorem idOfEq_whisker (M : MonoidalPathCategory.{u, v} Obj) (x : Obj) {a b : Obj} (h : a = b) :
    M.tensorHom (M.id x) (idOfEq M h) = idOfEq M (_root_.congrArg (M.tensor x) h) := by
  cases h
  exact (M.tensor_id x a).toEq

/-- **The coherence step of Mac Lane's strictification.**  Words of objects have a
strictly associative product, concatenation.  This theorem says that the comparison
isomorphisms from words to their tensor products carry the associator of `M` to
that strict associativity: reassociating before or after comparing gives the same
morphism.  It is the associativity axiom of the monoidal functor from words to `M`.

The remaining bookkeeping of the strictification theorem, a category of words
monoidally equivalent to `M`, is not built here. -/
theorem strictification_witness (M : MonoidalPathCategory.{u, v} Obj) (xs ys zs : List Obj) :
    M.comp (M.tensorHom (wordComparison M xs ys) (M.id (wordTensor M zs)))
        (M.comp (wordComparison M (xs ++ ys) zs)
          (idOfEq M (_root_.congrArg (wordTensor M) (List.append_assoc xs ys zs)))) =
      M.comp (M.assoc (wordTensor M xs) (wordTensor M ys) (wordTensor M zs))
        (M.comp (M.tensorHom (M.id (wordTensor M xs)) (wordComparison M ys zs))
          (wordComparison M xs (ys ++ zs))) := by
  induction xs with
  | nil =>
      have h : M.comp (wordComparison M ys zs)
          (idOfEq M (rfl : wordTensor M (ys ++ zs) = _)) = wordComparison M ys zs :=
        (M.comp_id _).toEq
      change M.comp (M.tensorHom (M.leftUnit (wordTensor M ys)) (M.id (wordTensor M zs)))
        (M.comp (wordComparison M ys zs)
          (idOfEq M (rfl : wordTensor M (ys ++ zs) = _))) =
        M.comp (M.assoc M.unit (wordTensor M ys) (wordTensor M zs))
          (M.comp (M.tensorHom (M.id M.unit) (wordComparison M ys zs))
            (M.leftUnit (wordTensor M (ys ++ zs))))
      rw [h, (M.leftUnit_natural (wordComparison M ys zs)).toEq, ← M.comp_assoc_eq,
        triangle_coherence]
  | cons x xs ih =>
      have cast_eq : idOfEq M (_root_.congrArg (wordTensor M)
            (List.append_assoc (x :: xs) ys zs)) =
          M.tensorHom (M.id x)
            (idOfEq M (_root_.congrArg (wordTensor M) (List.append_assoc xs ys zs))) :=
        (idOfEq_whisker M x _).symm
      have p := (M.pentagon x (wordTensor M xs) (wordTensor M ys) (wordTensor M zs)).toEq
      have n₁ := (M.assoc_natural (M.id x) (wordComparison M xs ys)
        (M.id (wordTensor M zs))).toEq
      have n₂ := (M.assoc_natural (M.id x) (M.id (wordTensor M xs))
        (wordComparison M ys zs)).toEq
      rw [(M.tensor_id _ _).toEq] at n₂
      rw [cast_eq]
      change M.comp (M.tensorHom (M.comp (M.assoc x (wordTensor M xs) (wordTensor M ys))
          (M.tensorHom (M.id x) (wordComparison M xs ys))) (M.id (wordTensor M zs)))
        (M.comp (M.comp (M.assoc x (wordTensor M (xs ++ ys)) (wordTensor M zs))
          (M.tensorHom (M.id x) (wordComparison M (xs ++ ys) zs))) _) =
        M.comp (M.assoc (M.tensor x (wordTensor M xs)) (wordTensor M ys) (wordTensor M zs))
          (M.comp (M.tensorHom (M.id (M.tensor x (wordTensor M xs))) (wordComparison M ys zs))
            (M.comp (M.assoc x (wordTensor M xs) (wordTensor M (ys ++ zs)))
              (M.tensorHom (M.id x) (wordComparison M xs (ys ++ zs)))))
      rw [M.right_whisker_comp, M.comp_assoc_eq, M.comp_assoc_eq,
        ← M.comp_assoc_eq (M.tensorHom (M.tensorHom (M.id x) _) _), n₁, M.comp_assoc_eq,
        ← M.left_whisker_comp, ← M.left_whisker_comp, ih, M.left_whisker_comp,
        M.left_whisker_comp, ← M.comp_assoc_eq (M.assoc x _ _), ← M.comp_assoc_eq, p,
        ← M.comp_assoc_eq (M.tensorHom (M.id (M.tensor x (wordTensor M xs))) _), n₂]
      simp only [M.comp_assoc_eq]

/-! ### A nontrivial model, and a swap that is not a braiding -/

/-- Types and functions with the cartesian product: a monoidal category whose
morphisms are not determined by their ends. -/
noncomputable def typeMonoidal : MonoidalPathCategory.{1, 0} Type where
  Hom X Y := X → Y
  id _ := fun x => x
  comp f g := fun x => g (f x)
  id_comp _ := Path.refl _
  comp_id _ := Path.refl _
  comp_assoc _ _ _ := Path.refl _
  tensor X Y := X × Y
  unit := Unit
  tensorHom f g := fun p => (f p.1, g p.2)
  tensor_id _ _ := Path.refl _
  tensor_comp _ _ _ _ := Path.refl _
  assoc _ _ _ := fun p => (p.1.1, (p.1.2, p.2))
  assocInv _ _ _ := fun p => ((p.1, p.2.1), p.2.2)
  assoc_hom_inv _ _ _ := Path.refl _
  assoc_inv_hom _ _ _ := Path.refl _
  leftUnit _ := fun p => p.2
  leftUnitInv _ := fun x => ((), x)
  leftUnit_hom_inv _ := Path.refl _
  leftUnit_inv_hom _ := Path.refl _
  rightUnit _ := fun p => p.1
  rightUnitInv _ := fun x => (x, ())
  rightUnit_hom_inv _ := Path.refl _
  rightUnit_inv_hom _ := Path.refl _
  assoc_natural _ _ _ := Path.refl _
  leftUnit_natural _ := Path.refl _
  rightUnit_natural _ := Path.refl _
  pentagon _ _ _ _ := Path.refl _
  triangle _ _ := Path.refl _

/-- Swapping the two components is a braiding on `typeMonoidal`. -/
noncomputable def typeBraiding : BraidingLaws typeMonoidal where
  braid _ _ := fun p => (p.2, p.1)
  braidInv _ _ := fun p => (p.2, p.1)
  braid_hom_inv _ _ := Path.refl _
  braid_inv_hom _ _ := Path.refl _
  natural _ _ := Path.refl _
  hexagon _ _ _ := Path.refl _
  hexagonInv _ _ _ := Path.refl _

/-- The swap is a symmetry. -/
theorem typeBraiding_isSymmetric : typeBraiding.IsSymmetric := fun _ _ => rfl

/-- The swap on `Bool × Bool` is not the identity, so `typeBraiding` is a nontrivial
example. -/
theorem typeBraiding_ne_id : typeBraiding.braid Bool Bool ≠ typeMonoidal.id (Bool × Bool) := by
  intro h
  have := congrFun h (true, false)
  exact absurd (_root_.congrArg Prod.fst this) (by simp [typeBraiding, typeMonoidal])

/-- One object whose morphisms are the two signs, with `false` for `+1`, `true` for
`-1`, and multiplication (`xor`) as both composition and tensor. -/
noncomputable def signMonoidal : MonoidalPathCategory.{0, 0} Unit where
  Hom _ _ := Bool
  id _ := false
  comp f g := f.xor g
  id_comp f := Path.stepChain (by cases f <;> rfl)
  comp_id f := Path.stepChain (by cases f <;> rfl)
  comp_assoc f g h := Path.stepChain (by cases f <;> cases g <;> cases h <;> rfl)
  tensor _ _ := ()
  unit := ()
  tensorHom f g := f.xor g
  tensor_id _ _ := Path.refl _
  tensor_comp f f' g g' :=
    Path.stepChain (by cases f <;> cases f' <;> cases g <;> cases g' <;> rfl)
  assoc _ _ _ := false
  assocInv _ _ _ := false
  assoc_hom_inv _ _ _ := Path.refl _
  assoc_inv_hom _ _ _ := Path.refl _
  leftUnit _ := false
  leftUnitInv _ := false
  leftUnit_hom_inv _ := Path.refl _
  leftUnit_inv_hom _ := Path.refl _
  rightUnit _ := false
  rightUnitInv _ := false
  rightUnit_hom_inv _ := Path.refl _
  rightUnit_inv_hom _ := Path.refl _
  assoc_natural f g h := Path.stepChain (by cases f <;> cases g <;> cases h <;> rfl)
  leftUnit_natural f := Path.stepChain (by cases f <;> rfl)
  rightUnit_natural f := Path.stepChain (by cases f <;> rfl)
  pentagon _ _ _ _ := Path.refl _
  triangle _ _ := Path.refl _

/-- The only braiding on `signMonoidal` is `+1`: the first hexagon reads `s = s · s`.
So a family of invertible swaps, such as the constant `-1`, need not be a braiding. -/
theorem signMonoidal_braid_eq_false (B : BraidingLaws signMonoidal) :
    B.braid () () = false := by
  have h : Bool.xor false (Bool.xor (B.braid () ()) false) =
      Bool.xor (Bool.xor (B.braid () ()) false)
        (Bool.xor false (Bool.xor false (B.braid () ()))) := (B.hexagon () () ()).toEq
  revert h
  generalize (B.braid () () : Bool) = s
  cases s
  · intro _; rfl
  · intro h; exact Bool.noConfusion h

/-- The constant swap `-1` on `signMonoidal` is natural and its own inverse.  By
`signMonoidal_braid_eq_false` it still is not a braiding: the hexagon is what
rejects it. -/
theorem signMonoidal_minus_natural_symmetric :
    let s : signMonoidal.Hom (signMonoidal.tensor () ()) (signMonoidal.tensor () ()) := true
    (∀ f g : signMonoidal.Hom () (),
      signMonoidal.comp (signMonoidal.tensorHom f g) s =
        signMonoidal.comp s (signMonoidal.tensorHom g f)) ∧
      signMonoidal.comp s s = signMonoidal.id (signMonoidal.tensor () ()) := by
  have h : (∀ f g : Bool, (f.xor g).xor true = Bool.xor true (g.xor f)) ∧
      Bool.xor true true = false := by decide
  exact h

/-! ## Part II. A tensor product on the elements of a type -/

variable {A : Type u} {B : Type v}

/-! ## 1. Path data for a tensor product -/

/-- A binary operation and a chosen element.  No law is required. -/
structure MonoidalData (A : Type u) where
  tensor : A → A → A
  unit : A

/-- Paths reassociating a tensor product and removing its unit.  The pentagon and the
triangle are not fields: between elements of a type they hold for any such paths.
`MonoidalPathCategory` is the notion in which they are conditions. -/
structure CoherenceWitness (A : Type u) (M : MonoidalData A) where
  assoc : (a b c : A) → Path (M.tensor (M.tensor a b) c) (M.tensor a (M.tensor b c))
  leftUnit : (a : A) → Path (M.tensor M.unit a) a
  rightUnit : (a : A) → Path (M.tensor a M.unit) a

/-- A path, an expanded version of it, and an `RwEq` between the two, with some trace
data.  Such an `RwEq` exists for any two parallel paths, so this records one chosen
rewrite and is not evidence for a coherence law. -/
structure CoherencePathCertificate {x y : A} where
  level : Nat
  base : Path x y
  expanded : Path x y
  normalization : RwEq expanded base
  compositeTrace : Path x y
  compositeTraceLength : Nat

/-- Expand by a left identity and record the canonical contraction witness. -/
noncomputable def refl_left_certificate {x y : A} (level : Nat) (p : Path x y) :
    CoherencePathCertificate (A := A) (x := x) (y := y) where
  level := level
  base := p
  expanded := Path.trans (Path.refl x) p
  normalization := rweq_cmpA_refl_left p
  compositeTrace := Path.trans (Path.trans (Path.refl x) p) (Path.refl y)
  compositeTraceLength := (Path.trans (Path.trans (Path.refl x) p) (Path.refl y)).steps.length

/-- Expand by a right identity and record the canonical contraction witness. -/
noncomputable def refl_right_certificate {x y : A} (level : Nat) (p : Path x y) :
    CoherencePathCertificate (A := A) (x := x) (y := y) where
  level := level
  base := p
  expanded := Path.trans p (Path.refl y)
  normalization := rweq_cmpA_refl_right p
  compositeTrace := Path.trans (Path.refl x) (Path.trans p (Path.refl y))
  compositeTraceLength := (Path.trans (Path.refl x) (Path.trans p (Path.refl y))).steps.length

/-- `refl_left_certificate` for a left unitor path. -/
noncomputable def left_unit_certificate {M : MonoidalData A} (C : CoherenceWitness A M) (a : A) :
    CoherencePathCertificate (A := A) (x := M.tensor M.unit a) (y := a) :=
  refl_left_certificate (A := A) 2 (C.leftUnit a)

/-- `refl_right_certificate` for a right unitor path. -/
noncomputable def right_unit_certificate {M : MonoidalData A} (C : CoherenceWitness A M) (a : A) :
    CoherencePathCertificate (A := A) (x := M.tensor a M.unit) (y := a) :=
  refl_right_certificate (A := A) 2 (C.rightUnit a)

/-- `refl_left_certificate` for the two-step pentagon route.  It does not compare the
two routes. -/
noncomputable def pentagon_route_certificate {M : MonoidalData A} (C : CoherenceWitness A M)
    (a b c d : A) :
    CoherencePathCertificate (A := A)
      (x := M.tensor (M.tensor (M.tensor a b) c) d)
      (y := M.tensor a (M.tensor b (M.tensor c d))) :=
  refl_left_certificate (A := A) 3
    (Path.trans (C.assoc (M.tensor a b) c d)
      (C.assoc a b (M.tensor c d)))

/-- `refl_right_certificate` for the one-step path of an assumed equality `h`.  It
does not compare the two triangle routes. -/
noncomputable def triangle_route_certificate {M : MonoidalData A} (C : CoherenceWitness A M)
    (a b : A) (h : M.tensor a (M.tensor M.unit b) = M.tensor a b) :
    CoherencePathCertificate (A := A)
      (x := M.tensor a (M.tensor M.unit b))
      (y := M.tensor a b) :=
  refl_right_certificate (A := A) 3 (Path.stepChain h)

/-- `refl_left_certificate` for the left unitor path at the unit. -/
noncomputable def unit_object_certificate {M : MonoidalData A} (C : CoherenceWitness A M) :
    CoherencePathCertificate (A := A) (x := M.tensor M.unit M.unit) (y := M.unit) :=
  refl_left_certificate (A := A) 4 (C.leftUnit M.unit)

/-- The associator path at the unit, three times.  It need not be reflexive. -/
noncomputable def assoc_refl_triple (M : MonoidalData A) (C : CoherenceWitness A M) :
    Path (M.tensor (M.tensor M.unit M.unit) M.unit) (M.tensor M.unit (M.tensor M.unit M.unit)) :=
  C.assoc M.unit M.unit M.unit

/-- Whiskering on the left: the one-step path `a ⊗ b → a ⊗ c`. -/
noncomputable def whisker_left {M : MonoidalData A} (a : A) {b c : A}
    (p : Path b c) : Path (M.tensor a b) (M.tensor a c) :=
  Path.stepChain (_root_.congrArg (M.tensor a) p.proof)

/-- Whiskering on the right: the one-step path `a ⊗ c → b ⊗ c`. -/
noncomputable def whisker_right {M : MonoidalData A} {a b : A}
    (p : Path a b) (c : A) : Path (M.tensor a c) (M.tensor b c) :=
  Path.stepChain (_root_.congrArg (fun x => M.tensor x c) p.proof)

/-! ## 2. The routes of the pentagon

The law that compares two routes is `pentagon_coherence` in Part I. -/

/-- The short route of the pentagon: two associators. -/
noncomputable def pentagon_lhs (M : MonoidalData A) (C : CoherenceWitness A M) (a b c d : A) :
    Path (M.tensor (M.tensor (M.tensor a b) c) d) (M.tensor a (M.tensor b (M.tensor c d))) :=
  Path.trans (C.assoc (M.tensor a b) c d)
    (C.assoc a b (M.tensor c d))

/-- First step of the long route of the pentagon: the associator `α_{a,b,c}`
whiskered by `d`. -/
noncomputable def pentagon_rhs_step1 (M : MonoidalData A) (C : CoherenceWitness A M)
    (a b c d : A) :
    Path (M.tensor (M.tensor (M.tensor a b) c) d) (M.tensor (M.tensor a (M.tensor b c)) d) :=
  whisker_right (C.assoc a b c) d

/-- The long route of the pentagon: three associators, two of them whiskered. -/
noncomputable def pentagon_rhs (M : MonoidalData A) (C : CoherenceWitness A M) (a b c d : A) :
    Path (M.tensor (M.tensor (M.tensor a b) c) d) (M.tensor a (M.tensor b (M.tensor c d))) :=
  Path.trans (pentagon_rhs_step1 M C a b c d)
    (Path.trans (C.assoc a (M.tensor b c) d) (whisker_left a (C.assoc b c d)))

/-! ## 3. The routes of the triangle

The law that compares two routes is the field `MonoidalPathCategory.triangle`, and
Kelly's version is `triangle_coherence`, both in Part I. -/

/-- The direct route `a ⊗ (I ⊗ b) → a ⊗ b`: the left unitor of `b`, whiskered by `a`. -/
noncomputable def triangle_lhs (M : MonoidalData A) (C : CoherenceWitness A M) (a b : A) :
    Path (M.tensor a (M.tensor M.unit b)) (M.tensor a b) :=
  whisker_left a (C.leftUnit b)

/-- The route through `(a ⊗ I) ⊗ b`: the inverse associator, then the right unitor of
`a` whiskered by `b`. -/
noncomputable def triangle_rhs (M : MonoidalData A) (C : CoherenceWitness A M) (a b : A) :
    Path (M.tensor a (M.tensor M.unit b)) (M.tensor a b) :=
  Path.trans (Path.symm (C.assoc a M.unit b)) (whisker_right (C.rightUnit a) b)

/-! ## 4. Removing units -/

/-- A path `I ⊗ (I ⊗ a) → I ⊗ a` with an empty trace and the proof of the left unitor. -/
noncomputable def unit_chain (M : MonoidalData A) (C : CoherenceWitness A M) (a : A) :
    Path (M.tensor M.unit (M.tensor M.unit a)) (M.tensor M.unit a) :=
  Path.mk [] (by exact (C.leftUnit (M.tensor M.unit a)).proof)

/-- Remove two units: `unit_chain`, then the left unitor of `a`. -/
noncomputable def double_unit_elim (M : MonoidalData A) (C : CoherenceWitness A M) (a : A) :
    Path (M.tensor M.unit (M.tensor M.unit a)) a :=
  Path.trans (unit_chain M C a) (C.leftUnit a)

/-- The trace of `double_unit_elim` is the concatenation of the two traces. -/
theorem double_unit_elim_steps (M : MonoidalData A) (C : CoherenceWitness A M) (a : A) :
    (double_unit_elim M C a).steps = (unit_chain M C a).steps ++ (C.leftUnit a).steps :=
  rfl

/-! ## 5. Associativity of path composition

These are equalities of paths, traces included. -/

/-- Trans assoc for 5-fold composition. -/
theorem trans_assoc5 {a b c d e f : A}
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) (t : Path e f) :
    Path.trans (Path.trans (Path.trans (Path.trans p q) r) s) t =
    Path.trans p (Path.trans q (Path.trans r (Path.trans s t))) := by
  simp [Path.trans, List.append_assoc]

/-- Trans assoc for 6-fold composition. -/
theorem trans_assoc6 {a b c d e f g : A}
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) (t : Path e f) (u : Path f g) :
    Path.trans (Path.trans (Path.trans (Path.trans (Path.trans p q) r) s) t) u =
    Path.trans p (Path.trans q (Path.trans r (Path.trans s (Path.trans t u)))) := by
  simp [Path.trans, List.append_assoc]

/-- Trans assoc for 7-fold composition. -/
theorem trans_assoc7 {a b c d e f g h : A}
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) (t : Path e f)
    (u : Path f g) (v : Path g h) :
    Path.trans (Path.trans (Path.trans (Path.trans (Path.trans (Path.trans p q) r) s) t) u) v =
    Path.trans p (Path.trans q (Path.trans r (Path.trans s (Path.trans t (Path.trans u v))))) := by
  simp [Path.trans, List.append_assoc]

/-- Proof irrelevance: two proofs of the same equality are equal. -/
theorem assoc_proof_irrelevance {a b : A} (h₁ h₂ : a = b) : h₁ = h₂ :=
  Subsingleton.elim h₁ h₂

/-! ## 6. Swap paths -/

/-- A path from `a ⊗ b` to `b ⊗ a` for each pair.  Only the swap is recorded: neither
naturality nor the hexagons are fields.  `BraidingLaws` in Part I is the braiding of a
monoidal category, with all of them. -/
structure BraidingData (A : Type u) (M : MonoidalData A) where
  braid : (a b : A) → Path (M.tensor a b) (M.tensor b a)

/-- The trace of a double swap is the concatenation of the two traces. -/
theorem braid_steps_concat {M : MonoidalData A} (B : BraidingData A M) (a b : A) :
    (Path.trans (B.braid a b) (B.braid b a)).steps =
    (B.braid a b).steps ++ (B.braid b a).steps :=
  rfl

/-- The route `(a ⊗ b) ⊗ c → b ⊗ (a ⊗ c)` that opens one side of the hexagon: swap `a`
and `b`, then reassociate. -/
noncomputable def hexagon_lhs {M : MonoidalData A} (C : CoherenceWitness A M)
    (B : BraidingData A M) (a b c : A) :
    Path (M.tensor (M.tensor a b) c) (M.tensor b (M.tensor a c)) :=
  Path.trans (whisker_right (B.braid a b) c) (C.assoc b a c)

/-! ## 7. Proofs carried by paths -/

/-- A double swap carries the proof `rfl`, by proof irrelevance.  This holds for every
`BraidingData`, so it does not say that the swap is a symmetry; see
`BraidingLaws.IsSymmetric`. -/
theorem symmetric_braid_proof {M : MonoidalData A} (B : BraidingData A M) (a b : A) :
    (Path.trans (B.braid a b) (B.braid b a)).proof = (Path.refl (M.tensor a b)).proof := by
  simp [Path.trans, Path.refl]

/-- Two paths with the same ends carry the same proof, by proof irrelevance. -/
theorem path_proof_unique {a b : A} (p q : Path a b) : p.proof = q.proof :=
  Subsingleton.elim _ _

/-! ## 8. A path from an assumed equality -/

/-- The one-step path of the assumed equality `h`.  Despite the name it does not
mention the associator; naturality of the associator is the field
`MonoidalPathCategory.assoc_natural`. -/
noncomputable def assoc_natural {M : MonoidalData A} (C : CoherenceWitness A M)
    (f : A → A) (a b c : A)
    (h : M.tensor (M.tensor (f a) (f b)) (f c) = M.tensor (f (M.tensor a b)) (f c)) :
    Path (M.tensor (M.tensor (f a) (f b)) (f c)) (M.tensor (f (M.tensor a b)) (f c)) :=
  Path.stepChain h

/-! ## 9. Whiskering and horizontal composition -/

/-- `whisker_left` of a reflexive path carries the proof `rfl`. -/
theorem whisker_left_refl_proof {M : MonoidalData A} (a b : A) :
    (whisker_left (M := M) a (Path.refl b)).proof = rfl :=
  Subsingleton.elim _ _

/-- `whisker_right` of a reflexive path carries the proof `rfl`. -/
theorem whisker_right_refl_proof {M : MonoidalData A} (a b : A) :
    (whisker_right (M := M) (Path.refl a) b).proof = rfl :=
  Subsingleton.elim _ _

/-- Tensor of two paths: whisker on the right, then on the left. -/
noncomputable def horizontal_comp {M : MonoidalData A} {a b c d : A}
    (p : Path a b) (q : Path c d) : Path (M.tensor a c) (M.tensor b d) :=
  Path.trans (whisker_right p c) (whisker_left b q)

/-- Both paths carry the same proof, by proof irrelevance; their traces differ. -/
theorem horizontal_comp_refl_left {M : MonoidalData A} {a b : A} (p : Path a b) :
    (horizontal_comp (M := M) (Path.refl a) p).proof =
    (whisker_left (M := M) a p).proof :=
  Subsingleton.elim _ _

/-! ## 10. Congruence -/

/-- `congrArg` on proofs respects transitivity. -/
theorem map_trans_proof_eq (f : A → B) {a b c : A} (p : Path a b) (q : Path b c) :
    _root_.congrArg f (Path.trans p q).proof =
    (_root_.congrArg f p.proof).trans (_root_.congrArg f q.proof) := by
  cases p with
  | mk _ proof1 =>
    cases q with
    | mk _ proof2 =>
      cases proof1; cases proof2; rfl

/-- Congruence of tensor in first argument. -/
noncomputable def congr_tensor_left {M : MonoidalData A} {a b : A}
    (p : Path a b) (c : A) : Path (M.tensor a c) (M.tensor b c) :=
  whisker_right p c

/-- Congruence of tensor in second argument. -/
noncomputable def congr_tensor_right {M : MonoidalData A} (a : A) {b c : A}
    (p : Path b c) : Path (M.tensor a b) (M.tensor a c) :=
  whisker_left a p

/-- Bifunctoriality: composing two congruences. -/
noncomputable def bifunctor_comp {M : MonoidalData A} {a b c d : A}
    (p : Path a b) (q : Path c d) : Path (M.tensor a c) (M.tensor b d) :=
  horizontal_comp p q

/-- The two orders of whiskering carry the same proof, by proof irrelevance.  The law
for morphisms is `interchange_law`. -/
theorem bifunctor_coherence {M : MonoidalData A} {a b c d : A}
    (p : Path a b) (q : Path c d) :
    (Path.trans (whisker_right (M := M) p c) (whisker_left (M := M) b q)).proof =
    (Path.trans (whisker_left (M := M) a q) (whisker_right (M := M) p d)).proof :=
  Subsingleton.elim _ _

/-! ## 11. Associators of four factors -/

/-- The associator path at `a`, `b`, `c`; the paths `p`, `q`, `r` are not used. -/
noncomputable def assoc_2cell {M : MonoidalData A} (C : CoherenceWitness A M)
    {a b c d : A} (p : Path a b) (q : Path b c) (r : Path c d) :
    Path (M.tensor (M.tensor a b) c) (M.tensor a (M.tensor b c)) :=
  C.assoc a b c

/-- Proof irrelevance for the ends of an associator.  Naturality is the field
`MonoidalPathCategory.assoc_natural`. -/
theorem assoc_2cell_nat {M : MonoidalData A} (C : CoherenceWitness A M) (a b c : A)
    (h₁ h₂ : M.tensor (M.tensor a b) c = M.tensor a (M.tensor b c)) : h₁ = h₂ :=
  Subsingleton.elim h₁ h₂

/-- The same path as `pentagon_lhs`. -/
noncomputable def nested_assoc {M : MonoidalData A} (C : CoherenceWitness A M) (a b c d : A) :
    Path (M.tensor (M.tensor (M.tensor a b) c) d) (M.tensor a (M.tensor b (M.tensor c d))) :=
  Path.trans
    (C.assoc (M.tensor a b) c d)
    (C.assoc a b (M.tensor c d))

/-- The proof carried by `nested_assoc`. -/
theorem nested_assoc_proof {M : MonoidalData A} (C : CoherenceWitness A M) (a b c d : A) :
    (nested_assoc C a b c d).proof =
    (C.assoc (M.tensor a b) c d).proof.trans (C.assoc a b (M.tensor c d)).proof :=
  rfl

/-! ## 12. Removing several units -/

/-- The same path as `double_unit_elim`. -/
noncomputable def left_unit_compose {M : MonoidalData A} (C : CoherenceWitness A M) (a : A) :
    Path (M.tensor M.unit (M.tensor M.unit a)) a :=
  Path.trans (unit_chain M C a) (C.leftUnit a)

/-- Remove three units, the first by an assumed equality `h`. -/
noncomputable def triple_unit_collapse {M : MonoidalData A} (C : CoherenceWitness A M) (a : A)
    (h : M.tensor M.unit (M.tensor M.unit (M.tensor M.unit a)) =
         M.tensor M.unit (M.tensor M.unit a)) :
    Path (M.tensor M.unit (M.tensor M.unit (M.tensor M.unit a))) a :=
  Path.trans (Path.stepChain h) (double_unit_elim M C a)

/-! ## 13. Inverses of paths -/

/-- Inversion reverses composition, traces included. -/
theorem symm_trans_distrib {a b c : A} (p : Path a b) (q : Path b c) :
    Path.symm (Path.trans p q) = Path.trans (Path.symm q) (Path.symm p) := by
  simp [Path.trans, Path.symm, List.reverse_append, List.map_append]

/-- A double inverse carries the original proof. -/
theorem symm_symm_proof {a b : A} (p : Path a b) :
    (Path.symm (Path.symm p)).proof = p.proof :=
  Subsingleton.elim _ _

/-- A path followed by its inverse carries the proof `rfl`; its trace need not be empty. -/
theorem trans_symm_proof {a b : A} (p : Path a b) :
    (Path.trans p (Path.symm p)).proof = rfl := by
  simp [Path.trans, Path.symm]

/-- The inverse followed by the path carries the proof `rfl`; its trace need not be empty. -/
theorem symm_trans_proof {a b : A} (p : Path a b) :
    (Path.trans (Path.symm p) p).proof = rfl := by
  simp [Path.trans, Path.symm]

/-! ## 14. Loops

These hold by proof irrelevance, not by an Eckmann--Hilton argument.  The 3-cell
version is in `EckmannHiltonProof.lean`. -/

/-- Proofs of `a = a` commute, since there is only one. -/
theorem eckmann_hilton_paths {a : A} (α β : a = a) :
    α.trans β = β.trans α :=
  Subsingleton.elim _ _

/-- Reordering three proofs of `a = a`, since there is only one. -/
theorem eckmann_hilton_3cell {a : A} (α β γ : a = a) :
    (α.trans β).trans γ = (α.trans γ).trans β :=
  Subsingleton.elim _ _

/-- The two composites of two loops carry the same proof.  Their traces can differ. -/
theorem loop_comm {a : A} (p q : Path a a) :
    (Path.trans p q).proof = (Path.trans q p).proof := by
  exact Subsingleton.elim _ _

/-! ## 15. Proof irrelevance for equalities of paths

Here a cell is a Lean equality.  The cells of the omega-groupoid are in
`OmegaGroupoid.lean`. -/

/-- Two proofs that `p = q` are equal. -/
theorem two_cell_uniqueness {a b : A} (p q : Path a b) (α β : p = q) :
    α = β :=
  Subsingleton.elim α β

/-- Two proofs that two proofs of `p = q` are equal are equal. -/
theorem three_cell_trivial {a b : A} (p q : Path a b) (α : p = q) (β : p = q)
    (Φ Ψ : α = β) : Φ = Ψ :=
  Subsingleton.elim Φ Ψ

/-- `Path a b` is a set, as is every type in Lean. -/
theorem path_is_set {a b : A} (p q : Path a b) (h₁ h₂ : p = q) : h₁ = h₂ :=
  Subsingleton.elim h₁ h₂

/-- Two parallel paths with the same trace are equal. -/
theorem path_eq_of_proof_eq {a b : A} (p q : Path a b) (hs : p.steps = q.steps) :
    p = q := by
  cases p with
  | mk steps1 proof1 =>
    cases q with
    | mk steps2 proof2 =>
      simp at hs
      subst hs
      rfl

/-- Proof irrelevance for the ends of the pentagon.  It does not compare the two
routes as traces. -/
theorem pentagon_filler_unique {M : MonoidalData A} (a b c d : A)
    (h₁ h₂ : M.tensor (M.tensor (M.tensor a b) c) d =
              M.tensor a (M.tensor b (M.tensor c d))) :
    h₁ = h₂ :=
  Subsingleton.elim h₁ h₂

/-- Proof irrelevance: two proofs of the same equality are equal. -/
theorem coherence_uniqueness (h₁ h₂ : a = b) : h₁ = h₂ :=
  Subsingleton.elim h₁ h₂

end CoherencePathsDeep
end OmegaGroupoid
end Path
end ComputationalPaths
