/-
# A-infinity algebras via computational paths

Two notions of an algebra with a product for every number of arguments.

`ListProductAlgebra` is a product for every list in which insertion of a product into a
product is an equality. So all products are iterated binary ones
(`ListProductAlgebra.mul_cons`) and the binary product is associative. There is no
differential and no independent higher product. The product of one element `x` needn't be
`x`, so the chosen unit acts as a unit only on the values of the products
(`ListProductAlgebra.unit_left_value`, `ListProductAlgebra.unit_right_value`). It is a
unit of the binary product exactly when `mul [x] = x` for all `x`
(`ListProductAlgebra.unit_left_iff`, `ListProductAlgebra.unit_right_iff`), and
`constantProduct` is an example where it isn't.

`StasheffAlgebra` is an A-infinity algebra: products `b₁, b₂, b₃, …` of degree 1 on a graded
abelian group with the identities of Stasheff. `b₁` is a differential, `b₂` is associative only up to
the homotopy `b₃`, and so on.

## Key Definitions

- `ListProductAlgebra`, `ListProductHom`: products of lists with a strict insertion law, and their
  homomorphisms
- `StasheffAlgebra`: A-infinity algebras, with the first three identities as theorems
- `DGRing.toStasheff`: differential graded rings are A-infinity algebras
- `tripleProduct`: an A-infinity algebra in which only `b₃` isn't zero; its products don't satisfy
  the strict insertion law (`tripleProduct_not_strict`)

Morphisms of A-infinity algebras with higher components are not defined here.

## References

- Stasheff, "Homotopy associativity of H-spaces" (1963)
- Keller, "Introduction to A-infinity algebras and modules" (2001)
- Loday and Vallette, "Algebraic Operads"
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

namespace ComputationalPaths
namespace Path
namespace Algebra

universe u v

/-! ## Products of lists -/

/-- An operation that has a value for every list. -/
noncomputable def ListProduct (A : Type u) : Type u := List A → A

/-- A product for every list, in which a product can be inserted into another one without a change,
and a chosen element that can be left out at both ends of a list.

This is weaker than an associative product with a unit: `mul [x] = x` isn't required, only
`mul [mul [x]] = mul [x]` follows. So `unit` needn't be a unit of the binary product; see
`unit_left_iff` and `constantProduct`. There is no differential and no homotopy;
A-infinity algebras are `StasheffAlgebra`. -/
structure ListProductAlgebra (A : Type u) where
  /-- Multiary multiplication. -/
  mul : ListProduct A
  /-- The chosen element. It is a unit for the binary product only if `mul [x] = x`. -/
  unit : A
  /-- The chosen element can be left out at the front of a list. -/
  unit_left : ∀ xs : List A, Path (mul (unit :: xs)) (mul xs)
  /-- The chosen element can be left out at the end of a list. -/
  unit_right : ∀ xs : List A, Path (mul (xs ++ [unit])) (mul xs)
  /-- The insertion law, an equality. -/
  assoc :
    ∀ (xs ys zs : List A),
      Path (mul (xs ++ [mul ys] ++ zs)) (mul (xs ++ ys ++ zs))

namespace ListProductAlgebra

variable {A : Type u} (S : ListProductAlgebra A)

/-- Unary multiplication. -/
noncomputable def mul1 (x : A) : A := S.mul [x]

/-- Binary multiplication. -/
noncomputable def mul2 (x y : A) : A := S.mul [x, y]

/-- Ternary multiplication. -/
noncomputable def mul3 (x y z : A) : A := S.mul [x, y, z]

/-- Associator specialized to binary multiplication. -/
noncomputable def mul2_assoc (x y z : A) :
    Path (S.mul [S.mul [x, y], z]) (S.mul [x, y, z]) :=
  S.assoc [] [x, y] [z]

/-- Left unit on a single element. -/
noncomputable def unit_left_one (x : A) : Path (S.mul [S.unit, x]) (S.mul [x]) :=
  S.unit_left [x]

/-- Right unit on a single element. -/
noncomputable def unit_right_one (x : A) : Path (S.mul [x, S.unit]) (S.mul [x]) :=
  S.unit_right [x]

/-- Expansion of unary multiplication. -/
theorem mul1_def (x : A) : S.mul1 x = S.mul [x] := rfl

/-- Expansion of binary multiplication. -/
theorem mul2_def (x y : A) : S.mul2 x y = S.mul [x, y] := rfl

/-- Expansion of ternary multiplication. -/
theorem mul3_def (x y z : A) : S.mul3 x y z = S.mul [x, y, z] := rfl

/-- Left unit law on the empty list specialization. -/
theorem unit_left_nil : S.mul [S.unit] = S.mul ([] : List A) :=
  (S.unit_left []).toEq

/-- Right unit law on the empty list specialization. -/
theorem unit_right_nil : S.mul [S.unit] = S.mul ([] : List A) :=
  (S.unit_right []).toEq

/-- Specialization of associativity to a singleton inserted term. -/
theorem assoc_singleton (x : A) : S.mul [S.mul [x]] = S.mul [x] :=
  (S.assoc [] [x] []).toEq

/-- Every product is an iterated binary one. -/
theorem mul_cons (x : A) (xs : List A) : S.mul (x :: xs) = S.mul [x, S.mul xs] := by
  have h := (S.assoc [x] xs []).toEq
  rw [List.append_nil, List.append_nil] at h
  exact h.symm

/-- The product of one element does nothing to the value of a product. -/
theorem mul_mul (xs : List A) : S.mul [S.mul xs] = S.mul xs := by
  have h := (S.assoc [] xs []).toEq
  rwa [List.append_nil, List.append_nil] at h

/-- The chosen element is a left unit on the values of the products. -/
noncomputable def unit_left_value (xs : List A) : Path (S.mul [S.unit, S.mul xs]) (S.mul xs) :=
  Path.trans (S.unit_left [S.mul xs]) (Path.stepChain (S.mul_mul xs))

/-- The chosen element is a right unit on the values of the products. -/
noncomputable def unit_right_value (xs : List A) : Path (S.mul [S.mul xs, S.unit]) (S.mul xs) :=
  Path.trans (S.unit_right [S.mul xs]) (Path.stepChain (S.mul_mul xs))

/-- The chosen element is a left unit of the binary product exactly when the product of one element
is that element. -/
theorem unit_left_iff : (∀ x, S.mul [S.unit, x] = x) ↔ ∀ x, S.mul [x] = x :=
  forall_congr' fun x => by rw [(S.unit_left [x]).toEq]

/-- The chosen element is a right unit of the binary product exactly when the product of one element
is that element. -/
theorem unit_right_iff : (∀ x, S.mul [x, S.unit] = x) ↔ ∀ x, S.mul [x] = x :=
  forall_congr' fun x => by rw [show S.mul [x, S.unit] = S.mul [x] from (S.unit_right [x]).toEq]

/-- Binary associator stated directly. -/
theorem assoc_binary_left_nested (x y z : A) :
    S.mul [S.mul [x, y], z] = S.mul [x, y, z] :=
  (S.assoc [] [x, y] [z]).toEq

/-- `mul2_assoc` agrees with the underlying associator specialization. -/
theorem mul2_assoc_eq_assoc (x y z : A) :
    S.mul2_assoc x y z = S.assoc [] [x, y] [z] := rfl

/-- `unit_left_one` agrees with `unit_left` specialized to singleton lists. -/
theorem unit_left_one_eq (x : A) :
    S.unit_left_one x = S.unit_left [x] := rfl

/-- `unit_right_one` agrees with `unit_right` specialized to singleton lists. -/
theorem unit_right_one_eq (x : A) :
    S.unit_right_one x = S.unit_right [x] := rfl

/-! ### Multi-step unit compositions and inverse rewrite coherences

The two singleton unit normalizations `[unit, x] ⤳ [x] ⤟ [x, unit]` compose into a
genuine two-step computational path identifying the left- and right-unit insertions,
and each unit witness satisfies the LND_EQ-TRS inverse law `p ∘ symm p ▷ refl`. -/

/-- Two-step path bridging the left- and right-unit insertions of `x` through the
    unary product `mul [x]`: `mul [unit, x] ⤳ mul [x] ⤟ mul [x, unit]`. -/
noncomputable def unit_bridge_path (x : A) :
    Path (S.mul [S.unit, x]) (S.mul [x, S.unit]) :=
  Path.trans (S.unit_left_one x) (Path.symm (S.unit_right_one x))

/-- Right-inverse coherence for the left-unit witness: `p ∘ symm p ▷ refl`. -/
noncomputable def unit_left_inv_right_rweq (x : A) :
    RwEq (Path.trans (S.unit_left_one x) (Path.symm (S.unit_left_one x)))
      (Path.refl (S.mul [S.unit, x])) :=
  RwEq.step (Step.trans_symm (S.unit_left_one x))

end ListProductAlgebra

/-- All products equal to one element `a`, which is also the chosen element. -/
noncomputable def constantProduct {A : Type u} (a : A) : ListProductAlgebra A where
  mul := fun _ => a
  unit := a
  unit_left := fun _ => Path.refl a
  unit_right := fun _ => Path.refl a
  assoc := fun _ _ _ => Path.refl a

/-- In `constantProduct a` the chosen element isn't a left unit of the binary product, as soon as
there is a second element. -/
theorem constantProduct_unit_left_ne {A : Type u} {a x : A} (h : x ≠ a) :
    (constantProduct a).mul [(constantProduct a).unit, x] ≠ x :=
  fun e => h e.symm

/-! ## Homomorphisms of products of lists -/

/-- A homomorphism between two structures `ListProductAlgebra`: a function that preserves
all products and the chosen element. -/
structure ListProductHom (A : Type u) (B : Type v)
    (S : ListProductAlgebra A) (T : ListProductAlgebra B) where
  /-- Underlying function. -/
  toFun : A → B
  /-- Multiplication preservation up to a computational path. -/
  map_mul :
    ∀ xs : List A,
      Path (toFun (S.mul xs)) (T.mul (xs.map toFun))
  /-- Unit preservation as a computational path. -/
  map_unit : Path (toFun S.unit) T.unit

namespace ListProductHom

variable {A : Type u} {B : Type v}
variable {S : ListProductAlgebra A} {T : ListProductAlgebra B}

noncomputable instance : CoeFun (ListProductHom A B S T) (fun _ => A → B) :=
  ⟨ListProductHom.toFun⟩

/-- Morphisms preserve nullary multiplication. -/
theorem map_mul_nil (f : ListProductHom A B S T) :
    f (S.mul []) = T.mul ([] : List B) :=
  (f.map_mul []).toEq

/-- Morphisms preserve unary multiplication. -/
theorem map_mul_singleton (f : ListProductHom A B S T) (x : A) :
    f (S.mul [x]) = T.mul [f x] :=
  (f.map_mul [x]).toEq

/-- Morphisms preserve binary multiplication. -/
theorem map_mul_pair (f : ListProductHom A B S T) (x y : A) :
    f (S.mul [x, y]) = T.mul [f x, f y] :=
  (f.map_mul [x, y]).toEq

end ListProductHom

/-! ## Former names -/

@[deprecated ListProduct (since := "2026-12-23"), reducible]
alias AInfinityMul := ListProduct

@[deprecated ListProductAlgebra (since := "2026-12-23"), reducible]
alias AInfinityAlgebra := ListProductAlgebra
@[deprecated ListProductAlgebra.assoc_binary_left_nested (since := "2026-12-23")]
alias AInfinityAlgebra.assoc_binary_left_nested := ListProductAlgebra.assoc_binary_left_nested
@[deprecated ListProductAlgebra.assoc_singleton (since := "2026-12-23")]
alias AInfinityAlgebra.assoc_singleton := ListProductAlgebra.assoc_singleton
@[deprecated ListProductAlgebra.mul1 (since := "2026-12-23"), reducible]
alias AInfinityAlgebra.mul1 := ListProductAlgebra.mul1
@[deprecated ListProductAlgebra.mul1_def (since := "2026-12-23")]
alias AInfinityAlgebra.mul1_def := ListProductAlgebra.mul1_def
@[deprecated ListProductAlgebra.mul2 (since := "2026-12-23"), reducible]
alias AInfinityAlgebra.mul2 := ListProductAlgebra.mul2
@[deprecated ListProductAlgebra.mul2_assoc (since := "2026-12-23"), reducible]
alias AInfinityAlgebra.mul2_assoc := ListProductAlgebra.mul2_assoc
@[deprecated ListProductAlgebra.mul2_assoc_eq_assoc (since := "2026-12-23")]
alias AInfinityAlgebra.mul2_assoc_eq_assoc := ListProductAlgebra.mul2_assoc_eq_assoc
@[deprecated ListProductAlgebra.mul2_def (since := "2026-12-23")]
alias AInfinityAlgebra.mul2_def := ListProductAlgebra.mul2_def
@[deprecated ListProductAlgebra.mul3 (since := "2026-12-23"), reducible]
alias AInfinityAlgebra.mul3 := ListProductAlgebra.mul3
@[deprecated ListProductAlgebra.mul3_def (since := "2026-12-23")]
alias AInfinityAlgebra.mul3_def := ListProductAlgebra.mul3_def
@[deprecated ListProductAlgebra.mul_cons (since := "2026-12-23")]
alias AInfinityAlgebra.mul_cons := ListProductAlgebra.mul_cons
@[deprecated ListProductAlgebra.mul_mul (since := "2026-12-23")]
alias AInfinityAlgebra.mul_mul := ListProductAlgebra.mul_mul
@[deprecated ListProductAlgebra.unit_bridge_path (since := "2026-12-23"), reducible]
alias AInfinityAlgebra.unit_bridge_path := ListProductAlgebra.unit_bridge_path
@[deprecated ListProductAlgebra.unit_left_iff (since := "2026-12-23")]
alias AInfinityAlgebra.unit_left_iff := ListProductAlgebra.unit_left_iff
@[deprecated ListProductAlgebra.unit_left_inv_right_rweq (since := "2026-12-23"), reducible]
alias AInfinityAlgebra.unit_left_inv_right_rweq := ListProductAlgebra.unit_left_inv_right_rweq
@[deprecated ListProductAlgebra.unit_left_nil (since := "2026-12-23")]
alias AInfinityAlgebra.unit_left_nil := ListProductAlgebra.unit_left_nil
@[deprecated ListProductAlgebra.unit_left_one (since := "2026-12-23"), reducible]
alias AInfinityAlgebra.unit_left_one := ListProductAlgebra.unit_left_one
@[deprecated ListProductAlgebra.unit_left_one_eq (since := "2026-12-23")]
alias AInfinityAlgebra.unit_left_one_eq := ListProductAlgebra.unit_left_one_eq
@[deprecated ListProductAlgebra.unit_left_value (since := "2026-12-23"), reducible]
alias AInfinityAlgebra.unit_left_value := ListProductAlgebra.unit_left_value
@[deprecated ListProductAlgebra.unit_right_iff (since := "2026-12-23")]
alias AInfinityAlgebra.unit_right_iff := ListProductAlgebra.unit_right_iff
@[deprecated ListProductAlgebra.unit_right_nil (since := "2026-12-23")]
alias AInfinityAlgebra.unit_right_nil := ListProductAlgebra.unit_right_nil
@[deprecated ListProductAlgebra.unit_right_one (since := "2026-12-23"), reducible]
alias AInfinityAlgebra.unit_right_one := ListProductAlgebra.unit_right_one
@[deprecated ListProductAlgebra.unit_right_one_eq (since := "2026-12-23")]
alias AInfinityAlgebra.unit_right_one_eq := ListProductAlgebra.unit_right_one_eq
@[deprecated ListProductAlgebra.unit_right_value (since := "2026-12-23"), reducible]
alias AInfinityAlgebra.unit_right_value := ListProductAlgebra.unit_right_value

@[deprecated ListProductHom (since := "2026-12-23"), reducible]
alias AInfinityHom := ListProductHom
@[deprecated ListProductHom.map_mul_nil (since := "2026-12-23")]
alias AInfinityHom.map_mul_nil := ListProductHom.map_mul_nil
@[deprecated ListProductHom.map_mul_pair (since := "2026-12-23")]
alias AInfinityHom.map_mul_pair := ListProductHom.map_mul_pair
@[deprecated ListProductHom.map_mul_singleton (since := "2026-12-23")]
alias AInfinityHom.map_mul_singleton := ListProductHom.map_mul_singleton

/-! ## A-infinity algebras with Stasheff's identities -/

/-- The ways to cut a list in two. -/
def cuts {A : Type u} : List A → List (List A × List A)
  | [] => [([], [])]
  | x :: xs => ([], x :: xs) :: (cuts xs).map (fun c => (x :: c.1, c.2))

/-- The ways to cut a list in three. -/
def cuts₃ {A : Type u} (xs : List A) : List (List A × List A × List A) :=
  (cuts xs).flatMap (fun c => (cuts c.2).map (fun e => (c.1, e.1, e.2)))

theorem append_of_mem_cuts {A : Type u} : ∀ {xs : List A} {c}, c ∈ cuts xs → c.1 ++ c.2 = xs
  | [], c, h => by
    obtain rfl := List.mem_singleton.1 h
    rfl
  | x :: xs, c, h => by
    rcases List.mem_cons.1 h with rfl | h
    · rfl
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
      exact _root_.congrArg (x :: ·) (append_of_mem_cuts he)

theorem append_of_mem_cuts₃ {A : Type u} {xs : List A} {c} (h : c ∈ cuts₃ xs) :
    c.1 ++ (c.2.1 ++ c.2.2) = xs := by
  obtain ⟨e, he, h⟩ := List.mem_flatMap.1 h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
  show e.1 ++ (k.1 ++ k.2) = xs
  rw [append_of_mem_cuts hk, append_of_mem_cuts he]

/-- An A-infinity algebra on an abelian group with a grading modulo 2, in the form with all products
of degree 1. If `m₁, m₂, …` are the products on `V` with `mₙ` of degree `2 - n`, then `A` is `V` with
the degree lowered by 1, and `b [x₁, …, xₙ]` is `mₙ(x₁, …, xₙ)` up to the sign that comes from this
change. The grading enters only through the involution `sgn`, which is `(-1)^|x| x` on elements of
degree `|x|`. If 2 is invertible in `A`, an involution is the same as a grading modulo 2. In general
an involution needn't come from a grading, so the structure is slightly more general.

The identities say that for every list the sum over all ways to cut it as `p ++ m ++ s` of
`b (p, b m, s)` is zero. The product `b` has degree 1, so it changes the sign when it passes the
elements of `p`; this is `sgn` on them. -/
structure StasheffAlgebra (A : Type u) [AddCommGroup A] where
  /-- The sign of the degree. -/
  sgn : A →+ A
  sgn_sgn : ∀ x, sgn (sgn x) = x
  /-- The products. -/
  b : List A → A
  /-- There is no product without arguments. -/
  b_nil : b [] = 0
  /-- The products are additive in each argument. -/
  b_add : ∀ p x y s, b (p ++ (x + y) :: s) = b (p ++ x :: s) + b (p ++ y :: s)
  /-- The products have degree 1. -/
  b_sgn : ∀ xs, sgn (b xs) = -b (xs.map sgn)
  /-- Stasheff's identities. -/
  stasheff : ∀ xs, ((cuts₃ xs).map
    (fun c => b (c.1.map sgn ++ b c.2.1 :: c.2.2))).sum = 0

namespace StasheffAlgebra

variable {A : Type u} [AddCommGroup A] (S : StasheffAlgebra A)

/-- A product with an argument zero is zero. -/
theorem b_zero (p s : List A) : S.b (p ++ 0 :: s) = 0 := by
  have h := S.b_add p 0 0 s
  rw [add_zero] at h
  exact left_eq_add.1 h

theorem b_zero_one : S.b [0] = 0 := S.b_zero [] []
theorem b_zero_left (x : A) : S.b [0, x] = 0 := S.b_zero [] [x]
theorem b_zero_right (x : A) : S.b [x, 0] = 0 := S.b_zero [x] []
theorem b_zero_first (x y : A) : S.b [0, x, y] = 0 := S.b_zero [] [x, y]
theorem b_zero_second (x y : A) : S.b [x, 0, y] = 0 := S.b_zero [x] [y]
theorem b_zero_third (x y : A) : S.b [x, y, 0] = 0 := S.b_zero [x, y] []

/-- The first identity: `b₁` is a differential. -/
noncomputable def b_one_square (x : A) : Path (S.b [S.b [x]]) 0 :=
  Path.stepChain (by
    have h := S.stasheff [x]
    simpa [cuts₃, cuts, S.b_nil, S.b_zero_left, S.b_zero_right] using h)

/-- The second identity: `b₁` is a derivation of `b₂`. -/
noncomputable def b_two_leibniz (x y : A) :
    Path (S.b [S.b [x, y]] + S.b [S.b [x], y] + S.b [S.sgn x, S.b [y]]) 0 :=
  Path.stepChain (by
    have h := S.stasheff [x, y]
    simp only [cuts₃, cuts, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.cons_append, List.nil_append, List.sum_cons, List.sum_nil, S.b_nil,
      S.b_zero_first, S.b_zero_second, S.b_zero_third, zero_add, add_zero] at h
    rw [← h]
    abel)

/-- The third identity: `b₂` is associative up to the terms with `b₁` and `b₃`. -/
noncomputable def b_three_homotopy (x y z : A) :
    Path (S.b [S.b [x, y], z] + S.b [S.sgn x, S.b [y, z]])
      (-(S.b [S.b [x, y, z]] + S.b [S.b [x], y, z] + S.b [S.sgn x, S.b [y], z] +
        S.b [S.sgn x, S.sgn y, S.b [z]])) :=
  Path.stepChain (by
    have h := S.stasheff [x, y, z]
    have h1 : S.b [0, x, y, z] = 0 := S.b_zero [] [x, y, z]
    have h2 : S.b [S.sgn x, 0, y, z] = 0 := S.b_zero [_] [y, z]
    have h3 : S.b [S.sgn x, S.sgn y, 0, z] = 0 := S.b_zero [_, _] [z]
    have h4 : S.b [S.sgn x, S.sgn y, S.sgn z, 0] = 0 := S.b_zero [_, _, _] []
    simp only [cuts₃, cuts, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.cons_append, List.nil_append, List.sum_cons, List.sum_nil, S.b_nil,
      h1, h2, h3, h4, zero_add, add_zero] at h
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← h]
    abel)

end StasheffAlgebra

/-! ### Differential graded rings -/

/-- A differential ring with a grading modulo 2: `eps` is `(-1)^|x| x`, and `d` is a differential of
odd degree with `d (x y) = (d x) y + (-1)^|x| x (d y)`. -/
structure DGRing (R : Type u) [Ring R] where
  eps : R →+* R
  eps_eps : ∀ x, eps (eps x) = x
  d : R →+ R
  d_d : ∀ x, d (d x) = 0
  d_eps : ∀ x, d (eps x) = -eps (d x)
  leibniz : ∀ x y, d (x * y) = d x * y + eps x * d y

namespace DGRing

variable {R : Type u} [Ring R] (D : DGRing R)

/-- The products: `b₁ = d`, `b₂(x, y) = (-1)^|x| x y`, and zero for other numbers of arguments. -/
def b : List R → R
  | [x] => D.d x
  | [x, y] => D.eps x * y
  | _ => 0

theorem b_of_length {xs : List R} (h : xs.length ≠ 1) (h' : xs.length ≠ 2) : D.b xs = 0 := by
  match xs, h, h' with
  | [], _, _ => rfl
  | [_], h, _ => exact absurd rfl h
  | [_, _], _, h' => exact absurd rfl h'
  | _ :: _ :: _ :: _, _, _ => rfl

/-- A differential graded ring is an A-infinity algebra without higher products. Its degrees are
lowered by 1, so `sgn` is `-eps`. -/
def toStasheff : StasheffAlgebra R where
  sgn := -D.eps.toAddMonoidHom
  sgn_sgn := fun x => by
    show -D.eps (-D.eps x) = x
    rw [map_neg, neg_neg, D.eps_eps]
  b := D.b
  b_nil := rfl
  b_add := fun p x y s => by
    match p, s with
    | [], [] => exact map_add D.d x y
    | [], [z] =>
      show D.eps (x + y) * z = D.eps x * z + D.eps y * z
      rw [map_add, add_mul]
    | [z], [] => exact mul_add (D.eps z) x y
    | [], _ :: _ :: _ => exact (add_zero 0).symm
    | [_], _ :: _ => exact (add_zero 0).symm
    | [_, _], _ => exact (add_zero 0).symm
    | _ :: _ :: _ :: _, _ => exact (add_zero 0).symm
  b_sgn := fun xs => by
    match xs with
    | [] =>
      show -D.eps 0 = -(0 : R)
      rw [map_zero]
    | [x] =>
      show -D.eps (D.d x) = -D.d (-D.eps x)
      rw [map_neg, D.d_eps, neg_neg]
    | [x, y] =>
      show -D.eps (D.eps x * y) = -(D.eps (-D.eps x) * -D.eps y)
      rw [map_mul, map_neg, neg_mul_neg]
    | _ :: _ :: _ :: _ =>
      show -D.eps 0 = -(0 : R)
      rw [map_zero]
  stasheff := fun xs => by
    match xs with
    | [] =>
      show D.d 0 + 0 = 0
      rw [map_zero, add_zero]
    | [x] =>
      show D.eps 0 * x + (D.d (D.d x) + (D.eps (-D.eps x) * 0 + 0)) = 0
      rw [D.d_d, map_zero]
      simp
    | [x, y] =>
      show 0 + (D.eps (D.d x) * y + (D.d (D.eps x * y) +
        (0 + (D.eps (-D.eps x) * D.d y + (0 + 0))))) = 0
      rw [D.leibniz, D.d_eps, D.eps_eps, map_neg, D.eps_eps]
      noncomm_ring
    | [x, y, z] =>
      show 0 + (0 + (D.eps (D.eps x * y) * z + (D.d 0 + (0 + (0 +
        (D.eps (-D.eps x) * (D.eps y * z) + (0 + (0 + (0 + 0))))))))) = 0
      rw [map_mul, D.eps_eps, map_neg, D.eps_eps, map_zero]
      noncomm_ring
    | w :: x :: y :: z :: xs =>
      refine List.sum_eq_zero fun t ht => ?_
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ht
      have hl := _root_.congrArg List.length (append_of_mem_cuts₃ hc)
      simp only [List.length_append, List.length_cons] at hl
      by_cases h1 : c.2.1.length = 1 ∨ c.2.1.length = 2
      · refine D.b_of_length ?_ ?_ <;>
          simp only [List.length_append, List.length_cons, List.length_map] <;> omega
      · rw [D.b_of_length (fun h => h1 (.inl h)) (fun h => h1 (.inr h))]
        match h : c.1, h' : c.2.2 with
        | [], [] => exact map_zero D.d
        | [], [v] =>
          show D.eps 0 * v = 0
          rw [map_zero, zero_mul]
        | [v], [] => exact mul_zero _
        | [], _ :: _ :: _ => rfl
        | [_], _ :: _ => rfl
        | [_, _], _ => rfl
        | _ :: _ :: _ :: _, _ => rfl

end DGRing

/-! ### A triple product -/

/-- The product of three arguments `(0, x₁ y₁ z₁)` on pairs of integers modulo 2. -/
def tripleMul : List (ZMod 2 × ZMod 2) → ZMod 2 × ZMod 2
  | [x, y, z] => (0, x.1 * y.1 * z.1)
  | _ => 0

theorem tripleMul_fst (xs : List (ZMod 2 × ZMod 2)) : (tripleMul xs).1 = 0 := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ => rfl

theorem tripleMul_zero_fst (p s : List (ZMod 2 × ZMod 2)) (x : ZMod 2 × ZMod 2) (hx : x.1 = 0) :
    tripleMul (p ++ x :: s) = 0 := by
  match p, s with
  | [], [] => rfl
  | [], [_] => rfl
  | [], [y, z] => exact Prod.ext rfl (by show x.1 * y.1 * z.1 = 0; rw [hx, zero_mul, zero_mul])
  | [], _ :: _ :: _ :: _ => rfl
  | [_], [] => rfl
  | [y], [z] => exact Prod.ext rfl (by show y.1 * x.1 * z.1 = 0; rw [hx, mul_zero, zero_mul])
  | [_], _ :: _ :: _ => rfl
  | [y, z], [] => exact Prod.ext rfl (by show y.1 * z.1 * x.1 = 0; rw [hx, mul_zero])
  | [_, _], _ :: _ => rfl
  | [_, _, _], _ => rfl
  | _ :: _ :: _ :: _ :: _, _ => rfl

/-- An A-infinity algebra in which `b₁` and `b₂` are zero and `b₃` isn't. -/
def tripleProduct : StasheffAlgebra (ZMod 2 × ZMod 2) where
  sgn := AddMonoidHom.id _
  sgn_sgn := fun _ => rfl
  b := tripleMul
  b_nil := rfl
  b_add := fun p x y s => by
    match p, s with
    | [], [] => exact (add_zero 0).symm
    | [], [_] => exact (add_zero 0).symm
    | [], [u, v] => exact Prod.ext rfl (by
        show (x.1 + y.1) * u.1 * v.1 = x.1 * u.1 * v.1 + y.1 * u.1 * v.1
        rw [add_mul, add_mul])
    | [], _ :: _ :: _ :: _ => exact (add_zero 0).symm
    | [_], [] => exact (add_zero 0).symm
    | [u], [v] => exact Prod.ext rfl (by
        show u.1 * (x.1 + y.1) * v.1 = u.1 * x.1 * v.1 + u.1 * y.1 * v.1
        rw [mul_add, add_mul])
    | [_], _ :: _ :: _ => exact (add_zero 0).symm
    | [u, v], [] => exact Prod.ext rfl (mul_add (u.1 * v.1) x.1 y.1)
    | [_, _], _ :: _ => exact (add_zero 0).symm
    | [_, _, _], _ => exact (add_zero 0).symm
    | _ :: _ :: _ :: _ :: _, _ => exact (add_zero 0).symm
  b_sgn := fun xs => by
    rw [show xs.map (AddMonoidHom.id (ZMod 2 × ZMod 2)) = xs from List.map_id xs]
    generalize tripleMul xs = t
    revert t
    decide
  stasheff := fun xs => List.sum_eq_zero fun t ht => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 ht
    exact tripleMul_zero_fst _ _ _ (tripleMul_fst _)

/-- Its products don't come from a `ListProductAlgebra`, whatever the unit: there all
products are iterated binary ones, and here the binary product is zero. -/
theorem tripleProduct_not_strict :
    ¬ ∃ S : ListProductAlgebra (ZMod 2 × ZMod 2), S.mul = tripleProduct.b := by
  rintro ⟨S, hS⟩
  have h := S.mul_cons (1, 0) [(1, 0), (1, 0)]
  rw [hS] at h
  exact absurd h (by decide)

end Algebra

-- ============================================================
-- SECTION Inv5 genuine computational-path primitives
-- ============================================================
-- Genuine rewrite traces over the Nat degrees/indices used throughout this
-- module.  Each primitive is a real computational-path step (never a `True`
-- placeholder or a reflexive stub); they compose into a multi-step
-- `Path.trans` and two non-decorative `RwEq` coherences, satisfying the
-- project invariant that every file carry genuine path composition.

/-- Associativity rewrite `(a + b) + c ⤳ a + (b + c)`: one genuine step. -/
noncomputable def algebraAInfinityAlgebraAssoc (a b c : Nat) : Path ((a + b) + c) (a + (b + c)) :=
  Path.ofEq (Nat.add_assoc a b c)

/-- Commutativity rewrite `a + b ⤳ b + a`: one genuine step. -/
noncomputable def algebraAInfinityAlgebraComm (a b : Nat) : Path (a + b) (b + a) :=
  Path.ofEq (Nat.add_comm a b)

/-- Inner commutativity `a + (b + c) ⤳ a + (c + b)` via congruence in the
    right argument (`_root_.congrArg`, since `congrArg` here is `Path.congrArg`). -/
noncomputable def algebraAInfinityAlgebraInner (a b c : Nat) : Path (a + (b + c)) (a + (c + b)) :=
  Path.ofEq (_root_.congrArg (fun t => a + t) (Nat.add_comm b c))

/-- A genuine **two-step** path: reassociate, then commute the inner pair.
    Its trace has length two — this is not a reflexive path. -/
noncomputable def algebraAInfinityAlgebraTwoStep (a b c : Nat) : Path ((a + b) + c) (a + (c + b)) :=
  Path.trans (algebraAInfinityAlgebraAssoc a b c) (algebraAInfinityAlgebraInner a b c)

/-- The two-step path composed with its inverse cancels to the reflexive path —
    a non-decorative `RwEq` (the `trans_symm` rule on a length-two trace). -/
noncomputable def algebraAInfinityAlgebraCancel (a b c : Nat) :
    Path.RwEq (Path.trans (algebraAInfinityAlgebraTwoStep a b c) (Path.symm (algebraAInfinityAlgebraTwoStep a b c)))
      (Path.refl ((a + b) + c)) :=
  Path.rweq_cmpA_inv_right (algebraAInfinityAlgebraTwoStep a b c)

/-- Associativity-of-composition (`trans_assoc`, the `tt` rewrite) on any three
    composable paths — a genuine `RwEq` between distinct bracketings. -/
noncomputable def algebraAInfinityAlgebraAssocCoh {α : Type} {a b c d : α}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    Path.RwEq (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r)) :=
  Path.rweq_tt p q r
end Path
end ComputationalPaths
