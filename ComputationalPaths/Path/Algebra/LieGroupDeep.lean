import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lie groups and Lie algebras as rewriting systems

`LieStep` and `LieAlgStep` list the usual identities between elements of a group
`G` and of its Lie algebra `𝔤`.  The operations are arbitrary functions, and the
rules are assumptions about them.  What the rules keep apart therefore depends on the
operations: if `exp 0` is not the unit of `G`, then `exp_zero` and congruence along an
arbitrary function connect every two elements.  The separation results below hold in
models where the rules are true equations.  A rule that holds only for some elements takes
the condition as a `Path`:

* `exp X · exp Y = exp (X + Y)`, `exp (α + β) = exp α · exp β` and
  `exp X · exp Y = exp Y · exp X` need `[X, Y] = 0`;
* the Baker-Campbell-Hausdorff rule and the commutator rule are the exact formulas
  for a bracket that commutes with `X` and `Y`;
* `exp (log g) = g` and `[H, X] = α X` are assumed for the given elements.

`killing` stands for a symmetric invariant map with values in `𝔤`.  It is not the
scalar Killing form, and nothing is said about nondegeneracy.

## Main results

* `heisenberg_path_iff`: in the integer Heisenberg group every rule is a true
  equation, so two elements are connected only if they are equal.
* `heisenberg_exp_not_comm`: `exp X · exp Y` and `exp Y · exp X` are not connected
  there for `X = (1, 0, 0)` and `Y = (0, 1, 0)`.
* `lieAlgPath_iff`: in a Lie ring, paths connect only equal elements, provided that
  `killing` is symmetric and `killing X 0 = 0`.
* `matrix_bracket_not_zero`: `[E, F]` is not connected to zero in the integer
  `2 × 2` matrices.
-/

namespace ComputationalPaths

universe u

-- ============================================================================
-- LIE GROUPS VIA PATHS
-- ============================================================================

-- ============================================================================
-- LieStep: path constructors for Lie group theory
-- ============================================================================

inductive LieStep (G : Type u) (𝔤 : Type u)
    (mul : G → G → G) (inv : G → G) (e : G)
    (add : 𝔤 → 𝔤 → 𝔤) (bracket : 𝔤 → 𝔤 → 𝔤)
    (zero : 𝔤) (neg : 𝔤 → 𝔤)
    (exp : 𝔤 → G) (Ad : G → 𝔤 → 𝔤)
    (killing : 𝔤 → 𝔤 → 𝔤) : G → G → Type u where
  | refl (x : G) : LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing x x
  | symm {x y : G} : LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing x y →
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing y x
  | trans {x y z : G} : LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing x y →
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing y z →
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing x z
  | congrArg {x y : G} (f : G → G) :
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing x y →
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing (f x) (f y)
  | mul_assoc (a b c : G) :
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing
        (mul (mul a b) c) (mul a (mul b c))
  | mul_left_id (a : G) :
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing (mul e a) a
  | mul_right_id (a : G) :
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing (mul a e) a
  | mul_left_inv (a : G) :
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing (mul (inv a) a) e
  | mul_right_inv (a : G) :
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing (mul a (inv a)) e
  | exp_add (X Y : 𝔤) (h : Path (bracket X Y) zero) :
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing
        (mul (exp X) (exp Y)) (exp (add X Y))
  | exp_zero :
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing (exp zero) e
  | exp_log (log : G → 𝔤) (g : G) (h : Path (exp (log g)) g) :
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing (exp (log g)) g
  | bch_central (X Y Z : 𝔤) (hZ : Path (add Z Z) (bracket X Y))
      (hX : Path (bracket X (bracket X Y)) zero)
      (hY : Path (bracket Y (bracket X Y)) zero) :
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing
        (mul (exp X) (exp Y)) (exp (add (add X Y) Z))
  | ad_conj (g : G) (X : 𝔤) :
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing
        (mul (mul g (exp X)) (inv g)) (exp (Ad g X))
  | ad_hom (g h : G) (X : 𝔤) :
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing
        (exp (Ad (mul g h) X)) (exp (Ad g (Ad h X)))
  | ad_id (X : 𝔤) :
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing
        (exp (Ad e X)) (exp X)
  | bracket_commutator (X Y : 𝔤)
      (hX : Path (bracket X (bracket X Y)) zero)
      (hY : Path (bracket Y (bracket X Y)) zero) :
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing
        (mul (mul (exp X) (exp Y)) (mul (exp (neg X)) (exp (neg Y))))
        (exp (bracket X Y))
  | bracket_antisymm (X Y : 𝔤) :
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing
        (exp (bracket X Y)) (exp (neg (bracket Y X)))
  | jacobi (X Y Z : 𝔤) :
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing
        (exp (add (add (bracket X (bracket Y Z))
                       (bracket Y (bracket Z X)))
                  (bracket Z (bracket X Y))))
        (exp zero)
  | killing_symm (X Y : 𝔤) :
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing
        (exp (killing X Y)) (exp (killing Y X))
  | killing_ad_inv (X Y Z : 𝔤) :
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing
        (exp (killing (bracket X Y) Z)) (exp (killing X (bracket Y Z)))
  | exp_neg (X : 𝔤) :
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing
        (inv (exp X)) (exp (neg X))
  | inv_inv (g : G) :
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing
        (inv (inv g)) g
  | root_add (α β : 𝔤) (h : Path (bracket α β) zero) :
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing
        (exp (add α β)) (mul (exp α) (exp β))
  | weyl_reflect (w : G) (X : 𝔤) :
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing
        (mul (mul w (exp X)) (inv w)) (exp (Ad w X))
  | torus_comm (X Y : 𝔤) (h : Path (bracket X Y) zero) :
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing
        (mul (exp X) (exp Y)) (mul (exp Y) (exp X))
  | exp_add_zero (X : 𝔤) :
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing
        (exp X) (mul (exp (add X zero)) (exp zero))

-- ============================================================================
-- LieAlgStep: paths in the Lie algebra
-- ============================================================================

inductive LieAlgStep (𝔤 : Type u)
    (add : 𝔤 → 𝔤 → 𝔤) (bracket : 𝔤 → 𝔤 → 𝔤)
    (zero : 𝔤) (neg : 𝔤 → 𝔤)
    (ad : 𝔤 → 𝔤 → 𝔤) (scale : 𝔤 → 𝔤 → 𝔤)
    (killing : 𝔤 → 𝔤 → 𝔤) : 𝔤 → 𝔤 → Type u where
  | refl (x : 𝔤) : LieAlgStep 𝔤 add bracket zero neg ad scale killing x x
  | symm {x y : 𝔤} : LieAlgStep 𝔤 add bracket zero neg ad scale killing x y →
      LieAlgStep 𝔤 add bracket zero neg ad scale killing y x
  | trans {x y z : 𝔤} : LieAlgStep 𝔤 add bracket zero neg ad scale killing x y →
      LieAlgStep 𝔤 add bracket zero neg ad scale killing y z →
      LieAlgStep 𝔤 add bracket zero neg ad scale killing x z
  | congrArg {x y : 𝔤} (f : 𝔤 → 𝔤) :
      LieAlgStep 𝔤 add bracket zero neg ad scale killing x y →
      LieAlgStep 𝔤 add bracket zero neg ad scale killing (f x) (f y)
  | add_assoc (X Y Z : 𝔤) :
      LieAlgStep 𝔤 add bracket zero neg ad scale killing
        (add (add X Y) Z) (add X (add Y Z))
  | add_comm (X Y : 𝔤) :
      LieAlgStep 𝔤 add bracket zero neg ad scale killing (add X Y) (add Y X)
  | add_zero_left (X : 𝔤) :
      LieAlgStep 𝔤 add bracket zero neg ad scale killing (add zero X) X
  | add_zero_right (X : 𝔤) :
      LieAlgStep 𝔤 add bracket zero neg ad scale killing (add X zero) X
  | add_neg_left (X : 𝔤) :
      LieAlgStep 𝔤 add bracket zero neg ad scale killing (add (neg X) X) zero
  | add_neg_right (X : 𝔤) :
      LieAlgStep 𝔤 add bracket zero neg ad scale killing (add X (neg X)) zero
  | bracket_add_left (X Y Z : 𝔤) :
      LieAlgStep 𝔤 add bracket zero neg ad scale killing
        (bracket (add X Y) Z) (add (bracket X Z) (bracket Y Z))
  | bracket_add_right (X Y Z : 𝔤) :
      LieAlgStep 𝔤 add bracket zero neg ad scale killing
        (bracket X (add Y Z)) (add (bracket X Y) (bracket X Z))
  | bracket_antisymm (X Y : 𝔤) :
      LieAlgStep 𝔤 add bracket zero neg ad scale killing
        (bracket X Y) (neg (bracket Y X))
  | bracket_self (X : 𝔤) :
      LieAlgStep 𝔤 add bracket zero neg ad scale killing (bracket X X) zero
  | jacobi (X Y Z : 𝔤) :
      LieAlgStep 𝔤 add bracket zero neg ad scale killing
        (add (add (bracket X (bracket Y Z))
                  (bracket Y (bracket Z X)))
             (bracket Z (bracket X Y))) zero
  | ad_def (X Y : 𝔤) :
      LieAlgStep 𝔤 add bracket zero neg ad scale killing (ad X Y) (bracket X Y)
  | ad_derivation (X Y Z : 𝔤) :
      LieAlgStep 𝔤 add bracket zero neg ad scale killing
        (ad X (bracket Y Z)) (add (bracket (ad X Y) Z) (bracket Y (ad X Z)))
  | killing_trace (X Y : 𝔤) :
      LieAlgStep 𝔤 add bracket zero neg ad scale killing (killing X Y) (killing Y X)
  | killing_zero (X : 𝔤) :
      LieAlgStep 𝔤 add bracket zero neg ad scale killing (killing X zero) zero
  | root_eigenvalue (H X α : 𝔤) (h : Path (bracket H X) (scale α X)) :
      LieAlgStep 𝔤 add bracket zero neg ad scale killing (bracket H X) (scale α X)
  | neg_neg (X : 𝔤) :
      LieAlgStep 𝔤 add bracket zero neg ad scale killing (neg (neg X)) X
  | neg_zero :
      LieAlgStep 𝔤 add bracket zero neg ad scale killing (neg zero) zero
  | bracket_zero_left (X : 𝔤) :
      LieAlgStep 𝔤 add bracket zero neg ad scale killing (bracket zero X) zero
  | bracket_zero_right (X : 𝔤) :
      LieAlgStep 𝔤 add bracket zero neg ad scale killing (bracket X zero) zero

-- ============================================================================
-- Paths
-- ============================================================================

inductive LiePath (G : Type u) (𝔤 : Type u)
    (mul : G → G → G) (inv : G → G) (e : G)
    (add : 𝔤 → 𝔤 → 𝔤) (bracket : 𝔤 → 𝔤 → 𝔤)
    (zero : 𝔤) (neg : 𝔤 → 𝔤)
    (exp : 𝔤 → G) (Ad : G → 𝔤 → 𝔤)
    (killing : 𝔤 → 𝔤 → 𝔤) : G → G → Type u where
  | nil (x : G) : LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing x x
  | cons {x y z : G} :
      LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing x y →
      LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing y z →
      LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing x z

inductive LieAlgPath (𝔤 : Type u)
    (add : 𝔤 → 𝔤 → 𝔤) (bracket : 𝔤 → 𝔤 → 𝔤)
    (zero : 𝔤) (neg : 𝔤 → 𝔤)
    (ad : 𝔤 → 𝔤 → 𝔤) (scale : 𝔤 → 𝔤 → 𝔤)
    (killing : 𝔤 → 𝔤 → 𝔤) : 𝔤 → 𝔤 → Type u where
  | nil (x : 𝔤) : LieAlgPath 𝔤 add bracket zero neg ad scale killing x x
  | cons {x y z : 𝔤} :
      LieAlgStep 𝔤 add bracket zero neg ad scale killing x y →
      LieAlgPath 𝔤 add bracket zero neg ad scale killing y z →
      LieAlgPath 𝔤 add bracket zero neg ad scale killing x z

namespace LiePath

variable {G 𝔤 : Type u} {mul : G → G → G} {inv : G → G} {e : G}
         {add : 𝔤 → 𝔤 → 𝔤} {bracket : 𝔤 → 𝔤 → 𝔤} {zero : 𝔤} {neg : 𝔤 → 𝔤}
         {exp : 𝔤 → G} {Ad : G → 𝔤 → 𝔤} {killing : 𝔤 → 𝔤 → 𝔤}

noncomputable def trans : LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing x y →
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing y z →
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing x z
  | .nil _, q => q
  | .cons s p, q => .cons s (trans p q)

noncomputable def symm : LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing x y →
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing y x
  | .nil _ => .nil _
  | .cons s p => trans (symm p) (.cons (.symm s) (.nil _))

noncomputable def congrArg (f : G → G) : LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing x y →
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing (f x) (f y)
  | .nil _ => .nil _
  | .cons s p => .cons (.congrArg f s) (congrArg f p)

end LiePath

namespace LieAlgPath

variable {𝔤 : Type u} {add : 𝔤 → 𝔤 → 𝔤} {bracket : 𝔤 → 𝔤 → 𝔤} {zero : 𝔤}
         {neg : 𝔤 → 𝔤} {ad scale : 𝔤 → 𝔤 → 𝔤} {killing : 𝔤 → 𝔤 → 𝔤}

noncomputable def trans : LieAlgPath 𝔤 add bracket zero neg ad scale killing x y →
    LieAlgPath 𝔤 add bracket zero neg ad scale killing y z →
    LieAlgPath 𝔤 add bracket zero neg ad scale killing x z
  | .nil _, q => q
  | .cons s p, q => .cons s (trans p q)

noncomputable def symm : LieAlgPath 𝔤 add bracket zero neg ad scale killing x y →
    LieAlgPath 𝔤 add bracket zero neg ad scale killing y x
  | .nil _ => .nil _
  | .cons s p => trans (symm p) (.cons (.symm s) (.nil _))

noncomputable def congrArg (f : 𝔤 → 𝔤) : LieAlgPath 𝔤 add bracket zero neg ad scale killing x y →
    LieAlgPath 𝔤 add bracket zero neg ad scale killing (f x) (f y)
  | .nil _ => .nil _
  | .cons s p => .cons (.congrArg f s) (congrArg f p)

end LieAlgPath

-- ============================================================================
-- Paths for the rules and short chains of them
-- ============================================================================

section LieTheorems

variable {G 𝔤 : Type u} {mul : G → G → G} {inv : G → G} {e : G}
         {add : 𝔤 → 𝔤 → 𝔤} {bracket : 𝔤 → 𝔤 → 𝔤} {zero : 𝔤} {neg : 𝔤 → 𝔤}
         {exp : 𝔤 → G} {Ad : G → 𝔤 → 𝔤} {killing : 𝔤 → 𝔤 → 𝔤}
         {ad scale : 𝔤 → 𝔤 → 𝔤}

private noncomputable def mk {x y : G}
    (s : LieStep G 𝔤 mul inv e add bracket zero neg exp Ad killing x y) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing x y :=
  .cons s (.nil _)

private noncomputable def amk {x y : 𝔤}
    (s : LieAlgStep 𝔤 add bracket zero neg ad scale killing x y) :
    LieAlgPath 𝔤 add bracket zero neg ad scale killing x y :=
  .cons s (.nil _)

noncomputable def lie_mul_assoc (a b c : G) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing
      (mul (mul a b) c) (mul a (mul b c)) :=
  mk (.mul_assoc a b c)

noncomputable def lie_mul_left_id (a : G) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing (mul e a) a :=
  mk (.mul_left_id a)

noncomputable def lie_mul_right_id (a : G) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing (mul a e) a :=
  mk (.mul_right_id a)

noncomputable def lie_mul_left_inv (a : G) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing (mul (inv a) a) e :=
  mk (.mul_left_inv a)

noncomputable def lie_mul_right_inv (a : G) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing (mul a (inv a)) e :=
  mk (.mul_right_inv a)

noncomputable def lie_exp_add (X Y : 𝔤) (h : Path (bracket X Y) zero) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing
      (mul (exp X) (exp Y)) (exp (add X Y)) :=
  mk (.exp_add X Y h)

noncomputable def lie_exp_zero :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing (exp zero) e :=
  mk .exp_zero

/-- The Baker-Campbell-Hausdorff formula for a central bracket: `Z` is half of
`[X, Y]`, and no further terms appear. -/
noncomputable def lie_bch (X Y Z : 𝔤) (hZ : Path (add Z Z) (bracket X Y))
    (hX : Path (bracket X (bracket X Y)) zero)
    (hY : Path (bracket Y (bracket X Y)) zero) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing
      (mul (exp X) (exp Y)) (exp (add (add X Y) Z)) :=
  mk (.bch_central X Y Z hZ hX hY)

noncomputable def lie_ad_conj (g : G) (X : 𝔤) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing
      (mul (mul g (exp X)) (inv g)) (exp (Ad g X)) :=
  mk (.ad_conj g X)

noncomputable def lie_ad_hom (g h : G) (X : 𝔤) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing
      (exp (Ad (mul g h) X)) (exp (Ad g (Ad h X))) :=
  mk (.ad_hom g h X)

noncomputable def lie_ad_id (X : 𝔤) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing
      (exp (Ad e X)) (exp X) :=
  mk (.ad_id X)

/-- The group commutator of two exponentials, for a central bracket. -/
noncomputable def lie_bracket_comm (X Y : 𝔤)
    (hX : Path (bracket X (bracket X Y)) zero)
    (hY : Path (bracket Y (bracket X Y)) zero) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing
      (mul (mul (exp X) (exp Y)) (mul (exp (neg X)) (exp (neg Y))))
      (exp (bracket X Y)) :=
  mk (.bracket_commutator X Y hX hY)

noncomputable def lie_bracket_antisymm_grp (X Y : 𝔤) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing
      (exp (bracket X Y)) (exp (neg (bracket Y X))) :=
  mk (.bracket_antisymm X Y)

noncomputable def lie_jacobi_grp (X Y Z : 𝔤) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing
      (exp (add (add (bracket X (bracket Y Z))
                     (bracket Y (bracket Z X)))
                (bracket Z (bracket X Y))))
      (exp zero) :=
  mk (.jacobi X Y Z)

noncomputable def lie_killing_symm (X Y : 𝔤) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing
      (exp (killing X Y)) (exp (killing Y X)) :=
  mk (.killing_symm X Y)

noncomputable def lie_killing_ad_inv (X Y Z : 𝔤) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing
      (exp (killing (bracket X Y) Z)) (exp (killing X (bracket Y Z))) :=
  mk (.killing_ad_inv X Y Z)

noncomputable def lie_exp_neg (X : 𝔤) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing
      (inv (exp X)) (exp (neg X)) :=
  mk (.exp_neg X)

noncomputable def lie_inv_inv (g : G) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing
      (inv (inv g)) g :=
  mk (.inv_inv g)

noncomputable def lie_torus_comm (X Y : 𝔤) (h : Path (bracket X Y) zero) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing
      (mul (exp X) (exp Y)) (mul (exp Y) (exp X)) :=
  mk (.torus_comm X Y h)

noncomputable def lie_weyl_reflect (w : G) (X : 𝔤) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing
      (mul (mul w (exp X)) (inv w)) (exp (Ad w X)) :=
  mk (.weyl_reflect w X)

-- exp right inverse
noncomputable def exp_right_inv (X : 𝔤) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing
      (mul (exp X) (inv (exp X))) e :=
  mk (.mul_right_inv (exp X))

-- conjugation by e is identity (2-step)
noncomputable def conj_identity (X : 𝔤) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing
      (mul e (mul (exp X) e)) (exp X) :=
  (mk (.mul_left_id (mul (exp X) e))).trans
    (mk (.mul_right_id (exp X)))

-- triple product associativity (2-step)
noncomputable def triple_assoc (a b c d : G) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing
      (mul (mul (mul a b) c) d) (mul a (mul b (mul c d))) :=
  (mk (.mul_assoc (mul a b) c d)).trans (mk (.mul_assoc a b (mul c d)))

-- Ad preserves identity
noncomputable def ad_preserves_identity (g : G) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing
      (mul (mul g e) (inv g)) e :=
  (mk (.congrArg (mul · (inv g)) (.mul_right_id g))).trans
    (mk (.mul_right_inv g))

-- splitting off a zero summand
noncomputable def exp_add_zero_path (X : 𝔤) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing
      (exp X) (mul (exp (add X zero)) (exp zero)) :=
  mk (.exp_add_zero X)

-- root addition
noncomputable def root_mul (α β : 𝔤) (h : Path (bracket α β) zero) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing
      (exp (add α β)) (mul (exp α) (exp β)) :=
  mk (.root_add α β h)

-- torus double commutation (identity path)
noncomputable def torus_double_comm (X Y : 𝔤) (h : Path (bracket X Y) zero) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing
      (mul (exp X) (exp Y)) (mul (exp X) (exp Y)) :=
  (mk (.torus_comm X Y h)).trans (mk (.symm (.torus_comm X Y h)))

-- Weyl + Ad homomorphism chain
noncomputable def weyl_ad_chain (w₁ w₂ : G) (X : 𝔤) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing
      (exp (Ad (mul w₁ w₂) X)) (exp (Ad w₁ (Ad w₂ X))) :=
  mk (.ad_hom w₁ w₂ X)

-- exp_neg + right_inv chain
noncomputable def exp_inv_chain (X : 𝔤) :
    LiePath G 𝔤 mul inv e add bracket zero neg exp Ad killing
      (mul (exp X) (inv (exp X))) e :=
  mk (.mul_right_inv (exp X))

-- ============================================================================
-- Lie Algebra theorems
-- ============================================================================

noncomputable def lie_bracket_via_ad (X Y : 𝔤) :
    LieAlgPath 𝔤 add bracket zero neg ad scale killing (ad X Y) (bracket X Y) :=
  amk (.ad_def X Y)

noncomputable def lie_bracket_antisymm_alg (X Y : 𝔤) :
    LieAlgPath 𝔤 add bracket zero neg ad scale killing
      (bracket X Y) (neg (bracket Y X)) :=
  amk (.bracket_antisymm X Y)

noncomputable def lie_bracket_self (X : 𝔤) :
    LieAlgPath 𝔤 add bracket zero neg ad scale killing (bracket X X) zero :=
  amk (.bracket_self X)

noncomputable def lie_jacobi_alg (X Y Z : 𝔤) :
    LieAlgPath 𝔤 add bracket zero neg ad scale killing
      (add (add (bracket X (bracket Y Z))
                (bracket Y (bracket Z X)))
           (bracket Z (bracket X Y))) zero :=
  amk (.jacobi X Y Z)

noncomputable def lie_ad_derivation (X Y Z : 𝔤) :
    LieAlgPath 𝔤 add bracket zero neg ad scale killing
      (ad X (bracket Y Z)) (add (bracket (ad X Y) Z) (bracket Y (ad X Z))) :=
  amk (.ad_derivation X Y Z)

noncomputable def lie_killing_trace (X Y : 𝔤) :
    LieAlgPath 𝔤 add bracket zero neg ad scale killing (killing X Y) (killing Y X) :=
  amk (.killing_trace X Y)

noncomputable def lie_root_eigenvalue (H X α : 𝔤)
    (h : Path (bracket H X) (scale α X)) :
    LieAlgPath 𝔤 add bracket zero neg ad scale killing (bracket H X) (scale α X) :=
  amk (.root_eigenvalue H X α h)

noncomputable def lie_bracket_add_left (X Y Z : 𝔤) :
    LieAlgPath 𝔤 add bracket zero neg ad scale killing
      (bracket (add X Y) Z) (add (bracket X Z) (bracket Y Z)) :=
  amk (.bracket_add_left X Y Z)

noncomputable def lie_bracket_add_right (X Y Z : 𝔤) :
    LieAlgPath 𝔤 add bracket zero neg ad scale killing
      (bracket X (add Y Z)) (add (bracket X Y) (bracket X Z)) :=
  amk (.bracket_add_right X Y Z)

noncomputable def lie_neg_neg (X : 𝔤) :
    LieAlgPath 𝔤 add bracket zero neg ad scale killing (neg (neg X)) X :=
  amk (.neg_neg X)

noncomputable def lie_add_assoc (X Y Z : 𝔤) :
    LieAlgPath 𝔤 add bracket zero neg ad scale killing
      (add (add X Y) Z) (add X (add Y Z)) :=
  amk (.add_assoc X Y Z)

noncomputable def lie_add_comm (X Y : 𝔤) :
    LieAlgPath 𝔤 add bracket zero neg ad scale killing (add X Y) (add Y X) :=
  amk (.add_comm X Y)

-- zero absorption chain (2-step)
noncomputable def zero_absorption (X : 𝔤) :
    LieAlgPath 𝔤 add bracket zero neg ad scale killing
      (add (add X (neg X)) X) X :=
  (amk (.congrArg (add · X) (.add_neg_right X))).trans (amk (.add_zero_left X))

-- bracket of zero chain (2-step)
noncomputable def bracket_zero_chain (X : 𝔤) :
    LieAlgPath 𝔤 add bracket zero neg ad scale killing
      (bracket (add X (neg X)) X) zero :=
  (amk (.congrArg (bracket · X) (.add_neg_right X))).trans (amk (.bracket_zero_left X))

noncomputable def killing_zero_right (X : 𝔤) :
    LieAlgPath 𝔤 add bracket zero neg ad scale killing (killing X zero) zero :=
  amk (.killing_zero X)

noncomputable def lie_neg_zero :
    LieAlgPath 𝔤 add bracket zero neg ad scale killing (neg zero) zero :=
  amk .neg_zero

noncomputable def lie_add_zero_left (X : 𝔤) :
    LieAlgPath 𝔤 add bracket zero neg ad scale killing (add zero X) X :=
  amk (.add_zero_left X)

noncomputable def lie_add_zero_right (X : 𝔤) :
    LieAlgPath 𝔤 add bracket zero neg ad scale killing (add X zero) X :=
  amk (.add_zero_right X)

-- triple add reassociation (2-step)
noncomputable def triple_add_reassoc (X Y Z W : 𝔤) :
    LieAlgPath 𝔤 add bracket zero neg ad scale killing
      (add (add (add X Y) Z) W) (add X (add Y (add Z W))) :=
  (amk (.add_assoc (add X Y) Z W)).trans (amk (.add_assoc X Y (add Z W)))

-- bracket bilinearity full chain (2-step)
noncomputable def bracket_bilinear_chain (X Y Z W : 𝔤) :
    LieAlgPath 𝔤 add bracket zero neg ad scale killing
      (bracket (add X Y) (add Z W))
      (add (bracket (add X Y) Z) (bracket (add X Y) W)) :=
  amk (.bracket_add_right (add X Y) Z W)

end LieTheorems

/-! ## The integer Heisenberg group

The elements are triples `(a, b, c)`.  The exponential map is the identity, the
bracket is `[X, Y] = (0, 0, 2 (a b' - a' b))`, and the product is
`X + Y + [X, Y] / 2`. -/

namespace Heisenberg

/-- Integer triples, used for the group and for its Lie algebra. -/
abbrev Carrier := Int × Int × Int

/-- The group product. -/
def mul (x y : Carrier) : Carrier :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2 + (x.1 * y.2.1 - y.1 * x.2.1))

/-- The group inverse, which is also the negative in the Lie algebra. -/
def neg (x : Carrier) : Carrier := (-x.1, -x.2.1, -x.2.2)

/-- The sum in the Lie algebra. -/
def add (x y : Carrier) : Carrier := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

/-- The Lie bracket. -/
def bracket (x y : Carrier) : Carrier := (0, 0, 2 * (x.1 * y.2.1 - y.1 * x.2.1))

/-- The adjoint action. -/
def Ad (g x : Carrier) : Carrier := add x (bracket g x)

/-- Steps in the Heisenberg group. -/
abbrev HStep : Carrier → Carrier → Type :=
  LieStep Carrier Carrier mul neg (0, 0, 0) add bracket (0, 0, 0) neg id Ad
    (fun _ _ => (0, 0, 0))

/-- Paths in the Heisenberg group. -/
abbrev HPath : Carrier → Carrier → Type :=
  LiePath Carrier Carrier mul neg (0, 0, 0) add bracket (0, 0, 0) neg id Ad
    (fun _ _ => (0, 0, 0))

set_option linter.unusedSimpArgs false in
/-- Every rule is a true equation in the Heisenberg group. -/
theorem HStep.eq {x y : Carrier} (s : HStep x y) : x = y := by
  induction s with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congrArg f _ ih => rw [ih]
  | exp_log _ _ h => exact h.toEq
  | bch_central X Y Z hZ _ _ =>
    have h := hZ.toEq
    simp only [add, bracket, Prod.mk.injEq] at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    simp only [mul, add, id, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  | exp_add X Y h =>
    have h := h.toEq
    simp only [bracket, Prod.mk.injEq, true_and] at h
    simp only [mul, add, id, Prod.mk.injEq, true_and]
    linarith
  | root_add X Y h =>
    have h := h.toEq
    simp only [bracket, Prod.mk.injEq, true_and] at h
    simp only [mul, add, id, Prod.mk.injEq, true_and]
    linarith
  | torus_comm X Y h =>
    have h := h.toEq
    simp only [bracket, Prod.mk.injEq, true_and] at h
    simp only [mul, id, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  | _ =>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [mul, neg, add, bracket, Ad, id] <;> ring

/-- Two elements of the Heisenberg group are connected exactly when they are equal. -/
theorem heisenberg_path_iff {x y : Carrier} : Nonempty (HPath x y) ↔ x = y := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil _ => rfl
    | cons s _ ih => exact (HStep.eq s).trans ih
  · rintro rfl
    exact ⟨.nil _⟩

/-- The exponentials of `(1, 0, 0)` and `(0, 1, 0)` don't commute, even up to paths. -/
theorem heisenberg_exp_not_comm :
    ¬ Nonempty (HPath (mul (1, 0, 0) (0, 1, 0)) (mul (0, 1, 0) (1, 0, 0))) :=
  fun h => absurd (heisenberg_path_iff.mp h) (by decide)

/-- Half of the bracket of `(1, 0, 0)` and `(0, 1, 0)` is `(0, 0, 1)`, and the
Baker-Campbell-Hausdorff rule applies. -/
noncomputable def heisenberg_bch :
    HPath (mul (1, 0, 0) (0, 1, 0)) (add (add (1, 0, 0) (0, 1, 0)) (0, 0, 1)) :=
  lie_bch (exp := id) (1, 0, 0) (0, 1, 0) (0, 0, 1)
    (Path.stepChain (by decide)) (Path.stepChain (by decide)) (Path.stepChain (by decide))

end Heisenberg

/-! ## Lie rings -/

section LieRing

variable {L : Type u} [LieRing L] {scale killing : L → L → L}

/-- Every rule is a true equation in a Lie ring, for any symmetric `killing` that
vanishes at zero. -/
theorem LieAlgStep.eq_of_lieRing (hsymm : ∀ X Y, killing X Y = killing Y X)
    (hzero : ∀ X, killing X 0 = 0) {x y : L}
    (s : LieAlgStep L (· + ·) (fun X Y => ⁅X, Y⁆) 0 (fun X => -X) (fun X Y => ⁅X, Y⁆)
      scale killing x y) : x = y := by
  induction s with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congrArg f _ ih => rw [ih]
  | add_assoc X Y Z => exact _root_.add_assoc X Y Z
  | add_comm X Y => exact _root_.add_comm X Y
  | add_zero_left X => exact zero_add X
  | add_zero_right X => exact add_zero X
  | add_neg_left X => exact neg_add_cancel X
  | add_neg_right X => exact add_neg_cancel X
  | bracket_add_left X Y Z => exact add_lie X Y Z
  | bracket_add_right X Y Z => exact lie_add X Y Z
  | bracket_antisymm X Y => exact (lie_skew X Y).symm
  | bracket_self X => exact lie_self X
  | jacobi X Y Z => exact lie_jacobi X Y Z
  | ad_def => rfl
  | ad_derivation X Y Z => exact leibniz_lie X Y Z
  | killing_trace X Y => exact hsymm X Y
  | killing_zero X => exact hzero X
  | root_eigenvalue _ _ _ h => exact h.toEq
  | neg_neg X => exact _root_.neg_neg X
  | neg_zero => exact _root_.neg_zero
  | bracket_zero_left X => exact zero_lie X
  | bracket_zero_right X => exact lie_zero X

/-- In a Lie ring, paths connect exactly the equal elements, if `killing` is symmetric
and vanishes at zero in the second argument. -/
theorem lieAlgPath_iff (hsymm : ∀ X Y, killing X Y = killing Y X)
    (hzero : ∀ X, killing X 0 = 0) {x y : L} :
    Nonempty (LieAlgPath L (· + ·) (fun X Y => ⁅X, Y⁆) 0 (fun X => -X)
      (fun X Y => ⁅X, Y⁆) scale killing x y) ↔ x = y := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil _ => rfl
    | cons s _ ih => exact (s.eq_of_lieRing hsymm hzero).trans ih
  · rintro rfl
    exact ⟨.nil _⟩

attribute [local instance] LieRing.ofAssociativeRing in
/-- The bracket of the elementary matrices `E` and `F` is not connected to zero. -/
theorem matrix_bracket_not_zero (scale : Matrix (Fin 2) (Fin 2) ℤ →
      Matrix (Fin 2) (Fin 2) ℤ → Matrix (Fin 2) (Fin 2) ℤ) :
    ¬ Nonempty (LieAlgPath (Matrix (Fin 2) (Fin 2) ℤ) (· + ·) (fun X Y => ⁅X, Y⁆) 0
      (fun X => -X) (fun X Y => ⁅X, Y⁆) scale (fun _ _ => 0)
      ⁅(!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ), !![0, 0; 1, 0]⁆ 0) := by
  intro h
  have h' := (lieAlgPath_iff (L := Matrix (Fin 2) (Fin 2) ℤ) (scale := scale)
    (killing := fun _ _ => 0) (fun _ _ => rfl) (fun _ => rfl)).mp h
  exact absurd (congrFun (congrFun h' 0) 0) (by
    simp [Ring.lie_def, Matrix.mul_apply, Matrix.vecMul])

end LieRing

end ComputationalPaths
