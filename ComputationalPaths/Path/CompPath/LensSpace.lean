/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.SimpleEquiv
import ComputationalPaths.Path.CompPath.PushoutCompPath
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Lens spaces

We take Z/p as the fundamental group of a lens space L(p, q) by definition, and
provide Path-level loop data for compatibility with the computational-path
interface.  `LensSpace` itself is a point.  The powers of its raw loop are all
different, so the relation `l ^ p = 1` is not one between raw loops.

## Key Results

- `lensSpacePiOneEquivZp`: identity equivalence for the Z/p model.
- `lensSpaceLoop`, `lensSpaceLoopPow`: loop generator and iterates as Paths.
- `lensSpaceDecodePath`: interpret Z/p elements as loop paths.
- `lensSpaceLoopPow_inj`, `lensSpaceDecodePath_injective`: different powers and
  different classes give different raw loops.
- `lensSpaceDecodePath_add`: decoding respects the sums without a carry only.
-/

namespace ComputationalPaths
namespace Path
namespace CompPath

universe u

/-! ## Z/p encoding -/

/-- `Z/p` modeled as `Fin p`. -/
abbrev Zp (p : Nat) : Type := Fin p

/-! ## Lens space pi_1 data -/

/-- Model for `π₁(L(p,q))` as `Z/p`. -/
abbrev lensSpacePiOne (p : Nat) : Type := Zp p

/-- Identity equivalence between the model and `Z/p`. -/
noncomputable def lensSpacePiOneEquivZp (p : Nat) :
    SimpleEquiv (lensSpacePiOne p) (Zp p) where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- `Path` witnessing the backward round-trip for the `π₁(L(p,q)) ≃ Z/p` model. -/
noncomputable def lensSpacePiOneRoundtrip_path (p : Nat) (x : lensSpacePiOne p) :
    Path (((lensSpacePiOneEquivZp p).invFun ((lensSpacePiOneEquivZp p).toFun x))) x :=
  Path.stepChain ((lensSpacePiOneEquivZp p).left_inv x)

/-- `Path` witnessing the forward round-trip for the `π₁(L(p,q)) ≃ Z/p` model. -/
noncomputable def lensSpacePiOneFwdRoundtrip_path (p : Nat) (y : Zp p) :
    Path (((lensSpacePiOneEquivZp p).toFun ((lensSpacePiOneEquivZp p).invFun y))) y :=
  Path.stepChain ((lensSpacePiOneEquivZp p).right_inv y)

/-! ## Compatibility aliases -/

/-- Minimal carrier for the current lens-space `π₁` model. -/
abbrev LensSpace (_p _q : Nat) : Type u := PUnit'

/-- Basepoint of the lens space. -/
@[simp] abbrev lensSpaceBase (_p _q : Nat) : LensSpace _p _q := PUnit'.unit

/-! ## Path-level loops -/

/-- Loop space at the lens space basepoint. -/
abbrev lensSpaceLoopSpace (p q : Nat) : Type u :=
  Path (A := LensSpace p q) (lensSpaceBase p q) (lensSpaceBase p q)

/-- Fundamental loop at the basepoint. -/
@[simp] noncomputable def lensSpaceLoop (p q : Nat) : lensSpaceLoopSpace p q :=
  Path.stepChain rfl

/-- The fundamental lens-space loop has trivial underlying equality proof. -/
@[simp] theorem lensSpaceLoop_toEq (p q : Nat) :
    (lensSpaceLoop p q).toEq = rfl := by
  simp

/-- Iterate the fundamental loop `n` times. -/
@[simp] noncomputable def lensSpaceLoopPow (p q : Nat) : Nat → lensSpaceLoopSpace p q
  | 0 => Path.refl (lensSpaceBase p q)
  | Nat.succ n => Path.trans (lensSpaceLoop p q) (lensSpaceLoopPow p q n)

/-- Zero iterations of the fundamental loop give the reflexivity path. -/
@[simp] theorem lensSpaceLoopPow_zero (p q : Nat) :
    lensSpaceLoopPow p q 0 = Path.refl (lensSpaceBase p q) := rfl

/-- Successor iteration unfolds to path composition with the generator. -/
noncomputable def lensSpaceLoopPow_succ_path (p q n : Nat) :
    Path (lensSpaceLoopPow p q (Nat.succ n))
      (Path.trans (lensSpaceLoop p q) (lensSpaceLoopPow p q n)) :=
  Path.stepChain rfl

/-- Interpret an element of `Z/p` as a loop path. -/
@[simp] noncomputable def lensSpaceDecodePath (p q : Nat) :
    Zp p → lensSpaceLoopSpace p q :=
  fun x => lensSpaceLoopPow p q x.val

/-- Decoding a residue class computes by its underlying natural representative. -/
noncomputable def lensSpaceDecodePath_val_path (p q : Nat) (x : Zp p) :
    Path (lensSpaceDecodePath p q x) (lensSpaceLoopPow p q x.val) :=
  Path.stepChain rfl

/-! ## Powers of the loop

The raw loops keep all powers of the generator apart, so the relation `l ^ p = 1`
of the lens space does not hold for them.  In the quotient by `RwEq` every loop is
trivial, for every `p`.  The group `Z/p` is put in by definition of
`lensSpacePiOne`; it is not computed from the loops. -/

/-- The power of a sum is the composite of the powers. -/
theorem lensSpaceLoopPow_add (p q m n : Nat) :
    lensSpaceLoopPow p q (m + n) =
      Path.trans (lensSpaceLoopPow p q m) (lensSpaceLoopPow p q n) := by
  induction m with
  | zero => rw [Nat.zero_add]; exact (Path.trans_refl_left _).symm
  | succ m ih =>
    rw [Nat.succ_add]
    show Path.trans _ (lensSpaceLoopPow p q (m + n)) = Path.trans (Path.trans _ _) _
    rw [ih, Path.trans_assoc]

/-- The `n`-th power has `n` steps. -/
theorem lensSpaceLoopPow_length (p q n : Nat) :
    (lensSpaceLoopPow p q n).steps.length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (Path.trans (lensSpaceLoop p q) (lensSpaceLoopPow p q n)).steps.length = n + 1
    rw [Path.trans_steps, List.length_append, ih]
    exact Nat.add_comm 1 n

/-- Different exponents give different loops. -/
theorem lensSpaceLoopPow_inj {p q m n : Nat} :
    lensSpaceLoopPow p q m = lensSpaceLoopPow p q n ↔ m = n := by
  constructor
  · intro h
    have h' := _root_.congrArg (fun l => l.steps.length) h
    simpa only [lensSpaceLoopPow_length] using h'
  · exact _root_.congrArg _

/-- The loops of different classes modulo `p` are different. -/
theorem lensSpaceDecodePath_injective (p q : Nat) :
    Function.Injective (lensSpaceDecodePath p q) := fun _ _ h =>
  Fin.ext (lensSpaceLoopPow_inj.mp h)

/-- The relation of the lens space fails for raw loops, except for `p = 0`. -/
theorem lensSpaceLoopPow_order (p q : Nat) :
    lensSpaceLoopPow p q p = Path.refl (lensSpaceBase p q) ↔ p = 0 :=
  lensSpaceLoopPow_inj (n := 0)

/-- Decoding respects addition exactly for the sums that don't exceed `p`. -/
theorem lensSpaceDecodePath_add (p q : Nat) (x y : Zp p) (hp : 0 < p) :
    Path.trans (lensSpaceDecodePath p q x) (lensSpaceDecodePath p q y) =
        lensSpaceDecodePath p q ⟨(x.val + y.val) % p, Nat.mod_lt _ hp⟩ ↔
      x.val + y.val < p := by
  show Path.trans (lensSpaceLoopPow p q x.val) (lensSpaceLoopPow p q y.val) =
    lensSpaceLoopPow p q ((x.val + y.val) % p) ↔ _
  rw [← lensSpaceLoopPow_add, lensSpaceLoopPow_inj]
  constructor
  · intro h
    rw [h]
    exact Nat.mod_lt _ hp
  · intro h
    exact (Nat.mod_eq_of_lt h).symm

/-- For `p = 2`: twice the generator is the zero class, and the loop is not trivial. -/
theorem lensSpace_two_generator (q : Nat) :
    Path.trans (lensSpaceDecodePath 2 q 1) (lensSpaceDecodePath 2 q 1) ≠
      lensSpaceDecodePath 2 q 0 := by
  intro h
  exact absurd ((lensSpaceDecodePath_add 2 q 1 1 (by decide)).mp h) (by decide)

end CompPath
end Path
end ComputationalPaths
