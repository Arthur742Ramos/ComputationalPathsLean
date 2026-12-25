/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic

/-!
# The bar and James constructions on the monoid of loops

Raw loops at a point under `trans` satisfy the monoid laws as equations, and the inverse
laws only for the empty trace (`loopMul_inv_left_eq_iff`).  This file has three
constructions on this monoid:

1. **Bar construction**: the nerve of the monoid Ω(A,a), with all simplicial identities
   (`BarConstruction.face_face`, `face_degen_lt`, `face_degen_self`, `face_degen_succ`,
   `face_degen_gt`, `degen_degen`)
2. **James construction**: words in loops (`JamesWord`), and their quotient by the
   basepoint relation (`JamesSpace`)
3. **Double loops**: horizontal and vertical composition agree as raw paths
   (`eckmannHilton_eq`), and the product is not commutative on traces
   (`doubleLoopMul_not_comm`)

`RwEq` relates any two parallel paths (`QuotientPathInduction.rweqAny`), so laws that hold
only up to `RwEq` could not fail.  The statements here are equations between raw paths and
can.  The group laws up to `RwEq` are in `LoopSpaceAlgebra`.
-/

namespace ComputationalPaths.Path.Homotopy.LoopSpaceDeep

open ComputationalPaths.Path

universe u

noncomputable section

/-! ## Loop Space Ω(A, a) -/

/-- The based loop space: paths from a to itself. -/
noncomputable def LoopSpace (A : Type u) (a : A) : Type u := Path a a

/-- Loop multiplication is path composition. -/
noncomputable def loopMul {A : Type u} {a : A}
    (p q : LoopSpace A a) : LoopSpace A a :=
  Path.trans p q

/-- Loop identity is the reflexivity path. -/
noncomputable def loopOne {A : Type u} (a : A) : LoopSpace A a :=
  Path.refl a

/-- Loop inverse is path symmetry. -/
noncomputable def loopInv {A : Type u} {a : A}
    (p : LoopSpace A a) : LoopSpace A a :=
  Path.symm p

/-- Left identity: refl · p = p. -/
theorem loopMul_one_left {A : Type u} {a : A} (p : LoopSpace A a) :
    loopMul (loopOne a) p = p :=
  Path.trans_refl_left p

/-- Right identity: p · refl = p. -/
theorem loopMul_one_right {A : Type u} {a : A} (p : LoopSpace A a) :
    loopMul p (loopOne a) = p :=
  Path.trans_refl_right p

/-- The inverse law holds as an equation only when the trace of `p` is empty.  So raw loops
are a monoid and not a group. -/
theorem loopMul_inv_left_eq_iff {A : Type u} {a : A} (p : LoopSpace A a) :
    loopMul (loopInv p) p = loopOne a ↔ Path.steps p = [] := by
  constructor
  · intro h
    have h' : Path.steps (loopInv p) ++ Path.steps p = [] := _root_.congrArg Path.steps h
    exact (List.append_eq_nil_iff.mp h').2
  · intro h
    cases p with
    | mk s e =>
      have h' : s = [] := h
      subst h'
      rfl

/-- Associativity of loop multiplication. -/
theorem loopMul_assoc {A : Type u} {a : A}
    (p q r : LoopSpace A a) :
    loopMul (loopMul p q) r = loopMul p (loopMul q r) :=
  Path.trans_assoc p q r

/-- Two parallel paths with the same trace are equal. -/
theorem path_ext_steps {X : Type u} {x y : X} {p q : Path x y} (h : p.steps = q.steps) :
    p = q := by
  cases p
  cases q
  cases h
  rfl

/-! ## Double Loop Space Ω²(A, a) -/

/-- The double loop space: loops in the loop space. -/
noncomputable def DoubleLoopSpace (A : Type u) (a : A) : Type u :=
  LoopSpace (LoopSpace A a) (loopOne a)

/-- Double loop multiplication (vertical composition): do `α`, then `β`. -/
noncomputable def doubleLoopMul {A : Type u} {a : A}
    (α β : DoubleLoopSpace A a) : DoubleLoopSpace A a :=
  Path.trans α β

/-- Horizontal composition of double loops: whisker `α` with the constant loop on the
right and `β` with the constant loop on the left, and compose. -/
noncomputable def doubleLoopHComp {A : Type u} {a : A}
    (α β : DoubleLoopSpace A a) : DoubleLoopSpace A a :=
  Path.trans
    (Path.congrArg (fun p : Path a a => Path.trans p (Path.refl a)) α)
    (Path.congrArg (fun q : Path a a => Path.trans (Path.refl a) q) β)

/-- The other whiskering order for horizontal composition: `β` first, then `α`. -/
noncomputable def doubleLoopHComp' {A : Type u} {a : A}
    (α β : DoubleLoopSpace A a) : DoubleLoopSpace A a :=
  Path.trans
    (Path.congrArg (fun q : Path a a => Path.trans (Path.refl a) q) β)
    (Path.congrArg (fun p : Path a a => Path.trans p (Path.refl a)) α)

/-- Mapping a function that is pointwise the identity over a trace changes nothing. -/
private theorem map_steps_id {X : Type u} (f : X → X) (hf : ∀ x, f x = x)
    (s : List (ComputationalPaths.Step X)) :
    s.map (ComputationalPaths.Step.map f) = s := by
  have h : f = fun x => x := funext hf
  subst h
  exact Path.steps_map_id s

private theorem whisker_steps {A : Type u} {a : A} (α : DoubleLoopSpace A a) :
    (Path.congrArg (fun p : Path a a => Path.trans p (Path.refl a)) α).steps =
        Path.steps α ∧
      (Path.congrArg (fun q : Path a a => Path.trans (Path.refl a) q) α).steps =
        Path.steps α :=
  ⟨map_steps_id (fun p : Path a a => Path.trans p (Path.refl a)) Path.trans_refl_right _,
    map_steps_id (fun q : Path a a => Path.trans (Path.refl a) q) Path.trans_refl_left _⟩

/-- **The first half of the Eckmann-Hilton argument**: horizontal and vertical composition
    of double loops agree, `α ∗ β = α · β`.  This is an equation between raw paths; it holds because
    the constant loop is a strict unit. -/
theorem eckmannHilton_eq {A : Type u} {a : A}
    (α β : DoubleLoopSpace A a) :
    doubleLoopHComp α β = doubleLoopMul α β := by
  apply path_ext_steps
  have happ : ∀ {s s' t t' : List (ComputationalPaths.Step (Path a a))},
      s = s' → t = t' → s ++ t = s' ++ t' := by
    rintro _ _ _ _ rfl rfl
    rfl
  exact happ (whisker_steps α).1 (whisker_steps β).2

/-- With the other whiskering order the product comes out reversed, `β · α`. -/
theorem eckmannHilton_eq' {A : Type u} {a : A}
    (α β : DoubleLoopSpace A a) :
    doubleLoopHComp' α β = doubleLoopMul β α := by
  apply path_ext_steps
  have happ : ∀ {s s' t t' : List (ComputationalPaths.Step (Path a a))},
      s = s' → t = t' → s ++ t = s' ++ t' := by
    rintro _ _ _ _ rfl rfl
    rfl
  exact happ (whisker_steps β).2 (whisker_steps α).1

/-- On traces the product of double loops is not commutative. -/
theorem doubleLoopMul_not_comm :
    ∃ α β : DoubleLoopSpace Unit (), doubleLoopMul α β ≠ doubleLoopMul β α := by
  let ℓ : Path () () := Path.mk [⟨(), (), rfl⟩] rfl
  refine ⟨Path.mk [⟨Path.refl (), Path.refl (), rfl⟩] rfl, Path.mk [⟨ℓ, ℓ, rfl⟩] rfl, ?_⟩
  intro h
  -- compare the traces of the first entries
  have h' := _root_.congrArg
    (fun p : Path (Path.refl ()) (Path.refl ()) => p.steps.map fun s => s.src.steps.length) h
  have h'' : [0, 1] = [1, 0] := h'
  exact absurd h'' (by decide)

/-! ## James Construction

The James construction on a pointed space `X` is the free monoid on the points of `X`, with
the basepoint identified with the empty word (Hatcher, *Algebraic Topology*, Section 4.J).
Here `X` is the loop space `Ω(A, a)` with basepoint `refl`.  `JamesWord` is the free monoid,
before the identification, and `JamesSpace` is the quotient. -/

/-- Finite words over loops: the free monoid on the set of loops at `a`.  The constant loop
is a letter like any other, so this is not yet the James construction; that is
`JamesSpace`. -/
inductive JamesWord (A : Type u) (a : A) where
  | nil : JamesWord A a
  | cons : LoopSpace A a → JamesWord A a → JamesWord A a

/-- James concatenation. -/
noncomputable def jamesConcat {A : Type u} {a : A}
    (w₁ w₂ : JamesWord A a) : JamesWord A a :=
  match w₁ with
  | .nil => w₂
  | .cons ℓ w => .cons ℓ (jamesConcat w w₂)

/-- James word from a single loop. -/
noncomputable def jamesSingleton {A : Type u} {a : A}
    (ℓ : LoopSpace A a) : JamesWord A a :=
  .cons ℓ .nil

/-- James multiplication: compose all loops in a word. -/
noncomputable def jamesMul {A : Type u} {a : A}
    (w : JamesWord A a) : LoopSpace A a :=
  match w with
  | .nil => loopOne a
  | .cons ℓ w' => loopMul ℓ (jamesMul w')

/-- James multiplication of nil is identity. -/
theorem jamesMul_nil {A : Type u} (a : A) :
    jamesMul (JamesWord.nil : JamesWord A a) = loopOne a := rfl

/-- James multiplication of singleton. -/
theorem jamesMul_singleton {A : Type u} {a : A} (ℓ : LoopSpace A a) :
    jamesMul (jamesSingleton ℓ) = loopMul ℓ (loopOne a) := rfl

/-- James nil is left identity for concatenation. -/
theorem jamesConcat_nil_left {A : Type u} {a : A} (w : JamesWord A a) :
    jamesConcat .nil w = w := rfl

/-- James length. -/
noncomputable def jamesLength {A : Type u} {a : A}
    (w : JamesWord A a) : Nat :=
  match w with
  | .nil => 0
  | .cons _ w' => 1 + jamesLength w'

/-- James nil has length 0. -/
theorem jamesLength_nil {A : Type u} (a : A) :
    jamesLength (JamesWord.nil : JamesWord A a) = 0 := rfl

/-- James singleton has length 1. -/
theorem jamesLength_singleton {A : Type u} {a : A} (ℓ : LoopSpace A a) :
    jamesLength (jamesSingleton ℓ) = 1 := rfl

/-- The product of the loops in a concatenated word is the product of the products. -/
theorem jamesMul_concat {A : Type u} {a : A} (w₁ w₂ : JamesWord A a) :
    jamesMul (jamesConcat w₁ w₂) = loopMul (jamesMul w₁) (jamesMul w₂) := by
  induction w₁ with
  | nil => exact (loopMul_one_left _).symm
  | cons ℓ w ih =>
      show loopMul ℓ (jamesMul (jamesConcat w w₂)) =
        loopMul (loopMul ℓ (jamesMul w)) (jamesMul w₂)
      rw [ih, loopMul_assoc]

/-- The basepoint relation of the James construction: a letter `refl` may be dropped. -/
inductive JamesRel {A : Type u} {a : A} : JamesWord A a → JamesWord A a → Prop where
  | drop (u v : JamesWord A a) :
      JamesRel (jamesConcat u (.cons (loopOne a) v)) (jamesConcat u v)

/-- The James construction on the pointed set of loops at `a`: words in loops, with the
constant loop identified with the empty word. -/
def JamesSpace (A : Type u) (a : A) : Type u :=
  Quot (JamesRel (A := A) (a := a))

/-- In `JamesSpace` the one-letter word `refl` is the empty word. -/
theorem jamesSpace_basepoint {A : Type u} (a : A) :
    (Quot.mk _ (jamesSingleton (loopOne a)) : JamesSpace A a) = Quot.mk _ .nil :=
  Quot.sound (JamesRel.drop .nil .nil)

/-- In `JamesWord` it is not. -/
theorem jamesSingleton_ne_nil {A : Type u} {a : A} (ℓ : LoopSpace A a) :
    jamesSingleton ℓ ≠ .nil := by
  intro h
  cases h

/-- Multiplying out a word gives a well-defined map from the James construction to loops. -/
noncomputable def jamesSpaceMul {A : Type u} {a : A} : JamesSpace A a → LoopSpace A a :=
  Quot.lift jamesMul (by
    rintro _ _ ⟨u, v⟩
    rw [jamesMul_concat, jamesMul_concat]
    exact _root_.congrArg (loopMul (jamesMul u)) (loopMul_one_left (jamesMul v)))

/-- A loop with a nonempty trace is not identified with the empty word. -/
theorem jamesSpace_singleton_ne {A : Type u} {a : A} (ℓ : LoopSpace A a) (h : ℓ ≠ loopOne a) :
    (Quot.mk _ (jamesSingleton ℓ) : JamesSpace A a) ≠ Quot.mk _ .nil := by
  intro e
  apply h
  have e' : loopMul ℓ (loopOne a) = loopOne a := _root_.congrArg jamesSpaceMul e
  rwa [loopMul_one_right] at e'

/-! ## Bar Construction

The bar construction of the monoid `Ω(A, a)` is its nerve: the `n`-simplices are the
`n`-tuples of loops, the inner faces multiply two neighbours, the outer faces drop the first
or the last loop, and the degeneracies insert `refl` (Weibel, *An Introduction to
Homological Algebra*, Section 8.1).  Raw loops under `trans` satisfy the monoid laws as equations, so the
simplicial identities hold as equations. -/

/-- The `i`-th face of a tuple: drop the first loop for `i = 0`, multiply the loops at
places `i` and `i + 1` for an inner `i`, and drop the last loop at the end. -/
noncomputable def barFaceList {A : Type u} {a : A} :
    Nat → List (LoopSpace A a) → List (LoopSpace A a)
  | _, [] => []
  | 0, _ :: xs => xs
  | 1, [_] => []
  | 1, x :: y :: xs => loopMul x y :: xs
  | i + 2, x :: xs => x :: barFaceList (i + 1) xs

/-- The `i`-th degeneracy of a tuple: insert `refl` after the first `i` loops. -/
noncomputable def barDegenList {A : Type u} {a : A} :
    Nat → List (LoopSpace A a) → List (LoopSpace A a)
  | 0, xs => loopOne a :: xs
  | _ + 1, [] => [loopOne a]
  | i + 1, x :: xs => x :: barDegenList i xs

section BarIdentities

variable {A : Type u} {a : A}

theorem barFaceList_length (i : Nat) (l : List (LoopSpace A a)) (h : i ≤ l.length)
    (hl : 0 < l.length) : (barFaceList i l).length + 1 = l.length := by
  induction l generalizing i with
  | nil => exact absurd hl (by simp)
  | cons x xs ih =>
      match i, xs, h, ih with
      | 0, _, _, _ => rfl
      | 1, [], _, _ => rfl
      | 1, _ :: _, _, _ => rfl
      | i + 2, [], h, _ => simp at h
      | i + 2, y :: ys, h, ih =>
          have := ih (i + 1) (by simpa using h) (by simp)
          simpa [barFaceList] using this

theorem barDegenList_length (i : Nat) (l : List (LoopSpace A a)) :
    (barDegenList i l).length = l.length + 1 := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i => simp [barDegenList, ih i]

/-- `dᵢ dⱼ = dⱼ₋₁ dᵢ` for `i < j`, with `j = k + 1`. -/
theorem barFaceList_face (i k : Nat) (hik : i ≤ k) (l : List (LoopSpace A a)) :
    barFaceList i (barFaceList (k + 1) l) = barFaceList k (barFaceList i l) := by
  induction l generalizing i k with
  | nil => simp [barFaceList]
  | cons x xs ih =>
      match i, k, hik with
      | 0, 0, _ =>
          match xs with
          | [] => rfl
          | _ :: _ => rfl
      | 0, _ + 1, _ => rfl
      | 1, 1, _ =>
          match xs with
          | [] => rfl
          | [_] => rfl
          | y :: z :: zs =>
              show loopMul x (loopMul y z) :: zs = loopMul (loopMul x y) z :: zs
              rw [loopMul_assoc]
      | 1, k + 2, _ =>
          match xs with
          | [] => rfl
          | _ :: _ => rfl
      | i + 2, k + 2, h =>
          show x :: barFaceList (i + 1) (barFaceList (k + 2) xs) =
            x :: barFaceList (k + 1) (barFaceList (i + 1) xs)
          rw [ih (i + 1) (k + 1) (by omega)]

/-- `dᵢ sⱼ = sⱼ₋₁ dᵢ` for `i < j`, with `j = k + 1`. -/
theorem barFaceList_degen_lt (i k : Nat) (hik : i ≤ k) (l : List (LoopSpace A a))
    (hl : k + 1 ≤ l.length) :
    barFaceList i (barDegenList (k + 1) l) = barDegenList k (barFaceList i l) := by
  induction l generalizing i k with
  | nil => simp at hl
  | cons x xs ih =>
      match i, k, hik with
      | 0, _, _ => rfl
      | 1, k + 1, _ =>
          match xs, hl with
          | [], hl => simp at hl
          | _ :: _, _ => rfl
      | i + 2, k + 1, h =>
          show x :: barFaceList (i + 1) (barDegenList (k + 1) xs) =
            x :: barDegenList k (barFaceList (i + 1) xs)
          rw [ih (i + 1) k (by omega) (by simpa using hl)]

/-- `dⱼ sⱼ = id`. -/
theorem barFaceList_degen_self (j : Nat) (l : List (LoopSpace A a)) (hl : j ≤ l.length) :
    barFaceList j (barDegenList j l) = l := by
  induction l generalizing j with
  | nil =>
      have : j = 0 := by simpa using hl
      subst this
      rfl
  | cons x xs ih =>
      match j with
      | 0 => rfl
      | 1 =>
          show loopMul x (loopOne a) :: xs = x :: xs
          rw [loopMul_one_right]
      | j + 2 =>
          show x :: barFaceList (j + 1) (barDegenList (j + 1) xs) = x :: xs
          rw [ih (j + 1) (by simpa using hl)]

/-- `dⱼ₊₁ sⱼ = id`. -/
theorem barFaceList_degen_succ (j : Nat) (l : List (LoopSpace A a)) (hl : j ≤ l.length) :
    barFaceList (j + 1) (barDegenList j l) = l := by
  induction l generalizing j with
  | nil =>
      have : j = 0 := by simpa using hl
      subst this
      rfl
  | cons x xs ih =>
      match j with
      | 0 =>
          show loopMul (loopOne a) x :: xs = x :: xs
          rw [loopMul_one_left]
      | j + 1 =>
          show x :: barFaceList (j + 1) (barDegenList j xs) = x :: xs
          rw [ih j (by simpa using hl)]

/-- `dᵢ sⱼ = sⱼ dᵢ₋₁` for `i > j + 1`, with `i = k + 2`. -/
theorem barFaceList_degen_gt (j k : Nat) (hjk : j ≤ k) (l : List (LoopSpace A a)) :
    barFaceList (k + 2) (barDegenList j l) = barDegenList j (barFaceList (k + 1) l) := by
  induction l generalizing j k with
  | nil => cases j <;> simp [barFaceList, barDegenList]
  | cons x xs ih =>
      match j, k, hjk with
      | 0, _, _ => rfl
      | j + 1, k + 1, h =>
          show x :: barFaceList (k + 2) (barDegenList j xs) =
            x :: barDegenList j (barFaceList (k + 1) xs)
          rw [ih j k (by omega)]

/-- `sᵢ sⱼ = sⱼ₊₁ sᵢ` for `i ≤ j`. -/
theorem barDegenList_degen (i j : Nat) (hij : i ≤ j) (l : List (LoopSpace A a)) :
    barDegenList i (barDegenList j l) = barDegenList (j + 1) (barDegenList i l) := by
  induction l generalizing i j with
  | nil =>
      match i, j, hij with
      | 0, _, _ => rfl
      | i + 1, j + 1, _ => cases i <;> rfl
  | cons x xs ih =>
      match i, j, hij with
      | 0, _, _ => rfl
      | i + 1, j + 1, h =>
          show x :: barDegenList i (barDegenList j xs) =
            x :: barDegenList (j + 1) (barDegenList i xs)
          rw [ih i j (by omega)]

end BarIdentities

/-- `n`-tuples of loops at `a`. -/
def BarSimplex (A : Type u) (a : A) (n : Nat) : Type u :=
  { l : List (LoopSpace A a) // l.length = n }

/-- The faces of the nerve. -/
noncomputable def barFace {A : Type u} {a : A} {n : Nat} (i : Fin (n + 2))
    (x : BarSimplex A a (n + 1)) : BarSimplex A a n :=
  ⟨barFaceList i.1 x.1, by
    have h := barFaceList_length i.1 x.1 (by rw [x.2]; omega) (by rw [x.2]; omega)
    rw [x.2] at h
    omega⟩

/-- The degeneracies of the nerve. -/
noncomputable def barDegen {A : Type u} {a : A} {n : Nat} (i : Fin (n + 1))
    (x : BarSimplex A a n) : BarSimplex A a (n + 1) :=
  ⟨barDegenList i.1 x.1, by rw [barDegenList_length, x.2]⟩

/-- A model of the bar construction of `Ω(A, a)`: levels with face and degeneracy maps, and
a levelwise bijection with the tuples of loops that respects them.  The standard model is
`loopBar`.  The simplicial identities follow (`BarConstruction.face_face` and the lemmas
after it). -/
structure BarConstruction (A : Type u) (a : A) where
  /-- The set of n-simplices. -/
  simplex : Nat → Type u
  /-- Face maps -/
  face : {n : Nat} → Fin (n + 2) → simplex (n + 1) → simplex n
  /-- Degeneracy maps -/
  degen : {n : Nat} → Fin (n + 1) → simplex n → simplex (n + 1)
  /-- The n-tuple of loops that belongs to a simplex. -/
  toTuple : {n : Nat} → simplex n → BarSimplex A a n
  /-- The simplex with a given tuple of loops. -/
  ofTuple : {n : Nat} → BarSimplex A a n → simplex n
  /-- A simplex is determined by its tuple. -/
  ofTuple_toTuple : ∀ {n : Nat} (x : simplex n), ofTuple (toTuple x) = x
  /-- Every tuple occurs. -/
  toTuple_ofTuple : ∀ {n : Nat} (t : BarSimplex A a n), toTuple (ofTuple t) = t
  /-- Faces are the faces of the nerve. -/
  toTuple_face : ∀ {n : Nat} (i : Fin (n + 2)) (x : simplex (n + 1)),
    toTuple (face i x) = barFace i (toTuple x)
  /-- Degeneracies are the degeneracies of the nerve. -/
  toTuple_degen : ∀ {n : Nat} (i : Fin (n + 1)) (x : simplex n),
    toTuple (degen i x) = barDegen i (toTuple x)

/-- The bar construction of `Ω(A, a)`: the simplices are the tuples of loops. -/
noncomputable def loopBar (A : Type u) (a : A) : BarConstruction A a where
  simplex := BarSimplex A a
  face := barFace
  degen := barDegen
  toTuple := fun x => x
  ofTuple := fun x => x
  ofTuple_toTuple := fun _ => rfl
  toTuple_ofTuple := fun _ => rfl
  toTuple_face := fun _ _ => rfl
  toTuple_degen := fun _ _ => rfl

namespace BarConstruction

variable {A : Type u} {a : A} (B : BarConstruction A a)

/-- Two simplices with the same loops are equal. -/
theorem ext_tuple {n : Nat} {x y : B.simplex n}
    (h : (B.toTuple x).1 = (B.toTuple y).1) : x = y := by
  rw [← B.ofTuple_toTuple x, ← B.ofTuple_toTuple y, Subtype.ext h]

/-- `dᵢ dⱼ = dⱼ₋₁ dᵢ` for `i < j`, with `j = k + 1`. -/
theorem face_face {n i k : Nat} (hik : i ≤ k) (hk : k < n + 2) (x : B.simplex (n + 2)) :
    B.face ⟨i, by omega⟩ (B.face ⟨k + 1, by omega⟩ x) =
      B.face ⟨k, hk⟩ (B.face ⟨i, by omega⟩ x) := by
  apply B.ext_tuple
  simp only [B.toTuple_face]
  exact barFaceList_face i k hik _

/-- `dᵢ sⱼ = sⱼ₋₁ dᵢ` for `i < j`, with `j = k + 1`. -/
theorem face_degen_lt {n i k : Nat} (hik : i ≤ k) (hk : k < n + 1) (x : B.simplex (n + 1)) :
    B.face ⟨i, by omega⟩ (B.degen ⟨k + 1, by omega⟩ x) =
      B.degen ⟨k, hk⟩ (B.face ⟨i, by omega⟩ x) := by
  apply B.ext_tuple
  simp only [B.toTuple_face, B.toTuple_degen]
  exact barFaceList_degen_lt i k hik _ (by rw [(B.toTuple x).2]; omega)

/-- `dⱼ sⱼ = id`. -/
theorem face_degen_self {n j : Nat} (hj : j < n + 1) (x : B.simplex n) :
    B.face ⟨j, by omega⟩ (B.degen ⟨j, hj⟩ x) = x := by
  apply B.ext_tuple
  simp only [B.toTuple_face, B.toTuple_degen]
  exact barFaceList_degen_self j _ (by rw [(B.toTuple x).2]; omega)

/-- `dⱼ₊₁ sⱼ = id`. -/
theorem face_degen_succ {n j : Nat} (hj : j < n + 1) (x : B.simplex n) :
    B.face ⟨j + 1, by omega⟩ (B.degen ⟨j, hj⟩ x) = x := by
  apply B.ext_tuple
  simp only [B.toTuple_face, B.toTuple_degen]
  exact barFaceList_degen_succ j _ (by rw [(B.toTuple x).2]; omega)

/-- `dᵢ sⱼ = sⱼ dᵢ₋₁` for `i > j + 1`, with `i = k + 2`. -/
theorem face_degen_gt {n j k : Nat} (hjk : j ≤ k) (hk : k < n + 1) (x : B.simplex (n + 1)) :
    B.face ⟨k + 2, by omega⟩ (B.degen ⟨j, by omega⟩ x) =
      B.degen ⟨j, by omega⟩ (B.face ⟨k + 1, by omega⟩ x) := by
  apply B.ext_tuple
  simp only [B.toTuple_face, B.toTuple_degen]
  exact barFaceList_degen_gt j k hjk _

/-- `sᵢ sⱼ = sⱼ₊₁ sᵢ` for `i ≤ j`. -/
theorem degen_degen {n i j : Nat} (hij : i ≤ j) (hj : j < n + 1) (x : B.simplex n) :
    B.degen ⟨i, by omega⟩ (B.degen ⟨j, hj⟩ x) =
      B.degen ⟨j + 1, by omega⟩ (B.degen ⟨i, by omega⟩ x) := by
  apply B.ext_tuple
  simp only [B.toTuple_degen]
  exact barDegenList_degen i j hij _

/-- The faces of the 2-simplex `(p, q)` are `q`, `p · q` and `p`. -/
theorem loopBar_faces (p q : LoopSpace A a) :
    ((loopBar A a).face (n := 1) 0 ⟨[p, q], rfl⟩).1 = [q] ∧
    ((loopBar A a).face (n := 1) 1 ⟨[p, q], rfl⟩).1 = [loopMul p q] ∧
    ((loopBar A a).face (n := 1) 2 ⟨[p, q], rfl⟩).1 = [p] :=
  ⟨rfl, rfl, rfl⟩

end BarConstruction

end

end ComputationalPaths.Path.Homotopy.LoopSpaceDeep
