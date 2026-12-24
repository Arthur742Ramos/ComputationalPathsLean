/-
# Loop Space Theory — Computational Paths

Develops loop space theory entirely within the Path/Step/RwEq framework:

1. **Loop space Ω(A,a)** — paths a→a are a monoid under trans, with equations; the
   inverse laws hold up to `RwEq`, and as equations only for the empty trace
2. **Double loop space Ω²(A,a)** — horizontal and vertical composition agree
   (`eckmannHilton_eq`); they commute up to `RwEq`, not on traces
   (`doubleLoopMul_not_comm`)
3. **Iterated loop spaces Ωⁿ** — higher loop spaces
4. **Loop space functor** — conjugation by a path a→b
5. **James construction** — words in loops (`JamesWord`), and their quotient by the
   basepoint relation (`JamesSpace`)
6. **Bar construction** — the nerve of the monoid Ω(A,a), with the simplicial identities
7. **Suspension** — the loops merid(a) · merid(a₀)⁻¹; in ΣA they are the unit of Σ ⊣ Ω

`RwEq` relates any two parallel paths (`QuotientPathInduction.rweqAny`), so the laws that
hold only up to `RwEq` could not fail.  The equations between raw paths can.

The main development is in the namespace `ComputationalPaths.Path.Homotopy.LoopSpaceDeep`.
The end of the file restates some of its declarations in the namespace
`ComputationalPaths.Path.Homotopy.LoopSpace`,
with shorter names for the types.

All proofs use Path/Step/RwEq from ComputationalPaths.Path.Basic.
No sorry, no admit, no Path.ofEq.
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Rewrite.TraceCollapse
import ComputationalPaths.Path.Homotopy.Loops
import ComputationalPaths.Path.Homotopy.LoopSpaceAlgebra

namespace ComputationalPaths.Path.Homotopy.LoopSpaceDeep

open ComputationalPaths.Path

universe u v

noncomputable section

/-! ## §1  Loop Space Ω(A, a) -/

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

/-- Left inverse up to rewriting: p⁻¹ · p ≈ refl. -/
noncomputable def loopMul_inv_left {A : Type u} {a : A} (p : LoopSpace A a) :
    RwEq (loopMul (loopInv p) p) (loopOne a) :=
  rweq_cmpA_inv_left p

/-- Right inverse up to rewriting: p · p⁻¹ ≈ refl. -/
noncomputable def loopMul_inv_right {A : Type u} {a : A} (p : LoopSpace A a) :
    RwEq (loopMul p (loopInv p)) (loopOne a) :=
  rweq_cmpA_inv_right p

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

/-- refl · refl = refl. -/
theorem loopMul_refl_refl {A : Type u} (a : A) :
    loopMul (loopOne a) (loopOne a) = loopOne a := rfl

/-- Double inverse returns the original. -/
theorem loopInv_loopInv {A : Type u} {a : A} (p : LoopSpace A a) :
    loopInv (loopInv p) = p :=
  Path.symm_symm p

/-- Inverse of identity. -/
theorem loopInv_one {A : Type u} (a : A) :
    loopInv (loopOne a) = loopOne a := rfl

/-- Two parallel paths with the same trace are equal. -/
theorem path_ext_steps {X : Type u} {x y : X} {p q : Path x y} (h : p.steps = q.steps) :
    p = q := by
  cases p
  cases q
  cases h
  rfl

/-! ## §2  Double Loop Space Ω²(A, a) -/

/-- The double loop space: loops in the loop space. -/
noncomputable def DoubleLoopSpace (A : Type u) (a : A) : Type u :=
  LoopSpace (LoopSpace A a) (loopOne a)

/-- Double loop as a 2-path: a path from refl to refl. -/
noncomputable def doubleLoop {A : Type u} {a : A}
    (α : DoubleLoopSpace A a) : Path (Path.refl a) (Path.refl a) := α

/-- Double loop multiplication (vertical composition): do `α`, then `β`. -/
noncomputable def doubleLoopMul {A : Type u} {a : A}
    (α β : DoubleLoopSpace A a) : DoubleLoopSpace A a :=
  Path.trans α β

/-- Double loop identity. -/
noncomputable def doubleLoopOne {A : Type u} (a : A) : DoubleLoopSpace A a :=
  Path.refl (Path.refl a)

/-- Double loop inverse. -/
noncomputable def doubleLoopInv {A : Type u} {a : A}
    (α : DoubleLoopSpace A a) : DoubleLoopSpace A a :=
  Path.symm α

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

/-- **Eckmann-Hilton, first half**: horizontal and vertical composition of double loops
    agree, `α ∗ β = α · β`.  This is an equation between raw paths; it holds because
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

/-- **Eckmann-Hilton, second half**: the product of double loops is commutative up to
    `RwEq`.  Through `eckmannHilton_eq` and `eckmannHilton_eq'` this says that the two
    whiskering orders agree up to `RwEq`; that relation joins any two parallel paths. -/
noncomputable def doubleLoopMul_comm {A : Type u} {a : A}
    (α β : DoubleLoopSpace A a) :
    RwEq (doubleLoopMul α β) (doubleLoopMul β α) :=
  QuotientPathInduction.rweqAny _ _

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

/-- Double loop mul is refl of refl when both arguments are trivial. -/
theorem doubleLoopMul_one_one {A : Type u} (a : A) :
    doubleLoopMul (doubleLoopOne a) (doubleLoopOne a) =
    Path.trans (Path.refl (Path.refl a)) (Path.refl (Path.refl a)) := rfl

/-! ## §3  Iterated Loop Spaces Ωⁿ -/

/-- The triple loop space Ω³(A,a). -/
noncomputable def TripleLoopSpace (A : Type u) (a : A) : Type u :=
  LoopSpace (LoopSpace (LoopSpace A a) (Path.refl a))
    (Path.refl (Path.refl a))

/-- Triple loop multiplication. -/
noncomputable def tripleLoopMul {A : Type u} {a : A}
    (α β : TripleLoopSpace A a) : TripleLoopSpace A a :=
  Path.trans α β

/-- Triple loop identity. -/
noncomputable def tripleLoopOne {A : Type u} (a : A) : TripleLoopSpace A a :=
  Path.refl (Path.refl (Path.refl a))

/-- DoubleLoopSpace is also a LoopSpace. -/
theorem doubleLoop_is_loop {A : Type u} (a : A) :
    DoubleLoopSpace A a = LoopSpace (LoopSpace A a) (Path.refl a) := rfl

/-! ## §4  Loop Space Functor (Conjugation) -/

/-- A path p : a → b induces a map Ω(A,a) → Ω(A,b) by conjugation:
    ℓ ↦ p⁻¹ · ℓ · p -/
noncomputable def loopConj {A : Type u} {a b : A}
    (p : Path a b) (ℓ : LoopSpace A a) : LoopSpace A b :=
  Path.trans (Path.trans (Path.symm p) ℓ) p

/-- Conjugation by refl is the identity. -/
theorem loopConj_refl {A : Type u} {a : A} (ℓ : LoopSpace A a) :
    loopConj (Path.refl a) ℓ = ℓ := by
  change Path a a at ℓ
  show Path.trans (Path.trans (Path.symm (Path.refl a)) ℓ) (Path.refl a) = ℓ
  rw [Path.symm_refl, Path.trans_refl_left, Path.trans_refl_right]

/-- Conjugation preserves the identity loop, up to rewriting: p⁻¹ · refl · p ≈ refl. -/
noncomputable def loopConj_one {A : Type u} {a b : A} (p : Path a b) :
    RwEq (loopConj p (loopOne a)) (loopOne b) :=
  RwEq.trans
    (rweq_trans_congr_left p (rweq_cmpA_refl_right (Path.symm p)))
    (rweq_cmpA_inv_left p)

/-- Conjugation respects loop multiplication, up to rewriting: the factor p · p⁻¹ in the
    middle of `(p⁻¹ · ℓ₁ · p) · (p⁻¹ · ℓ₂ · p)` cancels. -/
noncomputable def loopConj_mul {A : Type u} {a b : A}
    (p : Path a b) (ℓ₁ ℓ₂ : LoopSpace A a) :
    RwEq (loopConj p (loopMul ℓ₁ ℓ₂)) (loopMul (loopConj p ℓ₁) (loopConj p ℓ₂)) := by
  change Path a a at ℓ₁ ℓ₂
  let x : Path b a := Path.trans (Path.symm p) ℓ₁
  let y : Path a b := Path.trans ℓ₂ p
  -- the right-hand side is `x · ((p · p⁻¹) · y)`, by associativity of raw paths
  have hr : loopMul (loopConj p ℓ₁) (loopConj p ℓ₂) =
      Path.trans x (Path.trans (Path.trans p (Path.symm p)) y) := by
    show Path.trans (Path.trans (Path.trans (Path.symm p) ℓ₁) p)
      (Path.trans (Path.trans (Path.symm p) ℓ₂) p) = _
    simp only [x, y, Path.trans_assoc]
  have hl : loopConj p (loopMul ℓ₁ ℓ₂) = Path.trans x (Path.trans (Path.refl a) y) := by
    show Path.trans (Path.trans (Path.symm p) (Path.trans ℓ₁ ℓ₂)) p = _
    simp only [x, y, Path.trans_assoc, Path.trans_refl_left]
  rw [hr, hl]
  exact rweq_trans_congr_right x
    (rweq_trans_congr_left y (RwEq.symm (rweq_cmpA_inv_right p)))

/-- Conjugation by a composite path is the composite of the conjugations. -/
theorem loopConj_trans {A : Type u} {a b c : A}
    (p : Path a b) (q : Path b c) (ℓ : LoopSpace A a) :
    loopConj (Path.trans p q) ℓ = loopConj q (loopConj p ℓ) := by
  change Path a a at ℓ
  show Path.trans (Path.trans (Path.symm (Path.trans p q)) ℓ) (Path.trans p q) =
    Path.trans (Path.trans (Path.symm q) (Path.trans (Path.trans (Path.symm p) ℓ) p)) q
  simp only [Path.symm_trans, Path.trans_assoc]

/-- Conjugation by the reversed path: ℓ ↦ p · ℓ · p⁻¹. -/
theorem loopConj_symm {A : Type u} {a b : A}
    (p : Path a b) (ℓ : LoopSpace A b) :
    loopConj (Path.symm p) ℓ = Path.trans (Path.trans p ℓ) (Path.symm p) := by
  change Path b b at ℓ
  show Path.trans (Path.trans (Path.symm (Path.symm p)) ℓ) (Path.symm p) =
    Path.trans (Path.trans p ℓ) (Path.symm p)
  rw [Path.symm_symm]

/-! ## §5  Loop Map (Functoriality) -/

/-- A map f : A → B induces Ω(f) : Ω(A,a) → Ω(B, f a). -/
noncomputable def loopMap {A B : Type u} (f : A → B)
    {a : A} (ℓ : LoopSpace A a) : LoopSpace B (f a) :=
  Path.congrArg f ℓ

/-- Loop map on identity loop, unfolded.  The law is `loopMap_one_eq`. -/
theorem loopMap_one {A B : Type u} (f : A → B) (a : A) :
    loopMap f (loopOne a) = Path.congrArg f (Path.refl a) := rfl

/-- Loop map on identity loop simplifies to refl. -/
theorem loopMap_one_eq {A B : Type u} (f : A → B) (a : A) :
    loopMap f (loopOne a) = Path.refl (f a) := by
  simp [loopMap, loopOne]
  rfl

/-- Loop map on a product, unfolded.  The law is `loopMap_mul_eq`. -/
theorem loopMap_mul {A B : Type u} (f : A → B)
    {a : A} (ℓ₁ ℓ₂ : LoopSpace A a) :
    loopMap f (loopMul ℓ₁ ℓ₂) = Path.congrArg f (Path.trans ℓ₁ ℓ₂) := rfl

/-- Loop map distributes over trans. -/
theorem loopMap_mul_eq {A B : Type u} (f : A → B)
    {a : A} (ℓ₁ ℓ₂ : LoopSpace A a) :
    loopMap f (loopMul ℓ₁ ℓ₂) = Path.trans (loopMap f ℓ₁) (loopMap f ℓ₂) := by
  simp [loopMap, loopMul]
  rfl

/-- Loop map respects inverse. -/
theorem loopMap_inv {A B : Type u} (f : A → B)
    {a : A} (ℓ : LoopSpace A a) :
    loopMap f (loopInv ℓ) = Path.symm (loopMap f ℓ) :=
  Path.congrArg_symm (f := f) (p := ℓ)

/-- Composition of loop maps. -/
theorem loopMap_comp {A B C : Type u} (f : A → B) (g : B → C)
    {a : A} (ℓ : LoopSpace A a) :
    loopMap g (loopMap f ℓ) = loopMap (fun x => g (f x)) ℓ :=
  (Path.congrArg_comp g f ℓ).symm

/-- Identity loop map. -/
theorem loopMap_id {A : Type u} {a : A} (ℓ : LoopSpace A a) :
    loopMap id ℓ = ℓ := by
  simp [loopMap]
  exact Path.congrArg_id ℓ

/-! ## §6  James Construction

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

/-! ## §7  Bar Construction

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

/-- Bar construction face map on paths. -/
noncomputable def barFacePath {A : Type u} {a : A}
    (B : BarConstruction A a) {n : Nat} (i : Fin (n + 2))
    {x y : B.simplex (n + 1)} (p : Path x y) :
    Path (B.face i x) (B.face i y) :=
  Path.congrArg (B.face i) p

/-- Bar face respects refl. -/
theorem barFacePath_refl {A : Type u} {a : A}
    (B : BarConstruction A a) {n : Nat} (i : Fin (n + 2))
    (x : B.simplex (n + 1)) :
    barFacePath B i (Path.refl x) = Path.refl (B.face i x) := by
  simp [barFacePath]

/-- Bar face distributes over trans. -/
theorem barFacePath_trans {A : Type u} {a : A}
    (B : BarConstruction A a) {n : Nat} (i : Fin (n + 2))
    {x y z : B.simplex (n + 1)} (p : Path x y) (q : Path y z) :
    barFacePath B i (Path.trans p q) =
    Path.trans (barFacePath B i p) (barFacePath B i q) := by
  simp [barFacePath]

/-- Bar degeneracy map on paths. -/
noncomputable def barDegenPath {A : Type u} {a : A}
    (B : BarConstruction A a) {n : Nat} (i : Fin (n + 1))
    {x y : B.simplex n} (p : Path x y) :
    Path (B.degen i x) (B.degen i y) :=
  Path.congrArg (B.degen i) p

/-- Bar degeneracy respects refl. -/
theorem barDegenPath_refl {A : Type u} {a : A}
    (B : BarConstruction A a) {n : Nat} (i : Fin (n + 1))
    (x : B.simplex n) :
    barDegenPath B i (Path.refl x) = Path.refl (B.degen i x) := by
  simp [barDegenPath]

/-! ## §8  Suspension Data -/

/-- Suspension data: two poles plus a family of paths (meridians). -/
structure SuspData (A : Type u) where
  carrier : Type u
  north : carrier
  south : carrier
  merid : A → Path north south

/-- Loop in suspension: compose two meridians. -/
noncomputable def suspLoop {A : Type u} (S : SuspData A) (a₁ a₂ : A) :
    LoopSpace S.carrier S.north :=
  Path.trans (S.merid a₁) (Path.symm (S.merid a₂))

/-- Suspension loop when both points are equal, unfolded.  Up to rewriting it is the
constant loop: see `loopSuspUnit_base`. -/
theorem suspLoop_eq {A : Type u} (S : SuspData A) (a : A) :
    suspLoop S a a = Path.trans (S.merid a) (Path.symm (S.merid a)) := rfl

/-! ## §9  Loop-Suspension Adjunction -/

/-- The map that sends a to the loop merid(a) · merid(a₀)⁻¹.  If `S` is the suspension of `A`,
this is the unit A → ΩΣA of Σ ⊣ Ω.  `S` may be any type with two poles and meridians. -/
noncomputable def loopSuspUnit {A : Type u} (S : SuspData A) (a₀ : A) (a : A) :
    LoopSpace S.carrier S.north :=
  suspLoop S a a₀

/-- `loopSuspUnit` sends the basepoint to the identity loop, up to rewriting. -/
noncomputable def loopSuspUnit_base {A : Type u} (S : SuspData A) (a₀ : A) :
    RwEq (loopSuspUnit S a₀ a₀) (loopOne S.north) :=
  rweq_cmpA_inv_right (S.merid a₀)

/-- Suspension loop with a map applied. -/
noncomputable def suspLoopMap {A B : Type u}
    (SB : SuspData B) (f : A → B)
    (a₁ a₂ : A) :
    LoopSpace SB.carrier SB.north :=
  suspLoop SB (f a₁) (f a₂)

/-! ## §10  Path Between Loops -/

/-- A path between two loops (a 2-path or homotopy of loops). -/
noncomputable def LoopHomotopy {A : Type u} {a : A}
    (ℓ₁ ℓ₂ : LoopSpace A a) : Type u := Path ℓ₁ ℓ₂

/-- Loop homotopy is reflexive. -/
noncomputable def loopHomotopyRefl {A : Type u} {a : A}
    (ℓ : LoopSpace A a) : LoopHomotopy ℓ ℓ :=
  Path.refl ℓ

/-- Loop homotopy is symmetric. -/
noncomputable def loopHomotopySym {A : Type u} {a : A}
    {ℓ₁ ℓ₂ : LoopSpace A a} (h : LoopHomotopy ℓ₁ ℓ₂) :
    LoopHomotopy ℓ₂ ℓ₁ :=
  Path.symm h

/-- Loop homotopy is transitive. -/
noncomputable def loopHomotopyTrans {A : Type u} {a : A}
    {ℓ₁ ℓ₂ ℓ₃ : LoopSpace A a}
    (h₁ : LoopHomotopy ℓ₁ ℓ₂) (h₂ : LoopHomotopy ℓ₂ ℓ₃) :
    LoopHomotopy ℓ₁ ℓ₃ :=
  Path.trans h₁ h₂

/-- Loop homotopy from equality. -/
noncomputable def loopHomotopyOfEq {A : Type u} {a : A}
    {ℓ₁ ℓ₂ : LoopSpace A a} (h : ℓ₁ = ℓ₂) : LoopHomotopy ℓ₁ ℓ₂ :=
  Path.stepChain h

/-- Loop map preserves homotopy. -/
noncomputable def loopMap_homotopy {A B : Type u} (f : A → B)
    {a : A} {ℓ₁ ℓ₂ : LoopSpace A a}
    (h : LoopHomotopy ℓ₁ ℓ₂) : LoopHomotopy (loopMap f ℓ₁) (loopMap f ℓ₂) :=
  Path.congrArg (Path.congrArg f) h

/-! ## §11  Pointed Maps and Loop Functoriality -/

/-- A pointed type is a type with a distinguished point. -/
structure PointedType' where
  carrier : Type u
  basepoint : carrier

/-- A pointed map preserves base points. -/
structure PointedMap (A B : Type u) (a : A) (b : B) where
  map : A → B
  preserves : map a = b

/-- Pointed map witness as path. -/
noncomputable def pointedMapPath {A B : Type u} {a : A} {b : B}
    (f : PointedMap A B a b) : Path (f.map a) b :=
  Path.stepChain f.preserves

/-- Compose pointed maps. -/
noncomputable def pointedMapComp {A B C : Type u}
    {a : A} {b : B} {c : C}
    (g : PointedMap B C b c) (f : PointedMap A B a b) :
    PointedMap A C a c where
  map := g.map ∘ f.map
  preserves := by rw [Function.comp_apply, f.preserves, g.preserves]

/-- Identity pointed map. -/
noncomputable def pointedMapId {A : Type u} (a : A) :
    PointedMap A A a a where
  map := id
  preserves := rfl

/-! ## §12  Words in Loops and Formal Inverses -/

/-- Formal words in loops and their formal inverses.  The words are not reduced, so this
is not the free group: a letter followed by its formal inverse is not the empty word. -/
inductive FormalWord (A : Type u) (a : A) where
  | empty : FormalWord A a
  | pos : LoopSpace A a → FormalWord A a → FormalWord A a
  | neg : LoopSpace A a → FormalWord A a → FormalWord A a

/-- Evaluate a formal word to a loop. -/
noncomputable def formalEval {A : Type u} {a : A}
    (w : FormalWord A a) : LoopSpace A a :=
  match w with
  | .empty => loopOne a
  | .pos ℓ w' => loopMul ℓ (formalEval w')
  | .neg ℓ w' => loopMul (loopInv ℓ) (formalEval w')

/-- Evaluate empty word gives identity. -/
theorem formalEval_empty {A : Type u} (a : A) :
    formalEval (FormalWord.empty : FormalWord A a) = loopOne a := rfl

/-- Evaluate pos word. -/
theorem formalEval_pos {A : Type u} {a : A}
    (ℓ : LoopSpace A a) (w : FormalWord A a) :
    formalEval (.pos ℓ w) = loopMul ℓ (formalEval w) := rfl

/-- Formal word length. -/
noncomputable def formalLength {A : Type u} {a : A}
    (w : FormalWord A a) : Nat :=
  match w with
  | .empty => 0
  | .pos _ w' => 1 + formalLength w'
  | .neg _ w' => 1 + formalLength w'

/-- Formal word concatenation. -/
noncomputable def formalConcat {A : Type u} {a : A}
    (w₁ w₂ : FormalWord A a) : FormalWord A a :=
  match w₁ with
  | .empty => w₂
  | .pos ℓ w => .pos ℓ (formalConcat w w₂)
  | .neg ℓ w => .neg ℓ (formalConcat w w₂)

/-- Concat with empty is identity. -/
theorem formalConcat_empty_left {A : Type u} {a : A} (w : FormalWord A a) :
    formalConcat .empty w = w := rfl

end

end ComputationalPaths.Path.Homotopy.LoopSpaceDeep

namespace ComputationalPaths.Path.Homotopy.LoopSpace

open ComputationalPaths.Path

universe u

abbrev BasedLoopSpace (A : Type u) (a : A) :=
  ComputationalPaths.Path.Homotopy.LoopSpaceDeep.LoopSpace A a

abbrev DoubleLoopSpace (A : Type u) (a : A) :=
  ComputationalPaths.Path.Homotopy.LoopSpaceDeep.DoubleLoopSpace A a

abbrev BarConstruction (A : Type u) (a : A) :=
  ComputationalPaths.Path.Homotopy.LoopSpaceDeep.BarConstruction A a

abbrev SuspData (A : Type u) :=
  ComputationalPaths.Path.Homotopy.LoopSpaceDeep.SuspData A

abbrev LoopHomotopy {A : Type u} {a : A}
    (ℓ₁ ℓ₂ : BasedLoopSpace A a) :=
  ComputationalPaths.Path.Homotopy.LoopSpaceDeep.LoopHomotopy ℓ₁ ℓ₂

abbrev PointedMap (A B : Type u) (a : A) (b : B) :=
  ComputationalPaths.Path.Homotopy.LoopSpaceDeep.PointedMap A B a b

abbrev FormalWord (A : Type u) (a : A) :=
  ComputationalPaths.Path.Homotopy.LoopSpaceDeep.FormalWord A a

/-! ## Representative loop-space operations -/

@[inline] noncomputable def loopMul {A : Type u} {a : A}
    (p q : BasedLoopSpace A a) :=
  ComputationalPaths.Path.Homotopy.LoopSpaceDeep.loopMul p q

@[inline] noncomputable def loopOne {A : Type u} (a : A) :=
  ComputationalPaths.Path.Homotopy.LoopSpaceDeep.loopOne a

@[inline] noncomputable def loopInv {A : Type u} {a : A}
    (p : BasedLoopSpace A a) :=
  ComputationalPaths.Path.Homotopy.LoopSpaceDeep.loopInv p

theorem loopMul_one_left {A : Type u} {a : A} (p : BasedLoopSpace A a) :
    loopMul (loopOne a) p = p :=
  ComputationalPaths.Path.Homotopy.LoopSpaceDeep.loopMul_one_left p

theorem loopMul_one_right {A : Type u} {a : A} (p : BasedLoopSpace A a) :
    loopMul p (loopOne a) = p :=
  ComputationalPaths.Path.Homotopy.LoopSpaceDeep.loopMul_one_right p

@[inline] noncomputable def loopConj {A : Type u} {a b : A}
    (p : Path a b) (ℓ : BasedLoopSpace A a) :=
  ComputationalPaths.Path.Homotopy.LoopSpaceDeep.loopConj p ℓ

@[inline] noncomputable def loopMap {A B : Type u} (f : A → B)
    {a : A} (ℓ : BasedLoopSpace A a) :=
  ComputationalPaths.Path.Homotopy.LoopSpaceDeep.loopMap f ℓ

theorem loopMap_one_eq {A B : Type u} (f : A → B) (a : A) :
    loopMap f (loopOne a) = Path.refl (f a) :=
  ComputationalPaths.Path.Homotopy.LoopSpaceDeep.loopMap_one_eq f a

theorem loopMap_mul_eq {A B : Type u} (f : A → B)
    {a : A} (ℓ₁ ℓ₂ : BasedLoopSpace A a) :
    loopMap f (loopMul ℓ₁ ℓ₂) = Path.trans (loopMap f ℓ₁) (loopMap f ℓ₂) :=
  ComputationalPaths.Path.Homotopy.LoopSpaceDeep.loopMap_mul_eq f ℓ₁ ℓ₂

@[inline] noncomputable def jamesSingleton {A : Type u} {a : A}
    (ℓ : BasedLoopSpace A a) :=
  ComputationalPaths.Path.Homotopy.LoopSpaceDeep.jamesSingleton ℓ

@[inline] noncomputable def jamesLength {A : Type u} {a : A}
    (w : ComputationalPaths.Path.Homotopy.LoopSpaceDeep.JamesWord A a) :=
  ComputationalPaths.Path.Homotopy.LoopSpaceDeep.jamesLength w

theorem jamesLength_singleton {A : Type u} {a : A} (ℓ : BasedLoopSpace A a) :
    jamesLength (jamesSingleton ℓ) = 1 :=
  ComputationalPaths.Path.Homotopy.LoopSpaceDeep.jamesLength_singleton ℓ

@[inline] noncomputable def loopSuspUnit {A : Type u}
    (S : SuspData A) (a₀ : A) (a : A) :=
  ComputationalPaths.Path.Homotopy.LoopSpaceDeep.loopSuspUnit S a₀ a

noncomputable def loopSuspUnit_base {A : Type u} (S : SuspData A) (a₀ : A) :
    RwEq (loopSuspUnit S a₀ a₀) (loopOne S.north) :=
  ComputationalPaths.Path.Homotopy.LoopSpaceDeep.loopSuspUnit_base S a₀

@[inline] noncomputable def loopHomotopyTrans {A : Type u} {a : A}
    {ℓ₁ ℓ₂ ℓ₃ : BasedLoopSpace A a}
    (h₁ : LoopHomotopy ℓ₁ ℓ₂) (h₂ : LoopHomotopy ℓ₂ ℓ₃) :=
  ComputationalPaths.Path.Homotopy.LoopSpaceDeep.loopHomotopyTrans h₁ h₂

@[inline] noncomputable def pointedMapPath {A B : Type u} {a : A} {b : B}
    (f : PointedMap A B a b) :=
  ComputationalPaths.Path.Homotopy.LoopSpaceDeep.pointedMapPath f

@[inline] noncomputable def formalConcat {A : Type u} {a : A}
    (w₁ w₂ : FormalWord A a) :=
  ComputationalPaths.Path.Homotopy.LoopSpaceDeep.formalConcat w₁ w₂

theorem formalConcat_empty_left {A : Type u} {a : A} (w : FormalWord A a) :
    formalConcat .empty w = w :=
  ComputationalPaths.Path.Homotopy.LoopSpaceDeep.formalConcat_empty_left w

end ComputationalPaths.Path.Homotopy.LoopSpace
