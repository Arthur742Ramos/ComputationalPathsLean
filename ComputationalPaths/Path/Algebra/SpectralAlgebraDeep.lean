import ComputationalPaths.Path.Basic.Core

namespace ComputationalPaths

universe u

/-! # A rewriting system for multiplicative spectral sequences

`SpAlgExpr` is a language of terms for spectral sequences, and `SpAlgStep` lists
rewrite rules between them.  The rules are assumed, not proved from filtered
complexes.  A convergence rule only rewrites a page to a term `converges E H`: it
names the target and proves no convergence.  Signs are left out, and so are the
conditions of each theorem.  For example the Serre rule for the second page needs
coefficients in a field and a trivial action of the fundamental group of the base.

`SpAlgPath.element_iff` shows that the rules don't connect everything: different
elements stay apart. -/

inductive SpAlgExpr : Type where
  | element : Nat → SpAlgExpr
  | zero : SpAlgExpr
  | one : SpAlgExpr
  | add : SpAlgExpr → SpAlgExpr → SpAlgExpr
  | neg : SpAlgExpr → SpAlgExpr
  | mul : SpAlgExpr → SpAlgExpr → SpAlgExpr
  | tensor : SpAlgExpr → SpAlgExpr → SpAlgExpr
  -- Differentials
  | diff : SpAlgExpr → SpAlgExpr
  | diffR : Nat → SpAlgExpr → SpAlgExpr
  -- Pages E_r
  | pageE : Nat → SpAlgExpr → SpAlgExpr
  | eInfty : SpAlgExpr → SpAlgExpr
  -- Filtration
  | filtration : Nat → SpAlgExpr → SpAlgExpr
  | graded : SpAlgExpr → SpAlgExpr
  | associated : SpAlgExpr → SpAlgExpr
  -- Cup product (multiplicative structure)
  | cupProduct : SpAlgExpr → SpAlgExpr → SpAlgExpr
  -- Edge homomorphisms
  | edgeHom : SpAlgExpr → SpAlgExpr
  | baseChange : SpAlgExpr → SpAlgExpr
  -- Specific spectral sequences
  /-- `serreE2 f b e`: the Serre spectral sequence of a fibration with fibre `f`, base
  `b` and total space `e`. -/
  | serreE2 : SpAlgExpr → SpAlgExpr → SpAlgExpr → SpAlgExpr
  /-- `adamsE2 x y t`: the Adams spectral sequence with second page `Ext x y` and target
  `t`. -/
  | adamsE2 : SpAlgExpr → SpAlgExpr → SpAlgExpr → SpAlgExpr
  /-- `eilenbergMooreE2 x y p`: the Eilenberg-Moore spectral sequence with second page
  `Tor x y`, for a pullback `p`.  Here `x` and `y` stand for the cohomologies of the two
  spaces over the base; the base itself isn't part of the term. -/
  | eilenbergMooreE2 : SpAlgExpr → SpAlgExpr → SpAlgExpr → SpAlgExpr
  | barSS : SpAlgExpr → SpAlgExpr
  -- Convergence
  | converges : SpAlgExpr → SpAlgExpr → SpAlgExpr
  | conditionallyConverges : SpAlgExpr → SpAlgExpr → SpAlgExpr
  | stronglyConverges : SpAlgExpr → SpAlgExpr → SpAlgExpr
  -- Cohomology/homology
  | cohomology : SpAlgExpr → SpAlgExpr
  | homology : SpAlgExpr → SpAlgExpr
  -- Bar construction
  | bar : SpAlgExpr → SpAlgExpr
  | cobar : SpAlgExpr → SpAlgExpr
  -- Massey products
  | massey : SpAlgExpr → SpAlgExpr → SpAlgExpr → SpAlgExpr
  -- Ext/Tor
  | ext : SpAlgExpr → SpAlgExpr → SpAlgExpr
  | tor : SpAlgExpr → SpAlgExpr → SpAlgExpr
  -- Steenrod
  | steenrod : Nat → SpAlgExpr → SpAlgExpr
  deriving Repr, BEq

/-- Terms with one hole.  A step may be applied inside any term, so congruence is
stated for these contexts.  Arbitrary functions on terms would relate every two
terms. -/
inductive SpAlgCtx : Type where
  | hole : SpAlgCtx
  | add₁ : SpAlgCtx → SpAlgExpr → SpAlgCtx
  | add₂ : SpAlgExpr → SpAlgCtx → SpAlgCtx
  | neg : SpAlgCtx → SpAlgCtx
  | mul₁ : SpAlgCtx → SpAlgExpr → SpAlgCtx
  | mul₂ : SpAlgExpr → SpAlgCtx → SpAlgCtx
  | tensor₁ : SpAlgCtx → SpAlgExpr → SpAlgCtx
  | tensor₂ : SpAlgExpr → SpAlgCtx → SpAlgCtx
  | diff : SpAlgCtx → SpAlgCtx
  | diffR : Nat → SpAlgCtx → SpAlgCtx
  | pageE : Nat → SpAlgCtx → SpAlgCtx
  | eInfty : SpAlgCtx → SpAlgCtx
  | filtration : Nat → SpAlgCtx → SpAlgCtx
  | graded : SpAlgCtx → SpAlgCtx
  | associated : SpAlgCtx → SpAlgCtx
  | cupProduct₁ : SpAlgCtx → SpAlgExpr → SpAlgCtx
  | cupProduct₂ : SpAlgExpr → SpAlgCtx → SpAlgCtx
  | edgeHom : SpAlgCtx → SpAlgCtx
  | baseChange : SpAlgCtx → SpAlgCtx
  | serreE2₁ : SpAlgCtx → SpAlgExpr → SpAlgExpr → SpAlgCtx
  | serreE2₂ : SpAlgExpr → SpAlgCtx → SpAlgExpr → SpAlgCtx
  | serreE2₃ : SpAlgExpr → SpAlgExpr → SpAlgCtx → SpAlgCtx
  | adamsE2₁ : SpAlgCtx → SpAlgExpr → SpAlgExpr → SpAlgCtx
  | adamsE2₂ : SpAlgExpr → SpAlgCtx → SpAlgExpr → SpAlgCtx
  | adamsE2₃ : SpAlgExpr → SpAlgExpr → SpAlgCtx → SpAlgCtx
  | eilenbergMooreE2₁ : SpAlgCtx → SpAlgExpr → SpAlgExpr → SpAlgCtx
  | eilenbergMooreE2₂ : SpAlgExpr → SpAlgCtx → SpAlgExpr → SpAlgCtx
  | eilenbergMooreE2₃ : SpAlgExpr → SpAlgExpr → SpAlgCtx → SpAlgCtx
  | barSS : SpAlgCtx → SpAlgCtx
  | converges₁ : SpAlgCtx → SpAlgExpr → SpAlgCtx
  | converges₂ : SpAlgExpr → SpAlgCtx → SpAlgCtx
  | conditionallyConverges₁ : SpAlgCtx → SpAlgExpr → SpAlgCtx
  | conditionallyConverges₂ : SpAlgExpr → SpAlgCtx → SpAlgCtx
  | stronglyConverges₁ : SpAlgCtx → SpAlgExpr → SpAlgCtx
  | stronglyConverges₂ : SpAlgExpr → SpAlgCtx → SpAlgCtx
  | cohomology : SpAlgCtx → SpAlgCtx
  | homology : SpAlgCtx → SpAlgCtx
  | bar : SpAlgCtx → SpAlgCtx
  | cobar : SpAlgCtx → SpAlgCtx
  | massey₁ : SpAlgCtx → SpAlgExpr → SpAlgExpr → SpAlgCtx
  | massey₂ : SpAlgExpr → SpAlgCtx → SpAlgExpr → SpAlgCtx
  | massey₃ : SpAlgExpr → SpAlgExpr → SpAlgCtx → SpAlgCtx
  | ext₁ : SpAlgCtx → SpAlgExpr → SpAlgCtx
  | ext₂ : SpAlgExpr → SpAlgCtx → SpAlgCtx
  | tor₁ : SpAlgCtx → SpAlgExpr → SpAlgCtx
  | tor₂ : SpAlgExpr → SpAlgCtx → SpAlgCtx
  | steenrod : Nat → SpAlgCtx → SpAlgCtx

/-- Put a term into the hole. -/
def SpAlgCtx.fill : SpAlgCtx → SpAlgExpr → SpAlgExpr
  | .hole, e => e
  | .add₁ C x1, e => .add (C.fill e) x1
  | .add₂ x0 C, e => .add x0 (C.fill e)
  | .neg C, e => .neg (C.fill e)
  | .mul₁ C x1, e => .mul (C.fill e) x1
  | .mul₂ x0 C, e => .mul x0 (C.fill e)
  | .tensor₁ C x1, e => .tensor (C.fill e) x1
  | .tensor₂ x0 C, e => .tensor x0 (C.fill e)
  | .diff C, e => .diff (C.fill e)
  | .diffR x0 C, e => .diffR x0 (C.fill e)
  | .pageE x0 C, e => .pageE x0 (C.fill e)
  | .eInfty C, e => .eInfty (C.fill e)
  | .filtration x0 C, e => .filtration x0 (C.fill e)
  | .graded C, e => .graded (C.fill e)
  | .associated C, e => .associated (C.fill e)
  | .cupProduct₁ C x1, e => .cupProduct (C.fill e) x1
  | .cupProduct₂ x0 C, e => .cupProduct x0 (C.fill e)
  | .edgeHom C, e => .edgeHom (C.fill e)
  | .baseChange C, e => .baseChange (C.fill e)
  | .serreE2₁ C x1 x2, e => .serreE2 (C.fill e) x1 x2
  | .serreE2₂ x0 C x2, e => .serreE2 x0 (C.fill e) x2
  | .serreE2₃ x0 x1 C, e => .serreE2 x0 x1 (C.fill e)
  | .adamsE2₁ C x1 x2, e => .adamsE2 (C.fill e) x1 x2
  | .adamsE2₂ x0 C x2, e => .adamsE2 x0 (C.fill e) x2
  | .adamsE2₃ x0 x1 C, e => .adamsE2 x0 x1 (C.fill e)
  | .eilenbergMooreE2₁ C x1 x2, e => .eilenbergMooreE2 (C.fill e) x1 x2
  | .eilenbergMooreE2₂ x0 C x2, e => .eilenbergMooreE2 x0 (C.fill e) x2
  | .eilenbergMooreE2₃ x0 x1 C, e => .eilenbergMooreE2 x0 x1 (C.fill e)
  | .barSS C, e => .barSS (C.fill e)
  | .converges₁ C x1, e => .converges (C.fill e) x1
  | .converges₂ x0 C, e => .converges x0 (C.fill e)
  | .conditionallyConverges₁ C x1, e => .conditionallyConverges (C.fill e) x1
  | .conditionallyConverges₂ x0 C, e => .conditionallyConverges x0 (C.fill e)
  | .stronglyConverges₁ C x1, e => .stronglyConverges (C.fill e) x1
  | .stronglyConverges₂ x0 C, e => .stronglyConverges x0 (C.fill e)
  | .cohomology C, e => .cohomology (C.fill e)
  | .homology C, e => .homology (C.fill e)
  | .bar C, e => .bar (C.fill e)
  | .cobar C, e => .cobar (C.fill e)
  | .massey₁ C x1 x2, e => .massey (C.fill e) x1 x2
  | .massey₂ x0 C x2, e => .massey x0 (C.fill e) x2
  | .massey₃ x0 x1 C, e => .massey x0 x1 (C.fill e)
  | .ext₁ C x1, e => .ext (C.fill e) x1
  | .ext₂ x0 C, e => .ext x0 (C.fill e)
  | .tor₁ C x1, e => .tor (C.fill e) x1
  | .tor₂ x0 C, e => .tor x0 (C.fill e)
  | .steenrod x0 C, e => .steenrod x0 (C.fill e)

inductive SpAlgStep : SpAlgExpr → SpAlgExpr → Type where
  | refl  : (a : SpAlgExpr) → SpAlgStep a a
  | symm  : SpAlgStep a b → SpAlgStep b a
  | trans : SpAlgStep a b → SpAlgStep b c → SpAlgStep a c
  | congrArg : (C : SpAlgCtx) → SpAlgStep a b → SpAlgStep (C.fill a) (C.fill b)
  -- Algebra
  | add_assoc : SpAlgStep (SpAlgExpr.add (SpAlgExpr.add a b) c)
                           (SpAlgExpr.add a (SpAlgExpr.add b c))
  | add_comm : SpAlgStep (SpAlgExpr.add a b) (SpAlgExpr.add b a)
  | add_zero : SpAlgStep (SpAlgExpr.add a SpAlgExpr.zero) a
  | zero_add : SpAlgStep (SpAlgExpr.add SpAlgExpr.zero a) a
  | add_neg : SpAlgStep (SpAlgExpr.add a (SpAlgExpr.neg a)) SpAlgExpr.zero
  | mul_assoc : SpAlgStep (SpAlgExpr.mul (SpAlgExpr.mul a b) c)
                           (SpAlgExpr.mul a (SpAlgExpr.mul b c))
  | mul_one : SpAlgStep (SpAlgExpr.mul a SpAlgExpr.one) a
  | one_mul : SpAlgStep (SpAlgExpr.mul SpAlgExpr.one a) a
  | mul_zero : SpAlgStep (SpAlgExpr.mul a SpAlgExpr.zero) SpAlgExpr.zero
  | left_distrib : SpAlgStep (SpAlgExpr.mul a (SpAlgExpr.add b c))
                              (SpAlgExpr.add (SpAlgExpr.mul a b) (SpAlgExpr.mul a c))
  -- Tensor
  | tensor_assoc : SpAlgStep (SpAlgExpr.tensor (SpAlgExpr.tensor a b) c)
                              (SpAlgExpr.tensor a (SpAlgExpr.tensor b c))
  | tensor_comm : SpAlgStep (SpAlgExpr.tensor a b) (SpAlgExpr.tensor b a)
  | tensor_unit : SpAlgStep (SpAlgExpr.tensor a SpAlgExpr.one) a
  -- Differential d²=0
  | d_squared_zero : SpAlgStep (SpAlgExpr.diff (SpAlgExpr.diff x)) SpAlgExpr.zero
  | dr_squared_zero : SpAlgStep (SpAlgExpr.diffR r (SpAlgExpr.diffR r x)) SpAlgExpr.zero
  -- Page transitions: E_{r+1} = H(E_r, d_r)
  | page_transition : SpAlgStep (SpAlgExpr.pageE (r + 1) x)
                                 (SpAlgExpr.cohomology (SpAlgExpr.pageE r x))
  | page_einfty : SpAlgStep (SpAlgExpr.eInfty x) (SpAlgExpr.graded x)
  -- Multiplicative structure (cup product on E_r pages)
  | cup_assoc : SpAlgStep (SpAlgExpr.cupProduct (SpAlgExpr.cupProduct a b) c)
                           (SpAlgExpr.cupProduct a (SpAlgExpr.cupProduct b c))
  | cup_comm : SpAlgStep (SpAlgExpr.cupProduct a b) (SpAlgExpr.cupProduct b a)
  | cup_unit : SpAlgStep (SpAlgExpr.cupProduct a SpAlgExpr.one) a
  | cup_zero : SpAlgStep (SpAlgExpr.cupProduct a SpAlgExpr.zero) SpAlgExpr.zero
  | cup_distrib : SpAlgStep (SpAlgExpr.cupProduct a (SpAlgExpr.add b c))
                             (SpAlgExpr.add (SpAlgExpr.cupProduct a b)
                                            (SpAlgExpr.cupProduct a c))
  -- Leibniz rule for d_r and cup product
  | leibniz_cup : SpAlgStep (SpAlgExpr.diffR r (SpAlgExpr.cupProduct x y))
                             (SpAlgExpr.add (SpAlgExpr.cupProduct (SpAlgExpr.diffR r x) y)
                                            (SpAlgExpr.cupProduct x (SpAlgExpr.diffR r y)))
  -- Convergence
  | serre_converges : SpAlgStep (SpAlgExpr.serreE2 f b e)
                                 (SpAlgExpr.converges (SpAlgExpr.serreE2 f b e)
                                                      (SpAlgExpr.cohomology e))
  | adams_converges : SpAlgStep (SpAlgExpr.adamsE2 x y t)
                                 (SpAlgExpr.conditionallyConverges
                                   (SpAlgExpr.adamsE2 x y t) t)
  | em_converges : SpAlgStep (SpAlgExpr.eilenbergMooreE2 x y p)
                              (SpAlgExpr.converges (SpAlgExpr.eilenbergMooreE2 x y p)
                                                   (SpAlgExpr.cohomology p))
  | bar_ss_converges : SpAlgStep (SpAlgExpr.barSS x)
                                  (SpAlgExpr.converges (SpAlgExpr.barSS x)
                                                       (SpAlgExpr.cohomology (SpAlgExpr.bar x)))
  -- E2 pages
  | serre_e2_tensor : SpAlgStep (SpAlgExpr.serreE2 f b e)
                                  (SpAlgExpr.tensor (SpAlgExpr.cohomology b)
                                                    (SpAlgExpr.cohomology f))
  | adams_e2_ext : SpAlgStep (SpAlgExpr.adamsE2 x y t)
                              (SpAlgExpr.ext x y)
  | em_e2_tor : SpAlgStep (SpAlgExpr.eilenbergMooreE2 x y p)
                           (SpAlgExpr.tor x y)
  -- Edge homomorphisms
  /-- This only names the cohomology that an edge homomorphism of `E_2` is about.  Despite the
  name, an edge homomorphism need not be injective. -/
  | edge_is_inclusion : SpAlgStep (SpAlgExpr.edgeHom (SpAlgExpr.pageE 2 x))
                                   (SpAlgExpr.cohomology x)
  -- Bar SS
  /-- `tor (H x) 1` stands for `Tor` over the algebra `H x` with trivial coefficients on both
  sides. -/
  | bar_ss_e2 : SpAlgStep (SpAlgExpr.pageE 2 (SpAlgExpr.barSS x))
                           (SpAlgExpr.tor (SpAlgExpr.cohomology x) SpAlgExpr.one)
  -- Filtration
  /-- `graded` and `associated` both name the associated graded object, here of the `n`-th
  stage of a filtration.  It isn't the associated graded object of all of `x`. -/
  | filtration_graded : SpAlgStep (SpAlgExpr.graded (SpAlgExpr.filtration n x))
                                   (SpAlgExpr.associated (SpAlgExpr.filtration n x))
  /-- The stages of an increasing filtration are nested. -/
  | filtration_nested : SpAlgStep (SpAlgExpr.filtration n (SpAlgExpr.filtration m x))
                                   (SpAlgExpr.filtration (min n m) x)
  -- Steenrod
  | steenrod_zero : SpAlgStep (SpAlgExpr.steenrod 0 x) x
  | steenrod_add : SpAlgStep (SpAlgExpr.steenrod n (SpAlgExpr.add x y))
                              (SpAlgExpr.add (SpAlgExpr.steenrod n x)
                                             (SpAlgExpr.steenrod n y))
  -- Massey products formed with d_2
  /-- Let `a`, `b` and `c` be cycles for `d_2`, with `d_2 u = a b` and `d_2 v = b c`.  Then
  `⟨a, b, c⟩` is represented by `u c + a v` up to signs, and `d_2` of that is
  `(a b) c - a (b c) = 0`, because the terms with `d_2 a` and `d_2 c` vanish.  The rule says
  that `d_2` kills the product.  It is meant for this case, but the terms don't record the
  conditions, and there are no terms for `u` and `v`. -/
  | massey_from_d2 : SpAlgStep (SpAlgExpr.diffR 2 (SpAlgExpr.massey a b c)) SpAlgExpr.zero

inductive SpAlgPath : SpAlgExpr → SpAlgExpr → Type where
  | nil  : (a : SpAlgExpr) → SpAlgPath a a
  | cons : SpAlgStep a b → SpAlgPath b c → SpAlgPath a c

/-! ## An interpretation in the integers

Read all products, `Ext` and `Tor` as multiplication, a page as the term it comes from,
and differentials and Massey products as zero.  Every rule becomes an equation between
integers. -/

/-- The value of a term. -/
def SpAlgExpr.val : SpAlgExpr → Int
  | .element n => n
  | .zero => 0
  | .one => 1
  | .add x y => x.val + y.val
  | .neg x => -x.val
  | .mul x y | .tensor x y | .cupProduct x y => x.val * y.val
  | .serreE2 x y _ | .adamsE2 x y _ | .eilenbergMooreE2 x y _ => x.val * y.val
  | .ext x y | .tor x y => x.val * y.val
  | .converges x _ | .conditionallyConverges x _ | .stronglyConverges x _ => x.val
  | .pageE _ x | .filtration _ x | .steenrod _ x => x.val
  | .eInfty x | .graded x | .associated x | .edgeHom x => x.val
  | .baseChange x | .barSS x | .cohomology x | .homology x => x.val
  | .bar x | .cobar x => x.val
  | .diff _ | .diffR _ _ | .massey _ _ _ => 0

/-- Equal values stay equal inside a context. -/
theorem SpAlgCtx.val_fill (C : SpAlgCtx) {a b : SpAlgExpr} (h : a.val = b.val) :
    (C.fill a).val = (C.fill b).val := by
  induction C <;> simp_all [SpAlgCtx.fill, SpAlgExpr.val]

set_option linter.unusedSimpArgs false in
/-- Every step keeps the value. -/
theorem SpAlgStep.val_eq {a b : SpAlgExpr} (s : SpAlgStep a b) : a.val = b.val := by
  induction s with
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congrArg C _ ih => exact C.val_fill ih
  | _ => simp [SpAlgExpr.val, Int.add_assoc, Int.mul_assoc, Int.mul_add, Int.add_mul,
      Int.add_comm, Int.add_left_comm, Int.mul_comm, Int.mul_left_comm, Int.add_right_neg]

/-- Every path keeps the value. -/
theorem SpAlgPath.val_eq {a b : SpAlgExpr} (p : SpAlgPath a b) : a.val = b.val := by
  induction p with
  | nil => rfl
  | cons s _ ih => exact s.val_eq.trans ih

/-- The computational path between the values of two connected terms. -/
noncomputable def SpAlgPath.valPath {a b : SpAlgExpr} (p : SpAlgPath a b) : Path a.val b.val :=
  Path.stepChain p.val_eq

/-- Elements with different numbers are not connected. -/
theorem SpAlgPath.element_iff (m n : Nat) : Nonempty (SpAlgPath (.element m) (.element n)) ↔ m = n := by
  constructor
  · rintro ⟨p⟩
    have h := p.val_eq
    simp only [SpAlgExpr.val] at h
    omega
  · rintro rfl
    exact ⟨.nil _⟩

/-- One and zero are not connected. -/
theorem SpAlgPath.one_ne_zero : ¬ Nonempty (SpAlgPath .one .zero) := by
  rintro ⟨p⟩
  exact absurd p.val_eq (by simp [SpAlgExpr.val])

namespace SpAlgPath

noncomputable def trans : SpAlgPath a b → SpAlgPath b c → SpAlgPath a c
  | .nil _, q => q
  | .cons s p, q => .cons s (trans p q)

noncomputable def symm : SpAlgPath a b → SpAlgPath b a
  | .nil _ => .nil _
  | .cons s p => (symm p).trans (.cons (.symm s) (.nil _))

noncomputable def congrArg (C : SpAlgCtx) : SpAlgPath a b → SpAlgPath (C.fill a) (C.fill b)
  | .nil _ => .nil _
  | .cons s p => .cons (.congrArg C s) (congrArg C p)

noncomputable def length : SpAlgPath a b → Nat
  | .nil _ => 0
  | .cons _ p => 1 + p.length

-- =========================================================================
-- 1. Differential d²=0
-- =========================================================================

noncomputable def d_squared_path (x : SpAlgExpr) :
    SpAlgPath (SpAlgExpr.diff (SpAlgExpr.diff x)) SpAlgExpr.zero :=
  .cons .d_squared_zero (.nil _)

noncomputable def dr_squared_path (r : Nat) (x : SpAlgExpr) :
    SpAlgPath (SpAlgExpr.diffR r (SpAlgExpr.diffR r x)) SpAlgExpr.zero :=
  .cons .dr_squared_zero (.nil _)

-- =========================================================================
-- 2. Algebra axioms
-- =========================================================================

noncomputable def add_assoc_path :
    SpAlgPath (SpAlgExpr.add (SpAlgExpr.add a b) c)
              (SpAlgExpr.add a (SpAlgExpr.add b c)) :=
  .cons .add_assoc (.nil _)

noncomputable def add_comm_path :
    SpAlgPath (SpAlgExpr.add a b) (SpAlgExpr.add b a) :=
  .cons .add_comm (.nil _)

noncomputable def add_zero_path :
    SpAlgPath (SpAlgExpr.add a SpAlgExpr.zero) a :=
  .cons .add_zero (.nil _)

noncomputable def add_neg_path :
    SpAlgPath (SpAlgExpr.add a (SpAlgExpr.neg a)) SpAlgExpr.zero :=
  .cons .add_neg (.nil _)

noncomputable def mul_assoc_path :
    SpAlgPath (SpAlgExpr.mul (SpAlgExpr.mul a b) c)
              (SpAlgExpr.mul a (SpAlgExpr.mul b c)) :=
  .cons .mul_assoc (.nil _)

noncomputable def mul_one_path :
    SpAlgPath (SpAlgExpr.mul a SpAlgExpr.one) a :=
  .cons .mul_one (.nil _)

noncomputable def left_distrib_path :
    SpAlgPath (SpAlgExpr.mul a (SpAlgExpr.add b c))
              (SpAlgExpr.add (SpAlgExpr.mul a b) (SpAlgExpr.mul a c)) :=
  .cons .left_distrib (.nil _)

noncomputable def mul_zero_path :
    SpAlgPath (SpAlgExpr.mul a SpAlgExpr.zero) SpAlgExpr.zero :=
  .cons .mul_zero (.nil _)

-- =========================================================================
-- 3. Tensor product
-- =========================================================================

noncomputable def tensor_assoc_path :
    SpAlgPath (SpAlgExpr.tensor (SpAlgExpr.tensor a b) c)
              (SpAlgExpr.tensor a (SpAlgExpr.tensor b c)) :=
  .cons .tensor_assoc (.nil _)

noncomputable def tensor_comm_path :
    SpAlgPath (SpAlgExpr.tensor a b) (SpAlgExpr.tensor b a) :=
  .cons .tensor_comm (.nil _)

noncomputable def tensor_unit_path :
    SpAlgPath (SpAlgExpr.tensor a SpAlgExpr.one) a :=
  .cons .tensor_unit (.nil _)

noncomputable def tensor_comm_involutive :
    SpAlgPath (SpAlgExpr.tensor a b) (SpAlgExpr.tensor a b) :=
  .cons .tensor_comm (.cons .tensor_comm (.nil _))

-- =========================================================================
-- 4. Cup product (multiplicative structure on SS)
-- =========================================================================

noncomputable def cup_assoc_path :
    SpAlgPath (SpAlgExpr.cupProduct (SpAlgExpr.cupProduct a b) c)
              (SpAlgExpr.cupProduct a (SpAlgExpr.cupProduct b c)) :=
  .cons .cup_assoc (.nil _)

noncomputable def cup_comm_path :
    SpAlgPath (SpAlgExpr.cupProduct a b) (SpAlgExpr.cupProduct b a) :=
  .cons .cup_comm (.nil _)

noncomputable def cup_unit_path :
    SpAlgPath (SpAlgExpr.cupProduct a SpAlgExpr.one) a :=
  .cons .cup_unit (.nil _)

noncomputable def cup_zero_path :
    SpAlgPath (SpAlgExpr.cupProduct a SpAlgExpr.zero) SpAlgExpr.zero :=
  .cons .cup_zero (.nil _)

noncomputable def cup_distrib_path :
    SpAlgPath (SpAlgExpr.cupProduct a (SpAlgExpr.add b c))
              (SpAlgExpr.add (SpAlgExpr.cupProduct a b)
                             (SpAlgExpr.cupProduct a c)) :=
  .cons .cup_distrib (.nil _)

noncomputable def cup_comm_involutive :
    SpAlgPath (SpAlgExpr.cupProduct a b) (SpAlgExpr.cupProduct a b) :=
  .cons .cup_comm (.cons .cup_comm (.nil _))

-- =========================================================================
-- 5. Leibniz rule on pages
-- =========================================================================

noncomputable def leibniz_cup_path (r : Nat) (x y : SpAlgExpr) :
    SpAlgPath (SpAlgExpr.diffR r (SpAlgExpr.cupProduct x y))
              (SpAlgExpr.add (SpAlgExpr.cupProduct (SpAlgExpr.diffR r x) y)
                             (SpAlgExpr.cupProduct x (SpAlgExpr.diffR r y))) :=
  .cons .leibniz_cup (.nil _)

noncomputable def leibniz_cup_congrArg (r : Nat) (x y : SpAlgExpr) (C : SpAlgCtx) :
    SpAlgPath (C.fill (SpAlgExpr.diffR r (SpAlgExpr.cupProduct x y)))
              (C.fill (SpAlgExpr.add (SpAlgExpr.cupProduct (SpAlgExpr.diffR r x) y)
                                (SpAlgExpr.cupProduct x (SpAlgExpr.diffR r y)))) :=
  (leibniz_cup_path r x y).congrArg C

-- =========================================================================
-- 6. Page transitions
-- =========================================================================

noncomputable def page_transition_path (r : Nat) (x : SpAlgExpr) :
    SpAlgPath (SpAlgExpr.pageE (r + 1) x)
              (SpAlgExpr.cohomology (SpAlgExpr.pageE r x)) :=
  .cons .page_transition (.nil _)

noncomputable def page_einfty_path (x : SpAlgExpr) :
    SpAlgPath (SpAlgExpr.eInfty x) (SpAlgExpr.graded x) :=
  .cons .page_einfty (.nil _)

noncomputable def page_einfty_congrArg (x : SpAlgExpr) (C : SpAlgCtx) :
    SpAlgPath (C.fill (SpAlgExpr.eInfty x)) (C.fill (SpAlgExpr.graded x)) :=
  (page_einfty_path x).congrArg C

-- =========================================================================
-- 7. Serre spectral sequence
-- =========================================================================

noncomputable def serre_converges_path (f b e : SpAlgExpr) :
    SpAlgPath (SpAlgExpr.serreE2 f b e)
              (SpAlgExpr.converges (SpAlgExpr.serreE2 f b e) (SpAlgExpr.cohomology e)) :=
  .cons .serre_converges (.nil _)

noncomputable def serre_e2_tensor_path (f b e : SpAlgExpr) :
    SpAlgPath (SpAlgExpr.serreE2 f b e)
              (SpAlgExpr.tensor (SpAlgExpr.cohomology b) (SpAlgExpr.cohomology f)) :=
  .cons .serre_e2_tensor (.nil _)

-- =========================================================================
-- 8. Adams spectral sequence
-- =========================================================================

noncomputable def adams_converges_path (x y t : SpAlgExpr) :
    SpAlgPath (SpAlgExpr.adamsE2 x y t)
              (SpAlgExpr.conditionallyConverges (SpAlgExpr.adamsE2 x y t) t) :=
  .cons .adams_converges (.nil _)

noncomputable def adams_e2_ext_path (x y t : SpAlgExpr) :
    SpAlgPath (SpAlgExpr.adamsE2 x y t) (SpAlgExpr.ext x y) :=
  .cons .adams_e2_ext (.nil _)

-- =========================================================================
-- 9. Eilenberg-Moore spectral sequence
-- =========================================================================

noncomputable def em_converges_path (x y p : SpAlgExpr) :
    SpAlgPath (SpAlgExpr.eilenbergMooreE2 x y p)
              (SpAlgExpr.converges (SpAlgExpr.eilenbergMooreE2 x y p)
                                   (SpAlgExpr.cohomology p)) :=
  .cons .em_converges (.nil _)

noncomputable def em_e2_tor_path (x y p : SpAlgExpr) :
    SpAlgPath (SpAlgExpr.eilenbergMooreE2 x y p) (SpAlgExpr.tor x y) :=
  .cons .em_e2_tor (.nil _)

-- =========================================================================
-- 10. Bar spectral sequence
-- =========================================================================

noncomputable def bar_ss_converges_path (x : SpAlgExpr) :
    SpAlgPath (SpAlgExpr.barSS x)
              (SpAlgExpr.converges (SpAlgExpr.barSS x)
                                   (SpAlgExpr.cohomology (SpAlgExpr.bar x))) :=
  .cons .bar_ss_converges (.nil _)

noncomputable def bar_ss_e2_path (x : SpAlgExpr) :
    SpAlgPath (SpAlgExpr.pageE 2 (SpAlgExpr.barSS x))
              (SpAlgExpr.tor (SpAlgExpr.cohomology x) SpAlgExpr.one) :=
  .cons .bar_ss_e2 (.nil _)

-- =========================================================================
-- 11. Edge homomorphisms
-- =========================================================================

noncomputable def edge_inclusion_path (x : SpAlgExpr) :
    SpAlgPath (SpAlgExpr.edgeHom (SpAlgExpr.pageE 2 x))
              (SpAlgExpr.cohomology x) :=
  .cons .edge_is_inclusion (.nil _)

-- =========================================================================
-- 12. Filtration
-- =========================================================================

noncomputable def filtration_graded_path (n : Nat) (x : SpAlgExpr) :
    SpAlgPath (SpAlgExpr.graded (SpAlgExpr.filtration n x))
              (SpAlgExpr.associated (SpAlgExpr.filtration n x)) :=
  .cons .filtration_graded (.nil _)

noncomputable def filtration_nested_path (n m : Nat) (x : SpAlgExpr) :
    SpAlgPath (SpAlgExpr.filtration n (SpAlgExpr.filtration m x))
              (SpAlgExpr.filtration (min n m) x) :=
  .cons .filtration_nested (.nil _)

-- =========================================================================
-- 13. Steenrod operations
-- =========================================================================

noncomputable def steenrod_zero_path (x : SpAlgExpr) :
    SpAlgPath (SpAlgExpr.steenrod 0 x) x :=
  .cons .steenrod_zero (.nil _)

noncomputable def steenrod_add_path (n : Nat) (x y : SpAlgExpr) :
    SpAlgPath (SpAlgExpr.steenrod n (SpAlgExpr.add x y))
              (SpAlgExpr.add (SpAlgExpr.steenrod n x) (SpAlgExpr.steenrod n y)) :=
  .cons .steenrod_add (.nil _)

noncomputable def steenrod_zero_congrArg (x : SpAlgExpr) (C : SpAlgCtx) :
    SpAlgPath (C.fill (SpAlgExpr.steenrod 0 x)) (C.fill x) :=
  (steenrod_zero_path x).congrArg C

-- =========================================================================
-- 14. Massey products from spectral sequences
-- =========================================================================

/-- A Massey product of `d_2`-cycles, formed with `d_2`, is killed by `d_2`. -/
noncomputable def massey_from_d2_path (a b c : SpAlgExpr) :
    SpAlgPath (SpAlgExpr.diffR 2 (SpAlgExpr.massey a b c)) SpAlgExpr.zero :=
  .cons .massey_from_d2 (.nil _)

-- =========================================================================
-- 15. Cross-cutting chains
-- =========================================================================

-- Serre E2 = cohomology of the base tensor cohomology of the fibre
noncomputable def serre_tensor_chain (f b e : SpAlgExpr) :
    SpAlgPath (SpAlgExpr.serreE2 f b e)
              (SpAlgExpr.tensor (SpAlgExpr.cohomology b) (SpAlgExpr.cohomology f)) :=
  .cons .serre_e2_tensor (.nil _)

-- Adams E2 = Ext chain
noncomputable def adams_ext_chain (x y t : SpAlgExpr) :
    SpAlgPath (SpAlgExpr.adamsE2 x y t) (SpAlgExpr.ext x y) :=
  .cons .adams_e2_ext (.nil _)

-- EM E2 = Tor chain
noncomputable def em_tor_chain (x y p : SpAlgExpr) :
    SpAlgPath (SpAlgExpr.eilenbergMooreE2 x y p) (SpAlgExpr.tor x y) :=
  .cons .em_e2_tor (.nil _)

-- d_r² = 0 on pages
noncomputable def page_dr_squared (r : Nat) (x : SpAlgExpr) :
    SpAlgPath (SpAlgExpr.diffR r (SpAlgExpr.diffR r x)) SpAlgExpr.zero :=
  .cons .dr_squared_zero (.nil _)

-- Cup product + d²=0
noncomputable def cup_d_squared (r : Nat) (x y : SpAlgExpr) :
    SpAlgPath (SpAlgExpr.diffR r (SpAlgExpr.diffR r (SpAlgExpr.cupProduct x y)))
              SpAlgExpr.zero :=
  .cons .dr_squared_zero (.nil _)

-- Tensor + comm involutive
noncomputable def tensor_comm_round :
    SpAlgPath (SpAlgExpr.tensor a b) (SpAlgExpr.tensor a b) :=
  .cons .tensor_comm (.cons .tensor_comm (.nil _))

-- Bar SS E2 page
noncomputable def bar_ss_e2_tor (x : SpAlgExpr) :
    SpAlgPath (SpAlgExpr.pageE 2 (SpAlgExpr.barSS x))
              (SpAlgExpr.tor (SpAlgExpr.cohomology x) SpAlgExpr.one) :=
  .cons .bar_ss_e2 (.nil _)

-- Steenrod on zero
noncomputable def steenrod_zero_on_zero (n : Nat) :
    SpAlgPath (SpAlgExpr.steenrod n (SpAlgExpr.add SpAlgExpr.zero SpAlgExpr.zero))
              (SpAlgExpr.add (SpAlgExpr.steenrod n SpAlgExpr.zero)
                             (SpAlgExpr.steenrod n SpAlgExpr.zero)) :=
  .cons .steenrod_add (.nil _)

-- Page E∞ is graded
noncomputable def einfty_graded (x : SpAlgExpr) :
    SpAlgPath (SpAlgExpr.eInfty x) (SpAlgExpr.graded x) :=
  .cons .page_einfty (.nil _)

end SpAlgPath
end ComputationalPaths
