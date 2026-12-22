import ComputationalPaths.Path.Basic.Core

namespace ComputationalPaths

universe u

/-! # A rewriting system for DG-algebra terms

`DGAExpr` is a language of terms for differential graded algebras and modules, and
`DGAStep` lists rewrite rules between them.  The rules are assumed, not proved from a
definition of DG-algebras.  Formality, Koszul self-duality and Sullivan models are
rules here, and they apply to every term.  Signs are left out, so `graded_comm` and
`leibniz` are the rules in even degree.  `minimal_diff_decomposable` writes `M · M`
for the decomposable elements in which `d` takes its values.

`DGAPath.element_iff` shows that the rules don't connect everything: different
elements stay apart. -/

inductive DGAExpr : Type where
  | element : Nat → DGAExpr
  | zero : DGAExpr
  | one : DGAExpr
  | add : DGAExpr → DGAExpr → DGAExpr
  | mul : DGAExpr → DGAExpr → DGAExpr
  | neg : DGAExpr → DGAExpr
  | smul : Int → DGAExpr → DGAExpr
  | diff : DGAExpr → DGAExpr
  | modElement : Nat → DGAExpr
  | modAction : DGAExpr → DGAExpr → DGAExpr
  | modDiff : DGAExpr → DGAExpr
  | tensor : DGAExpr → DGAExpr → DGAExpr
  | derivedTensor : DGAExpr → DGAExpr → DGAExpr
  | koszulDual : DGAExpr → DGAExpr
  | koszulComplex : DGAExpr → DGAExpr
  | aInfM : Nat → List DGAExpr → DGAExpr
  | aInfAlg : DGAExpr → DGAExpr
  | bar : DGAExpr → DGAExpr
  | cobar : DGAExpr → DGAExpr
  | barElem : List DGAExpr → DGAExpr
  | cohomology : DGAExpr → DGAExpr
  | cocycle : DGAExpr → DGAExpr
  | coboundary : DGAExpr → DGAExpr
  | massey : DGAExpr → DGAExpr → DGAExpr → DGAExpr
  | masseyHigher : List DGAExpr → DGAExpr
  | indeterminacy : DGAExpr → DGAExpr
  | minimalModel : DGAExpr → DGAExpr
  | quasiIso : DGAExpr → DGAExpr → DGAExpr
  | sullivanModel : DGAExpr → DGAExpr
  | spatial : DGAExpr → DGAExpr
  | rationalType : DGAExpr → DGAExpr
  | formalSpace : DGAExpr → DGAExpr
  deriving Repr, BEq

/-- Terms with one hole.  A step may be applied inside any term, so congruence is
stated for these contexts.  Arbitrary functions on terms would relate every two
terms. -/
inductive DGACtx : Type where
  | hole : DGACtx
  | add₁ : DGACtx → DGAExpr → DGACtx
  | add₂ : DGAExpr → DGACtx → DGACtx
  | mul₁ : DGACtx → DGAExpr → DGACtx
  | mul₂ : DGAExpr → DGACtx → DGACtx
  | neg : DGACtx → DGACtx
  | smul : Int → DGACtx → DGACtx
  | diff : DGACtx → DGACtx
  | modAction₁ : DGACtx → DGAExpr → DGACtx
  | modAction₂ : DGAExpr → DGACtx → DGACtx
  | modDiff : DGACtx → DGACtx
  | tensor₁ : DGACtx → DGAExpr → DGACtx
  | tensor₂ : DGAExpr → DGACtx → DGACtx
  | derivedTensor₁ : DGACtx → DGAExpr → DGACtx
  | derivedTensor₂ : DGAExpr → DGACtx → DGACtx
  | koszulDual : DGACtx → DGACtx
  | koszulComplex : DGACtx → DGACtx
  | aInfM : Nat → List DGAExpr → DGACtx → List DGAExpr → DGACtx
  | aInfAlg : DGACtx → DGACtx
  | bar : DGACtx → DGACtx
  | cobar : DGACtx → DGACtx
  | barElem : List DGAExpr → DGACtx → List DGAExpr → DGACtx
  | cohomology : DGACtx → DGACtx
  | cocycle : DGACtx → DGACtx
  | coboundary : DGACtx → DGACtx
  | massey₁ : DGACtx → DGAExpr → DGAExpr → DGACtx
  | massey₂ : DGAExpr → DGACtx → DGAExpr → DGACtx
  | massey₃ : DGAExpr → DGAExpr → DGACtx → DGACtx
  | masseyHigher : List DGAExpr → DGACtx → List DGAExpr → DGACtx
  | indeterminacy : DGACtx → DGACtx
  | minimalModel : DGACtx → DGACtx
  | quasiIso₁ : DGACtx → DGAExpr → DGACtx
  | quasiIso₂ : DGAExpr → DGACtx → DGACtx
  | sullivanModel : DGACtx → DGACtx
  | spatial : DGACtx → DGACtx
  | rationalType : DGACtx → DGACtx
  | formalSpace : DGACtx → DGACtx

/-- Put a term into the hole. -/
def DGACtx.fill : DGACtx → DGAExpr → DGAExpr
  | .hole, e => e
  | .add₁ C x1, e => .add (C.fill e) x1
  | .add₂ x0 C, e => .add x0 (C.fill e)
  | .mul₁ C x1, e => .mul (C.fill e) x1
  | .mul₂ x0 C, e => .mul x0 (C.fill e)
  | .neg C, e => .neg (C.fill e)
  | .smul x0 C, e => .smul x0 (C.fill e)
  | .diff C, e => .diff (C.fill e)
  | .modAction₁ C x1, e => .modAction (C.fill e) x1
  | .modAction₂ x0 C, e => .modAction x0 (C.fill e)
  | .modDiff C, e => .modDiff (C.fill e)
  | .tensor₁ C x1, e => .tensor (C.fill e) x1
  | .tensor₂ x0 C, e => .tensor x0 (C.fill e)
  | .derivedTensor₁ C x1, e => .derivedTensor (C.fill e) x1
  | .derivedTensor₂ x0 C, e => .derivedTensor x0 (C.fill e)
  | .koszulDual C, e => .koszulDual (C.fill e)
  | .koszulComplex C, e => .koszulComplex (C.fill e)
  | .aInfM x0 l C r, e => .aInfM x0 (l ++ C.fill e :: r)
  | .aInfAlg C, e => .aInfAlg (C.fill e)
  | .bar C, e => .bar (C.fill e)
  | .cobar C, e => .cobar (C.fill e)
  | .barElem l C r, e => .barElem (l ++ C.fill e :: r)
  | .cohomology C, e => .cohomology (C.fill e)
  | .cocycle C, e => .cocycle (C.fill e)
  | .coboundary C, e => .coboundary (C.fill e)
  | .massey₁ C x1 x2, e => .massey (C.fill e) x1 x2
  | .massey₂ x0 C x2, e => .massey x0 (C.fill e) x2
  | .massey₃ x0 x1 C, e => .massey x0 x1 (C.fill e)
  | .masseyHigher l C r, e => .masseyHigher (l ++ C.fill e :: r)
  | .indeterminacy C, e => .indeterminacy (C.fill e)
  | .minimalModel C, e => .minimalModel (C.fill e)
  | .quasiIso₁ C x1, e => .quasiIso (C.fill e) x1
  | .quasiIso₂ x0 C, e => .quasiIso x0 (C.fill e)
  | .sullivanModel C, e => .sullivanModel (C.fill e)
  | .spatial C, e => .spatial (C.fill e)
  | .rationalType C, e => .rationalType (C.fill e)
  | .formalSpace C, e => .formalSpace (C.fill e)

inductive DGAStep : DGAExpr → DGAExpr → Type where
  | refl  : (a : DGAExpr) → DGAStep a a
  | symm  : DGAStep a b → DGAStep b a
  | trans : DGAStep a b → DGAStep b c → DGAStep a c
  | congrArg : (C : DGACtx) → DGAStep a b → DGAStep (C.fill a) (C.fill b)
  -- d²=0
  | d_squared_zero : DGAStep (DGAExpr.diff (DGAExpr.diff x)) DGAExpr.zero
  -- Leibniz
  | leibniz : DGAStep (DGAExpr.diff (DGAExpr.mul x y))
                       (DGAExpr.add (DGAExpr.mul (DGAExpr.diff x) y)
                                    (DGAExpr.mul x (DGAExpr.diff y)))
  -- Graded commutativity
  | graded_comm : DGAStep (DGAExpr.mul x y) (DGAExpr.mul y x)
  -- Algebra
  | mul_assoc : DGAStep (DGAExpr.mul (DGAExpr.mul a b) c)
                         (DGAExpr.mul a (DGAExpr.mul b c))
  | add_assoc : DGAStep (DGAExpr.add (DGAExpr.add a b) c)
                         (DGAExpr.add a (DGAExpr.add b c))
  | add_comm : DGAStep (DGAExpr.add a b) (DGAExpr.add b a)
  | mul_one : DGAStep (DGAExpr.mul a DGAExpr.one) a
  | one_mul : DGAStep (DGAExpr.mul DGAExpr.one a) a
  | add_zero : DGAStep (DGAExpr.add a DGAExpr.zero) a
  | zero_add : DGAStep (DGAExpr.add DGAExpr.zero a) a
  | add_neg : DGAStep (DGAExpr.add a (DGAExpr.neg a)) DGAExpr.zero
  | left_distrib : DGAStep (DGAExpr.mul a (DGAExpr.add b c))
                            (DGAExpr.add (DGAExpr.mul a b) (DGAExpr.mul a c))
  -- DG-module
  | mod_diff_squared : DGAStep (DGAExpr.modDiff (DGAExpr.modDiff m)) DGAExpr.zero
  | mod_leibniz : DGAStep (DGAExpr.modDiff (DGAExpr.modAction a m))
                           (DGAExpr.add (DGAExpr.modAction (DGAExpr.diff a) m)
                                        (DGAExpr.modAction a (DGAExpr.modDiff m)))
  -- Derived tensor
  | derived_tensor_assoc :
      DGAStep (DGAExpr.derivedTensor (DGAExpr.derivedTensor a b) c)
              (DGAExpr.derivedTensor a (DGAExpr.derivedTensor b c))
  | derived_tensor_unit :
      DGAStep (DGAExpr.derivedTensor a DGAExpr.one) a
  -- Koszul
  | koszul_self_dual : DGAStep (DGAExpr.koszulDual (DGAExpr.koszulDual a)) a
  | koszul_bar_equiv : DGAStep (DGAExpr.koszulDual a) (DGAExpr.bar a)
  | koszul_resolution : DGAStep (DGAExpr.koszulComplex a)
                                 (DGAExpr.quasiIso (DGAExpr.koszulComplex a) a)
  -- A∞
  | a_inf_m1_is_diff : DGAStep (DGAExpr.aInfM 1 [x]) (DGAExpr.diff x)
  | a_inf_m2_is_mul : DGAStep (DGAExpr.aInfM 2 [x, y]) (DGAExpr.mul x y)
  | a_inf_relation : DGAStep (DGAExpr.aInfM n xs) (DGAExpr.aInfM n xs)
  -- Bar/cobar
  | bar_diff : DGAStep (DGAExpr.diff (DGAExpr.bar a)) (DGAExpr.bar (DGAExpr.diff a))
  | cobar_diff : DGAStep (DGAExpr.diff (DGAExpr.cobar c)) (DGAExpr.cobar (DGAExpr.diff c))
  | bar_cobar_equiv : DGAStep (DGAExpr.cobar (DGAExpr.bar a))
                               (DGAExpr.quasiIso (DGAExpr.cobar (DGAExpr.bar a)) a)
  -- Cohomology
  | cohomology_of_cocycle : DGAStep (DGAExpr.diff (DGAExpr.cocycle x)) DGAExpr.zero
  | cocycle_represents : DGAStep (DGAExpr.cocycle x) (DGAExpr.cohomology x)
  -- Formality
  | formality : DGAStep (DGAExpr.formalSpace a)
                         (DGAExpr.quasiIso a (DGAExpr.cohomology a))
  -- Massey
  | massey_indeterminacy : DGAStep (DGAExpr.massey a b c)
                                    (DGAExpr.add (DGAExpr.massey a b c)
                                                 (DGAExpr.indeterminacy (DGAExpr.massey a b c)))
  -- Minimal model
  | minimal_exists : DGAStep a (DGAExpr.quasiIso (DGAExpr.minimalModel a) a)
  | minimal_unique : DGAStep (DGAExpr.minimalModel a) (DGAExpr.minimalModel a)
  | minimal_diff_decomposable : DGAStep (DGAExpr.diff (DGAExpr.minimalModel a))
                                         (DGAExpr.mul (DGAExpr.minimalModel a)
                                                      (DGAExpr.minimalModel a))
  -- Sullivan
  | sullivan_model_exists : DGAStep (DGAExpr.rationalType x)
                                     (DGAExpr.spatial (DGAExpr.sullivanModel x))
  | sullivan_spatial_adjunction : DGAStep (DGAExpr.sullivanModel (DGAExpr.spatial a)) a
  | sullivan_rational_equiv : DGAStep (DGAExpr.spatial (DGAExpr.sullivanModel x))
                                       (DGAExpr.rationalType x)

inductive DGAPath : DGAExpr → DGAExpr → Type where
  | nil  : (a : DGAExpr) → DGAPath a a
  | cons : DGAStep a b → DGAPath b c → DGAPath a c

/-! ## An interpretation in the integers

Read products, actions and tensor products as multiplication, and differentials,
minimal models and Massey products as zero.  Every rule becomes an equation between
integers. -/

mutual

/-- The value of a term. -/
def DGAExpr.val : DGAExpr → Int
  | .element n | .modElement n => n
  | .zero => 0
  | .one => 1
  | .add x y => x.val + y.val
  | .neg x => -x.val
  | .smul c x => c * x.val
  | .mul x y | .modAction x y | .tensor x y | .derivedTensor x y => x.val * y.val
  | .aInfM n xs => if n = 2 then DGAExpr.valProd xs else 0
  | .quasiIso _ x => x.val
  | .koszulDual x | .koszulComplex x | .aInfAlg x | .bar x | .cobar x => x.val
  | .cohomology x | .cocycle x | .sullivanModel x => x.val
  | .spatial x | .rationalType x | .formalSpace x => x.val
  | .diff _ | .modDiff _ | .minimalModel _ | .massey _ _ _ => 0
  | .masseyHigher _ | .indeterminacy _ | .barElem _ | .coboundary _ => 0

/-- The product of the values in a list. -/
def DGAExpr.valProd : List DGAExpr → Int
  | [] => 1
  | x :: xs => x.val * DGAExpr.valProd xs

end

theorem DGAExpr.valProd_append (l r : List DGAExpr) :
    DGAExpr.valProd (l ++ r) = DGAExpr.valProd l * DGAExpr.valProd r := by
  induction l with
  | nil => simp [DGAExpr.valProd]
  | cons x l ih => simp [DGAExpr.valProd, ih, Int.mul_assoc]

/-- Equal values stay equal inside a context. -/
theorem DGACtx.val_fill (C : DGACtx) {a b : DGAExpr} (h : a.val = b.val) :
    (C.fill a).val = (C.fill b).val := by
  induction C <;> simp_all [DGACtx.fill, DGAExpr.val, DGAExpr.valProd_append, DGAExpr.valProd]

set_option linter.unusedSimpArgs false in
/-- Every step keeps the value. -/
theorem DGAStep.val_eq {a b : DGAExpr} (s : DGAStep a b) : a.val = b.val := by
  induction s with
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congrArg C _ ih => exact C.val_fill ih
  | _ => simp [DGAExpr.val, DGAExpr.valProd, Int.add_assoc, Int.mul_assoc, Int.mul_add, Int.add_mul,
      Int.add_comm, Int.add_left_comm, Int.mul_comm, Int.mul_left_comm, Int.add_right_neg]

/-- Every path keeps the value. -/
theorem DGAPath.val_eq {a b : DGAExpr} (p : DGAPath a b) : a.val = b.val := by
  induction p with
  | nil => rfl
  | cons s _ ih => exact s.val_eq.trans ih

/-- The computational path between the values of two connected terms. -/
noncomputable def DGAPath.valPath {a b : DGAExpr} (p : DGAPath a b) : Path a.val b.val :=
  Path.stepChain p.val_eq

/-- Elements with different numbers are not connected. -/
theorem DGAPath.element_iff (m n : Nat) : Nonempty (DGAPath (.element m) (.element n)) ↔ m = n := by
  constructor
  · rintro ⟨p⟩
    have h := p.val_eq
    simp only [DGAExpr.val] at h
    omega
  · rintro rfl
    exact ⟨.nil _⟩

/-- One and zero are not connected. -/
theorem DGAPath.one_ne_zero : ¬ Nonempty (DGAPath .one .zero) := by
  rintro ⟨p⟩
  exact absurd p.val_eq (by simp [DGAExpr.val])

namespace DGAPath

noncomputable def trans : DGAPath a b → DGAPath b c → DGAPath a c
  | .nil _, q => q
  | .cons s p, q => .cons s (trans p q)

noncomputable def symm : DGAPath a b → DGAPath b a
  | .nil _ => .nil _
  | .cons s p => (symm p).trans (.cons (.symm s) (.nil _))

noncomputable def congrArg (C : DGACtx) : DGAPath a b → DGAPath (C.fill a) (C.fill b)
  | .nil _ => .nil _
  | .cons s p => .cons (.congrArg C s) (congrArg C p)

noncomputable def length : DGAPath a b → Nat
  | .nil _ => 0
  | .cons _ p => 1 + p.length

-- =========================================================================
-- DEFINITIONS
-- =========================================================================

-- === 1. d²=0 and Leibniz ===

noncomputable def d_squared_zero_path (x : DGAExpr) :
    DGAPath (DGAExpr.diff (DGAExpr.diff x)) DGAExpr.zero :=
  .cons .d_squared_zero (.nil _)

noncomputable def leibniz_rule_path (x y : DGAExpr) :
    DGAPath (DGAExpr.diff (DGAExpr.mul x y))
            (DGAExpr.add (DGAExpr.mul (DGAExpr.diff x) y)
                         (DGAExpr.mul x (DGAExpr.diff y))) :=
  .cons .leibniz (.nil _)

noncomputable def graded_comm_path (x y : DGAExpr) :
    DGAPath (DGAExpr.mul x y) (DGAExpr.mul y x) :=
  .cons .graded_comm (.nil _)

noncomputable def graded_comm_involutive (x y : DGAExpr) :
    DGAPath (DGAExpr.mul x y) (DGAExpr.mul x y) :=
  .cons .graded_comm (.cons .graded_comm (.nil _))

noncomputable def d_leibniz_chain (x y : DGAExpr) :
    DGAPath (DGAExpr.diff (DGAExpr.diff (DGAExpr.mul x y)))
            (DGAExpr.diff (DGAExpr.add (DGAExpr.mul (DGAExpr.diff x) y)
                                       (DGAExpr.mul x (DGAExpr.diff y)))) :=
  .cons (.congrArg (.diff .hole) .leibniz) (.nil _)

-- === 2. Algebra axioms ===

noncomputable def mul_assoc_path :
    DGAPath (DGAExpr.mul (DGAExpr.mul a b) c)
            (DGAExpr.mul a (DGAExpr.mul b c)) :=
  .cons .mul_assoc (.nil _)

noncomputable def add_comm_path :
    DGAPath (DGAExpr.add a b) (DGAExpr.add b a) :=
  .cons .add_comm (.nil _)

noncomputable def left_distrib_path :
    DGAPath (DGAExpr.mul a (DGAExpr.add b c))
            (DGAExpr.add (DGAExpr.mul a b) (DGAExpr.mul a c)) :=
  .cons .left_distrib (.nil _)

noncomputable def add_neg_path :
    DGAPath (DGAExpr.add a (DGAExpr.neg a)) DGAExpr.zero :=
  .cons .add_neg (.nil _)

-- === 3. DG-modules ===

noncomputable def mod_diff_squared_path (m : DGAExpr) :
    DGAPath (DGAExpr.modDiff (DGAExpr.modDiff m)) DGAExpr.zero :=
  .cons .mod_diff_squared (.nil _)

noncomputable def mod_leibniz_path (a m : DGAExpr) :
    DGAPath (DGAExpr.modDiff (DGAExpr.modAction a m))
            (DGAExpr.add (DGAExpr.modAction (DGAExpr.diff a) m)
                         (DGAExpr.modAction a (DGAExpr.modDiff m))) :=
  .cons .mod_leibniz (.nil _)

noncomputable def mod_diff_compat_chain (a m : DGAExpr) :
    DGAPath (DGAExpr.modDiff (DGAExpr.modDiff (DGAExpr.modAction a m)))
            (DGAExpr.modDiff (DGAExpr.add (DGAExpr.modAction (DGAExpr.diff a) m)
                                          (DGAExpr.modAction a (DGAExpr.modDiff m)))) :=
  .cons (.congrArg (.modDiff .hole) .mod_leibniz) (.nil _)

-- === 4. Derived tensor product ===

noncomputable def derived_tensor_assoc_path :
    DGAPath (DGAExpr.derivedTensor (DGAExpr.derivedTensor a b) c)
            (DGAExpr.derivedTensor a (DGAExpr.derivedTensor b c)) :=
  .cons .derived_tensor_assoc (.nil _)

noncomputable def derived_tensor_unit_path :
    DGAPath (DGAExpr.derivedTensor a DGAExpr.one) a :=
  .cons .derived_tensor_unit (.nil _)

-- === 5. Koszul duality ===

noncomputable def koszul_self_dual_path (a : DGAExpr) :
    DGAPath (DGAExpr.koszulDual (DGAExpr.koszulDual a)) a :=
  .cons .koszul_self_dual (.nil _)

noncomputable def koszul_bar_path (a : DGAExpr) :
    DGAPath (DGAExpr.koszulDual a) (DGAExpr.bar a) :=
  .cons .koszul_bar_equiv (.nil _)

noncomputable def koszul_resolution_path (a : DGAExpr) :
    DGAPath (DGAExpr.koszulComplex a)
            (DGAExpr.quasiIso (DGAExpr.koszulComplex a) a) :=
  .cons .koszul_resolution (.nil _)

-- Koszul dual → bar → cobar → quasi-iso chain
noncomputable def koszul_bar_cobar_chain (a : DGAExpr) :
    DGAPath (DGAExpr.cobar (DGAExpr.koszulDual a))
            (DGAExpr.cobar (DGAExpr.bar a)) :=
  .cons (.congrArg (.cobar .hole) .koszul_bar_equiv) (.nil _)

-- === 6. A∞ structure ===

noncomputable def a_inf_m1_is_diff_path (x : DGAExpr) :
    DGAPath (DGAExpr.aInfM 1 [x]) (DGAExpr.diff x) :=
  .cons .a_inf_m1_is_diff (.nil _)

noncomputable def a_inf_m2_is_mul_path (x y : DGAExpr) :
    DGAPath (DGAExpr.aInfM 2 [x, y]) (DGAExpr.mul x y) :=
  .cons .a_inf_m2_is_mul (.nil _)

noncomputable def a_inf_m1_squared_zero (x : DGAExpr) :
    DGAPath (DGAExpr.aInfM 1 [DGAExpr.aInfM 1 [x]]) DGAExpr.zero :=
  .cons (.congrArg (.aInfM 1 [] .hole []) .a_inf_m1_is_diff)
    (.cons .a_inf_m1_is_diff
      (.cons .d_squared_zero (.nil _)))

noncomputable def a_inf_m2_comm (x y : DGAExpr) :
    DGAPath (DGAExpr.aInfM 2 [x, y]) (DGAExpr.mul y x) :=
  .cons .a_inf_m2_is_mul (.cons .graded_comm (.nil _))

-- === 7. Bar/cobar constructions ===

noncomputable def bar_cobar_equivalence (a : DGAExpr) :
    DGAPath (DGAExpr.cobar (DGAExpr.bar a))
            (DGAExpr.quasiIso (DGAExpr.cobar (DGAExpr.bar a)) a) :=
  .cons .bar_cobar_equiv (.nil _)

noncomputable def bar_diff_path (a : DGAExpr) :
    DGAPath (DGAExpr.diff (DGAExpr.bar a)) (DGAExpr.bar (DGAExpr.diff a)) :=
  .cons .bar_diff (.nil _)

noncomputable def cobar_diff_path (c : DGAExpr) :
    DGAPath (DGAExpr.diff (DGAExpr.cobar c)) (DGAExpr.cobar (DGAExpr.diff c)) :=
  .cons .cobar_diff (.nil _)

noncomputable def bar_d_squared (a : DGAExpr) :
    DGAPath (DGAExpr.diff (DGAExpr.diff (DGAExpr.bar a))) DGAExpr.zero :=
  .cons .d_squared_zero (.nil _)

-- === 8. Formality ===

noncomputable def formality_path (a : DGAExpr) :
    DGAPath (DGAExpr.formalSpace a)
            (DGAExpr.quasiIso a (DGAExpr.cohomology a)) :=
  .cons .formality (.nil _)

noncomputable def formality_congrArg (a : DGAExpr) (C : DGACtx) :
    DGAPath (C.fill (DGAExpr.formalSpace a))
            (C.fill (DGAExpr.quasiIso a (DGAExpr.cohomology a))) :=
  (formality_path a).congrArg C

-- === 9. Massey products ===

noncomputable def massey_indeterminacy_path (a b c : DGAExpr) :
    DGAPath (DGAExpr.massey a b c)
            (DGAExpr.add (DGAExpr.massey a b c)
                         (DGAExpr.indeterminacy (DGAExpr.massey a b c))) :=
  .cons .massey_indeterminacy (.nil _)

noncomputable def massey_indeterminacy_congrArg (a b c : DGAExpr) (C : DGACtx) :
    DGAPath (C.fill (DGAExpr.massey a b c))
            (C.fill (DGAExpr.add (DGAExpr.massey a b c)
                            (DGAExpr.indeterminacy (DGAExpr.massey a b c)))) :=
  (massey_indeterminacy_path a b c).congrArg C

-- === 10. Minimal models ===

noncomputable def minimal_model_exists_path (a : DGAExpr) :
    DGAPath a (DGAExpr.quasiIso (DGAExpr.minimalModel a) a) :=
  .cons .minimal_exists (.nil _)

noncomputable def minimal_diff_decomposable_path (a : DGAExpr) :
    DGAPath (DGAExpr.diff (DGAExpr.minimalModel a))
            (DGAExpr.mul (DGAExpr.minimalModel a) (DGAExpr.minimalModel a)) :=
  .cons .minimal_diff_decomposable (.nil _)

noncomputable def minimal_model_formal_chain (a : DGAExpr) :
    DGAPath (DGAExpr.formalSpace a)
            (DGAExpr.quasiIso a (DGAExpr.cohomology a)) :=
  .cons .formality (.nil _)

-- === 11. Sullivan models / rational homotopy ===

noncomputable def sullivan_model_path (x : DGAExpr) :
    DGAPath (DGAExpr.rationalType x)
            (DGAExpr.spatial (DGAExpr.sullivanModel x)) :=
  .cons .sullivan_model_exists (.nil _)

noncomputable def sullivan_spatial_adjunction_path (a : DGAExpr) :
    DGAPath (DGAExpr.sullivanModel (DGAExpr.spatial a)) a :=
  .cons .sullivan_spatial_adjunction (.nil _)

noncomputable def sullivan_rational_equiv_path (x : DGAExpr) :
    DGAPath (DGAExpr.spatial (DGAExpr.sullivanModel x))
            (DGAExpr.rationalType x) :=
  .cons .sullivan_rational_equiv (.nil _)

noncomputable def sullivan_roundtrip (x : DGAExpr) :
    DGAPath (DGAExpr.rationalType x) (DGAExpr.rationalType x) :=
  .cons .sullivan_model_exists
    (.cons .sullivan_rational_equiv (.nil _))

-- === 12. Deep cross-cutting ===

-- Leibniz + graded commutativity chain
noncomputable def leibniz_comm_chain (x y : DGAExpr) :
    DGAPath (DGAExpr.diff (DGAExpr.mul x y))
            (DGAExpr.add (DGAExpr.mul y (DGAExpr.diff x))
                         (DGAExpr.mul (DGAExpr.diff y) x)) :=
  .cons .leibniz
    (.cons (.congrArg (.add₁ .hole _) .graded_comm)
      (.cons (.congrArg (.add₂ _ .hole) .graded_comm) (.nil _)))

-- A∞ m1 → diff → d²=0
noncomputable def ainf_d_squared_chain (x : DGAExpr) :
    DGAPath (DGAExpr.aInfM 1 [DGAExpr.aInfM 1 [x]]) DGAExpr.zero :=
  .cons (.congrArg (.aInfM 1 [] .hole []) .a_inf_m1_is_diff)
    (.cons .a_inf_m1_is_diff
      (.cons .d_squared_zero (.nil _)))

-- Cocycle → cohomology chain
noncomputable def cocycle_to_cohomology (x : DGAExpr) :
    DGAPath (DGAExpr.cocycle x) (DGAExpr.cohomology x) :=
  .cons .cocycle_represents (.nil _)

-- Cocycle has zero differential
noncomputable def cocycle_diff_zero (x : DGAExpr) :
    DGAPath (DGAExpr.diff (DGAExpr.cocycle x)) DGAExpr.zero :=
  .cons .cohomology_of_cocycle (.nil _)

-- Sullivan + minimal chain
noncomputable def sullivan_minimal_chain (x : DGAExpr) :
    DGAPath (DGAExpr.rationalType x)
            (DGAExpr.spatial (DGAExpr.sullivanModel x)) :=
  .cons .sullivan_model_exists (.nil _)

-- Bar preserves d²=0
noncomputable def bar_d_squared_chain (a : DGAExpr) :
    DGAPath (DGAExpr.diff (DGAExpr.diff (DGAExpr.bar a))) DGAExpr.zero :=
  .cons .d_squared_zero (.nil _)

-- Koszul dual is quasi-iso to bar
noncomputable def koszul_is_bar (a : DGAExpr) :
    DGAPath (DGAExpr.koszulDual a) (DGAExpr.bar a) :=
  .cons .koszul_bar_equiv (.nil _)

end DGAPath
end ComputationalPaths
