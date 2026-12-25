/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Path.Rewrite.SimpleEquiv
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Derivatives of data types and zippers

Codes for polynomial type functors in one variable (sums, products and
composites) have a formal derivative, the type of one-hole contexts.  Read as
a polynomial with natural number coefficients, the derivative of a code is the
derivative of its polynomial, and the simplification steps keep the
polynomial.  Zippers on binary trees are navigation in one-hole contexts, and
one-hole contexts of lists are lists with a chosen position.

Recursive types are not among the codes, and McBride's dissection is not
treated.

Main results: `toPoly_deriv`, `DPath.toPoly_eq`, `NavPath.plug_eq`,
`applyNavs_plug`, `ListOneHole.equivPosition`.
-/

namespace DerivDeep

open ComputationalPaths
open Polynomial

-- ============================================================
-- §1  Type Functors (polynomial functors as data)
-- ============================================================

/-- Codes for polynomial functors in one variable. -/
inductive TyF where
  | zero   : TyF
  | one    : TyF
  | var    : TyF
  | sum    : TyF → TyF → TyF
  | prod   : TyF → TyF → TyF
  | comp   : TyF → TyF → TyF
deriving DecidableEq, Repr

/-- The formal derivative: the code of the one-hole contexts. -/
def TyF.deriv : TyF → TyF
  | .zero     => .zero
  | .one      => .zero
  | .var      => .one
  | .sum f g  => .sum f.deriv g.deriv
  | .prod f g => .sum (.prod f.deriv g) (.prod f g.deriv)
  | .comp f g => .prod (.comp f.deriv g) g.deriv

/-- The polynomial that counts the shapes of a code. -/
noncomputable def toPoly : TyF → Polynomial Nat
  | .zero     => 0
  | .one      => 1
  | .var      => X
  | .sum f g  => toPoly f + toPoly g
  | .prod f g => toPoly f * toPoly g
  | .comp f g => (toPoly f).comp (toPoly g)

/-- The derivative of codes is the derivative of polynomials. -/
noncomputable def toPoly_deriv (f : TyF) :
    Path (toPoly f.deriv) (derivative (toPoly f)) :=
  Path.stepChain (by
    induction f with
    | zero => simp [TyF.deriv, toPoly]
    | one => simp [TyF.deriv, toPoly]
    | var => simp [TyF.deriv, toPoly]
    | sum f g ihf ihg => simp [TyF.deriv, toPoly, ihf, ihg]
    | prod f g ihf ihg => simp [TyF.deriv, toPoly, derivative_mul, ihf, ihg]
    | comp f g ihf ihg =>
        simp [TyF.deriv, toPoly, derivative_comp, ihf, ihg, mul_comm])

-- ============================================================
-- §2  Simplification steps
-- ============================================================

inductive DStep : TyF → TyF → Type where
  | sumZeroL (f : TyF) : DStep (.sum .zero f) f
  | sumZeroR (f : TyF) : DStep (.sum f .zero) f
  | prodZeroL (f : TyF) : DStep (.prod .zero f) .zero
  | prodZeroR (f : TyF) : DStep (.prod f .zero) .zero
  | prodOneL (f : TyF) : DStep (.prod .one f) f
  | prodOneR (f : TyF) : DStep (.prod f .one) f
  | sumCongL {f₁ f₂ : TyF} (g : TyF) : DStep f₁ f₂ → DStep (.sum f₁ g) (.sum f₂ g)
  | sumCongR {g₁ g₂ : TyF} (f : TyF) : DStep g₁ g₂ → DStep (.sum f g₁) (.sum f g₂)
  | prodCongL {f₁ f₂ : TyF} (g : TyF) : DStep f₁ f₂ → DStep (.prod f₁ g) (.prod f₂ g)
  | prodCongR {g₁ g₂ : TyF} (f : TyF) : DStep g₁ g₂ → DStep (.prod f g₁) (.prod f g₂)

/-- Sequences of simplification steps. -/
inductive DPath : TyF → TyF → Prop where
  | refl (f : TyF) : DPath f f
  | step {f₁ f₂ f₃ : TyF} : DStep f₁ f₂ → DPath f₂ f₃ → DPath f₁ f₃

theorem DPath.trans {a b c : TyF}
    (p : DPath a b) (q : DPath b c) : DPath a c := by
  induction p with
  | refl _ => exact q
  | step s _ ih => exact .step s (ih q)

/-- Left sum congruence lifts to paths. -/
theorem DPath.congrArg_sumL {f₁ f₂ : TyF} (g : TyF)
    (p : DPath f₁ f₂) : DPath (.sum f₁ g) (.sum f₂ g) := by
  induction p with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (.sumCongL g s) ih

/-- Right sum congruence lifts to paths. -/
theorem DPath.congrArg_sumR {g₁ g₂ : TyF} (f : TyF)
    (p : DPath g₁ g₂) : DPath (.sum f g₁) (.sum f g₂) := by
  induction p with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (.sumCongR f s) ih

/-- Left product congruence lifts to paths. -/
theorem DPath.congrArg_prodL {f₁ f₂ : TyF} (g : TyF)
    (p : DPath f₁ f₂) : DPath (.prod f₁ g) (.prod f₂ g) := by
  induction p with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (.prodCongL g s) ih

/-- Right product congruence lifts to paths. -/
theorem DPath.congrArg_prodR {g₁ g₂ : TyF} (f : TyF)
    (p : DPath g₁ g₂) : DPath (.prod f g₁) (.prod f g₂) := by
  induction p with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (.prodCongR f s) ih

/-- A simplification step keeps the polynomial. -/
theorem DStep.toPoly_eq {f g : TyF} (s : DStep f g) : toPoly f = toPoly g := by
  induction s <;> simp [toPoly, *]

/-- So do sequences of steps. -/
noncomputable def DPath.toPoly_eq {f g : TyF} (p : DPath f g) :
    Path (toPoly f) (toPoly g) :=
  Path.stepChain (by
    induction p with
    | refl _ => rfl
    | step s _ ih => exact s.toPoly_eq.trans ih)

/-- `X` does not simplify to `1`. -/
theorem not_dpath_var_one : ¬ DPath .var .one := fun p => by
  have h := _root_.congrArg (Polynomial.eval 2) p.toPoly_eq.toEq
  simp [toPoly] at h

/-! ### Examples -/

/-- `1 × (0 + F)` simplifies to `F`. -/
theorem dpath_prod_one_sum_zero (f : TyF) :
    DPath (.prod .one (.sum .zero f)) f :=
  DPath.trans (DPath.congrArg_prodR TyF.one (.step (.sumZeroL f) (.refl f)))
    (.step (.prodOneL f) (.refl f))

/-- `∂(0 × F)` simplifies to `0`. -/
theorem deriv_zero_prod_path (f : TyF) :
    DPath (TyF.deriv (.prod .zero f)) .zero :=
  DPath.trans
    (DPath.congrArg_sumL (.prod .zero f.deriv) (.step (.prodZeroL f) (.refl _)))
    (.step (.sumZeroL _) (.step (.prodZeroL f.deriv) (.refl _)))

/-- `∂(X × 1)` simplifies to `1`. -/
theorem deriv_x_times_one_path :
    DPath (TyF.deriv (.prod .var .one)) .one :=
  DPath.trans (DPath.congrArg_sumR _ (.step (.prodZeroR _) (.refl _)))
    (.step (.sumZeroR _) (.step (.prodOneL _) (.refl _)))

/-- `∂(X ∘ 1)` simplifies to `0`. -/
theorem chain_const_inner_path :
    DPath (TyF.deriv (.comp .var .one)) .zero :=
  .step (.prodZeroR _) (.refl _)

-- ============================================================
-- §3  Zippers on binary trees
-- ============================================================

inductive BTree where
  | leaf : BTree
  | node : BTree → Nat → BTree → BTree
deriving DecidableEq, Repr

/-- A one-hole context of a binary tree, read from the hole upwards. -/
inductive TreeCtx where
  | top   : TreeCtx
  | left  : TreeCtx → Nat → BTree → TreeCtx
  | right : BTree → Nat → TreeCtx → TreeCtx
deriving DecidableEq, Repr

/-- Fill the hole of a context. -/
def TreeCtx.plug : TreeCtx → BTree → BTree
  | .top, t => t
  | .left ctx v r, t => ctx.plug (.node t v r)
  | .right l v ctx, t => ctx.plug (.node l v t)

/-- A subtree in focus together with its context. -/
structure Zipper where
  focus : BTree
  ctx   : TreeCtx
deriving DecidableEq, Repr

/-- The whole tree of a zipper. -/
def Zipper.plug (z : Zipper) : BTree := z.ctx.plug z.focus

def Zipper.goLeft : Zipper → Option Zipper
  | ⟨.node l v r, ctx⟩ => some ⟨l, .left ctx v r⟩
  | ⟨.leaf, _⟩ => none

def Zipper.goRight : Zipper → Option Zipper
  | ⟨.node l v r, ctx⟩ => some ⟨r, .right l v ctx⟩
  | ⟨.leaf, _⟩ => none

def Zipper.goUp : Zipper → Option Zipper
  | ⟨_, .top⟩ => none
  | ⟨t, .left ctx v r⟩ => some ⟨.node t v r, ctx⟩
  | ⟨t, .right l v ctx⟩ => some ⟨.node l v t, ctx⟩

/-- Going left keeps the tree. -/
noncomputable def Zipper.plug_goLeft {z z' : Zipper} (h : z.goLeft = some z') :
    Path z'.plug z.plug :=
  Path.stepChain (by
    obtain ⟨_ | ⟨l, v, r⟩, ctx⟩ := z
    · simp [Zipper.goLeft] at h
    · obtain rfl := Option.some.inj h
      rfl)

/-- Going right keeps the tree. -/
noncomputable def Zipper.plug_goRight {z z' : Zipper} (h : z.goRight = some z') :
    Path z'.plug z.plug :=
  Path.stepChain (by
    obtain ⟨_ | ⟨l, v, r⟩, ctx⟩ := z
    · simp [Zipper.goRight] at h
    · obtain rfl := Option.some.inj h
      rfl)

/-- Going up keeps the tree. -/
noncomputable def Zipper.plug_goUp {z z' : Zipper} (h : z.goUp = some z') :
    Path z'.plug z.plug :=
  Path.stepChain (by
    obtain ⟨t, _ | ⟨ctx, v, r⟩ | ⟨l, v, ctx⟩⟩ := z
    · simp [Zipper.goUp] at h
    · obtain rfl := Option.some.inj h
      rfl
    · obtain rfl := Option.some.inj h
      rfl)

/-- Left then up recovers the original zipper. -/
theorem goLeft_then_up (l r : BTree) (v : Nat) (ctx : TreeCtx) :
    let z := Zipper.mk (.node l v r) ctx
    let z' := Zipper.mk l (.left ctx v r)
    z.goLeft = some z' ∧ z'.goUp = some z := by
  simp [Zipper.goLeft, Zipper.goUp]

/-- Right then up recovers the original zipper. -/
theorem goRight_then_up (l r : BTree) (v : Nat) (ctx : TreeCtx) :
    let z := Zipper.mk (.node l v r) ctx
    let z' := Zipper.mk r (.right l v ctx)
    z.goRight = some z' ∧ z'.goUp = some z := by
  simp [Zipper.goRight, Zipper.goUp]

-- ============================================================
-- §4  Navigation
-- ============================================================

inductive NavStep : Zipper → Zipper → Type where
  | goLeft (z z' : Zipper) : z.goLeft = some z' → NavStep z z'
  | goRight (z z' : Zipper) : z.goRight = some z' → NavStep z z'
  | goUp (z z' : Zipper) : z.goUp = some z' → NavStep z z'

inductive NavPath : Zipper → Zipper → Prop where
  | refl (z : Zipper) : NavPath z z
  | step {z₁ z₂ z₃ : Zipper} : NavStep z₁ z₂ → NavPath z₂ z₃ → NavPath z₁ z₃

theorem NavPath.trans {a b c : Zipper}
    (p : NavPath a b) (q : NavPath b c) : NavPath a c := by
  induction p with
  | refl _ => exact q
  | step s _ ih => exact .step s (ih q)

/-- A navigation step keeps the tree. -/
noncomputable def NavStep.plug_eq {z z' : Zipper} : NavStep z z' → Path z'.plug z.plug
  | .goLeft _ _ h => Zipper.plug_goLeft h
  | .goRight _ _ h => Zipper.plug_goRight h
  | .goUp _ _ h => Zipper.plug_goUp h

/-- Navigation keeps the tree. -/
noncomputable def NavPath.plug_eq {z z' : Zipper} (p : NavPath z z') :
    Path z'.plug z.plug :=
  Path.stepChain (by
    induction p with
    | refl _ => rfl
    | step s _ ih => exact ih.trans s.plug_eq.toEq)

/-- Moves of a zipper, and a change of the label in focus. -/
inductive NavAction where
  | left | right | up | modify (f : Nat → Nat)

def applyNav : Zipper → NavAction → Option Zipper
  | z, .left => z.goLeft
  | z, .right => z.goRight
  | z, .up => z.goUp
  | ⟨.node l v r, ctx⟩, .modify f => some ⟨.node l (f v) r, ctx⟩
  | ⟨.leaf, _⟩, .modify _ => none

def applyNavs : Zipper → List NavAction → Option Zipper
  | z, [] => some z
  | z, a :: as => match applyNav z a with
    | some z' => applyNavs z' as
    | none => none

/-- A sequence of actions without `modify` keeps the tree. -/
noncomputable def applyNavs_plug {z z' : Zipper} {as : List NavAction}
    (hm : ∀ f, NavAction.modify f ∉ as) (h : applyNavs z as = some z') :
    Path z'.plug z.plug :=
  Path.stepChain (by
    induction as generalizing z with
    | nil =>
        obtain rfl := Option.some.inj h
        rfl
    | cons a as ih =>
        have hm' : ∀ f, NavAction.modify f ∉ as :=
          fun f hf => hm f (List.mem_cons_of_mem a hf)
        unfold applyNavs at h
        cases ha : applyNav z a with
        | none => simp [ha] at h
        | some w =>
            rw [ha] at h
            refine (ih hm' h).trans ?_
            cases a with
            | left => exact (Zipper.plug_goLeft ha).toEq
            | right => exact (Zipper.plug_goRight ha).toEq
            | up => exact (Zipper.plug_goUp ha).toEq
            | modify f => exact absurd List.mem_cons_self (hm f))

/-- With `modify` the tree can change. -/
theorem applyNavs_modify_changes :
    ∃ z z', applyNavs z [.modify Nat.succ] = some z' ∧ z'.plug ≠ z.plug :=
  ⟨⟨.node .leaf 0 .leaf, .top⟩, ⟨.node .leaf 1 .leaf, .top⟩, rfl, by decide⟩

-- ============================================================
-- §5  One-hole contexts for lists
-- ============================================================

structure ListOneHole (α : Type) where
  prefix_ : List α
  suffix_ : List α
deriving Repr

def ListOneHole.plug {α : Type} (ctx : ListOneHole α) (a : α) : List α :=
  ctx.prefix_ ++ [a] ++ ctx.suffix_

theorem ListOneHole.plug_length {α : Type} (ctx : ListOneHole α) (a : α) :
    (ctx.plug a).length = ctx.prefix_.length + 1 + ctx.suffix_.length := by
  simp [ListOneHole.plug, List.length_append]
  omega

/-- Plugging is injective in the value. -/
theorem ListOneHole.plug_injective {α : Type}
    (ctx : ListOneHole α) (a b : α)
    (h : ctx.plug a = ctx.plug b) : a = b := by
  simp [ListOneHole.plug] at h
  exact h

/-- A one-hole context with an element is the same as a list with a chosen
position. -/
def ListOneHole.equivPosition (α : Type) :
    Path.SimpleEquiv (ListOneHole α × α) (Σ l : List α, Fin l.length) where
  toFun := fun p =>
    ⟨p.1.plug p.2, ⟨p.1.prefix_.length, by rw [ListOneHole.plug_length]; omega⟩⟩
  invFun := fun q => (⟨q.1.take q.2, q.1.drop (q.2 + 1)⟩, q.1[q.2])
  left_inv := by
    rintro ⟨⟨pre, suf⟩, a⟩
    simp [ListOneHole.plug]
  right_inv := by
    rintro ⟨l, i, hi⟩
    have h : (ListOneHole.mk (l.take i) (l.drop (i + 1))).plug l[i] = l := by
      simp [ListOneHole.plug]
    refine Sigma.ext h ((Fin.heq_ext_iff (_root_.congrArg List.length h)).mpr ?_)
    simp [Nat.min_eq_left (Nat.le_of_lt hi)]

end DerivDeep
