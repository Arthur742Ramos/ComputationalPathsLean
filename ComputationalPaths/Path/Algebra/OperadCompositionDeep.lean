/-
  Operad composition as a rewriting system
  ========================================

  `CExpr` is a language of operadic expressions: operations with an arity, partial
  composition, identities, permutations, and the bar, cobar, Koszul dual and transfer
  constructions.  A permutation is a word of adjacent transpositions, and `permFun` is the
  permutation it stands for.  `OpStep` lists rewrite rules between them, and `Path` is a sequence of
  steps.

  The rules are assumed, not proved from a definition of operads.  The terms don't record
  the input slot of a composition, block permutations or the colours of an identity, and
  the bar-cobar rules stand for weak equivalences.  A word may also move inputs beyond the
  arity of the operation it is applied to.

  Main results:

  * `Path.deg_eq`: the rules keep the operadic degree, which is the arity minus one.
  * `mu_iff`: associative products of different arities are not connected.
  * `comp_mu_iff`: `μ m ∘ μ n` is connected to `μ k` exactly when `k + 1 = m + n`.
  * `perm_mu_eq`: if `μ n` with two permutations are connected and `n ≠ 1`, the two
    permutations put the first input in the same place.
  * `swapSwapPath`: applying the same transposition twice gives the expression back.
  * `transpositions_not_commute`: the two orders of `(0 1)` and `(1 2)` give expressions
    that are not connected.
-/

import ComputationalPaths.Path.Basic.Core

/-!
# Rewriting of operadic expressions

`CExpr` is a syntax of compositions, permutations and bar, cobar, dual and transfer
constructions; `OpStep` lists rules that are assumed, not derived from operads; `Path`
(local to this file) is a sequence of steps.

* `Path.deg_eq` and `Path.weight_eq`: two invariants of the rules.
* `mu_iff`, `comp_mu_iff`, `perm_mu_eq`, `transpositions_not_commute`: expressions that the
  rules do or do not connect.
* Results on bar-cobar, Koszul duality and transfer only apply the corresponding rules.
-/

set_option linter.unusedVariables false

namespace OperadComp

-- ============================================================
-- §1  Operad Domain: Colored Composition Expressions
-- ============================================================

/-- A color (type label) for colored operads. -/
structure Color where
  id : Nat
deriving DecidableEq, Repr

/-- An operation in a colored operad. -/
structure OpSig where
  name   : String
  arity  : Nat
  color  : Nat  -- output color id
deriving DecidableEq, Repr

/-- Swap `s` and `s + 1`. -/
def adjSwap (s i : Nat) : Nat :=
  if i = s then s + 1 else if i = s + 1 then s else i

/-- The permutation that a word of adjacent transpositions stands for: `permFun σ i` is
the old place of the input that ends up in place `i`. -/
def permFun : List Nat → Nat → Nat
  | [], i => i
  | s :: σ, i => adjSwap s (permFun σ i)

/-- Words are joined by composing the permutations. -/
theorem permFun_append (σ τ : List Nat) (i : Nat) :
    permFun (σ ++ τ) i = permFun σ (permFun τ i) := by
  induction σ with
  | nil => rfl
  | cons s σ ih => simp only [List.cons_append, permFun, ih]

/-- Composition expressions — the rewriting domain. -/
inductive CExpr where
  | op     : OpSig → CExpr
  | comp   : CExpr → CExpr → CExpr
  | ident  : Nat → CExpr
  | perm   : CExpr → List Nat → CExpr
  | tensor : CExpr → CExpr → CExpr
  | bar    : CExpr → CExpr
  | cobar  : CExpr → CExpr
  | dual   : CExpr → CExpr
  | transf : CExpr → CExpr → CExpr
deriving DecidableEq, Repr

-- Notation helpers
def μ (n : Nat) : CExpr := CExpr.op ⟨"μ" ++ toString n, n, 0⟩
def η_op : CExpr := CExpr.op ⟨"η", 0, 0⟩
def m_op (n : Nat) : CExpr := CExpr.op ⟨"m" ++ toString n, n, 0⟩
def e_op (n : Nat) : CExpr := CExpr.op ⟨"e" ++ toString n, n, 0⟩


-- ============================================================
-- §2  Steps and Paths
-- ============================================================

/-- Expressions with one hole. -/
inductive OpCtx : Type where
  | hole : OpCtx
  | comp₁ : OpCtx → CExpr → OpCtx
  | comp₂ : CExpr → OpCtx → OpCtx
  | perm : OpCtx → List Nat → OpCtx
  | tensor₁ : OpCtx → CExpr → OpCtx
  | tensor₂ : CExpr → OpCtx → OpCtx
  | bar : OpCtx → OpCtx
  | cobar : OpCtx → OpCtx
  | dual : OpCtx → OpCtx
  | transf₁ : OpCtx → CExpr → OpCtx
  | transf₂ : CExpr → OpCtx → OpCtx

/-- Put an expression into the hole. -/
def OpCtx.fill : OpCtx → CExpr → CExpr
  | .hole, x => x
  | .comp₁ C g, x => .comp (C.fill x) g
  | .comp₂ f C, x => .comp f (C.fill x)
  | .perm C σ, x => .perm (C.fill x) σ
  | .tensor₁ C g, x => .tensor (C.fill x) g
  | .tensor₂ f C, x => .tensor f (C.fill x)
  | .bar C, x => .bar (C.fill x)
  | .cobar C, x => .cobar (C.fill x)
  | .dual C, x => .dual (C.fill x)
  | .transf₁ C g, x => .transf (C.fill x) g
  | .transf₂ f C, x => .transf f (C.fill x)

/-- One rewrite step between operadic expressions. -/
inductive OpStep : CExpr → CExpr → Type where
  | refl (a : CExpr) : OpStep a a
  | inv : OpStep a b → OpStep b a
  | congr (C : OpCtx) : OpStep a b → OpStep (C.fill a) (C.fill b)
  -- Composition
  | assoc (f g h : CExpr) : OpStep (.comp (.comp f g) h) (.comp f (.comp g h))
  | unitLeft (c : Nat) (f : CExpr) : OpStep (.comp (.ident c) f) f
  | unitRight (f : CExpr) (c : Nat) : OpStep (.comp f (.ident c)) f
  -- Permutations
  | permComp (f g : CExpr) (σ : List Nat) :
      OpStep (.perm (.comp f g) σ) (.comp (.perm f σ) (.perm g σ))
  | permNil (x : CExpr) : OpStep (.perm x []) x
  | permPerm (x : CExpr) (σ τ : List Nat) : OpStep (.perm (.perm x σ) τ) (.perm x (σ ++ τ))
  | permEq (x : CExpr) (σ τ : List Nat)
      (h : ∀ i, ComputationalPaths.Path (permFun σ i) (permFun τ i)) :
      OpStep (.perm x σ) (.perm x τ)
  -- The associative and the commutative operad
  | assComp (n k : Nat) (h : 0 < n) : OpStep (.comp (μ n) (μ k)) (μ (n + k - 1))
  | assUnit : OpStep (.comp (μ 2) η_op) (μ 1)
  | comComp (n k : Nat) (h : 0 < n) : OpStep (.comp (e_op n) (e_op k)) (e_op (n + k - 1))
  | comPerm (n : Nat) (σ : List Nat) : OpStep (.perm (e_op n) σ) (e_op n)
  -- Koszul duality
  | dualDual (x : CExpr) : OpStep x (.dual (.dual x))
  | dualComp (f g : CExpr) : OpStep (.dual (.comp f g)) (.comp (.dual g) (.dual f))
  | dualPerm (x : CExpr) (σ : List Nat) : OpStep (.dual (.perm x σ)) (.perm (.dual x) σ)
  -- Bar and cobar
  | cobarBar (p : CExpr) : OpStep (.cobar (.bar p)) p
  | barCobar (c : CExpr) : OpStep (.bar (.cobar c)) c
  | barComp (f g : CExpr) : OpStep (.bar (.comp f g)) (.comp (.bar f) (.bar g))
  -- Transfer
  | transfer (s t : CExpr) : OpStep (.transf s t) t
  | transferComp (f g t : CExpr) :
      OpStep (.transf (.comp f g) t) (.transf f (.transf g t))

/-- A sequence of steps. -/
inductive Path : CExpr → CExpr → Type where
  | nil  : (a : CExpr) → Path a a
  | cons : OpStep a b → Path b c → Path a c

noncomputable def Path.single (s : OpStep a b) : Path a b :=
  .cons s (.nil _)

noncomputable def Path.trans : Path a b → Path b c → Path a c
  | .nil _,    q => q
  | .cons s p, q => .cons s (p.trans q)

noncomputable def OpStep.symm : OpStep a b → OpStep b a
  | .refl a => .refl a
  | .inv s => s
  | s => .inv s

noncomputable def Path.symm : Path a b → Path b a
  | .nil a    => .nil a
  | .cons s p => p.symm.trans (.single s.symm)

noncomputable def Path.length : Path a b → Nat
  | .nil _    => 0
  | .cons _ p => 1 + p.length

/-- Apply a path inside a larger expression. -/
noncomputable def Path.congr (C : OpCtx) : Path a b → Path (C.fill a) (C.fill b)
  | .nil a => .nil (C.fill a)
  | .cons s p => .cons (.congr C s) (p.congr C)

-- §2a  Fundamental path algebra

/-- Trans is associative. -/
theorem path_trans_assoc (p : Path a b) (q : Path b c) (r : Path c d) :
    (p.trans q).trans r = p.trans (q.trans r) := by
  induction p with
  | nil _ => simp [Path.trans]
  | cons s _ ih => simp [Path.trans, ih]

/-- Nil is right identity for trans. -/
theorem path_trans_nil_right (p : Path a b) :
    p.trans (.nil b) = p := by
  induction p with
  | nil _ => simp [Path.trans]
  | cons s _ ih => simp [Path.trans, ih]

/-- Length distributes over trans. -/
theorem path_length_trans (p : Path a b) (q : Path b c) :
    (p.trans q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [Path.trans, Path.length]
  | cons s _ ih => simp [Path.trans, Path.length, ih, Nat.add_assoc]

/-- Length of symm equals length. -/
theorem symm_length (p : Path a b) : p.symm.length = p.length := by
  induction p with
  | nil _ => simp [Path.symm, Path.length]
  | cons s rest ih =>
    simp [Path.symm]
    rw [path_length_trans]
    simp [Path.single, Path.length]
    omega

/-- Applying a path inside an expression keeps its length. -/
theorem congr_length (C : OpCtx) (p : Path a b) : (p.congr C).length = p.length := by
  induction p with
  | nil _ => rfl
  | cons s _ ih => simp only [Path.congr, Path.length, ih]

-- §2b  The operadic degree

/-- The operadic degree: the arity minus one.  Composition adds degrees, and the other
constructions keep them. -/
def CExpr.deg : CExpr → Int
  | .op s => s.arity - 1
  | .ident _ => 0
  | .comp f g | .tensor f g => f.deg + g.deg
  | .perm x _ | .bar x | .cobar x | .dual x => x.deg
  | .transf _ t => t.deg

/-- Expressions of the same degree keep it inside a larger expression. -/
theorem OpCtx.deg_fill (C : OpCtx) {a b : CExpr} (h : a.deg = b.deg) :
    (C.fill a).deg = (C.fill b).deg := by
  induction C <;> simp_all [OpCtx.fill, CExpr.deg]

/-- Every rule keeps the degree. -/
theorem OpStep.deg_eq (s : OpStep a b) : a.deg = b.deg := by
  induction s with
  | inv _ ih => exact ih.symm
  | congr C _ ih => exact C.deg_fill ih
  | _ => simp only [CExpr.deg, μ, e_op, η_op] <;> omega

/-- Every path keeps the degree. -/
theorem Path.deg_eq (p : Path a b) : a.deg = b.deg := by
  induction p with
  | nil _ => rfl
  | cons s _ ih => exact s.deg_eq.trans ih

/-- The computational path between the degrees of two connected expressions. -/
noncomputable def Path.degPath (p : Path a b) : ComputationalPaths.Path a.deg b.deg :=
  ComputationalPaths.Path.stepChain p.deg_eq

/-- Associative products of different arities are not connected. -/
theorem mu_iff (m n : Nat) : Nonempty (Path (μ m) (μ n)) ↔ m = n := by
  constructor
  · rintro ⟨p⟩
    have h := p.deg_eq
    simp only [CExpr.deg, μ] at h
    omega
  · rintro rfl
    exact ⟨.nil _⟩

/-- Composing the products of arity `m` and `n` gives arity `m + n - 1` and no other. -/
theorem comp_mu_iff (m n k : Nat) (hm : 0 < m) :
    Nonempty (Path (.comp (μ m) (μ n)) (μ k)) ↔ k + 1 = m + n := by
  constructor
  · rintro ⟨p⟩
    have h := p.deg_eq
    simp only [CExpr.deg, μ] at h
    omega
  · intro h
    obtain rfl : k = m + n - 1 := by omega
    exact ⟨.single (.assComp m n hm)⟩

-- §2c  What the permutation rules keep apart

/-- The operation `e n` of the commutative operad. -/
def OpSig.isCom (s : OpSig) : Bool := s.name == "e" ++ toString s.arity

/-- A weight on the inputs.  An operation puts its degree on input zero, except that the
operations of the commutative operad weigh nothing.  Composition adds weights, and a
permutation moves them. -/
def CExpr.weight : CExpr → Nat → Int
  | .op s, i => if s.isCom then 0 else if i = 0 then s.arity - 1 else 0
  | .ident _, _ => 0
  | .comp f g, i | .tensor f g, i => f.weight i + g.weight i
  | .perm x σ, i => x.weight (permFun σ i)
  | .bar x, i | .cobar x, i | .dual x, i => x.weight i
  | .transf _ t, i => t.weight i

theorem mu_isCom (n : Nat) : (OpSig.mk ("μ" ++ toString n) n 0).isCom = false := by
  have h : ("μ" ++ toString n).toList ≠ ("e" ++ toString n).toList := by
    rw [String.toList_append, String.toList_append]
    intro h
    have h' := congrArg List.head? h
    simp at h'
  simp only [OpSig.isCom, beq_eq_false_iff_ne]
  exact fun e => h (congrArg String.toList e)

theorem e_isCom (n : Nat) : (OpSig.mk ("e" ++ toString n) n 0).isCom = true := by
  simp [OpSig.isCom]

theorem eta_isCom : (OpSig.mk "η" 0 0).isCom = false := by
  decide

/-- Expressions of the same weight keep it inside a larger expression. -/
theorem OpCtx.weight_fill (C : OpCtx) {a b : CExpr} (h : a.weight = b.weight) :
    (C.fill a).weight = (C.fill b).weight := by
  induction C with
  | hole => exact h
  | _ => funext i; simp_all [OpCtx.fill, CExpr.weight]

/-- Every rule keeps the weight. -/
theorem OpStep.weight_eq (s : OpStep a b) : a.weight = b.weight := by
  induction s with
  | inv _ ih => exact ih.symm
  | congr C _ ih => exact C.weight_fill ih
  | permNil x => funext i; simp only [CExpr.weight, permFun]
  | permPerm x σ τ => funext i; simp only [CExpr.weight, permFun_append]
  | permEq x σ τ h => funext i; simp only [CExpr.weight, (h i).toEq]
  | assComp n k h =>
    funext i
    simp only [CExpr.weight, μ, mu_isCom]
    by_cases hi : i = 0
    · simp only [hi, if_true, Bool.false_eq_true, if_false]
      omega
    · simp [hi]
  | assUnit =>
    funext i
    simp only [CExpr.weight, μ, η_op, mu_isCom, eta_isCom]
    by_cases hi : i = 0 <;> simp [hi]
  | comComp n k h => funext i; simp only [CExpr.weight, e_op, e_isCom, if_true, Int.add_zero]
  | comPerm n σ => funext i; simp only [CExpr.weight, e_op, e_isCom, if_true]
  | _ => funext i; simp only [CExpr.weight] <;> omega

/-- Every path keeps the weight. -/
theorem Path.weight_eq (p : Path a b) : a.weight = b.weight := by
  induction p with
  | nil _ => rfl
  | cons s _ ih => exact s.weight_eq.trans ih

/-- If `μ n` with two permutations are connected, and `n` is not one, then both
permutations put the first input in the same place. -/
theorem perm_mu_eq (n : Nat) (hn : n ≠ 1) (σ τ : List Nat)
    (h : Nonempty (Path (.perm (μ n) σ) (.perm (μ n) τ))) (i : Nat) :
    permFun σ i = 0 ↔ permFun τ i = 0 := by
  obtain ⟨p⟩ := h
  have hw := congrFun p.weight_eq i
  simp only [CExpr.weight, μ, mu_isCom] at hw
  by_cases h₁ : permFun σ i = 0 <;> by_cases h₂ : permFun τ i = 0 <;>
    simp_all <;> omega

/-- Swapping the first two inputs and then the last two of `μ 3` is not connected to the
other order. -/
theorem transpositions_not_commute :
    ¬ Nonempty (Path (.perm (.perm (μ 3) [0]) [1]) (.perm (.perm (μ 3) [1]) [0])) := by
  rintro ⟨p⟩
  have h := (perm_mu_eq 3 (by decide) ([0] ++ [1]) ([1] ++ [0])
    ⟨(Path.single (.inv (.permPerm (μ 3) [0] [1]))).trans
      (p.trans (.single (.permPerm (μ 3) [1] [0])))⟩ 1)
  exact absurd h (by decide)

/-- A word that stands for the identity permutation does nothing. -/
noncomputable def permIdPath (x : CExpr) (σ : List Nat) (h : ∀ i, permFun σ i = i) :
    Path (.perm x σ) x :=
  Path.trans
    (.single (.permEq x σ [] fun i => ComputationalPaths.Path.stepChain (h i)))
    (.single (.permNil x))

/-- Swapping twice gives the expression back, although the word is not empty. -/
noncomputable def swapSwapPath (x : CExpr) (s : Nat) :
    Path (.perm (.perm x [s]) [s]) x :=
  Path.trans (.single (.permPerm x [s] [s])) (permIdPath x _ fun i => by
    simp only [List.cons_append, List.nil_append, permFun, adjSwap]
    by_cases h₁ : i = s
    · simp [h₁]
    · by_cases h₂ : i = s + 1 <;> simp [h₁, h₂])

-- ============================================================
-- §3  Associativity Paths
-- ============================================================

/-- Associativity of γ-composition. -/
noncomputable def assocPath (f g h : CExpr) :
    Path (CExpr.comp (CExpr.comp f g) h) (CExpr.comp f (CExpr.comp g h)) :=
  .single (.assoc f g h)

/-- Double associativity — four-fold composition. -/
noncomputable def assocPath4 (f g h k : CExpr) :
    Path (CExpr.comp (CExpr.comp (CExpr.comp f g) h) k)
               (CExpr.comp f (CExpr.comp g (CExpr.comp h k))) :=
  Path.trans (.single (.assoc (.comp f g) h k)) (.single (.assoc f g (.comp h k)))

/-- Associativity path length is 1. -/
theorem assocPath_length (f g h : CExpr) :
    (assocPath f g h).length = 1 := rfl

/-- Double associativity path length is 2. -/
theorem assocPath4_length (f g h k : CExpr) :
    (assocPath4 f g h k).length = 2 := rfl

-- ============================================================
-- §4  Unit / Identity Paths
-- ============================================================

/-- Left unit — composing with identity on left. -/
noncomputable def leftUnitPath (f : CExpr) (c : Nat) :
    Path (CExpr.comp (CExpr.ident c) f) f :=
  .single (.unitLeft c f)

/-- Right unit — composing with identity on right. -/
noncomputable def rightUnitPath (f : CExpr) (c : Nat) :
    Path (CExpr.comp f (CExpr.ident c)) f :=
  .single (.unitRight f c)

/-- Unit coherence — left then right. -/
noncomputable def unitCoherencePath (f : CExpr) (c₁ c₂ : Nat) :
    Path (CExpr.comp (CExpr.ident c₁) (CExpr.comp f (CExpr.ident c₂))) f :=
  Path.trans (.single (.unitLeft c₁ (.comp f (.ident c₂)))) (.single (.unitRight f c₂))

/-- Unit coherence length. -/
theorem unitCoherence_length (f : CExpr) (c₁ c₂ : Nat) :
    (unitCoherencePath f c₁ c₂).length = 2 := rfl

-- ============================================================
-- §5  Equivariance Paths (Σ-action)
-- ============================================================

/-- Equivariance — permutation commutes with composition. -/
noncomputable def equivariancePath (f g : CExpr) (σ : List Nat) :
    Path (CExpr.perm (CExpr.comp f g) σ)
               (CExpr.comp (CExpr.perm f σ) (CExpr.perm g σ)) :=
  .single (.permComp f g σ)

/-- Double permutation — σ and then τ is the joined word. -/
noncomputable def doublePerm (x : CExpr) (σ τ : List Nat) :
    Path (CExpr.perm (CExpr.perm x σ) τ) (CExpr.perm x (σ ++ τ)) :=
  .single (.permPerm x σ τ)

/-- Equivariance + associativity composite path. -/
noncomputable def equivAssocPath (f g h : CExpr) (σ : List Nat) :
    Path (CExpr.perm (CExpr.comp (CExpr.comp f g) h) σ)
               (CExpr.comp (CExpr.perm f σ) (CExpr.comp (CExpr.perm g σ) (CExpr.perm h σ))) :=
  Path.trans (.single (.permComp (.comp f g) h σ))
    (Path.trans
      (.single (.congr (.comp₁ .hole (.perm h σ)) (.permComp f g σ)))
      (.single (.assoc (.perm f σ) (.perm g σ) (.perm h σ))))

/-- Equivariance + associativity path length. -/
theorem equivAssocPath_length (f g h : CExpr) (σ : List Nat) :
    (equivAssocPath f g h σ).length = 3 := rfl

-- ============================================================
-- §6  Free Operads
-- ============================================================

/-- Free operad inclusion preserves identity. -/
noncomputable def freeUnitPath (c : Nat) :
    Path (CExpr.ident c) (CExpr.ident c) :=
  .nil _

/-- Free operad composition path — roundtrip. -/
noncomputable def freeCompPath (f g : CExpr) :
    Path (CExpr.comp f g) (CExpr.comp f g) :=
  Path.trans (.single (.refl _)) (.single (.refl _))

/-- Free operad associativity. -/
noncomputable def freeAssocPath (f g h : CExpr) :
    Path (CExpr.comp (CExpr.comp f g) h) (CExpr.comp f (CExpr.comp g h)) :=
  .single (.assoc f g h)

/-- Free operad respects unit. -/
noncomputable def freeUnitCompPath (f : CExpr) (c : Nat) :
    Path (CExpr.comp (CExpr.ident c) f) f :=
  .single (.unitLeft c f)

-- ============================================================
-- §7  Operad Algebras
-- ============================================================

/-- Algebra action expression. -/
noncomputable def algAction (op : CExpr) (carrier : Nat) : CExpr :=
  CExpr.comp op (CExpr.ident carrier)

/-- Acting with `f ∘ g` is acting with `g` and then with `f`. -/
noncomputable def algAssocPath (f g : CExpr) (c : Nat) :
    Path (algAction (CExpr.comp f g) c) (CExpr.comp f (algAction g c)) :=
  .single (.assoc f g (.ident c))

/-- Algebra action respects unit. -/
noncomputable def algUnitPath (c : Nat) :
    Path (algAction (CExpr.ident c) c) (CExpr.ident c) :=
  .single (.unitLeft c (.ident c))

/-- The carrier label drops out, by the right unit law on both sides. -/
noncomputable def algMorphismPath (op : CExpr) (c₁ c₂ : Nat) :
    Path (algAction op c₁) (algAction op c₂) :=
  Path.trans (.single (.unitRight op c₁)) (.single (.inv (.unitRight op c₂)))

/-- Algebra associativity path length. -/
theorem algAssocPath_length (f g : CExpr) (c : Nat) :
    (algAssocPath f g c).length = 1 := rfl

-- ============================================================
-- §8  Koszul Duality
-- ============================================================

/-- Double Koszul — dual of dual. -/
noncomputable def doubleKoszulPath (x : CExpr) :
    Path x (CExpr.dual (CExpr.dual x)) :=
  .single (.dualDual x)

/-- Koszul respects composition. -/
noncomputable def koszulCompPath (f g : CExpr) :
    Path (CExpr.dual (CExpr.comp f g))
               (CExpr.comp (CExpr.dual g) (CExpr.dual f)) :=
  .single (.dualComp f g)

/-- Koszul + equivariance. -/
noncomputable def koszulEquivPath (x : CExpr) (σ : List Nat) :
    Path (CExpr.dual (CExpr.perm x σ)) (CExpr.perm (CExpr.dual x) σ) :=
  .single (.dualPerm x σ)

/-- Double Koszul length. -/
theorem doubleKoszulPath_length (x : CExpr) :
    (doubleKoszulPath x).length = 1 := rfl

-- ============================================================
-- §9  The associative operad
-- ============================================================

/-- `μ n ∘ μ 2` and `μ 2 ∘ μ n` are both the product of arity `n + 1`.  In an
A∞-operad this holds only up to homotopy. -/
noncomputable def assCommPath (n : Nat) (h : 0 < n) :
    Path (CExpr.comp (μ n) (μ 2)) (CExpr.comp (μ 2) (μ n)) :=
  Path.trans (.single (.assComp n 2 h)) (.single (.inv (by
    have s := OpStep.assComp 2 n (by omega)
    rwa [show 2 + n - 1 = n + 2 - 1 by omega] at s)))

/-- Composition of products. -/
noncomputable def assHigherPath (n k : Nat) (h : 0 < n) :
    Path (CExpr.comp (μ n) (μ k)) (μ (n + k - 1)) :=
  .single (.assComp n k h)

/-- Inserting the unit into the binary product gives the unary product. -/
noncomputable def assUnitPath :
    Path (CExpr.comp (μ 2) η_op) (μ 1) :=
  .single .assUnit

-- ============================================================
-- §10  The commutative operad
-- ============================================================

/-- Permutations act trivially on the commutative operad. -/
noncomputable def comCommPath (n : Nat) (σ : List Nat) :
    Path (CExpr.perm (e_op n) σ) (e_op n) :=
  .single (.comPerm n σ)

/-- Send every operation to the commutative operation of the same arity. -/
def toCom : CExpr → CExpr
  | .op s => e_op s.arity
  | .comp f g => .comp (toCom f) (toCom g)
  | .ident c => .ident c
  | .perm x σ => .perm (toCom x) σ
  | .tensor f g => .tensor (toCom f) (toCom g)
  | .bar x => .bar (toCom x)
  | .cobar x => .cobar (toCom x)
  | .dual x => .dual (toCom x)
  | .transf s t => .transf (toCom s) (toCom t)

/-- The map to the commutative operad sends `μ n` to `e n`. -/
noncomputable def toComMuPath (n : Nat) : ComputationalPaths.Path (toCom (μ n)) (e_op n) :=
  ComputationalPaths.Path.refl _

/-- The map to the commutative operad keeps the degree. -/
theorem toCom_deg (x : CExpr) : (toCom x).deg = x.deg := by
  induction x <;> simp_all [toCom, CExpr.deg, e_op]

/-- Composition in the commutative operad. -/
noncomputable def comCompPath (n k : Nat) (h : 0 < n) :
    Path (CExpr.comp (e_op n) (e_op k)) (e_op (n + k - 1)) :=
  .single (.comComp n k h)

/-- The image of a composition of associative products. -/
noncomputable def toComCompPath (n k : Nat) (h : 0 < n) :
    Path (toCom (CExpr.comp (μ n) (μ k))) (e_op (n + k - 1)) :=
  comCompPath n k h

-- ============================================================
-- §11  Bar-Cobar Construction
-- ============================================================

/-- Bar-cobar adjunction path — Ω(B(P)) ≃ P. -/
noncomputable def barCobarAdjPath (p : CExpr) :
    Path (CExpr.cobar (CExpr.bar p)) p :=
  .single (.cobarBar p)

/-- Cobar-bar path — B(Ω(C)) ≃ C. -/
noncomputable def cobarBarPath (c : CExpr) :
    Path (CExpr.bar (CExpr.cobar c)) c :=
  .single (.barCobar c)

/-- Bar-cobar roundtrip. -/
noncomputable def barCobarRoundtrip (p : CExpr) :
    Path p p :=
  Path.trans
    (barCobarAdjPath p).symm
    (barCobarAdjPath p)

/-- Bar-cobar roundtrip length. -/
theorem barCobarRoundtrip_length (p : CExpr) :
    (barCobarRoundtrip p).length = 2 := rfl

/-- Bar respects composition (up to path). -/
noncomputable def barCompPath (f g : CExpr) :
    Path (CExpr.bar (CExpr.comp f g))
               (CExpr.comp (CExpr.bar f) (CExpr.bar g)) :=
  .single (.barComp f g)

/-- Bar-cobar on A∞ operad. -/
noncomputable def barCobarAinfPath (n : Nat) :
    Path (CExpr.cobar (CExpr.bar (m_op n))) (m_op n) :=
  barCobarAdjPath (m_op n)

-- ============================================================
-- §12  Homotopy Transfer
-- ============================================================

/-- Homotopy transfer along retract. -/
noncomputable def transferPath (source target : CExpr) :
    Path (CExpr.transf source target) target :=
  .single (.transfer source target)

/-- Transfer respects composition. -/
noncomputable def transferCompPath (f g target : CExpr) :
    Path (CExpr.transf (CExpr.comp f g) target) target :=
  Path.trans (.single (.transferComp f g target))
    (Path.trans (.single (.transfer f (.transf g target))) (.single (.transfer g target)))

/-- Transfer is functorial. -/
noncomputable def transferFunctorialPath (a b c : CExpr) :
    Path (CExpr.transf a (CExpr.transf b c)) (CExpr.transf a c) :=
  .single (.congr (.transf₂ a .hole) (.transfer b c))

/-- Transfer respects A∞ structure. -/
noncomputable def transferAinfPath (n : Nat) (target : CExpr) :
    Path (CExpr.transf (m_op n) target) target :=
  .single (.transfer (m_op n) target)

/-- Transfer composition length. -/
theorem transferCompPath_length (f g target : CExpr) :
    (transferCompPath f g target).length = 3 := rfl

-- ============================================================
-- §13  Pentagon and Triangle Coherence
-- ============================================================

/-- Pentagon path — five associativity paths form a cycle. -/
noncomputable def pentagonPath (a b c d : CExpr) :
    Path (CExpr.comp (CExpr.comp (CExpr.comp a b) c) d)
               (CExpr.comp (CExpr.comp (CExpr.comp a b) c) d) :=
  Path.trans (.single (.assoc (.comp a b) c d))
    (Path.trans (.single (.assoc a b (.comp c d)))
      (Path.trans (.single (.inv (.congr (.comp₂ a .hole) (.assoc b c d))))
        (Path.trans (.single (.inv (.assoc a (.comp b c) d)))
          (.single (.inv (.congr (.comp₁ .hole d) (.assoc a b c)))))))

/-- Pentagon path length is 5. -/
theorem pentagonPath_length (a b c d : CExpr) :
    (pentagonPath a b c d).length = 5 := rfl

/-- Triangle path — unit + associativity coherence. -/
noncomputable def trianglePath (f g : CExpr) (c : Nat) :
    Path (CExpr.comp (CExpr.comp f (CExpr.ident c)) g) (CExpr.comp f g) :=
  Path.trans (.single (.assoc f (.ident c) g))
    (.single (.congr (.comp₂ f .hole) (.unitLeft c g)))

/-- Triangle path length. -/
theorem trianglePath_length (f g : CExpr) (c : Nat) :
    (trianglePath f g c).length = 2 := rfl

-- ============================================================
-- §14  Congruence and Structural Lemmas
-- ============================================================

/-- Lift a path through CExpr.bar. -/
noncomputable def congrBar (p : Path a b) : Path (CExpr.bar a) (CExpr.bar b) :=
  p.congr (.bar .hole)

/-- CongrBar preserves nil. -/
theorem congrBar_nil (x : CExpr) :
    congrBar (Path.nil x) = Path.nil (CExpr.bar x) := rfl

/-- Lift a path through CExpr.dual. -/
noncomputable def congrDual (p : Path a b) : Path (CExpr.dual a) (CExpr.dual b) :=
  p.congr (.dual .hole)

/-- CongrDual preserves nil. -/
theorem congrDual_nil (x : CExpr) :
    congrDual (Path.nil x) = Path.nil (CExpr.dual x) := rfl

/-- CongrBar keeps the length. -/
theorem congrBar_length (p : Path a b) : (congrBar p).length = p.length :=
  congr_length _ p

/-- Every path can be reversed with same length. -/
theorem path_reversible (p : Path a b) :
    ∃ q : Path b a, q.length = p.length :=
  ⟨p.symm, symm_length p⟩

end OperadComp
