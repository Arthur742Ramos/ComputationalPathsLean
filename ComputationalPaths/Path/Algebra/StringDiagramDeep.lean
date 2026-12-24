/-
  String diagrams as paths between wire types
  ===========================================

  `Wire` is a language of wire types with tensor products and duals, and `WStep` lists
  the structural moves between them: associators, unitors, braidings, and the units and
  counits of duality.  A `WPath` is a diagram read from top to bottom.

  Main results:

  * `WPath.deg_eq`: structural moves keep the degree, in which a dual counts negatively.
    So `WPath.base_iff`: different primitive wires are not connected.
  * `Adjunction.deg_right`, `FrobObj.deg_carrier`: a right dual has the opposite degree,
    and a Frobenius object made of structural moves has degree zero.  No primitive wire
    carries one (`FrobObj.carrier_ne_base`), and `endFrob a` is the one on `a ⊗ a*`.
  * `hexagon_crossings`, `yangBaxter_crossings`: both sides of the hexagon and of the
    Yang-Baxter equation cross the same number of strands.

  `Cell2 p q` is equality of paths as lists of moves.  It doesn't contain the coherence
  laws: `pentagon_no_cell` shows that the two sides of the pentagon are different paths,
  and `reidemeisterII_no_cell` and `reidemeisterIII_no_cell` say the same of the two sides
  of the second and third Reidemeister moves.
-/

import ComputationalPaths.Path.Basic.Core

/-!
# Formal moves between wire types

`Wire` is a syntax of tensors and duals, `WStep` a list of structural moves and `WPath` a
list of such moves. No monoidal category is interpreted.

- `WPath.deg_eq`: moves preserve the degree, giving `WPath.base_iff`.
- `hexagon_crossings` and `yangBaxter_crossings` compare crossing counts.
- `Cell2` is equality of move lists; `pentagon_no_cell` and `reidemeisterII_no_cell` show
  that it does not identify the two sides of these laws.
- Many other results compare path lengths. `FrobObj` and `Adjunction` carry no equations.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace StringDiagramDeep

-- ============================================================
-- §1  Wire Labels (0-cells) and Box Labels
-- ============================================================

/-- A wire type in a string diagram (0-cell / object). -/
inductive Wire where
  | unit                          -- monoidal unit I
  | base   : Nat → Wire          -- primitive wire types
  | tensor : Wire → Wire → Wire  -- A ⊗ B
  | dual   : Wire → Wire         -- A*
deriving DecidableEq, Repr

-- ============================================================
-- §2  Steps, Paths, 2-Cells
-- ============================================================

/-- A single rewrite step on wire expressions. -/
inductive WStep : Wire → Wire → Type where
  | tensorAssoc     : WStep (Wire.tensor (Wire.tensor a b) c)
                             (Wire.tensor a (Wire.tensor b c))
  | tensorAssocInv  : WStep (Wire.tensor a (Wire.tensor b c))
                             (Wire.tensor (Wire.tensor a b) c)
  | unitLeft        : WStep (Wire.tensor Wire.unit a) a
  | unitLeftInv     : WStep a (Wire.tensor Wire.unit a)
  | unitRight       : WStep (Wire.tensor a Wire.unit) a
  | unitRightInv    : WStep a (Wire.tensor a Wire.unit)
  | braidSwap       : WStep (Wire.tensor a b) (Wire.tensor b a)
  | dualInvol       : WStep (Wire.dual (Wire.dual a)) a
  | dualInvolInv    : WStep a (Wire.dual (Wire.dual a))
  | snakeEta        : (a : Wire) → WStep Wire.unit
                             (Wire.tensor a (Wire.dual a))
  | snakeEps        : (a : Wire) → WStep (Wire.tensor (Wire.dual a) a)
                             Wire.unit
  | identity        : (a : Wire) → WStep a a
  | tensorMap       : WStep a b → WStep c d →
                        WStep (Wire.tensor a c) (Wire.tensor b d)
  | snakeEtaInv     : (a : Wire) → WStep (Wire.tensor a (Wire.dual a))
                             Wire.unit
  | snakeEpsInv     : (a : Wire) → WStep Wire.unit
                             (Wire.tensor (Wire.dual a) a)

/-- Multi-step computational path on wires. -/
inductive WPath : Wire → Wire → Type where
  | nil  : (a : Wire) → WPath a a
  | cons : WStep a b → WPath b c → WPath a c

/-- Single step as path. -/
noncomputable def WPath.single (s : WStep a b) : WPath a b :=
  .cons s (.nil _)

/-- Path composition (trans). -/
noncomputable def WPath.trans : WPath a b → WPath b c → WPath a c
  | .nil _, q => q
  | .cons s p, q => .cons s (p.trans q)

/-- Step inversion. -/
noncomputable def WStep.symm : WStep a b → WStep b a
  | .tensorAssoc     => .tensorAssocInv
  | .tensorAssocInv  => .tensorAssoc
  | .unitLeft        => .unitLeftInv
  | .unitLeftInv     => .unitLeft
  | .unitRight       => .unitRightInv
  | .unitRightInv    => .unitRight
  | .braidSwap       => .braidSwap
  | .dualInvol       => .dualInvolInv
  | .dualInvolInv    => .dualInvol
  | .snakeEta a      => .snakeEtaInv a
  | .snakeEps a      => .snakeEpsInv a
  | .snakeEtaInv a   => .snakeEta a
  | .snakeEpsInv a   => .snakeEps a
  | .identity a      => .identity a
  | .tensorMap s t   => .tensorMap s.symm t.symm

/-- Path inversion (symm). -/
noncomputable def WPath.symm : WPath a b → WPath b a
  | .nil a    => .nil a
  | .cons s p => p.symm.trans (.single s.symm)

/-- Path length. -/
noncomputable def WPath.length : WPath a b → Nat
  | .nil _    => 0
  | .cons _ p => 1 + p.length

-- ============================================================
-- §2a  Degree and Crossings
-- ============================================================

/-- The degree of a wire: primitive wires count `n + 1`, and a dual counts negatively. -/
def Wire.deg : Wire → Int
  | .unit => 0
  | .base n => n + 1
  | .tensor a b => a.deg + b.deg
  | .dual a => -a.deg

/-- The number of primitive strands in a wire. -/
def Wire.size : Wire → Nat
  | .unit => 0
  | .base _ => 1
  | .tensor a b => a.size + b.size
  | .dual a => a.size

/-- Every structural move keeps the degree. -/
theorem WStep.deg_eq (s : WStep a b) : a.deg = b.deg := by
  induction s with
  | tensorMap _ _ ih₁ ih₂ => simp only [Wire.deg, ih₁, ih₂]
  | _ => simp only [Wire.deg] <;> omega

/-- Every path keeps the degree. -/
theorem WPath.deg_eq (p : WPath a b) : a.deg = b.deg := by
  induction p with
  | nil _ => rfl
  | cons s _ ih => exact s.deg_eq.trans ih

/-- The computational path between the degrees of two connected wires. -/
noncomputable def WPath.degPath (p : WPath a b) : ComputationalPaths.Path a.deg b.deg :=
  ComputationalPaths.Path.stepChain p.deg_eq

/-- Different primitive wires are not connected. -/
theorem WPath.base_iff (m n : Nat) :
    Nonempty (WPath (Wire.base m) (Wire.base n)) ↔ m = n := by
  constructor
  · rintro ⟨p⟩
    have h := p.deg_eq
    simp only [Wire.deg] at h
    omega
  · rintro rfl
    exact ⟨.nil _⟩

/-- The number of strand crossings in a move: braiding `a` past `b` crosses every strand
of `a` with every strand of `b`. -/
def WStep.crossings : {a b : Wire} → WStep a b → Nat
  | _, _, @WStep.braidSwap a b => a.size * b.size
  | _, _, .tensorMap s t => s.crossings + t.crossings
  | _, _, .tensorAssoc | _, _, .tensorAssocInv | _, _, .unitLeft | _, _, .unitLeftInv
  | _, _, .unitRight | _, _, .unitRightInv | _, _, .dualInvol | _, _, .dualInvolInv
  | _, _, .snakeEta _ | _, _, .snakeEps _ | _, _, .snakeEtaInv _ | _, _, .snakeEpsInv _
  | _, _, .identity _ => 0

/-- The number of strand crossings in a path. -/
def WPath.crossings : {a b : Wire} → WPath a b → Nat
  | _, _, .nil _ => 0
  | _, _, .cons s p => s.crossings + p.crossings

-- ============================================================
-- §3  2-Cell Structure
-- ============================================================

/-- A 2-cell between paths (witness that two paths are equal). -/
structure Cell2 {a b : Wire} (p q : WPath a b) where
  witness : p = q

noncomputable def Cell2.id (p : WPath a b) : Cell2 p p := ⟨rfl⟩

/-- Vertical composition of 2-cells. -/
noncomputable def Cell2.vcomp {p q r : WPath a b} (σ : Cell2 p q) (τ : Cell2 q r) : Cell2 p r :=
  ⟨σ.witness.trans τ.witness⟩

/-- Vertical inverse of 2-cell. -/
noncomputable def Cell2.vinv {p q : WPath a b} (σ : Cell2 p q) : Cell2 q p :=
  ⟨σ.witness.symm⟩

/-- Left whiskering via congrArg. -/
noncomputable def whiskerL (r : WPath a b) {p q : WPath b c} (σ : Cell2 p q) :
    Cell2 (r.trans p) (r.trans q) :=
  ⟨congrArg (WPath.trans r) σ.witness⟩

/-- Right whiskering via congrArg. -/
noncomputable def whiskerR {p q : WPath a b} (σ : Cell2 p q) (r : WPath b c) :
    Cell2 (p.trans r) (q.trans r) :=
  ⟨congrArg (· |>.trans r) σ.witness⟩

-- ============================================================
-- §4  Fundamental Path Algebra
-- ============================================================

/-- Trans is associative. -/
theorem wpath_trans_assoc (p : WPath a b) (q : WPath b c) (r : WPath c d) :
    (p.trans q).trans r = p.trans (q.trans r) := by
  induction p with
  | nil _ => simp [WPath.trans]
  | cons s _ ih => simp [WPath.trans, ih]

/-- Nil is right identity. -/
theorem wpath_trans_nil_right (p : WPath a b) :
    p.trans (.nil b) = p := by
  induction p with
  | nil _ => simp [WPath.trans]
  | cons s _ ih => simp [WPath.trans, ih]

/-- Length is additive under trans. -/
theorem wpath_length_trans (p : WPath a b) (q : WPath b c) :
    (p.trans q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [WPath.trans, WPath.length]
  | cons s _ ih => simp [WPath.trans, WPath.length, ih, Nat.add_assoc]

/-- Single has length 1. -/
theorem wpath_single_length (s : WStep a b) :
    (WPath.single s).length = 1 := by
  simp [WPath.single, WPath.length, WPath.nil, Nat.add_comm]

-- ============================================================
-- §5  Horizontal Composition (Tensor of Paths)
-- ============================================================

/-- Lift a step to act on the left factor of a tensor. -/
noncomputable def WStep.tensorLeft (s : WStep a b) (c : Wire) :
    WStep (Wire.tensor a c) (Wire.tensor b c) :=
  .tensorMap s (.identity c)

/-- Lift a step to act on the right factor of a tensor. -/
noncomputable def WStep.tensorRight (c : Wire) (s : WStep a b) :
    WStep (Wire.tensor c a) (Wire.tensor c b) :=
  .tensorMap (.identity c) s

/-- Horizontal composition of paths (tensor). -/
noncomputable def WPath.hcomp : WPath a b → WPath c d →
    WPath (Wire.tensor a c) (Wire.tensor b d)
  | .nil a, .nil c => .nil (Wire.tensor a c)
  | .nil a, .cons s q =>
      .cons (.tensorRight a s) (WPath.hcomp (.nil a) q)
  | .cons s p, q =>
      .cons (.tensorLeft s _) (WPath.hcomp p q)

/-- Hcomp of nil,nil is nil. -/
theorem hcomp_nil_nil (a c : Wire) :
    WPath.hcomp (WPath.nil a) (WPath.nil c) = WPath.nil (Wire.tensor a c) := by
  simp [WPath.hcomp]

/-- Length of hcomp. -/
theorem hcomp_length (p : WPath a b) (q : WPath c d) :
    (WPath.hcomp p q).length = p.length + q.length := by
  induction p with
  | nil a =>
    induction q with
    | nil _ => simp [WPath.hcomp, WPath.length]
    | cons s _ ih => simp [WPath.hcomp, WPath.length, ih]
  | cons s _ ihp =>
    simp [WPath.hcomp, WPath.length, ihp]
    omega

-- ============================================================
-- §6  Interchange Law
-- ============================================================

/-- Interchange length equality.
    (p1 ⊗ p2) ; (q1 ⊗ q2) has same length as (p1;q1) ⊗ (p2;q2). -/
theorem interchange_length
    (p1 : WPath a b) (p2 : WPath c d) (q1 : WPath b e) (q2 : WPath d f) :
    ((p1.hcomp p2).trans (q1.hcomp q2)).length =
    ((p1.trans q1).hcomp (p2.trans q2)).length := by
  rw [wpath_length_trans, hcomp_length, hcomp_length,
      hcomp_length, wpath_length_trans, wpath_length_trans]
  omega

-- ============================================================
-- §7  Naturality of Braiding
-- ============================================================

/-- Braiding step σ_{a,b} : a ⊗ b → b ⊗ a. -/
noncomputable def braidStep (a b : Wire) : WStep (Wire.tensor a b) (Wire.tensor b a) :=
  .braidSwap

/-- Braiding path. -/
noncomputable def braidPath (a b : Wire) : WPath (Wire.tensor a b) (Wire.tensor b a) :=
  .single (braidStep a b)

/-- Double braiding is a 2-step path. -/
noncomputable def doubleBraid (a b : Wire) : WPath (Wire.tensor a b) (Wire.tensor a b) :=
  (braidPath a b).trans (braidPath b a)

/-- Double braiding has length 2. -/
theorem doubleBraid_length (a b : Wire) :
    (doubleBraid a b).length = 2 := by
  simp [doubleBraid, braidPath, WPath.single, WPath.trans,
        WPath.length, WPath.nil]

/-- Naturality square for braiding (length equality). -/
theorem braid_naturality_length (a b c d : Wire)
    (f : WPath a b) (g : WPath c d) :
    ((f.hcomp g).trans (braidPath b d)).length =
    ((braidPath a c).trans (g.hcomp f)).length := by
  rw [wpath_length_trans, wpath_length_trans,
      hcomp_length, hcomp_length]
  simp [braidPath, WPath.single, WPath.length, WPath.nil]
  omega

-- ============================================================
-- §8  Yang-Baxter / Hexagon
-- ============================================================

/-- Left hexagon path (direct braid). -/
noncomputable def hexagonLeft (a b c : Wire) :
    WPath (Wire.tensor a (Wire.tensor b c))
          (Wire.tensor (Wire.tensor b c) a) :=
  .single (.braidSwap (a := a) (b := Wire.tensor b c))

/-- Right hexagon path (five steps). -/
noncomputable def hexagonRight (a b c : Wire) :
    WPath (Wire.tensor a (Wire.tensor b c))
          (Wire.tensor (Wire.tensor b c) a) :=
  .cons (.tensorAssocInv (a := a) (b := b) (c := c))
    (.cons (.tensorMap (.braidSwap (a := a) (b := b)) (.identity c))
      (.cons (.tensorAssoc (a := b) (b := a) (c := c))
        (.cons (.tensorMap (.identity b) (.braidSwap (a := a) (b := c)))
          (.cons (.tensorAssocInv (a := b) (b := c) (c := a)) (.nil _)))))

/-- Hexagon right path has length 5. -/
theorem hexagonRight_length (a b c : Wire) :
    (hexagonRight a b c).length = 5 := by
  simp [hexagonRight, WPath.length, WPath.nil]

/-- Hexagon left path has length 1. -/
theorem hexagonLeft_length (a b c : Wire) :
    (hexagonLeft a b c).length = 1 := by
  simp [hexagonLeft, WPath.single, WPath.length, WPath.nil]

/-- Both sides of the hexagon cross `a` with every strand of `b ⊗ c`. -/
theorem hexagon_crossings (a b c : Wire) :
    (hexagonLeft a b c).crossings = (hexagonRight a b c).crossings := by
  simp [hexagonLeft, hexagonRight, WPath.single, WPath.crossings, WStep.crossings,
    Wire.size, Nat.mul_add]

/-- Yang-Baxter, left side: cross `b` and `c`, then `a` and `c`, then `a` and `b`. -/
noncomputable def yangBaxterLHS (a b c : Wire) :
    WPath (Wire.tensor a (Wire.tensor b c))
          (Wire.tensor c (Wire.tensor b a)) :=
  .cons (.tensorMap (.identity a) (.braidSwap (a := b) (b := c)))
    (.cons (.tensorAssocInv (a := a) (b := c) (c := b))
      (.cons (.tensorMap (.braidSwap (a := a) (b := c)) (.identity b))
        (.cons (.tensorAssoc (a := c) (b := a) (c := b))
          (.cons (.tensorMap (.identity c) (.braidSwap (a := a) (b := b)))
            (.nil _)))))

/-- The left side has three braidings and two associators. -/
theorem yangBaxter_lhs_length (a b c : Wire) :
    (yangBaxterLHS a b c).length = 5 := by
  simp [yangBaxterLHS, WPath.length, WPath.nil]

/-- Yang-Baxter, right side: cross `a` and `b`, then `a` and `c`, then `b` and `c`. -/
noncomputable def yangBaxterRHS (a b c : Wire) :
    WPath (Wire.tensor a (Wire.tensor b c))
          (Wire.tensor c (Wire.tensor b a)) :=
  .cons (.tensorAssocInv (a := a) (b := b) (c := c))
    (.cons (.tensorMap (.braidSwap (a := a) (b := b)) (.identity c))
      (.cons (.tensorAssoc (a := b) (b := a) (c := c))
        (.cons (.tensorMap (.identity b) (.braidSwap (a := a) (b := c)))
          (.cons (.tensorAssocInv (a := b) (b := c) (c := a))
            (.cons (.tensorMap (.braidSwap (a := b) (b := c)) (.identity a))
              (.cons (.tensorAssoc (a := c) (b := b) (c := a)) (.nil _)))))))

/-- Both sides of the Yang-Baxter equation cross every pair of the three wires once. -/
theorem yangBaxter_crossings (a b c : Wire) :
    (yangBaxterLHS a b c).crossings = (yangBaxterRHS a b c).crossings := by
  simp [yangBaxterLHS, yangBaxterRHS, WPath.crossings, WStep.crossings]
  omega

-- ============================================================
-- §9  Snake Identities (Duality / Adjunctions)
-- ============================================================

/-- Unit η_a : I → A ⊗ A*. -/
noncomputable def etaPath (a : Wire) : WPath Wire.unit (Wire.tensor a (Wire.dual a)) :=
  .single (.snakeEta a)

/-- Counit ε_a : A* ⊗ A → I. -/
noncomputable def epsPath (a : Wire) : WPath (Wire.tensor (Wire.dual a) a) Wire.unit :=
  .single (.snakeEps a)

/-- The zigzag on `A`: insert `A ⊗ A*` on the left, reassociate, and cancel `A* ⊗ A`. -/
noncomputable def snakeRight (a : Wire) : WPath a a :=
  .cons (WStep.unitLeftInv (a := a))
    (.cons (.tensorMap (.snakeEta a) (.identity a))
      (.cons (WStep.tensorAssoc (a := a) (b := Wire.dual a) (c := a))
        (.cons (.tensorMap (.identity a) (.snakeEps a))
          (.cons (WStep.unitRight (a := a)) (.nil _)))))

/-- Right snake has length 5. -/
theorem snakeRight_length (a : Wire) :
    (snakeRight a).length = 5 := by
  simp [snakeRight, WPath.length, WPath.nil]

/-- The zigzag on `A*`: insert `A ⊗ A*` on the right, reassociate, and cancel
`A* ⊗ A`. -/
noncomputable def snakeLeft (a : Wire) : WPath (Wire.dual a) (Wire.dual a) :=
  .cons (WStep.unitRightInv (a := Wire.dual a))
    (.cons (.tensorMap (.identity (Wire.dual a)) (.snakeEta a))
      (.cons (WStep.tensorAssocInv (a := Wire.dual a) (b := a) (c := Wire.dual a))
        (.cons (.tensorMap (.snakeEps a) (.identity (Wire.dual a)))
          (.cons (WStep.unitLeft (a := Wire.dual a)) (.nil _)))))

/-- Left snake has length 5. -/
theorem snakeLeft_length (a : Wire) :
    (snakeLeft a).length = 5 := by
  simp [snakeLeft, WPath.length, WPath.nil]

/-- Snake right symm has length 5. -/
theorem snakeRight_symm_length (a : Wire) :
    (snakeRight a).symm.length = 5 := by
  simp [snakeRight, WPath.symm, WPath.single, WPath.trans,
        WPath.length, WPath.nil, WStep.symm, wpath_length_trans]

/-- Snake left symm has length 5. -/
theorem snakeLeft_symm_length (a : Wire) :
    (snakeLeft a).symm.length = 5 := by
  simp [snakeLeft, WPath.symm, WPath.single, WPath.trans,
        WPath.length, WPath.nil, WStep.symm, wpath_length_trans]

-- ============================================================
-- §10  Pivotal Structure — Traces
-- ============================================================

/-- Left trace: create `a ⊗ a*`, apply `f` to the first wire, braid, and close off. -/
noncomputable def leftTrace (a : Wire) (f : WPath a a) : WPath Wire.unit Wire.unit :=
  (WPath.single (.snakeEta a)).trans
    ((f.hcomp (.nil (Wire.dual a))).trans
      ((braidPath a (Wire.dual a)).trans (.single (.snakeEps a))))

/-- Left trace of identity. -/
noncomputable def leftTraceId (a : Wire) : WPath Wire.unit Wire.unit :=
  leftTrace a (WPath.nil a)

/-- Trace of identity has length 3. -/
theorem leftTraceId_length (a : Wire) :
    (leftTraceId a).length = 3 := by
  simp only [leftTraceId, leftTrace, wpath_length_trans, hcomp_length, WPath.length,
    wpath_single_length, braidPath]

/-- Right trace: create `a ⊗ a*`, braid, apply `f` to the second wire, and close off. -/
noncomputable def rightTrace (a : Wire) (f : WPath a a) : WPath Wire.unit Wire.unit :=
  (WPath.single (.snakeEta a)).trans
    ((braidPath a (Wire.dual a)).trans
      (((WPath.nil (Wire.dual a)).hcomp f).trans (.single (.snakeEps a))))

/-- Spherical condition: leftTrace and rightTrace same length. -/
theorem spherical_length (a : Wire) (f : WPath a a) :
    (leftTrace a f).length = (rightTrace a f).length := by
  simp only [leftTrace, rightTrace, wpath_length_trans, hcomp_length, WPath.length,
    wpath_single_length, braidPath]
  omega

-- ============================================================
-- §11  Coherence for Monoidal Categories
-- ============================================================

/-- Pentagon path: two-step associator. -/
noncomputable def pentagonPath (a b c d : Wire) :
    WPath (Wire.tensor (Wire.tensor (Wire.tensor a b) c) d)
          (Wire.tensor a (Wire.tensor b (Wire.tensor c d))) :=
  .cons (.tensorAssoc (a := Wire.tensor a b) (b := c) (c := d))
    (.cons (.tensorAssoc (a := a) (b := b) (c := Wire.tensor c d))
      (.nil _))

/-- Pentagon path length is 2. -/
theorem pentagonPath_length (a b c d : Wire) :
    (pentagonPath a b c d).length = 2 := by
  simp [pentagonPath, WPath.length, WPath.nil]

/-- Alternate pentagon route: 3-step. -/
noncomputable def pentagonAlt (a b c d : Wire) :
    WPath (Wire.tensor (Wire.tensor (Wire.tensor a b) c) d)
          (Wire.tensor a (Wire.tensor b (Wire.tensor c d))) :=
  .cons (.tensorMap (.tensorAssoc (a := a) (b := b) (c := c)) (.identity d))
    (.cons (.tensorAssoc (a := a) (b := Wire.tensor b c) (c := d))
      (.cons (.tensorMap (.identity a) (.tensorAssoc (a := b) (b := c) (c := d)))
        (.nil _)))

/-- Alternate pentagon has length 3. -/
theorem pentagonAlt_length (a b c d : Wire) :
    (pentagonAlt a b c d).length = 3 := by
  simp [pentagonAlt, WPath.length, WPath.nil]

/-- Coherence: pentagon lengths differ by 1. -/
theorem coherence_pentagon_lengths (a b c d : Wire) :
    (pentagonPath a b c d).length + 1 = (pentagonAlt a b c d).length := by
  simp [pentagonPath_length, pentagonAlt_length]

/-- The two sides of the pentagon are different lists of moves, so `Cell2` doesn't
contain the pentagon law. -/
theorem pentagon_no_cell (a b c d : Wire) :
    ¬ Cell2 (pentagonPath a b c d) (pentagonAlt a b c d) := by
  intro h
  have := congrArg WPath.length h.witness
  simp [pentagonPath_length, pentagonAlt_length] at this

/-- Triangle path: single-step. -/
noncomputable def trianglePath (a b : Wire) :
    WPath (Wire.tensor (Wire.tensor a Wire.unit) b)
          (Wire.tensor a b) :=
  .cons (.tensorMap (.unitRight (a := a)) (.identity b)) (.nil _)

/-- Triangle alt route (2-step). -/
noncomputable def triangleAlt (a b : Wire) :
    WPath (Wire.tensor (Wire.tensor a Wire.unit) b)
          (Wire.tensor a b) :=
  .cons (.tensorAssoc (a := a) (b := Wire.unit) (c := b))
    (.cons (.tensorMap (.identity a) (.unitLeft (a := b))) (.nil _))

/-- Triangle + 1 = alt length. -/
theorem triangle_coherence (a b : Wire) :
    (trianglePath a b).length + 1 = (triangleAlt a b).length := by
  simp [trianglePath, triangleAlt, WPath.length, WPath.nil]

-- ============================================================
-- §12  Frobenius Algebra
-- ============================================================

/-- A Frobenius object: a wire with multiplication, comultiplication, unit and counit,
all made of structural moves.  The laws are not part of the data. -/
structure FrobObj where
  carrier : Wire
  mul : WPath (Wire.tensor carrier carrier) carrier
  comul : WPath carrier (Wire.tensor carrier carrier)
  unit : WPath Wire.unit carrier
  counit : WPath carrier Wire.unit

/-- Frobenius multiplication μ : A ⊗ A → A. -/
noncomputable def frobMul (F : FrobObj) : WPath (Wire.tensor F.carrier F.carrier) F.carrier :=
  F.mul

/-- Frobenius comultiplication δ : A → A ⊗ A. -/
noncomputable def frobComul (F : FrobObj) : WPath F.carrier (Wire.tensor F.carrier F.carrier) :=
  F.comul

/-- Frobenius unit η : I → A. -/
noncomputable def frobUnit (F : FrobObj) : WPath Wire.unit F.carrier := F.unit

/-- Frobenius counit ε : A → I. -/
noncomputable def frobCounit (F : FrobObj) : WPath F.carrier Wire.unit := F.counit

/-- The carrier has degree zero, because the unit connects it to `I`. -/
theorem FrobObj.deg_carrier (F : FrobObj) : F.carrier.deg = 0 :=
  F.unit.deg_eq.symm

/-- No primitive wire carries a Frobenius structure made of structural moves. -/
theorem FrobObj.carrier_ne_base (F : FrobObj) (n : Nat) : F.carrier ≠ Wire.base n := by
  intro h
  have h' := F.deg_carrier
  rw [h, Wire.deg] at h'
  omega

/-- The Frobenius object on `a ⊗ a*`: cancel or create the two inner wires. -/
noncomputable def endFrob (a : Wire) : FrobObj where
  carrier := Wire.tensor a (Wire.dual a)
  mul :=
    .cons (.tensorAssoc (a := a) (b := Wire.dual a) (c := Wire.tensor a (Wire.dual a)))
      (.cons (.tensorMap (.identity a)
          (.tensorAssocInv (a := Wire.dual a) (b := a) (c := Wire.dual a)))
        (.cons (.tensorMap (.identity a)
            (.tensorMap (.snakeEps a) (.identity (Wire.dual a))))
          (.cons (.tensorMap (.identity a) (.unitLeft (a := Wire.dual a))) (.nil _))))
  comul :=
    .cons (.tensorMap (.identity a) (.unitLeftInv (a := Wire.dual a)))
      (.cons (.tensorMap (.identity a)
          (.tensorMap (.snakeEpsInv a) (.identity (Wire.dual a))))
        (.cons (.tensorMap (.identity a)
            (.tensorAssoc (a := Wire.dual a) (b := a) (c := Wire.dual a)))
          (.cons (.tensorAssocInv (a := a) (b := Wire.dual a)
              (c := Wire.tensor a (Wire.dual a))) (.nil _))))
  unit := .single (.snakeEta a)
  counit := .single (.snakeEtaInv a)

/-- Frobenius condition, left side: (μ ⊗ id) ∘ (id ⊗ δ). -/
noncomputable def frobCondLHS (F : FrobObj) :
    WPath (Wire.tensor F.carrier F.carrier)
          (Wire.tensor F.carrier F.carrier) :=
  ((WPath.nil F.carrier).hcomp F.comul).trans
    (.cons .tensorAssocInv (F.mul.hcomp (.nil F.carrier)))

/-- Frobenius condition, right side: (id ⊗ μ) ∘ (δ ⊗ id). -/
noncomputable def frobCondRHS (F : FrobObj) :
    WPath (Wire.tensor F.carrier F.carrier)
          (Wire.tensor F.carrier F.carrier) :=
  (F.comul.hcomp (.nil F.carrier)).trans
    (.cons .tensorAssoc ((WPath.nil F.carrier).hcomp F.mul))

/-- Both sides of the Frobenius condition have the same length. -/
theorem frob_cond_lengths (F : FrobObj) :
    (frobCondLHS F).length = (frobCondRHS F).length := by
  simp only [frobCondLHS, frobCondRHS, wpath_length_trans, hcomp_length, WPath.length]
  omega

/-- Multiply three factors from the left. -/
noncomputable def frobAssoc (F : FrobObj) :
    WPath (Wire.tensor (Wire.tensor F.carrier F.carrier) F.carrier)
          F.carrier :=
  (F.mul.hcomp (.nil F.carrier)).trans F.mul

/-- Comultiply twice, on the right. -/
noncomputable def frobCoassoc (F : FrobObj) :
    WPath F.carrier
          (Wire.tensor F.carrier (Wire.tensor F.carrier F.carrier)) :=
  F.comul.trans ((WPath.nil F.carrier).hcomp F.comul)

-- ============================================================
-- §13  congrArg as Whiskering — Deep Chains
-- ============================================================

/-- Whiskering preserves length (left). -/
theorem whiskerL_preserves {p q : WPath b c} (r : WPath a b) (σ : Cell2 p q) :
    (r.trans p).length = (r.trans q).length := by
  rw [(whiskerL r σ).witness]

/-- Whiskering preserves length (right). -/
theorem whiskerR_preserves {p q : WPath a b} (σ : Cell2 p q) (r : WPath b c) :
    (p.trans r).length = (q.trans r).length := by
  rw [(whiskerR σ r).witness]

/-- CongrArg on trans: functoriality. -/
theorem congrArg_trans (p₁ p₂ : WPath a b) (q₁ q₂ : WPath b c)
    (σ : Cell2 p₁ p₂) (τ : Cell2 q₁ q₂) :
    Cell2 (p₁.trans q₁) (p₂.trans q₂) :=
  (whiskerR σ q₁).vcomp (whiskerL p₂ τ)

/-- Horizontal whiskering via congrArg on hcomp. -/
theorem hwhiskerL_eq {p q : WPath c d} (r : WPath a b) (h : Cell2 p q) :
    Cell2 (r.hcomp p) (r.hcomp q) :=
  ⟨congrArg (WPath.hcomp r) h.witness⟩

/-- Double whiskering: both sides. -/
theorem double_whisker {p q : WPath b c} (l : WPath a b) (r : WPath c d) (σ : Cell2 p q) :
    Cell2 (l.trans (p.trans r)) (l.trans (q.trans r)) :=
  whiskerL l (whiskerR σ r)

-- ============================================================
-- §14  The Diagrams in the Reidemeister Moves
-- ============================================================

/-- One side of the second Reidemeister move: two wires braid twice.  The move cancels a
crossing against its inverse.  Here there is one kind of crossing, `braidSwap`, and it is
its own inverse (`WStep.symm`).  The move says that this diagram equals the one without
crossings.  That equation isn't stated here, and it fails for lists of moves
(`reidemeisterII_no_cell`). -/
noncomputable def reidemeisterII (a b : Wire) :
    WPath (Wire.tensor a b) (Wire.tensor a b) :=
  .cons (.braidSwap (a := a) (b := b))
    (.cons (.braidSwap (a := b) (b := a)) (.nil _))

/-- The diagram has two moves. -/
theorem reidemeisterII_length (a b : Wire) :
    (reidemeisterII a b).length = 2 := by
  simp [reidemeisterII, WPath.length, WPath.nil]

/-- One side of the third Reidemeister move, which is the left side of the Yang-Baxter
equation.  The move says that it equals `yangBaxterRHS`.  That equation isn't stated here,
and it fails for lists of moves (`reidemeisterIII_no_cell`). -/
noncomputable def reidemeisterIII (a b c : Wire) :
    WPath (Wire.tensor a (Wire.tensor b c))
          (Wire.tensor c (Wire.tensor b a)) :=
  yangBaxterLHS a b c

/-- The diagram has five moves. -/
theorem reidemeisterIII_length (a b c : Wire) :
    (reidemeisterIII a b c).length = 5 := by
  exact yangBaxter_lhs_length a b c

/-- The two sides of the second Reidemeister move are different lists of moves. -/
theorem reidemeisterII_no_cell (a b : Wire) :
    ¬ Cell2 (reidemeisterII a b) (WPath.nil (Wire.tensor a b)) := by
  intro h
  have := congrArg WPath.length h.witness
  simp [reidemeisterII_length, WPath.length] at this

/-- The two sides of the third Reidemeister move are different lists of moves. -/
theorem reidemeisterIII_no_cell (a b c : Wire) :
    ¬ Cell2 (reidemeisterIII a b c) (yangBaxterRHS a b c) := by
  intro h
  have := congrArg WPath.length h.witness
  simp [reidemeisterIII_length, yangBaxterRHS, WPath.length] at this

/-- The inverse of the diagram has length 2 too. -/
theorem reidemeisterII_symm_length (a b : Wire) :
    (reidemeisterII a b).symm.length = 2 := by
  simp [reidemeisterII, WPath.symm, WPath.single, WPath.trans,
        WPath.length, WPath.nil, WStep.symm]

-- ============================================================
-- §15  Graphical Calculus for Adjunctions
-- ============================================================

/-- An adjunction: a pair (η, ε) of paths.  The triangle identities are not part of the
data. -/
structure Adjunction where
  L : Wire
  R : Wire
  eta : WPath Wire.unit (Wire.tensor L R)
  eps : WPath (Wire.tensor R L) Wire.unit

/-- The right dual has the opposite degree. -/
theorem Adjunction.deg_right (adj : Adjunction) : adj.R.deg = -adj.L.deg := by
  have h := adj.eta.deg_eq
  simp only [Wire.deg] at h
  omega

/-- The adjunction between a wire and its dual. -/
noncomputable def dualAdjunction (a : Wire) : Adjunction where
  L := a
  R := Wire.dual a
  eta := etaPath a
  eps := epsPath a

/-- Left triangle identity path. -/
noncomputable def adjTriangleL (adj : Adjunction) : WPath adj.L adj.L :=
  .cons .unitLeftInv
    ((adj.eta.hcomp (.nil adj.L)).trans
      (.cons .tensorAssoc
        (((WPath.nil adj.L).hcomp adj.eps).trans (.single .unitRight))))

/-- Right triangle identity path. -/
noncomputable def adjTriangleR (adj : Adjunction) : WPath adj.R adj.R :=
  .cons .unitRightInv
    (((WPath.nil adj.R).hcomp adj.eta).trans
      (.cons .tensorAssocInv
        ((adj.eps.hcomp (.nil adj.R)).trans (.single .unitLeft))))

/-- Both triangles have three moves besides η and ε. -/
theorem adj_triangles_length (adj : Adjunction) :
    (adjTriangleL adj).length = adj.eta.length + adj.eps.length + 3 ∧
      (adjTriangleR adj).length = adj.eta.length + adj.eps.length + 3 := by
  constructor <;>
    simp only [adjTriangleL, adjTriangleR, WPath.length, wpath_length_trans, hcomp_length,
      wpath_single_length] <;> omega

/-- Mate correspondence: turn `f : L → L'` into a path `R' → R`. -/
noncomputable def mate (adjL adjR : Adjunction) (f : WPath adjL.L adjR.L) :
    WPath adjR.R adjL.R :=
  .cons .unitRightInv
    (((WPath.nil adjR.R).hcomp adjL.eta).trans
      (((WPath.nil adjR.R).hcomp (f.hcomp (.nil adjL.R))).trans
        (.cons .tensorAssocInv
          ((adjR.eps.hcomp (.nil adjL.R)).trans (.single .unitLeft)))))

/-- The length of a mate. -/
theorem mate_length (adjL adjR : Adjunction) (f : WPath adjL.L adjR.L) :
    (mate adjL adjR f).length = adjL.eta.length + f.length + adjR.eps.length + 3 := by
  simp only [mate, WPath.length, wpath_length_trans, hcomp_length, wpath_single_length]
  omega

-- ============================================================
-- §16  Advanced Coherence: 2-Cell Algebra
-- ============================================================

/-- Interchange as 2-cell via congrArg. -/
noncomputable def interchange2Cell
    {p₁ q₁ : WPath a b} {p₂ q₂ : WPath c d}
    (σ : Cell2 p₁ q₁) (τ : Cell2 p₂ q₂) :
    Cell2 (p₁.hcomp p₂) (q₁.hcomp q₂) :=
  ⟨ by rw [σ.witness, τ.witness] ⟩

/-- Vcomp is associative. -/
theorem vcomp_assoc {p q r s : WPath a b}
    (σ : Cell2 p q) (τ : Cell2 q r) (υ : Cell2 r s) :
    (σ.vcomp τ).vcomp υ = σ.vcomp (τ.vcomp υ) := by
  cases σ; cases τ; cases υ; rfl

/-- Vcomp with id right. -/
theorem vcomp_id_right {p q : WPath a b} (σ : Cell2 p q) :
    σ.vcomp (Cell2.id q) = σ := by
  cases σ; rfl

/-- Vcomp with id left. -/
theorem vcomp_id_left {p q : WPath a b} (σ : Cell2 p q) :
    (Cell2.id p).vcomp σ = σ := by
  cases σ; rfl

/-- Vinv ∘ vcomp = id. -/
theorem vinv_vcomp {p q : WPath a b} (σ : Cell2 p q) :
    σ.vinv.vcomp σ = Cell2.id q := by
  cases σ; rfl

/-- Vcomp ∘ vinv = id. -/
theorem vcomp_vinv {p q : WPath a b} (σ : Cell2 p q) :
    σ.vcomp σ.vinv = Cell2.id p := by
  cases σ; rfl

/-- WhiskerL distributes over vcomp. -/
theorem whiskerL_vcomp (r : WPath a b)
    {p q s : WPath b c} (σ : Cell2 p q) (τ : Cell2 q s) :
    whiskerL r (σ.vcomp τ) = (whiskerL r σ).vcomp (whiskerL r τ) := by
  cases σ; cases τ; rfl

/-- WhiskerR distributes over vcomp. -/
theorem whiskerR_vcomp
    {p q s : WPath a b} (σ : Cell2 p q) (τ : Cell2 q s) (r : WPath b c) :
    whiskerR (σ.vcomp τ) r = (whiskerR σ r).vcomp (whiskerR τ r) := by
  cases σ; cases τ; rfl

-- ============================================================
-- §17  Extended Path Properties
-- ============================================================

/-- Length of symm = length of original. -/
theorem symm_length (p : WPath a b) : p.symm.length = p.length := by
  induction p with
  | nil _ => simp [WPath.symm, WPath.length]
  | cons s _ ih =>
    simp [WPath.symm, wpath_length_trans, ih, WPath.single, WPath.length, WPath.nil]
    omega

/-- Cell2 preserves length. -/
theorem cell2_length {p q : WPath a b} (σ : Cell2 p q) :
    p.length = q.length := by
  rw [σ.witness]

/-- Hcomp with nil left is length-preserving. -/
theorem hcomp_nil_left_length (a : Wire) (q : WPath c d) :
    (WPath.hcomp (.nil a) q).length = q.length := by
  induction q with
  | nil _ => simp [WPath.hcomp, WPath.length]
  | cons s _ ih => simp [WPath.hcomp, WPath.length, ih]

/-- Hcomp with nil right is length-preserving. -/
theorem hcomp_nil_right_length (p : WPath a b) (c : Wire) :
    (WPath.hcomp p (WPath.nil c)).length = p.length := by
  induction p with
  | nil _ => simp [WPath.hcomp, WPath.length]
  | cons s _ ih => simp [WPath.hcomp, WPath.length, ih]

/-- Trans nil left is identity. -/
theorem wpath_trans_nil_left (q : WPath a b) :
    (WPath.nil a).trans q = q := by
  simp [WPath.trans]

/-- Cell2 is reflexive. -/
theorem cell2_refl (p : WPath a b) : Cell2 p p :=
  ⟨rfl⟩

/-- Cell2 is symmetric. -/
theorem cell2_symm {p q : WPath a b} (σ : Cell2 p q) : Cell2 q p :=
  σ.vinv

/-- Cell2 is transitive. -/
theorem cell2_trans {p q r : WPath a b} (σ : Cell2 p q) (τ : Cell2 q r) : Cell2 p r :=
  σ.vcomp τ

/-- Single step trans single step has length 2. -/
theorem single_trans_single_length (s : WStep a b) (t : WStep b c) :
    ((WPath.single s).trans (WPath.single t)).length = 2 := by
  simp [WPath.single, WPath.trans, WPath.length, WPath.nil]

/-- FrobAssoc uses μ twice. -/
theorem frobAssoc_length (F : FrobObj) :
    (frobAssoc F).length = 2 * F.mul.length := by
  simp only [frobAssoc, wpath_length_trans, hcomp_length, WPath.length]
  omega

/-- FrobCoassoc uses δ twice. -/
theorem frobCoassoc_length (F : FrobObj) :
    (frobCoassoc F).length = 2 * F.comul.length := by
  simp only [frobCoassoc, wpath_length_trans, hcomp_length, WPath.length]
  omega

/-- The length of the inverse of adjTriangleL. -/
theorem adjTriangleL_symm_length (adj : Adjunction) :
    (adjTriangleL adj).symm.length = adj.eta.length + adj.eps.length + 3 := by
  rw [symm_length, (adj_triangles_length adj).1]

/-- The length of the inverse of a mate. -/
theorem mate_symm_length (adjL adjR : Adjunction) (f : WPath adjL.L adjR.L) :
    (mate adjL adjR f).symm.length =
      adjL.eta.length + f.length + adjR.eps.length + 3 := by
  rw [symm_length, mate_length]

end StringDiagramDeep
