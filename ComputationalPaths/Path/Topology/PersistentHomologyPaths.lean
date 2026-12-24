/-
# Barcodes via Computational Paths

Barcodes as lists of intervals `[birth, death)` in the natural numbers, where an
interval may have no end.  The dimension at a time is the number of intervals that
contain it.

## Main results

- `moduleDim_concat`: the dimensions of two barcodes add up under concatenation
- `PersistenceInterval.lifetime_infinite`, `intervalDist_infinite`: an interval without
  end has no finite lifetime, and is at no finite distance from one with an end
- `PersistenceInterval.aliveAt_of_dist`: if two intervals are at distance `e` and one of
  them contains `t` and `t + 2 e`, the other one contains `t + e`

Persistence modules, filtered complexes, the decomposition into intervals and the
stability theorem are not formalized.  The other results are elementary facts about
intervals, concatenation, the length of a list, function application and alternating
sums of three numbers.
-/

import ComputationalPaths.Path.Basic.Core

/-!
# Barcodes as lists of intervals

`PersistenceInterval` is an interval in `Nat`, possibly without end, and
`moduleDim` counts the intervals of a list that contain a time.

`moduleDim_concat` gives additivity, and `PersistenceInterval.aliveAt_of_dist`
relates membership for two intervals at a given `intervalDist`.  The rest is
elementary facts on lists, functions and three-term alternating sums, restated
as computational paths.  `bettiNumber` is another name for `moduleDim`; no
homology, persistence module or stability theorem is defined or proved.
-/

namespace ComputationalPaths

open Path

universe u

-- ============================================================================
-- § Filtration structures
-- ============================================================================

/-- A persistence interval `[birth, death)`.  The death is `none` for an interval without end.
If it is not after the birth, the interval is empty. -/
structure PersistenceInterval where
  birth : Nat
  death : Option Nat
  deriving Repr, DecidableEq

/-- Lifetime of a persistence interval, `none` if it is infinite. -/
def PersistenceInterval.lifetime (iv : PersistenceInterval) : Option Nat :=
  iv.death.map (fun d => d - iv.birth)

/-- An interval without end has an infinite lifetime. -/
theorem PersistenceInterval.lifetime_infinite (b : Nat) :
    (PersistenceInterval.mk b none).lifetime = none := rfl

/-- The lifetime of a finite interval. -/
theorem PersistenceInterval.lifetime_finite (b d : Nat) :
    (PersistenceInterval.mk b (some d)).lifetime = some (d - b) := rfl

/-- Whether an interval is alive at time t. -/
def PersistenceInterval.aliveAt (iv : PersistenceInterval) (t : Nat) : Bool :=
  decide (iv.birth ≤ t) && match iv.death with
    | none => true
    | some d => decide (t < d)

/-- An interval is alive from its birth until before its death. -/
theorem PersistenceInterval.aliveAt_iff (iv : PersistenceInterval) (t : Nat) :
    iv.aliveAt t = true ↔ iv.birth ≤ t ∧ ∀ d, iv.death = some d → t < d := by
  obtain ⟨b, _ | d⟩ := iv <;> simp [PersistenceInterval.aliveAt]

/-- The number of intervals of a barcode that are alive at time t.  This is the dimension at t of
the persistence module with this barcode. -/
noncomputable def moduleDim (intervals : List PersistenceInterval) (t : Nat) : Nat :=
  intervals.filter (fun iv => iv.aliveAt t) |>.length

-- ============================================================================
-- § Barcode algebra
-- ============================================================================

/-- Concatenation of barcodes. -/
noncomputable def barcodeConcat (b1 b2 : List PersistenceInterval) : List PersistenceInterval := b1 ++ b2

/-- Empty barcode. -/
noncomputable def barcodeEmpty : List PersistenceInterval := []

-- ============================================================================
-- § Core equalities proven once, used everywhere
-- ============================================================================

theorem barcode_concat_empty_right (b : List PersistenceInterval) :
    barcodeConcat b barcodeEmpty = b := by
  simp [barcodeConcat, barcodeEmpty]

theorem barcode_concat_empty_left (b : List PersistenceInterval) :
    barcodeConcat barcodeEmpty b = b := by
  simp [barcodeConcat, barcodeEmpty]

theorem barcode_concat_assoc (b1 b2 b3 : List PersistenceInterval) :
    barcodeConcat (barcodeConcat b1 b2) b3 = barcodeConcat b1 (barcodeConcat b2 b3) := by
  simp [barcodeConcat, List.append_assoc]

/-- The dimension of a concatenation is the sum of the dimensions. -/
theorem moduleDim_concat (b1 b2 : List PersistenceInterval) (t : Nat) :
    moduleDim (barcodeConcat b1 b2) t = moduleDim b1 t + moduleDim b2 t := by
  simp [moduleDim, barcodeConcat, List.filter_append]

theorem moduleDim_empty (t : Nat) : moduleDim [] t = 0 := by
  simp [moduleDim, List.filter]

-- ============================================================================
-- § Step-based path constructors for barcode algebra
-- ============================================================================

/-- Right-unit path: barcodeConcat b [] = b, via a single computational step. -/
noncomputable def barcode_unitR_step (b : List PersistenceInterval) :
    Path (barcodeConcat b barcodeEmpty) b :=
  Path.stepChain (barcode_concat_empty_right b)

/-- Left-unit path: barcodeConcat [] b = b. -/
noncomputable def barcode_unitL_step (b : List PersistenceInterval) :
    Path (barcodeConcat barcodeEmpty b) b :=
  Path.stepChain (barcode_concat_empty_left b)

/-- Associativity path for barcode concat. -/
noncomputable def barcode_assoc_step (b1 b2 b3 : List PersistenceInterval) :
    Path (barcodeConcat (barcodeConcat b1 b2) b3)
         (barcodeConcat b1 (barcodeConcat b2 b3)) :=
  Path.stepChain (barcode_concat_assoc b1 b2 b3)

-- ============================================================================
-- § Multi-step barcode paths (derived via trans/symm/congrArg)
-- ============================================================================

/-- Reverse of right-unit: b = barcodeConcat b []. -/
noncomputable def barcode_unitR_symm (b : List PersistenceInterval) :
    Path b (barcodeConcat b barcodeEmpty) :=
  Path.symm (barcode_unitR_step b)

/-- Reverse of left-unit: b = barcodeConcat [] b. -/
noncomputable def barcode_unitL_symm (b : List PersistenceInterval) :
    Path b (barcodeConcat barcodeEmpty b) :=
  Path.symm (barcode_unitL_step b)

/-- Round-trip: concat b [] → b → concat b []. -/
noncomputable def barcode_unitR_roundtrip (b : List PersistenceInterval) :
    Path (barcodeConcat b barcodeEmpty) (barcodeConcat b barcodeEmpty) :=
  Path.trans (barcode_unitR_step b) (barcode_unitR_symm b)

/-- 2-step: concat(concat(b1, b2), []) = concat(b1, b2) → b1 ++ b2 (id). -/
noncomputable def barcode_assoc_unit (b1 b2 : List PersistenceInterval) :
    Path (barcodeConcat (barcodeConcat b1 b2) barcodeEmpty)
         (barcodeConcat b1 b2) :=
  barcode_unitR_step (barcodeConcat b1 b2)

/-- 2-step: concat(concat(b1,[]),b2) = concat(b1,b2) via assoc + left unit. -/
noncomputable def barcode_nested_empty (b1 b2 : List PersistenceInterval) :
    Path (barcodeConcat (barcodeConcat b1 barcodeEmpty) b2)
         (barcodeConcat b1 b2) :=
  Path.trans (barcode_assoc_step b1 barcodeEmpty b2)
    (Path.congrArg (barcodeConcat b1) (barcode_unitL_step b2))

/-- 3-step: concat(concat(concat(b1,b2),b3),b4) reassociation. -/
noncomputable def barcode_assoc_four (b1 b2 b3 b4 : List PersistenceInterval) :
    Path (barcodeConcat (barcodeConcat (barcodeConcat b1 b2) b3) b4)
         (barcodeConcat b1 (barcodeConcat b2 (barcodeConcat b3 b4))) :=
  Path.trans (barcode_assoc_step (barcodeConcat b1 b2) b3 b4)
    (barcode_assoc_step b1 b2 (barcodeConcat b3 b4))

/-- Reverse associativity path. -/
noncomputable def barcode_assoc_symm (b1 b2 b3 : List PersistenceInterval) :
    Path (barcodeConcat b1 (barcodeConcat b2 b3))
         (barcodeConcat (barcodeConcat b1 b2) b3) :=
  Path.symm (barcode_assoc_step b1 b2 b3)

/-- congrArg: if we map barcodeConcat b1 over the right-unit step. -/
noncomputable def barcode_congrArg_unitR (b1 b2 : List PersistenceInterval) :
    Path (barcodeConcat b1 (barcodeConcat b2 barcodeEmpty))
         (barcodeConcat b1 b2) :=
  Path.congrArg (barcodeConcat b1) (barcode_unitR_step b2)

/-- Double congrArg: mapping barcodeConcat b1 over nested unitR. -/
noncomputable def barcode_double_congrArg (b1 b2 b3 : List PersistenceInterval) :
    Path (barcodeConcat b1 (barcodeConcat b2 (barcodeConcat b3 barcodeEmpty)))
         (barcodeConcat b1 (barcodeConcat b2 b3)) :=
  Path.congrArg (barcodeConcat b1)
    (Path.congrArg (barcodeConcat b2) (barcode_unitR_step b3))

-- ============================================================================
-- § Betti numbers and module dimension
-- ============================================================================

/-- The number of intervals alive at t, under the name of the Betti number that it is if the
barcode is that of the homology of a filtration.  No homology is defined here. -/
noncomputable def bettiNumber (ivs : List PersistenceInterval) (t : Nat) : Nat :=
  moduleDim ivs t

/-- Step: bettiNumber [] t = 0. -/
noncomputable def betti_empty_step (t : Nat) : Path (bettiNumber [] t) 0 :=
  Path.stepChain (moduleDim_empty t)

/-- symm: 0 = bettiNumber [] t. -/
noncomputable def betti_empty_symm (t : Nat) : Path 0 (bettiNumber [] t) :=
  Path.symm (betti_empty_step t)

/-- Round-trip: betti([] ,t) → 0 → betti([], t). -/
noncomputable def betti_empty_roundtrip (t : Nat) :
    Path (bettiNumber [] t) (bettiNumber [] t) :=
  Path.trans (betti_empty_step t) (betti_empty_symm t)

/-- The Betti number of a concatenation is the sum of the Betti numbers. -/
noncomputable def betti_concat_step (b1 b2 : List PersistenceInterval) (t : Nat) :
    Path (bettiNumber (barcodeConcat b1 b2) t) (bettiNumber b1 t + bettiNumber b2 t) :=
  Path.stepChain (moduleDim_concat b1 b2 t)

/-- bettiNumber(concat([],b),t) = bettiNumber(b,t) via congrArg.  The sum formula for any two
barcodes is `betti_concat_step`. -/
noncomputable def betti_empty_concat (b : List PersistenceInterval) (t : Nat) :
    Path (bettiNumber (barcodeConcat barcodeEmpty b) t)
         (bettiNumber b t) :=
  Path.congrArg (fun bc => bettiNumber bc t) (barcode_unitL_step b)

/-- bettiNumber(concat(b,[]),t) = bettiNumber(b,t) via congrArg. -/
noncomputable def betti_concat_empty (b : List PersistenceInterval) (t : Nat) :
    Path (bettiNumber (barcodeConcat b barcodeEmpty) t)
         (bettiNumber b t) :=
  Path.congrArg (fun bc => bettiNumber bc t) (barcode_unitR_step b)

/-- 2-step: betti(concat(concat(b1,b2),[]),t) = betti(concat(b1,b2),t). -/
noncomputable def betti_nested_empty (b1 b2 : List PersistenceInterval) (t : Nat) :
    Path (bettiNumber (barcodeConcat (barcodeConcat b1 b2) barcodeEmpty) t)
         (bettiNumber (barcodeConcat b1 b2) t) :=
  Path.congrArg (fun bc => bettiNumber bc t)
    (barcode_unitR_step (barcodeConcat b1 b2))

-- ============================================================================
-- § Filtration maps and functoriality
-- ============================================================================

/-- A function between filtration indices, applied to an index.  It need not be monotone. -/
noncomputable def filtrationMap (f : Nat → Nat) (n : Nat) : Nat := f n

theorem filtrationMap_id_eq (n : Nat) : filtrationMap id n = n := rfl
theorem filtrationMap_comp_eq (f g : Nat → Nat) (n : Nat) :
    filtrationMap f (filtrationMap g n) = filtrationMap (f ∘ g) n := rfl

/-- Path for id filtration map. -/
noncomputable def filtrationMap_id_path (n : Nat) : Path (filtrationMap id n) n :=
  Path.refl n

/-- Path for composition. -/
noncomputable def filtrationMap_comp_path (f g : Nat → Nat) (n : Nat) :
    Path (filtrationMap f (filtrationMap g n)) (filtrationMap (f ∘ g) n) :=
  Path.refl _

/-- congrArg: mapping a function h over filtrationMap_id. -/
noncomputable def filtrationMap_congrArg (h : Nat → Nat) (n : Nat) :
    Path (h (filtrationMap id n)) (h n) :=
  Path.congrArg h (filtrationMap_id_path n)

/-- 2-step functoriality: map id after map g = map g. -/
noncomputable def filtrationMap_functor_2step (g : Nat → Nat) (n : Nat) :
    Path (filtrationMap id (filtrationMap g n)) (filtrationMap g n) :=
  filtrationMap_id_path (filtrationMap g n)

-- ============================================================================
-- § Euler characteristic
-- ============================================================================

/-- The alternating sum of three numbers, which is the Euler characteristic if they are the only
Betti numbers. -/
noncomputable def eulerChar (b0 b1 b2 : Nat) : Int := (b0 : Int) - (b1 : Int) + (b2 : Int)

theorem euler_trivial_eq : eulerChar 1 0 0 = 1 := by simp [eulerChar]

theorem euler_add_eq (a0 a1 a2 b0 b1 b2 : Nat) :
    eulerChar (a0 + b0) (a1 + b1) (a2 + b2) =
    eulerChar a0 a1 a2 + eulerChar b0 b1 b2 := by
  simp [eulerChar]; omega

/-- Step: euler(1,0,0) = 1. -/
noncomputable def euler_trivial_step : Path (eulerChar 1 0 0) 1 :=
  Path.stepChain euler_trivial_eq

/-- Step: euler additivity. -/
noncomputable def euler_add_step (a0 a1 a2 b0 b1 b2 : Nat) :
    Path (eulerChar (a0 + b0) (a1 + b1) (a2 + b2))
         (eulerChar a0 a1 a2 + eulerChar b0 b1 b2) :=
  Path.stepChain (euler_add_eq a0 a1 a2 b0 b1 b2)

/-- symm: 1 = euler(1,0,0). -/
noncomputable def euler_trivial_symm : Path (1 : Int) (eulerChar 1 0 0) :=
  Path.symm euler_trivial_step

/-- congrArg: mapping an integer function over euler_trivial. -/
noncomputable def euler_trivial_congrArg (f : Int → Int) :
    Path (f (eulerChar 1 0 0)) (f 1) :=
  Path.congrArg f euler_trivial_step

/-- 2-step: euler(1+1, 0+0, 0+0) = euler(1,0,0) + euler(1,0,0) → 1 + 1. -/
noncomputable def euler_double_trivial :
    Path (eulerChar (1+1) (0+0) (0+0)) ((1 : Int) + 1) :=
  Path.trans (euler_add_step 1 0 0 1 0 0)
    (Path.congrArg (· + eulerChar 1 0 0) euler_trivial_step)

-- ============================================================================
-- § Persistence diagram operations
-- ============================================================================

/-- Number of points in the persistence diagram. -/
noncomputable def diagramSize (ivs : List PersistenceInterval) : Nat := ivs.length

theorem diagram_size_empty_eq : diagramSize [] = 0 := rfl

theorem diagram_size_cons_eq (iv : PersistenceInterval) (ivs : List PersistenceInterval) :
    diagramSize (iv :: ivs) = diagramSize ivs + 1 := by
  simp [diagramSize]

/-- Step: diagramSize(iv :: ivs) = diagramSize(ivs) + 1. -/
noncomputable def diagram_size_cons_step (iv : PersistenceInterval) (ivs : List PersistenceInterval) :
    Path (diagramSize (iv :: ivs)) (diagramSize ivs + 1) :=
  Path.stepChain (diagram_size_cons_eq iv ivs)

/-- Reverse: diagramSize(ivs) + 1 = diagramSize(iv :: ivs). -/
noncomputable def diagram_size_cons_symm (iv : PersistenceInterval) (ivs : List PersistenceInterval) :
    Path (diagramSize ivs + 1) (diagramSize (iv :: ivs)) :=
  Path.symm (diagram_size_cons_step iv ivs)

/-- Round-trip on diagram size. -/
noncomputable def diagram_size_roundtrip (iv : PersistenceInterval) (ivs : List PersistenceInterval) :
    Path (diagramSize (iv :: ivs)) (diagramSize (iv :: ivs)) :=
  Path.trans (diagram_size_cons_step iv ivs) (diagram_size_cons_symm iv ivs)

/-- congrArg: mapping Nat.succ over diagram_size_cons. -/
noncomputable def diagram_size_succ_congrArg (iv : PersistenceInterval) (ivs : List PersistenceInterval) :
    Path (Nat.succ (diagramSize (iv :: ivs))) (Nat.succ (diagramSize ivs + 1)) :=
  Path.congrArg Nat.succ (diagram_size_cons_step iv ivs)

/-- 2-step for double cons: size(iv1 :: iv2 :: ivs) = size(ivs) + 2. -/
noncomputable def diagram_size_double_cons (iv1 iv2 : PersistenceInterval)
    (ivs : List PersistenceInterval) :
    Path (diagramSize (iv1 :: iv2 :: ivs)) (diagramSize ivs + 2) :=
  Path.trans (diagram_size_cons_step iv1 (iv2 :: ivs))
    (Path.congrArg (· + 1) (diagram_size_cons_step iv2 ivs))

-- ============================================================================
-- § Stability aspects
-- ============================================================================

/-- The distance of two natural numbers. -/
def natDist (m n : Nat) : Nat :=
  if m ≤ n then n - m else m - n

/-- The distance between two intervals as points of a persistence diagram, the maximum of the
distances of births and deaths.  It is `none`, for infinite, if exactly one of them has no end.
The bottleneck distance of diagrams is a minimum over matchings and isn't defined here. -/
def intervalDist (i1 i2 : PersistenceInterval) : Option Nat :=
  match i1.death, i2.death with
  | none, none => some (natDist i1.birth i2.birth)
  | some d1, some d2 => some (max (natDist i1.birth i2.birth) (natDist d1 d2))
  | _, _ => none

theorem intervalDist_self_eq (iv : PersistenceInterval) : intervalDist iv iv = some 0 := by
  obtain ⟨b, _ | d⟩ := iv <;> simp [intervalDist, natDist]

/-- An interval without end is at infinite distance from every interval with an end. -/
theorem intervalDist_infinite (b1 b2 d : Nat) :
    intervalDist ⟨b1, none⟩ ⟨b2, some d⟩ = none := rfl

/-- If two intervals are at distance `e`, and the first one contains `t` and `t + 2 e`, then the
second one contains `t + e`. -/
theorem PersistenceInterval.aliveAt_of_dist {i1 i2 : PersistenceInterval} {e : Nat}
    (h : intervalDist i1 i2 = some e) {t : Nat} (h1 : i1.aliveAt t = true)
    (h2 : i1.aliveAt (t + 2 * e) = true) : i2.aliveAt (t + e) = true := by
  rw [PersistenceInterval.aliveAt_iff] at h1 h2 ⊢
  obtain ⟨b1, d1⟩ := i1
  obtain ⟨b2, d2⟩ := i2
  have hb := h1.1
  have hd := h2.2
  cases d1 with
  | none =>
      cases d2 with
      | none =>
          have h3 : natDist b1 b2 = e := Option.some.inj h
          unfold natDist at h3
          refine ⟨?_, fun d hd' => nomatch hd'⟩
          show b2 ≤ t + e
          have hb' : b1 ≤ t := hb
          split at h3 <;> omega
      | some d2 => exact nomatch h
  | some d1 =>
      cases d2 with
      | none => exact nomatch h
      | some d2 =>
          have h3 : max (natDist b1 b2) (natDist d1 d2) = e := Option.some.inj h
          have h4 : natDist b1 b2 ≤ e := h3 ▸ Nat.le_max_left _ _
          have h5 : natDist d1 d2 ≤ e := h3 ▸ Nat.le_max_right _ _
          have h6 : t + 2 * e < d1 := hd d1 rfl
          have hb' : b1 ≤ t := hb
          unfold natDist at h4 h5
          refine ⟨?_, fun d hd' => ?_⟩
          · show b2 ≤ t + e
            split at h4 <;> omega
          · obtain rfl : d2 = d := Option.some.inj hd'
            split at h5 <;> omega

/-- Step: dist(iv, iv) = 0. -/
noncomputable def intervalDist_self_step (iv : PersistenceInterval) :
    Path (intervalDist iv iv) (some 0) :=
  Path.stepChain (intervalDist_self_eq iv)

/-- symm: 0 = dist(iv, iv). -/
noncomputable def intervalDist_self_symm (iv : PersistenceInterval) :
    Path (some 0) (intervalDist iv iv) :=
  Path.symm (intervalDist_self_step iv)

/-- Round-trip on dist reflexivity. -/
noncomputable def intervalDist_self_roundtrip (iv : PersistenceInterval) :
    Path (intervalDist iv iv) (intervalDist iv iv) :=
  Path.trans (intervalDist_self_step iv) (intervalDist_self_symm iv)

/-- congrArg: the successor of the distance, over dist reflexivity. -/
noncomputable def intervalDist_self_succ (iv : PersistenceInterval) :
    Path ((intervalDist iv iv).map Nat.succ) (some 1) :=
  Path.congrArg (Option.map Nat.succ) (intervalDist_self_step iv)

-- ============================================================================
-- § Functions of filtration indices
-- ============================================================================

/-- A function has equal values at equal indices.  This is not about maps of persistence modules,
and the monotonicity isn't used. -/
theorem persistenceMap_congr_eq (f : Nat → Nat) (_mono : ∀ a b, a ≤ b → f a ≤ f b)
    (a b : Nat) (h : a = b) : f a = f b := by subst h; rfl

/-- The constant path at a value of a function. -/
noncomputable def persistenceMap_congr_step (f : Nat → Nat)
    (a : Nat) : Path (f a) (f a) :=
  Path.refl (f a)

/-- congrArg: two functions applied to a path of indices. -/
noncomputable def persistenceMap_congrArg (f g : Nat → Nat)
    (a b : Nat) (p : Path a b) :
    Path (f (g a)) (f (g b)) :=
  Path.congrArg f (Path.congrArg g p)

/-- Double congrArg composition. -/
noncomputable def persistenceMap_double_congrArg (f g h : Nat → Nat)
    (a b : Nat) (p : Path a b) :
    Path (f (g (h a))) (f (g (h b))) :=
  Path.congrArg f (Path.congrArg g (Path.congrArg h p))

-- ============================================================================
-- § Cross-domain composite theorems
-- ============================================================================

/-- 2-step: betti(concat(b1, concat(b2, b3)), t)
    derived from assoc_symm + congrArg. -/
noncomputable def betti_assoc_path (b1 b2 b3 : List PersistenceInterval) (t : Nat) :
    Path (bettiNumber (barcodeConcat (barcodeConcat b1 b2) b3) t)
         (bettiNumber (barcodeConcat b1 (barcodeConcat b2 b3)) t) :=
  Path.congrArg (fun bc => bettiNumber bc t)
    (barcode_assoc_step b1 b2 b3)

/-- 3-step chain: diagramSize(concat(concat(b1,[]), b2)) → diagramSize(concat(b1,b2)). -/
noncomputable def diagramSize_nested_empty (b1 b2 : List PersistenceInterval) :
    Path (diagramSize (barcodeConcat (barcodeConcat b1 barcodeEmpty) b2))
         (diagramSize (barcodeConcat b1 b2)) :=
  Path.congrArg diagramSize (barcode_nested_empty b1 b2)

/-- symm of Euler additivity. -/
noncomputable def euler_add_symm (a0 a1 a2 b0 b1 b2 : Nat) :
    Path (eulerChar a0 a1 a2 + eulerChar b0 b1 b2)
         (eulerChar (a0 + b0) (a1 + b1) (a2 + b2)) :=
  Path.symm (euler_add_step a0 a1 a2 b0 b1 b2)

/-- 3-step Euler chain: euler(2,0,0) → euler(1,0,0) + euler(1,0,0) → 1 + euler(1,0,0) → 1 + 1. -/
noncomputable def euler_two_point :
    Path (eulerChar 2 0 0) ((1 : Int) + 1) :=
  Path.trans (euler_add_step 1 0 0 1 0 0)
    (Path.trans
      (Path.congrArg (· + eulerChar 1 0 0) euler_trivial_step)
      (Path.congrArg ((1 : Int) + ·) euler_trivial_step))

/-- Diagram-size is functorial w.r.t. barcode concat empty:
    Nat.succ(diagramSize(concat(b, []))) = Nat.succ(diagramSize(b)). -/
noncomputable def diagramSize_functor (b : List PersistenceInterval) :
    Path (Nat.succ (diagramSize (barcodeConcat b barcodeEmpty)))
         (Nat.succ (diagramSize b)) :=
  Path.congrArg Nat.succ
    (Path.congrArg diagramSize (barcode_unitR_step b))

end ComputationalPaths
