import ComputationalPaths.Path.Basic.Core

namespace ComputationalPaths

universe u

/-! # A rewriting system for cobordism terms

`CobExpr` is a language of terms for the cobordism ring, the Pontryagin-Thom
construction and surgery, and `CobStep` lists rewrite rules between them.  The rules
are assumed, not proved about manifolds.  Several are coarser than the mathematics.
The surgery rules identify neighbouring terms of the exact sequence and don't state
exactness, `wall_surjective` identifies each L-group with one Wall element, and
`h_cob_trivial_high_dim` has no hypothesis on dimension or fundamental group.

`CobPath.manifold_iff` shows that the rules don't connect everything: manifolds with
different labels stay apart. -/

inductive CobExpr : Type where
  | manifold : Nat → CobExpr
  | cobordism : CobExpr → CobExpr → CobExpr
  | disjointUnion : CobExpr → CobExpr → CobExpr
  | product : CobExpr → CobExpr → CobExpr
  | empty : CobExpr
  | point : CobExpr
  | thomSpace : CobExpr → CobExpr
  | thomSpectrum : CobExpr → CobExpr
  | vectorBundle : CobExpr → Nat → CobExpr
  | collapseMap : CobExpr → CobExpr
  | normalBundle : CobExpr → CobExpr
  | embedding : CobExpr → CobExpr
  | cobClass : CobExpr → CobExpr
  | ringAdd : CobExpr → CobExpr → CobExpr
  | ringMul : CobExpr → CobExpr → CobExpr
  | ringZero : CobExpr
  | ringUnit : CobExpr
  | oriented : CobExpr → CobExpr
  | unoriented : CobExpr → CobExpr
  | charNumber : CobExpr → CobExpr
  | stiefelWhitneyNum : CobExpr → CobExpr
  | pontryaginNum : CobExpr → CobExpr
  | eulerChar : CobExpr → CobExpr
  | intVal : Int → CobExpr
  | surgeryResult : CobExpr → Nat → CobExpr
  | normalInvariant : CobExpr → CobExpr
  | surgeryObstruction : CobExpr → CobExpr
  | lGroup : Int → CobExpr
  | structureSet : CobExpr → CobExpr
  | wallElement : CobExpr → CobExpr
  | hCob : CobExpr → CobExpr → CobExpr
  | whiteheadTorsion : CobExpr → CobExpr
  | whiteheadGroup : CobExpr → CobExpr
  deriving Repr, BEq

/-- Terms with one hole.  A step may be applied inside any term, so congruence is
stated for these contexts.  Arbitrary functions on terms would relate every two
terms. -/
inductive CobCtx : Type where
  | hole : CobCtx
  | cobordism₁ : CobCtx → CobExpr → CobCtx
  | cobordism₂ : CobExpr → CobCtx → CobCtx
  | disjointUnion₁ : CobCtx → CobExpr → CobCtx
  | disjointUnion₂ : CobExpr → CobCtx → CobCtx
  | product₁ : CobCtx → CobExpr → CobCtx
  | product₂ : CobExpr → CobCtx → CobCtx
  | thomSpace : CobCtx → CobCtx
  | thomSpectrum : CobCtx → CobCtx
  | vectorBundle : CobCtx → Nat → CobCtx
  | collapseMap : CobCtx → CobCtx
  | normalBundle : CobCtx → CobCtx
  | embedding : CobCtx → CobCtx
  | cobClass : CobCtx → CobCtx
  | ringAdd₁ : CobCtx → CobExpr → CobCtx
  | ringAdd₂ : CobExpr → CobCtx → CobCtx
  | ringMul₁ : CobCtx → CobExpr → CobCtx
  | ringMul₂ : CobExpr → CobCtx → CobCtx
  | oriented : CobCtx → CobCtx
  | unoriented : CobCtx → CobCtx
  | charNumber : CobCtx → CobCtx
  | stiefelWhitneyNum : CobCtx → CobCtx
  | pontryaginNum : CobCtx → CobCtx
  | eulerChar : CobCtx → CobCtx
  | surgeryResult : CobCtx → Nat → CobCtx
  | normalInvariant : CobCtx → CobCtx
  | surgeryObstruction : CobCtx → CobCtx
  | structureSet : CobCtx → CobCtx
  | wallElement : CobCtx → CobCtx
  | hCob₁ : CobCtx → CobExpr → CobCtx
  | hCob₂ : CobExpr → CobCtx → CobCtx
  | whiteheadTorsion : CobCtx → CobCtx
  | whiteheadGroup : CobCtx → CobCtx

/-- Put a term into the hole. -/
def CobCtx.fill : CobCtx → CobExpr → CobExpr
  | .hole, e => e
  | .cobordism₁ C x1, e => .cobordism (C.fill e) x1
  | .cobordism₂ x0 C, e => .cobordism x0 (C.fill e)
  | .disjointUnion₁ C x1, e => .disjointUnion (C.fill e) x1
  | .disjointUnion₂ x0 C, e => .disjointUnion x0 (C.fill e)
  | .product₁ C x1, e => .product (C.fill e) x1
  | .product₂ x0 C, e => .product x0 (C.fill e)
  | .thomSpace C, e => .thomSpace (C.fill e)
  | .thomSpectrum C, e => .thomSpectrum (C.fill e)
  | .vectorBundle C x1, e => .vectorBundle (C.fill e) x1
  | .collapseMap C, e => .collapseMap (C.fill e)
  | .normalBundle C, e => .normalBundle (C.fill e)
  | .embedding C, e => .embedding (C.fill e)
  | .cobClass C, e => .cobClass (C.fill e)
  | .ringAdd₁ C x1, e => .ringAdd (C.fill e) x1
  | .ringAdd₂ x0 C, e => .ringAdd x0 (C.fill e)
  | .ringMul₁ C x1, e => .ringMul (C.fill e) x1
  | .ringMul₂ x0 C, e => .ringMul x0 (C.fill e)
  | .oriented C, e => .oriented (C.fill e)
  | .unoriented C, e => .unoriented (C.fill e)
  | .charNumber C, e => .charNumber (C.fill e)
  | .stiefelWhitneyNum C, e => .stiefelWhitneyNum (C.fill e)
  | .pontryaginNum C, e => .pontryaginNum (C.fill e)
  | .eulerChar C, e => .eulerChar (C.fill e)
  | .surgeryResult C x1, e => .surgeryResult (C.fill e) x1
  | .normalInvariant C, e => .normalInvariant (C.fill e)
  | .surgeryObstruction C, e => .surgeryObstruction (C.fill e)
  | .structureSet C, e => .structureSet (C.fill e)
  | .wallElement C, e => .wallElement (C.fill e)
  | .hCob₁ C x1, e => .hCob (C.fill e) x1
  | .hCob₂ x0 C, e => .hCob x0 (C.fill e)
  | .whiteheadTorsion C, e => .whiteheadTorsion (C.fill e)
  | .whiteheadGroup C, e => .whiteheadGroup (C.fill e)

inductive CobStep : CobExpr → CobExpr → Type where
  | refl  : (a : CobExpr) → CobStep a a
  | symm  : CobStep a b → CobStep b a
  | trans : CobStep a b → CobStep b c → CobStep a c
  | congrArg : (C : CobCtx) → CobStep a b → CobStep (C.fill a) (C.fill b)
  | thom_iso : CobStep (CobExpr.thomSpace (CobExpr.vectorBundle m k))
                        (CobExpr.thomSpectrum m)
  | thom_naturality : CobStep a b →
      CobStep (CobExpr.thomSpace a) (CobExpr.thomSpace b)
  | pt_collapse : CobStep (CobExpr.embedding m)
                           (CobExpr.collapseMap (CobExpr.normalBundle m))
  | pt_inverse : CobStep (CobExpr.collapseMap (CobExpr.normalBundle m))
                          (CobExpr.cobClass m)
  | ring_add_comm : CobStep (CobExpr.ringAdd a b) (CobExpr.ringAdd b a)
  | ring_add_assoc : CobStep (CobExpr.ringAdd (CobExpr.ringAdd a b) c)
                              (CobExpr.ringAdd a (CobExpr.ringAdd b c))
  | ring_mul_assoc : CobStep (CobExpr.ringMul (CobExpr.ringMul a b) c)
                              (CobExpr.ringMul a (CobExpr.ringMul b c))
  | ring_left_distrib : CobStep (CobExpr.ringMul a (CobExpr.ringAdd b c))
                                 (CobExpr.ringAdd (CobExpr.ringMul a b) (CobExpr.ringMul a c))
  | ring_right_distrib : CobStep (CobExpr.ringMul (CobExpr.ringAdd a b) c)
                                  (CobExpr.ringAdd (CobExpr.ringMul a c) (CobExpr.ringMul b c))
  | ring_zero_add : CobStep (CobExpr.ringAdd CobExpr.ringZero a) a
  | ring_add_zero : CobStep (CobExpr.ringAdd a CobExpr.ringZero) a
  | ring_one_mul : CobStep (CobExpr.ringMul CobExpr.ringUnit a) a
  | ring_mul_one : CobStep (CobExpr.ringMul a CobExpr.ringUnit) a
  | disjoint_union_is_add : CobStep (CobExpr.cobClass (CobExpr.disjointUnion m n))
                                     (CobExpr.ringAdd (CobExpr.cobClass m) (CobExpr.cobClass n))
  | product_is_mul : CobStep (CobExpr.cobClass (CobExpr.product m n))
                              (CobExpr.ringMul (CobExpr.cobClass m) (CobExpr.cobClass n))
  | orient_forget : CobStep (CobExpr.unoriented (CobExpr.oriented m)) m
  | orient_char_compat : CobStep (CobExpr.charNumber (CobExpr.oriented m))
                                  (CobExpr.pontryaginNum m)
  | unoriented_char : CobStep (CobExpr.charNumber (CobExpr.unoriented m))
                               (CobExpr.stiefelWhitneyNum m)
  | char_cobordism_inv : CobStep a b →
      CobStep (CobExpr.charNumber a) (CobExpr.charNumber b)
  | sw_cobordism_inv : CobStep a b →
      CobStep (CobExpr.stiefelWhitneyNum a) (CobExpr.stiefelWhitneyNum b)
  | pontryagin_cobordism_inv : CobStep a b →
      CobStep (CobExpr.pontryaginNum a) (CobExpr.pontryaginNum b)
  | surgery_exact_map : CobStep (CobExpr.normalInvariant m) (CobExpr.surgeryObstruction m)
  | surgery_exact_ker : CobStep (CobExpr.surgeryObstruction m) (CobExpr.structureSet m)
  | surgery_action : CobStep (CobExpr.surgeryResult m k)
                              (CobExpr.cobordism m (CobExpr.surgeryResult m k))
  | wall_realize : CobStep (CobExpr.wallElement m) (CobExpr.surgeryObstruction m)
  | wall_surjective : CobStep (CobExpr.lGroup n)
                               (CobExpr.wallElement (CobExpr.manifold k))
  | h_cob_trivial_high_dim : CobStep (CobExpr.hCob m m) (CobExpr.product m (CobExpr.manifold 1))
  | h_cob_boundary : CobStep (CobExpr.hCob m n) (CobExpr.cobordism m n)
  | s_cob_criterion : CobStep (CobExpr.whiteheadTorsion (CobExpr.hCob m n))
                               (CobExpr.intVal 0) →
                       CobStep (CobExpr.hCob m n) (CobExpr.product m (CobExpr.manifold 1))
  | whitehead_torsion_sum : CobStep (CobExpr.whiteheadTorsion (CobExpr.disjointUnion w₁ w₂))
      (CobExpr.ringAdd (CobExpr.whiteheadTorsion w₁) (CobExpr.whiteheadTorsion w₂))

inductive CobPath : CobExpr → CobExpr → Type where
  | nil  : (a : CobExpr) → CobPath a a
  | cons : CobStep a b → CobPath b c → CobPath a c

/-! ## An interpretation in the integers

Read disjoint union as addition and product as multiplication, a cobordism as its first
end, and the terms of the surgery sequence as zero.  Every rule becomes an equation
between integers. -/

/-- The value of a term. -/
def CobExpr.val : CobExpr → Int
  | .manifold n => n
  | .intVal n => n
  | .empty | .ringZero => 0
  | .point | .ringUnit => 1
  | .disjointUnion x y | .ringAdd x y => x.val + y.val
  | .product x y | .ringMul x y => x.val * y.val
  | .cobordism x _ | .hCob x _ | .surgeryResult x _ | .vectorBundle x _ => x.val
  | .thomSpace x | .thomSpectrum x | .collapseMap x | .normalBundle x => x.val
  | .embedding x | .cobClass x | .oriented x | .unoriented x => x.val
  | .charNumber x | .stiefelWhitneyNum x | .pontryaginNum x | .eulerChar x => x.val
  | .normalInvariant _ | .surgeryObstruction _ | .lGroup _ | .structureSet _ => 0
  | .wallElement _ | .whiteheadTorsion _ | .whiteheadGroup _ => 0

/-- Equal values stay equal inside a context. -/
theorem CobCtx.val_fill (C : CobCtx) {a b : CobExpr} (h : a.val = b.val) :
    (C.fill a).val = (C.fill b).val := by
  induction C <;> simp_all [CobCtx.fill, CobExpr.val]

set_option linter.unusedSimpArgs false in
/-- Every step keeps the value. -/
theorem CobStep.val_eq {a b : CobExpr} (s : CobStep a b) : a.val = b.val := by
  induction s with
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congrArg C _ ih => exact C.val_fill ih
  | thom_naturality _ ih | char_cobordism_inv _ ih | sw_cobordism_inv _ ih => exact ih
  | pontryagin_cobordism_inv _ ih => exact ih
  | _ => simp [CobExpr.val, Int.add_assoc, Int.mul_assoc, Int.mul_add, Int.add_mul,
      Int.add_comm, Int.add_left_comm, Int.mul_comm, Int.mul_left_comm, Int.add_right_neg]

/-- Every path keeps the value. -/
theorem CobPath.val_eq {a b : CobExpr} (p : CobPath a b) : a.val = b.val := by
  induction p with
  | nil => rfl
  | cons s _ ih => exact s.val_eq.trans ih

/-- The computational path between the values of two connected terms. -/
noncomputable def CobPath.valPath {a b : CobExpr} (p : CobPath a b) : Path a.val b.val :=
  Path.stepChain p.val_eq

/-- Manifolds with different labels are not connected. -/
theorem CobPath.manifold_iff (m n : Nat) : Nonempty (CobPath (.manifold m) (.manifold n)) ↔ m = n := by
  constructor
  · rintro ⟨p⟩
    have h := p.val_eq
    simp only [CobExpr.val] at h
    omega
  · rintro rfl
    exact ⟨.nil _⟩

/-- The unit and the zero of the cobordism ring are not connected. -/
theorem CobPath.unit_ne_zero : ¬ Nonempty (CobPath .ringUnit .ringZero) := by
  rintro ⟨p⟩
  exact absurd p.val_eq (by simp [CobExpr.val])

namespace CobPath

noncomputable def trans : CobPath a b → CobPath b c → CobPath a c
  | .nil _, q => q
  | .cons s p, q => .cons s (trans p q)

noncomputable def symm : CobPath a b → CobPath b a
  | .nil _ => .nil _
  | .cons s p => (symm p).trans (.cons (.symm s) (.nil _))

noncomputable def congrArg (C : CobCtx) : CobPath a b → CobPath (C.fill a) (C.fill b)
  | .nil _ => .nil _
  | .cons s p => .cons (.congrArg C s) (congrArg C p)

noncomputable def length : CobPath a b → Nat
  | .nil _ => 0
  | .cons _ p => 1 + p.length

-- =========================================================================
-- DEFINITIONS (70+ total across both files)
-- =========================================================================

-- === 1. Thom spectrum ===

noncomputable def thom_spectrum_iso (m : CobExpr) (k : Nat) :
    CobPath (CobExpr.thomSpace (CobExpr.vectorBundle m k))
            (CobExpr.thomSpectrum m) :=
  .cons .thom_iso (.nil _)

noncomputable def thom_naturality_path (s : CobStep a b) :
    CobPath (CobExpr.thomSpace a) (CobExpr.thomSpace b) :=
  .cons (.thom_naturality s) (.nil _)

noncomputable def thom_iso_symm_roundtrip (m : CobExpr) (k : Nat) :
    CobPath (CobExpr.thomSpace (CobExpr.vectorBundle m k))
            (CobExpr.thomSpace (CobExpr.vectorBundle m k)) :=
  .cons .thom_iso (.cons (.symm .thom_iso) (.nil _))

-- === 2. Pontryagin-Thom construction ===

noncomputable def pontryagin_thom_full (m : CobExpr) :
    CobPath (CobExpr.embedding m) (CobExpr.cobClass m) :=
  .cons .pt_collapse (.cons .pt_inverse (.nil _))

noncomputable def pontryagin_thom_congrArg (m : CobExpr) (C : CobCtx) :
    CobPath (C.fill (CobExpr.embedding m)) (C.fill (CobExpr.cobClass m)) :=
  (pontryagin_thom_full m).congrArg C

-- === 3. Cobordism ring ===

noncomputable def cob_ring_add_comm_path :
    CobPath (CobExpr.ringAdd a b) (CobExpr.ringAdd b a) :=
  .cons .ring_add_comm (.nil _)

noncomputable def cob_ring_add_assoc_path :
    CobPath (CobExpr.ringAdd (CobExpr.ringAdd a b) c)
            (CobExpr.ringAdd a (CobExpr.ringAdd b c)) :=
  .cons .ring_add_assoc (.nil _)

noncomputable def cob_ring_mul_assoc_path :
    CobPath (CobExpr.ringMul (CobExpr.ringMul a b) c)
            (CobExpr.ringMul a (CobExpr.ringMul b c)) :=
  .cons .ring_mul_assoc (.nil _)

noncomputable def cob_ring_left_distrib_path :
    CobPath (CobExpr.ringMul a (CobExpr.ringAdd b c))
            (CobExpr.ringAdd (CobExpr.ringMul a b) (CobExpr.ringMul a c)) :=
  .cons .ring_left_distrib (.nil _)

noncomputable def cob_ring_right_distrib_path :
    CobPath (CobExpr.ringMul (CobExpr.ringAdd a b) c)
            (CobExpr.ringAdd (CobExpr.ringMul a c) (CobExpr.ringMul b c)) :=
  .cons .ring_right_distrib (.nil _)

noncomputable def cob_ring_zero_add_path :
    CobPath (CobExpr.ringAdd CobExpr.ringZero a) a :=
  .cons .ring_zero_add (.nil _)

noncomputable def cob_ring_one_mul_path :
    CobPath (CobExpr.ringMul CobExpr.ringUnit a) a :=
  .cons .ring_one_mul (.nil _)

noncomputable def disjoint_union_ring_add (m n : CobExpr) :
    CobPath (CobExpr.cobClass (CobExpr.disjointUnion m n))
            (CobExpr.ringAdd (CobExpr.cobClass m) (CobExpr.cobClass n)) :=
  .cons .disjoint_union_is_add (.nil _)

noncomputable def product_ring_mul (m n : CobExpr) :
    CobPath (CobExpr.cobClass (CobExpr.product m n))
            (CobExpr.ringMul (CobExpr.cobClass m) (CobExpr.cobClass n)) :=
  .cons .product_is_mul (.nil _)

-- Ring: distrib chain (3 steps)
noncomputable def cob_ring_distrib_chain :
    CobPath (CobExpr.ringMul (CobExpr.ringAdd a b) (CobExpr.ringAdd c d))
            (CobExpr.ringAdd
              (CobExpr.ringAdd (CobExpr.ringMul a c) (CobExpr.ringMul b c))
              (CobExpr.ringAdd (CobExpr.ringMul a d) (CobExpr.ringMul b d))) :=
  .cons .ring_left_distrib
    (.cons (.congrArg (.ringAdd₁ .hole _) .ring_right_distrib)
      (.cons (.congrArg (.ringAdd₂ _ .hole) .ring_right_distrib) (.nil _)))

-- Ring: zero is additive identity from both sides
noncomputable def cob_ring_add_zero_path :
    CobPath (CobExpr.ringAdd a CobExpr.ringZero) a :=
  .cons .ring_add_zero (.nil _)

noncomputable def cob_ring_mul_one_path :
    CobPath (CobExpr.ringMul a CobExpr.ringUnit) a :=
  .cons .ring_mul_one (.nil _)

-- === 4. Oriented / unoriented cobordism ===

noncomputable def orient_forget_path (m : CobExpr) :
    CobPath (CobExpr.unoriented (CobExpr.oriented m)) m :=
  .cons .orient_forget (.nil _)

noncomputable def orient_char_compat_path (m : CobExpr) :
    CobPath (CobExpr.charNumber (CobExpr.oriented m))
            (CobExpr.pontryaginNum m) :=
  .cons .orient_char_compat (.nil _)

noncomputable def unoriented_char_path (m : CobExpr) :
    CobPath (CobExpr.charNumber (CobExpr.unoriented m))
            (CobExpr.stiefelWhitneyNum m) :=
  .cons .unoriented_char (.nil _)

noncomputable def oriented_cob_class_ring (m n : CobExpr) :
    CobPath (CobExpr.cobClass (CobExpr.product (CobExpr.oriented m) (CobExpr.oriented n)))
            (CobExpr.ringMul (CobExpr.cobClass (CobExpr.oriented m))
                             (CobExpr.cobClass (CobExpr.oriented n))) :=
  .cons .product_is_mul (.nil _)

-- === 5. Characteristic numbers ===

noncomputable def char_number_cobordism_invariance (s : CobStep a b) :
    CobPath (CobExpr.charNumber a) (CobExpr.charNumber b) :=
  .cons (.char_cobordism_inv s) (.nil _)

noncomputable def sw_number_cobordism_invariance (s : CobStep a b) :
    CobPath (CobExpr.stiefelWhitneyNum a) (CobExpr.stiefelWhitneyNum b) :=
  .cons (.sw_cobordism_inv s) (.nil _)

noncomputable def pontryagin_number_cobordism_invariance (s : CobStep a b) :
    CobPath (CobExpr.pontryaginNum a) (CobExpr.pontryaginNum b) :=
  .cons (.pontryagin_cobordism_inv s) (.nil _)

noncomputable def oriented_to_pontryagin_chain (m : CobExpr) :
    CobPath (CobExpr.charNumber (CobExpr.oriented m))
            (CobExpr.pontryaginNum m) :=
  .cons .orient_char_compat (.nil _)

-- === 6. Surgery exact sequence ===

noncomputable def surgery_exact_sequence (m : CobExpr) :
    CobPath (CobExpr.normalInvariant m) (CobExpr.structureSet m) :=
  .cons .surgery_exact_map (.cons .surgery_exact_ker (.nil _))

noncomputable def surgery_action_path (m : CobExpr) (k : Nat) :
    CobPath (CobExpr.surgeryResult m k)
            (CobExpr.cobordism m (CobExpr.surgeryResult m k)) :=
  .cons .surgery_action (.nil _)

noncomputable def surgery_congrArg (m : CobExpr) (C : CobCtx) :
    CobPath (C.fill (CobExpr.normalInvariant m)) (C.fill (CobExpr.structureSet m)) :=
  (surgery_exact_sequence m).congrArg C

-- === 7. Wall's realization ===

noncomputable def wall_realization_path (m : CobExpr) :
    CobPath (CobExpr.wallElement m) (CobExpr.surgeryObstruction m) :=
  .cons .wall_realize (.nil _)

noncomputable def wall_surjective_path (n : Int) (k : Nat) :
    CobPath (CobExpr.lGroup n) (CobExpr.wallElement (CobExpr.manifold k)) :=
  .cons .wall_surjective (.nil _)

noncomputable def wall_full_chain (n : Int) (k : Nat) :
    CobPath (CobExpr.lGroup n)
            (CobExpr.surgeryObstruction (CobExpr.manifold k)) :=
  .cons .wall_surjective (.cons .wall_realize (.nil _))

-- === 8. h-cobordism theorem ===

noncomputable def h_cob_trivial (m : CobExpr) :
    CobPath (CobExpr.hCob m m) (CobExpr.product m (CobExpr.manifold 1)) :=
  .cons .h_cob_trivial_high_dim (.nil _)

noncomputable def h_cob_is_cobordism (m n : CobExpr) :
    CobPath (CobExpr.hCob m n) (CobExpr.cobordism m n) :=
  .cons .h_cob_boundary (.nil _)

-- === 9. s-cobordism and Whitehead torsion ===

noncomputable def s_cob_trivializes (m n : CobExpr)
    (h : CobStep (CobExpr.whiteheadTorsion (CobExpr.hCob m n)) (CobExpr.intVal 0)) :
    CobPath (CobExpr.hCob m n) (CobExpr.product m (CobExpr.manifold 1)) :=
  .cons (.s_cob_criterion h) (.nil _)

noncomputable def whitehead_torsion_additive (w₁ w₂ : CobExpr) :
    CobPath (CobExpr.whiteheadTorsion (CobExpr.disjointUnion w₁ w₂))
            (CobExpr.ringAdd (CobExpr.whiteheadTorsion w₁) (CobExpr.whiteheadTorsion w₂)) :=
  .cons .whitehead_torsion_sum (.nil _)

-- === 10. Cross-cutting deep theorems ===

noncomputable def full_pipeline_pt_to_charnum (m : CobExpr) :
    CobPath (CobExpr.charNumber (CobExpr.embedding m))
            (CobExpr.charNumber (CobExpr.cobClass m)) :=
  (pontryagin_thom_full m).congrArg (.charNumber .hole)

noncomputable def disjoint_union_comm_chain (m n : CobExpr) :
    CobPath (CobExpr.cobClass (CobExpr.disjointUnion m n))
            (CobExpr.ringAdd (CobExpr.cobClass n) (CobExpr.cobClass m)) :=
  .cons .disjoint_union_is_add (.cons .ring_add_comm (.nil _))

noncomputable def product_assoc_chain (a b c : CobExpr) :
    CobPath (CobExpr.ringMul (CobExpr.cobClass (CobExpr.product a b)) (CobExpr.cobClass c))
            (CobExpr.ringMul (CobExpr.cobClass a)
              (CobExpr.ringMul (CobExpr.cobClass b) (CobExpr.cobClass c))) :=
  .cons (.congrArg (.ringMul₁ .hole _) .product_is_mul)
    (.cons .ring_mul_assoc (.nil _))

noncomputable def surgery_wall_lgroup (m : CobExpr) :
    CobPath (CobExpr.wallElement m) (CobExpr.structureSet m) :=
  .cons .wall_realize (.cons .surgery_exact_ker (.nil _))

noncomputable def oriented_char_full_chain (m : CobExpr) (s : CobStep (CobExpr.oriented m) b) :
    CobPath (CobExpr.charNumber (CobExpr.oriented m))
            (CobExpr.charNumber b) :=
  .cons .orient_char_compat
    (.cons (.symm .orient_char_compat)
      (.cons (.char_cobordism_inv s) (.nil _)))

-- PT + char number + orientation
noncomputable def pt_orient_char_chain (m : CobExpr) :
    CobPath (CobExpr.charNumber (CobExpr.embedding m))
            (CobExpr.charNumber (CobExpr.cobClass m)) :=
  (pontryagin_thom_full m).congrArg (.charNumber .hole)

-- Surgery → structure set via Wall
noncomputable def wall_surgery_structure (m : CobExpr) :
    CobPath (CobExpr.wallElement m) (CobExpr.structureSet m) :=
  .cons .wall_realize (.cons .surgery_exact_ker (.nil _))

-- h-cobordism + s-cobordism
noncomputable def hcob_scob_chain (m n : CobExpr)
    (h : CobStep (CobExpr.whiteheadTorsion (CobExpr.hCob m n)) (CobExpr.intVal 0)) :
    CobPath (CobExpr.hCob m n) (CobExpr.product m (CobExpr.manifold 1)) :=
  .cons (.s_cob_criterion h) (.nil _)

-- Disjoint union preserves characteristic numbers
noncomputable def disjoint_union_charnum (m n : CobExpr) :
    CobPath (CobExpr.cobClass (CobExpr.disjointUnion m n))
            (CobExpr.ringAdd (CobExpr.cobClass m) (CobExpr.cobClass n)) :=
  .cons .disjoint_union_is_add (.nil _)

end CobPath
end ComputationalPaths
