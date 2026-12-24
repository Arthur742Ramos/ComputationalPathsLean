/-
# 2×2 matrices over the natural numbers and eigenvectors of diagonal ones

Addition, scaling and trace of 2×2 matrices of natural numbers, their action on
vectors, and paths for the laws of these operations.  `isNEigenvalue` is the
eigenvalue condition, and the diagonal entries of `diagNMat a b` satisfy it
(`diag_isNEigenvalue_fst`, `diag_isNEigenvalue_snd`).

There is no product of matrices, no spectral decomposition and no resolvent.
-/

import ComputationalPaths.Path.Basic.Core

/-!
# 2×2 natural-number matrices and diagonal eigenvalues

`NMat2` and `NVec2` are matrices and vectors over `Nat`.  The file proves laws of
addition, scalar multiplication, `trace` and `mulVec`, each also wrapped as a
`Path`.  `diag_isNEigenvalue_iff` says that the eigenvalues of `diagNMat a b`, in
the sense of `isNEigenvalue`, are exactly `a` and `b`.  Nothing here is spectral
theory of operators.
-/

namespace ComputationalPaths

open Path

universe u

-- ============================================================================
-- § Matrix and vector representations (simplified over Nat)
-- ============================================================================

structure NMat2 where
  a11 : Nat
  a12 : Nat
  a21 : Nat
  a22 : Nat
  deriving Repr, DecidableEq

structure NVec2 where
  x : Nat
  y : Nat
  deriving Repr, DecidableEq

noncomputable def NMat2.mulVec (m : NMat2) (v : NVec2) : NVec2 :=
  ⟨m.a11 * v.x + m.a12 * v.y, m.a21 * v.x + m.a22 * v.y⟩

noncomputable def NMat2.add (m1 m2 : NMat2) : NMat2 :=
  ⟨m1.a11 + m2.a11, m1.a12 + m2.a12, m1.a21 + m2.a21, m1.a22 + m2.a22⟩

noncomputable def NMat2.smul (c : Nat) (m : NMat2) : NMat2 :=
  ⟨c * m.a11, c * m.a12, c * m.a21, c * m.a22⟩

noncomputable def NVec2.smul (c : Nat) (v : NVec2) : NVec2 :=
  ⟨c * v.x, c * v.y⟩

noncomputable def NVec2.add (v1 v2 : NVec2) : NVec2 :=
  ⟨v1.x + v2.x, v1.y + v2.y⟩

noncomputable def NVec2.zero : NVec2 := ⟨0, 0⟩
noncomputable def NMat2.id : NMat2 := ⟨1, 0, 0, 1⟩
noncomputable def NMat2.zero : NMat2 := ⟨0, 0, 0, 0⟩
noncomputable def NMat2.trace (m : NMat2) : Nat := m.a11 + m.a22

/-- `v` is an eigenvector of `m` with eigenvalue `lam`: `m v = lam v` and `v ≠ 0`. -/
noncomputable def isNEigenvalue (m : NMat2) (lam : Nat) (v : NVec2) : Prop :=
  m.mulVec v = NVec2.smul lam v ∧ v ≠ NVec2.zero

-- ============================================================================
-- § Identity and zero matrices, trace
-- ============================================================================

-- 1. Identity matrix applied to any vector gives that vector
theorem nid_mulVec (v : NVec2) : NMat2.id.mulVec v = v := by
  simp [NMat2.id, NMat2.mulVec]

noncomputable def nid_mulVec_step (v : NVec2) : Step NVec2 :=
  Step.mk (NMat2.id.mulVec v) v (nid_mulVec v)

noncomputable def nid_mulVec_path (v : NVec2) : Path (NMat2.id.mulVec v) v :=
  Path.stepChain (nid_mulVec v)

-- 2. Zero matrix applied to any vector gives zero
theorem nzero_mulVec (v : NVec2) : NMat2.zero.mulVec v = NVec2.zero := by
  simp [NMat2.zero, NMat2.mulVec, NVec2.zero]

noncomputable def nzero_mulVec_path (v : NVec2) : Path (NMat2.zero.mulVec v) NVec2.zero :=
  Path.stepChain (nzero_mulVec v)

-- 3. Trace of identity is 2
theorem ntrace_id : NMat2.id.trace = 2 := by
  simp [NMat2.id, NMat2.trace]

noncomputable def ntrace_id_path : Path NMat2.id.trace 2 :=
  Path.stepChain ntrace_id

-- 4. Trace of zero matrix is 0
theorem ntrace_zero : NMat2.zero.trace = 0 := by
  simp [NMat2.zero, NMat2.trace]

noncomputable def ntrace_zero_path : Path NMat2.zero.trace 0 :=
  Path.stepChain ntrace_zero

-- 5. Trace is additive
theorem ntrace_add (m1 m2 : NMat2) :
    (NMat2.add m1 m2).trace = m1.trace + m2.trace := by
  simp [NMat2.add, NMat2.trace]; omega

noncomputable def ntrace_add_path (m1 m2 : NMat2) :
    Path (NMat2.add m1 m2).trace (m1.trace + m2.trace) :=
  Path.stepChain (ntrace_add m1 m2)

-- 6. Trace of scalar multiple
theorem ntrace_smul (c : Nat) (m : NMat2) :
    (NMat2.smul c m).trace = c * m.trace := by
  simp [NMat2.smul, NMat2.trace, Nat.mul_add]

noncomputable def ntrace_smul_path (c : Nat) (m : NMat2) :
    Path (NMat2.smul c m).trace (c * m.trace) :=
  Path.stepChain (ntrace_smul c m)

-- ============================================================================
-- § Matrix algebra paths
-- ============================================================================

-- 7. Matrix addition is commutative
theorem nmat_add_comm (m1 m2 : NMat2) : NMat2.add m1 m2 = NMat2.add m2 m1 := by
  simp [NMat2.add]
  exact ⟨by omega, by omega, by omega, by omega⟩

noncomputable def nmat_add_comm_step (m1 m2 : NMat2) : Step NMat2 :=
  Step.mk (NMat2.add m1 m2) (NMat2.add m2 m1) (nmat_add_comm m1 m2)

noncomputable def nmat_add_comm_path (m1 m2 : NMat2) :
    Path (NMat2.add m1 m2) (NMat2.add m2 m1) :=
  Path.stepChain (nmat_add_comm m1 m2)

-- 8. Adding zero matrix on right is identity
theorem nmat_add_zero_right (m : NMat2) : NMat2.add m NMat2.zero = m := by
  simp [NMat2.add, NMat2.zero]

noncomputable def nmat_add_zero_right_path (m : NMat2) :
    Path (NMat2.add m NMat2.zero) m :=
  Path.stepChain (nmat_add_zero_right m)

-- 9. Adding zero matrix on left is identity
theorem nmat_add_zero_left (m : NMat2) : NMat2.add NMat2.zero m = m := by
  simp [NMat2.add, NMat2.zero]

noncomputable def nmat_add_zero_left_path (m : NMat2) :
    Path (NMat2.add NMat2.zero m) m :=
  Path.stepChain (nmat_add_zero_left m)

-- 10. Matrix addition is associative
theorem nmat_add_assoc (m1 m2 m3 : NMat2) :
    NMat2.add (NMat2.add m1 m2) m3 = NMat2.add m1 (NMat2.add m2 m3) := by
  simp [NMat2.add]
  exact ⟨by omega, by omega, by omega, by omega⟩

noncomputable def nmat_add_assoc_path (m1 m2 m3 : NMat2) :
    Path (NMat2.add (NMat2.add m1 m2) m3) (NMat2.add m1 (NMat2.add m2 m3)) :=
  Path.stepChain (nmat_add_assoc m1 m2 m3)

-- ============================================================================
-- § Scalar multiple properties
-- ============================================================================

-- 11. Scalar mult by 1 is identity
theorem nsmul_one (m : NMat2) : NMat2.smul 1 m = m := by
  simp [NMat2.smul]

noncomputable def nsmul_one_path (m : NMat2) : Path (NMat2.smul 1 m) m :=
  Path.stepChain (nsmul_one m)

-- 12. Scalar mult by 0 gives zero matrix
theorem nsmul_zero_mat (m : NMat2) : NMat2.smul 0 m = NMat2.zero := by
  simp [NMat2.smul, NMat2.zero]

noncomputable def nsmul_zero_path (m : NMat2) : Path (NMat2.smul 0 m) NMat2.zero :=
  Path.stepChain (nsmul_zero_mat m)

-- 13. Scalar mult distributes over addition
theorem nsmul_add (c : Nat) (m1 m2 : NMat2) :
    NMat2.smul c (NMat2.add m1 m2) = NMat2.add (NMat2.smul c m1) (NMat2.smul c m2) := by
  simp [NMat2.smul, NMat2.add]
  refine ⟨Nat.left_distrib c _ _, Nat.left_distrib c _ _,
          Nat.left_distrib c _ _, Nat.left_distrib c _ _⟩

noncomputable def nsmul_add_path (c : Nat) (m1 m2 : NMat2) :
    Path (NMat2.smul c (NMat2.add m1 m2))
         (NMat2.add (NMat2.smul c m1) (NMat2.smul c m2)) :=
  Path.stepChain (nsmul_add c m1 m2)

-- 14. Scalar mult associativity
theorem nsmul_assoc (c1 c2 : Nat) (m : NMat2) :
    NMat2.smul (c1 * c2) m = NMat2.smul c1 (NMat2.smul c2 m) := by
  simp [NMat2.smul, Nat.mul_assoc]

noncomputable def nsmul_assoc_path (c1 c2 : Nat) (m : NMat2) :
    Path (NMat2.smul (c1 * c2) m) (NMat2.smul c1 (NMat2.smul c2 m)) :=
  Path.stepChain (nsmul_assoc c1 c2 m)

-- ============================================================================
-- § Diagonal matrices and eigenvalues
-- ============================================================================

noncomputable def diagNMat (a b : Nat) : NMat2 := ⟨a, 0, 0, b⟩

-- 15. Trace of diagonal matrix
theorem ntrace_diag (a b : Nat) : (diagNMat a b).trace = a + b := by
  simp [diagNMat, NMat2.trace]

noncomputable def ntrace_diag_path (a b : Nat) :
    Path (diagNMat a b).trace (a + b) :=
  Path.stepChain (ntrace_diag a b)

-- 16. Eigenvalue a of diag(a,b) with eigenvector (1,0)
theorem diag_eigen_fst (a b : Nat) :
    (diagNMat a b).mulVec ⟨1, 0⟩ = NVec2.smul a ⟨1, 0⟩ := by
  simp [diagNMat, NMat2.mulVec, NVec2.smul]

noncomputable def diag_eigen_fst_path (a b : Nat) :
    Path ((diagNMat a b).mulVec ⟨1, 0⟩) (NVec2.smul a ⟨1, 0⟩) :=
  Path.stepChain (diag_eigen_fst a b)

-- 17. Eigenvalue b of diag(a,b) with eigenvector (0,1)
theorem diag_eigen_snd (a b : Nat) :
    (diagNMat a b).mulVec ⟨0, 1⟩ = NVec2.smul b ⟨0, 1⟩ := by
  simp [diagNMat, NMat2.mulVec, NVec2.smul]

noncomputable def diag_eigen_snd_path (a b : Nat) :
    Path ((diagNMat a b).mulVec ⟨0, 1⟩) (NVec2.smul b ⟨0, 1⟩) :=
  Path.stepChain (diag_eigen_snd a b)

/-- `a` is an eigenvalue of `diag(a, b)`. -/
theorem diag_isNEigenvalue_fst (a b : Nat) : isNEigenvalue (diagNMat a b) a ⟨1, 0⟩ :=
  ⟨diag_eigen_fst a b, by simp [NVec2.zero]⟩

/-- `b` is an eigenvalue of `diag(a, b)`. -/
theorem diag_isNEigenvalue_snd (a b : Nat) : isNEigenvalue (diagNMat a b) b ⟨0, 1⟩ :=
  ⟨diag_eigen_snd a b, by simp [NVec2.zero]⟩

/-- A diagonal matrix has no other eigenvalues. -/
theorem diag_isNEigenvalue_iff (a b lam : Nat) :
    (∃ v, isNEigenvalue (diagNMat a b) lam v) ↔ lam = a ∨ lam = b := by
  constructor
  · rintro ⟨⟨x, y⟩, h, hv⟩
    simp only [diagNMat, NMat2.mulVec, NVec2.smul, NVec2.mk.injEq, Nat.zero_mul,
      Nat.add_zero, Nat.zero_add] at h
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · exact absurd (by rw [hx, hy]; rfl) hv
      · exact Or.inr (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hy) h.2).symm
    · exact Or.inl (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hx) h.1).symm
  · rintro (rfl | rfl)
    · exact ⟨_, diag_isNEigenvalue_fst _ _⟩
    · exact ⟨_, diag_isNEigenvalue_snd _ _⟩

-- ============================================================================
-- § Matrix-vector linearity
-- ============================================================================

-- 18. Matrix-vector distributivity: A(v + w) = Av + Aw
theorem nmulVec_add (m : NMat2) (v w : NVec2) :
    m.mulVec (NVec2.add v w) = NVec2.add (m.mulVec v) (m.mulVec w) := by
  simp [NMat2.mulVec, NVec2.add, Nat.mul_add]
  constructor <;> omega

noncomputable def nmulVec_add_path (m : NMat2) (v w : NVec2) :
    Path (m.mulVec (NVec2.add v w)) (NVec2.add (m.mulVec v) (m.mulVec w)) :=
  Path.stepChain (nmulVec_add m v w)

-- 19. Matrix-vector scalar: A(cv) = c(Av)
theorem nmulVec_smul (m : NMat2) (c : Nat) (v : NVec2) :
    m.mulVec (NVec2.smul c v) = NVec2.smul c (m.mulVec v) := by
  simp [NMat2.mulVec, NVec2.smul, Nat.mul_left_comm, Nat.left_distrib]

noncomputable def nmulVec_smul_path (m : NMat2) (c : Nat) (v : NVec2) :
    Path (m.mulVec (NVec2.smul c v)) (NVec2.smul c (m.mulVec v)) :=
  Path.stepChain (nmulVec_smul m c v)

-- 20. Zero vector is identity for addition
theorem nvec_add_zero (v : NVec2) : NVec2.add v NVec2.zero = v := by
  simp [NVec2.add, NVec2.zero]

noncomputable def nvec_add_zero_path (v : NVec2) :
    Path (NVec2.add v NVec2.zero) v :=
  Path.stepChain (nvec_add_zero v)

-- 21. Vector addition is commutative
theorem nvec_add_comm (v w : NVec2) : NVec2.add v w = NVec2.add w v := by
  simp [NVec2.add]
  exact ⟨by omega, by omega⟩

noncomputable def nvec_add_comm_path (v w : NVec2) :
    Path (NVec2.add v w) (NVec2.add w v) :=
  Path.stepChain (nvec_add_comm v w)

-- ============================================================================
-- § Composed paths
-- ============================================================================

-- 22. Eigenvalue + symmetry roundtrip
noncomputable def spectral_roundtrip (a b : Nat) :
    Path ((diagNMat a b).mulVec ⟨1, 0⟩) ((diagNMat a b).mulVec ⟨1, 0⟩) :=
  Path.trans (diag_eigen_fst_path a b) (Path.symm (diag_eigen_fst_path a b))

-- 23. Trace additivity + commutativity chain
noncomputable def ntrace_add_comm_path (m1 m2 : NMat2) :
    Path (NMat2.add m1 m2).trace (m2.trace + m1.trace) :=
  Path.trans (ntrace_add_path m1 m2)
    (Path.stepChain (Nat.add_comm m1.trace m2.trace))

-- 24. congrArg: trace through matrix commutativity
noncomputable def trace_mat_comm_path (m1 m2 : NMat2) :
    Path (NMat2.add m1 m2).trace (NMat2.add m2 m1).trace :=
  congrArg NMat2.trace (nmat_add_comm_path m1 m2)

-- 25. congrArg: mulVec through smul 1
noncomputable def mulVec_smul_one_path (m : NMat2) (v : NVec2) :
    Path (m.mulVec (NVec2.smul 1 v)) (m.mulVec v) := by
  have h : NVec2.smul 1 v = v := by simp [NVec2.smul]
  exact congrArg m.mulVec (Path.stepChain h)

-- 26. Matrix addition associativity pentagon
noncomputable def nmat_add_pentagon (m1 m2 m3 m4 : NMat2) :
    Path (NMat2.add (NMat2.add (NMat2.add m1 m2) m3) m4)
         (NMat2.add m1 (NMat2.add m2 (NMat2.add m3 m4))) :=
  Path.trans (nmat_add_assoc_path (NMat2.add m1 m2) m3 m4)
    (nmat_add_assoc_path m1 m2 (NMat2.add m3 m4))

-- 27. smul 0 then add zero: smul(0,m) → 0 → add(0, m) ← m ... actually:
-- smul(0,m) → zero → add(zero, m') ← m'
noncomputable def smul_zero_add_path (m : NMat2) :
    Path (NMat2.smul 0 m) (NMat2.add NMat2.zero NMat2.zero) :=
  Path.trans (nsmul_zero_path m) (Path.symm (nmat_add_zero_right_path NMat2.zero))

-- 28. Eigenvalue chain: diag action → scalar → commuted scalar
noncomputable def diag_eigen_chain (a b : Nat) :
    Path ((diagNMat a b).mulVec ⟨1, 0⟩) (NVec2.smul a ⟨1, 0⟩) :=
  Path.trans (Path.refl _) (diag_eigen_fst_path a b)

-- 29. Vector commutativity roundtrip semantic
theorem nvec_comm_roundtrip_toEq (v w : NVec2) :
    (Path.trans (nvec_add_comm_path v w) (Path.symm (nvec_add_comm_path v w))).toEq =
      (Path.refl (NVec2.add v w)).toEq := by
  simp

-- 30. Matrix comm roundtrip semantic
theorem nmat_comm_roundtrip_toEq (m1 m2 : NMat2) :
    (Path.trans (nmat_add_comm_path m1 m2) (Path.symm (nmat_add_comm_path m1 m2))).toEq =
      (Path.refl (NMat2.add m1 m2)).toEq := by
  simp

-- 31. symm commutes with congrArg for trace
theorem symm_congrArg_trace {m1 m2 : NMat2} (p : Path m1 m2) :
    Path.symm (Path.congrArg NMat2.trace p) = Path.congrArg NMat2.trace (Path.symm p) := by
  cases p with | mk sp pp =>
  cases pp
  simp [Path.congrArg, Path.symm]

-- 32. trans commutes with congrArg for mulVec
theorem congrArg_mulVec_trans (v : NVec2) {m1 m2 m3 : NMat2}
    (p : Path m1 m2) (q : Path m2 m3) :
    Path.congrArg (fun m => m.mulVec v) (Path.trans p q) =
      Path.trans (Path.congrArg (fun m => m.mulVec v) p)
                 (Path.congrArg (fun m => m.mulVec v) q) := by
  cases p with | mk sp pp =>
  cases q with | mk sq pq =>
  cases pp; cases pq
  simp [Path.congrArg, Path.trans]

-- 33. Step map through trace
theorem nmat_add_step_map_trace (m1 m2 : NMat2) :
    Step.map NMat2.trace (nmat_add_comm_step m1 m2) =
      Step.mk (NMat2.add m1 m2).trace (NMat2.add m2 m1).trace
        (_root_.congrArg NMat2.trace (nmat_add_comm m1 m2)) := by
  simp [nmat_add_comm_step, Step.map]

-- 34. Transport through trace additivity
theorem transport_ntrace_add {D : Nat → Sort _} (m1 m2 : NMat2)
    (x : D (NMat2.add m1 m2).trace) :
    transport (ntrace_add_path m1 m2) x = (ntrace_add m1 m2) ▸ x := by
  simp [transport]

-- 35. Smul distributivity then commutativity chain
noncomputable def nsmul_add_comm_path (c : Nat) (m1 m2 : NMat2) :
    Path (NMat2.smul c (NMat2.add m1 m2))
         (NMat2.add (NMat2.smul c m2) (NMat2.smul c m1)) :=
  Path.trans (nsmul_add_path c m1 m2)
    (nmat_add_comm_path (NMat2.smul c m1) (NMat2.smul c m2))

-- 36. Scalar 1 roundtrip: smul(1,m) → m → smul(1,m)
noncomputable def nsmul_one_roundtrip (m : NMat2) :
    Path (NMat2.smul 1 m) (NMat2.smul 1 m) :=
  Path.trans (nsmul_one_path m) (Path.symm (nsmul_one_path m))

-- 37. Identity action composed with vector add-zero
noncomputable def nid_add_zero_chain (v : NVec2) :
    Path (NMat2.id.mulVec (NVec2.add v NVec2.zero)) v :=
  Path.trans (congrArg NMat2.id.mulVec (nvec_add_zero_path v))
    (nid_mulVec_path v)

-- 38. Trace of smul(1,m) = trace(m)
noncomputable def ntrace_smul_one_path (m : NMat2) :
    Path (NMat2.smul 1 m).trace m.trace :=
  congrArg NMat2.trace (nsmul_one_path m)

end ComputationalPaths
