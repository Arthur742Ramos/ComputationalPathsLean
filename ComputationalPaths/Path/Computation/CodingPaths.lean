/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic

/-!
# Error-Correcting Codes

Code words, Hamming weight, parity checks, XOR algebra, linear codes over the field
with two elements, syndromes and code composition.  No decoding procedure is given.

## Main results

- `LinearCode.range_xor`, `ValidCodeWord.xor`: the words of a linear code, and the words
  that pass a parity check, are closed under XOR.
- `notWord_not_linear`: bitwise negation isn't a linear encoder.
- `ValidCodeWord.of_syndrome_eq`: words with the same syndrome differ by a valid word.
-/

namespace ComputationalPaths.Path.Computation.CodingPaths

open ComputationalPaths.Path

/-! ## Code words -/

/-- A code word of length n over Bool. -/
noncomputable def CodeWord (n : Nat) := Fin n → Bool

/-- The all-zero code word. -/
@[simp] noncomputable def zeroWord (n : Nat) : CodeWord n := fun _ => false

/-- XOR of two code words. -/
@[simp] noncomputable def xorWords (n : Nat) (w1 w2 : CodeWord n) : CodeWord n :=
  fun i => xor (w1 i) (w2 i)

/-- Bitwise NOT of a code word. -/
@[simp] noncomputable def notWord (n : Nat) (w : CodeWord n) : CodeWord n :=
  fun i => !w i

/-- Hamming weight: number of true positions. -/
noncomputable def hammingWeight (n : Nat) (w : CodeWord n) : Nat :=
  (List.ofFn (fun i => if w i then 1 else 0)).foldl (· + ·) 0

/-! ## XOR algebra — genuine proofs -/

/-- XOR with itself gives zero. -/
theorem xor_self_zero (n : Nat) (w : CodeWord n) :
    xorWords n w w = zeroWord n := by
  funext i; simp

/-- XOR is commutative. -/
theorem xor_comm (n : Nat) (w1 w2 : CodeWord n) :
    xorWords n w1 w2 = xorWords n w2 w1 := by
  funext i; simp [xorWords]; cases w1 i <;> cases w2 i <;> rfl

/-- XOR is associative. -/
theorem xor_assoc (n : Nat) (w1 w2 w3 : CodeWord n) :
    xorWords n (xorWords n w1 w2) w3 = xorWords n w1 (xorWords n w2 w3) := by
  funext i; simp [xorWords]

/-- XOR with zero on right is identity. -/
theorem xor_zero_right (n : Nat) (w : CodeWord n) :
    xorWords n w (zeroWord n) = w := by
  funext i; simp

/-- XOR with zero on left is identity. -/
theorem xor_zero_left (n : Nat) (w : CodeWord n) :
    xorWords n (zeroWord n) w = w := by
  rw [xor_comm]; exact xor_zero_right n w

/-- Double NOT is identity. -/
theorem not_not_id (n : Nat) (w : CodeWord n) :
    notWord n (notWord n w) = w := by
  funext i; simp

/-- NOT of zero is all-ones pattern. -/
theorem not_zero (n : Nat) :
    notWord n (zeroWord n) = fun _ => true := by
  funext i; simp

/-- XOR with NOT self gives all-ones. -/
theorem xor_not_self (n : Nat) (w : CodeWord n) :
    xorWords n w (notWord n w) = fun _ => true := by
  funext i; simp [xorWords, notWord]

/-- Zero word hamming weight. -/
theorem hammingWeight_zero (n : Nat) : hammingWeight n (zeroWord n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [hammingWeight, zeroWord]
    simp [List.ofFn]
    exact ih

/-! ## Path constructions from XOR algebra -/

/-- XOR self path via refl (definitional equality). -/
noncomputable def xor_self_path (n : Nat) (w : CodeWord n) :
    Path (xorWords n w w) (zeroWord n) :=
  ⟨[⟨xorWords n w w, zeroWord n, xor_self_zero n w⟩], xor_self_zero n w⟩

/-- XOR of words is commutative. -/
noncomputable def xor_comm_path (n : Nat) (w1 w2 : CodeWord n) :
    Path (xorWords n w1 w2) (xorWords n w2 w1) :=
  ⟨[⟨xorWords n w1 w2, xorWords n w2 w1, xor_comm n w1 w2⟩], xor_comm n w1 w2⟩

/-- XOR of words is associative. -/
noncomputable def xor_assoc_path (n : Nat) (w1 w2 w3 : CodeWord n) :
    Path (xorWords n (xorWords n w1 w2) w3) (xorWords n w1 (xorWords n w2 w3)) :=
  ⟨[⟨_, _, xor_assoc n w1 w2 w3⟩], xor_assoc n w1 w2 w3⟩

/-- The zero word is a right unit for XOR. -/
noncomputable def xor_zero_right_path (n : Nat) (w : CodeWord n) :
    Path (xorWords n w (zeroWord n)) w :=
  ⟨[⟨_, _, xor_zero_right n w⟩], xor_zero_right n w⟩

/-- Two negations of a word cancel. -/
noncomputable def not_not_path (n : Nat) (w : CodeWord n) :
    Path (notWord n (notWord n w)) w :=
  ⟨[⟨_, _, not_not_id n w⟩], not_not_id n w⟩

/-- CongrArg: XOR preserves paths on left. -/
noncomputable def xor_congrArg_left {n : Nat} {w1 w2 : CodeWord n} (w3 : CodeWord n)
    (p : Path w1 w2) : Path (xorWords n w1 w3) (xorWords n w2 w3) :=
  Path.congrArg (fun w => xorWords n w w3) p

/-- CongrArg: XOR preserves paths on right. -/
noncomputable def xor_congrArg_right {n : Nat} (w1 : CodeWord n) {w2 w3 : CodeWord n}
    (p : Path w2 w3) : Path (xorWords n w1 w2) (xorWords n w1 w3) :=
  Path.congrArg (xorWords n w1) p

/-- XOR of words is commutative, read from right to left. -/
noncomputable def xor_comm_symm_path (n : Nat) (w1 w2 : CodeWord n) :
    Path (xorWords n w2 w1) (xorWords n w1 w2) :=
  Path.symm (xor_comm_path n w1 w2)

/-- XOR of three words does not depend on the brackets. -/
noncomputable def xor_chain_path (n : Nat) (w1 w2 w3 : CodeWord n) :
    Path (xorWords n (xorWords n w1 w2) w3) (xorWords n w1 (xorWords n w2 w3)) :=
  xor_assoc_path n w1 w2 w3

/-! ## Parity -/

/-- Parity (XOR fold of all bits). -/
@[simp] noncomputable def parity : (n : Nat) → CodeWord n → Bool
  | 0, _ => false
  | n + 1, w => xor (w ⟨0, by omega⟩) (parity n (fun i => w ⟨i.val + 1, by omega⟩))

/-- Parity of zero word is false. -/
theorem parity_zero : ∀ (n : Nat), parity n (zeroWord n) = false := by
  intro n; induction n with
  | zero => rfl
  | succ n ih =>
    show xor false (parity n (fun i => (zeroWord (n + 1)) ⟨i.val + 1, by omega⟩)) = false
    simp [zeroWord]
    exact ih

/-- Parity path: zero word has false parity. -/
noncomputable def parity_zero_path (n : Nat) : Path (parity n (zeroWord n)) false :=
  ⟨[⟨_, _, parity_zero n⟩], parity_zero n⟩

/-- Parity respects paths of words. -/
noncomputable def parity_congrArg {n : Nat} {w1 w2 : CodeWord n} (p : Path w1 w2) :
    Path (parity n w1) (parity n w2) :=
  Path.congrArg (parity n) p

/-! ## Linear codes -/

/-- An encoder of a linear code over the field with two elements: a map that respects
XOR.  Over this field that is linearity, and the zero word goes to the zero word
(`LinearCode.encode_zero`).  The map need not be injective, so the dimension of the code
can be less than `k`. -/
structure LinearCode (n k : Nat) where
  encode : CodeWord k → CodeWord n
  encode_xor : ∀ w₁ w₂, encode (xorWords k w₁ w₂) = xorWords n (encode w₁) (encode w₂)

/-- A linear encoder sends the zero word to the zero word. -/
theorem LinearCode.encode_zero {n k : Nat} (c : LinearCode n k) :
    c.encode (zeroWord k) = zeroWord n := by
  have h := c.encode_xor (zeroWord k) (zeroWord k)
  rwa [xor_self_zero, xor_self_zero] at h

/-- The words of a linear code are closed under XOR. -/
theorem LinearCode.range_xor {n k : Nat} (c : LinearCode n k) {v₁ v₂ : CodeWord n}
    (h₁ : ∃ w, c.encode w = v₁) (h₂ : ∃ w, c.encode w = v₂) :
    ∃ w, c.encode w = xorWords n v₁ v₂ := by
  obtain ⟨w₁, rfl⟩ := h₁
  obtain ⟨w₂, rfl⟩ := h₂
  exact ⟨xorWords k w₁ w₂, c.encode_xor w₁ w₂⟩

/-- Bitwise negation isn't a linear encoder, for words of positive length. -/
theorem notWord_not_linear (n : Nat) :
    ¬ ∃ c : LinearCode (n + 1) (n + 1), c.encode = notWord (n + 1) := by
  rintro ⟨c, hc⟩
  have h := c.encode_zero
  rw [hc, not_zero] at h
  exact absurd (congrFun h ⟨0, Nat.succ_pos n⟩) (by simp)

/-- Identity code. -/
@[simp] noncomputable def identityCode (n : Nat) : LinearCode n n := ⟨id, fun _ _ => rfl⟩

/-- Repetition code: repeat the single bit. -/
@[simp] noncomputable def repetitionCode (r : Nat) : LinearCode r 1 :=
  ⟨fun w => fun _ => w ⟨0, by omega⟩, fun _ _ => rfl⟩

/-- Identity code preserves words. -/
theorem identityCode_encode (n : Nat) (w : CodeWord n) :
    (identityCode n).encode w = w := rfl

/-- The identity code encodes a word as itself. -/
noncomputable def identityCode_path (n : Nat) (w : CodeWord n) :
    Path ((identityCode n).encode w) w :=
  Path.refl w

/-- All bits in repetition code agree. -/
theorem repetition_uniform (r : Nat) (w : CodeWord 1) (i j : Fin r) :
    (repetitionCode r).encode w i = (repetitionCode r).encode w j := by
  simp [repetitionCode]

/-- Any two positions of a word of the repetition code agree. -/
noncomputable def repetition_path (r : Nat) (w : CodeWord 1) (i j : Fin r) :
    Path ((repetitionCode r).encode w i) ((repetitionCode r).encode w j) :=
  ⟨[⟨_, _, repetition_uniform r w i j⟩], repetition_uniform r w i j⟩

/-! ## Code composition -/

/-- Compose codes: encode with inner, then outer. -/
@[simp] noncomputable def codeCompose {n1 n2 k : Nat}
    (inner : LinearCode n1 k) (outer : LinearCode n2 n1) :
    LinearCode n2 k :=
  ⟨outer.encode ∘ inner.encode, fun w₁ w₂ => by
    simp only [Function.comp_apply, inner.encode_xor, outer.encode_xor]⟩

/-- Code composition is associative. -/
theorem codeCompose_assoc {n1 n2 n3 k : Nat}
    (c1 : LinearCode n1 k) (c2 : LinearCode n2 n1) (c3 : LinearCode n3 n2) :
    codeCompose (codeCompose c1 c2) c3 = codeCompose c1 (codeCompose c2 c3) := by rfl

/-- Code compose associativity path via refl. -/
noncomputable def codeCompose_assoc_path {n1 n2 n3 k : Nat}
    (c1 : LinearCode n1 k) (c2 : LinearCode n2 n1) (c3 : LinearCode n3 n2) :
    Path (codeCompose (codeCompose c1 c2) c3)
         (codeCompose c1 (codeCompose c2 c3)) :=
  Path.refl _

/-- Identity code is right identity. -/
theorem codeCompose_id_right {n k : Nat} (c : LinearCode n k) :
    codeCompose c (identityCode n) = c := by rfl

/-- Identity code is left identity. -/
theorem codeCompose_id_left {n k : Nat} (c : LinearCode n k) :
    codeCompose (identityCode k) c = c := by rfl

/-- The identity code is a right unit for composition. -/
noncomputable def codeCompose_id_right_path {n k : Nat} (c : LinearCode n k) :
    Path (codeCompose c (identityCode n)) c := Path.refl _

/-- The identity code is a left unit for composition. -/
noncomputable def codeCompose_id_left_path {n k : Nat} (c : LinearCode n k) :
    Path (codeCompose (identityCode k) c) c := Path.refl _

/-! ## Syndromes -/

/-- A parity check: a linear map to words of length `m`, as given by a matrix. -/
structure ParityCheck (n m : Nat) where
  check : CodeWord n → CodeWord m
  check_xor : ∀ w₁ w₂, check (xorWords n w₁ w₂) = xorWords m (check w₁) (check w₂)

/-- Syndrome of a word. -/
@[simp] noncomputable def syndrome {n m : Nat} (H : ParityCheck n m) (w : CodeWord n) :
    CodeWord m :=
  H.check w

/-- Valid code word: zero syndrome. -/
structure ValidCodeWord {n m : Nat} (H : ParityCheck n m) (w : CodeWord n) where
  valid : H.check w = zeroWord m

/-- The zero word is valid. -/
theorem ValidCodeWord.zero {n m : Nat} (H : ParityCheck n m) :
    ValidCodeWord H (zeroWord n) := by
  refine ⟨?_⟩
  have h := H.check_xor (zeroWord n) (zeroWord n)
  rwa [xor_self_zero, xor_self_zero] at h

/-- The valid words are closed under XOR. -/
theorem ValidCodeWord.xor {n m : Nat} {H : ParityCheck n m} {w₁ w₂ : CodeWord n}
    (h₁ : ValidCodeWord H w₁) (h₂ : ValidCodeWord H w₂) :
    ValidCodeWord H (xorWords n w₁ w₂) :=
  ⟨by rw [H.check_xor, h₁.valid, h₂.valid, xor_self_zero]⟩

/-- Words with the same syndrome differ by a valid word. -/
theorem ValidCodeWord.of_syndrome_eq {n m : Nat} {H : ParityCheck n m} {w₁ w₂ : CodeWord n}
    (h : syndrome H w₁ = syndrome H w₂) : ValidCodeWord H (xorWords n w₁ w₂) :=
  ⟨by rw [H.check_xor, show H.check w₁ = H.check w₂ from h, xor_self_zero]⟩

/-- A valid word has syndrome zero. -/
noncomputable def validSyndromePath {n m : Nat} (H : ParityCheck n m)
    (w : CodeWord n) (v : ValidCodeWord H w) :
    Path (syndrome H w) (zeroWord m) :=
  ⟨[⟨syndrome H w, zeroWord m, v.valid⟩], v.valid⟩

/-- Encoding respects paths of words. -/
noncomputable def encode_congrArg {n k : Nat} (c : LinearCode n k) {w1 w2 : CodeWord k}
    (p : Path w1 w2) : Path (c.encode w1) (c.encode w2) :=
  Path.congrArg c.encode p

/-- The syndrome respects paths of words. -/
noncomputable def syndrome_congrArg {n m : Nat} (H : ParityCheck n m) {w1 w2 : CodeWord n}
    (p : Path w1 w2) : Path (syndrome H w1) (syndrome H w2) :=
  Path.congrArg (syndrome H) p

/-! ## Path algebra on code words -/

/-- The path `xor_zero_right_path`, composed with the reflexive path. -/
noncomputable def xor_trans_path (n : Nat) (w : CodeWord n) :
    Path (xorWords n w (zeroWord n)) w :=
  Path.trans (xor_zero_right_path n w) (Path.refl w)

/-- The reflexive path is a left unit. -/
theorem cw_trans_refl_left {n : Nat} {w1 w2 : CodeWord n} (p : Path w1 w2) :
    Path.trans (Path.refl w1) p = p := by simp

/-- The reflexive path is a right unit. -/
theorem cw_trans_refl_right {n : Nat} {w1 w2 : CodeWord n} (p : Path w1 w2) :
    Path.trans p (Path.refl w2) = p := by simp

/-- Composition of paths is associative. -/
theorem cw_trans_assoc {n : Nat} {w1 w2 w3 w4 : CodeWord n}
    (p : Path w1 w2) (q : Path w2 w3) (r : Path w3 w4) :
    Path.trans (Path.trans p q) r = Path.trans p (Path.trans q r) := by simp

/-- Two inverses cancel. -/
theorem cw_symm_symm {n : Nat} {w1 w2 : CodeWord n} (p : Path w1 w2) :
    Path.symm (Path.symm p) = p := Path.symm_symm p

/-- CongrArg preserves trans. -/
theorem congrArg_xor_trans {n : Nat} (w : CodeWord n)
    {w1 w2 w3 : CodeWord n} (p : Path w1 w2) (q : Path w2 w3) :
    Path.congrArg (xorWords n w) (Path.trans p q) =
    Path.trans (Path.congrArg (xorWords n w) p) (Path.congrArg (xorWords n w) q) := by
  simp

/-- CongrArg preserves symm. -/
theorem congrArg_xor_symm {n : Nat} (w : CodeWord n)
    {w1 w2 : CodeWord n} (p : Path w1 w2) :
    Path.congrArg (xorWords n w) (Path.symm p) =
    Path.symm (Path.congrArg (xorWords n w) p) := by simp

/-- Transport const. -/
theorem transport_const_cw {n : Nat} {w1 w2 : CodeWord n}
    (p : Path w1 w2) (v : Bool) :
    Path.transport (D := fun _ => Bool) p v = v := by simp

/-- Path coherence (UIP). -/
theorem cw_path_coherence {n : Nat} {w1 w2 : CodeWord n} (p q : Path w1 w2) :
    p.proof = q.proof := Subsingleton.elim _ _

/-- CongrArg composition. -/
theorem congrArg_comp_encode_parity {n k : Nat} (c : LinearCode n k)
    {w1 w2 : CodeWord k} (p : Path w1 w2) :
    Path.congrArg (fun w => parity n (c.encode w)) p =
    Path.congrArg (parity n) (Path.congrArg c.encode p) := by simp

/-- Transport along XOR self path. -/
theorem transport_xor_self {n : Nat} (w : CodeWord n) (b : Bool) :
    Path.transport (D := fun _ => Bool) (xor_self_path n w) b = b := by simp

end ComputationalPaths.Path.Computation.CodingPaths
