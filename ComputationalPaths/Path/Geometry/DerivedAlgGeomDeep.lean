/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic

/-!
# Rewriting of ring terms with an integer value

`DExpr` is a language of formal terms: generators `elem k i`, zeros, a unit, sums,
products, negatives, and unary symbols for face maps, degeneracies, morphisms and a
differential.  `DStep` lists rewrite rules between terms (commutative ring rules, rules for
additive and multiplicative morphisms, `d² = 0`), closed under every term constructor, and
`DPath a b` is the type of finite zigzags of steps.

What is proved:

- Give each generator any integer.  The resulting value `DExpr.value` is kept by every step
  (`value_step`), so by every path (`value_path`, and `DPath.toPath` as a computational path).
- Hence the rules do not collapse the generators: `elem k i` and `elem l j` are joined only if
  `k = l` and `i = j` (`dpath_elem_iff`), and no generator is joined to a zero or to the unit
  (`no_path_elem_zero`, `no_path_elem_one`).
- Give `elem k i` the value `i` up to grade `n` and `0` above.  Identifying terms with the same
  value is an equivalence that contains the rewriting, sends the generators above grade `n` to
  zero, and keeps the generators of one grade `k ≤ n` apart (`valuePostnikov`,
  `valuePostnikov_elem`).  It does identify `elem k i` with `elem l i` for `k, l ≤ n`, and
  `elem k 0` with zero.

What this is not: derived geometry.  The grades are labels only.  Terms of different grades can
be added, and the zeros of all grades are joined (`zero_zero_path`).  There are no simplicial
identities and no Leibniz rule, faces and degeneracies have no rule except that they commute with
morphisms, and no rule says that a morphism keeps the unit.  The value sends every differential
to `0`, so it cannot tell `diff a` from zero.
-/

namespace ComputationalPaths.Path.Geometry.DerivedAlgGeomDeep

/-! ## 1. Terms -/

/-- Formal ring terms with extra unary symbols.  The numbers on `elem`, `zero`, `face` and
`degen` are labels: no rule asks that they match. -/
inductive DExpr : Type where
  | elem   : Nat → Nat → DExpr        -- (grade, index), a generator
  | zero   : Nat → DExpr               -- zero labelled n
  | one    : DExpr                      -- unit
  | add    : DExpr → DExpr → DExpr
  | mul    : DExpr → DExpr → DExpr
  | neg    : DExpr → DExpr
  | face   : Nat → Nat → DExpr → DExpr    -- symbol for d_i at level n
  | degen  : Nat → Nat → DExpr → DExpr    -- symbol for s_i at level n
  | hom    : Nat → DExpr → DExpr           -- morphism #k applied
  | diff   : DExpr → DExpr                 -- symbol for a differential
  deriving Repr, DecidableEq

/-! ## 2. Rewrite steps -/

/-- Rewrite rules between terms, applied at any depth. -/
inductive DStep : DExpr → DExpr → Type where
  -- Commutative ring rules
  | add_comm   : (a b : DExpr) → DStep (.add a b) (.add b a)
  | add_assoc  : (a b c : DExpr) →
      DStep (.add (.add a b) c) (.add a (.add b c))
  | zero_add   : (n : Nat) → (a : DExpr) → DStep (.add (.zero n) a) a
  | add_zero   : (n : Nat) → (a : DExpr) → DStep (.add a (.zero n)) a
  | add_neg    : (a : DExpr) → DStep (.add a (.neg a)) (.zero 0)
  | mul_comm   : (a b : DExpr) → DStep (.mul a b) (.mul b a)
  | mul_assoc  : (a b c : DExpr) →
      DStep (.mul (.mul a b) c) (.mul a (.mul b c))
  | one_mul    : (a : DExpr) → DStep (.mul .one a) a
  | mul_one    : (a : DExpr) → DStep (.mul a .one) a
  | distrib    : (a b c : DExpr) →
      DStep (.mul a (.add b c)) (.add (.mul a b) (.mul a c))
  | mul_zero   : (n : Nat) → (a : DExpr) → DStep (.mul a (.zero n)) (.zero 0)
  | neg_neg    : (a : DExpr) → DStep (.neg (.neg a)) a
  -- Morphism laws
  | hom_zero   : (k n : Nat) → DStep (.hom k (.zero n)) (.zero n)
  | hom_add    : (k : Nat) → (a b : DExpr) →
      DStep (.hom k (.add a b)) (.add (.hom k a) (.hom k b))
  | hom_mul    : (k : Nat) → (a b : DExpr) →
      DStep (.hom k (.mul a b)) (.mul (.hom k a) (.hom k b))
  | hom_id     : (a : DExpr) → DStep (.hom 0 a) a   -- morphism 0 = identity
  | hom_comp   : (j k : Nat) → (a : DExpr) →
      DStep (.hom j (.hom k a)) (.hom (j + k) a)
  -- Morphisms commute with faces and degeneracies
  | face_hom   : (n i k : Nat) → (a : DExpr) →
      DStep (.hom k (.face n i a)) (.face n i (.hom k a))
  | degen_hom  : (n i k : Nat) → (a : DExpr) →
      DStep (.hom k (.degen n i a)) (.degen n i (.hom k a))
  -- Differential: additive, square zero, commutes with morphisms
  | diff_zero  : (n : Nat) → DStep (.diff (.zero n)) (.zero 0)
  | diff_add   : (a b : DExpr) →
      DStep (.diff (.add a b)) (.add (.diff a) (.diff b))
  | diff_diff  : (a : DExpr) → DStep (.diff (.diff a)) (.zero 0)  -- d² = 0
  | diff_hom   : (k : Nat) → (a : DExpr) →
      DStep (.diff (.hom k a)) (.hom k (.diff a))  -- chain map
  -- Congruence
  | congr_add_l : {a b : DExpr} → DStep a b → (c : DExpr) →
      DStep (.add a c) (.add b c)
  | congr_add_r : (c : DExpr) → {a b : DExpr} → DStep a b →
      DStep (.add c a) (.add c b)
  | congr_mul_l : {a b : DExpr} → DStep a b → (c : DExpr) →
      DStep (.mul a c) (.mul b c)
  | congr_mul_r : (c : DExpr) → {a b : DExpr} → DStep a b →
      DStep (.mul c a) (.mul c b)
  | congr_neg  : {a b : DExpr} → DStep a b → DStep (.neg a) (.neg b)
  | congr_hom  : (k : Nat) → {a b : DExpr} → DStep a b →
      DStep (.hom k a) (.hom k b)
  | congr_diff : {a b : DExpr} → DStep a b → DStep (.diff a) (.diff b)
  | congr_face : (n i : Nat) → {a b : DExpr} → DStep a b →
      DStep (.face n i a) (.face n i b)
  | congr_degen : (n i : Nat) → {a b : DExpr} → DStep a b →
      DStep (.degen n i a) (.degen n i b)

/-! ## 3. Path = Sequence of Steps -/

/-- Zigzags of steps: the free reflexive, transitive and symmetric closure of `DStep`. -/
inductive DPath : DExpr → DExpr → Type where
  | refl  : (a : DExpr) → DPath a a
  | step  : DStep a b → DPath a b
  | trans : DPath a b → DPath b c → DPath a c
  | symm  : DPath a b → DPath b a

/-! ## 4. Basic Combinators -/

/-- The composite of two derivation paths. -/
noncomputable def DPath.concat (p : DPath a b) (q : DPath b c) : DPath a c := .trans p q

/-- The number of steps of a derivation path. -/
noncomputable def DPath.length : DPath a b → Nat
  | .refl _    => 0
  | .step _    => 1
  | .trans p q => p.length + q.length
  | .symm p    => p.length

/-- Refl has length 0. -/
theorem dpath_refl_length (a : DExpr) : (DPath.refl a).length = 0 := rfl

/-- Step has length 1. -/
theorem dpath_step_length (s : DStep a b) : (DPath.step s).length = 1 := rfl

/-- Symm preserves length. -/
theorem dpath_symm_length (p : DPath a b) :
    (DPath.symm p).length = p.length := rfl

/-- Trans adds lengths. -/
theorem dpath_trans_length (p : DPath a b) (q : DPath b c) :
    (DPath.trans p q).length = p.length + q.length := rfl

/-! ## 5. Congruence Lifts -/

/-- A path inside the first summand. -/
noncomputable def DPath.congr_add_left (p : DPath a b) (c : DExpr) : DPath (.add a c) (.add b c) :=
  match p with
  | .refl _    => .refl _
  | .step s    => .step (.congr_add_l s c)
  | .trans p q => .trans (p.congr_add_left c) (q.congr_add_left c)
  | .symm p    => .symm (p.congr_add_left c)

/-- A path inside the second summand. -/
noncomputable def DPath.congr_add_right (c : DExpr) (p : DPath a b) : DPath (.add c a) (.add c b) :=
  match p with
  | .refl _    => .refl _
  | .step s    => .step (.congr_add_r c s)
  | .trans p q => .trans (p.congr_add_right c) (q.congr_add_right c)
  | .symm p    => .symm (p.congr_add_right c)

/-- A path inside the first factor. -/
noncomputable def DPath.congr_mul_left (p : DPath a b) (c : DExpr) : DPath (.mul a c) (.mul b c) :=
  match p with
  | .refl _    => .refl _
  | .step s    => .step (.congr_mul_l s c)
  | .trans p q => .trans (p.congr_mul_left c) (q.congr_mul_left c)
  | .symm p    => .symm (p.congr_mul_left c)

/-- A path inside the second factor. -/
noncomputable def DPath.congr_mul_right (c : DExpr) (p : DPath a b) : DPath (.mul c a) (.mul c b) :=
  match p with
  | .refl _    => .refl _
  | .step s    => .step (.congr_mul_r c s)
  | .trans p q => .trans (p.congr_mul_right c) (q.congr_mul_right c)
  | .symm p    => .symm (p.congr_mul_right c)

/-- A path inside a negation. -/
noncomputable def DPath.congr_neg (p : DPath a b) : DPath (.neg a) (.neg b) :=
  match p with
  | .refl _    => .refl _
  | .step s    => .step (.congr_neg s)
  | .trans p q => .trans p.congr_neg q.congr_neg
  | .symm p    => .symm p.congr_neg

/-- A path inside a morphism. -/
noncomputable def DPath.congr_hom (k : Nat) (p : DPath a b) : DPath (.hom k a) (.hom k b) :=
  match p with
  | .refl _    => .refl _
  | .step s    => .step (.congr_hom k s)
  | .trans p q => .trans (p.congr_hom k) (q.congr_hom k)
  | .symm p    => .symm (p.congr_hom k)

/-- A path inside a differential. -/
noncomputable def DPath.congr_diff (p : DPath a b) : DPath (.diff a) (.diff b) :=
  match p with
  | .refl _    => .refl _
  | .step s    => .step (.congr_diff s)
  | .trans p q => .trans p.congr_diff q.congr_diff
  | .symm p    => .symm p.congr_diff

/-- A path inside a face map. -/
noncomputable def DPath.congr_face (n i : Nat) (p : DPath a b) :
    DPath (.face n i a) (.face n i b) :=
  match p with
  | .refl _    => .refl _
  | .step s    => .step (.congr_face n i s)
  | .trans p q => .trans (p.congr_face n i) (q.congr_face n i)
  | .symm p    => .symm (p.congr_face n i)

/-- A path inside a degeneracy. -/
noncomputable def DPath.congr_degen (n i : Nat) (p : DPath a b) :
    DPath (.degen n i a) (.degen n i b) :=
  match p with
  | .refl _    => .refl _
  | .step s    => .step (.congr_degen n i s)
  | .trans p q => .trans (p.congr_degen n i) (q.congr_degen n i)
  | .symm p    => .symm (p.congr_degen n i)

/-! ## 6. Morphism Paths -/

/-- The morphism with index 0 is the identity. -/
noncomputable def hom_id_path (a : DExpr) : DPath (.hom 0 a) a :=
  .step (.hom_id a)

/-- A morphism preserves zero. -/
noncomputable def hom_zero_path (k n : Nat) : DPath (.hom k (.zero n)) (.zero n) :=
  .step (.hom_zero k n)

/-- A morphism distributes over addition. -/
noncomputable def hom_add_path (k : Nat) (a b : DExpr) :
    DPath (.hom k (.add a b)) (.add (.hom k a) (.hom k b)) :=
  .step (.hom_add k a b)

/-- A composite of two morphisms has the sum of the indices. -/
noncomputable def hom_comp_path (j k : Nat) (a : DExpr) :
    DPath (.hom j (.hom k a)) (.hom (j + k) a) :=
  .step (.hom_comp j k a)

/-- Left identity for morphism composition. -/
noncomputable def hom_comp_id_left (k : Nat) (a : DExpr) :
    DPath (.hom 0 (.hom k a)) (.hom k a) :=
  .step (.hom_id (.hom k a))

/-- Functoriality: hom k preserves zero in two steps. -/
noncomputable def hom_zero_two_step (j k n : Nat) :
    DPath (.hom j (.hom k (.zero n))) (.zero n) :=
  .trans (.congr_hom j (hom_zero_path k n)) (hom_zero_path j n)

/-! ## 7. Paths with the differential -/

/-- The differential of zero is zero. -/
noncomputable def diff_zero_path (n : Nat) : DPath (.diff (.zero n)) (.zero 0) :=
  .step (.diff_zero n)

/-- The square of the differential is zero. -/
noncomputable def diff_sq_path (a : DExpr) : DPath (.diff (.diff a)) (.zero 0) :=
  .step (.diff_diff a)

/-- The differential distributes over addition. -/
noncomputable def diff_add_path (a b : DExpr) :
    DPath (.diff (.add a b)) (.add (.diff a) (.diff b)) :=
  .step (.diff_add a b)

/-- Chain map compatibility: d ∘ f = f ∘ d. -/
noncomputable def chain_map_path (k : Nat) (a : DExpr) :
    DPath (.diff (.hom k a)) (.hom k (.diff a)) :=
  .step (.diff_hom k a)

/-- The differential of the image of a sum. -/
noncomputable def chain_map_add (k : Nat) (a b : DExpr) :
    DPath (.diff (.hom k (.add a b)))
          (.add (.hom k (.diff a)) (.hom k (.diff b))) :=
  .trans (.step (.diff_hom k (.add a b)))
    (.trans (.congr_hom k (.step (.diff_add a b)))
            (.step (.hom_add k (.diff a) (.diff b))))

/-- The square of the differential is zero on a sum. -/
noncomputable def diff_sq_add (a b : DExpr) :
    DPath (.diff (.diff (.add a b))) (.zero 0) :=
  .step (.diff_diff (.add a b))

/-- A composite of two morphisms commutes with the differential. -/
noncomputable def chain_comp_diff (j k : Nat) (a : DExpr) :
    DPath (.diff (.hom j (.hom k a))) (.hom j (.hom k (.diff a))) :=
  .trans (.step (.diff_hom j (.hom k a)))
         (.congr_hom j (.step (.diff_hom k a)))

/-! ## 8. Face / Degeneracy Paths -/

/-- A face map commutes with a morphism. -/
noncomputable def face_hom_path (n i k : Nat) (a : DExpr) :
    DPath (.hom k (.face n i a)) (.face n i (.hom k a)) :=
  .step (.face_hom n i k a)

/-- A degeneracy commutes with a morphism. -/
noncomputable def degen_hom_path (n i k : Nat) (a : DExpr) :
    DPath (.hom k (.degen n i a)) (.degen n i (.hom k a)) :=
  .step (.degen_hom n i k a)

/-- Face then hom then back (round trip). -/
noncomputable def face_hom_roundtrip (n i : Nat) (a : DExpr) :
    DPath (.hom 0 (.face n i a)) (.face n i a) :=
  .trans (.step (.face_hom n i 0 a))
         (.congr_face n i (hom_id_path a))

/-- Degeneracy then hom then back (round trip), rewriting under the degeneracy. -/
noncomputable def degen_hom_roundtrip (n i : Nat) (a : DExpr) :
    DPath (.hom 0 (.degen n i a)) (.degen n i a) :=
  .trans (.step (.degen_hom n i 0 a))
         (.congr_degen n i (hom_id_path a))

/-! ## 9. Distributivity and Algebra -/

/-- Multiplication distributes over addition. -/
noncomputable def distrib_path (a b c : DExpr) :
    DPath (.mul a (.add b c)) (.add (.mul a b) (.mul a c)) :=
  .step (.distrib a b c)

/-- Morphism commutes with distributivity. -/
noncomputable def hom_distrib (k : Nat) (a b c : DExpr) :
    DPath (.hom k (.mul a (.add b c)))
          (.add (.mul (.hom k a) (.hom k b)) (.mul (.hom k a) (.hom k c))) :=
  .trans (.step (.hom_mul k a (.add b c)))
    (.trans ((hom_add_path k b c).congr_mul_right (.hom k a))
            (.step (.distrib (.hom k a) (.hom k b) (.hom k c))))

/-- Morphism preserves neg-cancel: hom k (a + (-a)) ~~> 0. -/
noncomputable def hom_neg_chain (k : Nat) (a : DExpr) :
    DPath (.hom k (.add a (.neg a))) (.zero 0) :=
  .trans (.congr_hom k (.step (.add_neg a)))
         (.step (.hom_zero k 0))

/-- The zeros of any two grades are joined, so a grade is only a label. -/
noncomputable def zero_zero_path (m n : Nat) : DPath (.zero m) (.zero n) :=
  .trans (.symm (.step (.add_zero n (.zero m)))) (.step (.zero_add m (.zero n)))

/-! ## 10. The integer value and cut-offs -/

/-- The integer value of a term when the generator `elem k i` gets the value `v k i`.  Faces,
degeneracies and morphisms do nothing, and every differential gets the value `0`. -/
def DExpr.value (v : Nat → Nat → Int) : DExpr → Int
  | .elem k i => v k i
  | .zero _ => 0
  | .one => 1
  | .add a b => a.value v + b.value v
  | .mul a b => a.value v * b.value v
  | .neg a => - a.value v
  | .face _ _ a => a.value v
  | .degen _ _ a => a.value v
  | .hom _ a => a.value v
  | .diff _ => 0

/-- Every rewrite step keeps the value, whatever the generators are sent to. -/
theorem value_step (v : Nat → Nat → Int) {a b : DExpr} (s : DStep a b) :
    a.value v = b.value v := by
  induction s <;> simp_all [DExpr.value, Int.add_assoc, Int.mul_assoc, Int.mul_add,
    Int.add_right_neg, Int.add_comm, Int.mul_comm]

/-- The computational path between the values of two joined terms, with one trace entry for
each rewrite step. -/
noncomputable def DPath.toPath (v : Nat → Nat → Int) {a b : DExpr} :
    DPath a b → Path (a.value v) (b.value v)
  | .refl _ => Path.refl _
  | .step s => Path.ofEq (value_step v s)
  | .trans p q => Path.trans (p.toPath v) (q.toPath v)
  | .symm p => Path.symm (p.toPath v)

/-- Every path keeps the value. -/
theorem value_path (v : Nat → Nat → Int) {a b : DExpr} (p : DPath a b) :
    a.value v = b.value v :=
  (p.toPath v).toEq

/-- Two generators are joined by a path only if they are the same generator. -/
theorem dpath_elem_iff (k i l j : Nat) :
    Nonempty (DPath (.elem k i) (.elem l j)) ↔ k = l ∧ i = j := by
  constructor
  · rintro ⟨p⟩
    have h := value_path (fun a b => if a = k ∧ b = i then 1 else 0) p
    by_cases hj : l = k ∧ j = i
    · exact ⟨hj.1.symm, hj.2.symm⟩
    · simp [DExpr.value, hj] at h
  · rintro ⟨rfl, rfl⟩
    exact ⟨.refl _⟩

/-- No generator is joined to a zero: the rules alone kill none of them. -/
theorem no_path_elem_zero (k i m : Nat) : ¬ Nonempty (DPath (.elem k i) (.zero m)) := by
  rintro ⟨p⟩
  have h := value_path (fun _ _ => 1) p
  simp [DExpr.value] at h

/-- No generator is joined to the unit. -/
theorem no_path_elem_one (k i : Nat) : ¬ Nonempty (DPath (.elem k i) .one) := by
  rintro ⟨p⟩
  have h := value_path (fun _ _ => 0) p
  simp [DExpr.value] at h

/-- A cut-off at grade `n`: an equivalence relation on terms that contains the rewriting and
identifies every generator above grade `n` with zero.  Since the rules kill no generator
(`no_path_elem_zero`), it has to add identifications.  The name comes from Postnikov
truncation, which this imitates on terms; it is not a Postnikov tower of a ring. -/
structure PostnikovData (n : Nat) where
  /-- The identifications made by the cut-off. -/
  rel : DExpr → DExpr → Prop
  /-- `rel` is an equivalence relation. -/
  equiv : Equivalence rel
  /-- Terms joined by a path are identified. -/
  of_path : ∀ {a b : DExpr}, DPath a b → rel a b
  /-- Generators above grade `n` are identified with zero. -/
  truncate : ∀ (k : Nat), n < k → ∀ i, rel (.elem k i) (.zero k)

/-- A cut-off at grade `n` is also one at grade `n + 1`. -/
def postnikov_coarsen (P : PostnikovData n) :
    PostnikovData (n + 1) where
  rel := P.rel
  equiv := P.equiv
  of_path := P.of_path
  truncate k hk i := P.truncate k (by omega) i

/-- The value that sends generators above grade `n` to zero and `elem k i` to `i`
otherwise. -/
def truncValue (n : Nat) : DExpr → Int :=
  DExpr.value fun k i => if n < k then 0 else i

/-- Every rewrite step preserves the truncated value. -/
theorem truncValue_step (n : Nat) {a b : DExpr} (s : DStep a b) :
    truncValue n a = truncValue n b :=
  value_step _ s

/-- Every path preserves the truncated value. -/
theorem truncValue_path (n : Nat) {a b : DExpr} (p : DPath a b) :
    truncValue n a = truncValue n b :=
  value_path _ p

/-- The cut-off that identifies terms with the same truncated value.  It forgets the grade of
the generators up to `n`: `elem k i` and `elem l i` have the same value. -/
def valuePostnikov (n : Nat) : PostnikovData n where
  rel a b := truncValue n a = truncValue n b
  equiv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
  of_path := truncValue_path n
  truncate k hk i := by simp [truncValue, DExpr.value, hk]

/-- The value cut-off keeps the generators of one grade `k ≤ n` apart. -/
theorem valuePostnikov_elem (n k i j : Nat) (hk : k ≤ n) :
    (valuePostnikov n).rel (.elem k i) (.elem k j) ↔ i = j := by
  simp only [valuePostnikov, truncValue, DExpr.value, Nat.not_lt.mpr hk, if_false]
  exact Int.ofNat_inj

/-! ## 11. Lengths of composites (bookkeeping only) -/

/-- Refl-trans preserves length. -/
theorem dpath_refl_trans_length (p : DPath a b) :
    (DPath.trans (.refl a) p).length = p.length := by
  simp [DPath.length]

/-- Trans-refl preserves length. -/
theorem dpath_trans_refl_length (p : DPath a b) :
    (DPath.trans p (.refl b)).length = p.length := by
  simp [DPath.length]

/-- Concat associativity on length. -/
theorem dpath_concat_assoc_length (p : DPath a b) (q : DPath b c) (r : DPath c d) :
    (DPath.concat (DPath.concat p q) r).length =
    (DPath.concat p (DPath.concat q r)).length := by
  simp [DPath.concat, DPath.length, Nat.add_assoc]

/-- Symm-symm preserves length. -/
theorem dpath_symm_symm_length (p : DPath a b) :
    (DPath.symm (.symm p)).length = p.length := rfl

/-! ## 12. Extended Composite Paths -/

/-- Chain map composition: f;g commutes with d, two-step. -/
noncomputable def chain_comp_two (j k : Nat) (a : DExpr) :
    DPath (.diff (.hom j (.hom k a)))
          (.hom (j + k) (.diff a)) :=
  .trans (chain_comp_diff j k a) (.step (.hom_comp j k (.diff a)))

/-- The image of the differential of a sum. -/
noncomputable def hom_diff_add (k : Nat) (a b : DExpr) :
    DPath (.hom k (.diff (.add a b)))
          (.add (.hom k (.diff a)) (.hom k (.diff b))) :=
  .trans (.congr_hom k (diff_add_path a b))
         (.step (.hom_add k (.diff a) (.diff b)))

/-- The differential of the image of zero is zero. -/
noncomputable def diff_hom_zero (k n : Nat) :
    DPath (.diff (.hom k (.zero n))) (.zero 0) :=
  .trans (.congr_diff (hom_zero_path k n)) (.step (.diff_zero n))

/-- Two negations cancel inside a morphism. -/
noncomputable def hom_neg_neg (k : Nat) (a : DExpr) :
    DPath (.hom k (.neg (.neg a))) (.hom k a) :=
  .congr_hom k (.step (.neg_neg a))

/-- A face map applied to the image of zero. -/
noncomputable def face_zero (n i k : Nat) :
    DPath (.face n i (.hom k (.zero n))) (.face n i (.zero n)) :=
  .congr_face n i (hom_zero_path k n)

/-- A composite of two morphisms on a sum. -/
noncomputable def hom_comp_add (j k : Nat) (a b : DExpr) :
    DPath (.hom j (.hom k (.add a b)))
          (.add (.hom (j + k) a) (.hom (j + k) b)) :=
  let p1 : DPath (.hom j (.hom k (.add a b))) (.hom j (.add (.hom k a) (.hom k b))) :=
    .congr_hom j (.step (.hom_add k a b))
  let p2 : DPath (.hom j (.add (.hom k a) (.hom k b)))
    (.add (.hom j (.hom k a)) (.hom j (.hom k b))) :=
    .step (.hom_add j (.hom k a) (.hom k b))
  let p3 : DPath (.add (.hom j (.hom k a)) (.hom j (.hom k b)))
    (.add (.hom (j + k) a) (.hom j (.hom k b))) :=
    DPath.congr_add_left (.step (.hom_comp j k a)) (.hom j (.hom k b))
  let p4 : DPath (.add (.hom (j + k) a) (.hom j (.hom k b)))
    (.add (.hom (j + k) a) (.hom (j + k) b)) :=
    DPath.congr_add_right (.hom (j + k) a) (.step (.hom_comp j k b))
  .trans p1 (.trans p2 (.trans p3 p4))

/-- The square of the differential is zero on an image. -/
noncomputable def diff_sq_hom (k : Nat) (a : DExpr) :
    DPath (.diff (.diff (.hom k a))) (.zero 0) :=
  .step (.diff_diff (.hom k a))

/-- Zero plus zero is zero. -/
noncomputable def zero_add_zero (n : Nat) :
    DPath (.add (.zero n) (.zero n)) (.zero n) :=
  .step (.zero_add n (.zero n))

end ComputationalPaths.Path.Geometry.DerivedAlgGeomDeep
