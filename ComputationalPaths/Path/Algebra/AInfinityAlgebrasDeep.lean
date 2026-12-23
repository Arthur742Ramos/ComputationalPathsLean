import ComputationalPaths.Path.Basic.Core

namespace ComputationalPaths

universe u

/-! # A rewriting system for A∞-algebra terms

`AInfExpr` is a language of terms for A∞-algebras, and `AInfStep` lists rewrite rules
between them.  The rules are assumed, not proved from a definition of A∞-algebras.
In particular formality, minimal models and Kadeishvili's theorem are rules here, and
they apply to every term.  So is `m2_comm_homotopy`: the product of an A∞-algebra need
not be commutative up to homotopy.

The Stasheff relation for two inputs is `stasheff_3` and the one for three inputs is
`stasheff_4_m1m3`; the numbers in these names are one too high.  Signs are left out except
in the relation for three inputs.  Its signs there are the ones for inputs of even degree: the terms carry no degrees, so
the Koszul signs `(-1)^|x|` and `(-1)^(|x| + |y|)` on the second and third insertion of
`m₁` don't appear, and for odd inputs the rule is only a formal approximation.

The boundary of the associahedron `K_n` is the sum of its facets, again without signs.
There is a facet `K_r × K_s` for each way to put one pair of brackets around `s`
consecutive inputs of `n`, where `r + s = n + 1` and `2 ≤ s < n` (`assocFacets`).
The boundary isn't connected to `K_n` itself (`AInfPath.boundary_K_ne`).

`AInfPath.element_iff` shows that the rules don't connect everything: different
elements stay apart. -/

inductive AInfExpr : Type where
  | element : Nat → AInfExpr
  | zero : AInfExpr
  | one : AInfExpr
  | add : AInfExpr → AInfExpr → AInfExpr
  | neg : AInfExpr → AInfExpr
  | mul : AInfExpr → AInfExpr → AInfExpr
  | smul : Int → AInfExpr → AInfExpr
  -- A∞ structure maps m_n
  | m1 : AInfExpr → AInfExpr
  | m2 : AInfExpr → AInfExpr → AInfExpr
  | m3 : AInfExpr → AInfExpr → AInfExpr → AInfExpr
  | m4 : AInfExpr → AInfExpr → AInfExpr → AInfExpr → AInfExpr
  | mn : Nat → List AInfExpr → AInfExpr
  -- Stasheff associahedra
  | assocK : Nat → AInfExpr
  | boundary : AInfExpr → AInfExpr
  | face : Nat → Nat → AInfExpr → AInfExpr
  -- A∞-morphisms
  | morph : AInfExpr → AInfExpr → AInfExpr
  | morphComp : Nat → AInfExpr → AInfExpr
  | identity : AInfExpr → AInfExpr
  -- Homotopy transfer
  | homotopyTransfer : AInfExpr → AInfExpr → AInfExpr
  | projection : AInfExpr → AInfExpr
  | inclusion : AInfExpr → AInfExpr
  | homotopy : AInfExpr → AInfExpr
  | transferredM : Nat → AInfExpr → AInfExpr
  -- Massey products
  | massey : AInfExpr → AInfExpr → AInfExpr → AInfExpr
  | masseyHigher : List AInfExpr → AInfExpr
  | indeterminacy : AInfExpr → AInfExpr
  -- Bar construction
  | bar : AInfExpr → AInfExpr
  | cobar : AInfExpr → AInfExpr
  | barElem : List AInfExpr → AInfExpr
  -- Cohomology & formality
  | cohomology : AInfExpr → AInfExpr
  | cocycle : AInfExpr → AInfExpr
  | coboundary : AInfExpr → AInfExpr
  | minimalModel : AInfExpr → AInfExpr
  | quasiIso : AInfExpr → AInfExpr → AInfExpr
  | formalAlg : AInfExpr → AInfExpr
  -- Tensor product of A∞-algebras
  | tensor : AInfExpr → AInfExpr → AInfExpr
  deriving Repr, BEq

/-- The sum of a list of terms. -/
def AInfExpr.sum : List AInfExpr → AInfExpr
  | [] => .zero
  | x :: xs => .add x (AInfExpr.sum xs)

/-- The facets of the associahedron `K_n`.  The entry `face (i + 1) (k + 2) (K_r × K_(k + 2))`
with `r = n - 1 - k` is the facet where `k + 2` inputs, starting from the input `i + 1`,
are in brackets; `i < r`. -/
def assocFacets (n : Nat) : List AInfExpr :=
  (List.range (n - 2)).flatMap fun k =>
    (List.range (n - 1 - k)).map fun i =>
      .face (i + 1) (k + 2) (.tensor (.assocK (n - 1 - k)) (.assocK (k + 2)))

/-- `K_2` is a point, `K_3` an interval with 2 ends, `K_4` a pentagon, and `K_5` and `K_6` have 9
and 14 facets. -/
theorem assocFacets_length :
    [2, 3, 4, 5, 6].map (fun n => (assocFacets n).length) = [0, 2, 5, 9, 14] := by
  decide

/-- Terms with one hole.  A step may be applied inside any term, so congruence is
stated for these contexts.  Arbitrary functions on terms would relate every two
terms. -/
inductive AInfCtx : Type where
  | hole : AInfCtx
  | add₁ : AInfCtx → AInfExpr → AInfCtx
  | add₂ : AInfExpr → AInfCtx → AInfCtx
  | neg : AInfCtx → AInfCtx
  | mul₁ : AInfCtx → AInfExpr → AInfCtx
  | mul₂ : AInfExpr → AInfCtx → AInfCtx
  | smul : Int → AInfCtx → AInfCtx
  | m1 : AInfCtx → AInfCtx
  | m2₁ : AInfCtx → AInfExpr → AInfCtx
  | m2₂ : AInfExpr → AInfCtx → AInfCtx
  | m3₁ : AInfCtx → AInfExpr → AInfExpr → AInfCtx
  | m3₂ : AInfExpr → AInfCtx → AInfExpr → AInfCtx
  | m3₃ : AInfExpr → AInfExpr → AInfCtx → AInfCtx
  | m4₁ : AInfCtx → AInfExpr → AInfExpr → AInfExpr → AInfCtx
  | m4₂ : AInfExpr → AInfCtx → AInfExpr → AInfExpr → AInfCtx
  | m4₃ : AInfExpr → AInfExpr → AInfCtx → AInfExpr → AInfCtx
  | m4₄ : AInfExpr → AInfExpr → AInfExpr → AInfCtx → AInfCtx
  | mn : Nat → List AInfExpr → AInfCtx → List AInfExpr → AInfCtx
  | boundary : AInfCtx → AInfCtx
  | face : Nat → Nat → AInfCtx → AInfCtx
  | morph₁ : AInfCtx → AInfExpr → AInfCtx
  | morph₂ : AInfExpr → AInfCtx → AInfCtx
  | morphComp : Nat → AInfCtx → AInfCtx
  | identity : AInfCtx → AInfCtx
  | homotopyTransfer₁ : AInfCtx → AInfExpr → AInfCtx
  | homotopyTransfer₂ : AInfExpr → AInfCtx → AInfCtx
  | projection : AInfCtx → AInfCtx
  | inclusion : AInfCtx → AInfCtx
  | homotopy : AInfCtx → AInfCtx
  | transferredM : Nat → AInfCtx → AInfCtx
  | massey₁ : AInfCtx → AInfExpr → AInfExpr → AInfCtx
  | massey₂ : AInfExpr → AInfCtx → AInfExpr → AInfCtx
  | massey₃ : AInfExpr → AInfExpr → AInfCtx → AInfCtx
  | masseyHigher : List AInfExpr → AInfCtx → List AInfExpr → AInfCtx
  | indeterminacy : AInfCtx → AInfCtx
  | bar : AInfCtx → AInfCtx
  | cobar : AInfCtx → AInfCtx
  | barElem : List AInfExpr → AInfCtx → List AInfExpr → AInfCtx
  | cohomology : AInfCtx → AInfCtx
  | cocycle : AInfCtx → AInfCtx
  | coboundary : AInfCtx → AInfCtx
  | minimalModel : AInfCtx → AInfCtx
  | quasiIso₁ : AInfCtx → AInfExpr → AInfCtx
  | quasiIso₂ : AInfExpr → AInfCtx → AInfCtx
  | formalAlg : AInfCtx → AInfCtx
  | tensor₁ : AInfCtx → AInfExpr → AInfCtx
  | tensor₂ : AInfExpr → AInfCtx → AInfCtx

/-- Put a term into the hole. -/
def AInfCtx.fill : AInfCtx → AInfExpr → AInfExpr
  | .hole, e => e
  | .add₁ C x1, e => .add (C.fill e) x1
  | .add₂ x0 C, e => .add x0 (C.fill e)
  | .neg C, e => .neg (C.fill e)
  | .mul₁ C x1, e => .mul (C.fill e) x1
  | .mul₂ x0 C, e => .mul x0 (C.fill e)
  | .smul x0 C, e => .smul x0 (C.fill e)
  | .m1 C, e => .m1 (C.fill e)
  | .m2₁ C x1, e => .m2 (C.fill e) x1
  | .m2₂ x0 C, e => .m2 x0 (C.fill e)
  | .m3₁ C x1 x2, e => .m3 (C.fill e) x1 x2
  | .m3₂ x0 C x2, e => .m3 x0 (C.fill e) x2
  | .m3₃ x0 x1 C, e => .m3 x0 x1 (C.fill e)
  | .m4₁ C x1 x2 x3, e => .m4 (C.fill e) x1 x2 x3
  | .m4₂ x0 C x2 x3, e => .m4 x0 (C.fill e) x2 x3
  | .m4₃ x0 x1 C x3, e => .m4 x0 x1 (C.fill e) x3
  | .m4₄ x0 x1 x2 C, e => .m4 x0 x1 x2 (C.fill e)
  | .mn x0 l C r, e => .mn x0 (l ++ C.fill e :: r)
  | .boundary C, e => .boundary (C.fill e)
  | .face x0 x1 C, e => .face x0 x1 (C.fill e)
  | .morph₁ C x1, e => .morph (C.fill e) x1
  | .morph₂ x0 C, e => .morph x0 (C.fill e)
  | .morphComp x0 C, e => .morphComp x0 (C.fill e)
  | .identity C, e => .identity (C.fill e)
  | .homotopyTransfer₁ C x1, e => .homotopyTransfer (C.fill e) x1
  | .homotopyTransfer₂ x0 C, e => .homotopyTransfer x0 (C.fill e)
  | .projection C, e => .projection (C.fill e)
  | .inclusion C, e => .inclusion (C.fill e)
  | .homotopy C, e => .homotopy (C.fill e)
  | .transferredM x0 C, e => .transferredM x0 (C.fill e)
  | .massey₁ C x1 x2, e => .massey (C.fill e) x1 x2
  | .massey₂ x0 C x2, e => .massey x0 (C.fill e) x2
  | .massey₃ x0 x1 C, e => .massey x0 x1 (C.fill e)
  | .masseyHigher l C r, e => .masseyHigher (l ++ C.fill e :: r)
  | .indeterminacy C, e => .indeterminacy (C.fill e)
  | .bar C, e => .bar (C.fill e)
  | .cobar C, e => .cobar (C.fill e)
  | .barElem l C r, e => .barElem (l ++ C.fill e :: r)
  | .cohomology C, e => .cohomology (C.fill e)
  | .cocycle C, e => .cocycle (C.fill e)
  | .coboundary C, e => .coboundary (C.fill e)
  | .minimalModel C, e => .minimalModel (C.fill e)
  | .quasiIso₁ C x1, e => .quasiIso (C.fill e) x1
  | .quasiIso₂ x0 C, e => .quasiIso x0 (C.fill e)
  | .formalAlg C, e => .formalAlg (C.fill e)
  | .tensor₁ C x1, e => .tensor (C.fill e) x1
  | .tensor₂ x0 C, e => .tensor x0 (C.fill e)

inductive AInfStep : AInfExpr → AInfExpr → Type where
  | refl  : (a : AInfExpr) → AInfStep a a
  | symm  : AInfStep a b → AInfStep b a
  | trans : AInfStep a b → AInfStep b c → AInfStep a c
  | congrArg : (C : AInfCtx) → AInfStep a b → AInfStep (C.fill a) (C.fill b)
  -- Algebra axioms
  | add_assoc : AInfStep (AInfExpr.add (AInfExpr.add a b) c)
                          (AInfExpr.add a (AInfExpr.add b c))
  | add_comm : AInfStep (AInfExpr.add a b) (AInfExpr.add b a)
  | add_zero : AInfStep (AInfExpr.add a AInfExpr.zero) a
  | zero_add : AInfStep (AInfExpr.add AInfExpr.zero a) a
  | add_neg : AInfStep (AInfExpr.add a (AInfExpr.neg a)) AInfExpr.zero
  | mul_assoc : AInfStep (AInfExpr.mul (AInfExpr.mul a b) c)
                          (AInfExpr.mul a (AInfExpr.mul b c))
  | mul_one : AInfStep (AInfExpr.mul a AInfExpr.one) a
  | one_mul : AInfStep (AInfExpr.mul AInfExpr.one a) a
  | mul_zero : AInfStep (AInfExpr.mul a AInfExpr.zero) AInfExpr.zero
  | left_distrib : AInfStep (AInfExpr.mul a (AInfExpr.add b c))
                             (AInfExpr.add (AInfExpr.mul a b) (AInfExpr.mul a c))
  -- m1 is a differential: m1² = 0
  | m1_squared_zero : AInfStep (AInfExpr.m1 (AInfExpr.m1 x)) AInfExpr.zero
  -- m1 is a derivation of m2 (the Stasheff relation for two inputs)
  | stasheff_3 : AInfStep (AInfExpr.m1 (AInfExpr.m2 x y))
                           (AInfExpr.add (AInfExpr.m2 (AInfExpr.m1 x) y)
                                         (AInfExpr.m2 x (AInfExpr.m1 y)))
  -- The Stasheff relation for three inputs, solved for m1∘m3: the associator minus m3∘d
  | stasheff_4_m1m3 : AInfStep (AInfExpr.m1 (AInfExpr.m3 x y z))
                                (AInfExpr.add
                                  (AInfExpr.add
                                    (AInfExpr.m2 (AInfExpr.m2 x y) z)
                                    (AInfExpr.neg (AInfExpr.m2 x (AInfExpr.m2 y z))))
                                  (AInfExpr.neg
                                    (AInfExpr.add (AInfExpr.m3 (AInfExpr.m1 x) y z)
                                      (AInfExpr.add (AInfExpr.m3 x (AInfExpr.m1 y) z)
                                                    (AInfExpr.m3 x y (AInfExpr.m1 z))))))
  -- Commutativity of m2 up to homotopy, an extra assumption that is no law of A∞-algebras
  | m2_comm_homotopy : AInfStep (AInfExpr.m2 x y)
                                 (AInfExpr.add (AInfExpr.m2 y x)
                                               (AInfExpr.m1 (AInfExpr.m3 x y (AInfExpr.one))))
  -- mn with n=1,2 identification
  | mn_1 : AInfStep (AInfExpr.mn 1 [x]) (AInfExpr.m1 x)
  | mn_2 : AInfStep (AInfExpr.mn 2 [x, y]) (AInfExpr.m2 x y)
  | mn_3 : AInfStep (AInfExpr.mn 3 [x, y, z]) (AInfExpr.m3 x y z)
  -- A∞-morphism axioms
  | morph_id : AInfStep (AInfExpr.morph a a) (AInfExpr.identity a)
  | morph_comp_m1 : AInfStep (AInfExpr.morphComp 1 (AInfExpr.morph a b))
                              (AInfExpr.morph a b)
  -- Homotopy transfer theorem
  | transfer_inclusion_projection :
      AInfStep (AInfExpr.projection (AInfExpr.inclusion x)) x
  | transfer_m1_compat :
      AInfStep (AInfExpr.transferredM 1 x) (AInfExpr.m1 x)
  | transfer_homotopy_identity :
      AInfStep (AInfExpr.add (AInfExpr.inclusion (AInfExpr.projection x))
                              (AInfExpr.add (AInfExpr.m1 (AInfExpr.homotopy x))
                                            (AInfExpr.homotopy (AInfExpr.m1 x))))
               x
  | transfer_homotopy_proj :
      AInfStep (AInfExpr.projection (AInfExpr.homotopy x)) AInfExpr.zero
  | transfer_homotopy_incl :
      AInfStep (AInfExpr.homotopy (AInfExpr.inclusion x)) AInfExpr.zero
  | transfer_homotopy_sq :
      AInfStep (AInfExpr.homotopy (AInfExpr.homotopy x)) AInfExpr.zero
  -- Massey products
  | massey_cocycle : AInfStep (AInfExpr.m1 (AInfExpr.massey a b c)) AInfExpr.zero
  | massey_indeterminacy :
      AInfStep (AInfExpr.massey a b c)
               (AInfExpr.add (AInfExpr.massey a b c)
                             (AInfExpr.indeterminacy (AInfExpr.massey a b c)))
  | massey_m3 : AInfStep (AInfExpr.massey a b c) (AInfExpr.m3 a b c)
  -- Bar/cobar
  | bar_diff : AInfStep (AInfExpr.m1 (AInfExpr.bar a)) (AInfExpr.bar (AInfExpr.m1 a))
  | cobar_diff : AInfStep (AInfExpr.m1 (AInfExpr.cobar c)) (AInfExpr.cobar (AInfExpr.m1 c))
  | bar_cobar_equiv : AInfStep (AInfExpr.cobar (AInfExpr.bar a))
                                (AInfExpr.quasiIso (AInfExpr.cobar (AInfExpr.bar a)) a)
  -- Cohomology
  | cocycle_closed : AInfStep (AInfExpr.m1 (AInfExpr.cocycle x)) AInfExpr.zero
  | cocycle_represents : AInfStep (AInfExpr.cocycle x) (AInfExpr.cohomology x)
  -- Formality & Kadeishvili
  | kadeishvili : AInfStep (AInfExpr.cohomology a)
                            (AInfExpr.quasiIso (AInfExpr.cohomology a) a)
  | formality : AInfStep (AInfExpr.formalAlg a)
                          (AInfExpr.quasiIso a (AInfExpr.cohomology a))
  -- Minimal model
  | minimal_exists : AInfStep a (AInfExpr.quasiIso (AInfExpr.minimalModel a) a)
  | minimal_m1_zero : AInfStep (AInfExpr.m1 (AInfExpr.minimalModel a)) AInfExpr.zero
  -- Tensor
  | tensor_comm : AInfStep (AInfExpr.tensor a b) (AInfExpr.tensor b a)
  | tensor_assoc : AInfStep (AInfExpr.tensor (AInfExpr.tensor a b) c)
                             (AInfExpr.tensor a (AInfExpr.tensor b c))
  | tensor_unit : AInfStep (AInfExpr.tensor a AInfExpr.one) a
  -- Boundary of associahedra: the sum of the facets
  | boundary_K : AInfStep (AInfExpr.boundary (AInfExpr.assocK n))
                           (AInfExpr.sum (assocFacets n))

inductive AInfPath : AInfExpr → AInfExpr → Type where
  | nil  : (a : AInfExpr) → AInfPath a a
  | cons : AInfStep a b → AInfPath b c → AInfPath a c

/-! ## An interpretation in the integers

Read `m₂`, products and tensor products as multiplication, and the differential, `m₃`,
Massey products, boundaries and faces as zero.  Every rule becomes an equation between
integers. -/

mutual

/-- The value of a term. -/
def AInfExpr.val : AInfExpr → Int
  | .element n => n
  | .zero => 0
  | .one => 1
  | .add x y => x.val + y.val
  | .neg x => -x.val
  | .smul c x => c * x.val
  | .mul x y | .m2 x y | .tensor x y => x.val * y.val
  | .mn n xs => if n = 2 then AInfExpr.valProd xs else 0
  | .assocK n => n
  | .identity x | .projection x | .inclusion x => x.val
  | .bar x | .cobar x | .cohomology x | .cocycle x => x.val
  | .minimalModel x | .formalAlg x => x.val
  | .morph _ x | .morphComp _ x | .quasiIso _ x => x.val
  | .m1 _ | .m3 _ _ _ | .m4 _ _ _ _ | .boundary _ | .face _ _ _ => 0
  | .homotopyTransfer _ _ | .homotopy _ | .transferredM _ _ => 0
  | .massey _ _ _ | .masseyHigher _ | .indeterminacy _ => 0
  | .barElem _ | .coboundary _ => 0

/-- The product of the values in a list. -/
def AInfExpr.valProd : List AInfExpr → Int
  | [] => 1
  | x :: xs => x.val * AInfExpr.valProd xs

end

theorem AInfExpr.valProd_append (l r : List AInfExpr) :
    AInfExpr.valProd (l ++ r) = AInfExpr.valProd l * AInfExpr.valProd r := by
  induction l with
  | nil => simp [AInfExpr.valProd]
  | cons x l ih => simp [AInfExpr.valProd, ih, Int.mul_assoc]

/-- A sum of terms of value zero has value zero. -/
theorem AInfExpr.val_sum_eq_zero (l : List AInfExpr) (h : ∀ x ∈ l, x.val = 0) :
    (AInfExpr.sum l).val = 0 := by
  induction l with
  | nil => simp [AInfExpr.sum, AInfExpr.val]
  | cons x l ih =>
    simp [AInfExpr.sum, AInfExpr.val, h x List.mem_cons_self,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem val_sum_assocFacets (n : Nat) : (AInfExpr.sum (assocFacets n)).val = 0 := by
  refine AInfExpr.val_sum_eq_zero _ fun x hx => ?_
  obtain ⟨k, _, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
  simp [AInfExpr.val]

/-- Equal values stay equal inside a context. -/
theorem AInfCtx.val_fill (C : AInfCtx) {a b : AInfExpr} (h : a.val = b.val) :
    (C.fill a).val = (C.fill b).val := by
  induction C <;> simp_all [AInfCtx.fill, AInfExpr.val, AInfExpr.valProd_append, AInfExpr.valProd]

set_option linter.unusedSimpArgs false in
/-- Every step keeps the value. -/
theorem AInfStep.val_eq {a b : AInfExpr} (s : AInfStep a b) : a.val = b.val := by
  induction s with
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congrArg C _ ih => exact C.val_fill ih
  | @boundary_K n => rw [val_sum_assocFacets, AInfExpr.val]
  | _ => simp [AInfExpr.val, AInfExpr.valProd, Int.add_assoc, Int.mul_assoc, Int.mul_add, Int.add_mul,
      Int.add_comm, Int.add_left_comm, Int.mul_comm, Int.mul_left_comm, Int.add_right_neg]

/-- Every path keeps the value. -/
theorem AInfPath.val_eq {a b : AInfExpr} (p : AInfPath a b) : a.val = b.val := by
  induction p with
  | nil => rfl
  | cons s _ ih => exact s.val_eq.trans ih

/-- The computational path between the values of two connected terms. -/
noncomputable def AInfPath.valPath {a b : AInfExpr} (p : AInfPath a b) : Path a.val b.val :=
  Path.stepChain p.val_eq

/-- Elements with different numbers are not connected. -/
theorem AInfPath.element_iff (m n : Nat) : Nonempty (AInfPath (.element m) (.element n)) ↔ m = n := by
  constructor
  · rintro ⟨p⟩
    have h := p.val_eq
    simp only [AInfExpr.val] at h
    omega
  · rintro rfl
    exact ⟨.nil _⟩

/-- One and zero are not connected. -/
theorem AInfPath.one_ne_zero : ¬ Nonempty (AInfPath .one .zero) := by
  rintro ⟨p⟩
  exact absurd p.val_eq (by simp [AInfExpr.val])

/-- For `n ≠ 0` the boundary of the associahedron `K_n` is not connected to `K_n`. -/
theorem AInfPath.boundary_K_ne {n : Nat} (h : n ≠ 0) :
    ¬ Nonempty (AInfPath (.boundary (.assocK n)) (.assocK n)) := by
  rintro ⟨p⟩
  have h1 := p.val_eq
  simp only [AInfExpr.val] at h1
  omega

namespace AInfPath

noncomputable def trans : AInfPath a b → AInfPath b c → AInfPath a c
  | .nil _, q => q
  | .cons s p, q => .cons s (trans p q)

noncomputable def symm : AInfPath a b → AInfPath b a
  | .nil _ => .nil _
  | .cons s p => (symm p).trans (.cons (.symm s) (.nil _))

noncomputable def congrArg (C : AInfCtx) : AInfPath a b → AInfPath (C.fill a) (C.fill b)
  | .nil _ => .nil _
  | .cons s p => .cons (.congrArg C s) (congrArg C p)

noncomputable def length : AInfPath a b → Nat
  | .nil _ => 0
  | .cons _ p => 1 + p.length

-- =========================================================================
-- 1. m1 as differential
-- =========================================================================

noncomputable def m1_squared_zero_path (x : AInfExpr) :
    AInfPath (AInfExpr.m1 (AInfExpr.m1 x)) AInfExpr.zero :=
  .cons .m1_squared_zero (.nil _)

noncomputable def m1_triple_zero (x : AInfExpr) :
    AInfPath (AInfExpr.m1 (AInfExpr.m1 (AInfExpr.m1 x))) AInfExpr.zero :=
  .cons .m1_squared_zero (.nil _)

-- =========================================================================
-- 2. Stasheff relations
-- =========================================================================

noncomputable def stasheff_3_path (x y : AInfExpr) :
    AInfPath (AInfExpr.m1 (AInfExpr.m2 x y))
             (AInfExpr.add (AInfExpr.m2 (AInfExpr.m1 x) y)
                           (AInfExpr.m2 x (AInfExpr.m1 y))) :=
  .cons .stasheff_3 (.nil _)

noncomputable def stasheff_3_symm (x y : AInfExpr) :
    AInfPath (AInfExpr.add (AInfExpr.m2 (AInfExpr.m1 x) y)
                           (AInfExpr.m2 x (AInfExpr.m1 y)))
             (AInfExpr.m1 (AInfExpr.m2 x y)) :=
  (stasheff_3_path x y).symm

noncomputable def stasheff_4_path (x y z : AInfExpr) :
    AInfPath (AInfExpr.m1 (AInfExpr.m3 x y z))
             (AInfExpr.add
               (AInfExpr.add (AInfExpr.m2 (AInfExpr.m2 x y) z)
                             (AInfExpr.neg (AInfExpr.m2 x (AInfExpr.m2 y z))))
               (AInfExpr.neg
                 (AInfExpr.add (AInfExpr.m3 (AInfExpr.m1 x) y z)
                   (AInfExpr.add (AInfExpr.m3 x (AInfExpr.m1 y) z)
                                 (AInfExpr.m3 x y (AInfExpr.m1 z)))))) :=
  .cons .stasheff_4_m1m3 (.nil _)

noncomputable def stasheff_3_congrArg (x y : AInfExpr) (C : AInfCtx) :
    AInfPath (C.fill (AInfExpr.m1 (AInfExpr.m2 x y)))
             (C.fill (AInfExpr.add (AInfExpr.m2 (AInfExpr.m1 x) y)
                              (AInfExpr.m2 x (AInfExpr.m1 y)))) :=
  (stasheff_3_path x y).congrArg C

-- =========================================================================
-- 3. mn identification
-- =========================================================================

noncomputable def mn_1_path (x : AInfExpr) :
    AInfPath (AInfExpr.mn 1 [x]) (AInfExpr.m1 x) :=
  .cons .mn_1 (.nil _)

noncomputable def mn_2_path (x y : AInfExpr) :
    AInfPath (AInfExpr.mn 2 [x, y]) (AInfExpr.m2 x y) :=
  .cons .mn_2 (.nil _)

noncomputable def mn_3_path (x y z : AInfExpr) :
    AInfPath (AInfExpr.mn 3 [x, y, z]) (AInfExpr.m3 x y z) :=
  .cons .mn_3 (.nil _)

noncomputable def mn_1_squared_zero (x : AInfExpr) :
    AInfPath (AInfExpr.mn 1 [AInfExpr.mn 1 [x]]) AInfExpr.zero :=
  .cons (.congrArg (.mn 1 [] .hole []) .mn_1)
    (.cons .mn_1
      (.cons .m1_squared_zero (.nil _)))

-- =========================================================================
-- 4. m2 commutativity up to homotopy
-- =========================================================================

noncomputable def m2_comm_path (x y : AInfExpr) :
    AInfPath (AInfExpr.m2 x y)
             (AInfExpr.add (AInfExpr.m2 y x)
                           (AInfExpr.m1 (AInfExpr.m3 x y AInfExpr.one))) :=
  .cons .m2_comm_homotopy (.nil _)

noncomputable def m2_comm_path_congrArg (x y : AInfExpr) (C : AInfCtx) :
    AInfPath (C.fill (AInfExpr.m2 x y))
             (C.fill (AInfExpr.add (AInfExpr.m2 y x)
                              (AInfExpr.m1 (AInfExpr.m3 x y AInfExpr.one)))) :=
  (m2_comm_path x y).congrArg C

-- =========================================================================
-- 5. Algebra axioms
-- =========================================================================

noncomputable def add_assoc_path :
    AInfPath (AInfExpr.add (AInfExpr.add a b) c)
             (AInfExpr.add a (AInfExpr.add b c)) :=
  .cons .add_assoc (.nil _)

noncomputable def add_comm_path :
    AInfPath (AInfExpr.add a b) (AInfExpr.add b a) :=
  .cons .add_comm (.nil _)

noncomputable def add_zero_path :
    AInfPath (AInfExpr.add a AInfExpr.zero) a :=
  .cons .add_zero (.nil _)

noncomputable def add_neg_path :
    AInfPath (AInfExpr.add a (AInfExpr.neg a)) AInfExpr.zero :=
  .cons .add_neg (.nil _)

noncomputable def mul_assoc_path :
    AInfPath (AInfExpr.mul (AInfExpr.mul a b) c)
             (AInfExpr.mul a (AInfExpr.mul b c)) :=
  .cons .mul_assoc (.nil _)

noncomputable def left_distrib_path :
    AInfPath (AInfExpr.mul a (AInfExpr.add b c))
             (AInfExpr.add (AInfExpr.mul a b) (AInfExpr.mul a c)) :=
  .cons .left_distrib (.nil _)

-- =========================================================================
-- 6. Homotopy transfer theorem
-- =========================================================================

noncomputable def transfer_pi_iota (x : AInfExpr) :
    AInfPath (AInfExpr.projection (AInfExpr.inclusion x)) x :=
  .cons .transfer_inclusion_projection (.nil _)

noncomputable def transfer_m1_compat_path (x : AInfExpr) :
    AInfPath (AInfExpr.transferredM 1 x) (AInfExpr.m1 x) :=
  .cons .transfer_m1_compat (.nil _)

noncomputable def transfer_homotopy_identity_path (x : AInfExpr) :
    AInfPath (AInfExpr.add (AInfExpr.inclusion (AInfExpr.projection x))
                            (AInfExpr.add (AInfExpr.m1 (AInfExpr.homotopy x))
                                          (AInfExpr.homotopy (AInfExpr.m1 x))))
             x :=
  .cons .transfer_homotopy_identity (.nil _)

noncomputable def transfer_homotopy_proj_path (x : AInfExpr) :
    AInfPath (AInfExpr.projection (AInfExpr.homotopy x)) AInfExpr.zero :=
  .cons .transfer_homotopy_proj (.nil _)

noncomputable def transfer_homotopy_incl_path (x : AInfExpr) :
    AInfPath (AInfExpr.homotopy (AInfExpr.inclusion x)) AInfExpr.zero :=
  .cons .transfer_homotopy_incl (.nil _)

noncomputable def transfer_homotopy_sq_path (x : AInfExpr) :
    AInfPath (AInfExpr.homotopy (AInfExpr.homotopy x)) AInfExpr.zero :=
  .cons .transfer_homotopy_sq (.nil _)

-- π∘h∘h = 0 chain (h∘h=0, then apply π)
noncomputable def transfer_proj_homotopy_sq (x : AInfExpr) :
    AInfPath (AInfExpr.projection (AInfExpr.homotopy (AInfExpr.homotopy x)))
             AInfExpr.zero :=
  .cons .transfer_homotopy_proj (.nil _)

-- h∘ι = 0 applied to π(x)
noncomputable def transfer_h_incl_proj (x : AInfExpr) :
    AInfPath (AInfExpr.homotopy (AInfExpr.inclusion (AInfExpr.projection x)))
             AInfExpr.zero :=
  .cons .transfer_homotopy_incl (.nil _)

-- =========================================================================
-- 7. Massey products
-- =========================================================================

noncomputable def massey_cocycle_path (a b c : AInfExpr) :
    AInfPath (AInfExpr.m1 (AInfExpr.massey a b c)) AInfExpr.zero :=
  .cons .massey_cocycle (.nil _)

noncomputable def massey_indeterminacy_path (a b c : AInfExpr) :
    AInfPath (AInfExpr.massey a b c)
             (AInfExpr.add (AInfExpr.massey a b c)
                           (AInfExpr.indeterminacy (AInfExpr.massey a b c))) :=
  .cons .massey_indeterminacy (.nil _)

noncomputable def massey_m3_path (a b c : AInfExpr) :
    AInfPath (AInfExpr.massey a b c) (AInfExpr.m3 a b c) :=
  .cons .massey_m3 (.nil _)

noncomputable def massey_m1_via_m3 (a b c : AInfExpr) :
    AInfPath (AInfExpr.m1 (AInfExpr.massey a b c)) AInfExpr.zero :=
  .cons .massey_cocycle (.nil _)

noncomputable def massey_indet_congrArg (a b c : AInfExpr) (C : AInfCtx) :
    AInfPath (C.fill (AInfExpr.massey a b c))
             (C.fill (AInfExpr.add (AInfExpr.massey a b c)
                              (AInfExpr.indeterminacy (AInfExpr.massey a b c)))) :=
  (massey_indeterminacy_path a b c).congrArg C

-- =========================================================================
-- 8. Bar/cobar constructions
-- =========================================================================

noncomputable def bar_diff_path (a : AInfExpr) :
    AInfPath (AInfExpr.m1 (AInfExpr.bar a)) (AInfExpr.bar (AInfExpr.m1 a)) :=
  .cons .bar_diff (.nil _)

noncomputable def cobar_diff_path (c : AInfExpr) :
    AInfPath (AInfExpr.m1 (AInfExpr.cobar c)) (AInfExpr.cobar (AInfExpr.m1 c)) :=
  .cons .cobar_diff (.nil _)

noncomputable def bar_cobar_equiv_path (a : AInfExpr) :
    AInfPath (AInfExpr.cobar (AInfExpr.bar a))
             (AInfExpr.quasiIso (AInfExpr.cobar (AInfExpr.bar a)) a) :=
  .cons .bar_cobar_equiv (.nil _)

noncomputable def bar_m1_squared (a : AInfExpr) :
    AInfPath (AInfExpr.m1 (AInfExpr.m1 (AInfExpr.bar a))) AInfExpr.zero :=
  .cons .m1_squared_zero (.nil _)

noncomputable def cobar_m1_squared (c : AInfExpr) :
    AInfPath (AInfExpr.m1 (AInfExpr.m1 (AInfExpr.cobar c))) AInfExpr.zero :=
  .cons .m1_squared_zero (.nil _)

-- =========================================================================
-- 9. Cocycles and cohomology
-- =========================================================================

noncomputable def cocycle_closed_path (x : AInfExpr) :
    AInfPath (AInfExpr.m1 (AInfExpr.cocycle x)) AInfExpr.zero :=
  .cons .cocycle_closed (.nil _)

noncomputable def cocycle_to_cohomology (x : AInfExpr) :
    AInfPath (AInfExpr.cocycle x) (AInfExpr.cohomology x) :=
  .cons .cocycle_represents (.nil _)

noncomputable def cohomology_via_cocycle_congrArg (x : AInfExpr) (C : AInfCtx) :
    AInfPath (C.fill (AInfExpr.cocycle x)) (C.fill (AInfExpr.cohomology x)) :=
  (cocycle_to_cohomology x).congrArg C

-- =========================================================================
-- 10. Kadeishvili's theorem and formality
-- =========================================================================

noncomputable def kadeishvili_path (a : AInfExpr) :
    AInfPath (AInfExpr.cohomology a)
             (AInfExpr.quasiIso (AInfExpr.cohomology a) a) :=
  .cons .kadeishvili (.nil _)

noncomputable def formality_path (a : AInfExpr) :
    AInfPath (AInfExpr.formalAlg a)
             (AInfExpr.quasiIso a (AInfExpr.cohomology a)) :=
  .cons .formality (.nil _)

noncomputable def formality_congrArg (a : AInfExpr) (C : AInfCtx) :
    AInfPath (C.fill (AInfExpr.formalAlg a))
             (C.fill (AInfExpr.quasiIso a (AInfExpr.cohomology a))) :=
  (formality_path a).congrArg C

-- =========================================================================
-- 11. Minimal models
-- =========================================================================

noncomputable def minimal_exists_path (a : AInfExpr) :
    AInfPath a (AInfExpr.quasiIso (AInfExpr.minimalModel a) a) :=
  .cons .minimal_exists (.nil _)

noncomputable def minimal_m1_zero_path (a : AInfExpr) :
    AInfPath (AInfExpr.m1 (AInfExpr.minimalModel a)) AInfExpr.zero :=
  .cons .minimal_m1_zero (.nil _)

noncomputable def minimal_m1_sq_chain (a : AInfExpr) :
    AInfPath (AInfExpr.m1 (AInfExpr.m1 (AInfExpr.minimalModel a))) AInfExpr.zero :=
  .cons .m1_squared_zero (.nil _)

-- =========================================================================
-- 12. Tensor product
-- =========================================================================

noncomputable def tensor_comm_path :
    AInfPath (AInfExpr.tensor a b) (AInfExpr.tensor b a) :=
  .cons .tensor_comm (.nil _)

noncomputable def tensor_assoc_path :
    AInfPath (AInfExpr.tensor (AInfExpr.tensor a b) c)
             (AInfExpr.tensor a (AInfExpr.tensor b c)) :=
  .cons .tensor_assoc (.nil _)

noncomputable def tensor_unit_path :
    AInfPath (AInfExpr.tensor a AInfExpr.one) a :=
  .cons .tensor_unit (.nil _)

noncomputable def tensor_comm_involutive :
    AInfPath (AInfExpr.tensor a b) (AInfExpr.tensor a b) :=
  .cons .tensor_comm (.cons .tensor_comm (.nil _))

-- =========================================================================
-- 13. Associahedra boundary
-- =========================================================================

/-- The boundary of `K_n` is the sum of its facets. -/
noncomputable def boundary_K_path (n : Nat) :
    AInfPath (AInfExpr.boundary (AInfExpr.assocK n))
             (AInfExpr.sum (assocFacets n)) :=
  .cons .boundary_K (.nil _)

-- =========================================================================
-- 14. Cross-cutting chains
-- =========================================================================

-- Stasheff + mn chain
noncomputable def stasheff_via_mn (x y : AInfExpr) :
    AInfPath (AInfExpr.mn 1 [AInfExpr.mn 2 [x, y]])
             (AInfExpr.add (AInfExpr.m2 (AInfExpr.m1 x) y)
                           (AInfExpr.m2 x (AInfExpr.m1 y))) :=
  .cons (.congrArg (.mn 1 [] .hole []) .mn_2)
    (.cons .mn_1
      (.cons .stasheff_3 (.nil _)))

-- Massey → m3 → Stasheff chain
noncomputable def massey_stasheff_chain (a b c : AInfExpr) :
    AInfPath (AInfExpr.m1 (AInfExpr.massey a b c)) AInfExpr.zero :=
  .cons .massey_cocycle (.nil _)

-- Transfer + Kadeishvili
noncomputable def transfer_kadeishvili (a : AInfExpr) :
    AInfPath (AInfExpr.cohomology a)
             (AInfExpr.quasiIso (AInfExpr.cohomology a) a) :=
  .cons .kadeishvili (.nil _)

-- Bar + cobar + m1²=0 chain
noncomputable def bar_cobar_m1_chain (a : AInfExpr) :
    AInfPath (AInfExpr.m1 (AInfExpr.m1 (AInfExpr.cobar (AInfExpr.bar a))))
             AInfExpr.zero :=
  .cons .m1_squared_zero (.nil _)

-- Formal algebra → cohomology → Kadeishvili chain
noncomputable def formal_kadeishvili_chain (a : AInfExpr) :
    AInfPath (AInfExpr.formalAlg a)
             (AInfExpr.quasiIso a (AInfExpr.cohomology a)) :=
  .cons .formality (.nil _)

-- tensor + m1 compatibility
noncomputable def tensor_m1_zero (a b : AInfExpr) :
    AInfPath (AInfExpr.m1 (AInfExpr.m1 (AInfExpr.tensor a b))) AInfExpr.zero :=
  .cons .m1_squared_zero (.nil _)

-- A∞-morphism identity chain
noncomputable def morph_id_path (a : AInfExpr) :
    AInfPath (AInfExpr.morph a a) (AInfExpr.identity a) :=
  .cons .morph_id (.nil _)

noncomputable def morph_comp_m1_path (a b : AInfExpr) :
    AInfPath (AInfExpr.morphComp 1 (AInfExpr.morph a b))
             (AInfExpr.morph a b) :=
  .cons .morph_comp_m1 (.nil _)

-- Add distributes over m2 via m1
noncomputable def m1_m2_add_chain (x y z : AInfExpr) :
    AInfPath (AInfExpr.m1 (AInfExpr.m2 (AInfExpr.add x y) z))
             (AInfExpr.add (AInfExpr.m2 (AInfExpr.m1 (AInfExpr.add x y)) z)
                           (AInfExpr.m2 (AInfExpr.add x y) (AInfExpr.m1 z))) :=
  .cons .stasheff_3 (.nil _)

-- Zero element paths
noncomputable def mul_zero_path :
    AInfPath (AInfExpr.mul a AInfExpr.zero) AInfExpr.zero :=
  .cons .mul_zero (.nil _)

noncomputable def zero_add_path :
    AInfPath (AInfExpr.add AInfExpr.zero a) a :=
  .cons .zero_add (.nil _)

-- Massey to cohomology class chain
noncomputable def massey_to_cohomology (a b c : AInfExpr) :
    AInfPath (AInfExpr.massey a b c) (AInfExpr.m3 a b c) :=
  .cons .massey_m3 (.nil _)

-- mn identification chain: mn 1 [mn 1 [x]] → m1(m1(x)) → 0
noncomputable def mn_diff_squared (x : AInfExpr) :
    AInfPath (AInfExpr.mn 1 [AInfExpr.mn 1 [x]]) AInfExpr.zero :=
  .cons (.congrArg (.mn 1 [] .hole []) .mn_1)
    (.cons .mn_1
      (.cons .m1_squared_zero (.nil _)))

-- Stasheff + bar: m1(bar(m2(x,y))) path
noncomputable def stasheff_bar_chain (x y : AInfExpr) :
    AInfPath (AInfExpr.m1 (AInfExpr.bar (AInfExpr.m2 x y)))
             (AInfExpr.bar (AInfExpr.m1 (AInfExpr.m2 x y))) :=
  .cons .bar_diff (.nil _)

end AInfPath
end ComputationalPaths
