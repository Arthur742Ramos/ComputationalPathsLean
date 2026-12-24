/-
# Rewriting of commutative ring expressions

`RExpr` has terms for sums, products, negatives and powers, `RStep` lists the laws of
commutative rings as rewrite rules, and `RPath` is the congruence that they generate.
Integer literals have no rules, so they behave like variables.

In spite of the name of the file, no modulus occurs, and there is no modular arithmetic.
Some paths are the algebra that is used for well-known theorems, with the number theory as a
hypothesis:

- Fermat and Euler: `fermatStep` and `eulerStep` are the law `a^(m+n) = a^m · a^n`.
  `eulerSimplify` and `eulerDouble` assume a path from `a^φ` to 1, and `fermatToOne` assumes one
  from `a^p` to `a`. Neither theorem is proved. For `φ = 0` and for `p = 1` the paths are
  `powZero` and `powOne`. For `φ ≥ 1` and `p ≥ 2` the rules alone give such a path only for
  special `a`, such as 1.
- Chinese remainder theorem: `crtFactor` is distributivity, and the other paths named after
  the theorem assume that `t² + s²` rewrites to 1.
- Ideals: the paths of section 9 are congruence rules.
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Rewriting of commutative ring expressions

`RExpr` has sums, products, negatives and powers, `RStep` lists ring laws as rules, and
`RPath` is the congruence they generate. No modulus occurs, and the theorems of Fermat,
Euler and the Chinese remainder theorem are not proved; paths named after them are laws of
exponents and distributivity, some under an assumed path.

* `RStep.eval_eq`, `RPath.evalPath`: the rules preserve evaluation in `Int`.
* `RPath.zero_ne_one`: `0` and `1` are not connected.
-/

namespace ComputationalPaths.Path.Algebra.ModularDeep

universe u

-- ============================================================
-- § 1. Ring expression language
-- ============================================================

/-- Symbolic ring expressions. -/
inductive RExpr : Type where
  | zero : RExpr
  | one : RExpr
  | lit : Int → RExpr
  | add : RExpr → RExpr → RExpr
  | mul : RExpr → RExpr → RExpr
  | neg : RExpr → RExpr
  | pow : RExpr → Nat → RExpr
  deriving DecidableEq, Repr

-- Notation for readability
local notation "𝟎" => RExpr.zero
local notation "𝟏" => RExpr.one

-- ============================================================
-- § 2. Single rewrite steps (ring axioms)
-- ============================================================

/-- Elementary ring rewrite steps. -/
inductive RStep : RExpr → RExpr → Type where
  -- Additive group
  | addComm (a b : RExpr) : RStep (a.add b) (b.add a)
  | addAssoc (a b c : RExpr) : RStep ((a.add b).add c) (a.add (b.add c))
  | addZeroR (a : RExpr) : RStep (a.add 𝟎) a
  | addZeroL (a : RExpr) : RStep (𝟎.add a) a
  | addNegR (a : RExpr) : RStep (a.add (a.neg)) 𝟎
  | addNegL (a : RExpr) : RStep ((a.neg).add a) 𝟎
  | negNeg (a : RExpr) : RStep (a.neg.neg) a
  | negZero : RStep (RExpr.neg 𝟎) 𝟎
  -- Multiplicative monoid
  | mulComm (a b : RExpr) : RStep (a.mul b) (b.mul a)
  | mulAssoc (a b c : RExpr) : RStep ((a.mul b).mul c) (a.mul (b.mul c))
  | mulOneR (a : RExpr) : RStep (a.mul 𝟏) a
  | mulOneL (a : RExpr) : RStep (𝟏.mul a) a
  | mulZeroR (a : RExpr) : RStep (a.mul 𝟎) 𝟎
  | mulZeroL (a : RExpr) : RStep (𝟎.mul a) 𝟎
  -- Distributivity
  | distL (a b c : RExpr) : RStep (a.mul (b.add c)) ((a.mul b).add (a.mul c))
  | distR (a b c : RExpr) : RStep ((a.add b).mul c) ((a.mul c).add (b.mul c))
  -- Negation
  | negDist (a b : RExpr) : RStep ((a.add b).neg) ((a.neg).add (b.neg))
  | mulNegR (a b : RExpr) : RStep (a.mul (b.neg)) ((a.mul b).neg)
  | mulNegL (a b : RExpr) : RStep ((a.neg).mul b) ((a.mul b).neg)
  -- Exponentiation
  | powZero (a : RExpr) : RStep (RExpr.pow a 0) 𝟏
  | powOne (a : RExpr) : RStep (RExpr.pow a 1) a
  | powSucc (a : RExpr) (n : Nat) : RStep (RExpr.pow a (n+1)) (a.mul (RExpr.pow a n))
  | powAdd (a : RExpr) (m n : Nat) :
      RStep (RExpr.pow a (m + n)) ((RExpr.pow a m).mul (RExpr.pow a n))

-- ============================================================
-- § 3. Paths: reflexive-transitive-symmetric congruence closure
-- ============================================================

/-- Paths in the ring rewriting system. -/
inductive RPath : RExpr → RExpr → Type where
  | refl (a : RExpr) : RPath a a
  | step {a b : RExpr} : RStep a b → RPath a b
  | trans {a b c : RExpr} : RPath a b → RPath b c → RPath a c
  | symm {a b : RExpr} : RPath a b → RPath b a
  | congrAdd {a a' b b' : RExpr} :
      RPath a a' → RPath b b' → RPath (a.add b) (a'.add b')
  | congrMul {a a' b b' : RExpr} :
      RPath a a' → RPath b b' → RPath (a.mul b) (a'.mul b')
  | congrNeg {a a' : RExpr} : RPath a a' → RPath (a.neg) (a'.neg)
  | congrPow {a a' : RExpr} (n : Nat) : RPath a a' → RPath (RExpr.pow a n) (RExpr.pow a' n)

namespace RPath

-- ============================================================
-- § 4. Basic ring identities (theorems 1–12)
-- ============================================================

/-- 1. Addition is commutative -/
noncomputable def addComm (a b : RExpr) : RPath (a.add b) (b.add a) :=
  step (.addComm a b)

/-- 2. Addition is associative -/
noncomputable def addAssoc (a b c : RExpr) : RPath ((a.add b).add c) (a.add (b.add c)) :=
  step (.addAssoc a b c)

/-- 3. Right additive identity -/
noncomputable def addZeroR (a : RExpr) : RPath (a.add 𝟎) a :=
  step (.addZeroR a)

/-- 4. Left additive identity via comm -/
noncomputable def addZeroL' (a : RExpr) : RPath (𝟎.add a) a :=
  trans (addComm 𝟎 a) (addZeroR a)

/-- 5. Right inverse -/
noncomputable def addNegR (a : RExpr) : RPath (a.add (a.neg)) 𝟎 :=
  step (.addNegR a)

/-- 6. Multiplication is commutative -/
noncomputable def mulComm (a b : RExpr) : RPath (a.mul b) (b.mul a) :=
  step (.mulComm a b)

/-- 7. Multiplication is associative -/
noncomputable def mulAssoc (a b c : RExpr) : RPath ((a.mul b).mul c) (a.mul (b.mul c)) :=
  step (.mulAssoc a b c)

/-- 8. Right multiplicative identity -/
noncomputable def mulOneR (a : RExpr) : RPath (a.mul 𝟏) a :=
  step (.mulOneR a)

/-- 9. Left multiplicative identity -/
noncomputable def mulOneL (a : RExpr) : RPath (𝟏.mul a) a :=
  step (.mulOneL a)

/-- 10. Left multiplicative identity via comm -/
noncomputable def mulOneL' (a : RExpr) : RPath (𝟏.mul a) a :=
  trans (mulComm 𝟏 a) (mulOneR a)

/-- 11. Zero absorbs right -/
noncomputable def mulZeroR (a : RExpr) : RPath (a.mul 𝟎) 𝟎 :=
  step (.mulZeroR a)

/-- 12. Zero absorbs left -/
noncomputable def mulZeroL (a : RExpr) : RPath (𝟎.mul a) 𝟎 :=
  step (.mulZeroL a)

-- ============================================================
-- § 5. Distributivity and negative (theorems 13–20)
-- ============================================================

/-- 13. Left distributivity -/
noncomputable def distL (a b c : RExpr) : RPath (a.mul (b.add c)) ((a.mul b).add (a.mul c)) :=
  step (.distL a b c)

/-- 14. Right distributivity -/
noncomputable def distR (a b c : RExpr) : RPath ((a.add b).mul c) ((a.mul c).add (b.mul c)) :=
  step (.distR a b c)

/-- 15. Right dist via comm + left dist + comm (5-step) -/
noncomputable def distR' (a b c : RExpr) :
    RPath ((a.add b).mul c) ((a.mul c).add (b.mul c)) :=
  trans (mulComm (a.add b) c)
    (trans (distL c a b)
      (congrAdd (mulComm c a) (mulComm c b)))

/-- 16. Double negation elimination -/
noncomputable def negNeg (a : RExpr) : RPath (a.neg.neg) a :=
  step (.negNeg a)

/-- 17. Negation distributes over addition -/
noncomputable def negDist (a b : RExpr) : RPath ((a.add b).neg) ((a.neg).add (b.neg)) :=
  step (.negDist a b)

/-- 18. a * (-b) = -(a*b) -/
noncomputable def mulNegR (a b : RExpr) : RPath (a.mul (b.neg)) ((a.mul b).neg) :=
  step (.mulNegR a b)

/-- 19. (-a) * b = -(a*b) -/
noncomputable def mulNegL (a b : RExpr) : RPath ((a.neg).mul b) ((a.mul b).neg) :=
  step (.mulNegL a b)

/-- 20. (-a)*(-b) → -(a*(-b)) → -(-(a*b)) → a*b (3-step) -/
noncomputable def mulNegNeg (a b : RExpr) :
    RPath ((a.neg).mul (b.neg)) (a.mul b) :=
  trans (mulNegL a (b.neg))
    (trans (congrNeg (mulNegR a b))
      (negNeg (a.mul b)))

-- ============================================================
-- § 6. Exponentiation (theorems 21–28)
-- ============================================================

/-- 21. a^0 = 1 -/
noncomputable def powZero (a : RExpr) : RPath (RExpr.pow a 0) 𝟏 :=
  step (.powZero a)

/-- 22. a^1 = a -/
noncomputable def powOne (a : RExpr) : RPath (RExpr.pow a 1) a :=
  step (.powOne a)

/-- 23. a^(n+1) = a * a^n -/
noncomputable def powSucc (a : RExpr) (n : Nat) : RPath (RExpr.pow a (n+1)) (a.mul (RExpr.pow a n)) :=
  step (.powSucc a n)

/-- 24. a^(m+n) = a^m * a^n -/
noncomputable def powAdd (a : RExpr) (m n : Nat) :
    RPath (RExpr.pow a (m+n)) ((RExpr.pow a m).mul (RExpr.pow a n)) :=
  step (.powAdd a m n)

/-- 25. a^2 = a * a (2-step) -/
noncomputable def powTwo (a : RExpr) : RPath (RExpr.pow a 2) (a.mul a) :=
  trans (powSucc a 1) (congrMul (refl a) (powOne a))

/-- 26. a^3 = a * (a * a) (3-step) -/
noncomputable def powThree (a : RExpr) : RPath (RExpr.pow a 3) (a.mul (a.mul a)) :=
  trans (powSucc a 2) (congrMul (refl a) (powTwo a))

/-- 27. a^(2+1) = a^2 * a^1 → (a*a) * a (3-step) -/
noncomputable def powTwoPlusOne (a : RExpr) :
    RPath (RExpr.pow a 3) ((RExpr.pow a 2).mul (RExpr.pow a 1)) :=
  step (.powAdd a 2 1)

/-- 28. 1^n = 1: via pow expansion (base case) -/
noncomputable def powOneBase : RPath (RExpr.pow 𝟏 0) 𝟏 :=
  powZero 𝟏

-- ============================================================
-- § 7. Powers as in the theorems of Fermat and Euler (29–34)
-- ============================================================

/-- 29. The law of exponents `a^(p + pk) → a^p * a^pk`, for any exponents. It says nothing about
    primes. -/
noncomputable def fermatStep (a : RExpr) (p pk : Nat) :
    RPath (RExpr.pow a (p + pk)) ((RExpr.pow a p).mul (RExpr.pow a pk)) :=
  powAdd a p pk

/-- 30. The law of exponents `a^(φ + r) → a^φ * a^r`, for any exponents. It is used for
    `eulerSimplify`. -/
noncomputable def eulerStep (a : RExpr) (phi r : Nat) :
    RPath (RExpr.pow a (phi + r)) ((RExpr.pow a phi).mul (RExpr.pow a r)) :=
  powAdd a phi r

/-- 31. If `a^φ` rewrites to 1, then
    `a^(φ+r) → a^φ * a^r → 1 * a^r → a^r` (3-step) -/
noncomputable def eulerSimplify (a : RExpr) (phi r : Nat) (hphi : RPath (RExpr.pow a phi) 𝟏) :
    RPath (RExpr.pow a (phi + r)) (RExpr.pow a r) :=
  trans (eulerStep a phi r)
    (trans (congrMul hphi (refl (RExpr.pow a r)))
      (mulOneL (RExpr.pow a r)))

/-- 32. If `a^φ` rewrites to 1, then `a^(2φ+r) → a^r` -/
noncomputable def eulerDouble (a : RExpr) (phi r : Nat) (hphi : RPath (RExpr.pow a phi) 𝟏) :
    RPath (RExpr.pow a (phi + phi + r)) (RExpr.pow a r) :=
  have h1 : phi + phi + r = phi + (phi + r) := by omega
  -- We need: RExpr.pow a (phi + phi + r) = RExpr.pow a (phi + (phi + r))
  -- Since h1 is a proof that the nat indices are equal, the types are definitionally equal
  -- We use Nat.add_assoc directly
  trans (by rw [h1]; exact eulerStep a phi (phi + r))
    (trans (congrMul hphi (refl (RExpr.pow a (phi + r))))
      (trans (mulOneL (RExpr.pow a (phi + r)))
        (eulerSimplify a phi r hphi)))

/-- 33. If `a^p` rewrites to `a`, then `a^p → a → a^1`, the last step backwards along `powOne` -/
noncomputable def fermatToOne (a : RExpr) (p : Nat) (hferm : RPath (RExpr.pow a p) a) :
    RPath (RExpr.pow a p) (RExpr.pow a 1) :=
  trans hferm (symm (powOne a))

/-- 34. Power of product: distribute via comm + assoc
    (a*b)^2 → (a*b)*(a*b) (via powTwo) -/
noncomputable def powProdTwo (a b : RExpr) :
    RPath (RExpr.pow (a.mul b) 2) ((a.mul b).mul (a.mul b)) :=
  powTwo (a.mul b)

-- ============================================================
-- § 8. Distributivity as in the Chinese remainder theorem (35–39)
-- ============================================================

/-- 35. The sum of two squares is commutative -/
noncomputable def bezoutComm (s t : RExpr) :
    RPath ((s.mul s).add (t.mul t)) ((t.mul t).add (s.mul s)) :=
  addComm (s.mul s) (t.mul t)

/-- 36. Distributivity, backwards:
    r*(t*t) + r*(s*s) → r*(t*t + s*s) -/
noncomputable def crtFactor (r s t : RExpr) :
    RPath ((r.mul (t.mul t)).add (r.mul (s.mul s)))
          (r.mul ((t.mul t).add (s.mul s))) :=
  symm (distL r (t.mul t) (s.mul s))

/-- 37. If t²+s² rewrites to 1, then r*(t²+s²) → r*1 → r -/
noncomputable def crtRoundtrip (r s t : RExpr) (hbez : RPath ((t.mul t).add (s.mul s)) 𝟏) :
    RPath (r.mul ((t.mul t).add (s.mul s))) r :=
  trans (congrMul (refl r) hbez) (mulOneR r)

/-- 38. If t²+s² rewrites to 1, then r*t² + r*s² → r*(t²+s²) → r. This is the algebra behind the
    reconstruction step of the Chinese remainder theorem; no modulus occurs -/
noncomputable def crtFullChain (r s t : RExpr) (hbez : RPath ((t.mul t).add (s.mul s)) 𝟏) :
    RPath ((r.mul (t.mul t)).add (r.mul (s.mul s))) r :=
  trans (crtFactor r s t) (crtRoundtrip r s t hbez)

/-- 39. The same with the squares in the hypothesis exchanged -/
noncomputable def crtCommuted (r s t : RExpr) (hbez : RPath ((s.mul s).add (t.mul t)) 𝟏) :
    RPath ((r.mul (t.mul t)).add (r.mul (s.mul s))) r :=
  crtFullChain r s t (trans (bezoutComm t s) hbez)

-- ============================================================
-- § 9. Congruence rules (40–44)
-- ============================================================

/-- 40. The law a + (-a) → 0 -/
noncomputable def idealAbsorb (a : RExpr) : RPath (a.add (a.neg)) 𝟎 :=
  addNegR a

/-- 41. If a rewrites to 0, then r*a → r*0 → 0 -/
noncomputable def idealMulClosed (r a : RExpr) (h : RPath a 𝟎) :
    RPath (r.mul a) 𝟎 :=
  trans (congrMul (refl r) h) (mulZeroR r)

/-- 42. If a and b rewrite to 0, then a+b → 0+0 → 0 -/
noncomputable def idealAddClosed (a b : RExpr) (ha : RPath a 𝟎) (hb : RPath b 𝟎) :
    RPath (a.add b) 𝟎 :=
  trans (congrAdd ha hb) (addZeroR 𝟎)

/-- 43. Congruence for sums: if a → a' and b → b', then a+b → a'+b' -/
noncomputable def quotAddWD (a a' b b' : RExpr) (ha : RPath a a') (hb : RPath b b') :
    RPath (a.add b) (a'.add b') :=
  congrAdd ha hb

/-- 44. Congruence for products -/
noncomputable def quotMulWD (a a' b b' : RExpr) (ha : RPath a a') (hb : RPath b b') :
    RPath (a.mul b) (a'.mul b') :=
  congrMul ha hb

-- ============================================================
-- § 10. Composite/algebraic identities (theorems 45–52)
-- ============================================================

/-- 45. (a+b)² = a²+2ab+b² path (via dist + assoc):
    (a+b)*(a+b) → (a+b)*a + (a+b)*b → ... multi-step -/
noncomputable def sqExpand (a b : RExpr) :
    RPath ((a.add b).mul (a.add b))
          (((a.mul a).add (a.mul b)).add ((b.mul a).add (b.mul b))) :=
  trans (distR a b (a.add b))
    (congrAdd (distL a a b) (distL b a b))

/-- 46. Foil first step: (a+b)*c → a*c + b*c -/
noncomputable def foilFirst (a b c : RExpr) :
    RPath ((a.add b).mul c) ((a.mul c).add (b.mul c)) :=
  distR a b c

/-- 47. a*0 + a → 0 + a → a (2-step) -/
noncomputable def mulZeroAdd (a : RExpr) : RPath ((a.mul 𝟎).add a) a :=
  trans (congrAdd (mulZeroR a) (refl a)) (step (.addZeroL a))

/-- 48. Associativity inverse -/
noncomputable def addAssocInv (a b c : RExpr) :
    RPath (a.add (b.add c)) ((a.add b).add c) :=
  symm (addAssoc a b c)

/-- 49. Mul associativity inverse -/
noncomputable def mulAssocInv (a b c : RExpr) :
    RPath (a.mul (b.mul c)) ((a.mul b).mul c) :=
  symm (mulAssoc a b c)

/-- 50. Three-way add comm: (a+b)+c → a+(b+c) → (b+c)+a → b+(c+a) -/
noncomputable def addThreeRotate (a b c : RExpr) :
    RPath ((a.add b).add c) (b.add (c.add a)) :=
  trans (addAssoc a b c)
    (trans (addComm a (b.add c)) (addAssoc b c a))

/-- 51. Neg of sum chain:
    -(a+b+c) → -((a+b)) + (-c) → ((-a)+(-b)) + (-c) → (-a)+((-b)+(-c)) -/
noncomputable def negTripleSum (a b c : RExpr) :
    RPath (((a.add b).add c).neg) ((a.neg).add ((b.neg).add (c.neg))) :=
  trans (negDist (a.add b) c)
    (trans (congrAdd (negDist a b) (refl c.neg))
      (addAssoc a.neg b.neg c.neg))

/-- 52. Pentagon for addition:
    ((a+b)+c)+d → (a+b)+(c+d) → a+(b+(c+d)) -/
noncomputable def addPentagon (a b c d : RExpr) :
    RPath (((a.add b).add c).add d) (a.add (b.add (c.add d))) :=
  trans (addAssoc (a.add b) c d) (addAssoc a b (c.add d))

end RPath

/-- Evaluate a ring expression in `Int`. -/
def RExpr.eval : RExpr → Int
  | .zero => 0
  | .one => 1
  | .lit n => n
  | .add a b => a.eval + b.eval
  | .mul a b => a.eval * b.eval
  | .neg a => -a.eval
  | .pow a n => a.eval ^ n

/-- Every elementary ring rewrite step preserves evaluation in `Int`. -/
theorem RStep.eval_eq {a b : RExpr} (s : RStep a b) : a.eval = b.eval := by
  cases s with
  | addComm a b => exact Int.add_comm _ _
  | addAssoc a b c => exact Int.add_assoc _ _ _
  | addZeroR a => exact Int.add_zero _
  | addZeroL a => exact Int.zero_add _
  | addNegR a => simp only [RExpr.eval]; omega
  | addNegL a => simp only [RExpr.eval]; omega
  | negNeg a => exact Int.neg_neg _
  | negZero => rfl
  | mulComm a b => exact Int.mul_comm _ _
  | mulAssoc a b c => exact Int.mul_assoc _ _ _
  | mulOneR a => exact Int.mul_one _
  | mulOneL a => exact Int.one_mul _
  | mulZeroR a => exact Int.mul_zero _
  | mulZeroL a => exact Int.zero_mul _
  | distL a b c => exact Int.mul_add _ _ _
  | distR a b c => exact Int.add_mul _ _ _
  | negDist a b => simp [RExpr.eval]; omega
  | mulNegR a b => exact Int.mul_neg _ _
  | mulNegL a b => exact Int.neg_mul _ _
  | powZero a => exact Int.pow_zero _
  | powOne a => exact Int.pow_one _
  | powSucc a n => exact (Int.pow_succ _ _).trans (Int.mul_comm _ _)
  | powAdd a m n => exact Int.pow_add _ _ _

/-- Every ring rewrite path induces a computational `Path` between evaluated integers. -/
noncomputable def RPath.evalPath {a b : RExpr} : RPath a b → Path a.eval b.eval
  | .refl a => Path.refl a.eval
  | .step s => Path.stepChain s.eval_eq
  | .trans p q => Path.trans p.evalPath q.evalPath
  | .symm p => Path.symm p.evalPath
  | .congrAdd p q => Path.map2 (· + ·) p.evalPath q.evalPath
  | .congrMul p q => Path.map2 (· * ·) p.evalPath q.evalPath
  | .congrNeg p => Path.congrArg (- ·) p.evalPath
  | .congrPow n p => Path.congrArg (· ^ n) p.evalPath

/-- `0` and `1` are not joined by any ring rewrite path. -/
theorem RPath.zero_ne_one : ¬ Nonempty (RPath RExpr.zero RExpr.one) := by
  rintro ⟨p⟩
  exact absurd p.evalPath.toEq (by decide)

end ComputationalPaths.Path.Algebra.ModularDeep
