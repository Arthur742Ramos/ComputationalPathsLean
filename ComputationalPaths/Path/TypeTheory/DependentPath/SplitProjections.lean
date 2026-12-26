/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.SplitTyping

/-!
# The projections, made from the elimination rule of pairs

`SplitTerms.lean` makes the elimination rule of pairs from the projections.  This file goes the
other way.  It gives terms for the two projections, for their computations at a pair, for the eta
step and for the path of the triangle rule.  They only use the elimination rule and path induction.
`SplitProjectionsTyping.lean` shows that they have the types that the rules of the projections ask
for.
-/

namespace ComputationalPaths.DependentPath

open TypedPath

universe u

variable {G : Graph.{u}} {S : Families.{u} G}

namespace Tm

/-! ## Paths -/

/-- The path from `(p⁻¹)⁻¹` to `p`, for `p = refl a`. -/
def symmSymmRefl (A : Ty S) (a : Tm S) : Tm S :=
  trans (.id A a a) (symm A a a (symm A a a (.refl a))) (symm A a a (.refl a)) (.refl a)
    (compI A a a (symm A a a (.refl a)) (.refl a) (srefl A a)) (srefl A a)

/-- The path from `(p⁻¹)⁻¹` to `p`. -/
def symmSymm (A : Ty S) (a b p : Tm S) : Tm S :=
  .J (.id (.id A.wk.wk a.wk.wk (.var 1)) (symm A.wk.wk (.var 1) a.wk.wk (symm A.wk.wk a.wk.wk
    (.var 1) (.var 0))) (.var 0)) a (symmSymmRefl A a) b p

/-- Transport back along a path `p` and then along it changes nothing. -/
def forthBack (A C : Ty S) (a b p n : Tm S) : Tm S :=
  let m := transportBack A C a b p n
  let p' := symm A b a (symm A a b p)
  trans (C.subst (inst b)) (transport C a b p m) (transport C a b p' m) n
    (symm (C.subst (inst b)) (transport C a b p' m) (transport C a b p m)
      (map (C.subst (inst b)) (transport C.wkUnder.wkUnder a.wk.wk b.wk.wk (.var 1) m.wk.wk) p' p
        (symmSymm A a b p)))
    (backForth A C b a (symm A a b p) n)

/-- `k` applied to `refl a` is trivial. -/
def apRefl (X : Ty S) (k a : Tm S) : Tm S :=
  .jBeta (.id X.wk.wk (k.subst (inst a)).wk.wk k.wk) a (.refl (k.subst (inst a)))

/-- A family `m` of paths from `k` to the variable is natural in the trivial path. -/
def naturalRefl (A : Ty S) (k m a : Tm S) : Tm S :=
  let x := k.subst (inst a)
  let n := m.subst (inst a)
  trans (.id A x a) (trans A x x a (ap A k a a (.refl a)) n) n (trans A x a a n (.refl a))
    (trans (.id A x a) (trans A x x a (ap A k a a (.refl a)) n) (trans A x x a (.refl x) n) n
      (compR A x x a n (ap A k a a (.refl a)) (.refl x) (apRefl A k a)) (lunit A x a n))
    (symm (.id A x a) (trans A x a a n (.refl a)) n (runit A x a n))

/-- A family `m` of paths from `k` to the variable is natural in each path `q` from `a` to `b`. -/
def natural (A : Ty S) (k m a b q : Tm S) : Tm S :=
  .J (.id (.id A.wk.wk (k.subst (inst a)).wk.wk (.var 1))
      (trans A.wk.wk (k.subst (inst a)).wk.wk k.wk (.var 1)
        (ap A.wk.wk (k.subst (lift fun i => .var (i + 2))) a.wk.wk (.var 1) (.var 0)) m.wk)
      (trans A.wk.wk (k.subst (inst a)).wk.wk a.wk.wk (.var 1) (m.subst (inst a)).wk.wk (.var 0)))
    a (naturalRefl A k m a) b q

/-- The path from `(p ⬝ q) ⬝ q⁻¹` to `p`. -/
def cancelInv (A : Ty S) (a b c p q : Tm S) : Tm S :=
  let q' := symm A b c q
  trans (.id A a b) (trans A a c b (trans A a b c p q) q') (trans A a b b p (trans A b c b q q')) p
    (assoc A a b c b p q q')
    (trans (.id A a b) (trans A a b b p (trans A b c b q q')) (trans A a b b p (.refl b)) p
      (compL A a b b p (trans A b c b q q') (.refl b) (rinv A b c q)) (runit A a b p))

/-- Cancel a path `q` on the right of a path `e` from `p ⬝ q` to `p' ⬝ q`. -/
def cancelRight (A : Ty S) (a b c p p' q e : Tm S) : Tm S :=
  let q' := symm A b c q
  let r := trans A a c b (trans A a b c p q) q'
  let r' := trans A a c b (trans A a b c p' q) q'
  trans (.id A a b) p r p' (symm (.id A a b) r p (cancelInv A a b c p q))
    (trans (.id A a b) r r' p' (compR A a c b q' (trans A a b c p q) (trans A a b c p' q) e)
      (cancelInv A a b c p' q))

/-! ## The projections -/

/-- The first projection. -/
def splitFst (A B : Ty S) (s : Tm S) : Tm S := .split A B A.wk (.var 1) s

/-- The first projection of a pair. -/
def splitFstBeta (A B : Ty S) (a b : Tm S) : Tm S := .splitBeta A B A.wk (.var 1) a b

/-- The type of the second projection of a variable. -/
def splitSndTy (A B : Ty S) : Ty S := B.wkUnder.subst (inst (splitFst A.wk B.wkUnder (.var 0)))

/-- The second projection at the pair of the two newest variables. -/
def splitSndCase (A B : Ty S) : Tm S :=
  transportBack A.wk.wk B.wkUnder.wkUnder (splitFst A.wk.wk B.wkUnder.wkUnder (pairVars B)) (.var 1)
    (splitFstBeta A.wk.wk B.wkUnder.wkUnder (.var 1) (.var 0)) (.var 0)

/-- The second projection. -/
def splitSnd (A B : Ty S) (s : Tm S) : Tm S := .split A B (splitSndTy A B) (splitSndCase A B) s

/-- The second projection of a pair. -/
def splitSndBeta (A B : Ty S) (a b : Tm S) : Tm S :=
  let p := Exp.pair B a b
  let x := splitFst A B p
  let q := splitFstBeta A B a b
  let n := transportBack A B x a q b
  trans (B.subst (inst a)) (transport B x a q (splitSnd A B p)) (transport B x a q n) b
    (transportMap B x a q (splitSnd A B p) n (.splitBeta A B (splitSndTy A B) (splitSndCase A B)
      a b)) (forthBack A B x a q b)

/-- The pair of the two projections. -/
abbrev splitPair (A B : Ty S) (s : Tm S) : Tm S := .pair B (splitFst A B s) (splitSnd A B s)

/-- The path from the pair of the projections of a pair to this pair, by the two computations. -/
def splitPairBeta (A B : Ty S) (a b : Tm S) : Tm S :=
  let p := Exp.pair B a b
  map₂ (.sig A B) B (pairVars B) (splitFst A B p) a (splitFstBeta A B a b) (splitSnd A B p) b
    (splitSndBeta A B a b)

/-- The type of the eta step of a variable. -/
def splitPairTy (A B : Ty S) : Ty S :=
  .id (.sig A.wk B.wkUnder) (splitPair A.wk B.wkUnder (.var 0)) (.var 0)

/-- The eta step at the pair of the two newest variables. -/
def splitPairCase (A B : Ty S) : Tm S :=
  splitPairBeta A.wk.wk B.wkUnder.wkUnder (.var 1) (.var 0)

/-- The eta step. -/
def splitPairEta (A B : Ty S) (s : Tm S) : Tm S :=
  .split A B (splitPairTy A B) (splitPairCase A B) s

/-- The path of the triangle rule. -/
def splitTriangle (A B : Ty S) (s : Tm S) : Tm S :=
  let Z := Exp.sig A B
  let w := splitPair A B s
  let w' := splitPair A B w
  let k := splitPair A.wk B.wkUnder (.var 0)
  let e := splitPairEta A B s
  let q := ap Z k w s e
  trans (.id Z w' w) q (splitPairEta A B w) (splitPairBeta A B (splitFst A B s) (splitSnd A B s))
    (cancelRight Z w' w s q (splitPairEta A B w) e
      (natural Z k (splitPairEta A.wk B.wkUnder (.var 0)) w s e))
    (.splitBeta A B (splitPairTy A B) (splitPairCase A B) (splitFst A B s) (splitSnd A B s))

/-! ## Substitution -/

section Subst

variable (A B C X : Ty S) (a b c e k m n p p' q s : Tm S) (σ : Nat → Tm S)

@[simp] theorem symmSymm_subst : (symmSymm A a b p).subst σ =
    symmSymm (A.subst σ) (a.subst σ) (b.subst σ) (p.subst σ) := by
  simp only [symmSymm, symmSymmRefl, Exp.subst, trans_subst, symm_subst, compI_subst, srefl_subst,
    wk_subst_lift, lift_succ, lift_zero]
  rfl

@[simp] theorem forthBack_subst : (forthBack A C a b p n).subst σ =
    forthBack (A.subst σ) (C.subst (lift σ)) (a.subst σ) (b.subst σ) (p.subst σ) (n.subst σ) := by
  simp only [forthBack, trans_subst, symm_subst, map_subst, symmSymm_subst, backForth_subst,
    transportBack_subst, transport_subst, Derivable.inst_subst, wkUnder_subst, wk_subst_lift,
    Exp.subst]
  rfl

@[simp] theorem apRefl_subst : (apRefl X k a).subst σ =
    apRefl (X.subst σ) (k.subst (lift σ)) (a.subst σ) := by
  simp only [apRefl, Exp.subst, wk_subst_lift, Derivable.inst_subst]

@[simp] theorem natural_subst : (natural A k m a b q).subst σ = natural (A.subst σ)
    (k.subst (lift σ)) (m.subst (lift σ)) (a.subst σ) (b.subst σ) (q.subst σ) := by
  have e : (k.subst (lift fun i => .var (i + 2))).subst (lift (lift (lift σ))) =
      (k.subst (lift σ)).subst (lift fun i => .var (i + 2)) := by
    rw [Exp.subst_subst, Exp.subst_subst, Exp.lift_subst, Exp.lift_subst]
    refine congrArg (fun f => k.subst (lift f)) (funext fun i => ?_)
    exact (subst_shift₂ (σ i)).symm
  simp only [natural, naturalRefl, Exp.subst, trans_subst, symm_subst, ap_subst, compR_subst,
    lunit_subst, runit_subst, apRefl_subst, wk_subst_lift, Derivable.inst_subst, e, lift_succ,
    lift_zero]
  rfl

@[simp] theorem cancelRight_subst : (cancelRight A a b c p p' q e).subst σ = cancelRight (A.subst σ)
    (a.subst σ) (b.subst σ) (c.subst σ) (p.subst σ) (p'.subst σ) (q.subst σ) (e.subst σ) := by
  simp only [cancelRight, cancelInv, trans_subst, symm_subst, compR_subst, compL_subst, assoc_subst,
    rinv_subst, runit_subst, Exp.subst]

@[simp] theorem splitFst_subst : (splitFst A B s).subst σ =
    splitFst (A.subst σ) (B.subst (lift σ)) (s.subst σ) := by
  simp only [splitFst, Exp.subst, wk_subst_lift]; rfl

@[simp] theorem splitFstBeta_subst : (splitFstBeta A B a b).subst σ =
    splitFstBeta (A.subst σ) (B.subst (lift σ)) (a.subst σ) (b.subst σ) := by
  simp only [splitFstBeta, Exp.subst, wk_subst_lift]; rfl

theorem splitSndTy_subst : (splitSndTy A B).subst (lift σ) =
    splitSndTy (A.subst σ) (B.subst (lift σ)) := by
  simp only [splitSndTy, Derivable.inst_subst, splitFst_subst, wkUnder_subst, wk_subst_lift,
    Exp.subst, lift_zero]

theorem splitSndCase_subst : (splitSndCase A B).subst (lift (lift σ)) =
    splitSndCase (A.subst σ) (B.subst (lift σ)) := by
  simp only [splitSndCase, transportBack_subst, splitFst_subst, splitFstBeta_subst, pairVars_subst,
    wkUnder_subst, wk_subst_lift, Exp.subst]
  rfl

@[simp] theorem splitSnd_subst : (splitSnd A B s).subst σ =
    splitSnd (A.subst σ) (B.subst (lift σ)) (s.subst σ) := by
  simp only [splitSnd, Exp.subst, splitSndTy_subst, splitSndCase_subst]

@[simp] theorem splitSndBeta_subst : (splitSndBeta A B a b).subst σ =
    splitSndBeta (A.subst σ) (B.subst (lift σ)) (a.subst σ) (b.subst σ) := by
  simp only [splitSndBeta, trans_subst, transport_subst, transportBack_subst, transportMap_subst,
    forthBack_subst, splitFst_subst, splitSnd_subst, splitFstBeta_subst, splitSndTy_subst,
    splitSndCase_subst, Derivable.inst_subst, Exp.subst]

@[simp] theorem splitPairBeta_subst : (splitPairBeta A B a b).subst σ =
    splitPairBeta (A.subst σ) (B.subst (lift σ)) (a.subst σ) (b.subst σ) := by
  simp only [splitPairBeta, map₂_subst, pairVars_subst, splitFst_subst, splitSnd_subst,
    splitFstBeta_subst, splitSndBeta_subst, Exp.subst]

theorem splitPairTy_subst : (splitPairTy A B).subst (lift σ) =
    splitPairTy (A.subst σ) (B.subst (lift σ)) := by
  simp only [splitPairTy, Exp.subst, splitFst_subst, splitSnd_subst, wkUnder_subst, wk_subst_lift,
    lift_zero]

theorem splitPairCase_subst : (splitPairCase A B).subst (lift (lift σ)) =
    splitPairCase (A.subst σ) (B.subst (lift σ)) := by
  simp only [splitPairCase, splitPairBeta_subst, wkUnder_subst, wk_subst_lift, Exp.subst]
  rfl

@[simp] theorem splitPairEta_subst : (splitPairEta A B s).subst σ =
    splitPairEta (A.subst σ) (B.subst (lift σ)) (s.subst σ) := by
  simp only [splitPairEta, Exp.subst, splitPairTy_subst, splitPairCase_subst]

@[simp] theorem splitTriangle_subst : (splitTriangle A B s).subst σ =
    splitTriangle (A.subst σ) (B.subst (lift σ)) (s.subst σ) := by
  simp only [splitTriangle, trans_subst, ap_subst, cancelRight_subst, natural_subst,
    splitFst_subst, splitSnd_subst, splitPairEta_subst, splitPairBeta_subst, splitPairTy_subst,
    splitPairCase_subst, wkUnder_subst, wk_subst_lift, Exp.subst, lift_zero]

end Subst

end Tm

end ComputationalPaths.DependentPath
