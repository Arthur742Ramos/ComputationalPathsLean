/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Depth
import ComputationalPaths.Path.TypeTheory.DependentPath.PathCells
import ComputationalPaths.Path.TypeTheory.DependentPath.Triangle
import ComputationalPaths.Path.TypeTheory.DependentPath.Transport

/-!
# The elimination rule of pairs, made from the projections
-/

namespace ComputationalPaths.DependentPath

open TypedPath

universe u

variable {G : Graph.{u}} {S : Families.{u} G}

/-- Weaken the case of the elimination rule, below its two variables. -/
abbrev Exp.wkCase (t : Tm S) : Tm S := t.ren (liftRen (liftRen Nat.succ))

/-! ## Transport back and forth -/

namespace Tm

/-- Transport `n : C[b]` back along a path `p` from `a` to `b`. -/
def transportBack (A C : Ty S) (a b p n : Tm S) : Tm S := transport C b a (symm A a b p) n

/-- A path `r` from `n` to `n'` gives a path between their transports along `p`. -/
def transportMap (C : Ty S) (a b p n n' r : Tm S) : Tm S :=
  map (C.subst (inst b)) (transport C.wkUnder.wkUnder a.wk.wk b.wk.wk p.wk.wk (.var 1)) n n' r

/-- The value of a section `t` of `C` at `a`, transported along a path `p` from `a` to `b`, is the
value at `b`. -/
def sectionAlong (C : Ty S) (t a b p : Tm S) : Tm S :=
  .J (.id C.wk (transport C.wkUnder.wkUnder a.wk.wk (.var 1) (.var 0) (t.subst (inst a)).wk.wk)
    t.wk) a (.jBeta C.wk a (t.subst (inst a))) b p

/-- `backForth` for the path `refl a`. -/
def backForthRefl (A C : Ty S) (a m : Tm S) : Tm S :=
  trans (C.subst (inst a)) (transportBack A C a a (.refl a) (transport C a a (.refl a) m))
    (transportBack A C a a (.refl a) m) m
    (transportMap C a a (symm A a a (.refl a)) (transport C a a (.refl a) m) m
      (.jBeta C.wk a m))
    (trans (C.subst (inst a)) (transportBack A C a a (.refl a) m) (transport C a a (.refl a) m) m
      (map (C.subst (inst a)) (transport C.wkUnder.wkUnder a.wk.wk a.wk.wk (.var 1) m.wk.wk)
        (symm A a a (.refl a)) (.refl a) (.jBeta (.id A.wk.wk (.var 1) a.wk.wk) a (.refl a)))
      (.jBeta C.wk a m))

/-- Transport along a path `p` and back changes nothing. -/
def backForth (A C : Ty S) (a b p m : Tm S) : Tm S :=
  .J (.id (C.subst (inst a)).wk.wk (transportBack A.wk.wk C.wkUnder.wkUnder a.wk.wk (.var 1)
      (.var 0) (transport C.wkUnder.wkUnder a.wk.wk (.var 1) (.var 0) m.wk.wk)) m.wk.wk) a
    (backForthRefl A C a m) b p

/-! ## A section of a family over the pairs -/

/-- The elimination rule of pairs, made from the projections: the case `c` at the projections of
`s`, transported along the eta step. -/
def splitVal (A B C : Ty S) (c s : Tm S) : Tm S :=
  transport C (eta B s) s (.pairEta A B s) (at₂ c (.fst s) (.snd s))

/-- `splitVal` at a new variable. -/
def splitVar (A B C : Ty S) (c : Tm S) : Tm S :=
  splitVal A.wk B.wkUnder C.wkUnder c.wkCase (.var 0)

/-- `splitVal` computes at the pair of the projections of `s`. -/
def splitEta (A B C : Ty S) (c s : Tm S) : Tm S :=
  let Z := Exp.sig A B
  let w := eta B s
  let e := Exp.pairEta A B s
  let m := splitVal A B C c w
  let v := at₂ c (.fst s) (.snd s)
  let n := transport C w s e m
  let n' := splitVal A B C c s
  trans (C.subst (inst w)) m (transportBack Z C w s e n) v
    (symm (C.subst (inst w)) (transportBack Z C w s e n) m (backForth Z C w s e m))
    (trans (C.subst (inst w)) (transportBack Z C w s e n) (transportBack Z C w s e n') v
      (transportMap C s w (symm Z w s e) n n' (sectionAlong C (splitVar A B C c) w s e))
      (backForth Z C w s e v))

end Tm

/-- `t` at the end of a path from `a` and the transport of `z : B[a]` to it. -/
def Exp.alongFst {k : Kind} (t : Exp S k) (B : Ty S) (a z : Tm S) : Exp S k :=
  t.subst (cons (Tm.transport B.wkUnder.wkUnder a.wk.wk (.var 1) (.var 0) z.wk.wk)
    (cons (.var 1) fun i => .var (i + 2)))

namespace Tm

/-- A term `d` of a type `D` in two variables at the projections of `pair a b` gives one at `a` and
`b`, along the two beta steps. -/
def toPair (B D : Ty S) (a b d : Tm S) : Tm S :=
  let p := Exp.pair B a b
  let x := Exp.fst p
  let y := Exp.snd p
  .transport (D.subst (lift (inst a))) (transport B x a (.fstBeta B a b) y) b (.sndBeta B a b)
    (.J (D.alongFst B x y) x (transport (D.subst (lift (inst x))) y (transport B x x (.refl x) y)
      (symm (B.subst (inst x)) (transport B x x (.refl x) y) y (.jBeta B.wk x y)) d)
      a (.fstBeta B a b))

/-- The type of `splitBetaVal`, in the two variables. -/
def splitBetaTy (A B C : Ty S) (c : Tm S) : Ty S :=
  .id (C.atPair B) ((splitVar A B C c).atPair B) c

/-- `splitVal` computes at the pair `pair a b`. -/
def splitBetaVal (A B C : Ty S) (c a b : Tm S) : Tm S :=
  toPair B (splitBetaTy A B C c) a b (splitEta A B C c (.pair B a b))

/-! ## The elimination rule and the derived one -/

/-- The pairs `z` with a path from the elimination rule at `z` to the derived one. -/
def splitTy (A B C : Ty S) (c : Tm S) : Ty S :=
  .id C (.split A.wk B.wkUnder C.wkUnder c.wkCase (.var 0)) (splitVar A B C c)

/-- The path from the elimination rule to the derived one, at the pair of the two newest
variables. -/
def splitCase (A B C : Ty S) (c : Tm S) : Tm S :=
  trans (C.atPair B) ((Exp.split A.wk B.wkUnder C.wkUnder c.wkCase (.var 0)).atPair B) c
    ((splitVar A B C c).atPair B)
    (.splitBeta A.wk.wk B.wkUnder.wkUnder C.wkUnder.wkUnder c.wkCase.wkCase (.var 1) (.var 0))
    (symm (C.atPair B) ((splitVar A B C c).atPair B) c
      (splitBetaVal A.wk.wk B.wkUnder.wkUnder C.wkUnder.wkUnder c.wkCase.wkCase (.var 1)
        (.var 0)))

/-- The path from the elimination rule at `s` to the derived one. -/
def splitPath (A B C : Ty S) (c s : Tm S) : Tm S :=
  .split A B (splitTy A B C c) (splitCase A B C c) s

/-- `splitPath` at `pair B a b` followed by the computation of the derived rule. -/
def splitRound (A B C : Ty S) (c a b : Tm S) : Tm S :=
  let p := Exp.pair B a b
  trans (C.subst (inst p)) (.split A B C c p) (splitVal A B C c p) (at₂ c a b) (splitPath A B C c p)
    (splitBetaVal A B C c a b)

/-- `splitRound` with a variable for `splitPath`.  There are two more variables, for the elimination
rule at `pair B a b` and for the path from it to the derived rule. -/
def splitMid (A B C : Ty S) (c a b : Tm S) : Tm S :=
  let p := Exp.pair B a b
  trans (C.subst (inst p)).wk.wk (.var 1) (splitVal A B C c p).wk.wk (at₂ c a b).wk.wk (.var 0)
    (splitBetaVal A B C c a b).wk.wk

/-- The path from `splitRound` to the computation of the elimination rule. -/
def splitStep (A B C : Ty S) (c a b : Tm S) : Tm S :=
  let p := Exp.pair B a b
  let T := C.subst (inst p)
  let x := Exp.split A B C c p
  let y := splitVal A B C c p
  let z := at₂ c a b
  let q := Exp.splitBeta A B C c a b
  let r := splitBetaVal A B C c a b
  let r' := symm T y z r
  trans (.id T x z) (splitRound A B C c a b) (trans T x y z (trans T x z y q r') r) q
    (compR T x y z r (splitPath A B C c p) (trans T x z y q r')
      (.splitBeta A B (splitTy A B C c) (splitCase A B C c) a b))
    (trans (.id T x z) (trans T x y z (trans T x z y q r') r)
      (trans T x z z q (trans T z y z r' r)) q (assoc T x z y z q r' r)
      (trans (.id T x z) (trans T x z z q (trans T z y z r' r)) (trans T x z z q (.refl z)) q
        (compL T x z z q (trans T z y z r' r) (.refl z) (linv T y z r)) (runit T x z q)))

end Tm

/-! ## Substitution -/

section Subst

variable {k : Kind} (t : Exp S k) (A B C : Ty S) (a b c p s z : Tm S)

theorem Exp.alongFst_inst₂ : (t.alongFst B a z).subst (inst₂ b p) =
    t.subst (inst₂ b (Tm.transport B a b p z)) := by
  rw [Exp.alongFst, Exp.subst_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | _ | i)
  · change (Tm.transport _ _ _ _ _).subst _ = _
    simp only [Derivable.transport_subst, wkUnder_lift_inst₂, Exp.wk_wk_inst₂]; rfl
  · rfl
  · rfl

theorem Tm.splitVal_subst (σ : Nat → Tm S) : (Tm.splitVal A B C c s).subst σ =
    Tm.splitVal (A.subst σ) (B.subst (lift σ)) (C.subst (lift σ)) (c.subst (lift (lift σ)))
      (s.subst σ) := by
  simp only [Tm.splitVal, Derivable.transport_subst, Exp.subst, Tm.subst_inst₂]

theorem wkCase_lift_inst (t s : Tm S) : t.wkCase.subst (lift (lift (inst s))) = t := by
  rw [Exp.subst_ren]
  refine (Exp.subst_congr _ ?_).trans t.subst_var
  rintro (_ | _ | i) <;> rfl

theorem wkCase_subst (t : Tm S) (σ : Nat → Tm S) :
    t.wkCase.subst (lift (lift (lift σ))) = (t.subst (lift (lift σ))).wkCase := by
  rw [Exp.subst_ren, Exp.wkCase, Exp.ren_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | _ | i)
  · rfl
  · rfl
  · simp only [liftRen_succ, lift_succ, Exp.wk, Exp.ren_ren]

theorem Tm.splitVar_inst :
    (Tm.splitVar A B C c).subst (inst s) = Tm.splitVal A B C c s := by
  rw [Tm.splitVar, Tm.splitVal_subst, Exp.wk_inst, wkUnder_lift_inst, wkUnder_lift_inst,
    wkCase_lift_inst]; rfl

theorem Tm.splitBetaTy_inst₂ : (Tm.splitBetaTy A B C c).subst (inst₂ a b) =
    .id (C.subst (inst (.pair B a b))) (Tm.splitVal A B C c (.pair B a b)) (Tm.at₂ c a b) := by
  rw [Tm.splitBetaTy, Exp.subst, Exp.atPair_inst₂, Exp.atPair_inst₂, Tm.splitVar_inst]

variable (σ : Nat → Tm S)

namespace Tm

@[simp] theorem transportBack_subst (n : Tm S) : (transportBack A C a b p n).subst σ =
    transportBack (A.subst σ) (C.subst (lift σ)) (a.subst σ) (b.subst σ) (p.subst σ)
      (n.subst σ) := by
  simp only [transportBack, transport_subst, symm_subst]

@[simp] theorem transportMap_subst (n n' r : Tm S) : (transportMap C a b p n n' r).subst σ =
    transportMap (C.subst (lift σ)) (a.subst σ) (b.subst σ) (p.subst σ) (n.subst σ) (n'.subst σ)
      (r.subst σ) := by
  simp only [transportMap, map_subst, transport_subst, wkUnder_subst, wk_subst_lift,
    Derivable.inst_subst]; rfl

@[simp] theorem sectionAlong_subst (t : Tm S) : (sectionAlong C t a b p).subst σ =
    sectionAlong (C.subst (lift σ)) (t.subst (lift σ)) (a.subst σ) (b.subst σ) (p.subst σ) := by
  simp only [sectionAlong, Exp.subst, transport_subst, wkUnder_subst, wk_subst_lift,
    Derivable.inst_subst]; rfl

@[simp] theorem backForthRefl_subst (m : Tm S) : (backForthRefl A C a m).subst σ =
    backForthRefl (A.subst σ) (C.subst (lift σ)) (a.subst σ) (m.subst σ) := by
  simp only [backForthRefl, trans_subst, transportBack_subst, transportMap_subst, map_subst,
    Exp.subst, transport_subst, wkUnder_subst, wk_subst_lift, Derivable.inst_subst, symm_subst]; rfl

@[simp] theorem backForth_subst (m : Tm S) : (backForth A C a b p m).subst σ =
    backForth (A.subst σ) (C.subst (lift σ)) (a.subst σ) (b.subst σ) (p.subst σ) (m.subst σ) := by
  simp only [backForth, transportBack_subst, backForthRefl_subst,
    Exp.subst, transport_subst, wkUnder_subst, wk_subst_lift, Derivable.inst_subst]; rfl

theorem splitVar_subst : (splitVar A B C c).subst (lift σ) =
    splitVar (A.subst σ) (B.subst (lift σ)) (C.subst (lift σ)) (c.subst (lift (lift σ))) := by
  simp only [splitVar, splitVal_subst, wkUnder_subst, wkCase_subst, wk_subst_lift]; rfl

@[simp] theorem splitEta_subst : (splitEta A B C c s).subst σ = splitEta (A.subst σ)
    (B.subst (lift σ)) (C.subst (lift σ)) (c.subst (lift (lift σ))) (s.subst σ) := by
  simp only [splitEta, trans_subst, symm_subst, transportBack_subst, transportMap_subst,
    backForth_subst, sectionAlong_subst, splitVar_subst, splitVal_subst, Derivable.inst_subst,
    Exp.subst, transport_subst, subst_inst₂]

theorem alongFst_subst {k : Kind} (t : Exp S k) : (t.alongFst B a z).subst (lift (lift σ)) =
    (t.subst (lift (lift σ))).alongFst (B.subst (lift σ)) (a.subst σ) (z.subst σ) := by
  simp only [Exp.alongFst, Exp.subst_subst t]
  refine Exp.subst_congr _ ?_
  rintro (_ | _ | i)
  · simp only [cons_zero, transport_subst, wk_subst_lift, wkUnder_subst]; rfl
  · rfl
  · simp only [cons_succ, lift_succ, Exp.wk, Exp.ren_ren, Exp.subst_ren, Exp.subst]
    exact (Exp.ren_eq_subst _ _)

theorem lift_inst_subst (t : Ty S) : (t.subst (lift (inst a))).subst (lift σ) =
    (t.subst (lift (lift σ))).subst (lift (inst (a.subst σ))) := by
  simp only [Exp.subst_subst, Exp.lift_subst]
  refine congrArg (fun f => t.subst (lift f)) (funext ?_)
  rintro (_ | i)
  · rfl
  · exact (Exp.wk_inst _ _).symm

@[simp] theorem toPair_subst (D : Ty S) (d : Tm S) : (toPair B D a b d).subst σ =
    toPair (B.subst (lift σ)) (D.subst (lift (lift σ))) (a.subst σ) (b.subst σ) (d.subst σ) := by
  simp only [toPair, transport_subst, lift_inst_subst, Exp.subst, alongFst_subst, symm_subst,
    Derivable.inst_subst, wk_subst_lift]

theorem splitBetaTy_subst : (splitBetaTy A B C c).subst (lift (lift σ)) =
    splitBetaTy (A.subst σ) (B.subst (lift σ)) (C.subst (lift σ)) (c.subst (lift (lift σ))) := by
  simp only [splitBetaTy, Exp.subst, Exp.atPair_subst, splitVar_subst]

@[simp] theorem splitBetaVal_subst : (splitBetaVal A B C c a b).subst σ =
    splitBetaVal (A.subst σ) (B.subst (lift σ)) (C.subst (lift σ)) (c.subst (lift (lift σ)))
      (a.subst σ) (b.subst σ) := by
  simp only [splitBetaVal, toPair_subst, splitBetaTy_subst, splitEta_subst, Exp.subst]

theorem splitTy_subst : (splitTy A B C c).subst (lift σ) =
    splitTy (A.subst σ) (B.subst (lift σ)) (C.subst (lift σ)) (c.subst (lift (lift σ))) := by
  simp only [splitTy, Exp.subst, splitVar_subst, wkUnder_subst, wkCase_subst, wk_subst_lift]; rfl

theorem splitCase_subst : (splitCase A B C c).subst (lift (lift σ)) =
    splitCase (A.subst σ) (B.subst (lift σ)) (C.subst (lift σ)) (c.subst (lift (lift σ))) := by
  simp only [splitCase, trans_subst, symm_subst, Exp.atPair_subst, splitVar_subst, Exp.subst,
    splitBetaVal_subst, wkUnder_subst, wkCase_subst, wk_subst_lift]; rfl

@[simp] theorem splitPath_subst : (splitPath A B C c s).subst σ = splitPath (A.subst σ)
    (B.subst (lift σ)) (C.subst (lift σ)) (c.subst (lift (lift σ))) (s.subst σ) := by
  simp only [splitPath, Exp.subst, splitTy_subst, splitCase_subst]

@[simp] theorem splitRound_subst : (splitRound A B C c a b).subst σ = splitRound (A.subst σ)
    (B.subst (lift σ)) (C.subst (lift σ)) (c.subst (lift (lift σ))) (a.subst σ) (b.subst σ) := by
  simp only [splitRound, trans_subst, splitPath_subst, splitBetaVal_subst, splitVal_subst,
    Derivable.inst_subst, Exp.subst, subst_inst₂]

theorem splitMid_subst : (splitMid A B C c a b).subst (lift (lift σ)) = splitMid (A.subst σ)
    (B.subst (lift σ)) (C.subst (lift σ)) (c.subst (lift (lift σ))) (a.subst σ) (b.subst σ) := by
  simp only [splitMid, trans_subst, wk_subst_lift, splitBetaVal_subst, splitVal_subst,
    Derivable.inst_subst, Exp.subst, subst_inst₂]; rfl

theorem splitMid_inst₂ : (splitMid A B C c a b).subst (inst₂ (.split A B C c (.pair B a b))
    (splitPath A B C c (.pair B a b))) = splitRound A B C c a b := by
  simp only [splitMid, trans_subst, Exp.wk_wk_inst₂]; rfl

@[simp] theorem splitStep_subst : (splitStep A B C c a b).subst σ = splitStep (A.subst σ)
    (B.subst (lift σ)) (C.subst (lift σ)) (c.subst (lift (lift σ))) (a.subst σ) (b.subst σ) := by
  simp only [splitStep, trans_subst, symm_subst, splitRound_subst, splitPath_subst,
    splitBetaVal_subst, splitVal_subst, compR_subst, compL_subst, assoc_subst, linv_subst,
    runit_subst, splitTy_subst, splitCase_subst, Derivable.inst_subst, Exp.subst, subst_inst₂]

end Tm

end Subst

end ComputationalPaths.DependentPath
