/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.SplitTerms

/-!
# The derived elimination rule is not deep

The value of `split` is defined through the derived rule `Tm.splitVal`, and that of `splitBeta`
through its computation.  The recursion in `TermValue.lean` needs that both have a smaller depth
(`Exp.depth`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath

universe u

variable {G : Graph.{u}} {S : Families.{u} G}

namespace Tm

variable {m n : Nat} {ν : Nat → Nat} {A B C D : Ty S} {a b c d p r s t x x' : Tm S}

private theorem up {k : Kind} {t : Exp S k} {i : Nat} (h : t.depth (cons m ν) ≤ n) (hi : i ≤ m) :
    t.depth (cons i ν) ≤ n := (t.depth_mono (cons_le hi fun _ => le_rfl)).trans h

private theorem inst_le {k : Kind} {t : Exp S k} (h : t.depth (cons m ν) ≤ n)
    (ha : a.depth ν ≤ m) : (t.subst (inst a)).depth ν ≤ n := by
  rw [Exp.depth_subst]
  refine (t.depth_mono fun i => ?_).trans h
  rcases i with _ | i
  · exact ha
  · exact le_rfl

private theorem under₂ (C : Ty S) (i j k : Nat) :
    C.wkUnder.wkUnder.depth (cons i (cons j (cons k ν))) = C.depth (cons i ν) := by
  rw [Exp.depth_ren, Exp.depth_ren]
  congr 1
  funext i; cases i <;> rfl

private theorem wk₂ {k : Kind} (t : Exp S k) (i j : Nat) :
    t.wk.wk.depth (cons i (cons j ν)) = t.depth ν := by rw [Exp.depth_wk, Exp.depth_wk]

section Along

variable (hA : A.depth ν ≤ n) (hC : C.depth (cons m ν) ≤ n) (hmn : m ≤ n)
  (ha : a.depth ν ≤ m) (hb : b.depth ν ≤ m) (hp : p.depth ν ≤ n)

include hA hC hmn ha hb hp in
theorem depth_transportBack (hx : x.depth ν ≤ n) : (transportBack A C a b p x).depth ν ≤ n :=
  depth_transport (up hC (Nat.zero_le _)) (hb.trans hmn) (ha.trans hmn)
    (depth_symm hA (ha.trans hmn) (hb.trans hmn) hp) hx

include hC hmn ha hb hp in
theorem depth_transportMap (hx : x.depth ν ≤ n) (hx' : x'.depth ν ≤ n) (hr : r.depth ν ≤ n) :
    (transportMap C a b p x x' r).depth ν ≤ n := by
  refine depth_map (m := n) (inst_le hC hb) ?_ hx le_rfl hx' hr
  exact depth_transport (by rw [under₂]; exact up hC (Nat.zero_le _))
    (by rw [wk₂]; exact ha.trans hmn) (by rw [wk₂]; exact hb.trans hmn) (by rw [wk₂]; exact hp)
    le_rfl

include hC hmn ha hb hp in
theorem depth_sectionAlong (ht : t.depth (cons m ν) ≤ n) :
    (sectionAlong C t a b p).depth ν ≤ n := by
  have h₀ := up hC (Nat.zero_le _)
  have h₁ := inst_le ht ha
  refine max_le (max_le (by rwa [Exp.depth_wk]) (max_le ?_ ?_)) (max_le (max_le (ha.trans hmn) ?_)
    (max_le (hb.trans hmn) hp))
  · exact depth_transport (by rwa [under₂]) (by rw [wk₂]; exact ha.trans hmn) (Nat.zero_le _)
      (Nat.zero_le _) (by rwa [wk₂])
  · rw [Exp.depth_wk]; exact up ht (Nat.zero_le _)
  · exact max_le (by rwa [Exp.depth_wk]) (max_le (ha.trans hmn) h₁)

include hA hC hmn ha in
theorem depth_backForthRefl (hx : x.depth ν ≤ n) : (backForthRefl A C a x).depth ν ≤ n := by
  have h₀ := up hC (Nat.zero_le _)
  have ha' := ha.trans hmn
  have hs := depth_symm hA ha' ha' (p := .refl a) ha'
  have ht := depth_transport h₀ ha' ha' (p := .refl a) ha' hx
  have hj : (Exp.jBeta C.wk a x).depth ν ≤ n := max_le (by rwa [Exp.depth_wk]) (max_le ha' hx)
  have hb := depth_transportBack hA hC hmn ha ha (p := .refl a) ha' hx
  refine depth_trans (inst_le hC ha) (depth_transportBack hA hC hmn ha ha (p := .refl a) ha' ht) hb
    hx (depth_transportMap hC hmn ha ha hs ht hx hj) (depth_trans (inst_le hC ha) hb ht hx ?_ hj)
  refine depth_map (m := n) (inst_le hC ha) ?_ hs le_rfl ha' ?_
  · exact depth_transport (by rwa [under₂]) (by rwa [wk₂]) (by rwa [wk₂]) le_rfl (by rwa [wk₂])
  · exact max_le (max_le (by rwa [wk₂]) (max_le (Nat.zero_le _) (by rwa [wk₂]))) (max_le ha' ha')

include hA hC hmn ha hb hp in
theorem depth_backForth (hx : x.depth ν ≤ n) : (backForth A C a b p x).depth ν ≤ n := by
  have h₀ := up hC (Nat.zero_le _)
  have ha' := ha.trans hmn
  have hc : C.wkUnder.wkUnder.depth (cons 0 (cons 0 (cons 0 ν))) ≤ n := by rwa [under₂]
  refine max_le (max_le (by rw [wk₂]; exact inst_le hC ha) (max_le ?_ (by rwa [wk₂])))
    (max_le (max_le ha' (depth_backForthRefl hA hC hmn ha hx)) (max_le (hb.trans hmn) hp))
  refine depth_transport hc (Nat.zero_le _) (by rwa [wk₂]) (depth_symm (by rwa [wk₂]) (by rwa [wk₂])
    (Nat.zero_le _) (Nat.zero_le _)) (depth_transport hc (by rwa [wk₂]) (Nat.zero_le _)
      (Nat.zero_le _) (by rwa [wk₂]))

end Along

section Split

variable (hA : A.depth ν ≤ m) (hB : B.depth (cons 0 ν) ≤ m) (hC : C.depth (cons m ν) ≤ n)
  (hc : c.depth (cons m (cons m ν)) ≤ n) (hmn : m + 1 ≤ n)
include hA hB hC hc hmn

theorem depth_splitVal (hs : s.depth ν ≤ m) : (splitVal A B C c s).depth ν ≤ n := by
  refine depth_transport (up hC (Nat.zero_le _)) ?_ (by omega)
    ((Nat.succ_le_succ (max_le hA (max_le hB hs))).trans hmn) ?_
  · exact (max_le hB (max_le hs hs)).trans (by omega)
  · rw [Exp.depth_inst₂]
    exact (c.depth_mono (cons_le hs (cons_le hs fun _ => le_rfl))).trans hc

theorem depth_splitVar : (splitVar A B C c).depth (cons m ν) ≤ n := by
  have u : ∀ (D : Ty S) (i : Nat), D.wkUnder.depth (cons i (cons m ν)) = D.depth (cons i ν) :=
    fun D i => by
      rw [Exp.depth_ren]; congr 1; funext i; cases i <;> rfl
  refine depth_splitVal (m := m) (by rwa [Exp.depth_wk]) (by rwa [u]) (by rwa [u]) ?_ hmn le_rfl
  rw [Exp.wkCase, Exp.depth_ren]
  refine le_trans (le_of_eq ?_) hc
  congr 1; funext i; rcases i with _ | _ | i <;> rfl

theorem depth_splitEta (hs : s.depth ν ≤ m) : (splitEta A B C c s).depth ν ≤ n := by
  have hw : (eta B s).depth ν ≤ m := max_le hB (max_le hs hs)
  have hmn' : m ≤ n := by omega
  have hP : (Exp.sig A B).depth ν ≤ n := (max_le hA hB).trans hmn'
  have he : (Exp.pairEta A B s).depth ν ≤ n :=
    (Nat.succ_le_succ (max_le hA (max_le hB hs))).trans hmn
  have h₁ := depth_splitVal hA hB hC hc hmn hw
  have h₂ := depth_splitVal hA hB hC hc hmn hs
  have hv : (at₂ c (.fst s) (.snd s)).depth ν ≤ n := by
    rw [Exp.depth_inst₂]
    exact (c.depth_mono (cons_le hs (cons_le hs fun _ => le_rfl))).trans hc
  have ht := depth_transport (up hC (Nat.zero_le _)) (hw.trans hmn') (hs.trans hmn') he h₁
  have hb := depth_transportBack hP hC hmn' hw hs he ht
  have hb' := depth_transportBack hP hC hmn' hw hs he h₂
  have hT := inst_le hC hw
  exact depth_trans hT h₁ hb hv (depth_symm hT hb h₁ (depth_backForth hP hC hmn' hw hs he h₁))
    (depth_trans hT hb hb' hv (depth_transportMap hC hmn' hs hw
      (depth_symm hP (hw.trans hmn') (hs.trans hmn') he) ht h₂
      (depth_sectionAlong hC hmn' hw hs he (depth_splitVar hA hB hC hc hmn)))
      (depth_backForth hP hC hmn' hw hs he hv))

omit hA hC hc in
theorem depth_toPair (hB' : B.depth (cons m ν) ≤ n) (hD : D.depth (cons m (cons m ν)) ≤ n)
    (ha : a.depth ν ≤ m) (hb : b.depth ν ≤ m) (hd : d.depth ν ≤ n) :
    (toPair B D a b d).depth ν ≤ n := by
  have hmn' : m ≤ n := by omega
  have hp : (Exp.pair B a b).depth ν ≤ m := max_le hB (max_le ha hb)
  have hD' : ∀ {a : Tm S}, a.depth ν ≤ m → (D.subst (lift (inst a))).depth (cons 0 ν) ≤ n :=
    fun ha => by
      rw [Exp.depth_subst]
      refine (D.depth_mono fun i => ?_).trans hD
      rcases i with _ | _ | i
      · exact Nat.zero_le _
      · simp only [lift_succ, cons_zero, cons_succ, Exp.depth_wk]; exact ha
      · exact le_rfl
  have hr : (Exp.refl (.fst (.pair B a b))).depth ν ≤ n := hp.trans hmn'
  have h₁ := depth_transport (hB.trans hmn') (hp.trans hmn') (hp.trans hmn') hr (hp.trans hmn')
  have h₂ := depth_transport (hB.trans hmn') (hp.trans hmn') (ha.trans hmn') (hp.trans hmn')
    (hp.trans hmn')
  refine depth_transport (hD' ha) h₂ (hb.trans hmn') (hp.trans hmn') (max_le ?_
    (max_le (max_le (hp.trans hmn') ?_) (max_le (ha.trans hmn') (hp.trans hmn'))))
  · rw [Exp.alongFst, Exp.depth_subst]
    refine (D.depth_mono fun i => ?_).trans hD
    rcases i with _ | _ | i
    · exact depth_transport (by rwa [under₂]) (by rw [wk₂]; exact hp) (Nat.zero_le _)
        (Nat.zero_le _) (by rw [wk₂]; exact hp)
    · exact Nat.zero_le _
    · exact le_rfl
  · exact depth_transport (hD' hp) (hp.trans hmn') h₁ (depth_symm (inst_le hB' hp) h₁
      (hp.trans hmn') (max_le (by rw [Exp.depth_wk]; exact hB.trans hmn')
        (max_le (hp.trans hmn') (hp.trans hmn')))) hd

theorem depth_splitBetaVal (hB' : B.depth (cons m ν) ≤ n) (ha : a.depth ν ≤ m)
    (hb : b.depth ν ≤ m) : (splitBetaVal A B C c a b).depth ν ≤ n := by
  have at_ : ∀ {k : Kind} {t : Exp S k}, t.depth (cons m ν) ≤ n →
      (t.atPair B).depth (cons m (cons m ν)) ≤ n := fun {k t} h => by
    rw [Exp.atPair, Exp.depth_subst]
    refine (t.depth_mono fun i => ?_).trans h
    rcases i with _ | i
    · exact depth_pairVars hB
    · exact le_rfl
  exact depth_toPair hB hmn hB' (max_le (at_ hC) (max_le (at_ (depth_splitVar hA hB hC hc hmn)) hc))
    ha hb (depth_splitEta hA hB hC hc hmn (max_le hB (max_le ha hb)))

end Split

/-! ## The bounds for the recursion -/

/-- The derived elimination rule has a smaller depth than `split`. -/
theorem depth_splitVal_lt (A B C : Ty S) (c s : Tm S) (ν : Nat → Nat) :
    (splitVal A B C c s).depth ν < (Exp.split A B C c s).depth ν := by
  simp only [Exp.depth]
  generalize hm : max (A.depth ν) (max (B.depth (cons 0 ν)) (s.depth ν)) = m
  have : (splitVal A B C c s).depth ν ≤
      max (max m (max (B.depth (cons m ν)) (C.depth (cons m ν)))) (c.depth (cons m (cons m ν))) +
        1 := depth_splitVal (m := m) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  omega

/-- The rule at a pair has a smaller depth than its computation. -/
theorem depth_split_lt (A B C : Ty S) (c a b : Tm S) (ν : Nat → Nat) :
    (Exp.split A B C c (.pair B a b)).depth ν < (Exp.splitBeta A B C c a b).depth ν := by
  simp only [Exp.depth]
  rw [show max (B.depth (cons 0 ν)) (max (B.depth (cons 0 ν)) (max (a.depth ν) (b.depth ν))) =
    max (B.depth (cons 0 ν)) (max (a.depth ν) (b.depth ν)) by omega]
  omega

theorem depth_splitVal_pair_lt (A B C : Ty S) (c a b : Tm S) (ν : Nat → Nat) :
    (splitVal A B C c (.pair B a b)).depth ν < (Exp.splitBeta A B C c a b).depth ν :=
  (depth_splitVal_lt _ _ _ _ _ _).trans (depth_split_lt _ _ _ _ _ _ _)

theorem depth_splitCase_lt (A B C : Ty S) (c a b : Tm S) (ν : Nat → Nat) :
    (at₂ c a b).depth ν < (Exp.splitBeta A B C c a b).depth ν := by
  simp only [Exp.depth, Exp.depth_inst₂]
  generalize hm : max (A.depth ν) (max (B.depth (cons 0 ν)) (max (a.depth ν) (b.depth ν))) = m
  have : c.depth (cons (b.depth ν) (cons (a.depth ν) ν)) ≤ c.depth (cons m (cons m ν)) :=
    c.depth_mono (cons_le (by omega) (cons_le (by omega) fun _ => le_rfl))
  omega

/-- The computation of the derived rule has a smaller depth than `splitBeta`. -/
theorem depth_splitMid_lt (A B C : Ty S) (c a b : Tm S) (ν : Nat → Nat) :
    (splitMid A B C c a b).depth (cons 0 (cons 0 ν)) < (Exp.splitBeta A B C c a b).depth ν := by
  simp only [Exp.depth]
  generalize hm : max (A.depth ν) (max (B.depth (cons 0 ν)) (max (a.depth ν) (b.depth ν))) = m
  generalize hn : max (max m (max (B.depth (cons m ν)) (C.depth (cons m ν))))
    (c.depth (cons m (cons m ν))) + 1 = n
  have hp : (Exp.pair B a b).depth ν ≤ m := by simp only [Exp.depth]; omega
  have hC : C.depth (cons m ν) ≤ n := by omega
  have h₁ : (splitVal A B C c (.pair B a b)).depth ν ≤ n :=
    depth_splitVal (m := m) (by omega) (by omega) hC (by omega) (by omega) hp
  have h₂ : (splitBetaVal A B C c a b).depth ν ≤ n :=
    depth_splitBetaVal (m := m) (by omega) (by omega) hC (by omega) (by omega) (by omega)
      (by omega) (by omega)
  have h₃ : (at₂ c a b).depth ν ≤ n := by
    rw [Exp.depth_inst₂]
    have : c.depth (cons (b.depth ν) (cons (a.depth ν) ν)) ≤ c.depth (cons m (cons m ν)) :=
      c.depth_mono (cons_le (by omega) (cons_le (by omega) fun _ => le_rfl))
    omega
  have : (splitMid A B C c a b).depth (cons 0 (cons 0 ν)) ≤ n :=
    depth_trans (by rw [wk₂]; exact inst_le hC hp) (Nat.zero_le _) (by rwa [wk₂]) (by rwa [wk₂])
      (Nat.zero_le _) (by rwa [wk₂])
  omega

end Tm

end ComputationalPaths.DependentPath
